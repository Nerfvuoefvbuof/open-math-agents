import GridAtoms
import GridStrict
import LeafLoss
import IntegratedThinning

/-!
# Competitors that avoid the rest of the witness

For each displayed leaf we have at least one successful explanation,
plus every competing clique meeting the witness only at its label and
passing the strict comparison test. The outside configuration can be
tested for survival on the complement of the witness.
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section
variable {V ι α : Type*} [DecidableEq V] {M : ℕ}
    {I : Finset ι} {E : ι → Finset V} {P S : Finset V}

def alternatives (A : Finset ι) (E : ι → Finset V) (P : Finset V)
    (y z : Grid V M) (u : V) : Finset ι :=
  (leafCandidates A E P u).filter fun j =>
    ∀ x ∈ E j, x ≠ u → afterScore (gridColor y u) (gridScore y u) (z x)

theorem alt_choice {y z : Grid V M} {u : V} {j : ι}
    (hf : gridWeight (spliceGrid P y z) u ≤ 1)
    (hj : j ∈ alternatives (allowedCliques I E S) E P y z u) :
    j ∈ gridSuccessfulLeaves I E S (spliceGrid P y z) u := by
  obtain ⟨h,ht⟩ := mem_filter.mp hj
  obtain ⟨hi,he⟩ := mem_filter.mp h
  obtain ⟨hu,huni⟩ := eq_singleton_iff_unique_mem.mp he
  obtain ⟨hu',hp⟩ := mem_inter.mp hu
  have hz (x) (hx : x ∈ E j) (hne : x ≠ u) : spliceGrid P y z x = z x :=
    if_neg (fun h => hne (huni x (mem_inter.mpr ⟨hx,h⟩)))
  have hy : spliceGrid P y z u = y u := if_pos hp
  apply mem_filter.mpr
  refine ⟨hi,hi,hu',hf,?_,?_⟩
  · intro x hx
    by_cases he : x = u
    · rw [he]
    · unfold gridColor
      rw [hz x hx he,hy]
      exact (ht x hx he).1
  · intro x hx
    by_cases he : x = u
    · rw [he]
    have hfy : gridFree (spliceGrid P y z) u = true :=
      (gridWeight_free _ _).mp hf
    rcases (ht x hx he).2 with hfalse | hless
    · apply le_trans hf
      apply le_of_not_ge
      intro hx'
      have hfx := (gridWeight_free _ _).mp hx'
      unfold gridFree at hfx
      rw [hz x hx he,hfalse] at hfx
      contradiction
    · have hsc : (gridScore (spliceGrid P y z) u).val ≤
          (gridScore (spliceGrid P y z) x).val := by
        unfold gridScore
        rw [hy,hz x hx he]
        exact (Fin.lt_def.mp hless).le
      unfold gridWeight
      rw [if_pos hfy,add_zero]
      apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsc)
        (by positivity : 0 ≤ (M:ℝ)+1))
      exact le_add_of_nonneg_right (by split <;> norm_num)

theorem alt_count [DecidableEq ι] {y z : Grid V M} {u : V} {i : ι}
    (hsize : 2 ≤ (E i).card) (hsub : E i ⊆ P)
    (hi : LeafChoice (allowedCliques I E S) E (gridColor (spliceGrid P y z))
      (gridWeight (spliceGrid P y z)) 1 i u) :
    1 + (alternatives (allowedCliques I E S) E P y z u).card ≤
      (gridSuccessfulLeaves I E S (spliceGrid P y z) u).card := by
  let A := alternatives (allowedCliques I E S) E P y z u
  have hn : i ∉ A := by
    intro h
    have he := (mem_filter.mp (mem_filter.mp h).1).2
    rw [inter_eq_left.mpr hsub] at he
    rw [he,card_singleton] at hsize
    omega
  have hs : insert i A ⊆ gridSuccessfulLeaves I E S (spliceGrid P y z) u := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨hi.valid,hi⟩
    · exact alt_choice hi.free hj
  simpa only [card_insert_of_notMem hn,Nat.add_comm,A] using card_le_card hs

variable [Fintype V]

def clearGrid (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H : ℕ)
    (U : Finset V) (z : Grid V M) : ℝ :=
  if gridSurvives I E h D H U z then gridMass p z else 0

/-- Finite conditional thinning inequality for tests avoiding P. -/
def suppressed (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H m : ℕ)
    (S P : Finset V) (y : Grid V M) (L : Finset α) (u : α → V) (ε : ℝ) : Prop :=
  ∀ θ : α → ℝ, (∀ a, θ a ∈ Set.Icc (0:ℝ) 1) →
  (∑ z, clearGrid I E p h D H (S \ P) z *
    ∏ a ∈ L, (1-θ a)^(alternatives (allowedCliques I E S) E P y z (u a)).card) ≤
  exp (1/10) * gridGuardedMass I E p h D H M (S \ P) *
    ∏ a ∈ L, exp (-(candidateIntensity (allowedCliques I E S) E P m ε (u a) *
      tailFraction p (gridScore y (u a))^(m-1) * θ a))

theorem suppressed.average {p ε : ℝ} {h D H m : ℕ} {y : Grid V M}
    {L : Finset α} {u : α → V} (hs : suppressed I E p h D H m S P y L u ε)
    (hp : 0 < p) (hp1 : p < 1) :
    (∑ z, clearGrid I E p h D H (S \ P) z *
      ∏ a ∈ L, (1:ℝ)/(1+((alternatives (allowedCliques I E S) E P y z (u a)).card:ℝ))) ≤
    exp (1/10) * gridGuardedMass I E p h D H M (S \ P) *
      ∏ a ∈ L, leafKernel (candidateIntensity (allowedCliques I E S) E P m ε (u a) *
        tailFraction p (gridScore y (u a))^(m-1)) := by
  apply integrated_thinning L _ (fun z a =>
    (alternatives (allowedCliques I E S) E P y z (u a)).card) _ _ _ hs
  intro z
  unfold clearGrid
  split
  · exact gridMass_nonneg hp hp1 _
  · exact le_rfl

end
end Erdos77Bounds
#print axioms Erdos77Bounds.alt_count
#print axioms Erdos77Bounds.suppressed.average
