import TreeGeometry
import ReplaceLeaf

/-!
# Conditioning a placement on its inside coordinates
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {s M : ℕ} {I : Finset ι}
    {E : ι → Finset V} {h D H m : ℕ} {S : Finset V} {v : V}
    {f : Pointing (s+1)} {φ : Fin (s+1) → ι} {u : Fin (s+1) → V}
    {c : Fin (s+1) → Bool} {y z : Grid V M} {p ε : ℝ}

def reward (I : Finset ι) (E : ι → Finset V) (h D H : ℕ) (S : Finset V) (v : V)
    (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (u : Fin (s+1) → V) (w : Grid V M) : ℝ :=
  if gridNoTies w ∧ gridPresented I E h D H S v f φ w then
    ∏ a ∈ freeLeaves f, (1:ℝ)/(gridSuccessfulLeaves I E S w (u a)).card
  else 0

omit [DecidableEq ι] in
theorem Geometry.shown_leaf (G : Geometry E f φ m u c)
    (hy : gridPresented I E h D H S v f φ y) (j) (hj : j ∈ freeLeaves f) :
    LeafChoice (allowedCliques I E S) E (gridColor y) (gridWeight y) 1 (φ j) (u j) := by
  obtain ⟨_,_,_,_,T,hφ,hr,hp,_⟩ := hy
  have hl := G.link j (G.nonroot j hj)
  have hn := G.nonroot j hj
  have hleaf := (mem_erase.mp hj).2
  rw [← hφ,← hp] at hl
  rw [← hr] at hn
  rw [← hr,← hp] at hleaf
  rw [← hφ]
  exact T.leaf_choice hleaf hn hl

variable [Fintype V]

theorem Geometry.reward_le (G : Geometry E f φ m u c) (hv : v ∈ placedSupport E φ)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 2 ≤ m)
    (hp : 0 < p) (hp1 : p < 1) (y z : Grid V M) :
    gridMass p z * reward I E h D H S v f φ u (spliceGrid (placedSupport E φ) y z) ≤
      clearGrid I E p h D H (S \ placedSupport E φ) z *
      ∏ a ∈ freeLeaves f, (1:ℝ)/(1 + ((alternatives (allowedCliques I E S) E
        (placedSupport E φ) y z (u a)).card:ℝ)) := by
  have hz := gridMass_nonneg hp hp1 z
  unfold reward
  split
  · rename_i hy
    have hs : gridSurvives I E h D H (S \ placedSupport E φ) z :=
      gridSurvives_restrict (fun x hx => mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hv),(mem_sdiff.mp hx).1⟩)
        (fun _ hx => if_neg (mem_sdiff.mp hx).2) hy.2.1
    rw [clearGrid, if_pos hs]
    apply mul_le_mul_of_nonneg_left _ hz
    apply prod_le_prod (by intros; positivity)
    intro a ha
    have hl := G.shown_leaf hy.2 a ha
    have hle := alt_count (hm.trans (he _ (mem_filter.mp hl.valid).1).ge) (support_member a) hl
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
  · rw [mul_zero]
    apply mul_nonneg
    · unfold clearGrid
      split
      · exact hz
      · exact le_rfl
    · exact prod_nonneg (by intros; positivity)

omit [DecidableEq ι] in
theorem gridQ_nonneg (I : Finset ι) (E : ι → Finset V) (h D H M : ℕ) (T : Finset V)
    (hp : 0 < p) (hp1 : p < 1) : 0 ≤ gridGuardedMass I E p h D H M T := by
  apply sum_nonneg
  intro z _
  split
  · exact gridMass_nonneg hp hp1 _
  · exact le_rfl

theorem Geometry.outside (G : Geometry E f φ m u c) (hv : v ∈ placedSupport E φ)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 2 ≤ m)
    (hp : 0 < p) (hp1 : p < 1) (y : Grid V M)
    (hthin : suppressed I E p h D H m S (placedSupport E φ) y (freeLeaves f) u ε)
    (B : ℝ) (hB : 0 ≤ B)
    (hhit : ∀ z : Grid V M, gridNoTies (spliceGrid (placedSupport E φ) y z) →
      gridPresented I E h D H S v f φ (spliceGrid (placedSupport E φ) y z) →
        (∏ j ∈ freeLeaves f, leafKernel
          (candidateIntensity (allowedCliques I E S) E (placedSupport E φ) m ε (u j) *
            tailFraction p (gridScore y (u j))^(m-1))) ≤ B) :
    (∑ z, gridMass p z * reward I E h D H S v f φ u (spliceGrid (placedSupport E φ) y z)) ≤
      exp (1/10) * gridGuardedMass I E p h D H M (S \ placedSupport E φ) * B := by
  have hQ := gridQ_nonneg I E h D H M (S \ placedSupport E φ) hp hp1
  by_cases hw : ∃ z, gridNoTies (spliceGrid (placedSupport E φ) y z) ∧
      gridPresented I E h D H S v f φ (spliceGrid (placedSupport E φ) y z)
  · obtain ⟨z,hn,hz⟩ := hw
    apply le_trans _ (mul_le_mul_of_nonneg_left (hhit z hn hz) (by positivity))
    apply le_trans _ (hthin.average hp hp1)
    exact sum_le_sum fun z _ => G.reward_le hv he hm hp hp1 y z
  · push Not at hw
    have hzero (z) := not_and.mpr (hw z)
    simp only [reward,if_neg (hzero _),mul_zero,sum_const_zero]
    positivity

end
end Erdos77Bounds

#print axioms Erdos77Bounds.Geometry.outside
