import GridPlant
import ReplaceLeaf
import Planting

/-!
# From planting loss to suppression of alternative leaves

Index each test by a leaf and an available competing clique. Sparse
groups stay in the test family but have marking probability zero.
The test probability is the product of the strict one-coordinate
probabilities on all variables other than the leaf label.
-/

namespace Erdos77Bounds
open Finset Real Classical
noncomputable section

variable {V ι α : Type*} [DecidableEq V] {M : ℕ}

section Tests

variable (A : Finset ι) (E : ι → Finset V) (P : Finset V)
    (L : Finset α) (u : α → V)

/-- A competing clique together with the leaf it purports to explain. -/
abbrev LeafTest := (i : ↥L) × ↥(leafCandidates A E P (u i))

def leafTestBlock (i : LeafTest A E P L u) : Finset V :=
  (E i.2).erase (u i.1)

def leafTestPass (y : Grid V M) (i : LeafTest A E P L u) (z : Grid V M) : Prop :=
  passes (leafTestBlock A E P L u i) (gridColor y (u i.1)) (gridScore y (u i.1)) z

def leafTestRate (p : ℝ) (m : ℕ) (y : Grid V M) (i : LeafTest A E P L u) : ℝ :=
  (tailFraction p (gridScore y (u i.1)) / 2)^(m-1)

def leafMark (m : ℕ) (θ : α → ℝ) (a : α) : ℝ :=
  if ((leafCandidates A E P (u a)).card : ℝ) ≤ (2:ℝ)^(m-1)/(m:ℝ)^2 then 0 else θ a

def leafTestMark (m : ℕ) (θ : α → ℝ) (i : LeafTest A E P L u) : ℝ :=
  leafMark A E P u m θ i.1

def leafTestKernel [Fintype V] (p : ℝ) (y : Grid V M) (i : LeafTest A E P L u) :
    Grid V M → Grid V M → ℝ :=
  plantKernel p (leafTestBlock A E P L u i) (gridColor y (u i.1)) (gridScore y (u i.1))

theorem leafTestBlock_card {m : ℕ} (he : ∀ j ∈ A, (E j).card = m)
    (i : LeafTest A E P L u) : (leafTestBlock A E P L u i).card = m-1 := by
  obtain ⟨hj, heq⟩ := mem_filter.mp i.2.property
  have hu := (mem_inter.mp (eq_singleton_iff_unique_mem.mp heq).1).1
  rw [leafTestBlock, card_erase_of_mem hu, he _ hj]

theorem leafTestPass_iff (y z : Grid V M) (i : LeafTest A E P L u) :
    leafTestPass A E P L u y i z ↔
      ∀ x ∈ E i.2, x ≠ u i.1 → afterScore (gridColor y (u i.1)) (gridScore y (u i.1)) (z x) := by
  constructor
  · intro ht x hx hn
    exact ht x (mem_erase.mpr ⟨hn, hx⟩)
  · intro ht x hx
    exact ht x (mem_erase.mp hx).2 (mem_erase.mp hx).1

theorem leafTestMark_interval {m : ℕ} {θ : α → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc (0:ℝ) 1) (i : LeafTest A E P L u) :
    leafTestMark A E P L u m θ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold leafTestMark leafMark
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hθ _

/-- Regrouping by leaf produces the intensity in the leaf-loss bound. -/
theorem leafTest_total (p ε : ℝ) (m : ℕ) (y : Grid V M) (θ : α → ℝ) :
    (1-ε) * (∑ i, leafTestRate A E P L u p m y i * leafTestMark A E P L u m θ i) =
      ∑ a ∈ L, candidateIntensity A E P m ε (u a) *
        tailFraction p (gridScore y (u a))^(m-1) * θ a := by
  rw [Fintype.sum_sigma, mul_sum, ← sum_coe_sort L]
  apply sum_congr rfl
  intro i _
  simp only [leafTestRate, leafTestMark, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul, leafMark, candidateIntensity]
  split <;> simp only [div_pow] <;> ring

theorem leafTest_group (m : ℕ) (y z : Grid V M) (θ : α → ℝ) (i : ↥L) :
    (∏ j : ↥(leafCandidates A E P (u i)),
      (1 - 1 * markedPass (leafTestPass A E P L u y)
        (leafTestMark A E P L u m θ) z ⟨i,j⟩)) =
      (1 - leafMark A E P u m θ i) ^ (alternatives A E P y z (u i)).card := by
  unfold alternatives
  rw [← prod_const, prod_filter, ← prod_coe_sort (leafCandidates A E P (u i))]
  apply prod_congr rfl
  intro j _
  have he := leafTestPass_iff A E P L u y z ⟨i, j⟩
  by_cases h : leafTestPass A E P L u y ⟨i, j⟩ z
  · rw [markedPass, if_pos h, one_mul, if_pos (he.mp h)]
    rfl
  · rw [markedPass, if_neg h, one_mul, sub_zero, if_neg (mt he.mpr h)]

/-- Lowering marking probabilities on the sparse groups enlarges the
probability that none of the competing tests is marked. -/
theorem leafTest_retention (m : ℕ) (y z : Grid V M) {θ : α → ℝ}
    (hθ : ∀ a, θ a ∈ Set.Icc (0:ℝ) 1) :
    (∏ a ∈ L, (1-θ a)^(alternatives A E P y z (u a)).card) ≤
      ∏ i, (1 - 1 * markedPass (leafTestPass A E P L u y)
        (leafTestMark A E P L u m θ) z i) := by
  rw [Fintype.prod_sigma, ← prod_coe_sort L]
  refine prod_le_prod (fun a _ => pow_nonneg (sub_nonneg.mpr (hθ a.val).2) _) ?_
  intro i _
  rw [leafTest_group]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (hθ i).2)
  apply sub_le_sub_left
  unfold leafMark
  split
  · exact (hθ i).1
  · exact le_rfl

end Tests

variable [Fintype V]

/-- The total lost mass is weighted by the individual test probabilities
and their mark probabilities. The estimate is required only above the
target bound, uniformly over the thinning parameter. -/
def lossEstimate (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H m : ℕ)
    (S P : Finset V) (y : Grid V M) (L : Finset α) (u : α → V) (ε : ℝ) : Prop :=
  ∀ θ : α → ℝ, (∀ a, θ a ∈ Set.Icc (0:ℝ) 1) →
  let A := allowedCliques I E S
  let bg := gridSurvives (M := M) I E h D H (S \ P)
  let test := leafTestPass A E P L u y
  let mark := leafTestMark A E P L u m θ
  let rate := leafTestRate A E P L u p m y
  let K := leafTestKernel A E P L u p y
  let total := ∑ i, rate i * mark i
  let slack := ε * total + 1/10
  let q := noMarked (survivingMass (gridMass p) bg) (markedPass test mark)
  ∀ t ∈ Set.Icc (0:ℝ) 1, q 0 * Real.exp (-(total - slack)) < q t →
    (∑ i, rate i * mark i * plantLoss (gridMass p) bg test mark K i t) ≤ slack * q t

/-- The loss inequality implies suppression of the competitor counts
on the surviving background. -/
theorem suppressed_of_loss {I : Finset ι} {E : ι → Finset V} {p ε : ℝ} {h D H m : ℕ}
    {S P : Finset V} {y : Grid V M} {L : Finset α} {u : α → V}
    (he : ∀ i ∈ I, (E i).card = m) (hp : 0 < p) (hp1 : p < 1)
    (hloss : lossEstimate I E p h D H m S P y L u ε) :
    suppressed I E p h D H m S P y L u ε := by
  intro θ hθ
  let A := allowedCliques I E S
  let bg := gridSurvives (M := M) I E h D H (S \ P)
  let test := leafTestPass A E P L u y
  let mark := leafTestMark A E P L u m θ
  let rate := leafTestRate A E P L u p m y
  let K := leafTestKernel A E P L u p y
  let total := ∑ i, rate i * mark i
  let slack := ε * total + 1/10
  let q := noMarked (survivingMass (gridMass p) bg) (markedPass test mark)
  have he' : ∀ j ∈ A, (E j).card = m := fun j hj => he j (mem_filter.mp hj).1
  have hcond (i : LeafTest A E P L u) (z : Grid V M) :
      rate i * (∑ w, gridMass p w * K i w z) = if test i z then gridMass p z else 0 := by
    have h' := plantKernel_cond hp hp1 (leafTestBlock A E P L u i)
      (gridColor y (u i.1)) (gridScore y (u i.1)) z
    rw [leafTestBlock_card A E P L u he' i] at h'
    exact h'
  have hthin : q 1 ≤ q 0 * Real.exp (-(total - slack)) :=
    planting_thinning (gridMass p) bg test mark K rate slack
      (gridMass_nonneg hp hp1) (leafTestMark_interval A E P L u hθ)
      (fun i => pow_nonneg (half_pos (plantTail_pos hp hp1 _)).le _)
      (fun i => plantKernel_nonneg hp hp1 _ _ _)
      (fun i => plantKernel_row hp hp1 _ _ _) hcond (hloss θ hθ)
  have hzero : q 0 = gridGuardedMass I E p h D H M (S \ P) := by
    simp only [q, noMarked, zero_mul, sub_zero, prod_const_one, mul_one]
    rfl
  have hexp : -(total - slack) =
      1/10 + ∑ a ∈ L, -(candidateIntensity A E P m ε (u a) *
        tailFraction p (gridScore y (u a))^(m-1) * θ a) := by
    rw [sum_neg_distrib, ← leafTest_total A E P L u p ε m y θ]
    change -(total - (ε * total + 1/10)) = 1/10 + -((1-ε) * total)
    ring
  refine le_trans ?_ (hthin.trans_eq ?_)
  · apply sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left (leafTest_retention A E P L u m y z hθ)
    unfold clearGrid
    split
    · exact gridMass_nonneg hp hp1 _
    · exact le_rfl
  · rw [hzero, hexp, Real.exp_add, Real.exp_sum]
    unfold A
    ring

end
end Erdos77Bounds

#print axioms Erdos77Bounds.suppressed_of_loss
