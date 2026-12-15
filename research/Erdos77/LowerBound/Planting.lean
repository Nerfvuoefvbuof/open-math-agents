import Thinning
import Mathlib.Tactic.Positivity

/-!
# Transporting the original mass to successful tests

Each test has a stochastic kernel. Applied to the unconditional data, it
produces the distribution conditioned on passing that test. The loss below
charges every transition that breaks the background condition or newly
passes some other test, even if that other test would be unmarked.

No independence of the test results is assumed. The priorities used in
Thinning are independent conditional on the data.
-/

namespace Erdos77Bounds
open Real Finset Classical
noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  (p : Ω → ℝ) (H : Ω → Prop) (pass : ι → Ω → Prop)
  (θ : ι → ℝ) (K : ι → Ω → Ω → ℝ)

def survivingMass (w : Ω) : ℝ := if H w then p w else 0

def markedPass (w : Ω) (i : ι) : ℝ := if pass i w then θ i else 0

def plantGood (i : ι) (w v : Ω) : Prop :=
  H v ∧ ∀ j, j ≠ i → pass j v → pass j w

/-- Unnormalized mass of transitions from a surviving and unmarked outcome
that lose the background condition or add a different successful test. -/
def plantLoss (i : ι) (t : ℝ) : ℝ :=
  ∑ w, ∑ v, if plantGood H pass i w v then 0 else
    (survivingMass p H w * ∏ j, (1 - t * markedPass pass θ w j)) * K i w v

private def survivingProduct (i : ι) (t : ℝ) (v : Ω) : ℝ :=
  if H v then ∏ j ∈ univ.erase i, (1 - t * markedPass pass θ v j) else 0

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
private theorem markedPass_interval (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (w : Ω) (i : ι) : markedPass pass θ w i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hw : pass i w
  · simpa [markedPass, hw] using hθ i
  · simp [markedPass, hw]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
private theorem retention_nonneg (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : Ω) (j : ι) :
    0 ≤ 1 - t * markedPass pass θ w j := by
  have hq := markedPass_interval pass θ hθ w j
  apply sub_nonneg.mpr
  exact (mul_le_of_le_one_left hq.1 ht.2).trans hq.2

omit [Fintype Ω] in
private theorem plant_product_le (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {i : ι} {w v : Ω}
    (hg : plantGood H pass i w v) :
    (∏ j, (1 - t * markedPass pass θ w j)) ≤ survivingProduct H pass θ i t v := by
  rw [survivingProduct, if_pos hg.1]
  let f := fun j => 1 - t * markedPass pass θ w j
  have hf : ∀ j, 0 ≤ f j := retention_nonneg pass θ hθ ht w
  have hf1 : f i ≤ 1 := sub_le_self _ (mul_nonneg ht.1
    (markedPass_interval pass θ hθ w i).1)
  calc
    _ = f i * ∏ j ∈ univ.erase i, f j := (mul_prod_erase _ f (mem_univ i)).symm
    _ ≤ ∏ j ∈ univ.erase i, f j :=
      mul_le_of_le_one_left (prod_nonneg fun j _ => hf j) hf1
    _ ≤ _ := by
      apply prod_le_prod (fun j _ => hf j)
      intro j hj
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ ht.1
      by_cases hv : pass j v
      · simp [markedPass, hv, hg.2 j (mem_erase.mp hj).1 hv]
      · rw [markedPass, if_neg hv]
        exact (markedPass_interval pass θ hθ w j).1

omit [Fintype Ω] in
private theorem survivingMass_nonneg (hp : ∀ w, 0 ≤ p w) (w : Ω) :
    0 ≤ survivingMass p H w := by
  unfold survivingMass
  split
  · exact hp w
  · exact le_rfl

private theorem plant_transport
    (hp : ∀ w, 0 ≤ p w) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (hK : ∀ i w v, 0 ≤ K i w v) (hrow : ∀ i w, ∑ v, K i w v = 1)
    (i : ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    noMarked (survivingMass p H) (markedPass pass θ) t - plantLoss p H pass θ K i t ≤
      ∑ v, (∑ w, p w * K i w v) * survivingProduct H pass θ i t v := by
  let Z := fun w => ∏ j, (1 - t * markedPass pass θ w j)
  let R := fun w => survivingMass p H w * Z w
  have hZ (w : Ω) : 0 ≤ Z w := prod_nonneg fun j _ => retention_nonneg pass θ hθ ht w j
  have hP (v : Ω) : 0 ≤ survivingProduct H pass θ i t v := by
    unfold survivingProduct
    split
    · exact prod_nonneg fun j _ => retention_nonneg pass θ hθ ht v j
    · exact le_rfl
  have hmass (w : Ω) : survivingMass p H w ≤ p w := by
    unfold survivingMass
    split
    · exact le_rfl
    · exact hp w
  have heq : noMarked (survivingMass p H) (markedPass pass θ) t =
      ∑ w, ∑ v, R w * K i w v := by
    simp only [← mul_sum, hrow, mul_one]
    rfl
  rw [heq, plantLoss, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ w, ∑ v, (p w * K i w v) * survivingProduct H pass θ i t v := by
      apply sum_le_sum
      intro w _
      apply sum_le_sum
      intro v _
      by_cases hg : plantGood H pass i w v
      · rw [if_pos hg, sub_zero]
        have hh : R w ≤ p w * survivingProduct H pass θ i t v :=
          mul_le_mul (hmass w) (plant_product_le H pass θ hθ ht hg) (hZ w) (hp w)
        exact (mul_le_mul_of_nonneg_right hh (hK i w v)).trans_eq (mul_right_comm _ _ _)
      · rw [if_neg hg]
        change R w * K i w v - R w * K i w v ≤ _
        rw [sub_self]
        exact mul_nonneg (mul_nonneg (hp w) (hK i w v)) (hP v)
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

/-- A single test's contribution is bounded below by the mass that can
be transported to it without creating any additional successful test. -/
theorem planting_contribution (a : ι → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ i w v, 0 ≤ K i w v) (hrow : ∀ i w, ∑ v, K i w v = 1)
    (hcond : ∀ i v, a i * (∑ w, p w * K i w v) = if pass i v then p v else 0)
    (i : ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a i * θ i * (noMarked (survivingMass p H) (markedPass pass θ) t -
        plantLoss p H pass θ K i t) ≤
      contribution (survivingMass p H) (markedPass pass θ) i t := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (plant_transport p H pass θ K hp hθ hK hrow i ht) (mul_nonneg (ha i) (hθ i).1))
  apply le_of_eq
  rw [mul_sum, contribution]
  apply sum_congr rfl
  intro v _
  calc
    _ = (a i * (∑ w, p w * K i w v)) * (survivingProduct H pass θ i t v * θ i) := by ring
    _ = _ := by
      rw [hcond]
      by_cases hv : H v <;> by_cases hv' : pass i v <;>
        simp [survivingProduct, survivingMass, markedPass, hv, hv']

/-- Weighted loss of at most slack times the remaining mass suffices for
exponential suppression. The loss bound is only required above the target. -/
theorem planting_thinning (a : ι → ℝ) (slack : ℝ)
    (hp : ∀ w, 0 ≤ p w) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ i w v, 0 ≤ K i w v) (hrow : ∀ i w, ∑ v, K i w v = 1)
    (hcond : ∀ i v, a i * (∑ w, p w * K i w v) = if pass i v then p v else 0)
    (hloss : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      noMarked (survivingMass p H) (markedPass pass θ) 0 *
        exp (-((∑ i, a i * θ i) - slack)) <
          noMarked (survivingMass p H) (markedPass pass θ) t →
      (∑ i, a i * θ i * plantLoss p H pass θ K i t) ≤
        slack * noMarked (survivingMass p H) (markedPass pass θ) t) :
    noMarked (survivingMass p H) (markedPass pass θ) 1 ≤
      noMarked (survivingMass p H) (markedPass pass θ) 0 *
        exp (-((∑ i, a i * θ i) - slack)) := by
  apply thinning _ _ (survivingMass_nonneg p H hp) (markedPass_interval pass θ hθ)
  intro t ht hgt
  have hl := hloss t ht hgt
  rw [sub_mul, sum_mul]
  apply le_trans (sub_le_sub_left hl _)
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  exact planting_contribution p H pass θ K a hp hθ ha hK hrow hcond i ht

end
end Erdos77Bounds

#print axioms Erdos77Bounds.planting_contribution
#print axioms Erdos77Bounds.planting_thinning
