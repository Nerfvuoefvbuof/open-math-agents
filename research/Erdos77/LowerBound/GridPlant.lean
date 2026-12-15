import GridAtoms

/-!
# Planting a leaf test on independent grid coordinates

Each coordinate in the chosen block is redrawn independently conditional
on the prescribed colour and the strict score test. Every other coordinate
stays fixed. The resulting kernel takes the original product law to the
law conditioned on the entire test, including for the empty block.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V : Type*} {M : ℕ} {p : ℝ}

def passes (R : Finset V) (b : Bool) (r : Fin M) (y : Grid V M) : Prop :=
  ∀ x ∈ R, afterScore b r (y x)

theorem plantTail_lower (hp : 0 < p) (r : Fin M) : 1-p ≤ tailFraction p r := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt r.isLt
  have hr : (r.val : ℝ) + 1 ≤ M := by exact_mod_cast r.isLt
  exact sub_le_sub_left ((div_le_iff₀ hM).mpr (mul_le_mul_of_nonneg_left hr hp.le)) _

theorem plantTail_pos (hp : 0 < p) (hp' : p < 1) (r : Fin M) :
    0 < tailFraction p r := (sub_pos.mpr hp').trans_le (plantTail_lower hp r)

def plantAtom (p : ℝ) (b : Bool) (r : Fin M) (d : GridCoord M) : ℝ :=
  if afterScore b r d then gridAtom p d / (tailFraction p r / 2) else 0

theorem plantAtom_nonneg (hp : 0 < p) (hp' : p < 1) (b : Bool) (r : Fin M)
    (d : GridCoord M) : 0 ≤ plantAtom p b r d := by
  unfold plantAtom
  split
  · exact div_nonneg (gridAtom_nonneg hp hp' d)
      (div_nonneg (plantTail_pos hp hp' r).le (by norm_num))
  · exact le_rfl

theorem plantAtom_total (hp : 0 < p) (hp' : p < 1) (b : Bool) (r : Fin M) :
    ∑ d, plantAtom p b r d = 1 := by
  have h : 0 < tailFraction p r / 2 := half_pos (plantTail_pos hp hp' r)
  calc
    _ = ∑ d, (gridAtom p d * if afterScore b r d then 1 else 0) /
        (tailFraction p r / 2) := by
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : afterScore b r d <;> simp [plantAtom,hd]
    _ = _ := by rw [← sum_div, afterScore_sum, div_self h.ne']

theorem plantAtom_bound (hp : 0 < p) (hp' : p < 1) (b : Bool) (r : Fin M)
    (d : GridCoord M) : plantAtom p b r d ≤ 2 / tailFraction p r * gridAtom p d := by
  unfold plantAtom
  split
  · exact le_of_eq (by ring)
  · exact mul_nonneg (div_nonneg (by norm_num) (plantTail_pos hp hp' r).le)
      (gridAtom_nonneg hp hp' d)

theorem plantAtom_three (hp : 0 < p) (hp' : p ≤ 1/3) (b : Bool) (r : Fin M)
    (d : GridCoord M) : plantAtom p b r d ≤ 3 * gridAtom p d := by
  have hp1 : p < 1 := by linarith
  apply (plantAtom_bound hp hp1 b r d).trans
  apply mul_le_mul_of_nonneg_right _ (gridAtom_nonneg hp hp1 d)
  rw [div_le_iff₀ (plantTail_pos hp hp1 r)]
  linarith [plantTail_lower hp r]

variable [DecidableEq V]

def plantCoord (p : ℝ) (R : Finset V) (b : Bool) (r : Fin M) (x : V)
    (a d : GridCoord M) : ℝ :=
  if x ∈ R then plantAtom p b r d else if d = a then 1 else 0

theorem plantCoord_total (hp : 0 < p) (hp' : p < 1) (R : Finset V) (b : Bool)
    (r : Fin M) (x : V) (a : GridCoord M) : (∑ d, plantCoord p R b r x a d) = 1 := by
  by_cases hx : x ∈ R
  · simp only [plantCoord, if_pos hx, plantAtom_total hp hp']
  · simp [plantCoord,hx]

private theorem plantCoord_cond (hp : 0 < p) (hp' : p < 1) (R : Finset V) (b : Bool)
    (r : Fin M) (x : V) (d : GridCoord M) :
    (if x ∈ R then tailFraction p r / 2 else 1) *
      (∑ a, gridAtom p a * plantCoord p R b r x a d) =
    (if x ∈ R then (if afterScore b r d then gridAtom p d else 0) else gridAtom p d) := by
  have hm : 0 < M := Nat.zero_lt_of_lt r.isLt
  by_cases hx : x ∈ R
  · simp only [plantCoord, if_pos hx, ← sum_mul, gridAtom_total p hm, one_mul, plantAtom]
    by_cases hd : afterScore b r d
    · rw [if_pos hd, if_pos hd, mul_div_cancel₀ _ (half_pos (plantTail_pos hp hp' r)).ne']
    · simp [hd]
  · simp [plantCoord,hx,mul_ite]

variable [Fintype V]

def plantKernel (p : ℝ) (R : Finset V) (b : Bool) (r : Fin M)
    (w v : Grid V M) : ℝ := ∏ x, plantCoord p R b r x (w x) (v x)

theorem plantKernel_nonneg (hp : 0 < p) (hp' : p < 1) (R : Finset V)
    (b : Bool) (r : Fin M) (w v : Grid V M) : 0 ≤ plantKernel p R b r w v := by
  apply prod_nonneg
  intro x _
  unfold plantCoord
  split
  · exact plantAtom_nonneg hp hp' b r _
  · split <;> norm_num

theorem plantKernel_row (hp : 0 < p) (hp' : p < 1) (R : Finset V)
    (b : Bool) (r : Fin M) (w : Grid V M) : ∑ v, plantKernel p R b r w v = 1 := by
  unfold plantKernel
  rw [← Fintype.prod_sum (fun x => plantCoord p R b r x (w x))]
  simp [plantCoord_total hp hp']

theorem plantKernel_cond (hp : 0 < p) (hp' : p < 1) (R : Finset V)
    (b : Bool) (r : Fin M) (v : Grid V M) :
    (tailFraction p r / 2)^R.card * (∑ w, gridMass p w * plantKernel p R b r w v) =
      if passes R b r v then gridMass p v else 0 := by
  have hpR : (tailFraction p r / 2)^R.card =
      ∏ x : V, if x ∈ R then tailFraction p r / 2 else 1 := by
    rw [← prod_filter, prod_const]
    simp
  have he : (∑ w, gridMass p w * plantKernel p R b r w v) =
      ∏ x, ∑ a, gridAtom p a * plantCoord p R b r x a (v x) := by
    rw [Fintype.prod_sum]
    simp only [plantKernel,gridMass,prod_mul_distrib]
  rw [hpR, he, ← prod_mul_distrib]
  simp only [plantCoord_cond hp hp']
  by_cases hv : passes R b r v
  · rw [if_pos hv]
    apply prod_congr rfl
    intro x _
    by_cases hx : x ∈ R
    · rw [if_pos hx, if_pos (hv x hx)]
    · rw [if_neg hx]
  · rw [if_neg hv]
    unfold passes at hv
    push Not at hv
    obtain ⟨x,hx,hd⟩ := hv
    apply prod_eq_zero (mem_univ x)
    rw [if_pos hx, if_neg hd]

theorem plantKernel_outside {R : Finset V} {b : Bool} {r : Fin M} {w v : Grid V M}
    (h : 0 < plantKernel p R b r w v) {x : V} (hx : x ∉ R) : v x = w x := by
  by_contra hn
  apply h.ne'
  apply prod_eq_zero (mem_univ x)
  simp [plantCoord,hx,hn]

theorem plantKernel_passes {R : Finset V} {b : Bool} {r : Fin M} {w v : Grid V M}
    (h : 0 < plantKernel p R b r w v) : passes R b r v := by
  intro x hx
  by_contra hn
  apply h.ne'
  apply prod_eq_zero (mem_univ x)
  simp [plantCoord,hx,plantAtom,hn]

/-- Conditional independence for arbitrary local statistics of the new
coordinates on a subset P of the planted block. -/
theorem plantKernel_product (hp : 0 < p) (hp' : p < 1) (R : Finset V) (b : Bool)
    (r : Fin M) (w : Grid V M) {P : Finset V} (hP : P ⊆ R) (g : V → GridCoord M → ℝ) :
    (∑ v, plantKernel p R b r w v * ∏ x ∈ P, g x (v x)) =
      ∏ x ∈ P, ∑ d, plantAtom p b r d * g x d := by
  let f := fun (x : V) (d : GridCoord M) => plantCoord p R b r x (w x) d *
    if x ∈ P then g x d else 1
  have he : univ.filter (fun x => x ∈ P) = P := by ext; simp
  calc
    _ = ∑ v : Grid V M, ∏ x, f x (v x) := by
      refine sum_congr rfl fun v _ => ?_
      unfold f plantKernel
      rw [prod_mul_distrib, ← prod_filter, he]
    _ = ∏ x, ∑ d, f x d := (Fintype.prod_sum f).symm
    _ = ∏ x : V, if x ∈ P then (∑ d, plantAtom p b r d * g x d) else 1 := by
      refine prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ P
      · simp only [f, if_pos hx, plantCoord, if_pos (hP hx)]
      · simp only [f, if_neg hx, mul_one, plantCoord_total hp hp']
    _ = _ := by rw [← prod_filter, he]

theorem plantKernel_one (hp : 0 < p) (hp' : p < 1) (R : Finset V) (b : Bool)
    (r : Fin M) (w : Grid V M) {x : V} (hx : x ∈ R) (g : GridCoord M → ℝ) :
    (∑ v, plantKernel p R b r w v * g (v x)) = ∑ d, plantAtom p b r d * g d := by
  simpa using plantKernel_product hp hp' R b r w
    (singleton_subset_iff.mpr hx) (fun _ => g)

theorem plantKernel_domination (hp : 0 < p) (hp' : p < 1) (R : Finset V)
    (b : Bool) (r : Fin M) (w : Grid V M) {x : V} (hx : x ∈ R)
    (g : GridCoord M → ℝ) (hg : ∀ d, 0 ≤ g d) :
    (∑ v, plantKernel p R b r w v * g (v x)) ≤
      2 / tailFraction p r * (∑ d, gridAtom p d * g d) := by
  rw [plantKernel_one hp hp' R b r w hx g, mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (plantAtom_bound hp hp' b r d) (hg d)

theorem plantKernel_three (hp : 0 < p) (hp' : p ≤ 1/3) (R : Finset V)
    (b : Bool) (r : Fin M) (w : Grid V M) {x : V} (hx : x ∈ R)
    (g : GridCoord M → ℝ) (hg : ∀ d, 0 ≤ g d) :
    (∑ v, plantKernel p R b r w v * g (v x)) ≤ 3 * (∑ d, gridAtom p d * g d) := by
  rw [plantKernel_one hp (by linarith) R b r w hx g, mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (plantAtom_three hp hp' b r d) (hg d)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.plantKernel_nonneg
#print axioms Erdos77Bounds.plantKernel_row
#print axioms Erdos77Bounds.plantKernel_cond
#print axioms Erdos77Bounds.plantKernel_outside
#print axioms Erdos77Bounds.plantKernel_passes
#print axioms Erdos77Bounds.plantKernel_domination
#print axioms Erdos77Bounds.plantKernel_three
