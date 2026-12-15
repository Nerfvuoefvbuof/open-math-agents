import GridProduct

/-!
# Factoring a finite grid experiment into independent blocks

Exchange a set of coordinates between two independent copies. This lets
us condition on the support of a realization and average the remaining
coordinates separately, even when the latter statistic depends on the
observed values on the support.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section
variable {V α : Type*} [DecidableEq V] {M : ℕ}

def spliceGrid (P : Finset V) (y z : Grid V M) : Grid V M :=
  fun x => if x ∈ P then y x else z x

theorem spliceGrid_twice (P : Finset V) (y z : Grid V M) :
    spliceGrid P (spliceGrid P y z) (spliceGrid P z y) = y := by
  funext x
  by_cases hx : x ∈ P <;> simp [spliceGrid,hx]

private def swapGrid (P : Finset V) : Grid V M × Grid V M ≃ Grid V M × Grid V M where
  toFun a := (spliceGrid P a.1 a.2, spliceGrid P a.2 a.1)
  invFun a := (spliceGrid P a.1 a.2, spliceGrid P a.2 a.1)
  left_inv _ := Prod.ext (spliceGrid_twice _ _ _) (spliceGrid_twice _ _ _)
  right_inv _ := Prod.ext (spliceGrid_twice _ _ _) (spliceGrid_twice _ _ _)

variable [Fintype V]

theorem gridMass_swap (p : ℝ) (P : Finset V) (y z : Grid V M) :
    gridMass p (spliceGrid P y z) * gridMass p (spliceGrid P z y) =
      gridMass p y * gridMass p z := by
  unfold gridMass
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  by_cases hx : x ∈ P <;> simp [spliceGrid, hx, mul_comm]

theorem grid_split (p : ℝ) (hM : 0 < M) (P : Finset V) (F : Grid V M → ℝ) :
    (∑ y, gridMass p y * F y) =
      ∑ y, gridMass p y * ∑ z, gridMass p z * F (spliceGrid P y z) := by
  let G := fun a : Grid V M × Grid V M => gridMass p a.1 * F a.1 * gridMass p a.2
  let K := fun a : Grid V M × Grid V M => gridMass p a.1 * (gridMass p a.2 *
    F (spliceGrid P a.1 a.2))
  have h : (∑ a, G a) = ∑ a, K a := by
    apply Fintype.sum_equiv (swapGrid P)
    rintro ⟨y,z⟩
    change gridMass p y * F y * gridMass p z = gridMass p (spliceGrid P y z) *
      (gridMass p (spliceGrid P z y) * F (spliceGrid P (spliceGrid P y z) (spliceGrid P z y)))
    rw [spliceGrid_twice, ← mul_assoc, gridMass_swap]
    ring
  rw [Fintype.sum_prod_type G, Fintype.sum_prod_type K] at h
  simpa only [G,K,← mul_sum,gridMass_total p hM,mul_one] using h

theorem grid_independent (p : ℝ) (hM : 0 < M) (P : Finset V) (F G : Grid V M → ℝ)
    (hf : ∀ y z, (∀ x ∈ P, y x = z x) → F y = F z)
    (hg : ∀ y z, (∀ x, x ∉ P → y x = z x) → G y = G z) :
    (∑ y, gridMass p y * (F y * G y)) =
      (∑ y, gridMass p y * F y) * (∑ z, gridMass p z * G z) := by
  rw [grid_split p hM P (fun y => F y * G y),sum_mul]
  apply sum_congr rfl
  intro y _
  rw [mul_assoc, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [hf (spliceGrid P y z) y (fun _ hx => if_pos hx),
    hg (spliceGrid P y z) z (fun _ hx => if_neg hx)]
  ring

theorem grid_blocks (p : ℝ) (hM : 0 < M) (A : Finset α)
    (B : α → Finset V) (F : α → Grid V M → ℝ)
    (hdis : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (B a) (B b))
    (hf : ∀ a ∈ A, ∀ y z, (∀ x ∈ B a, y x = z x) → F a y = F a z) :
    (∑ y, gridMass p y * ∏ a ∈ A, F a y) =
      ∏ a ∈ A, ∑ y, gridMass p y * F a y := by
  induction A using Finset.induction_on with
  | empty => simp [gridMass_total p hM]
  | @insert a A ha ih =>
    have hm (x) (hx : x ∈ A) : x ∈ insert a A := mem_insert_of_mem hx
    have he := ih (fun x hx y hy => hdis x (hm x hx) y (hm y hy))
      (fun x hx => hf x (hm x hx))
    simp only [prod_insert ha]
    rw [← he]
    apply grid_independent p hM (B a) _ _ (hf a (mem_insert_self _ _))
    intro y z hy
    apply prod_congr rfl
    intro b hb
    have hd := hdis a (mem_insert_self _ _) b (hm b hb) (by rintro rfl; contradiction)
    exact hf b (hm b hb) y z (fun x hx => hy x (fun hx' => disjoint_left.mp hd hx' hx))

theorem grid_one (p : ℝ) (hM : 0 < M) (x : V) (f : GridCoord M → ℝ) :
    (∑ y : Grid V M, gridMass p y * f (y x)) = ∑ a, gridAtom p a * f a := by
  let F := fun (u : V) (a : GridCoord M) => gridAtom p a * if u = x then f a else 1
  have h (y : Grid V M) : gridMass p y * f (y x) = ∏ u, F u (y u) := by
    unfold F gridMass
    rw [prod_mul_distrib]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum F, prod_eq_single x]
  · simp [F]
  · intro b _ hb
    simp [F,hb,gridAtom_total p hM]
  · simp

end
end Erdos77Bounds
#print axioms Erdos77Bounds.grid_blocks
