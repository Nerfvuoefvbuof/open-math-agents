import Experiment
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Marginals and independence in the colouring experiment

The initial colour and the free indicator at each vertex form a pair of bits.
Summing out the independent uniform permutation gives a product distribution.
For a general event on a block of pairs of bits we also prove independence
from any event on the other pairs and the full permutation.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def splitDraw : Draw V ≃ ((V → Bool × Bool) × Equiv.Perm V) where
  toFun y := (fun v => (y.1 v, y.2.1 v), y.2.2)
  invFun y := (fun v => (y.1 v).1, fun v => (y.1 v).2, y.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Factor the expectation of a product of functions of individual pairs
of bits, permitting an arbitrary block of coordinates. -/
theorem drawMass_product (p : ℝ) (P : Finset V) (f : V → Bool → Bool → ℝ) :
    (∑ y : Draw V, drawMass p y * ∏ x ∈ P, f x (y.1 x) (y.2.1 x)) =
      ∏ x ∈ P, ((p/2) * (f x true true + f x false true) +
        ((1-p)/2) * (f x true false + f x false false)) := by
  let g := fun (x : V) (b : Bool × Bool) =>
    ((if b.2 then p else 1-p) / 2) * (if x ∈ P then f x b.1 b.2 else 1)
  have hP : univ.filter (fun x => x ∈ P) = P := by ext; simp
  have hfac : 0 < ((Fintype.card V).factorial : ℝ) := by positivity
  calc
    _ = ∑ a : V → Bool × Bool, ∏ x : V, g x (a x) := by
      rw [← (splitDraw (V := V)).symm.sum_comp
        (fun y => drawMass p y * ∏ x ∈ P, f x (y.1 x) (y.2.1 x)),
        Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      change (∑ _σ : Equiv.Perm V,
        ((∏ x : V, (if (a x).2 then p else 1-p) / 2) /
          ((Fintype.card V).factorial : ℝ)) * ∏ x ∈ P, f x (a x).1 (a x).2) =
            ∏ x : V, g x (a x)
      unfold g
      rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul,
        prod_mul_distrib, ← prod_filter, hP]
      field_simp
    _ = ∏ x : V, ∑ b : Bool × Bool, g x b := (Fintype.prod_sum g).symm
    _ = ∏ x : V, if x ∈ P then ((p/2) * (f x true true + f x false true) +
        ((1-p)/2) * (f x true false + f x false false)) else 1 := by
      apply prod_congr rfl
      intro x _
      rw [Fintype.sum_prod_type]
      by_cases hx : x ∈ P <;> simp [g, hx] <;> ring
    _ = _ := by rw [← prod_filter, hP]

theorem drawMass_total (p : ℝ) : (∑ y : Draw V, drawMass p y) = 1 := by
  simpa using drawMass_product p (∅ : Finset V) (fun _ _ _ => 1)

private def pasteBits (P : Finset V) (y z : Draw V) : Draw V :=
  (fun x => if x ∈ P then z.1 x else y.1 x,
   fun x => if x ∈ P then z.2.1 x else y.2.1 x, y.2.2)

omit [Fintype V] in
private theorem pasteBits_twice (P : Finset V) (y z : Draw V) :
    pasteBits P (pasteBits P y z) (pasteBits P z y) = y := by
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ P <;> simp [pasteBits, hx]
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ P <;> simp [pasteBits, hx]
  rfl

private def swapBits (P : Finset V) : Draw V × Draw V ≃ Draw V × Draw V where
  toFun a := (pasteBits P a.1 a.2, pasteBits P a.2 a.1)
  invFun a := (pasteBits P a.1 a.2, pasteBits P a.2 a.1)
  left_inv _ := Prod.ext (pasteBits_twice _ _ _) (pasteBits_twice _ _ _)
  right_inv _ := Prod.ext (pasteBits_twice _ _ _) (pasteBits_twice _ _ _)

private theorem mass_swapBits_aux (p : ℝ) (P : Finset V) (y z : Draw V) :
    drawMass p (pasteBits P y z) * drawMass p (pasteBits P z y) =
      drawMass p y * drawMass p z := by
  unfold drawMass
  rw [div_mul_div_comm, div_mul_div_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro x _
  by_cases hx : x ∈ P <;> simp [pasteBits, hx, mul_comm]

/-- The event A may use the full permutation and any bits outside P.
The event B can use any bits in P. -/
theorem drawMass_independent (p : ℝ) (P : Finset V) (A B : Draw V → Prop)
    (hA : ∀ y z : Draw V, y.2.2 = z.2.2 →
      (∀ x, x ∉ P → y.1 x = z.1 x) → (∀ x, x ∉ P → y.2.1 x = z.2.1 x) → (A y ↔ A z))
    (hB : ∀ y z : Draw V, (∀ x ∈ P, y.1 x = z.1 x) →
      (∀ x ∈ P, y.2.1 x = z.2.1 x) → (B y ↔ B z)) :
    (∑ y, if A y ∧ B y then drawMass p y else 0) =
      (∑ y, if A y then drawMass p y else 0) * (∑ y, if B y then drawMass p y else 0) := by
  let F := fun a : Draw V × Draw V =>
    (if A a.1 ∧ B a.1 then drawMass p a.1 else 0) * drawMass p a.2
  let G := fun a : Draw V × Draw V =>
    (if A a.1 then drawMass p a.1 else 0) * (if B a.2 then drawMass p a.2 else 0)
  have hpair : (∑ a, F a) = ∑ a, G a := by
    apply Fintype.sum_equiv (swapBits P)
    rintro ⟨y,z⟩
    have aeq := hA (pasteBits P y z) y rfl
      (fun x hx => if_neg hx) (fun x hx => if_neg hx)
    have beq := hB (pasteBits P z y) y
      (fun x hx => if_pos hx) (fun x hx => if_pos hx)
    change (if A y ∧ B y then drawMass p y else 0) * drawMass p z =
      (if A (pasteBits P y z) then drawMass p (pasteBits P y z) else 0) *
      (if B (pasteBits P z y) then drawMass p (pasteBits P z y) else 0)
    by_cases ha : A y <;> by_cases hb : B y <;>
      simp [aeq, beq, ha, hb, mass_swapBits_aux]
  rw [Fintype.sum_prod_type F, Fintype.sum_prod_type G] at hpair
  simpa only [F, G, ← mul_sum, ← sum_mul, drawMass_total, mul_one] using hpair

end
end Erdos77Bounds

#print axioms Erdos77Bounds.drawMass_product
#print axioms Erdos77Bounds.drawMass_total
#print axioms Erdos77Bounds.drawMass_independent
