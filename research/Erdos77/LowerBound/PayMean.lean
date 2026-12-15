import GridNodes
import TreeGeometry

/-!
# Averaging over the disjoint blocks of a placement

For each of the two possible root colours, the node tests depend on
disjoint sets of coordinates. Both products have the same upper bound
on their expectation.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {s M m : ℕ}

def bothPay (E : ι → Finset V) (p : ℝ) (h : ℕ) (f : Pointing (s+1))
    (φ : Fin (s+1) → ι) (u : Fin (s+1) → V) (a : Fin (s+1) → ℝ)
    (c : Fin (s+1) → Bool) (y : Grid V M) : ℝ :=
  (∏ j, nodePay p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) (c j) (u j) y) +
  (∏ j, nodePay p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) (!(c j)) (u j) y)

variable {E : ι → Finset V} {f : Pointing (s+1)} {φ : Fin (s+1) → ι}
  {u : Fin (s+1) → V} {c : Fin (s+1) → Bool} {p : ℝ}

theorem bothPay_nonneg {h : ℕ} {a : Fin (s+1) → ℝ} {y : Grid V M} :
    0 ≤ bothPay E p h f φ u a c y :=
  add_nonneg (prod_nonneg fun _ _ => nodePay_nonneg _ _ _ _ _ _ _)
    (prod_nonneg fun _ _ => nodePay_nonneg _ _ _ _ _ _ _)

variable [Fintype V]

private theorem Geometry.pay_mean_one (G : Geometry E f φ m u c) (hM : 0 < M)
    (hp : 0 < p) (hp1 : p < 1) (a : Fin (s+1) → ℝ) (ha : ∀ j, 0 ≤ a j)
    (h : ℕ) (d : Fin (s+1) → Bool) :
    (∑ y : Grid V M, gridMass p y *
      ∏ j, nodePay p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) (d j) (u j) y) ≤
      ∏ j, nodeBound p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) := by
  let F (j : Fin (s+1)) (y : Grid V M) :=
    nodePay p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) (d j) (u j) y
  have hf (j : Fin (s+1)) (_ : j ∈ univ) (y z : Grid V M)
      (he : ∀ x ∈ placedBlock E f φ j, y x = z x) : F j y = F j z :=
    nodePay_local _ _ _ _ _ _ (G.blocks j) y z he
  rw [grid_blocks p hM univ (placedBlock E f φ) F (fun i _ j _ => G.disj i j) hf]
  apply prod_le_prod
  · exact fun _ _ => sum_nonneg fun y _ => mul_nonneg (gridMass_nonneg hp hp1 y)
      (nodePay_nonneg _ _ _ _ _ _ _)
  · exact fun j _ => nodePay_mean hM hp.le hp1.le _ _ _ _ _ _ (ha j) (G.blocks j)

theorem Geometry.pay_mean (G : Geometry E f φ m u c) (hM : 0 < M)
    (hp : 0 < p) (hp1 : p < 1) (a : Fin (s+1) → ℝ) (ha : ∀ j, 0 ≤ a j) (h : ℕ) :
    (∑ y : Grid V M, gridMass p y * bothPay E p h f φ u a c y) ≤
      2 * ∏ j, nodeBound p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) := by
  simp only [bothPay, mul_add, sum_add_distrib]
  rw [two_mul]
  exact add_le_add (G.pay_mean_one hM hp hp1 a ha h c)
    (G.pay_mean_one hM hp hp1 a ha h (fun j => !(c j)))

end
end Erdos77Bounds

#print axioms Erdos77Bounds.Geometry.pay_mean
