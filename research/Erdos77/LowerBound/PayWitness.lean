import TreeWitness
import TreeGeometry

/-!
# Two possible colourings for a fixed placement

The geometry supplies an alternating colour assignment. Every spliced
presentation realizes it or its complement. The sum of the two products
of block costs therefore bounds the priority factors.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {s M h D H m : ℕ}
  {I : Finset ι} {E : ι → Finset V} {S : Finset V} {v : V}
  {f : Pointing (s+1)} {φ : Fin (s+1) → ι} {u : Fin (s+1) → V} {c : Fin (s+1) → Bool}
  {y z : Grid V M}

theorem Geometry.pay_hit (G : Geometry E f φ m u c)
    (hy : gridPresented I E h D H S v f φ (spliceGrid (placedSupport E φ) y z))
    (hn : gridNoTies (spliceGrid (placedSupport E φ) y z))
    (he : ∀ i ∈ I, (E i).card = m) (p : ℝ) (a : Fin (s+1) → ℝ)
    (ha : ∀ j, j ∉ freeLeaves f → a j = 0) :
    (∏ j ∈ freeLeaves f, leafKernel (a j * tailFraction p (gridScore y (u j))^(m-1))) ≤
      (∏ j, nodePay p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) (c j) (u j) y) +
      (∏ j, nodePay p (placedBlock E f φ j) (a j) (j = f.1) (s+1 < h) (!(c j)) (u j) y) := by
  obtain ⟨_,i,b,P,T,hφ,hr,hpar,ht⟩ := hy
  have hP := T.placed_eq hφ
  subst P
  have hu (j : Fin (s+1)) (hj : j ≠ T.root) :
      u j ∈ E (T.φ j) ∩ E (T.φ (T.par j)) := by
    rw [hφ,hpar]
    exact G.link j (by rwa [← hr])
  have hL (j : Fin (s+1)) (hj : j ∈ freeLeaves f) :
      j ≠ T.root ∧ j ∈ parentLeaves T.root T.par := by
    rw [hr,hpar]
    exact ⟨G.nonroot j hj,(mem_erase.mp hj).2⟩
  have hpay := T.nodePay_bound p (freeLeaves f) a u (s+1 < h) hn
    (fun j hj => he j (mem_filter.mp hj).1) hu hL ha ht
  rw [hr,hpar,hφ] at hpay
  have hcol := T.colours_of_alternating c (by rw [hr,hpar]; exact G.alt)
  rcases hcol with hc | hc
  · rw [hc] at hpay
    exact hpay.trans (le_add_of_nonneg_right
      (prod_nonneg fun _ _ => nodePay_nonneg _ _ _ _ _ _ _))
  · rw [hc] at hpay
    exact hpay.trans (le_add_of_nonneg_left
      (prod_nonneg fun _ _ => nodePay_nonneg _ _ _ _ _ _ _))

end
end Erdos77Bounds

#print axioms Erdos77Bounds.Geometry.pay_hit
