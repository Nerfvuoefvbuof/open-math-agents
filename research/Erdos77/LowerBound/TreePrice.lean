import TreeGeometry
import TreeProduct
import LeafLoss

/-!
# Combining the tree factors and the restricted label intensities
-/

namespace Erdos77Bounds
open Finset Classical Real
noncomputable section

variable {V ι : Type*} [DecidableEq V] {s : ℕ} {I : Finset ι}
    {E : ι → Finset V} {h D H m : ℕ}
    {f : Pointing (s+1)} {φ : Fin (s+1) → ι} {u : Fin (s+1) → V}
    {c : Fin (s+1) → Bool} {p ε : ℝ}

def payCost (m s H : ℕ) (r : ℝ) :=
  rootFactor m r (s+1) * Real.exp (2*(H:ℝ)/m) /
    (2 * ((2:ℝ)^(m-1))^(s+1) * (m:ℝ)^s)

def labelIntensity (A : Finset ι) (E : ι → Finset V) (P : Finset V) (m : ℕ)
    (f : Pointing (s+1)) (u : Fin (s+1) → V) (ε : ℝ) (j : Fin (s+1)) :=
  if j ∈ freeLeaves f then candidateIntensity A E P m ε (u j) else 0

theorem labelIntensity_nonneg (A : Finset ι) (P : Finset V) (hε : ε ≤ 1) (j) :
    0 ≤ labelIntensity A E P m f u ε j := by
  have h : 0 ≤ 1-ε := by linarith
  simp only [labelIntensity,candidateIntensity]
  split_ifs <;> positivity

theorem Geometry.price (G : Geometry E f φ m u c)
    (hs : s+1 ≤ H) (hm : 10*H^2 ≤ m) (heq : p = 10 * Real.log (m:ℝ) / m)
    (hp1 : p < 1) {r : ℝ}
    (hr : rootFactor m r (s+1) = if s+1 < h then (1:ℝ)/(m:ℝ)^5 else 1)
    (hP : (placedSupport E φ).card ≤ m*m)
    (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ D)
    (hD : (D:ℝ) * (m:ℝ)^4 ≤ (2:ℝ)^(m-1))
    (hd : ∀ x, ((I.filter fun i => x ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1))
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    (∏ j, nodeBound p (placedBlock E f φ j)
      (labelIntensity I E (placedSupport E φ) m f u ε j) (j = f.1) (s+1 < h)) ≤
      payCost m s H r * (Real.exp ((H:ℝ) * (1/(m:ℝ)^2 + ε)) *
        ∏ j ∈ freeLeaves f, leafWeight I E m (u j)) := by
  let a := labelIntensity I E (placedSupport E φ) m f u ε
  have ha' (j) (hj : j ∉ freeLeaves f) : a j = 0 := if_neg hj
  let C := fun j => (nodeChildren f.1 (decodeParent f) j).card
  have hc (j) : C j ≤ H := (card_le_univ _).trans (by simpa using hs)
  have hsum : ∑ x, C x = s := by simp [C,nodeChildren_card_sum]
  have hroot : f.1 ∉ freeLeaves f := fun h => G.nonroot _ h rfl
  have hcost := tree_bound_product f.1 (freeLeaves f) (placedBlock E f φ) a C hroot ha' hc hsum
    G.size hs hm heq hp1.le hr
  have hm' : 1 ≤ m := by nlinarith
  have hr' := rootFactor_nonneg m r (by exact_mod_cast (show 0 < m from hm')) (s+1)
  apply le_trans hcost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hL : (freeLeaves f).card ≤ H := (card_le_univ _).trans (by simpa using hs)
  apply le_trans _ (aggregate_leaf_loss hm' hP hco hD hd hε hε' (freeLeaves f) hL u G.leaf_mem)
  exact le_of_eq (prod_congr rfl fun j hj => by simp only [a,labelIntensity,if_pos hj])

end
end Erdos77Bounds
#print axioms Erdos77Bounds.Geometry.price
