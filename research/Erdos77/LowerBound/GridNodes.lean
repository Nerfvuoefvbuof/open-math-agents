import GridAtoms
import GridIntegral
import TreeProduct
import GridSurvival

/-!
# The expectation of a single block

A root pays its monochromatic probability and, if terminal, a
non-free condition. Each other node has a prescribed free minimum.
An intensity of zero gives the ordinary minimum probability bound.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {M : ℕ} {p : ℝ}

def nodePay (p : ℝ) (B : Finset V) (a : ℝ) (isRoot terminal : Prop)
    (b : Bool) (u : V) (y : Grid V M) : ℝ :=
  if isRoot then rootPay B b terminal y else
    ∑ r : Fin M, scorePay B b u r y * leafKernel (a * tailFraction p r ^ (B.card-1))

theorem nodePay_nonneg (B : Finset V) (a : ℝ) (R t : Prop)
    (b : Bool) (u : V) (y : Grid V M) : 0 ≤ nodePay p B a R t b u y := by
  unfold nodePay
  split
  · apply prod_nonneg
    intro x _
    unfold rootBit
    split <;> norm_num
  · apply sum_nonneg
    intro r _
    apply mul_nonneg _ (leafKernel_nonneg _)
    unfold scorePay
    apply mul_nonneg
    · split <;> norm_num
    · apply prod_nonneg
      intro x _
      split <;> norm_num

theorem nodePay_local (B : Finset V) (a : ℝ) (R t : Prop) (b : Bool) (u : V)
    (hu : ¬ R → u ∈ B) (y z : Grid V M) (he : ∀ x ∈ B, y x = z x) :
    nodePay p B a R t b u y = nodePay p B a R t b u z := by
  unfold nodePay
  split
  · apply prod_congr rfl
    intro x hx
    rw [he x hx]
  · rename_i h
    apply sum_congr rfl
    intro r _
    unfold scorePay
    rw [he u (hu h)]
    congr 2
    apply prod_congr rfl
    intro x hx
    rw [he x (mem_erase.mp hx).2]

theorem nodePay_mean [Fintype V] (hM : 0 < M) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (B : Finset V) (a : ℝ) (R t : Prop) (b : Bool) (u : V)
    (ha : 0 ≤ a) (hu : ¬ R → u ∈ B) :
    (∑ y : Grid V M, gridMass p y * nodePay p B a R t b u y) ≤ nodeBound p B a R t := by
  by_cases hr : R
  · simp only [nodePay,hr,if_true,nodeBound,rootPay_mean p hM,le_refl]
  have hB := card_pos.mpr ⟨u,hu hr⟩
  have h := grid_leaf_integral hM hp hp1 hB ha
  simp only [nodePay,hr,if_false,nodeBound,mul_sum]
  rw [sum_comm]
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^B.card))
  rw [sum_div]
  apply sum_le_sum
  intro r _
  simp only [← mul_assoc,← sum_mul,scorePay_mean p B b u (hu hr),tailFraction]
  exact le_of_eq (by ring)

omit [DecidableEq V] in
theorem rootPay_hit (B : Finset V) (b : Bool) (t : Prop) (y : Grid V M)
    (hc : ∀ x ∈ B, gridColor y x = b) (ht : t → ∀ x ∈ B, 1 < gridWeight y x) :
    rootPay B b t y = 1 := by
  apply prod_eq_one
  intro x hx
  refine if_pos ⟨hc x hx,?_⟩
  intro h
  have hf : gridFree y x ≠ true := fun hf =>
    (not_le.mpr (ht h x hx)) ((gridWeight_free y x).mpr hf)
  exact Bool.eq_false_iff.mpr hf

theorem scorePay_hit (B : Finset V) (b : Bool) (u : V) (y : Grid V M)
    (hc : ∀ x ∈ B, gridColor y x = b) (hn : gridNoTies y) (hu : u ∈ B)
    (hf : gridWeight y u ≤ 1) (hle : ∀ x ∈ B, gridWeight y u ≤ gridWeight y x) :
    scorePay B b u (gridScore y u) y = 1 := by
  have hfu := (gridWeight_free y u).mp hf
  have hu' : y u = (b,true,gridScore y u) :=
    Prod.ext (hc u hu) (Prod.ext hfu rfl)
  unfold scorePay
  rw [if_pos hu',one_mul]
  apply prod_eq_one
  intro x hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  refine if_pos ⟨hc x hx,?_⟩
  by_cases hfx : gridFree y x = true
  · right
    have hw := hle x hx
    simp only [gridWeight,hfu,hfx,if_true,add_zero] at hw
    have hz : (gridScore y u).val ≤ (gridScore y x).val := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < M+1)).mp hw
    exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr hz) (fun h => hne (hn h.symm))
  · exact Or.inl (Bool.eq_false_iff.mpr hfx)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.nodePay_mean
