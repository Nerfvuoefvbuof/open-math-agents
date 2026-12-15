import Suppression
import Improvement
import CostCutoffs

/-!
# The proposed lower bound from conditional suppression of competing leaves

The only probabilistic hypothesis here is the marked competitor bound.
It has no reference to labelled placements or to the sought Ramsey number.
-/

namespace Erdos77Bounds
open SimpleGraph Finset Classical Filter Real

set_option maxHeartbeats 600000 in
theorem placement_of_suppression {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] (I : Finset ι) (E : ι → Finset V)
    {h D H m C : ℕ} {p b : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (heq : p = 10 * Real.log (m:ℝ) / m)
    (hm : 20 ≤ m) (hH : H ≤ m) (hsmall : 10*H^2 ≤ m)
    (he : ∀ i ∈ I, (E i).card = m)
    (hco : ∀ x y, x ≠ y → (I.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ C)
    (hC : (C:ℝ) * (m:ℝ)^4 ≤ (2:ℝ)^(m-1))
    (hd : ∀ x, ((I.filter fun i => x ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1))
    (hf : ∀ s : ℕ, rootFactor m (mapRate b (g b)) s = if s < h then (1:ℝ)/(m:ℝ)^5 else 1)
    (hc : Real.exp (1/10 + 2 * (H:ℝ) / m +
      (H:ℝ)*(1/(m:ℝ)^2 + 20/(m:ℝ)) + (H:ℝ)/m) ≤ 4)
    (ht : suppressionEstimate I E p h D H m) :
    placementEstimate I E p h D H m b := by
  intro S ih v hv s hs f _ label hl φ hφ
  let P := placedSupport E φ
  let u := leafLabel label f φ
  let A := allowedCliques I E S
  have hs' : s+1 ≤ H := mem_range.mp hs
  obtain ⟨hvp,hP,hN⟩ := placedSupport_size hφ he hs'
  have hm' : 2 ≤ m := by omega
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hε : (20:ℝ)/m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hm)
  have hQ := (ih _ (erase_ssubset hv)).1
  have hW : 0 ≤ ∏ j ∈ freeLeaves f, leafWeight A E m (u j) :=
    prod_nonneg fun _ _ => g_nonneg _
  rcases geometry_or_zero (p := p) (h := h) (D := D) (H := H) (S := S) (v := v)
      (f := f) (φ := φ) label he hl with ⟨c,G⟩ | hz
  · have hco' (x y) (hne : x ≠ y) :
        (A.filter fun i => x ∈ E i ∧ y ∈ E i).card ≤ C :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hco x y hne)
    have hd' (x) : ((A.filter fun i => x ∈ E i).card : ℝ) ≤ (2:ℝ)^(m-1) := by
      apply le_trans _ (hd x)
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hP' : P.card ≤ m*m := hN.trans (Nat.mul_le_mul_right _ hH)
    have hprice := G.price hs' hsmall heq hp1 (hf (s+1)) hP' hco' hC hd'
      (by positivity) hε
    have hQ' := guarded_cost_delete hv hvp hN hm' ih
    have hq' : 0 < guardedMass I E p h D H (S \ P) :=
      (ih _ ⟨sdiff_subset,fun hn => (mem_sdiff.mp (hn hv)).2 hvp⟩).1
    apply le_trans (G.grid_limit label hvp hP hN hs' he hm hp hp1 ih ht)
    apply le_trans _ (cost_cancel (b := b) (s := s) hm' hQ.le hW hQ' hc)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice (by norm_num))
      (mul_nonneg (exp_pos _).le hq'.le)
  · rw [hz]
    have hroot := rootFactor_nonneg m (mapRate b (g b)) hm0 (s+1)
    exact mul_nonneg (by unfold placementCost; positivity) hW

def suppressionInputs : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∀ᶠ k : ℕ in atTop,
      let n := ⌊ramseyTarget k⌋₊
      let m := k.choose 2
      let I := (univ : Finset (Fin n)).powersetCard k
      let p := 10 * log (m : ℝ) / m
      let D := ⌈300 * log (m : ℝ)⌉₊
      let h := ⌈5 * log (m : ℝ) / (-log r)⌉₊
      suppressionEstimate I pairsIn p h D (1+D*h) m

theorem fixed_of_suppression (hin : suppressionInputs) : fixedInputs := by
  intro b hb hb' hr
  filter_upwards [eventually_ge_atTop 3, cost_cutoffs (rate_pos hb) hr,
    hin _ (rate_pos hb) hr] with k hk hc ht
  dsimp only
  intro hd _ hp hp1 _ _ hsmall hf
  obtain ⟨hk',hm,hm20,_,hH,hC,hbudget⟩ := hc
  apply placement_of_suppression _ _ hp (by linarith) rfl hm20 hH hsmall _ _ hC _ hf hbudget ht
  · intro i hi
    rw [pairsIn_card, (mem_powersetCard.mp hi).2, ← Nat.choose_two_right]
  · exact fun _ _ hne => pair_codegree_nat hk hne
  · intro x
    rw [pair_degree hk' x]
    have hd' := lt_trans hd (show b < 1 by linarith)
    rw [div_lt_iff₀ (by positivity), one_mul] at hd'
    have he : (2:ℝ)^(k.choose 2) = 2^(k.choose 2 - 1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k.choose 2)]
    rw [he] at hd'
    exact le_of_lt (lt_of_mul_lt_mul_right hd' (by norm_num))

theorem improvement_of_suppression (hin : suppressionInputs) :
    ∀ᶠ k : ℕ in atTop, √2 / exp 1 * (√2)^k *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2.967) < (diagonalRamsey k : ℝ) :=
  improvement_of_fixed (fixed_of_suppression hin)

end Erdos77Bounds
#print axioms Erdos77Bounds.improvement_of_suppression
