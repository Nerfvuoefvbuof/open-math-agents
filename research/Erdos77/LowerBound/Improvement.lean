import PlacementBound
import Rare
import TreeNumeric

/-!
# The remaining condition at the proposed constant

The rare-event and counting inputs are theorems. This file isolates
the expectation for a single fixed placement as a separate hypothesis.
-/

namespace Erdos77Bounds
open SimpleGraph Real Filter Finset

def fixedInputs : Prop :=
  ∀ b : ℝ, 0 < b → b < 0.4 → mapRate b (g b) < 1 →
    ∀ᶠ k : ℕ in atTop,
      let n := ⌊ramseyTarget k⌋₊
      let m := k.choose 2
      let I := (univ : Finset (Fin n)).powersetCard k
      let p := 10 * log (m : ℝ) / m
      let D := ⌈300 * log (m : ℝ)⌉₊
      let r := mapRate b (g b)
      let h := ⌈5 * log (m : ℝ) / (-log r)⌉₊
      let H := 1 + D*h
      (((n-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^m < b →
      (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤ 1 / (2 : ℝ) ^ ((k : ℝ)/8) →
      0 < p → p < 1/4 → 0 < D → 2 ≤ h → 10*H^2 ≤ m →
      (∀ s : ℕ, rootFactor m r s = if s < h then (1 : ℝ) / (m : ℝ)^5 else 1) →
      placementEstimate I pairsIn p h D H m b

theorem rate_pos {b : ℝ} (hb : 0 < b) : 0 < mapRate b (g b) := by
  have ht : 0 < exp 0.967 - 1 + g b := by
    linarith [add_one_le_exp 0.967, g_nonneg b]
  exact mul_pos hb (div_pos ht (by norm_num))

private theorem cap_degree {d m : ℕ} {b : ℝ} (hm : 2 ≤ m)
    (hd : (d : ℝ) * 2 / 2^m < b) : (d:ℝ) ≤ b * 2^(m-1) := by
  rw [div_lt_iff₀ (by positivity)] at hd
  have he : (2:ℝ)^m = 2^(m-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [he, ← mul_assoc] at hd
  linarith

theorem mass_of_fixed (hin : fixedInputs) : massInputs := by
  intro b hb hb' hr
  filter_upwards [eventually_ge_atTop 24, rare_verified (rate_pos hb) hr,
    pairCount_tendsto.eventually (tree_cutoffs (rate_pos hb) hr), hin b hb hb' hr]
    with k hk he hc ht
  dsimp only
  intro hd hov hp hp1 hD hh hH hf
  obtain ⟨hsmall,hh',_,hp'⟩ := hc
  have hfix := ht hd hov hp hp' hD hh' hsmall hf
  have hm : 2 ≤ k.choose 2 :=
    (by decide : 2 ≤ Nat.choose 24 2).trans (Nat.choose_le_choose 2 hk)
  refine ⟨he,pointed_of_placement _ _ hp hp1 hb hb' ?_ hm ?_ hh' ?_ hfix⟩
  · intro i hi
    rw [pairsIn_card, (mem_powersetCard.mp hi).2, ← Nat.choose_two_right]
  · exact le_trans (Nat.le_mul_of_pos_right _ hh) (le_trans (Nat.le_add_left _ _) hH)
  · intro u
    rw [pair_degree (by omega : 2 ≤ k) u]
    exact cap_degree hm hd

/-- Conditional on the fixed-placement joint probability bound. -/
theorem improvement_of_fixed (hin : fixedInputs) :
    ∀ᶠ k : ℕ in atTop, √2 / exp 1 * (√2)^k *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2.967) < (diagonalRamsey k : ℝ) :=
  proposed_lower (mass_of_fixed hin)

end Erdos77Bounds

#print axioms Erdos77Bounds.improvement_of_fixed
