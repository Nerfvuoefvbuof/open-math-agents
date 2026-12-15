import Degree
import Overlap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The overlap estimate at the proposed order

The integer part of the proposed graph order lies in the window of the
uniform overlap bound. The degree estimate supplies its other hypothesis.
-/

namespace Erdos77Bounds

open Real Filter Finset

/-- Explicit estimates including the error from rounding the order down. -/
theorem ramseyTarget_window {k : ℕ} (hk : 24 ≤ k) :
    k ≤ ⌊ramseyTarget k⌋₊ ∧
    (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ (⌊ramseyTarget k⌋₊ : ℝ) ∧
    (⌊ramseyTarget k⌋₊ : ℝ) ≤ 2 * k * 2 ^ ((k : ℝ)/2) := by
  have hk' : (24 : ℝ) ≤ k := by exact_mod_cast hk
  have hq : (4 : ℝ) ≤ 2 ^ ((k : ℝ)/2) := by
    calc
      4 = (2 : ℝ)^((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  have hroot : (√2)^k = (2 : ℝ) ^ ((k : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hsqrt : 1 ≤ √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlo : 1/3 ≤ √2 / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_three]
  have hhi : √2 / Real.exp 1 ≤ 1 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.exp_one_gt_two]
  let w := (k : ℝ) + Real.log k / 2 + Real.log (2 * Real.pi) / 2 - 2.967
  have hwlo : (k : ℝ) - 3 ≤ w := by
    unfold w
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ k by linarith),
      Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])]
  have hwhi : w ≤ 2*k := by
    unfold w
    linarith [Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) by linarith),
      Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity), Real.pi_le_four]
  have ht : ramseyTarget k = √2 / Real.exp 1 * 2 ^ ((k : ℝ)/2) * w := by
    unfold ramseyTarget
    rw [hroot]
  have hl : (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 + 1 ≤ ramseyTarget k := by
    rw [ht]
    calc
      _ ≤ 1/3 * 2 ^ ((k : ℝ)/2) * ((k : ℝ)-3) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hq)]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hlo (by positivity))
        hwlo (by linarith) (by positivity)
  have hfloor : (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ (⌊ramseyTarget k⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (ramseyTarget k)]
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ hfloor), hfloor, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) k)]
  · apply (Nat.floor_le (le_trans (by positivity) hl)).trans
    rw [ht]
    calc
      _ ≤ 1 * 2 ^ ((k : ℝ)/2) * (2 * (k : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hhi (by positivity))
          hwhi (by linarith) (by positivity)
      _ = _ := by ring

/-- At n = ⌊ramseyTarget k⌋ the sum over all proper overlaps of at least
three vertices is eventually at most 2^(-k/8). -/
theorem eventually_target_overlap :
    ∀ᶠ k : ℕ in atTop,
      (∑ j ∈ Ico 3 k, overlapTerm ⌊ramseyTarget k⌋₊ k j) ≤
        1 / (2 : ℝ) ^ ((k : ℝ)/8) := by
  have he : Real.exp (-(0.967 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  filter_upwards [eventually_ge_atTop 24, degree_eventually he,
    eventually_overlap_exponential] with k hk hd hs
  obtain ⟨hkn, hl, hu⟩ := ramseyTarget_window hk
  apply hs _ hkn _ hl hu
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hd
  linarith [Nat.cast_nonneg (α := ℝ) ((⌊ramseyTarget k⌋₊-2).choose (k-2))]

end Erdos77Bounds
