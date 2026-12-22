import Crossing
import IterBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A range of forbidden ratios for two positive dual deficits. -/
open Filter SimpleGraph
noncomputable section
namespace RamseyGrowth

theorem numeric_low : 0.34657359 ≤ lowRate := by
  apply le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge rate_top)
  filter_upwards [eventually_ge_atTop 5] with n hn
  have h := Erdos77Bounds.root_lower hn
  rw [root_eq_exp (by omega : 0 < n)] at h
  have est := (Real.log_le_iff_le_exp (by positivity : 0 < Real.sqrt 2)).mpr h.le
  rw [Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2)] at est
  unfold logRate
  linarith [Real.log_two_gt_d9]

theorem numeric_high : highRate ≤ 1.1336452002 := by
  by_contra! hu
  obtain ⟨b,hb,hlt⟩ := exists_between hu
  have ev := IterRamsey.above (Real.exp_lt_exp.mpr hb)
  have u : highRate ≤ b := by
    apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le rate_bot)
    filter_upwards [ev,eventually_gt_atTop 0] with n hn hp
    have h := hn.2
    rw [root_eq_exp hp] at h
    exact Real.exp_le_exp.mp h
  exact hlt.not_ge u

def SmallHalf (C d n : ℕ) : Prop :=
  diagonalRamsey n ≤ C*n^d*diagonalRamsey ((n+1)/2)

theorem small_half_forbidden {C : ℕ} (hc : 0 < C) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, SmallHalf C d k → ∀ l : ℕ,
      1636*k ≤ 1000*l → l ≤ 2*k → ¬ SmallHalf C d l := by
  have gap : (0.3057:ℝ) * highRate < lowRate := by
    linarith [numeric_high,numeric_low]
  obtain ⟨K,hK⟩ := eventually_atTop.mp (separate_orders (by norm_num) gap (Nat.mul_pos hc hc) (d+d))
  filter_upwards [eventually_gt_atTop K] with k hk
  intro h l h₁ h₂ h'
  have rel : k ≤ l := by omega
  have aux : (((k+1)/2:ℕ):ℝ) ≤ 0.3057*l+3 := by
    have t : 10000*((k+1)/2) ≤ 3057*l + 30000 := by omega
    have t' : 10000*((((k+1)/2:ℕ)):ℝ) ≤ 3057*l + 30000 := by exact_mod_cast t
    linarith
  apply (hK l (by omega) ((k+1)/2) (by omega) aux).not_ge
  calc
    _ ≤ C*l^d*diagonalRamsey ((l+1)/2) := h'
    _ ≤ C*l^d*diagonalRamsey k :=
      Nat.mul_le_mul_left _ (diagonal_mono (by omega))
    _ ≤ C*l^d*(C*l^d*diagonalRamsey ((k+1)/2)) :=
      Nat.mul_le_mul_left _ (le_trans h (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left rel d))))
    _ = _ := by rw [pow_add]; ring

theorem deficit_flat {α : ℝ} {k : ℕ} (h : EighthFailure α k) :
    SmallHalf 25 1 k := by
  obtain ⟨j,N,G,hj,hh,_,hg,hn,hbad⟩ := h
  unfold SmallHalf
  rw [pow_one]
  exact (single_obstruction hj hh hg (by simpa using hn) hbad).trans
    (Nat.mul_le_mul_left _ (diagonal_mono (by omega)))

theorem deficit_forbidden :
    ∀ᶠ k : ℕ in atTop, ∀ α : ℝ, EighthFailure α k → ∀ l : ℕ,
      1636*k ≤ 1000*l → l ≤ 2*k → ∀ β : ℝ, ¬ EighthFailure β l := by
  filter_upwards [small_half_forbidden (by decide : 0 < 25) 1] with k hk
  exact fun _ h l h₁ h₂ _ h' => hk (deficit_flat h) l h₁ h₂ (deficit_flat h')
end RamseyGrowth
