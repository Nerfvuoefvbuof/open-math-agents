import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the aggregate risk of overlapping tests

Absorb the exponential cost of the background law and the full path
count into a single power. The remaining polynomial costs fit into
the uniform overlap budget.
-/

namespace Erdos77Bounds

theorem risk_budget {m δ : ℝ} {H : ℕ} (hm : 24 ≤ m) (hd : 0 ≤ δ)
    (h : m^30 * (m^13)^H * δ ≤ 1) :
    Real.exp (H:ℝ)*9*(4*m^10)*δ +
      m*m^2 * δ * (Real.exp (H:ℝ)*9*(8*m^10)) +
      m*(Real.exp (H:ℝ)*9*(16*m^20)*δ) +
      Real.exp (H:ℝ)*9*m*δ*(8*m^11)^H ≤ 5/m := by
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hA : 1 ≤ (8*m^11)^H := one_le_pow₀ (by linarith [one_le_pow₀ hm1 (n := 11)])
  have he : Real.exp (H:ℝ) * (8*m^11)^H ≤ (m^13)^H := by
    rw [← mul_one (H:ℝ), Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ 3 * (8*m^11) :=
        mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
      _ = 24 * m^11 := by ring
      _ ≤ m^2 * m^11 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  let W := Real.exp (H:ℝ) * δ * (8*m^11)^H
  have hw : 0 ≤ W := by unfold W; positivity
  have hw1 : Real.exp (H:ℝ) * δ ≤ W := le_mul_of_one_le_right (by positivity) hA
  have hw2 : m^30 * W ≤ 1 := by
    apply le_trans _ h
    unfold W
    rw [mul_right_comm (Real.exp (H:ℝ)) δ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hd
  have hpoly : 36*m^10 + 72*m^13 + 144*m^21 + 9*m ≤ m^29 := by
    have h10 := pow_le_pow_right₀ hm1 (by decide : 10 ≤ 21)
    have h13 := pow_le_pow_right₀ hm1 (by decide : 13 ≤ 21)
    have h1 : m ≤ m^21 := (pow_one m).symm.trans_le
      (pow_le_pow_right₀ hm1 (by decide : 1 ≤ 21))
    have h8 : 261 ≤ m^8 := (show 261 ≤ m^2 by nlinarith).trans
      (pow_le_pow_right₀ hm1 (by decide : 2 ≤ 8))
    calc
      _ ≤ 261*m^21 := by linarith
      _ ≤ m^8 * m^21 := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by ring
  calc
    _ = (36*m^10 + 72*m^13 + 144*m^21) * (Real.exp (H:ℝ) * δ) + 9*m*W := by
      unfold W
      ring
    _ ≤ (36*m^10 + 72*m^13 + 144*m^21) * W + 9*m*W :=
      add_le_add_left (mul_le_mul_of_nonneg_left hw1 (by positivity)) _
    _ = (36*m^10 + 72*m^13 + 144*m^21 + 9*m) * W := (add_mul _ _ _).symm
    _ ≤ m^29 * W := mul_le_mul_of_nonneg_right hpoly hw
    _ ≤ 5/m := by
      rw [le_div_iff₀ hm0, mul_right_comm, ← pow_succ]
      exact hw2.trans (by norm_num)

end Erdos77Bounds

#print axioms Erdos77Bounds.risk_budget
