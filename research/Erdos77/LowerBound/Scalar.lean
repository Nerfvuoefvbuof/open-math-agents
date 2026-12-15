import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A scalar estimate for the proposed leaf-count bound

The statements here concern only real numbers. They certify no probabilistic
or graph-theoretic part of the argument.
-/

namespace Erdos77Bounds

theorem scalar_interval :
    0.38 < Real.exp (-(0.967 : ℝ)) ∧ Real.exp (-(0.967 : ℝ)) < 0.4 := by
  have hlo : (1.0165 : ℝ)^2 ≤ Real.exp 0.033 := by
    rw [show (0.033 : ℝ) = 0.0165 + 0.0165 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 0.0165]
  have hhi : Real.exp 0.033 ≤ 1 / (1 - 0.033) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  rw [show -(0.967 : ℝ) = 0.033 - 1 by norm_num, Real.exp_sub]
  constructor
  · apply (lt_div_iff₀ (Real.exp_pos 1)).mpr
    linarith [Real.exp_one_lt_d9]
  · apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    linarith [Real.exp_one_gt_d9]

theorem scalar_margin :
    let a := Real.exp (-(0.967 : ℝ))
    1 - a * (a / 4 - a^2 / 18 + a^3 / 96 - a^4 / 600) < 0.967 := by
  let a := Real.exp (-(0.967 : ℝ))
  have ha : 0.38 < a := scalar_interval.1
  have hb : a < 0.4 := scalar_interval.2
  have h₀ : 0 < a := by linarith
  have h₁ : 0.0869 < a / 4 - a^2 / 18 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le)]
  have h₂ : 0 ≤ a^3 / 96 - a^4 / 600 := by
    have h := mul_nonneg (show 0 ≤ a^3 by positivity)
      (show 0 ≤ (1:ℝ)/96 - a/600 by linarith)
    linarith
  have h₃ : 0.0869 < a / 4 - a^2 / 18 + a^3 / 96 - a^4 / 600 := by linarith
  change 1 - a * (a / 4 - a^2 / 18 + a^3 / 96 - a^4 / 600) < 0.967
  linarith [mul_lt_mul_of_pos_left h₃ h₀]

end Erdos77Bounds

#print axioms Erdos77Bounds.scalar_interval
#print axioms Erdos77Bounds.scalar_margin
