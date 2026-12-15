import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform upper estimate on the clique degree

For a prescribed order of the complete graph, count the k-cliques through
one edge. The factorial estimate keeps the constant in Stirling's formula.
The only analytic relaxation of the shifted power is 1 + x ≤ exp x.
-/

open Real Filter
namespace Erdos77Bounds

noncomputable def ramseyTarget (k : ℕ) : ℝ :=
  √2 / Real.exp 1 * (√2)^k *
    ((k : ℝ) + Real.log k / 2 + Real.log (2 * Real.pi) / 2 - 2.967)

private noncomputable def degreeShift (k : ℕ) : ℝ :=
  Real.log k / 2 + Real.log (2 * Real.pi) / 2 - 0.967

private lemma degree_shift_nonneg {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ ((k-2 : ℕ) : ℝ) + degreeShift k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat, degreeShift]
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ k by linarith),
    Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])]

private lemma target_eq {k : ℕ} (hk : 4 ≤ k) :
    ramseyTarget k =
      (√2)^(k+1) * ((((k-2 : ℕ) : ℝ) + degreeShift k) / Real.exp 1) := by
  rw [ramseyTarget, degreeShift, pow_succ, Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_ofNat]
  ring

private lemma degree_power {k : ℕ} (hk : 4 ≤ k) :
    ((√2)^(k+1))^(k-2) * 2 = (2 : ℝ)^(k.choose 2) := by
  have h₂ : (k+1)*(k-2) + 2 = 2*(k.choose 2) := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
    have h1 : k * (k-1) = k*k-k := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hkk : k*4 ≤ k*k := Nat.mul_le_mul_left k hk
    rw [Nat.mul_sub_left_distrib, Nat.add_mul, one_mul]
    omega
  calc
    _ = (√2)^((k+1)*(k-2)+2) := by
      rw [pow_add _ ((k+1)*(k-2)) 2, pow_mul, Real.sq_sqrt (by norm_num)]
    _ = _ := by rw [h₂, pow_mul, Real.sq_sqrt (by norm_num)]

private lemma degree_stirling {j : ℕ} {B : ℝ} (hj : 0 < j) (ha : 0 ≤ (j : ℝ) + B) :
    (((j : ℝ) + B) / exp 1)^j ≤
      (exp B / √(2 * π * j)) * (j.factorial : ℝ) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hs : 0 < √(2 * π * j) := by positivity
  have h1 : 0 ≤ B / (j : ℝ) + 1 := by
    rw [← div_self hj'.ne', ← add_div]
    exact div_nonneg (by linarith) hj'.le
  have hpow : (B / (j : ℝ) + 1)^j ≤ exp B := by
    have h := pow_le_pow_left₀ h1 (Real.add_one_le_exp _) j
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hj'.ne'] at h
    exact h
  calc
    _ = ((B / (j : ℝ) + 1) * ((j : ℝ) / exp 1))^j := by
      congr 1
      field_simp
      ring
    _ ≤ exp B * ((j : ℝ) / exp 1)^j := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (exp B / √(2 * π * j)) * (√(2 * π * j) * ((j : ℝ) / exp 1)^j) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Stirling.le_factorial_stirling j) (by positivity)

private lemma degree_constant {k : ℕ} (hk : 4 ≤ k) :
    exp (degreeShift k) / √(2 * π * ((k-2 : ℕ) : ℝ)) =
      exp (-(0.967 : ℝ)) * √((k : ℝ) / ((k : ℝ)-2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hk2 : 0 < (k : ℝ) - 2 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs : 0 < √(2 * π) := by positivity
  have hs' : 0 < √((k : ℝ) - 2) := by positivity
  rw [degreeShift, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    ← Real.log_sqrt hk0.le, ← Real.log_sqrt hp.le, Real.exp_log (by positivity),
    Real.exp_log hs, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat,
    Real.sqrt_mul hp.le, Real.sqrt_div hk0.le]
  field_simp

/-- The finite estimate keeps the residual factor √(k/(k−2)). -/
theorem degree_finite {k : ℕ} (hk : 4 ≤ k) :
    (((⌊ramseyTarget k⌋₊-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^(k.choose 2) ≤
      Real.exp (-(0.967 : ℝ)) * √((k : ℝ) / ((k : ℝ)-2)) := by
  let n := ⌊ramseyTarget k⌋₊-2
  let j := k-2
  have hj : 0 < j := by unfold j; omega
  have ha : 0 ≤ (j : ℝ) + degreeShift k := degree_shift_nonneg hk
  have hn : (n : ℝ) ≤ ramseyTarget k := by
    have hn' : (n : ℝ) ≤ (⌊ramseyTarget k⌋₊ : ℝ) := by
      exact_mod_cast (show n ≤ ⌊ramseyTarget k⌋₊ from Nat.sub_le _ _)
    apply hn'.trans (Nat.floor_le _)
    rw [target_eq hk]
    exact mul_nonneg (by positivity) (div_nonneg ha (exp_pos 1).le)
  have hchoose : (j.factorial : ℝ) * (n.choose j : ℝ) ≤ (n : ℝ)^j := by
    have hh := Nat.descFactorial_le_pow n j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
    exact_mod_cast hh
  rw [← degree_constant hk, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < j.factorial by positivity)
  calc
    _ = ((j.factorial : ℝ) * (n.choose j : ℝ)) * 2 := by unfold n j; ring
    _ ≤ (ramseyTarget k)^j * 2 := mul_le_mul_of_nonneg_right
      (hchoose.trans (pow_le_pow_left₀ (by positivity) hn j)) (by norm_num)
    _ = ((((j : ℝ) + degreeShift k) / exp 1)^j) * 2^(k.choose 2) := by
      rw [target_eq hk, mul_pow, ← degree_power hk]
      unfold j
      ring
    _ ≤ (exp (degreeShift k) / √(2 * π * j)) * (j.factorial : ℝ) * 2^(k.choose 2) :=
      mul_le_mul_of_nonneg_right (degree_stirling hj ha) (by positivity)
    _ = _ := by unfold j; ring

/-- Every fixed upper bound above exp(−0.967) holds eventually. -/
theorem degree_eventually {b : ℝ} (hb : Real.exp (-(0.967 : ℝ)) < b) :
    ∀ᶠ k : ℕ in atTop,
      (((⌊ramseyTarget k⌋₊-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^(k.choose 2) < b := by
  let a := Real.exp (-(0.967 : ℝ))
  have ha : 0 < a := exp_pos _
  have hratio : 1 < b / a := (one_lt_div ha).mpr hb
  have hgap : 0 < (b / a)^2 - 1 := by nlinarith
  have hbig : ∀ᶠ k : ℕ in atTop, 2 * (b/a)^2 / ((b/a)^2-1) < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop 4, hbig] with k hk hk'
  apply lt_of_le_of_lt (degree_finite hk)
  change a * √((k : ℝ) / ((k : ℝ)-2)) < b
  rw [mul_comm, ← lt_div_iff₀ ha, Real.sqrt_lt' (by linarith : 0 < b/a)]
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ (by linarith : 0 < (k:ℝ)-2)]
  linarith [(div_lt_iff₀ hgap).mp hk']

end Erdos77Bounds

#print axioms Erdos77Bounds.degree_finite
#print axioms Erdos77Bounds.degree_eventually
