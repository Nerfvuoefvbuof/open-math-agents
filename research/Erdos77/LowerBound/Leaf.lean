import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging priorities and minimum weights in a leaf of a witness tree

The real parameter a measures the expected number of competing cliques at a
prescribed label before imposing the minimum-weight condition. These are
analytic estimates only. No combinatorial or probabilistic existence
assertion about Ramsey colourings is needed below.
-/

namespace Erdos77Bounds

open Real MeasureTheory

/-- The priority average, integrated over a uniform weight parameter. -/
noncomputable def g (a : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Real.exp (-(a * r * t))

private noncomputable def kernel (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (-(z * t))

@[fun_prop] private theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t : ℝ => Real.exp (-(z * t))) (by unfold Function.uncurry; fun_prop) 0 1

private theorem kernel_nonneg (z : ℝ) : 0 ≤ kernel z :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => (Real.exp_pos _).le

private theorem kernel_antitone : Antitone kernel := by
  intro x y hxy
  unfold kernel
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hxy ht.1))

theorem g_nonneg (a : ℝ) : 0 ≤ g a :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun r => kernel_nonneg (a * r)

theorem g_antitone : Antitone g := by
  intro x y hxy
  change (∫ r in (0 : ℝ)..1, kernel (y * r)) ≤ ∫ r in (0 : ℝ)..1, kernel (x * r)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((kernel_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((kernel_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  intro r hr
  exact kernel_antitone (mul_le_mul_of_nonneg_right hxy hr.1)

@[simp] theorem g_zero : g 0 = 1 := by
  simp [g]

theorem g_le_one {a : ℝ} (ha : 0 ≤ a) : g a ≤ 1 :=
  (g_antitone ha).trans_eq g_zero

/-- Scaling the available fraction of cliques amounts to shortening an
integration interval. This works for every real intensity. -/
theorem mul_g_le (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x * g (a * x) ≤ g a := by
  have hchange : x * g (a * x) = ∫ r in (0 : ℝ)..x, kernel (a * r) := by
    simpa only [smul_eq_mul, mul_zero, mul_one, ← mul_assoc, g, kernel] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun r => kernel (a * r)) x)
  rw [hchange]
  change _ ≤ ∫ r in (0 : ℝ)..1, kernel (a * r)
  exact intervalIntegral.integral_mono_interval le_rfl hx hx1
    (Filter.Eventually.of_forall fun r => kernel_nonneg (a * r))
    ((kernel_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)

private noncomputable def poly (b c d e x : ℝ) : ℝ :=
  1 - b * x + c * x^2 - d * x^3 + e * x^4

private theorem avg_linear (x : ℝ) :
    (∫ u in (0 : ℝ)..1, x * u) = x / 2 := by
  rw [intervalIntegral.integral_const_mul x (fun u : ℝ => u), integral_id]
  ring

private theorem poly_average (b c d e x : ℝ) :
    (∫ u in (0 : ℝ)..1, poly b c d e (x * u)) =
      poly (b / 2) (c / 3) (d / 4) (e / 5) x := by
  unfold poly
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [mul_pow, intervalIntegral.integral_const_mul, integral_pow, avg_linear,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Multiplication by the fourth partial sum for exp x proves the upper
bound for exp (-x) directly. The product is 1 + x⁶/72 + x⁸/576. -/
private theorem exp_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ poly 1 (1 / 2) (1 / 6) (1 / 24) x := by
  have hpos : 0 < 1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24 := by positivity
  have hsum : 1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx 5
  rw [Real.exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le hpos hsum).trans ?_
  apply (div_le_iff₀ hpos).mpr
  unfold poly
  linarith [show 0 ≤ x^6 by positivity, show 0 ≤ x^8 by positivity]

private theorem poly_bounds (a b c d e : ℝ) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-(a * r * t)) ≤ poly b c d e (a * r * t)) →
    g a ≤ poly (b / 2 / 2) (c / 3 / 3) (d / 4 / 4) (e / 5 / 5) a := by
  intro h
  rw [← poly_average]
  change (∫ r in (0 : ℝ)..1, kernel (a * r)) ≤ _
  apply intervalIntegral.integral_mono_on zero_le_one
    ((kernel_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by unfold poly; fun_prop) _ _)
  intro r hr
  rw [← poly_average]
  unfold kernel
  exact intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold poly; fun_prop) _ _) (h r hr)

/-- An upper bound obtained by integrating a pointwise quartic twice. -/
theorem g_quartic {a : ℝ} (ha : 0 ≤ a) :
    g a ≤ 1 - a / 4 + a^2 / 18 - a^3 / 96 + a^4 / 600 := by
  have h := poly_bounds a 1 (1/2) (1/6) (1/24) fun r hr t ht =>
    exp_quartic (mul_nonneg (mul_nonneg ha hr.1) ht.1)
  exact h.trans_eq (by unfold poly; ring)

theorem g_linear (a : ℝ) : 1 - a / 4 ≤ g a := by
  have h (z : ℝ) : 1 - z / 2 ≤ kernel z := by
    calc
      1 - z / 2 = ∫ t in (0 : ℝ)..1, 1 - z * t := by
        rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
        simp only [avg_linear, intervalIntegral.integral_const,
          smul_eq_mul]
        ring
      _ ≤ kernel z := by
        unfold kernel
        apply intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro t _
        linarith [Real.add_one_le_exp (-(z * t))]
  calc
    1 - a / 4 = ∫ r in (0 : ℝ)..1, 1 - a * r / 2 := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      simp only [intervalIntegral.integral_div, avg_linear, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ g a := by
      change _ ≤ ∫ r in (0 : ℝ)..1, kernel (a * r)
      exact intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((kernel_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        fun r _ => h (a * r)

private theorem weighted_change (a : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ w in (0 : ℝ)..1, (m : ℝ) * (1 - w)^(m-1) * kernel (a * (1 - w)^m)) = g a := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ => x^m) (f' := fun x : ℝ => (m : ℝ) * x^(m-1))
    (g := fun z => kernel (a * z)) (fun x _ => hasDerivAt_pow m x)
    (by fun_prop) (kernel_continuous.comp (continuous_const.mul continuous_id))
  simp only [Function.comp_apply, zero_pow hm.ne', one_pow] at h
  rw [intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => (m : ℝ) * x^(m-1) * kernel (a * x^m)) 1, sub_self, sub_zero]
  refine Eq.trans ?_ h
  exact intervalIntegral.integral_congr fun x _ => mul_comm _ _

/-- The density of the minimum of m independent uniform weights is
m(1−w)^(m−1). Substituting r=(1−w)^m and using the decreasing priority
average gives an upper bound independent of m. -/
theorem weight_average_le_g {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m) :
    (∫ w in (0 : ℝ)..1, (m : ℝ) * (1 - w)^(m-1) *
      ∫ t in (0 : ℝ)..1, Real.exp (-(a * (1 - w)^(m-1) * t))) ≤ g a := by
  change (∫ w in (0 : ℝ)..1, (m : ℝ) * (1 - w)^(m-1) * kernel (a * (1 - w)^(m-1))) ≤ _
  rw [← weighted_change a hm]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop
  intro w hw
  have hw0 := sub_nonneg.mpr hw.2
  refine mul_le_mul_of_nonneg_left (kernel_antitone (mul_le_mul_of_nonneg_left ?_ ha))
    (by positivity)
  exact pow_le_pow_of_le_one hw0 (sub_le_self 1 hw.1) (Nat.sub_le _ _)

private theorem average_sub_one {f h j : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hj : Continuous j)
    (hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x + h x - 1 ≤ j x) :
    (∫ x in (0 : ℝ)..1, f x) + (∫ x in (0 : ℝ)..1, h x) - 1 ≤
      ∫ x in (0 : ℝ)..1, j x := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (((hf.add hh).sub continuous_const).intervalIntegrable _ _)
    (hj.intervalIntegrable _ _) hpt
  change (∫ u in (0 : ℝ)..1, f u + h u - 1) ≤ ∫ u in (0 : ℝ)..1, j u at hmono
  rw [intervalIntegral.integral_sub,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  · exact hmono
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem kernel_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    kernel x + kernel y - 1 ≤ kernel (x+y) := by
  unfold kernel
  refine average_sub_one (by fun_prop) (by fun_prop) (by fun_prop) ?_
  intro t ht
  rw [add_mul, neg_add, Real.exp_add]
  have hx' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx ht.1))
  have hy' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy ht.1))
  linarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

/-- Increasing the intensity by b decreases the factor by at most b/4. -/
theorem g_shift {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : g a - b / 4 ≤ g (a+b) := by
  have h : g a + g b - 1 ≤ g (a+b) := by
    change (∫ r in (0 : ℝ)..1, kernel (a * r)) + (∫ r in (0 : ℝ)..1, kernel (b * r)) - 1 ≤
      ∫ r in (0 : ℝ)..1, kernel ((a+b)*r)
    refine average_sub_one (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro r hr
    rw [add_mul]
    exact kernel_add (mul_nonneg ha hr.1) (mul_nonneg hb hr.1)
  linarith [g_linear b]

/-- A uniform error bound for replacing one nonnegative intensity by another. -/
theorem g_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |g a - g b| ≤ |a-b| / 4 := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (g_antitone hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := g_shift ha (sub_nonneg.mpr hab)
    rw [show a + (b - a) = b by ring] at h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (g_antitone hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    have h := g_shift hb (sub_nonneg.mpr hba)
    rw [show b + (a - b) = a by ring] at h
    linarith

end Erdos77Bounds

#print axioms Erdos77Bounds.g_nonneg
#print axioms Erdos77Bounds.g_le_one
#print axioms Erdos77Bounds.g_linear
#print axioms Erdos77Bounds.g_quartic
#print axioms Erdos77Bounds.mul_g_le
#print axioms Erdos77Bounds.weight_average_le_g
#print axioms Erdos77Bounds.g_lipschitz
