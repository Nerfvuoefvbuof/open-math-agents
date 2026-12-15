import IntegratedThinning

/-!
# Strict minima on a finite grid

Conditioning on grid cell r at a free label, the chance that another
variable has strictly greater weight is 1−p(r+1)/M. The corresponding
weighted sum is a right-endpoint approximation from below, so it needs
no tie correction.
-/

namespace Erdos77Bounds

open Finset MeasureTheory

/-- Multiplying by z converts the priority average to an integral over
the shorter interval from zero to z. -/
theorem leafKernel_scaled_mono (a : ℝ) {z u : ℝ} (hz : 0 ≤ z) (hu : z ≤ u) :
    z * leafKernel (a*z) ≤ u * leafKernel (a*u) := by
  have he (x : ℝ) : x * leafKernel (a*x) =
      ∫ t in (0:ℝ)..x, Real.exp (-(a*t)) := by
    simpa only [leafKernel, smul_eq_mul, mul_zero, mul_one, ← mul_assoc] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
        (fun t => Real.exp (-(a*t))) x)
  rw [he, he]
  exact intervalIntegral.integral_mono_interval le_rfl hz hu
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

variable {M m : ℕ} {p a : ℝ}

/-- Right endpoints for a nonnegative decreasing integrand. -/
theorem grid_right_sum (hM : 0 < M) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ f t)
    (hd : AntitoneOn f (Set.Icc (0:ℝ) 1)) :
    (∑ r : Fin M, p / M * f (p * ((r.val:ℝ)+1) / M)) ≤
      ∫ t in (0:ℝ)..1, f t := by
  let x (r : ℕ) := p * r / M
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hx : Monotone x := fun _ _ h =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hp) hM'.le
  have h0 : x 0 = 0 := by simp [x]
  have hend : x M = p := mul_div_cancel_right₀ p hM'.ne'
  have hstep (r : ℕ) : x (r+1) - x r = p / M := by
    unfold x
    push_cast
    ring
  have hpiece (r : ℕ) (hr : r ∈ range M) :
      p / M * f (x (r+1)) ≤ ∫ t in x r..x (r+1), f t := by
    have hrM : r+1 ≤ M := mem_range.mp hr
    have hlo : 0 ≤ x r := h0.symm.trans_le (hx (Nat.zero_le _))
    have hhi : x (r+1) ≤ 1 := (hx hrM).trans (hend.trans_le hp1)
    have hmid : x r ≤ x (r+1) := hx (Nat.le_succ _)
    have hc : (∫ _ in x r..x (r+1), f (x (r+1))) ≤ ∫ t in x r..x (r+1), f t := by
      apply intervalIntegral.integral_mono_on hmid
        (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      intro t ht
      exact hd ⟨hlo.trans ht.1, ht.2.trans hhi⟩ ⟨hlo.trans hmid,hhi⟩ ht.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, hstep] at hc
  have hsum := sum_le_sum hpiece
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := x)
    (fun _ _ => hf.intervalIntegrable _ _), h0, hend] at hsum
  have htail : 0 ≤ ∫ t in p..1, f t :=
    intervalIntegral.integral_nonneg hp1 fun t ht => hn t ⟨hp.trans ht.1, ht.2⟩
  have hfull := (le_add_of_nonneg_right htail : (∫ t in (0:ℝ)..p, f t) ≤ _).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => p / M * f (p * ((r:ℝ)+1) / M))]
  simpa only [x, Nat.cast_add, Nat.cast_one] using hsum.trans hfull

theorem grid_leaf_integral (hM : 0 < M) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hm : 0 < m)
    (ha : 0 ≤ a) :
    (∑ r : Fin M, (p / M) * (1-p*((r.val:ℝ)+1)/M)^(m-1) *
      leafKernel (a*(1-p*((r.val:ℝ)+1)/M)^(m-1))) ≤ g a / m := by
  let f (t : ℝ) := (1-t)^(m-1) * leafKernel (a*(1-t)^(m-1))
  have hf : Continuous f := by unfold f; fun_prop
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ f t :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (leafKernel_nonneg _)
  have hd : AntitoneOn f (Set.Icc (0:ℝ) 1) := by
    intro u hu t ht hut
    have h0 := sub_nonneg.mpr ht.2
    exact leafKernel_scaled_mono a (pow_nonneg h0 _)
      (pow_le_pow_left₀ h0 (sub_le_sub_left hut 1) _)
  have hs := grid_right_sum hM hp hp1 f hf hn hd
  have hint : (∫ t in (0:ℝ)..1, f t) ≤ g a / m := by
    rw [le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ)), mul_comm,
      ← intervalIntegral.integral_const_mul]
    simpa only [f, leafKernel, ← mul_assoc] using weight_average_le_g ha hm
  simpa only [f, ← mul_assoc] using hs.trans hint

theorem grid_min_integral (hM : 0 < M) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hm : 0 < m) :
    (∑ r : Fin M, (p / M) * (1-p*((r.val:ℝ)+1)/M)^(m-1)) ≤ 1 / (m:ℝ) := by
  simpa [leafKernel] using grid_leaf_integral hM hp hp1 hm (le_refl (0:ℝ))

end Erdos77Bounds

#print axioms Erdos77Bounds.grid_leaf_integral
#print axioms Erdos77Bounds.grid_min_integral
