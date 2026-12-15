import TreeCost

/-!
# Uniform cutoffs for the trace and its root

The rounded height is the first integer where the geometric factor falls
to m⁻⁵. For any fixed rate strictly between zero and one, the product of
the two rounded logarithmic cutoffs is eventually smaller than m.
-/

namespace Erdos77Bounds
open Real Filter
open scoped Topology

/-- The equality case belongs to the larger trees, including when the
unrounded height happens to be an integer. -/
theorem rootFactor_cutoff {r m : ℝ} (hr : 0 < r) (hr' : r < 1) (hm : 0 < m) (s : ℕ) :
    rootFactor m r s =
      if s < ⌈5 * Real.log m / (-Real.log r)⌉₊ then 1 / m^5 else 1 := by
  have ht : r^s ≤ 1 / m^5 ↔ ⌈5 * Real.log m / (-Real.log r)⌉₊ ≤ s := by
    rw [← Real.log_le_log_iff (pow_pos hr s) (by positivity : 0 < 1 / m^5),
      one_div, Real.log_inv, Real.log_pow, Real.log_pow, Nat.ceil_le,
      div_le_iff₀ (neg_pos.mpr (Real.log_neg hr hr'))]
    push_cast
    constructor <;> intro h <;> linarith
  by_cases hh : r^s ≤ 1 / m^5
  · rw [rootFactor, if_pos hh, if_neg (not_lt.mpr (ht.mp hh))]
  · rw [rootFactor, if_neg hh, if_pos (lt_of_not_ge (mt ht.mpr hh))]

/-- The constants may depend on the rate, while the cutoff works
simultaneously for every tree size. -/
theorem cutoffs {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      let p := 10 * Real.log (m : ℝ) / m
      let D := ⌈300 * Real.log (m : ℝ)⌉₊
      let h := ⌈5 * Real.log (m : ℝ) / (-Real.log r)⌉₊
      0 < p ∧ p < 1 ∧ 0 < D ∧ 0 < h ∧ 1 + D*h ≤ m ∧
        ∀ s : ℕ, rootFactor m r s = if s < h then (1 : ℝ) / (m : ℝ)^5 else 1 := by
  have hden : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr')
  let a : ℝ := 5 / (-Real.log r)
  let C : ℝ := 1 + 301 * (a+1)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < C := by unfold C; positivity
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => Real.log (m : ℝ)^2 / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < 1/C))] with m hm hl hs
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hl' : 0 < Real.log (m : ℝ) := lt_of_lt_of_le zero_lt_one hl
  have hsq : Real.log (m : ℝ) ≤ Real.log (m : ℝ)^2 := by nlinarith
  have hb : C * Real.log (m : ℝ)^2 < m := by
    have h := (div_lt_div_iff₀ hm' hc).mp hs
    linarith
  dsimp only
  refine ⟨by positivity, ?_, Nat.ceil_pos.mpr (by positivity), Nat.ceil_pos.mpr
    (by positivity), ?_, rootFactor_cutoff hr hr' hm'⟩
  · rw [div_lt_iff₀ hm', one_mul]
    have hc10 : 10 ≤ C := by unfold C; linarith
    nlinarith [mul_le_mul_of_nonneg_right hc10 (sq_nonneg (Real.log (m : ℝ)))]
  · have hD : (⌈300 * Real.log (m : ℝ)⌉₊ : ℝ) ≤ 301 * Real.log (m : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 300 * Real.log (m : ℝ))]
    have hh : (⌈5 * Real.log (m : ℝ) / (-Real.log r)⌉₊ : ℝ) ≤
        (a+1) * Real.log (m : ℝ) := by
      have h := Nat.ceil_lt_add_one (by positivity :
        0 ≤ 5 * Real.log (m : ℝ) / (-Real.log r))
      rw [mul_div_right_comm] at h ⊢
      unfold a
      linarith
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    apply le_trans _ hb.le
    apply (add_le_add (hl.trans hsq) (mul_le_mul hD hh (by positivity) (by positivity))).trans
    unfold C
    exact le_of_eq (by ring)

end Erdos77Bounds
