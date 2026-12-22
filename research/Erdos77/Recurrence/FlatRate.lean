import Obstruction

/-! A polynomial comparison at separated orders forces a gap between limiting rates. -/
open SimpleGraph Finset Filter
noncomputable section
namespace RamseyGrowth

def logRate (n : ℕ) := a n / n
def lowRate := liminf logRate atTop
def highRate := limsup logRate atTop

theorem rate_top : IsBoundedUnder (· ≤ ·) atTop logRate := by
  refine ⟨Real.log 4, ?_⟩
  change ∀ᶠ n in atTop, logRate n ≤ Real.log 4
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by simpa only [mul_comm] using a_upper n)

theorem rate_bot : IsBoundedUnder (· ≥ ·) atTop logRate :=
  by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ logRate n
    exact Eventually.of_forall fun n => div_nonneg (a_nn n) (Nat.cast_nonneg n)

theorem high_nonneg : 0 ≤ highRate :=
  le_limsup_of_le rate_top (fun b hb => by
    obtain ⟨n,hn⟩ := hb.exists
    exact (div_nonneg (a_nn n) (Nat.cast_nonneg n)).trans hn)

theorem global_line {b : ℝ} (hb : highRate < b) :
    ∃ C : ℝ, ∀ m : ℕ, a m ≤ b*m + C := by
  have bp : 0 ≤ b := high_nonneg.trans hb.le
  have ev : ∀ᶠ m in atTop, logRate m < b := eventually_lt_of_limsup_lt hb rate_top
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ev.and (eventually_gt_atTop 0))
  have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨N*Real.log 4, fun m => ?_⟩
  rcases le_total N m with h|h
  · obtain ⟨c,p⟩ := hN m h
    have e := (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp c
    exact e.le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) l4))
  · exact (a_upper _).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast h) l4).trans
      (le_add_of_nonneg_left (mul_nonneg bp (Nat.cast_nonneg _))))

theorem small_log (A B : ℝ) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A + B*Real.log n < ε*n := by
  have c : Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have f := c.add (l.const_mul B)
  simp only [mul_zero,add_zero] at f
  filter_upwards [f.eventually (gt_mem_nhds hp),eventually_gt_atTop 0] with n hn hp'
  change A/(n:ℝ) + B*(Real.log n/(n:ℝ)) < ε at hn
  rw [← mul_div_assoc, ← add_div] at hn
  exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn

theorem separate_orders {α : ℝ} (ha : 0 < α) (hgap : α * highRate < lowRate)
    {C : ℕ} (hc : 0 < C) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ α*n + 3 →
      C*n^d*diagonalRamsey m < diagonalRamsey n := by
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀ ha).mpr
    (show highRate*α < lowRate by rwa [mul_comm]))
  obtain ⟨e,he,he'⟩ := exists_between (show α*b < lowRate by
    rw [mul_comm]; exact (lt_div_iff₀ ha).mp hb')
  have bp := high_nonneg.trans hb.le
  obtain ⟨K,hK⟩ := global_line hb
  have lower : ∀ᶠ n in atTop, e < logRate n := eventually_lt_of_lt_liminf he' rate_bot
  filter_upwards [lower, small_log (Real.log C + 3*b + K) d (sub_pos.mpr he),
    eventually_gt_atTop 0] with n hn hu hn'
  intro m hm hmn
  have hR : 0 < diagonalRamsey m := hm.trans_le (le_diagonal m)
  have hR' : 0 < diagonalRamsey n := hn'.trans_le (le_diagonal n)
  have hl := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn
  have smaller := (hK m).trans (add_le_add (mul_le_mul_of_nonneg_left hmn bp) le_rfl)
  have cmp : Real.log C + d*Real.log n + a m < a n := by linarith
  have cast : (C:ℝ)*n^d*diagonalRamsey m < (diagonalRamsey n:ℝ) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    exact cmp
  exact_mod_cast cast

end RamseyGrowth
