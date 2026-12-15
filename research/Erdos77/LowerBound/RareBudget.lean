import Events
import Proposed

/-!
# Absorbing all three exceptional-event counts

An exponentially small codegree ratio and overlap sum dominate the
subexponential cost of summing over the short cycle lengths.
-/

open Real Filter Finset
open scoped Topology
namespace Erdos77Bounds
noncomputable section

def rareBudget (m : ℝ) (H : ℕ) (δ : ℝ) :=
  6/m^60 + 12*m^20*δ + m*(3*δ*(4*m^11)^H)

theorem budget_le {m δ : ℝ} {H : ℕ} (hm : 24 ≤ m) (hd : 0 ≤ δ)
    (h : m^30 * (m^13)^H * δ ≤ 1) :
    rareBudget m H δ ≤ 1/m^4 := by
  have hm1 : 1 ≤ m := by linarith
  have hp : 0 < m := by linarith
  have h1 := (one_le_pow₀ (one_le_pow₀ hm1 (n := 13)) (n := H))
  have h2 : m^25 * δ ≤ 1 := by
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_right _ hd
    exact (pow_le_pow_right₀ hm1 (by decide : 25 ≤ 30)).trans
      (le_mul_of_one_le_right (by positivity) h1)
  have h3 : m^6 * (4*m^11)^H * δ ≤ 1 := by
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_right _ hd
    apply mul_le_mul (pow_le_pow_right₀ hm1 (by decide : 6 ≤ 30)) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [show (13:ℕ) = 2+11 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have ha : 6/m^60 ≤ 6/m^5 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hm1 (by decide))
  have hb : 12*m^20*δ ≤ 12/m^5 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc : m*(3*δ*(4*m^11)^H) ≤ 3/m^5 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hd' : 6/m^5 + 12/m^5 + 3/m^5 ≤ 1/m^4 := by
    field_simp
    linarith
  exact (add_le_add (add_le_add ha hb) hc).trans hd'

theorem ratio_bound {k n : ℕ} (hk : 24 ≤ k) (hkn : k ≤ n)
    (hn : (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ n) :
    ((k-2 : ℕ) : ℝ) / ((n-2 : ℕ) : ℝ) ≤ 1 / 2 ^ ((k:ℝ)/8) := by
  have hk' : (24:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (24:ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hx : 8 * (2:ℝ) ^ ((k:ℝ)/8) ≤ 2 ^ ((k:ℝ)/2) := by
    rw [show (8:ℝ) = (2:ℝ) ^ (3:ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) k),
    show 0 < (2:ℝ)^((k:ℝ)/8) by positivity]

theorem budget_margin {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ k : ℕ in atTop,
      let m := k.choose 2
      let D := ⌈300*Real.log (m:ℝ)⌉₊
      let h := ⌈5*Real.log (m:ℝ)/(-Real.log r)⌉₊
      (m:ℝ)^30 * ((m:ℝ)^13)^(1+D*h) * (1/(2:ℝ)^((k:ℝ)/8)) ≤ 1 := by
  let a := 5 / (-log r)
  have hden := neg_pos.mpr (log_neg hr hr')
  have ha : 0 < a := by unfold a; positivity
  let C := 2 * (30 + 13*(1+601*(2*a+1)))
  have hc : 0 < C := by unfold C; positivity
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlog : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => Real.log (k:ℝ)^3 / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 24, hlog.eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < (log 2/8)/C)),
    pairCount_tendsto.eventually (eventually_ge_atTop 24)] with k hk hl hs hm
  let m := k.choose 2
  let D := ⌈300*Real.log (m:ℝ)⌉₊
  let h := ⌈5*Real.log (m:ℝ)/(-Real.log r)⌉₊
  have hm' : 24 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hml : log m ≤ 2 * log k := by
    have hmk : m ≤ k^2 := by
      unfold m
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hmk' : (m:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hmk
    simpa using Real.log_le_log hm0 hmk'
  have hml0 := log_nonneg (show (1:ℝ) ≤ m by linarith)
  have hD : (D:ℝ) ≤ 601 * log k := by
    unfold D
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 300*log (m:ℝ))]
  have hh : (h:ℝ) ≤ (2*a+1)*log k := by
    have hj : (h:ℝ) < a * log m + 1 := by
      unfold a h
      rw [div_mul_eq_mul_div]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith [mul_le_mul_of_nonneg_left hml ha.le]
  have hDH : ((1 + D*h : ℕ) : ℝ) ≤ (1+601*(2*a+1))*(log k)^2 := by
    push_cast
    have := mul_le_mul hD hh (Nat.cast_nonneg _) (by positivity)
    nlinarith [show 1 ≤ log (k:ℝ)^2 from one_le_pow₀ hl]
  dsimp only
  rw [one_div, ← div_eq_mul_inv, div_le_one (by positivity)]
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, Real.log_rpow (by norm_num : (0:ℝ)<2)]
  norm_num only [Nat.cast_ofNat]
  have hfin : C * (log k)^3 ≤ (k:ℝ)/8 * log 2 := by
    have := (div_lt_div_iff₀ hk0 hc).mp hs
    linarith
  apply le_trans _ hfin
  have hh' : 30 + ((1 + D*h : ℕ) : ℝ) * 13 ≤
      (30 + 13*(1+601*(2*a+1))) * (log k)^2 := by
    linarith [show 1 ≤ log (k:ℝ)^2 from one_le_pow₀ hl]
  have ht := mul_le_mul hh' hml hml0 (by positivity)
  unfold C
  change 30 * log m + ((1+D*h : ℕ) : ℝ) * (13*log m) ≤ _
  linarith

theorem budget_eventually {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ k : ℕ in atTop,
      let m := k.choose 2
      let D := ⌈300*Real.log (m:ℝ)⌉₊
      let h := ⌈5*Real.log (m:ℝ)/(-Real.log r)⌉₊
      rareBudget m (1+D*h) (1/(2:ℝ)^((k:ℝ)/8)) ≤ 1/(m:ℝ)^4 := by
  filter_upwards [budget_margin hr hr', pairCount_tendsto.eventually (eventually_ge_atTop 24)]
    with k hb hm
  exact budget_le (by exact_mod_cast hm) (by positivity) hb

end
end Erdos77Bounds

#print axioms Erdos77Bounds.budget_eventually
