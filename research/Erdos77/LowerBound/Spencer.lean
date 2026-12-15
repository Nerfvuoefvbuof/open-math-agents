import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite and asymptotic consequences of an edge-coloring criterion

The input about colorings is the hypothesis h. We derive an explicit
factorial bound, then use Stirling's inequality to recover the leading
coefficient √2 / e of the classical lower bound for diagonal Ramsey numbers.
-/

open Real Filter SimpleGraph
namespace Erdos77Bounds

def spencerCriterion : Prop :=
  ∀ n k : ℕ, ∀ β : ℝ, 3 ≤ k → 1 < β → β < 2 →
    (((n-2).choose (k-2) : ℕ) : ℝ) ≤ (2-β)*β^(k.choose 2 - 2) →
      n < diagonalRamsey k

private theorem spencer_parameter {m : ℕ} (hm : 3 ≤ m) :
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧
      (2 : ℝ) ^ (m-1) / (exp 1 * m) ≤ (2-β) * β^(m-2) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  let β : ℝ := 2 * ((m : ℝ) - 1) / m
  have hb : 1 < β := (lt_div_iff₀ hm0).mpr (by linarith)
  have hb' : β < 2 := (div_lt_iff₀ hm0).mpr (by linarith)
  refine ⟨β, hb, hb', ?_⟩
  have hβ : 0 < β := by linarith
  have hmul : 2 ≤ β * exp (1 / (m - 1 : ℝ)) := by
    calc
      (2 : ℝ) = β * (1 / (m - 1 : ℝ) + 1) := by unfold β; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hβ.le
  have hexp : exp (1 / (m - 1 : ℝ)) ^ (m - 2) ≤ exp 1 := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_sub (by omega : 2 ≤ m),
      Nat.cast_ofNat, ← mul_div_assoc]
    exact (div_le_iff₀ hm1).mpr (by linarith)
  have hpow : (2 : ℝ) ^ (m - 2) ≤ β^(m - 2) * exp 1 := by
    have h := pow_le_pow_left₀ (by norm_num) hmul (m - 2)
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hb2 : 2 - β = 2 / (m : ℝ) := by unfold β; field_simp; ring
  rw [hb2, show m-1 = (m-2)+1 by omega, pow_succ]
  calc
    _ = 2 / (m : ℝ) * (2 ^ (m-2) / exp 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (exp_pos 1)).mpr hpow)
      (by positivity)

noncomputable def spencerScale (k : ℕ) : ℝ :=
  ((k-2).factorial : ℝ) * 2^(k.choose 2 - 1) / (exp 1 * k.choose 2)

/-- A direct finite inequality, without rounding errors in the stated bound. -/
theorem spencer_finite (h : spencerCriterion) {k : ℕ} (hk : 3 ≤ k) :
    (spencerScale k) ^ (1 / ((k-2 : ℕ) : ℝ)) + 2 < (diagonalRamsey k : ℝ) := by
  have hm : 3 ≤ k.choose 2 := by
    exact (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hk)
  obtain ⟨β, hb, hb', hscale⟩ := spencer_parameter hm
  let x := (spencerScale k) ^ (1 / ((k-2 : ℕ) : ℝ))
  have hs : 0 ≤ spencerScale k := by unfold spencerScale; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hxpow : x ^ (k-2) = spencerScale k := by
    unfold x
    rw [one_div, Real.rpow_inv_natCast_pow hs (by omega)]
  let a := ⌊x⌋₊
  have hh : (a.choose (k-2) : ℝ) ≤ (2-β)*β^(k.choose 2 - 2) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (k-2).factorial by positivity)
    calc
      _ ≤ (a : ℝ) ^ (k-2) := by
        have hfac := Nat.descFactorial_le_pow a (k-2)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at hfac
        exact_mod_cast hfac
      _ ≤ x ^ (k-2) := pow_le_pow_left₀ (by positivity) (Nat.floor_le hx) _
      _ = ((k-2).factorial : ℝ) * (2 ^ (k.choose 2-1) / (exp 1 * k.choose 2)) := by
        rw [hxpow, spencerScale, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hr := h (a+2) k β hk hb hb' (by simpa using hh)
  have hcast : (a : ℝ) + 2 + 1 ≤ (diagonalRamsey k : ℝ) := by
    exact_mod_cast (show a+2+1 ≤ diagonalRamsey k from hr)
  have hfloor : x < (a : ℝ)+1 := Nat.lt_floor_add_one x
  change x + 2 < _
  linarith

private theorem spencer_power {k : ℕ} (_hk : 3 ≤ k) :
    ((√2) ^ (k+1)) ^ (k-2) = (2 : ℝ) ^ (k.choose 2 - 1) := by
  have h₂ : (k+1)*(k-2) = 2*(k.choose 2 - 1) := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
    have h1 : k * (k-1) = k*k-k := by rw [Nat.mul_sub_left_distrib, mul_one]
    rw [Nat.mul_sub_left_distrib, Nat.add_mul, one_mul]
    omega
  rw [← pow_mul, h₂, pow_mul, Real.sq_sqrt (by norm_num)]

private theorem spencer_factorial {j : ℕ} (hj : 0 < j) :
    ((j : ℝ) / exp 1)^j ≤ (j.factorial : ℝ) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs : 1 ≤ √(2 * π * j) := by
    rw [one_le_sqrt]
    nlinarith [Real.two_le_pi]
  exact (le_mul_of_one_le_left (by positivity) hs).trans (Stirling.le_factorial_stirling j)

private theorem spencer_decay {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ k : ℕ in atTop, r^(k-2) * (exp 1 * k.choose 2) ≤ 1 := by
  have hsmall := (tendsto_pow_const_mul_const_pow_of_lt_one 2 h0.le h1).eventually
    (gt_mem_nhds (show 0 < r^2 / exp 1 by positivity))
  filter_upwards [eventually_ge_atTop 3, hsmall] with k hk hlim
  have hfin : (k.choose 2 : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow k 2
  have hpow : (k : ℝ)^2 * r^k * exp 1 ≤ r^2 := (le_div_iff₀ (exp_pos 1)).mp hlim.le
  apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
  calc
    _ = (k.choose 2 : ℝ) * r^k * exp 1 := by
      have hr : r^(k-2) * r^2 = r^k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [← hr]
      ring
    _ ≤ (k : ℝ)^2 * r^k * exp 1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfin (by positivity)) (exp_pos _).le
    _ ≤ _ := by simpa using hpow

private theorem spencer_scale_le {k : ℕ} (hk : 3 ≤ k) {r : ℝ}
    (hd : r^(k-2) * (exp 1 * k.choose 2) ≤ 1) :
    (r * (((k-2 : ℕ) : ℝ) / exp 1) * (√2)^(k+1)) ^ (k-2) ≤ spencerScale k := by
  have hm : 3 ≤ k.choose 2 := by
    exact (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hk)
  have hm0 : (0 : ℝ) < k.choose 2 := by exact_mod_cast (show 0 < k.choose 2 by omega)
  rw [spencerScale, mul_pow, mul_pow, spencer_power hk, le_div_iff₀ (by positivity)]
  calc
    _ = (r^(k-2) * (exp 1 * k.choose 2)) *
        ((((k-2 : ℕ) : ℝ) / exp 1)^(k-2) * 2^(k.choose 2 - 1)) := by ring
    _ ≤ (((k-2 : ℕ) : ℝ) / exp 1)^(k-2) * 2^(k.choose 2 - 1) :=
      mul_le_of_le_one_left (by positivity) hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (spencer_factorial (by omega)) (by positivity)

/-- Every coefficient strictly below √2/e works eventually, on the scale k·(√2)^k. -/
theorem spencer_asymptotic (h : spencerCriterion) {c : ℝ} (hc : c < √2 / exp 1) :
    ∀ᶠ k : ℕ in atTop, c * k * (√2)^k < (diagonalRamsey k : ℝ) := by
  let b := √2 / exp 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨r, hr, hr1⟩ := exists_between
    (max_lt (show (0 : ℝ) < 1 by norm_num) ((div_lt_one hb).mpr hc))
  have hr0 := lt_of_le_of_lt (le_max_left _ _) hr
  have hc' : c < r * b := (div_lt_iff₀ hb).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  have hbig : ∀ᶠ k : ℕ in atTop, 2 * (r*b) / (r*b-c) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 3, spencer_decay hr0 hr1, hbig] with k hk hd hlarge
  have h1 : c * k ≤ r * b * ((k-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    have hh := (div_le_iff₀ (sub_pos.mpr hc')).mp hlarge
    linarith
  have hs : 0 ≤ spencerScale k := by unfold spencerScale; positivity
  calc
    _ ≤ r * b * ((k-2 : ℕ) : ℝ) * (√2)^k :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = r * (((k-2 : ℕ) : ℝ) / exp 1) * (√2)^(k+1) := by unfold b; rw [pow_succ]; ring
    _ ≤ (spencerScale k) ^ (1 / ((k-2 : ℕ) : ℝ)) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
        (show k-2 ≠ 0 by omega)).mp
      rw [one_div, Real.rpow_inv_natCast_pow hs (by omega)]
      exact spencer_scale_le hk hd
    _ < _ := (lt_add_of_pos_right _ (show (0 : ℝ) < 2 by norm_num)).trans
      (spencer_finite h hk)

end Erdos77Bounds

#print axioms Erdos77Bounds.spencer_finite
#print axioms Erdos77Bounds.spencer_asymptotic
