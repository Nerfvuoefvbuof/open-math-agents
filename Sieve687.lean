import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős 687(i) · A logarithmic lower bound

For all sufficiently large natural x, the covered length Y(x) is at least
x log x / (3,000,000 (log log x)^2). This elementary argument is weaker
than known lower bounds. See Erdos687.Quant.quantitative_lower.

Run with lake env lean -s65536 Sieve687.lean
using Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The initial definitions and primorial lemma are extracted from Green 46
and Erdős 687 in google-deepmind/formal-conjectures, revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53. The imports are adapted
for standalone verification. The original license notice follows.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace Green46
def IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

end Green46
namespace Erdos687
noncomputable def Y (x : ℕ) : ℕ :=
  sSup {y : ℕ | Green46.IsCoveredByResidues x y}

theorem lt_primorial_of_isCoveredByResidues {x y : ℕ} (h : Green46.IsCoveredByResidues x y) :
    y < primorial x := by
  obtain ⟨a, ha⟩ := h
  refine lt_of_not_ge fun hy ↦ ?_
  let t := (Finset.range (x + 1)).filter Nat.Prime
  have hs : ∀ p ∈ t, (fun p : ℕ ↦ p) p ≠ 0 := fun p hp ↦ (Finset.mem_filter.1 hp).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ ↦ p) :=
    fun p hp q hq hpq ↦
      (Nat.coprime_primes (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2).2 hpq
  -- By the Chinese remainder theorem, `k ≡ a p + 1 (mod p)` for every prime `p ≤ x`.
  let k := Nat.chineseRemainderOfFinset (fun p ↦ a p + 1) (fun p ↦ p) t hs pp
  have hk : (k : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hs pp
  -- Shift `k` into `[1, primorial x]` without changing its residues.
  obtain ⟨m, hm1, hmP, hmk⟩ :
      ∃ m, 1 ≤ m ∧ m ≤ primorial x ∧ ∀ p ∈ t, m ≡ k [MOD p] := by
    by_cases h0 : (k : ℕ) = 0
    · refine ⟨primorial x, primorial_pos x, le_rfl, fun p hp ↦ ?_⟩
      have hp' := Finset.mem_filter.1 hp
      rw [h0]
      exact Nat.modEq_zero_iff_dvd.2
        (hp'.2.dvd_primorial_iff.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp'.1)))
    · exact ⟨k, Nat.one_le_iff_ne_zero.2 h0, hk.le, fun p _ ↦ Nat.ModEq.refl _⟩
  obtain ⟨p, hpx, hp, hpm⟩ := ha m (Finset.mem_Icc.2 ⟨hm1, hmP.trans hy⟩)
  have hpt : p ∈ t := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpx), hp⟩
  have h1 : a p ≡ a p + 1 [MOD p] := hpm.symm.trans ((hmk p hpt).trans (k.2 p hpt))
  have hd : p ∣ 1 := by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right (a p) 1)).1 h1
  exact hp.not_dvd_one hd

end Erdos687

/-!
# Prime counts for the sieve in Erdős 687

Chebyshev's elementary bounds suffice. We reserve primes in `(x, 32*x]`
and bound the possible exceptional terms at a fixed multiple of `x`.
-/

namespace Erdos687

open Real Filter

private theorem eventually_pi_four :
    ∀ᶠ x : ℕ in atTop, (x.primeCounting : ℝ) ≤ 4 * x / log x := by
  have hlim : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (Chebyshev.eventually_primeCounting_le (ε := 1)
      (by norm_num)), eventually_gt_atTop (1 : ℕ)] with x hp hx
  rw [Nat.floor_natCast] at hp
  have hl : 0 < log x := log_pos (by exact_mod_cast hx)
  have hf : log 4 + 1 ≤ 4 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  exact hp.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) hl.le)

/-- There are eventually at least `x / log x` primes in `(x, 32*x]`. -/
theorem prime_room : ∀ᶠ x : ℕ in atTop,
    (x : ℝ) / log x + (x.primeCounting : ℝ) ≤ ((32 * x).primeCounting : ℝ) := by
  filter_upwards [eventually_pi_four, eventually_ge_atTop (33 : ℕ)] with x hp hx
  have hx' : 33 ≤ (x : ℝ) := by exact_mod_cast hx
  have hpos : 0 < log x := log_pos (by linarith)
  have hpos' : 0 < log (32 * (x : ℝ)) := log_pos (by linarith)
  have htwo : (1 : ℝ) / 2 ≤ log 2 := by
    have hu := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at hu
    linarith
  have hu : log (32 * (x : ℝ) + 1) ≤ 2 * log x := by
    calc
      _ ≤ log ((x : ℝ)^2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_pow, Nat.cast_ofNat]
  have hd : log (32 * (x : ℝ)) ≤ 2 * log x :=
    (log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans hu
  have hn : 10 * (x : ℝ) ≤ 32 * x * log 2 - log (32 * x + 1) := by
    nlinarith [log_le_self (Nat.cast_nonneg (α := ℝ) x)]
  have hpi := Chebyshev.pi_ge (32 * x)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hpi
  calc
    _ ≤ (x : ℝ) / log x + 4 * x / log x := add_le_add le_rfl hp
    _ = (10 * x : ℝ) / (2 * log x) := by
      rw [← add_div, div_eq_div_iff hpos.ne' (by positivity)]
      ring
    _ ≤ (10 * x : ℝ) / log (32 * (x : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hpos' hd
    _ ≤ _ := (div_le_div_of_nonneg_right hn hpos'.le).trans hpi

end Erdos687

namespace Erdos687

noncomputable section

def L (x : ℕ) : ℝ := Real.log x

end
end Erdos687

/-! Choice of parameters for the logarithmic sieve bound. -/

namespace Erdos687

open Real Filter

noncomputable def LL (x : ℕ) : ℝ := Real.log (L x)
noncomputable def cutB (x : ℕ) : ℕ := ⌊Real.exp (L x / (200 * LL x))⌋₊
noncomputable def scaleB (x : ℕ) : ℕ := ⌊L x / (10000 * LL x ^ 2)⌋₊

/-- Rounding the exponential down costs at most one on its logarithmic scale. -/
private theorem log_floor_expB {u : ℝ} (hu : 0 ≤ u) :
    u - 1 ≤ log ⌊exp u⌋₊ ∧ log ⌊exp u⌋₊ ≤ u := by
  have hfloor : (1 : ℝ) ≤ ⌊exp u⌋₊ := by
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hu)
  have hpos : (0 : ℝ) < ⌊exp u⌋₊ := by linarith
  have hdouble : exp u ≤ 2 * (⌊exp u⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (exp u)]
  have hlo := Real.log_le_log (Real.exp_pos _) hdouble
  rw [Real.log_exp, Real.log_mul (by norm_num) hpos.ne'] at hlo
  have hhi := Real.log_le_log hpos (Nat.floor_le (Real.exp_pos u).le)
  rw [Real.log_exp] at hhi
  exact ⟨by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)], hhi⟩

/-- The unrounded multiplier eventually exceeds two. -/
private theorem scaleB_large : ∀ᶠ x : ℕ in atTop,
    1 ≤ LL x ∧ 0 < L x ∧ 2 ≤ L x / (10000 * LL x ^ 2) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hL
  have ht := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 200 by norm_num)
  filter_upwards [hL.eventually ht, hLL.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_gt_atTop (0 : ℝ))] with x h hx hLx
  have hpos : 0 < LL x := by linarith
  change ‖LL x‖ ≤ 1 / 200 * ‖(L x) ^ (1 / 2 : ℝ)‖ at h
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have hs := pow_le_pow_left₀ hpos.le h 2
  rw [mul_pow, Real.sq_sqrt hLx.le] at hs
  refine ⟨hx, hLx, (le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem scaleB_room : ∀ᶠ x : ℕ in atTop,
    (2 ≤ Real.log (cutB x)) ∧ (cutB x ≤ x) ∧ (1 ≤ scaleB x) ∧
    (L x / (20000 * LL x ^ 2) ≤ (scaleB x : ℝ)) ∧
    (1 + 4 * (scaleB x : ℝ) * (1 + Real.log (scaleB x)) ≤ Real.log (cutB x)) ∧
    (Real.log (cutB x) ≤ L x / (200 * LL x)) ∧
    ((scaleB x : ℝ) ≤ L x) ∧ (1 ≤ LL x) := by
  filter_upwards [scaleB_large, eventually_gt_atTop (0 : ℕ)] with x hx hxpos
  obtain ⟨hLL, hL, hs⟩ := hx
  have hpos : 0 < LL x := by linarith
  let s := L x / (10000 * LL x ^ 2)
  let u := L x / (200 * LL x)
  change 2 ≤ s at hs
  have heq : u = 50 * s * LL x := by
    unfold s u
    field_simp
    ring
  have hu : 100 ≤ u := by nlinarith
  have hul : u ≤ L x := div_le_self hL.le (by linarith)
  have hc : u - 1 ≤ Real.log (cutB x) ∧ Real.log (cutB x) ≤ u :=
    log_floor_expB (by linarith)
  have hcut : cutB x ≤ x := by
    apply Nat.floor_le_of_le
    exact (Real.exp_le_exp.mpr hul).trans_eq (Real.exp_log (by positivity))
  have hscale : 1 ≤ scaleB x :=
    (Nat.one_le_floor_iff _).mpr (by change 1 ≤ s; linarith)
  have hscaleLo : s < (scaleB x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscaleHi : (scaleB x : ℝ) ≤ s := Nat.floor_le (by change 0 ≤ s; linarith)
  have hscaleL : (scaleB x : ℝ) ≤ L x :=
    hscaleHi.trans (div_le_self hL.le (by nlinarith))
  have hhalf : L x / (20000 * LL x ^ 2) ≤ (scaleB x : ℝ) := by
    have hh : L x / (20000 * LL x ^ 2) = s / 2 := by
      unfold s
      field_simp
      ring
    rw [hh]
    linarith
  have hscalePos : 0 < (scaleB x : ℝ) := by exact_mod_cast hscale
  have hst : Real.log (scaleB x) ≤ LL x := Real.log_le_log hscalePos hscaleL
  have hb : 1 + 4 * (scaleB x : ℝ) * (1 + Real.log (scaleB x)) ≤ Real.log (cutB x) := by
    calc
      _ ≤ 1 + 4 * (scaleB x : ℝ) * (2 * LL x) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ 1 + 4 * s * (2 * LL x) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscaleHi (by norm_num)) (by positivity))
      _ ≤ _ := by linarith [hc.1]
  exact ⟨by linarith [hc.1], hcut, hscale, hhalf, hb, hc.2, hscaleL, hLL⟩

/-- Pass from the sieve at a multiple of 32 to the bound at every large input. -/
theorem rescale_lowerB (h : ∀ᶠ x : ℕ in atTop, scaleB x * x ≤ Y (32 * x))
    (hmono : Monotone Y) : ∀ᶠ x : ℕ in atTop,
    ((x : ℝ) * L x / (LL x ^ 2)) ≤ 3000000 * (Y x : ℝ) := by
  have ht : Tendsto (fun x : ℕ => x / 32) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  filter_upwards [ht.eventually h, ht.eventually scaleB_room,
    eventually_ge_atTop (2048 : ℕ)] with x hy hs hx
  let n := x / 32
  have hn : 64 ≤ n := by unfold n; omega
  have hx' : (x : ℝ) ≤ 64 * (n : ℝ) := by
    exact_mod_cast (show x ≤ 64 * n by unfold n; omega)
  have hn' : 64 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnlog : 0 < L n := Real.log_pos (by linarith)
  have hlg : L x ≤ 2 * L n := by
    calc
      _ ≤ log ((n : ℝ)^2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow, Nat.cast_ofNat]; rfl
  have hlg' : L n ≤ L x := Real.log_le_log (by linarith)
    (Nat.cast_le.mpr (Nat.div_le_self x 32))
  have hxlog : 0 < L x := hnlog.trans_le hlg'
  have hll : LL n ≤ LL x := Real.log_le_log hnlog hlg'
  have hlln : 1 ≤ LL n := hs.2.2.2.2.2.2.2
  have hllpos : 0 < LL n := by linarith
  have hs' : L n / (20000 * LL n ^ 2) ≤ (scaleB n : ℝ) := hs.2.2.2.1
  have hy' : (scaleB n : ℝ) * n ≤ Y x := by
    exact_mod_cast (show scaleB n * n ≤ Y x from
      hy.trans (hmono (by omega)))
  calc
    _ ≤ (x : ℝ) * L x / (LL n ^ 2) := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_left₀ hllpos.le hll 2)
    _ ≤ (64 * (n : ℝ)) * (2 * L n) / (LL n ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul hx' hlg hxlog.le (by positivity)) (by positivity)
    _ = 2560000 * (L n / (20000 * LL n ^ 2) * n) := by
      field_simp
      ring
    _ ≤ 2560000 * ((scaleB n : ℝ) * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (by positivity)) (by positivity)
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) (Y x)]

/-- Summing over the possible multipliers costs a harmonic factor. -/
theorem sum_pi_four : ∀ᶠ x : ℕ in atTop, ∀ C : ℕ, 1 ≤ C →
    ((∑ j ∈ Finset.Icc 1 C, ((C*x) / j).primeCounting : ℕ) : ℝ) ≤
      4 * (C : ℝ) * (1 + Real.log C) * ((x : ℝ) / Real.log x) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlim : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop R), eventually_gt_atTop (1 : ℕ)]
    with x hRle hx
  intro C _
  have hpos : 0 < log x := log_pos (by exact_mod_cast hx)
  have hf : log 4 + 1 ≤ 4 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hh := harmonic_le_one_add_log C
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 C,
        4 * (C : ℝ) * ((x : ℝ) / log x) * (j : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hjC⟩ := Finset.mem_Icc.mp hj
      have hle : (x : ℝ) ≤ ((C * x / j : ℕ) : ℝ) := by
        apply Nat.cast_le.mpr
        rw [Nat.le_div_iff_mul_le hj1, Nat.mul_comm x j]
        exact Nat.mul_le_mul_right x hjC
      have hp := hR ((C * x / j : ℕ) : ℝ) (hRle.trans hle)
      rw [Nat.floor_natCast] at hp
      have hge := log_le_log (show 0 < (x : ℝ) by positivity) hle
      calc
        _ ≤ 4 * ((C * x / j : ℕ) : ℝ) / log x := hp.trans
          ((div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) (hpos.le.trans hge)).trans
              (div_le_div_of_nonneg_left (by positivity) hpos hge))
        _ ≤ 4 * (((C * x : ℕ) : ℝ) / j) / log x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Nat.cast_div_le
            (by norm_num)) hpos.le
        _ = _ := by rw [Nat.cast_mul, div_eq_mul_inv]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_right_comm (4 * (C : ℝ)) (1 + log C)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

end Erdos687

/-!
# Finite Euler products and a smooth-number estimate

The same Euler product serves two roles. At exponent −1 it controls the
greedy sieve. Slightly above −1 it bounds the number of smooth integers.
-/

namespace Erdos687
open Real Finset

noncomputable def euler (k : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ k.primesBelow, (1 - (p : ℝ) ^ s)⁻¹

private theorem smooth_hasSum {k : ℕ} {s : ℝ} (hs : s < 0) :
    HasSum (k.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ s)) (euler k s) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ) ^ s
    map_one' := by simp
    map_mul' := by
      intro m n
      simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p h
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h.one_lt) hs
  exact hasSum_subtype_iff_indicator.mp
      (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp k).2

private theorem smooth_sum_le {k : ℕ} {s : ℝ} (hs : s < 0)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ k.smoothNumbers) :
    ∑ n ∈ S, (n : ℝ) ^ s ≤ euler k s := by
  have hsum := smooth_hasSum (k := k) hs
  calc
    _ = ∑ n ∈ S, k.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ s) n :=
      Finset.sum_congr rfl fun n hn => (Set.indicator_of_mem (hS n hn) _).symm
    _ ≤ _ := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun _ _ => Set.indicator_nonneg
        (fun _ _ => by positivity) _)

theorem log_le_euler {k : ℕ} (hk : 1 ≤ k) :
    Real.log k ≤ ∏ p ∈ k.primesBelow, (1 - 1 / (p : ℝ))⁻¹ := by
  have h := log_add_one_le_harmonic (k - 1)
  rw [Nat.sub_add_cancel hk] at h
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  have he := smooth_sum_le (k := k) (s := -1) (by norm_num) (Icc 1 (k-1))
    (fun n hn => Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (by
      have := (mem_Icc.mp hn).2
      omega))
  simp only [Real.rpow_neg_one, euler] at he
  simpa only [one_div] using h.trans he

private theorem smooth_weight_bound {N k : ℕ} {s : ℝ} (hs : s < 0) :
    ((N.smoothNumbersUpTo k).card : ℝ) * (N : ℝ) ^ s ≤ euler k s := by
  refine le_trans ?_ (smooth_sum_le hs (N.smoothNumbersUpTo k)
    (fun _ hn => (Nat.mem_smoothNumbersUpTo.mp hn).2))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hle, hsm⟩ := Nat.mem_smoothNumbersUpTo.mp hn
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hsm))
    (by exact_mod_cast hle) hs.le

private theorem weighted_factor {p k : ℕ} (hp : p ∈ k.primesBelow) (hk : 2 ≤ log k) :
    log ((1 - (p : ℝ) ^ (1 / log k - 1))⁻¹) ≤ 15 * (p : ℝ)⁻¹ := by
  have hpos : 0 < log k := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesBelow hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  let t := (p : ℝ) ^ (1 / log k - 1)
  have ht : t ≤ 4 / 5 := by
    have he : 1 / log k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    have hsq : t ^ 2 ≤ 1 / 2 := by
      unfold t
      rw [sq, ← Real.rpow_add hp0]
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hp1
        (show 1 / log k - 1 + (1 / log k - 1) ≤ -1 by linarith)) ?_
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    nlinarith
  have h3 : t ≤ 3 * (p : ℝ)⁻¹ := by
    have hlog : log p ≤ log k :=
      log_le_log hp0 (by exact_mod_cast (Nat.lt_of_mem_primesBelow hp).le)
    unfold t
    rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hpos).mpr hlog
  have h1 : 0 < 1 - t := by linarith
  have ht0 : 0 ≤ t := by unfold t; positivity
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1)).trans ?_
  suffices (1 - t)⁻¹ ≤ 5 * t + 1 by linarith
  rw [← one_div, div_le_iff₀ h1]
  nlinarith

/-- A one-step integral comparison, written as a telescoping inequality. -/
private theorem tail_step {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a * (t + 1) ^ (-a - 1) ≤ t ^ (-a) - (t + 1) ^ (-a) := by
  have ht1 : 0 < t + 1 := by positivity
  have hl : 1 / (t + 1) ≤ log (t + 1) - log t := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht ht1)
    rw [Real.log_div ht.ne' ht1.ne'] at h
    have := show t / (t + 1) + 1 / (t + 1) = 1 by
      rw [← add_div, div_self ht1.ne']
    linarith
  have he : a * (1 / (t + 1)) + 1 ≤ Real.exp (a * (log (t + 1) - log t)) :=
    (add_le_add_left (mul_le_mul_of_nonneg_left hl ha.le) _).trans (Real.add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (t + 1) ^ (-a) by positivity)
  rw [Real.rpow_def_of_pos ht1, ← Real.exp_add,
    show a * (log (t + 1) - log t) + log (t + 1) * -a = log t * -a by ring] at hh
  rw [sub_eq_add_neg (-a), Real.rpow_add ht1, Real.rpow_neg_one,
    Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht1]
  rw [one_div] at hh
  linarith

/-- The complementary Euler product is bounded by the ordinary p-series. -/
private theorem complementary_product {a : ℝ} (ha : 0 < a) (k : ℕ) :
    euler k (-a - 1) ≤ 1 + 1 / a := by
  have hb (n : ℕ) :
      a * (∑ i ∈ range (n + 2), (i : ℝ) ^ (-a - 1)) +
        ((n : ℝ) + 1) ^ (-a) ≤ a + 1 := by
    induction n with
    | zero =>
      have hz : -a - 1 ≠ 0 := by linarith
      simp [Finset.sum_range_succ, Real.zero_rpow hz]
    | succ n ih =>
      rw [show n.succ + 2 = n + 2 + 1 by omega, Finset.sum_range_succ,
        Nat.cast_succ, Nat.cast_succ]
      linarith [tail_step ha (show 0 < (n : ℝ) + 1 by positivity)]
  have hsum := smooth_hasSum (k := k) (s := -a - 1) (by linarith)
  apply le_of_tendsto hsum.tendsto_sum_nat
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  refine le_trans (b := ∑ i ∈ range (m + 2), (i : ℝ) ^ (-a - 1)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [Set.indicator_apply]
    split <;> first | exact le_rfl | positivity
  · apply le_of_mul_le_mul_left _ ha
    rw [mul_add, mul_one, mul_one_div_cancel ha.ne']
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hb m)

private theorem refined_euler {k : ℕ} (hk : 2 ≤ log k) :
    0 < euler k (1 / log k - 1) ∧
    log (euler k (1 / log k - 1)) ≤ 45 * log (1 + log k) := by
  have hpos : 0 < log k := by linarith
  let a := 1 / log k
  have ha : 0 < a := by unfold a; positivity
  have hs : a - 1 < 0 := sub_neg.mpr ((div_lt_one hpos).mpr (by linarith))
  have pos (s : ℝ) (hs : s < 0) (p : ℕ) (hp : p ∈ k.primesBelow) :
      0 < (1 - (p : ℝ) ^ s)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast Nat.one_lt_of_mem_primesBelow hp) hs))
  have neg : -a - 1 < 0 := by linarith
  refine ⟨Finset.prod_pos (pos _ hs), ?_⟩
  have hh := complementary_product ha k
  rw [show 1 / a = log k from one_div_one_div _] at hh
  have hlog := Real.log_le_log (Finset.prod_pos (pos _ neg)) hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 45))
  rw [euler, Real.log_prod (fun p hp => (pos _ hs p hp).ne'),
    Real.log_prod (fun p hp => (pos _ neg p hp).ne'), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
  have plog : log p ≤ log k := log_le_log hp0
    (by exact_mod_cast (Nat.lt_of_mem_primesBelow hp).le)
  have h3 : (p : ℝ) ^ a ≤ 3 := by
    rw [Real.rpow_def_of_pos hp0]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    unfold a
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hpos).mpr plog
  have hpow : (p : ℝ)⁻¹ ≤ 3 * (p : ℝ) ^ (-a - 1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h3 (by positivity))
    rw [← Real.rpow_add hp0, show a + (-a - 1) = -1 by ring, Real.rpow_neg_one]
  have h₁ : 0 < 1 - (p : ℝ) ^ (-a - 1) := inv_pos.mp (pos _ neg p hp)
  have h₂ := Real.log_le_sub_one_of_pos h₁
  rw [Real.log_inv (1 - (p : ℝ) ^ (-a - 1))]
  refine le_trans (weighted_factor hp hk) ?_
  linarith

theorem rankin_strong {C x k : ℕ} (hx : 1 < x) (hC : 1 ≤ C) (hCx : (C : ℝ) ≤ log x)
    (hk : 2 ≤ log k) (hkx : log k ≤ log x / (200 * log (log x))) (hLL : 1 ≤ log (log x)) :
    ((C * x : ℕ).smoothNumbersUpTo k).card ≤ (x : ℝ) / log x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL : 0 < log x := Real.log_pos (by exact_mod_cast hx)
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) < C := by linarith
  have hT : 0 < log k := by linarith
  have hs : 1 / log k - 1 < 0 := sub_neg.mpr ((div_lt_one hT).mpr (by linarith))
  obtain ⟨he, hu⟩ := refined_euler hk
  apply le_of_mul_le_mul_right _
    (show 0 < ((C * x : ℕ) : ℝ) ^ (1 / log k - 1) by positivity)
  refine (smooth_weight_bound hs).trans ?_
  apply (Real.log_le_log_iff he (by positivity)).mp
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_div hx0.ne' hL.ne', Real.log_rpow (by positivity),
    Real.log_mul hC0.ne' hx0.ne']
  have hm := (le_div_iff₀ (by linarith : 0 < 200 * log (log x))).mp hkx
  have h₁ : log (1 + log k) ≤ log (log x) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h₂ : log C ≤ log (log x) := Real.log_le_log hC0 hCx
  have h₃ : 200 * log (log x) ≤ 1 / log k * log x := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hT, mul_comm]
    exact hm
  have h₄ : 0 ≤ 1 / log k * log C :=
    mul_nonneg (by positivity) (Real.log_nonneg hC1)
  linarith

end Erdos687

/-!
# A quantitative lower bound for the prime covering function

For an integer multiplier `C`, use residue zero for the primes in `[k, x]`.
Every survivor up to `C * x` is either smooth or a multiple of a prime
above `x` with cofactor at most `C`. A greedy choice for primes below
`k` makes the number of survivors smaller than the number of primes
in `(x, 32 * x]`. These last primes can cover the survivors singly.
-/

namespace Erdos687.Quant

open Finset Filter

/-- One can cover at least an average residue class of a finite set. -/
private theorem one_class (s : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ b < p, (1 / (p : ℝ)) * s.card ≤ (s.filter fun n => n % p = b).card := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have maps : ∀ n ∈ s, n % p ∈ range p := fun n _ => mem_range.mpr (Nat.mod_lt _ hp)
  have bound : (range p).card • ((1 / (p : ℝ)) * s.card) ≤ ∑ _n ∈ s, (1 : ℝ) := by
    rw [card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hp']
    simp
  obtain ⟨b, hb, h⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := fun n => n % p) maps ⟨0, mem_range.mpr hp⟩ bound
  exact ⟨b, mem_range.mp hb, by simpa using h⟩

/-- Greedy sieving removes at least a fraction 1/p at each prime. -/
theorem greedy_residue_cover (s t : Finset ℕ) (ht : ∀ p ∈ t, 1 < p) :
    ∃ (a : ℕ → ℕ) (r : Finset ℕ),
      (∀ n ∈ s, n ∈ r ∨ ∃ p ∈ t, n ≡ a p [MOD p]) ∧
      (∏ p ∈ t, (1 - 1 / (p : ℝ))⁻¹) * (r.card : ℝ) ≤ s.card := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, s, fun _ hn => Or.inl hn, by simp⟩
  | @insert p t hp ih =>
    have hp' := ht p (mem_insert_self p t)
    obtain ⟨a, r, cover, bound⟩ := ih (fun q hq => ht q (mem_insert_of_mem hq))
    obtain ⟨b, hb, hb'⟩ := one_class r p (by omega)
    let B := r.filter fun n => n % p = b
    have hB : B ⊆ r := filter_subset _ _
    refine ⟨fun q => if q = p then b else a q, r \ B, ?_, ?_⟩
    · intro n hn
      rcases cover n hn with hr | ⟨q, hq, hm⟩
      · by_cases hnB : n ∈ B
        · right
          refine ⟨p, mem_insert_self p t, ?_⟩
          change n % p = (if p = p then b else a p) % p
          simpa only [if_true, Nat.mod_eq_of_lt hb] using (mem_filter.mp hnB).2
        · exact Or.inl (mem_sdiff.mpr ⟨hr, hnB⟩)
      · have hqp : q ≠ p := by rintro rfl; contradiction
        exact Or.inr ⟨q, mem_insert_of_mem hq, by simpa [hqp] using hm⟩
    · have split : ((r \ B).card : ℝ) + (B.card : ℝ) = r.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hB
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'
      have hp2 : 0 < 1 - 1 / (p : ℝ) :=
        sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr hp1)
      have pos : 0 ≤ ∏ q ∈ t, (1 - 1 / (q : ℝ))⁻¹ := by
        refine Finset.prod_nonneg fun q hq => inv_nonneg.mpr (sub_nonneg.mpr ?_)
        have hq' : (1 : ℝ) < q := by exact_mod_cast ht q (mem_insert_of_mem hq)
        exact (div_le_one (by linarith : (0 : ℝ) < q)).mpr hq'.le
      rw [Finset.prod_insert hp, mul_comm _ (∏ q ∈ t, _), mul_assoc]
      apply le_trans _ bound
      apply mul_le_mul_of_nonneg_left _ pos
      rw [inv_mul_le_iff₀ hp2]
      change 1 / (p : ℝ) * (r.card : ℝ) ≤ B.card at hb'
      linarith

/-- Each of the remaining points can use a distinct unused prime. -/
private theorem cover_individually (s t : Finset ℕ) (h : s.card ≤ t.card) :
    ∃ a : ℕ → ℕ, ∀ n ∈ s, ∃ p ∈ t, n ≡ a p [MOD p] := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert n s hn ih =>
    rw [card_insert_of_notMem hn] at h
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < t.card by omega)
    obtain ⟨a, ha⟩ := ih (t.erase p) (by rw [card_erase_of_mem hp]; omega)
    refine ⟨fun q => if q = p then n else a q, fun m hm => ?_⟩
    rcases mem_insert.mp hm with rfl | hs
    · exact ⟨p, hp, by simp only [if_true]; exact Nat.ModEq.refl _⟩
    · obtain ⟨q, hq, hmq⟩ := ha m hs
      obtain ⟨hne, hqt⟩ := mem_erase.mp hq
      exact ⟨q, hqt, by simpa [hne] using hmq⟩

private def candidates (C x k : ℕ) : Finset ℕ :=
  (C * x).smoothNumbersUpTo k ∪
    (Icc 1 C).biUnion fun j => ((C * x / j).primesLE).image (fun p => j * p)

private theorem candidates_card (C x k : ℕ) :
    (candidates C x k).card ≤
      ((C * x).smoothNumbersUpTo k).card + ∑ j ∈ Icc 1 C, (C * x / j).primeCounting := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    le_rfl (Finset.card_biUnion_le.trans ?_))
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le

private theorem covered_or_candidate (C x k n : ℕ) (hn : n ∈ Icc 1 (C * x)) :
    n ∈ candidates C x k ∨ ∃ p ≤ x, p.Prime ∧ k ≤ p ∧ p ∣ n := by
  obtain ⟨hn1, hnC⟩ := Finset.mem_Icc.mp hn
  by_cases smooth : n ∈ Nat.smoothNumbers k
  · exact Or.inl (mem_union.mpr (Or.inl (Nat.mem_smoothNumbersUpTo.mpr ⟨hnC, smooth⟩)))
  rw [Nat.mem_smoothNumbers'] at smooth
  push Not at smooth
  obtain ⟨p, hprime, hd, hkp⟩ := smooth
  by_cases hpx : p ≤ x
  · exact Or.inr ⟨p, hpx, hprime, hkp, hd⟩
  left
  apply mem_union.mpr
  right
  obtain ⟨m, hm⟩ := hd
  have hm1 : 1 ≤ m := by
    by_contra! h
    have : m = 0 := by omega
    simp [hm, this] at hn1
  have hmC : m ≤ C := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge hpx) h
    rw [← hm, Nat.mul_comm x C] at hlt
    omega
  have hbound : p ≤ C * x / m := (Nat.le_div_iff_mul_le hm1).mpr (by rw [← hm]; exact hnC)
  exact Finset.mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmC⟩, Finset.mem_image.mpr
    ⟨p, Nat.mem_primesLE.mpr ⟨hbound, hprime⟩, (Nat.mul_comm m p).trans hm.symm⟩⟩

/-- A finite covering criterion with a freely chosen small-prime cutoff. -/
theorem cover_of_sieve_budget {C x k X : ℕ} (hk : k ≤ x) (hx : x ≤ X)
    (hlog : 0 < Real.log k)
    (budget : (((C * x).smoothNumbersUpTo k).card : ℝ) +
        ((∑ j ∈ Icc 1 C, (C * x / j).primeCounting : ℕ) : ℝ) ≤
        (Real.log k) *
        ((X.primeCounting : ℝ) - x.primeCounting)) :
    Green46.IsCoveredByResidues X (C * x) := by
  obtain ⟨a, r, cover, bound⟩ := greedy_residue_cover (candidates C x k) k.primesBelow
    (fun _ h => Nat.one_lt_of_mem_primesBelow h)
  let T := X.primesLE \ x.primesLE
  have Tcard : (T.card : ℝ) = (X.primeCounting : ℝ) - x.primeCounting := by
    have h := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono hx)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have hr : r.card ≤ T.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Tcard]
    apply le_of_mul_le_mul_left _ hlog
    have hk1 : 1 ≤ k := by
      by_contra! h
      simp [show k = 0 by omega] at hlog
    have hb := (mul_le_mul_of_nonneg_right (log_le_euler hk1) (Nat.cast_nonneg (α := ℝ) r.card)).trans bound
    exact hb.trans (le_trans (by exact_mod_cast candidates_card C x k) budget)
  obtain ⟨b, hb⟩ := cover_individually r T hr
  refine ⟨fun p => if p < k then a p else if p ≤ x then 0 else b p, fun n hn => ?_⟩
  rcases covered_or_candidate C x k n hn with hc | ⟨p, hpx, hp, hkp, hd⟩
  · rcases cover n hc with hnr | ⟨p, hp, hm⟩
    · obtain ⟨p, hp, hm⟩ := hb n hnr
      obtain ⟨hpX, hpx⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpX', hprime⟩ := Nat.mem_primesLE.mp hpX
      have hxp : ¬ p ≤ x := fun he => hpx (Nat.mem_primesLE.mpr ⟨he, hprime⟩)
      exact ⟨p, hpX', hprime, by simpa [hxp, show ¬ p < k by omega] using hm⟩
    · obtain ⟨hpk, hprime⟩ := Nat.mem_primesBelow.mp hp
      exact ⟨p, by omega, hprime, by simpa [hpk] using hm⟩
  · refine ⟨p, hpx.trans hx, hp, ?_⟩
    simpa only [if_neg (not_lt.mpr hkp), if_pos hpx] using (Nat.modEq_zero_iff_dvd.mpr hd)


theorem monotone_Y : Monotone Y := by
  intro x y hxy
  have bdd (t : ℕ) : BddAbove {z : ℕ | Green46.IsCoveredByResidues t z} :=
    ⟨primorial t, fun _ h => (lt_primorial_of_isCoveredByResidues h).le⟩
  have hcov : Green46.IsCoveredByResidues x (Y x) := Nat.sSup_mem
    (s := {z : ℕ | Green46.IsCoveredByResidues x z})
    ⟨0, fun _ => 0, fun n hn => by simp at hn⟩ (bdd x)
  obtain ⟨a, ha⟩ := hcov
  refine le_csSup (bdd y) (show Green46.IsCoveredByResidues y (Y x) from ⟨a, fun n hn => ?_⟩)
  obtain ⟨p, hp, hprime, hm⟩ := ha n hn
  exact ⟨p, hp.trans hxy, hprime, hm⟩

theorem scale_cover : ∀ᶠ x : ℕ in atTop, scaleB x * x ≤ Y (32 * x) := by
  filter_upwards [scaleB_room, prime_room, sum_pi_four, eventually_gt_atTop (1 : ℕ)]
    with x h hpr hpi hx
  obtain ⟨hk, hkx, hc, _, hbudget, htop, hc', hLL⟩ := h
  have hL : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hsm := rankin_strong hx hc hc' hk htop hLL
  have hv : Green46.IsCoveredByResidues (32 * x) (scaleB x * x) := by
    refine cover_of_sieve_budget hkx (by omega) (by linarith) ?_
    refine (add_le_add hsm (hpi (scaleB x) hc)).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul hbudget (le_sub_iff_add_le.mpr hpr) (by positivity) (by linarith)
  exact le_csSup (s := {z : ℕ | Green46.IsCoveredByResidues (32 * x) z})
    ⟨primorial (32 * x), fun _ h => (lt_primorial_of_isCoveredByResidues h).le⟩ hv

/-- A quantitative unconditional lower bound for the prime covering function. -/
theorem quantitative_lower : ∀ᶠ x : ℕ in atTop,
    (x : ℝ) * Real.log x / (Real.log (Real.log x)) ^ 2 ≤ 3000000 * (Y x : ℝ) :=
  rescale_lowerB scale_cover monotone_Y

theorem lower_isBigO :
    (fun x : ℕ => (x : ℝ) * Real.log x / (Real.log (Real.log x)) ^ 2) =O[atTop]
    (fun x => (Y x : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3000000, ?_⟩
  filter_upwards [quantitative_lower, eventually_gt_atTop (1 : ℕ)] with x h hx
  have hpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end Erdos687.Quant

#print axioms Erdos687.Quant.quantitative_lower
#print axioms Erdos687.Quant.lower_isBigO
#print axioms Erdos687.rankin_strong
