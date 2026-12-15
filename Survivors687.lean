import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Erdős 687(i) · Restrictions on prime residue coverings

The main unconditional theorem is Erdos687.TwoStage.few_survivors.
It bounds the number of positions still uncovered after sieving up to x/2
for every assignment covering [1,Y(x)]. The growth estimate used in this
argument is proved below. It requires no external Jacobsthal assumption.

The last section proves a separate finite exponential-moment inequality
and a union bound over an adaptive choice of survivor set. Their application
using the analytic large sieve and a quantitative lower bound is in the
accompanying note and is outside this Lean file.

Run with lake env lean -s65536 Survivors687.lean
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

namespace Erdos687

open Filter Real

/-- The logarithmic lower bound leaves room for a growing sieve level.
We take Q to be the integer part of the eighth root of log x. -/
theorem enough_room : ∀ᶠ x : ℕ in atTop, ∃ Q : ℕ,
    1 ≤ Q ∧ Q ≤ x / 2 ∧ Q ^ 4 * x ≤ Y x ∧
      log (log x) ≤ 16 * log Q := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hL
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [Quant.quantitative_lower, eventually_gt_atTop (1 : ℕ),
    hLL.eventually (eventually_ge_atTop (12000000 : ℝ)), hLL.eventually hsmall]
    with x hY hx ht hlog
  have hx0 : (0 : ℝ) < x := by positivity
  have hLx : 0 < L x := Real.log_pos (by exact_mod_cast hx)
  have ht0 : 0 < LL x := by linarith
  change ‖log (LL x)‖ ≤ 1 / 8 * ‖(LL x) ^ (1 : ℝ)‖ at hlog
  rw [Real.rpow_one, Real.norm_of_nonneg ht0.le,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ LL x))] at hlog
  let Q := ⌊exp (LL x / 8)⌋₊
  have hQ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hupper : log Q ≤ LL x / 8 :=
    (Real.log_le_iff_le_exp hQ0).mpr (Nat.floor_le (exp_pos _).le)
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    have hbound : (Q : ℝ) * 2 ≤ x := by
      rw [← Real.log_le_log_iff (by positivity) hx0, Real.log_mul hQ0.ne' (by norm_num)]
      change log Q + log 2 ≤ L x
      have htl : LL x ≤ L x := Real.log_le_self hLx.le
      linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast hbound
  · have hsize : (Q : ℝ)^4 * 3000000 * (LL x)^2 ≤ L x := by
      rw [← Real.log_le_log_iff (by positivity) hLx,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
        Real.log_pow, Real.log_pow]
      change (4 : ℕ) * log Q + log 3000000 + (2 : ℕ) * log (LL x) ≤ LL x
      push_cast
      linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3000000)]
    change (x : ℝ) * L x / LL x ^ 2 ≤ 3000000 * (Y x : ℝ) at hY
    have hm : (Q : ℝ)^4 * x ≤ (Y x : ℝ) := by
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3000000)
      refine le_trans ?_ hY
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsize hx0.le]
    exact_mod_cast hm
  · have hdouble : exp (LL x / 8) ≤ (Q : ℝ) * 2 := by
      have hf : exp (LL x / 8) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hlo := Real.log_le_log (Real.exp_pos _) hdouble
    rw [Real.log_exp, Real.log_mul hQ0.ne' (by norm_num)] at hlo
    change LL x ≤ 16 * log Q
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end Erdos687

/-!
# Completing a partial sieve

After using the primes up to z, each remaining prime can cover at least
one specified survivor. In the opposite direction, a single class modulo
p covers at most ⌈y/p⌉ points. Once two has been used, all survivors have
the same parity and the latter bound improves to ⌈y/(2p)⌉.
-/

namespace Erdos687.TwoStage

open Finset

def survivors (z y : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 y).filter fun n => ∀ p ∈ z.primesLE, n % p ≠ a p % p

theorem le_Y_iff_covered (x y : ℕ) : y ≤ Y x ↔ Green46.IsCoveredByResidues x y := by
  have hb : BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} :=
    ⟨primorial x, fun _ h => (lt_primorial_of_isCoveredByResidues h).le⟩
  refine ⟨fun h => ?_, fun h => le_csSup hb h⟩
  have hc : Green46.IsCoveredByResidues x (Y x) := Nat.sSup_mem
    (s := {n : ℕ | Green46.IsCoveredByResidues x n})
    ⟨0, fun _ => 0, fun n hn => by simp at hn⟩ hb
  obtain ⟨a, ha⟩ := hc
  refine ⟨a, fun n hn => ha n ?_⟩
  exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans h⟩

private theorem assign (s t : Finset ℕ) (h : s.card ≤ t.card) :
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

theorem remaining_count {z x : ℕ} (hz : z ≤ x) :
    (x.primesLE \ z.primesLE).card = x.primeCounting - z.primeCounting := by
  rw [card_sdiff_of_subset (Nat.primesLE_mono hz),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

theorem complete {z x y : ℕ} {a : ℕ → ℕ} (hz : z ≤ x)
    (h : (survivors z y a).card ≤ x.primeCounting - z.primeCounting) :
    y ≤ Y x := by
  rw [← remaining_count hz] at h
  obtain ⟨b, hb⟩ := assign _ _ h
  apply (le_Y_iff_covered x y).mpr
  refine ⟨fun p => if p ∈ z.primesLE then a p else b p, fun n hn => ?_⟩
  by_cases hs : n ∈ survivors z y a
  · obtain ⟨p, hp, he⟩ := hb n hs
    obtain ⟨hpX, hpz⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpX
    exact ⟨p, hle, hprime, by simpa only [if_neg hpz] using he⟩
  · have : ¬ ∀ p ∈ z.primesLE, n % p ≠ a p % p :=
      fun hh => hs (mem_filter.mpr ⟨hn, hh⟩)
    push Not at this
    obtain ⟨p, hp, he⟩ := this
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact ⟨p, hle.trans hz, hprime, by simpa only [if_pos hp] using
      (show n ≡ a p [MOD p] from he)⟩

/-- At most one representative of a given class lies in each block of d points. -/
theorem one_class_capacity {s : Finset ℕ} {y d : ℕ} (hd : 0 < d)
    (hs : s ⊆ Icc 1 y) (same : ∀ i ∈ s, ∀ j ∈ s, i ≡ j [MOD d]) :
    s.card ≤ (y + d - 1) / d := by
  rw [← Finset.card_range ((y + d - 1) / d)]
  apply Finset.card_le_card_of_injOn (fun i => (i-1)/d)
  · intro i hi
    obtain ⟨hi1, hiy⟩ := mem_Icc.mp (hs hi)
    apply Finset.mem_range.mpr
    change (i-1)/d + 1 ≤ (y + d - 1)/d
    rw [← Nat.add_div_right (i-1) hd]
    exact Nat.div_le_div_right (by omega)
  · intro i hi j hj he
    have hi1 := (mem_Icc.mp (hs hi)).1
    have hj1 := (mem_Icc.mp (hs hj)).1
    have hm : i - 1 ≡ j - 1 [MOD d] := Nat.ModEq.add_right_cancel' 1 (by
      rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1]
      exact same i hi j hj)
    change (i-1)/d = (j-1)/d at he
    change (i-1)%d = (j-1)%d at hm
    have h := Nat.mod_add_div (i-1) d
    rw [he, hm, Nat.mod_add_div] at h
    omega

private theorem count_by_spacing {x z y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ n ∈ Icc 1 y, ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p])
    (d : ℕ → ℕ) (hd : ∀ p ∈ x.primesLE \ z.primesLE, 0 < d p)
    (hspacing : ∀ p ∈ x.primesLE \ z.primesLE,
      ∀ i ∈ survivors z y a, ∀ j ∈ survivors z y a, i ≡ j [MOD p] → i ≡ j [MOD d p]) :
    (survivors z y a).card ≤
      ∑ p ∈ x.primesLE \ z.primesLE, (y + d p - 1) / d p := by
  let hit := fun p => (survivors z y a).filter (fun n => n % p = a p % p)
  have sub : survivors z y a ⊆ (x.primesLE \ z.primesLE).biUnion hit := by
    intro n hn
    obtain ⟨hin, hmiss⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hprime, hm⟩ := ha n hin
    have hpz : p ∉ z.primesLE := fun h => hmiss p h hm
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp, hprime⟩, hpz⟩,
      mem_filter.mpr ⟨hn, hm⟩⟩
  apply (card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  refine Finset.sum_le_sum fun p hp => one_class_capacity (hd p hp) ?_ ?_
  · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1
  · intro i hi j hj
    obtain ⟨hsi, hmi⟩ := mem_filter.mp hi
    obtain ⟨hsj, hmj⟩ := mem_filter.mp hj
    exact hspacing p hp i hsi j hsj (hmi.trans hmj.symm)

theorem necessary {x y : ℕ} (z : ℕ) (h : y ≤ Y x) :
    ∃ a : ℕ → ℕ, (survivors z y a).card ≤
      ∑ p ∈ x.primesLE \ z.primesLE, (y + p - 1) / p := by
  obtain ⟨a, ha⟩ := (le_Y_iff_covered x y).mp h
  exact ⟨a, count_by_spacing ha (fun p => p)
    (fun p hp => (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).pos)
    (fun _ _ _ _ _ _ he => he)⟩

theorem necessary_parity {x y z : ℕ} (hz : 2 ≤ z) (h : y ≤ Y x) :
    ∃ a : ℕ → ℕ, (survivors z y a).card ≤
      ∑ p ∈ x.primesLE \ z.primesLE, (y + 2*p - 1) / (2*p) := by
  obtain ⟨a, ha⟩ := (le_Y_iff_covered x y).mp h
  refine ⟨a, count_by_spacing ha (fun p => 2*p) ?_ ?_⟩
  · intro p hp
    have := (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).pos
    omega
  · intro p hp i hi j hj hm
    have htwo : 2 ∈ z.primesLE := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
    have hpi := (mem_filter.mp hi).2 2 htwo
    have hpj := (mem_filter.mp hj).2 2 htwo
    have hmod : i ≡ j [MOD 2] := by unfold Nat.ModEq; omega
    have hprime := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have hp2 : p ≠ 2 := by rintro rfl; exact (mem_sdiff.mp hp).2 htwo
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (hprime.odd_of_ne_two hp2).coprime_two_left).mp ⟨hmod, hm⟩

private theorem short_capacity {z x y : ℕ} (hz : z ≤ x)
    (d : ℕ → ℕ) (hd : ∀ p ∈ x.primesLE \ z.primesLE, 0 < d p ∧ y ≤ d p) :
    (∑ p ∈ x.primesLE \ z.primesLE, (y + d p - 1) / d p) ≤
      x.primeCounting - z.primeCounting := by
  rw [← remaining_count hz]
  calc
    _ ≤ ∑ _p ∈ x.primesLE \ z.primesLE, 1 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpos, hle⟩ := hd p hp
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
    _ = _ := by simp

theorem short_iff {z x y : ℕ} (hz : z ≤ x) (hy : y ≤ z + 1) :
    y ≤ Y x ↔ ∃ a : ℕ → ℕ, (survivors z y a).card ≤ x.primeCounting - z.primeCounting := by
  refine ⟨fun h => ?_, fun ⟨_, ha⟩ => complete hz ha⟩
  obtain ⟨a, ha⟩ := necessary z h
  refine ⟨a, ha.trans (short_capacity hz (fun p => p) ?_)⟩
  intro p hp
  obtain ⟨hpx, hpz⟩ := mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primesLE hpx
  have hgt : ¬ p ≤ z := fun hle => hpz (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
  exact ⟨hprime.pos, by omega⟩

theorem short_iff_parity {z x y : ℕ} (hz : z ≤ x) (hz2 : 2 ≤ z) (hy : y ≤ 2 * (z + 1)) :
    y ≤ Y x ↔ ∃ a : ℕ → ℕ, (survivors z y a).card ≤ x.primeCounting - z.primeCounting := by
  refine ⟨fun h => ?_, fun ⟨_, ha⟩ => complete hz ha⟩
  obtain ⟨a, ha⟩ := necessary_parity hz2 h
  refine ⟨a, ha.trans (short_capacity hz (fun p => 2*p) ?_)⟩
  intro p hp
  obtain ⟨hpx, hpz⟩ := mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primesLE hpx
  have hgt : ¬ p ≤ z := fun hle => hpz (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
  exact ⟨by omega, by omega⟩

end Erdos687.TwoStage

/-!
# Restricting a sieve to an arithmetic progression

Within one residue class modulo p, use the index ⌊(n−1)/p⌋. For each
smaller prime q the original excluded class induces one excluded class
of indices by the Chinese remainder theorem.
-/

namespace Erdos687.TwoStage

open Finset

private theorem pred_mod {n r p : ℕ} (hn : 1 ≤ n) (hp : 0 < p) (hm : n % p = r % p) :
    (n-1) % p = (r + (p-1)) % p := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hn, Nat.add_assoc, Nat.sub_add_cancel hp]
  exact Nat.modEq_add_modulus_iff.mpr hm

theorem progression_lift {p z : ℕ} (hp : p.Prime) (hz : z < p) (y : ℕ) (a : ℕ → ℕ) :
    ∃ A : Finset ℕ, A ⊆ range ((y + p - 1) / p) ∧
      A.card = ((survivors z y a).filter fun n => n % p = a p % p).card ∧
      (∃ b : ℕ → ℕ, ∀ n ∈ A, ∀ q ∈ z.primesLE, n % q ≠ b q % q) := by
  let S := (survivors z y a).filter fun n => n % p = a p % p
  let f := fun n : ℕ => (n-1) / p
  have bounds (n : ℕ) (hn : n ∈ S) : 1 ≤ n ∧ n ≤ y :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
  have coord (n : ℕ) (hn : n ∈ S) :
      (a p + (p-1)) % p + p * f n = n - 1 := by
    rw [← pred_mod (bounds n hn).1 hp.pos (mem_filter.mp hn).2]
    exact Nat.mod_add_div _ _
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    obtain ⟨hn1, hny⟩ := bounds n hn
    apply mem_range.mpr
    change (n-1) / p + 1 ≤ (y + p - 1) / p
    rw [← Nat.add_div_right (n-1) hp.pos]
    exact Nat.div_le_div_right (by omega)
  · apply Finset.card_image_iff.mpr
    intro n hn m hm he
    have h₁ := coord n hn
    rw [he, coord m hm] at h₁
    have := (bounds n hn).1
    have := (bounds m hm).1
    omega
  · have choose_index (q : ℕ) :
        ∃ k : ℕ, q ∈ z.primesLE →
          ∀ n ∈ S, f n % q ≠ k % q := by
      by_cases hq : q ∈ z.primesLE
      · obtain ⟨hqz, hprime⟩ := Nat.mem_primesLE.mp hq
        have hcop := (Nat.coprime_primes hp hprime).mpr (by omega)
        let r := Nat.chineseRemainder hcop (a p + (p-1)) (a q + (q-1))
        refine ⟨r.val / p, fun _ n hn he => ?_⟩
        have hmod : n-1 ≡ r.val [MOD q] := by
          have hj : f n ≡ r.val / p [MOD q] := he
          have hk := (hj.mul_left p).add_left ((a p + (p-1)) % p)
          have heq : r.val % p = (a p + (p-1)) % p := r.property.1
          rw [coord n hn, ← heq, Nat.mod_add_div] at hk
          exact hk
        have bad := (hmod.trans r.property.2).add_right 1
        rw [Nat.sub_add_cancel (bounds n hn).1, Nat.add_assoc,
          Nat.sub_add_cancel hprime.pos] at bad
        exact (mem_filter.mp (mem_filter.mp hn).1).2 q hq (Nat.modEq_add_modulus_iff.mp bad)
      · exact ⟨0, fun h => (hq h).elim⟩
    choose b hb using choose_index
    refine ⟨b, fun i hi q hq => ?_⟩
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    exact hb q hq n hn

theorem bound_by_progressions {x y z : ℕ} (F : ℕ → ℝ)
    (hF : ∀ (t : ℕ) (A : Finset ℕ), A ⊆ range t →
      (∃ b : ℕ → ℕ, ∀ n ∈ A, ∀ q ∈ z.primesLE, n % q ≠ b q % q) → (A.card : ℝ) ≤ F t)
    (h : y ≤ Y x) :
    ∃ a : ℕ → ℕ, ((survivors z y a).card : ℝ) ≤
      ∑ p ∈ x.primesLE \ z.primesLE, F ((y + p - 1) / p) := by
  obtain ⟨a, ha⟩ := (le_Y_iff_covered x y).mp h
  let hit := fun p => (survivors z y a).filter (fun n => n % p = a p % p)
  have sub : survivors z y a ⊆ (x.primesLE \ z.primesLE).biUnion hit := by
    intro n hn
    obtain ⟨hin, hmiss⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hprime, hm⟩ := ha n hin
    have hpz : p ∉ z.primesLE := fun h => hmiss p h hm
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp, hprime⟩, hpz⟩,
      mem_filter.mpr ⟨hn, hm⟩⟩
  have hc := (card_le_card sub).trans Finset.card_biUnion_le
  refine ⟨a, (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_⟩
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpx, hpz⟩ := mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primesLE hpx
  have hgt : z < p := Nat.lt_of_not_ge fun hle => hpz (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
  obtain ⟨A, hA, he, hb⟩ := progression_lift hprime hgt y a
  change A.card = (hit p).card at he
  rw [← he]
  exact hF _ A hA hb

end Erdos687.TwoStage

/-! A lower bound for the reciprocal sum over squarefree integers. -/

namespace Erdos687.Progression

open Finset

/-- The majorant `2/m - 2/(m+1)` telescopes. -/
private theorem sum_inverse_squares (Q : ℕ) :
    (∑ m ∈ Icc 1 Q, ((m : ℝ) ^ 2)⁻¹) ≤ 2 - 2 / ((Q : ℝ) + 1) := by
  induction Q with
  | zero => norm_num
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hstep : (((Q : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / (Q + 1 : ℝ) - 2 / ((Q : ℝ) + 1 + 1) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) Q]
    linarith

/-- Every positive integer factors as a square times a squarefree integer.
Extending both factors up to `Q` can only increase the sum. -/
theorem square_sum_two (Q : ℕ) :
    Real.log Q ≤ 2 * (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (d : ℝ)⁻¹) := by
  let S := (Icc 1 Q).filter Squarefree
  let f : ℕ × ℕ → ℕ := fun z => z.1 ^ 2 * z.2
  have sub : Icc 1 Q ⊆ ((Icc 1 Q) ×ˢ S).image f := by
    intro n hn
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hn
    obtain ⟨d, m, hd, hm, hprod, hfree⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have hdQ := (Nat.le_of_dvd hn1 (show d ∣ n from ⟨m ^ 2, by rw [mul_comm, hprod]⟩)).trans hnQ
    have hmQ := (Nat.le_of_dvd hn1 (show m ∣ n from ⟨m * d, by rw [← mul_assoc, ← sq, hprod]⟩)).trans hnQ
    exact mem_image.mpr ⟨(m, d), mem_product.mpr ⟨mem_Icc.mpr ⟨hm, hmQ⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hdQ⟩, hfree⟩⟩, hprod⟩
  have hlog := log_le_harmonic_floor (Q : ℝ) (Nat.cast_nonneg _)
  simp only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] at hlog
  calc
    Real.log Q ≤ ∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹ := hlog
    _ ≤ ∑ n ∈ ((Icc 1 Q) ×ˢ S).image f, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ z ∈ (Icc 1 Q) ×ˢ S, (f z : ℝ)⁻¹ :=
      Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ m ∈ Icc 1 Q, ((m : ℝ) ^ 2)⁻¹) * ∑ d ∈ S, (d : ℝ)⁻¹ := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [f, Nat.cast_mul, Nat.cast_pow, mul_inv, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((sum_inverse_squares Q).trans (sub_le_self _ (by positivity))) (by positivity)

theorem square_sum (Q : ℕ) :
    Real.log Q ≤ 4 * (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (d : ℝ)⁻¹) :=
  (square_sum_two Q).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end Erdos687.Progression

namespace Erdos687.Progression
open Finset
noncomputable section

/-- The Chinese remainder theorem averages a product of independent local functions. -/
theorem crt_average (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ range (∏ p ∈ s, p), ∏ p ∈ s, g p (n % p) =
      ∏ p ∈ s, ∑ i ∈ range p, g p i := by
  rw [Finset.prod_sum]
  let M := ∏ p ∈ s, p
  refine Finset.sum_bij (fun n _ p _ => n % p) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_pi.mpr fun p hp => mem_range.mpr (Nat.mod_lt _ (hs p hp).pos)
  · intro a ha b hb he
    have ha' : a < M := mem_range.mp ha
    have hb' : b < M := mem_range.mp hb
    have aux {a b : ℕ} (hab : a ≤ b) (h : b < M)
        (heq : ∀ p ∈ s, a % p = b % p) : a = b := by
      have hd : M ∣ b-a := by
        refine prod_primes_dvd _ (fun p hp => (hs p hp).prime) ?_
        intro p hp
        exact (Nat.modEq_iff_dvd' hab).mp (heq p hp)
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < b-a) hd
      omega
    rcases le_total a b with h|h
    · exact aux h hb' (fun p hp => congrArg (fun f : ∀ p ∈ s, ℕ => f p hp) he)
    · exact (aux h ha' (fun p hp => congrArg (fun f : ∀ p ∈ s, ℕ => f p hp) he.symm)).symm
  · intro f hf
    let a : ℕ → ℕ := fun p => if h : p ∈ s then f p h else 0
    have h0 : ∀ p ∈ s, id p ≠ 0 := fun p hp => (hs p hp).ne_zero
    have hpair : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
    let n := Nat.chineseRemainderOfFinset a id s h0 hpair
    refine ⟨n,mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod _ _ h0 hpair),?_⟩
    funext p hp
    have hm : (n : ℕ) ≡ f p hp [MOD p] := by
      simpa only [a,dif_pos hp,id_eq] using n.2 p hp
    exact Nat.mod_eq_of_modEq hm (mem_range.mp (mem_pi.mp hf p hp))
  · intro n hn
    exact (Finset.prod_attach s (fun p => g p (n % p))).symm

/-- A centered local factor. It equals 1/p at any point that survives p. -/
def localTerm (a : ℕ → ℕ) (p i : ℕ) : ℝ :=
  (p : ℝ)⁻¹ - if i = a p % p then 1 else 0

def weight (a : ℕ → ℕ) (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, localTerm a p (n % p)

lemma local_zero (a : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ range p, localTerm a p i = 0 := by
  have h : a p % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hz : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [localTerm,sum_sub_distrib,h,hz]

lemma local_energy (a : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ range p, localTerm a p i * localTerm a p i = 1 - (p : ℝ)⁻¹ := by
  have h : a p % p ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hz : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he (i : ℕ) : localTerm a p i * localTerm a p i =
      ((p : ℝ)⁻¹)^2 + if i = a p % p then 1 - 2 * (p : ℝ)⁻¹ else 0 := by
    unfold localTerm
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, sum_ite_eq', if_pos h]
  field_simp
  ring

lemma weight_bound (a : ℕ → ℕ) (d n : ℕ) : |weight a d n| ≤ 1 := by
  unfold weight
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have hu : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp'
  have hl : 0 ≤ (p : ℝ)⁻¹ := by positivity
  unfold localTerm
  rw [abs_le]
  split <;> constructor <;> linarith

lemma diag (a : ℕ → ℕ) {d : ℕ} (hd : Squarefree d) :
    ∑ n ∈ range d, weight a d n * weight a d n ≤ 1 := by
  have hp : ∀ p ∈ d.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have h := crt_average d.primeFactors hp (fun p i => localTerm a p i * localTerm a p i)
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  simp only [weight, ← prod_mul_distrib]
  rw [h]
  apply Finset.prod_le_one
  · exact fun p _ => sum_nonneg (fun i _ => mul_self_nonneg _)
  · intro p hpp
    rw [local_energy a (hp p hpp)]
    exact sub_le_self _ (by positivity)

lemma eq_prod_union (a : ℕ → ℕ) (s : Finset ℕ) (d n : ℕ)
    (h : d.primeFactors ⊆ s) :
    (∏ p ∈ s, if p ∈ d.primeFactors then localTerm a p (n % p) else 1) =
      weight a d n := by
  rw [← Finset.prod_filter]
  have he : s.filter (fun p => p ∈ d.primeFactors) = d.primeFactors :=
    Finset.Subset.antisymm (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp => mem_filter.mpr ⟨h hp,hp⟩)
  rw [he]
  rfl

def period (d e : ℕ) : ℕ := ∏ p ∈ d.primeFactors ∪ e.primeFactors, p

lemma period_pos (d e : ℕ) : 0 < period d e := by
  apply Finset.prod_pos
  intro p hp
  rcases mem_union.mp hp with h|h <;> exact (Nat.prime_of_mem_primeFactors h).pos

lemma period_le {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) : period d e ≤ d * e := by
  have hm := Finset.prod_union_inter (s₁:=d.primeFactors) (s₂:=e.primeFactors) (f:=fun p => p)
  rw [Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_of_squarefree he] at hm
  refine le_trans ?_ (le_of_eq hm)
  exact Nat.le_mul_of_pos_right _ (prod_pos fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_inter.mp h).1).pos)

lemma period_shift (a : ℕ → ℕ) (d e n : ℕ) :
    weight a d (n + period d e) * weight a e (n + period d e) =
      weight a d n * weight a e n := by
  have aux (k : ℕ) (hs : k.primeFactors ⊆ d.primeFactors ∪ e.primeFactors) :
      weight a k (n + period d e) = weight a k n := by
    unfold weight
    refine prod_congr rfl fun p hp => ?_
    have hd : p ∣ period d e :=
      Finset.dvd_prod_of_mem (fun t => t) (hs hp)
    have heq : (n + period d e) % p = n % p := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
    rw [heq]
  rw [aux d subset_union_left, aux e subset_union_right]

lemma off_diag (a : ℕ → ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e) :
    ∑ n ∈ range (period d e), weight a d n * weight a e n = 0 := by
  let s := d.primeFactors ∪ e.primeFactors
  have hp : ∀ p ∈ s, p.Prime := by
    intro p h
    rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
  let f := fun (k p i : ℕ) => if p ∈ k.primeFactors then localTerm a p i else 1
  have heq (n : ℕ) : weight a d n * weight a e n =
      ∏ p ∈ s, f d p (n % p) * f e p (n % p) := by
    rw [prod_mul_distrib]
    exact congrArg₂ (· * ·) (eq_prod_union a s d n subset_union_left).symm
      (eq_prod_union a s e n subset_union_right).symm
  simp_rw [heq]
  rw [show period d e = ∏ p ∈ s, p from rfl,
      crt_average s hp (fun p i => f d p i * f e p i)]
  have hm : ¬ ∀ p, p ∈ d.primeFactors ↔ p ∈ e.primeFactors := by
    intro h
    have hh := Finset.ext h
    exact hne ((Nat.prod_primeFactors_of_squarefree hd).symm.trans
      ((congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) hh).trans (Nat.prod_primeFactors_of_squarefree he)))
  obtain ⟨p,hp'⟩ := not_forall.mp hm
  by_cases hdp : p ∈ d.primeFactors
  · have hnp : p ∉ e.primeFactors := fun h => hp' (iff_of_true hdp h)
    apply Finset.prod_eq_zero (mem_union_left _ hdp)
    simpa only [f,if_pos hdp,if_neg hnp,mul_one] using local_zero a (Nat.prime_of_mem_primeFactors hdp)
  · have hep : p ∈ e.primeFactors := by
      by_contra hh
      exact hp' (iff_of_false hdp hh)
    apply Finset.prod_eq_zero (mem_union_right _ hep)
    simpa only [f,if_neg hdp,if_pos hep,one_mul] using local_zero a (Nat.prime_of_mem_primeFactors hep)

lemma periodic_upper (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (hp : ∀ n, f (n+m) = f n)
    (hu : ∀ n, f n ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (h : ∑ n ∈ range m, f n ≤ (m : ℝ)*r) (t : ℕ) :
    ∑ n ∈ range t, f n ≤ (t : ℝ)*r + m := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < m
    · calc
        _ ≤ ∑ _n ∈ range t, (1:ℝ) := sum_le_sum fun i _ => hu i
        _ = (t : ℝ) := by simp
        _ ≤ (m : ℝ) := by exact_mod_cast ht.le
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
      have hv := ih u (by omega)
      rw [sum_range_add, Nat.cast_add]
      simp_rw [show ∀ i, f (m+i) = f i from fun i => by rw [Nat.add_comm, hp]]
      linarith

theorem gram_bound (a : ℕ → ℕ) (t : ℕ) {d e : ℕ}
    (hd : Squarefree d) (he : Squarefree e) :
    ∑ n ∈ range t, weight a d n * weight a e n ≤
      (if e = d then (t : ℝ) * (d : ℝ)⁻¹ else 0) + d * (e : ℝ) := by
  have hu (n : ℕ) : weight a d n * weight a e n ≤ 1 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_one₀ (weight_bound ..) (abs_nonneg _) (weight_bound ..)
  have hle : (period d e : ℝ) ≤ (d : ℝ) * e := by exact_mod_cast period_le hd he
  refine le_trans ?_ (add_le_add_right hle _)
  by_cases heq : e = d
  · subst e
    rw [if_pos rfl]
    refine periodic_upper _ _ (period_pos d d) (period_shift a d d) hu _ (by positivity) ?_ _
    rw [period, Finset.union_idempotent, Nat.prod_primeFactors_of_squarefree hd,
      mul_inv_cancel₀ (by exact_mod_cast hd.ne_zero : (d:ℝ) ≠ 0)]
    exact diag a hd
  · rw [if_neg heq]
    have hh := periodic_upper _ _ (period_pos d e) (period_shift a d e) hu 0 le_rfl
      (by rw [off_diag a hd he (Ne.symm heq),mul_zero]) t
    simpa only [mul_zero] using hh

end
end Erdos687.Progression

namespace Erdos687.Progression
open Finset
noncomputable section

def moduli (Q : ℕ) := (Icc 1 Q).filter Squarefree
def mass (Q : ℕ) : ℝ := ∑ d ∈ moduli Q, (d : ℝ)⁻¹
def detector (a : ℕ → ℕ) (Q n : ℕ) : ℝ := ∑ d ∈ moduli Q, weight a d n

theorem equiv_on_survivors {Q z n : ℕ} (hQ : Q ≤ z)
    (a : ℕ → ℕ) (ha : ∀ p ∈ z.primesLE, n % p ≠ a p % p) :
    detector a Q n = mass Q := by
  unfold detector mass
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hd',hs⟩ := mem_filter.mp hd
  obtain ⟨hd1,hdQ⟩ := mem_Icc.mp hd'
  calc
    weight a d n = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ := by
      refine prod_congr rfl fun p hp => ?_
      have hx := (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)).trans (hdQ.trans hQ)
      have hy := ha p (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_of_mem_primeFactors hp⟩)
      exact (show localTerm a p (n % p) = _ by rw [localTerm, if_neg hy, sub_zero])
    _ = _ := by
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]

lemma mass_one {Q : ℕ} (hq : 1 ≤ Q) : 1 ≤ mass Q := by
  have h1 : 1 ∈ moduli Q := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hq⟩,squarefree_one⟩
  have h := Finset.single_le_sum (s := moduli Q) (f := fun d : ℕ => (d:ℝ)⁻¹)
    (fun i _ => by positivity) h1
  simpa [mass] using h

lemma err_mass (Q : ℕ) : (∑ d ∈ moduli Q, (d:ℝ)) ≤ (Q:ℝ)^2 := by
  have hc : (moduli Q).card ≤ Q := by
    refine (card_filter_le ..).trans ?_
    simp
  calc
    _ ≤ ∑ _ ∈ moduli Q, (Q:ℝ) := sum_le_sum (fun d hd =>
      Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2)
    _ = ((moduli Q).card : ℝ) * Q := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by rw [sq]; gcongr

lemma second_moment (t Q : ℕ) (a : ℕ → ℕ) :
    ∑ n ∈ range t, (detector a Q n)^2 ≤ (t:ℝ) * mass Q + (Q:ℝ)^4 := by
  let S := moduli Q
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ n ∈ range t, weight a d n * weight a e n := by
      simp only [detector,sq,Finset.sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, ((if e = d then (t:ℝ) * (d:ℝ)⁻¹ else 0) + (d:ℝ) * (e:ℝ)) :=
      sum_le_sum (fun _ hd => sum_le_sum fun _ he =>
        gram_bound a t (mem_filter.mp hd).2 (mem_filter.mp he).2)
    _ = (t : ℝ) * mass Q + (∑ d ∈ S, (d:ℝ))^2 := by
      rw [sq, Finset.sum_mul_sum]
      simp only [sum_add_distrib,sum_ite_eq',mass,Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun d hd => if_pos hd
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by positivity) (err_mass Q) 2
      rw [← pow_mul] at h
      exact add_le_add le_rfl h

/-- Every set of positions omitting one class per prime through z is sparse.
The estimate is uniform in the omitted classes and in the origin. -/
theorem thin {Q z t : ℕ} (hQ : 1 ≤ Q) (hz : Q ≤ z) (ht : Q^4 ≤ t)
    (A : Finset ℕ) (hA : A ⊆ range t)
    (ha : ∃ a : ℕ → ℕ, ∀ n ∈ A, ∀ p ∈ z.primesLE, n % p ≠ a p % p) :
    (A.card:ℝ) * Real.log Q ≤ 4 * t := by
  obtain ⟨a,hh⟩ := ha
  have hm := mass_one hQ
  have hm' : 0 < mass Q := by linarith
  have hsum : (A.card:ℝ) * (mass Q)^2 ≤ (t:ℝ)*mass Q + (Q:ℝ)^4 := by
    refine le_trans ?_ (second_moment t Q a)
    calc
      _ = ∑ _n ∈ A, (mass Q)^2 := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ n ∈ A, (detector a Q n)^2 :=
        sum_congr rfl fun n hn => by rw [equiv_on_survivors hz a (hh n hn)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
  have he : (Q:ℝ)^4 ≤ (t:ℝ) * mass Q :=
    (show (Q:ℝ)^4 ≤ t by exact_mod_cast ht).trans (le_mul_of_one_le_right (by positivity) hm)
  have h1 : (A.card:ℝ) * mass Q ≤ 2 * t := by
    apply le_of_mul_le_mul_right _ hm'
    nlinarith only [hsum,he]
  have hl : Real.log Q ≤ 2 * mass Q := square_sum_two Q
  linarith only [h1,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) A.card)]

end
end Erdos687.Progression

namespace Erdos687.TwoStage
open Finset Real Filter

/-- If a complete cover uses all primes up to x, the tail above z can only pay
for the survivors of the initial sieve with the following capacity. -/
theorem tail {x z y Q : ℕ} (hq : 1 ≤ Q) (hz : Q ≤ z) (hy : Q^4 * x ≤ y)
    (a : ℕ → ℕ) (ha : ∀ n ∈ Icc 1 y, ∃ p ≤ x, Nat.Prime p ∧ n ≡ a p [MOD p]) :
    ((survivors z y a).card : ℝ) * log Q ≤
      ∑ p ∈ x.primesLE \ z.primesLE, 4 * (((y+p-1)/p : ℕ) : ℝ) := by
  let hit := fun p => (survivors z y a).filter (fun n => n % p = a p % p)
  have sub : survivors z y a ⊆ (x.primesLE \ z.primesLE).biUnion hit := by
    intro n hn
    obtain ⟨hin, hmiss⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hprime, hm⟩ := ha n hin
    have hpz : p ∉ z.primesLE := fun h => hmiss p h hm
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp, hprime⟩, hpz⟩,
      mem_filter.mpr ⟨hn, hm⟩⟩
  have hc := (card_le_card sub).trans Finset.card_biUnion_le
  have hlog : 0 ≤ log Q := log_nonneg (by exact_mod_cast hq)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) hlog) ?_
  rw [Nat.cast_sum, sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpx, hpz⟩ := mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primesLE hpx
  have hgt : z < p := Nat.lt_of_not_ge fun hle => hpz (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
  obtain ⟨A, hA, he, hb⟩ := progression_lift hprime hgt y a
  change A.card = (hit p).card at he
  rw [← he]
  have hlen : Q^4 ≤ (y+p-1) / p := by
    rw [Nat.le_div_iff_mul_le hprime.pos]
    have := (Nat.mul_le_mul_left (Q^4) (Nat.le_of_mem_primesLE hpx)).trans hy
    omega
  exact Progression.thin hq hz hlen A hA hb

theorem last_half {x y Q : ℕ} (hq : 1 ≤ Q) (hz : Q ≤ x/2) (hy : Q^4 * x ≤ y)
    (a : ℕ → ℕ) (ha : ∀ n ∈ Icc 1 y, ∃ p ≤ x, Nat.Prime p ∧ n ≡ a p [MOD p]) :
    ((survivors (x/2) y a).card : ℝ) * log Q * x ≤
      16 * (y : ℝ) * x.primeCounting := by
  have hxy : x ≤ y :=
    (Nat.le_mul_of_pos_left x (by positivity : 0 < Q^4)).trans hy
  let T := x.primesLE \ (x/2).primesLE
  have hT : T.card ≤ x.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card sdiff_subset
  have h0 := mul_le_mul_of_nonneg_right (tail hq hz hy a ha) (Nat.cast_nonneg (α:=ℝ) x)
  refine le_trans h0 ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _p ∈ T, 16 * (y:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpx,hpn⟩ := mem_sdiff.mp hp
      have hp' := Nat.le_of_mem_primesLE hpx
      have hp'' : x/2 < p := Nat.lt_of_not_ge fun h =>
        hpn (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primesLE hpx⟩)
      have hm : (y+p-1)/p * x ≤ 4*y := by
        have hle := Nat.mul_le_mul_left ((y+p-1)/p) (show x ≤ 2*p by omega)
        have hdiv := Nat.div_mul_le_self (y+p-1) p
        rw [mul_left_comm] at hle
        omega
      have hm' : (((y+p-1)/p : ℕ) : ℝ) * x ≤ 4 * (y:ℝ) := by exact_mod_cast hm
      linarith
    _ = 16 * (y : ℝ) * T.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by gcongr

end Erdos687.TwoStage

namespace Erdos687.TwoStage
open Real Filter Finset
/-- For all sufficiently large cutoffs, every assignment attaining the maximum has
already covered nearly the entire interval by the time the first half of the
prime range has been used. This is uniform in the assignment. -/
theorem few_survivors :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,
      (∀ n ∈ Icc 1 (Y x), ∃ p ≤ x, Nat.Prime p ∧ n ≡ a p [MOD p]) →
      ((survivors (x/2) (Y x) a).card : ℝ) * log x * log (log x) ≤
        1024 * (Y x : ℝ) := by
  filter_upwards [eventually_pi_four,enough_room,eventually_gt_atTop (1:ℕ)]
    with x hpi hroom hx a ha
  obtain ⟨Q,hq,hz,hy,hlog⟩ := hroom
  have hp : 0 < log x := Real.log_pos (by exact_mod_cast hx)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hhalf := last_half hq hz hy a ha
  let u : ℝ := (survivors (x/2) (Y x) a).card
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have h₁ : u * log x * log Q ≤ 64 * Y x := by
    apply le_of_mul_le_mul_right _ hx'
    have h₂ := mul_le_mul_of_nonneg_right hhalf hp.le
    have h₃ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hpi) (Nat.cast_nonneg (α:=ℝ) (Y x))
    unfold u
    linarith only [h₂,h₃]
  have h₄ := mul_le_mul_of_nonneg_left hlog (mul_nonneg hu hp.le)
  change u * log x * log (log x) ≤ 1024 * (Y x : ℝ)
  linarith only [h₁,h₄]

end Erdos687.TwoStage

/-! A finite exponential moment estimate for bounded centered variables. -/

namespace Erdos687.Rarity

open Finset Real

theorem exp_quadratic_bound (u : ℝ) :
    exp u ≤ 1 + u + u ^ 2 * exp |u| := by
  have h : exp u - 1 ≤ u * exp u := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    linarith
  calc
    _ ≤ 1 + u + u * (exp u - 1) := by linarith
    _ ≤ _ := by
      apply add_le_add_right
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left h hu
      · have hlow : u ≤ exp u - 1 := by linarith [Real.add_one_le_exp u]
        calc
          _ ≤ u * u := mul_le_mul_of_nonpos_left hlow hu
          _ ≤ _ := by
            rw [← sq]
            exact le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp_iff.mpr (abs_nonneg u))

theorem mgf {p : ℕ} (X : ℕ → ℝ) (μ B t V : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (hV : 0 ≤ V) (hmean : ∑ i ∈ range p, (X i - μ) = 0)
    (hB : ∀ i ∈ range p, |X i - μ| ≤ B)
    (hvar : ∑ i ∈ range p, (X i - μ)^2 ≤ p * V) :
    ∑ i ∈ range p, exp (t * (X i - μ)) ≤
      (p : ℝ) * exp (t^2 * exp (t * B) * V) := by
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hp.le
  let c := t^2 * exp (t * B)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ i ∈ range p, (1 + t * (X i - μ) + (X i - μ)^2 * c) := by
      refine Finset.sum_le_sum fun i hi => (exp_quadratic_bound _).trans ?_
      have he : exp |t * (X i - μ)| ≤ exp (t * B) := by
        rw [Real.exp_le_exp, abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hB i hi) ht
      have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (t * (X i - μ)))
      unfold c
      linarith only [hh]
    _ = (p : ℝ) + (∑ i ∈ range p, (X i - μ)^2) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hmean, Finset.sum_const, Finset.card_range]
      simp
    _ ≤ (p : ℝ) + (p * V) * c :=
      add_le_add_right (mul_le_mul hvar le_rfl hc (mul_nonneg hp0 hV)) _
    _ = (p : ℝ) * (c * V + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp0

end Erdos687.Rarity

namespace Erdos687.Rarity
open Finset Real
noncomputable section

/-- The integers in one CRT period represent independent uniform residue choices. -/
def excess (P : Finset ℕ) (X : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (d : ℝ) :=
  (range (∏ p ∈ P, p)).filter (fun b => d ≤ ∑ p ∈ P, (X p (b % p) - μ p))

/-- Exponential bound for the number of choices giving high total multiplicity. -/
theorem crt_excess (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (X : ℕ → ℕ → ℝ) (μ V : ℕ → ℝ) (d B t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ p ∈ P, 0 ≤ V p)
    (hm : ∀ p ∈ P, ∑ i ∈ range p, (X p i - μ p) = 0)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, |X p i - μ p| ≤ B)
    (hvar : ∀ p ∈ P, ∑ i ∈ range p, (X p i - μ p)^2 ≤ (p:ℝ) * V p) :
    ((excess P X μ d).card:ℝ) ≤ ((∏ p ∈ P, p : ℕ):ℝ) *
      exp (t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d) := by
  let g := fun p i => exp (t * (X p i - μ p))
  let W := ∏ p ∈ P, p
  rw [exp_sub,← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ = ∑ _b ∈ excess P X μ d, exp (t*d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ excess P X μ d, ∏ p ∈ P, g p (b%p) := by
      refine sum_le_sum fun b he => ?_
      unfold g
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp he).2 ht)
    _ ≤ ∑ b ∈ range W, ∏ p ∈ P, g p (b%p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => (exp_pos _).le
    _ = ∏ p ∈ P, ∑ i ∈ range p, g p i := Progression.crt_average P hp g
    _ ≤ ∏ p ∈ P, (p:ℝ)*exp (t^2 * exp (t * B) * V p) := by
      exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        fun p h => mgf (X p) (μ p) B t (V p) (hp p h).pos ht (hv p h) (hm p h) (hb p h) (hvar p h)
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_prod]

def hits (S : Finset ℕ) (p i : ℕ) : ℝ := ((S.filter fun n => n % p = i).card:ℝ)
def untouched (S P : Finset ℕ) (b : ℕ) :=
  S.filter fun n => ∀ p ∈ P, n % p ≠ b % p

lemma hit_mean (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ i ∈ range p, (hits S p i - (S.card:ℝ)/p) = 0 := by
  have hz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsum : ∑ i ∈ range p, hits S p i = (S.card:ℝ) := by
    simp only [hits, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,Nat.cast_one]
    rw [sum_comm]
    simp [Finset.sum_ite_eq, Nat.mod_lt _ hp]
  rw [sum_sub_distrib, hsum, sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

lemma union_loss (S P : Finset ℕ) (b : ℕ) :
    (S.card : ℝ) ≤ ((untouched S P b).card : ℝ) + ∑ p ∈ P, hits S p (b%p) := by
  let F := fun p => S.filter fun n => n%p = b%p
  have hs : S ⊆ untouched S P b ∪ P.biUnion F := by
    intro n hn
    by_cases h : ∀ p ∈ P, n % p ≠ b % p
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    push Not at h
    obtain ⟨p,hp,he⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,he⟩⟩)
  have h := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (s:=P) (t:=F)) _))
  unfold hits
  exact_mod_cast h

theorem rare_cover (S P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (V : ℕ → ℝ) (R d B t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ p ∈ P, 0 ≤ V p)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card:ℝ)/p| ≤ B)
    (hvar : ∀ p ∈ P, ∑ i ∈ range p, (hits S p i - (S.card:ℝ)/p)^2 ≤ (p:ℝ) * V p)
    (hd : R + d + (∑ p ∈ P, (S.card:ℝ) / p) ≤ S.card) :
    (((range (∏ p ∈ P, p)).filter fun b => ((untouched S P b).card:ℝ) ≤ R).card:ℝ) ≤
      ((∏ p ∈ P, p : ℕ):ℝ) * exp (t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d) := by
  refine le_trans ?_ (crt_excess P hp (hits S) (fun p => (S.card:ℝ) / p) V d B t ht hv
    (fun p h => hit_mean S (hp p h).pos) hb hvar)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h₁,?_⟩
  rw [sum_sub_distrib]
  linarith only [hd,h₂,union_loss S P b]

/-- A union bound valid even if the set to be covered is chosen after the
random classes are revealed. Both the threshold and the variance data may
depend on the set. -/
theorem adaptive (F : Finset (Finset ℕ)) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (R : Finset ℕ → ℝ) (g : ℝ)
    (hdata : ∀ S ∈ F, ∃ (V : ℕ → ℝ) (d B t : ℝ), 0 ≤ t ∧
      (∀ p ∈ P, 0 ≤ V p) ∧
      (∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card:ℝ)/p| ≤ B) ∧
      (∀ p ∈ P, ∑ i ∈ range p, (hits S p i - (S.card:ℝ)/p)^2 ≤ (p:ℝ) * V p) ∧
      R S + d + (∑ p ∈ P, (S.card:ℝ) / p) ≤ S.card ∧
      t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d ≤ -g) :
    (((range (∏ p ∈ P, p)).filter fun b => ∃ S ∈ F, ((untouched S P b).card:ℝ) ≤ R S).card:ℝ)
      ≤ (F.card:ℝ) * (((∏ p ∈ P, p : ℕ):ℝ) * exp (-g)) := by
  classical
  let W := ∏ p ∈ P, p
  let bad := fun S => (range W).filter fun b => ((untouched S P b).card:ℝ) ≤ R S
  have sub : ((range W).filter fun b => ∃ S ∈ F, ((untouched S P b).card:ℝ) ≤ R S) ⊆
      F.biUnion bad := by
    intro b hb
    obtain ⟨hw,S,hs,h⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨hw,h⟩⟩
  have hc := (card_le_card sub).trans card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _S ∈ F, (W:ℝ) * exp (-g) := by
      refine sum_le_sum fun S hs => ?_
      obtain ⟨V,d,B,t,ht,hv,hb,hvar,hd,he⟩ := hdata S hs
      exact (rare_cover S P hp V (R S) d B t ht hv hb hvar hd).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (Nat.cast_nonneg _))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end
end Erdos687.Rarity

#print axioms Erdos687.Quant.quantitative_lower
#print axioms Erdos687.TwoStage.complete
#print axioms Erdos687.TwoStage.necessary_parity
#print axioms Erdos687.TwoStage.short_iff_parity
#print axioms Erdos687.TwoStage.progression_lift
#print axioms Erdos687.Progression.square_sum_two
#print axioms Erdos687.Progression.crt_average
#print axioms Erdos687.Progression.off_diag
#print axioms Erdos687.Progression.second_moment
#print axioms Erdos687.Progression.thin
#print axioms Erdos687.TwoStage.tail
#print axioms Erdos687.TwoStage.last_half
#print axioms Erdos687.TwoStage.few_survivors
#print axioms Erdos687.Rarity.crt_excess
#print axioms Erdos687.Rarity.rare_cover
#print axioms Erdos687.Rarity.adaptive
