import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Erdős 687 part i | standalone Lean verification

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run with lake env lean -s65536 PrimeWalk687.lean in that Mathlib checkout.

The initial definitions and primorial lemma are from Green 46 and Erdős 687
in google-deepmind/formal-conjectures, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The source license notice is reproduced below.

PrimeWalk.accuracy and PrimeWalk.equiv prove the finite error estimate
and asymptotic equivalence. PrimeWalk.comparison is the two-sided bound.
The final section proves x = o(Y(x)) by an elementary greedy sieve.
There are no placeholders in this standalone file.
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
# A finite random-walk estimate for prime residue coverings

For x ≥ 3 the function F defined below satisfies |F(x) − Y(x)| ≤ 2.
In particular F is asymptotically equivalent to Y. The calculation uses x,
the primes up to x and residue counts of finite patterns.
It involves no optimization over coverings.

This is an analytic comparison. The computation grows very rapidly.
It leaves open the order of growth in familiar functions of x and
does not establish the conjectured almost-linear upper bound.

The proof interprets a local-product recursion as the total surviving
mass of a simple symmetric walk. At each integer coprime to the
primorial, the walker is killed with probability one half before
stepping. The walker can cross those sites. Two sine barriers give
bounds at every time t. An exponential-polynomial bound on the length
of a covered interval gives a sufficient observation time in advance.
-/

namespace PrimeWalk
open Finset Real
noncomputable section

/-- The local factor at p counts the residues missed by a finite pattern. -/
def factors (x : ℕ) (s : Finset ℕ) : ℝ :=
  ((∏ p ∈ x.primesLE, (p - (s.image (fun j => j % p)).card) : ℕ) : ℝ)

/-- A finite recursion on prime pattern counts. Each step averages the
two possible directions and subtracts half the contribution with one
additional marked point. This definition requires neither shifts over a
primorial period nor a search over coverings. -/
def response (x : ℕ) : ℕ → ℕ → Finset ℕ → ℝ
  | 0, _, s => factors x s
  | t+1, a, s =>
    (response x t a s + response x t (a+2) s) / 2 -
    (response x t a (insert (a+t+1) s) +
      response x t (a+2) (insert (a+t+1) s)) / 4

/-- The observation time is fixed in advance from the number of primes. -/
def horizon (x : ℕ) : ℕ := (2 ^ x.primeCounting + 3)^3 * (4*x + 4)

/-- Read off a length from the decay per step of the total surviving mass. -/
def estimate (x : ℕ) : ℝ :=
  π / arccos ((response x (horizon x) 0 ∅) ^ ((horizon x : ℝ)⁻¹)) - 2

end
end PrimeWalk

/-!
# An elementary bound for Erdős 687

One residue per prime gives a product of binomials in roots of unity.
Expanding the product yields at most `2 ^ x.primeCounting` geometric
sequences. An elementary recurrence bounds the initial run of zeros.
-/

namespace PrimeWalk

open Finset

/-- Eliminate one base at a time. This works even for repeated bases. -/
private theorem geometric_sum_vanishes {ι : Type*} (s : Finset ι) (r c : ι → ℂ)
    (h : ∀ n < s.card, ∑ i ∈ s, r i ^ (n + 1) * c i = 0) :
    ∀ n : ℕ, ∑ i ∈ s, r i ^ (n + 1) * c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    let d := fun i => (r i - r a) * c i
    have recEq (n : ℕ) :
        (∑ i ∈ insert a s, r i ^ (n + 1 + 1) * c i) -
            r a * (∑ i ∈ insert a s, r i ^ (n + 1) * c i) =
            ∑ i ∈ s, r i ^ (n + 1) * d i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha]
      have cancel : r a ^ (n + 1 + 1) * c a - r a * (r a ^ (n + 1) * c a) = 0 := by
        rw [pow_succ]
        ring
      rw [cancel, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      unfold d
      ring
    rw [Finset.card_insert_of_notMem ha] at h
    have hd : ∀ n < s.card, ∑ i ∈ s, r i ^ (n + 1) * d i = 0 := by
      intro n hn
      rw [← recEq n, h (n + 1) (by omega), h n (by omega), mul_zero, sub_zero]
    intro n
    induction n with
    | zero => exact h 0 (by omega)
    | succ n hn =>
      have hz := (recEq n).trans (ih d hd n)
      rw [hn, mul_zero, sub_zero] at hz
      exact hz

/-- An interval covered by one residue for each prime up to `x` has length
strictly less than `2 ^ x.primeCounting`. -/
theorem lt_two_pow_primeCounting_of_isCoveredByResidues {x y : ℕ}
    (h : Green46.IsCoveredByResidues x y) : y < 2 ^ x.primeCounting := by
  obtain ⟨a, ha⟩ := h
  by_contra! hy
  let z := fun p : ℕ => Complex.exp (2 * Real.pi * Complex.I / p)
  have hz (p : ℕ) (hp : p.Prime) (n : ℕ) :
      z p ^ n = z p ^ a p ↔ n ≡ a p [MOD p] := by
    have hprim : IsPrimitiveRoot (z p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    rw [(hprim.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq, ← hprim.eq_orderOf]
  let r := fun t : Finset ℕ => ∏ p ∈ t, z p
  let c := fun t : Finset ℕ => ∏ p ∈ x.primesLE \ t, -(z p ^ a p)
  have vanishes (n : ℕ) :
      (∑ t ∈ x.primesLE.powerset, r t ^ n * c t = 0) ↔
      ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p] := by
    have expand : (∏ p ∈ x.primesLE, (z p ^ n - z p ^ a p)) =
        ∑ t ∈ x.primesLE.powerset, r t ^ n * c t := by
      simp only [sub_eq_add_neg, Finset.prod_add, r, c, Finset.prod_pow]
    rw [← expand, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact ⟨p, hle, hprime, (hz p hprime n).mp (sub_eq_zero.mp he)⟩
    · rintro ⟨p, hle, hprime, hm⟩
      exact ⟨p, Nat.mem_primesLE.mpr ⟨hle, hprime⟩, sub_eq_zero.mpr ((hz p hprime n).mpr hm)⟩
  have init : ∀ n < x.primesLE.powerset.card,
      ∑ t ∈ x.primesLE.powerset, r t ^ (n + 1) * c t = 0 := by
    intro n hn
    rw [Finset.card_powerset, Nat.primesLE_card_eq_primeCounting] at hn
    exact (vanishes _).mpr (ha (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have impossible : Green46.IsCoveredByResidues x (primorial x) := by
    refine ⟨a, fun n hn => ?_⟩
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hzero := geometric_sum_vanishes _ r c init (n - 1)
    rw [Nat.sub_add_cancel hn1] at hzero
    exact (vanishes n).mp hzero
  exact (lt_irrefl _) (Erdos687.lt_primorial_of_isCoveredByResidues impossible)

theorem Y_lt_two_pow_primeCounting (x : ℕ) : Erdos687.Y x < 2 ^ x.primeCounting := by
  have bdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
    ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  apply lt_two_pow_primeCounting_of_isCoveredByResidues
  exact Nat.sSup_mem (s := {y : ℕ | Green46.IsCoveredByResidues x y})
    ⟨0, fun _ => 0, fun m hm => by simp at hm⟩ bdd

end PrimeWalk

namespace PrimeWalk

private theorem bounded_cover (x : ℕ) :
    BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
  ⟨primorial x, fun _ h ↦ (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩

private theorem optimal_cover (x : ℕ) :
    Green46.IsCoveredByResidues x (Erdos687.Y x) := by
  have h0 : Green46.IsCoveredByResidues x 0 := by
    refine ⟨fun _ ↦ 0, fun i hi ↦ ?_⟩
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    omega
  exact Nat.sSup_mem ⟨0, h0⟩ (bounded_cover x)

theorem lt_period (x : ℕ) : Erdos687.Y x < primorial x :=
  Erdos687.lt_primorial_of_isCoveredByResidues (optimal_cover x)

theorem rough (x a : ℕ) :
    ∃ j : ℕ, j ≤ Erdos687.Y x ∧ (a+j).Coprime (primorial x) := by
  by_contra h
  have hcover : Green46.IsCoveredByResidues x (Erdos687.Y x + 1) := by
    let c := a * primorial x - a
    have hc : a + c = a * primorial x :=
      Nat.add_sub_of_le (Nat.le_mul_of_pos_right a (primorial_pos x))
    refine ⟨fun _ ↦ c + 1, fun m hm ↦ ?_⟩
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
    have hbad : ¬(a + (m-1)).Coprime (primorial x) :=
      fun hh ↦ h ⟨m-1, by omega, hh⟩
    obtain ⟨p, hp, hd, hx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    refine ⟨p, hp.dvd_primorial_iff.mp hx, hp, Nat.ModEq.add_left_cancel' a ?_⟩
    have hd' : p ∣ a + c := hc.symm ▸ dvd_mul_of_dvd_right hx a
    have he : a + (m-1) ≡ a + c [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hd').symm
    rw [show a + m = a + (m-1) + 1 by omega, ← Nat.add_assoc a c 1]
    exact he.add_right 1
  exact (Nat.not_succ_le_self _) (le_csSup (bounded_cover x) hcover)

theorem block (x b : ℕ) :
    ∃ a : ℕ, b ≤ a ∧ ∀ i : ℕ, 1 ≤ i → i ≤ Erdos687.Y x →
      ¬ (a+i).Coprime (primorial x) := by
  obtain ⟨f, hf⟩ := optimal_cover x
  let s := (Finset.range (x + 1)).filter Nat.Prime
  have hprime (p : ℕ) (hp : p ∈ s) : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hnz : ∀ p ∈ s, id p ≠ 0 := fun p hp ↦ (hprime p hp).ne_zero
  have hpair : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hne ↦ (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne
  let r := Nat.chineseRemainderOfFinset f id s hnz hpair
  have hr : (r : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hnz hpair
  let a := (b + 1) * primorial x - (r : ℕ)
  have hb : b + (r : ℕ) ≤ (b + 1) * primorial x := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right b (primorial_pos x)) hr.le
  have ha : a + (r : ℕ) = (b + 1) * primorial x := Nat.sub_add_cancel (by omega)
  refine ⟨a, by omega, fun i hi hiy ↦ ?_⟩
  obtain ⟨p, hpx, hp, hmod⟩ := hf i (Finset.mem_Icc.mpr ⟨hi, hiy⟩)
  have hps : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpx), hp⟩
  have hdiv := hp.dvd_primorial_iff.mpr hpx
  refine Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, ?_, hdiv⟩
  have he : i ≡ (r : ℕ) [MOD p] := hmod.trans (r.2 p hps).symm
  apply ((he.add_left a).dvd_iff (dvd_refl p)).mpr
  rw [ha]
  exact dvd_mul_of_dvd_right hdiv _

theorem linear (x : ℕ) : x - 1 ≤ Erdos687.Y x := by
  obtain ⟨j, hj, hc⟩ := rough x 2
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show 2 + j ≠ 1 by omega)
  have hpx : p ≤ x := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, hp.dvd_primorial_iff.mpr hpx⟩) hc

theorem bracket (x n : ℕ) (hn : Erdos687.Y x ≤ n) :
    ∃ i j : ℕ, i ≤ n ∧ i+j ≤ Erdos687.Y x + 1 ∧
      (n-i).Coprime (primorial x) ∧ (n+j).Coprime (primorial x) := by
  obtain ⟨k, hk, hcop⟩ := rough x (n - Erdos687.Y x)
  let P := fun m : ℕ ↦ m.Coprime (primorial x)
  let l := Nat.findGreatest P n
  have hleft : l ≤ n := Nat.findGreatest_le n
  have hl : P l := Nat.findGreatest_spec (P := P)
    (show n - Erdos687.Y x + k ≤ n by omega) hcop
  obtain ⟨r, hr, hright⟩ := rough x (l+1)
  have hbig : n < l+1+r := by
    by_contra! hsmall
    have := Nat.le_findGreatest (P := P) hsmall hright
    change l+1+r ≤ l at this
    omega
  refine ⟨n-l, l+1+r-n, by omega, by omega, ?_, ?_⟩
  · rw [Nat.sub_sub_self hleft]
    exact hl
  · rw [Nat.add_sub_of_le hbig.le]
    exact hright

end PrimeWalk

namespace PrimeWalk

open Real Finset
noncomputable section

def angle (d : ℕ) : ℝ := π / (d : ℝ)
def rate (d : ℕ) : ℝ := cos (angle d)
def wave (d i : ℕ) : ℝ := sin ((i : ℝ) * angle d)

lemma angle_pos {d : ℕ} (hd : 2 ≤ d) : 0 < angle d := by
  unfold angle
  positivity

lemma angle_le {d : ℕ} (hd : 2 ≤ d) : angle d ≤ π/2 := by
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hd)

lemma rate_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ rate d := by
  have h := antitoneOn_cos (show angle d ∈ Set.Icc 0 π from
    ⟨(angle_pos hd).le, (angle_le hd).trans (by linarith [pi_pos])⟩)
    (show π/2 ∈ Set.Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩) (angle_le hd)
  simpa [rate] using h

lemma angle_mul {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) * angle d = π := by
  unfold angle
  field_simp

lemma sine_lower {d : ℕ} (hd : 2 ≤ d) : 1 ≤ (d : ℝ) * sin (angle d) := by
  have h := mul_le_sin (angle_pos hd).le (angle_le hd)
  calc
    _ ≤ (d : ℝ) * (2 / π * angle d) := by
      rw [mul_left_comm, angle_mul hd, div_mul_cancel₀ _ pi_pos.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma wave_ge {d i : ℕ} (hi : 1 ≤ i) (hi' : i < d) :
    sin (angle d) ≤ wave d i := by
  have hd : 2 ≤ d := by omega
  have ha := angle_pos hd
  have h1 : angle d ≤ (i : ℝ) * angle d :=
    le_mul_of_one_le_left ha.le (by exact_mod_cast hi)
  have h2 : angle d ≤ π - (i : ℝ) * angle d := by
    have hm := mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ d by exact_mod_cast hi') ha.le
    linarith [angle_mul hd]
  have hn : -(π/2) ≤ angle d := by linarith [pi_pos]
  unfold wave
  by_cases h : (i : ℝ) * angle d ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two hn h h1
  · rw [← Real.sin_pi_sub ((i : ℝ) * angle d)]
    exact sin_le_sin_of_le_of_le_pi_div_two hn (by linarith) h2

lemma wave_rec (d i : ℕ) :
    wave d i + wave d (i+2) = 2 * rate d * wave d (i+1) := by
  unfold wave rate
  push_cast
  rw [sin_add_sin, show ((i : ℝ) * angle d + (i + 2 : ℝ) * angle d) / 2 =
    (i+1 : ℝ) * angle d by ring, show ((i : ℝ) * angle d - (i + 2 : ℝ) * angle d) / 2 =
    -angle d by ring, cos_neg]
  ring

lemma wave_end {d : ℕ} (hd : 2 ≤ d) : wave d d = 0 := by
  rw [wave, angle_mul hd, sin_pi]

lemma wave_two (d : ℕ) : wave d 2 = 2 * rate d * sin (angle d) := by
  simpa [wave] using wave_rec d 0

end
end PrimeWalk

namespace PrimeWalk
open Real Finset
noncomputable section

/-- Survival through t tests from site a+t. A step goes left or right with equal
probability. At a site coprime to the primorial, a fair coin first decides
whether the walk stops. The offset keeps every index in the natural numbers. -/
def heat (x : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, a => (heat x t a + heat x t (a+2)) /
      (if (a+t+1).Coprime (primorial x) then 4 else 2)

/-- Total survival probability over a full period of starting sites. -/
def mass (x t : ℕ) : ℝ := ∑ a ∈ range (primorial x), heat x t a

lemma heat_nn (x t a : ℕ) : 0 ≤ heat x t a := by
  induction t generalizing a with
  | zero => simp [heat]
  | succ t ih =>
    rw [heat]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by split <;> norm_num)

lemma shift (x t a k : ℕ) : heat x t (a + primorial x * k) = heat x t a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [heat, heat, ih, show a + primorial x * k + 2 = a + 2 + primorial x * k by omega, ih,
      show a + primorial x * k + t + 1 = primorial x * k + (a+t+1) by omega]
    simp only [Nat.add_coprime_iff_right (dvd_mul_right (primorial x) k)]

lemma heat_le_mass (x t a : ℕ) : heat x t a ≤ mass x t := by
  have he := shift x t (a % primorial x) (a / primorial x)
  rw [Nat.mod_add_div] at he
  rw [he]
  exact single_le_sum (f := heat x t) (fun i _ => heat_nn x t i)
    (mem_range.mpr (Nat.mod_lt _ (primorial_pos _)))

/-- A walk confined to one interval with no killing gives a lower barrier. -/
lemma lower_wave (x b : ℕ) (hy : 1 ≤ Erdos687.Y x)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ Erdos687.Y x → ¬ (b+i).Coprime (primorial x))
    (t a i : ℕ) (he : a + t = b + i) (hi : i ≤ Erdos687.Y x + 1) :
    rate (Erdos687.Y x+1) ^ t * wave (Erdos687.Y x+1) i ≤ heat x t a := by
  induction t generalizing a i with
  | zero =>
    rw [heat, pow_zero, one_mul]
    exact sin_le_one _
  | succ t ih =>
    by_cases h0 : i = 0
    · subst i
      simpa [wave] using heat_nn x (t+1) a
    by_cases htop : i = Erdos687.Y x + 1
    · rw [htop, wave_end (by omega), mul_zero]
      exact heat_nn _ _ _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h₁ := ih a j (by omega) (by omega)
    have h₂ := ih (a+2) (j+2) (by omega) (by omega)
    have hnc : ¬ (a+t+1).Coprime (primorial x) := by
      rw [show a+t+1 = b+j.succ by omega]
      exact hb _ (by omega) (by omega)
    rw [heat, if_neg hnc, pow_succ]
    have hs := add_le_add h₁ h₂
    rw [← mul_add, wave_rec] at hs
    change _ * wave (Erdos687.Y x+1) (j+1) ≤ _
    linarith only [hs]

theorem mass_lower (x t : ℕ) (hy : 1 ≤ Erdos687.Y x) :
    rate (Erdos687.Y x+1) ^ t ≤ ((Erdos687.Y x+1 : ℕ) : ℝ) * mass x t := by
  obtain ⟨b, hb, h⟩ := block x t
  have hw := lower_wave x b hy h t (b+1-t) 1 (by omega) (by omega)
  have hw' := hw.trans (heat_le_mass _ _ _)
  rw [wave, Nat.cast_one, one_mul] at hw'
  calc
    _ = rate (Erdos687.Y x+1) ^ t * 1 := (mul_one _).symm
    _ ≤ rate (Erdos687.Y x+1) ^ t * (((Erdos687.Y x+1 : ℕ) : ℝ) * sin (angle (Erdos687.Y x+1))) :=
      mul_le_mul_of_nonneg_left (sine_lower (by omega)) (pow_nonneg (rate_nonneg (by omega)) _)
    _ = ((Erdos687.Y x+1 : ℕ) : ℝ) * (rate (Erdos687.Y x+1) ^ t * sin (angle (Erdos687.Y x+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw' (by positivity)

end
end PrimeWalk

namespace PrimeWalk
open Real Finset
noncomputable section

/-- Between two rough sites both sine waves, measured from one site or
the other, are upper barriers. At a rough site use the bound at distance
one on each side. The one-half survival factor pays for the two slopes. -/
lemma upper_wave (x t a i j : ℕ) (ha : Erdos687.Y x < a) (hi : i ≤ a+t)
    (hs : i+j ≤ Erdos687.Y x + 1) (hl : (a+t-i).Coprime (primorial x))
    (hr : (a+t+j).Coprime (primorial x)) :
    heat x t a * sin (angle (Erdos687.Y x+3)) ≤ rate (Erdos687.Y x+3)^t * wave (Erdos687.Y x+3) (i+1) ∧
    heat x t a * sin (angle (Erdos687.Y x+3)) ≤ rate (Erdos687.Y x+3)^t * wave (Erdos687.Y x+3) (j+1) := by
  let d := Erdos687.Y x + 3
  have hd : 2 ≤ d := by unfold d; omega
  induction t generalizing a i j with
  | zero =>
    rw [heat, one_mul, pow_zero, one_mul, one_mul]
    exact ⟨wave_ge (by omega) (by omega), wave_ge (by omega) (by omega)⟩
  | succ t ih =>
    by_cases hc : (a+t+1).Coprime (primorial x)
    · obtain ⟨u, hu, hcu⟩ := rough x (a+t-Erdos687.Y x)
      obtain ⟨v, hv, hcv⟩ := rough x (a+t+2)
      have h₁ := (ih a (Erdos687.Y x-u) 1 ha (by omega) (by omega)
        (by rw [show a+t-(Erdos687.Y x-u) = a+t-Erdos687.Y x+u by omega]; exact hcu) hc).2
      have h₂ := (ih (a+2) 1 v (by omega) (by omega) (by omega)
        (by rw [show a+2+t-1 = a+t+1 by omega]; exact hc)
        (by rw [show a+2+t+v = a+t+2+v by omega]; exact hcv)).1
      rw [wave_two] at h₁ h₂
      have hq : heat x (t+1) a * sin (angle d) ≤ rate d ^ (t+1) * sin (angle d) := by
        rw [heat, if_pos hc, pow_succ]
        unfold d
        linarith only [h₁,h₂]
      have hpow := pow_nonneg (rate_nonneg hd) (t+1)
      exact ⟨hq.trans (mul_le_mul_of_nonneg_left (wave_ge (by omega) (by unfold d; omega)) hpow),
        hq.trans (mul_le_mul_of_nonneg_left (wave_ge (by omega) (by unfold d; omega)) hpow)⟩
    · have hi' : i ≠ 0 := by
        rintro rfl
        exact hc hl
      have hj' : j ≠ 0 := by
        rintro rfl
        exact hc hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
      have h₁ := ih a k (l+2) ha (by omega) (by omega)
        (by rw [show a+t-k = a+t.succ-k.succ by omega]; exact hl)
        (by rw [show a+t+(l+2) = a+t.succ+l.succ by omega]; exact hr)
      have h₂ := ih (a+2) (k+2) l (by omega) (by omega) (by omega)
        (by rw [show a+2+t-(k+2) = a+t.succ-k.succ by omega]; exact hl)
        (by rw [show a+2+t+l = a+t.succ+l.succ by omega]; exact hr)
      rw [heat, if_neg hc, pow_succ]
      constructor
      · have hsum := add_le_add h₁.1 h₂.1
        rw [← mul_add, show k+2+1 = k+1+2 by omega, wave_rec] at hsum
        change _ ≤ _ * wave _ (k+1+1)
        linarith only [hsum]
      · have hsum := add_le_add h₂.2 h₁.2
        rw [← mul_add, show l+2+1 = l+1+2 by omega, wave_rec] at hsum
        change _ ≤ _ * wave _ (l+1+1)
        linarith only [hsum]

lemma point_upper (x t a : ℕ) :
    heat x t a ≤ ((Erdos687.Y x+3 : ℕ) : ℝ) * rate (Erdos687.Y x+3)^t := by
  let b := a + primorial x * 1
  have hb : Erdos687.Y x < b := by unfold b; rw [mul_one]; have := lt_period x; omega
  obtain ⟨i,j,hi,hs,hl,hr⟩ := bracket x (b+t) (by omega)
  have hu := (upper_wave x t b i j hb hi hs hl hr).1
  have he : heat x t b = heat x t a := shift _ _ _ _
  rw [he] at hu
  have h := hu.trans (mul_le_of_le_one_right (pow_nonneg (rate_nonneg (by omega)) _) (sin_le_one _))
  calc
    _ ≤ heat x t a * (((Erdos687.Y x+3 : ℕ) : ℝ) * sin (angle (Erdos687.Y x+3))) :=
      le_mul_of_one_le_right (heat_nn _ _ _) (sine_lower (by omega))
    _ = ((Erdos687.Y x+3 : ℕ) : ℝ) * (heat x t a * sin (angle (Erdos687.Y x+3))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem mass_upper (x t : ℕ) :
    mass x t ≤ (primorial x : ℝ) * ((Erdos687.Y x+3 : ℕ) : ℝ) * rate (Erdos687.Y x+3)^t := by
  unfold mass
  refine (sum_le_sum (s := range (primorial x)) (fun a _ => point_upper x t a)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end
end PrimeWalk

namespace PrimeWalk

open Real

private theorem rate_step {d B : ℕ} (hd : 2 ≤ d) (hB : d+1 ≤ B) :
    1 / (B : ℝ)^3 ≤ rate (d+1) - rate d := by
  have hd' : 2 ≤ d+1 := by omega
  have dp : 0 < (d : ℝ) := by positivity
  have db : (d : ℝ) + 1 ≤ B := by exact_mod_cast hB
  have db' : (d : ℝ) ≤ B := by linarith
  have hm : angle (d+1) ≤ angle d := by
    apply div_le_div_of_nonneg_left pi_pos.le dp
    exact_mod_cast Nat.le_succ d
  have hsum : 1 / (d : ℝ) ≤ sin ((angle d + angle (d+1)) / 2) := by
    refine le_trans ?_ (mul_le_sin (by linarith [angle_pos hd, angle_pos hd'])
      (by linarith [angle_le hd]))
    calc
      _ = 2 / π * (angle d / 2) := by unfold angle; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [angle_pos hd']) (by positivity)
  have hdiff : 1 / ((d : ℝ) * (d+1)) ≤ sin ((angle d - angle (d+1)) / 2) := by
    refine le_trans (le_of_eq ?_) (mul_le_sin (by linarith)
      (by linarith [angle_le hd, angle_pos hd', pi_pos]))
    unfold angle
    push_cast
    field_simp
    ring
  have hden : (d : ℝ) * ((d : ℝ) * (d + 1)) ≤ (B : ℝ)^3 := by
    rw [pow_succ, sq, mul_assoc]
    exact mul_le_mul db' (mul_le_mul db' db (by positivity) (by positivity))
      (by positivity) (by positivity)
  calc
    _ ≤ 1 / ((d : ℝ) * ((d : ℝ) * (d + 1))) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    _ ≤ 2 * (1 / (d : ℝ)) * (1 / ((d : ℝ) * (d + 1))) := by
      rw [← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith [show 0 < 1 / (d : ℝ) by positivity])
        (by positivity)
    _ ≤ 2 * sin ((angle d + angle (d+1)) / 2) * sin ((angle d - angle (d+1)) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) hdiff
        (by positivity) (mul_nonneg (by norm_num) (le_trans (by positivity) hsum))
    _ = _ := by
      unfold rate
      rw [← neg_sub (cos (angle d)) (cos (angle (d+1))), Real.cos_sub_cos]
      ring

theorem amplify {d B : ℕ} (hd : 2 ≤ d) (hB : d + 1 ≤ B) (r : ℕ) :
    (2 : ℝ)^r * rate d ^ (B^3 * r) ≤ rate (d+1) ^ (B^3 * r) := by
  have bp : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  let q : ℝ := 1 / (B : ℝ)^3
  have hq : 0 ≤ q := by unfold q; positivity
  have htwo : 2 ≤ (1 + q)^(B^3) := by
    refine le_trans (le_of_eq ?_) (one_add_mul_le_pow (show -2 ≤ q by linarith) (B^3))
    unfold q
    push_cast
    field_simp
    ring
  have hr : (1+q) * rate d ≤ rate (d+1) := by
    have h := rate_step hd hB
    change q ≤ _ at h
    have hu : rate d ≤ 1 := cos_le_one _
    linarith [mul_le_mul_of_nonneg_left hu hq]
  have hnon := rate_nonneg hd
  calc
    _ ≤ ((1+q)^(B^3))^r * rate d ^ (B^3 * r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) htwo r)
        (pow_nonneg hnon _)
    _ = ((1+q) * rate d) ^ (B^3 * r) := by rw [← pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) hnon) hr _

end PrimeWalk

namespace PrimeWalk

open Finset

private theorem reverse_mod {x a p : ℕ} (ha : a < primorial x) (hp : p ∈ x.primesLE)
    (j : ℕ) : j ≡ primorial x - a [MOD p] ↔ p ∣ a+j := by
  obtain ⟨hpx, hp'⟩ := Nat.mem_primesLE.mp hp
  have hzero : a + (primorial x - a) ≡ 0 [MOD p] := by
    rw [Nat.add_sub_of_le ha.le]
    exact Nat.modEq_zero_iff_dvd.mpr (hp'.dvd_primorial_iff.mpr hpx)
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ (h.add_left a).trans hzero,
    fun h ↦ Nat.ModEq.add_left_cancel' a (h.trans hzero.symm)⟩

private theorem reverse_unique {x a b : ℕ} (ha : a < primorial x) (hb : b < primorial x)
    (hab : ∀ p ∈ x.primesLE, (primorial x - a) ≡ (primorial x - b) [MOD p]) :
    a = b := by
  have aux {u v : ℕ} (hu : u < primorial x) (hv : v < primorial x) (hle : u ≤ v)
      (h : ∀ p ∈ x.primesLE, (primorial x - u) ≡ (primorial x - v) [MOD p]) :
      u = v := by
    have hd : primorial x ∣ v-u := by
      rw [primorial_eq_prod_primesLE]
      refine prod_primes_dvd _ (fun _ hp ↦ (Nat.prime_of_mem_primesLE hp).prime) ?_
      intro p hp
      have hd' := (Nat.modEq_iff_dvd' (show primorial x - v ≤ primorial x - u by omega)).mp
        (h p hp).symm
      rwa [show primorial x - u - (primorial x - v) = v - u by omega] at hd'
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < v-u) hd
    omega
  rcases le_total a b with h|h
  · exact aux ha hb h hab
  · exact (aux hb ha h (fun p hp ↦ (hab p hp).symm)).symm

theorem local_factors (x : ℕ) (s : Finset ℕ) :
    ((range (primorial x)).filter (fun a => ∀ j ∈ s, (a+j).Coprime (primorial x))).card =
    ∏ p ∈ x.primesLE, (p - (s.image (fun j => j % p)).card) := by
  let allowed (p : ℕ) := range p \ s.image (fun j ↦ j % p)
  let repr : ℕ → (∀ p ∈ x.primesLE, ℕ) := fun a p _ ↦ (primorial x - a) % p
  have good {a : ℕ} (ha : a < primorial x) :
      (∀ j ∈ s, (a+j).Coprime (primorial x)) ↔
      repr a ∈ x.primesLE.pi (β := fun _ ↦ ℕ) allowed := by
    rw [mem_pi]
    constructor
    · intro h p hp
      obtain ⟨hpx, hp'⟩ := Nat.mem_primesLE.mp hp
      refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp'.pos), ?_⟩
      rintro hbad
      obtain ⟨j, hj, he⟩ := mem_image.mp hbad
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp', (reverse_mod ha hp j).mp he, hp'.dvd_primorial_iff.mpr hpx⟩) (h j hj)
    · intro h j hj
      by_contra hbad
      obtain ⟨p, hp, hd, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      have hp' := Nat.mem_primesLE.mpr ⟨hp.dvd_primorial_iff.mp hpP, hp⟩
      exact (mem_sdiff.mp (h p hp')).2
        (mem_image.mpr ⟨j, hj, (reverse_mod ha hp' j).mpr hd⟩)
  trans (x.primesLE.pi (β := fun _ ↦ ℕ) allowed).card
  · refine card_bij (fun a _ ↦ repr a) ?_ ?_ ?_
    · intro a ha
      exact (good (mem_range.mp (mem_filter.mp ha).1)).mp (mem_filter.mp ha).2
    · intro a ha b hb he
      refine reverse_unique (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp hb).1) fun p hp ↦ ?_
      exact congrArg (fun f : ∀ p ∈ x.primesLE, ℕ ↦ f p hp) he
    · intro f hf
      have hf' (p : ℕ) (hp : p ∈ x.primesLE) : f p hp < p :=
        mem_range.mp (mem_sdiff.mp (mem_pi.mp hf p hp)).1
      let t (p : ℕ) := if h : p ∈ x.primesLE then p - f p h else 0
      have hnz : ∀ p ∈ x.primesLE, id p ≠ 0 :=
        fun _ hp ↦ (Nat.prime_of_mem_primesLE hp).ne_zero
      have hpair : Set.Pairwise (x.primesLE : Set ℕ) (Function.onFun Nat.Coprime id) :=
        fun _ hp _ hq hne ↦ (Nat.coprime_primes
          (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne
      let a := Nat.chineseRemainderOfFinset t id x.primesLE hnz hpair
      have ha : (a : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hnz hpair
      have he : repr a = f := by
        funext p hp
        have hcrt : (a : ℕ) ≡ p - f p hp [MOD p] := by
          simpa only [t, dif_pos hp, id_eq] using a.2 p hp
        have hd : p ∣ (a : ℕ) + f p hp := by
          apply ((hcrt.add_right (f p hp)).dvd_iff (dvd_refl p)).mpr
          rw [Nat.sub_add_cancel (hf' p hp).le]
        exact Nat.mod_eq_of_modEq ((reverse_mod ha hp _).mpr hd).symm (hf' p hp)
      exact ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, (good ha).mpr (he.symm ▸ hf)⟩, he⟩
  · rw [card_pi]
    refine prod_congr rfl fun p hp ↦ ?_
    have hsub : s.image (fun j ↦ j % p) ⊆ range p := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ (Nat.prime_of_mem_primesLE hp).pos)
    unfold allowed
    rw [card_sdiff_of_subset hsub, card_range]

end PrimeWalk

namespace PrimeWalk
open Finset
noncomputable section

def active (x : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range (primorial x)).filter (fun b => ∀ j ∈ s, (b+j).Coprime (primorial x))

lemma active_insert (x j : ℕ) (s : Finset ℕ) :
    active x (insert j s) =
      (active x s).filter (fun b => (b+j).Coprime (primorial x)) := by
  ext b
  simp [active, and_left_comm, and_comm]

theorem response_eq
    (x t a : ℕ) (s : Finset ℕ) :
    response x t a s = ∑ b ∈ active x s, heat x t (b+a) := by
  induction t generalizing a s with
  | zero => simp [response, factors, heat, active, local_factors]
  | succ t ih =>
    rw [response, ih, ih, ih, ih, active_insert, sum_filter, sum_filter,
      ← sum_add_distrib, ← sum_add_distrib, div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [heat, show b + a + t + 1 = b + (a+t+1) by omega, ← Nat.add_assoc b a 2]
    split <;> ring

theorem euler_mass
    (x t : ℕ) : response x t 0 ∅ = mass x t := by
  rw [response_eq]
  simp [active, mass]

end
end PrimeWalk

namespace PrimeWalk
open Real Finset Filter Asymptotics
noncomputable section

lemma prefactors (x : ℕ) :
    ((Erdos687.Y x+1 : ℕ) : ℝ) ≤ 2^(4*x+4) ∧
    (primorial x : ℝ) * ((Erdos687.Y x+3 : ℕ) : ℝ) ≤ 2^(4*x+4) := by
  have h := lt_period x
  have hp := primorial_le_four_pow x
  have hp' : 1 ≤ (4 : ℕ)^x := Nat.one_le_pow _ _ (by decide)
  have hu : primorial x ≤ 4^(x+1) := by rw [pow_succ]; omega
  have hv : Erdos687.Y x + 3 ≤ 4^(x+1) := by rw [pow_succ]; omega
  have he : (4 : ℕ)^(x+1) * 4^(x+1) = 2^(4*x+4) := by
    rw [← pow_add, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    congr 1
    omega
  have h2 : primorial x * (Erdos687.Y x+3) ≤ 2^(4*x+4) := he ▸ Nat.mul_le_mul hu hv
  have h1 : Erdos687.Y x+1 ≤ 2^(4*x+4) :=
    (show Erdos687.Y x + 1 ≤ primorial x from h).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans h2)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Uniform, finite-time bounds before inverting the decay rate. -/
theorem compare_mass (x : ℕ) (hx : 3 ≤ x) :
    rate (Erdos687.Y x) ^ horizon x ≤ mass x (horizon x) ∧
    mass x (horizon x) ≤ rate (Erdos687.Y x+4) ^ horizon x := by
  have hy : 2 ≤ Erdos687.Y x := by have := linear x; omega
  have hb := Y_lt_two_pow_primeCounting x
  have hm : 0 ≤ mass x (horizon x) := (heat_nn x _ 0).trans (heat_le_mass x _ 0)
  obtain ⟨hl, hu⟩ := prefactors x
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)^(4*x+4) by positivity)
    calc
      _ ≤ rate (Erdos687.Y x + 1) ^ horizon x :=
        amplify (B := 2 ^ x.primeCounting + 3) hy (by omega) _
      _ ≤ _ := (mass_lower x _ (by omega)).trans (mul_le_mul_of_nonneg_right hl hm)
  · calc
      _ ≤ _ := mass_upper x _
      _ ≤ (2 : ℝ)^(4*x+4) * rate (Erdos687.Y x+3) ^ horizon x :=
        mul_le_mul_of_nonneg_right hu (pow_nonneg (rate_nonneg (by omega)) _)
      _ ≤ _ := amplify (d := Erdos687.Y x+3) (B := 2 ^ x.primeCounting + 3) (by omega) (by omega) _

lemma inverse_rate {d : ℕ} (hd : 2 ≤ d) :
    arccos (rate d) = angle d := by
  exact Real.arccos_cos (angle_pos hd).le (by linarith [angle_le hd, pi_pos])

/-- The estimate is within two of the maximal covered length. -/
theorem accuracy (x : ℕ) (hx : 3 ≤ x) : |estimate x - (Erdos687.Y x : ℝ)| ≤ 2 := by
  have hy : 2 ≤ Erdos687.Y x := by have := linear x; omega
  have hy' : 2 ≤ Erdos687.Y x + 4 := by omega
  have ht : horizon x ≠ 0 := by unfold horizon; positivity
  obtain ⟨hl, hu⟩ := compare_mass x hx
  let a := arccos ((mass x (horizon x)) ^ ((horizon x : ℝ)⁻¹))
  have h₁ : a ≤ angle (Erdos687.Y x) := by
    rw [← inverse_rate hy]
    apply antitone_arccos
    have h := Real.rpow_le_rpow (pow_nonneg (rate_nonneg hy) _) hl
      (show 0 ≤ (horizon x : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (rate_nonneg hy) ht] at h
  have h₂ : angle (Erdos687.Y x+4) ≤ a := by
    rw [← inverse_rate hy']
    apply antitone_arccos
    have h := Real.rpow_le_rpow ((pow_nonneg (rate_nonneg hy) _).trans hl) hu
      (show 0 ≤ (horizon x : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (rate_nonneg hy') ht] at h
  have ha := (angle_pos hy').trans_le h₂
  have h₃ : (Erdos687.Y x : ℝ) ≤ π / a := by
    apply (le_div_iff₀ ha).mpr
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans_eq (angle_mul hy)
  have h₄ : π / a ≤ ((Erdos687.Y x + 4 : ℕ) : ℝ) := by
    apply (div_le_iff₀ ha).mpr
    exact (angle_mul hy').symm.trans_le (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  push_cast at h₄
  rw [estimate, euler_mass]
  change |π / a - 2 - (Erdos687.Y x : ℝ)| ≤ 2
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄]

theorem equiv : (fun x : ℕ => (Erdos687.Y x : ℝ)) ~[atTop] estimate := by
  apply IsEquivalent.symm
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [eventually_ge_atTop (⌈2/c⌉₊ + 3)] with x hx
  have hy : ⌈2/c⌉₊ ≤ Erdos687.Y x := by have := linear x; omega
  have hc' : 2 / c ≤ (Erdos687.Y x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hy)
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (accuracy x (by omega)).trans ((div_le_iff₀' hc).mp hc')

theorem comparison : (fun x : ℕ => (Erdos687.Y x : ℝ)) =Θ[atTop] estimate := equiv.isTheta

end
end PrimeWalk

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

/-- Fixed multiples of `√(Cx)` and `π(Cx)` are controlled on the scale `x/log x`. -/
theorem small_room (C A : ℕ) (hC : 1 ≤ C) : ∀ᶠ x : ℕ in atTop,
    (A : ℝ) * (Nat.sqrt (C*x) : ℝ) + (C : ℝ) * ((C*x).primeCounting : ℝ) ≤
      (1 + 4 * (C : ℝ)^2) * ((x : ℝ) / log x) := by
  have hlim : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hClim : Tendsto (fun x : ℕ => C * x) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left x hC) tendsto_id
  have hs := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left
    ((A : ℝ) * √(C : ℝ))).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hlim.eventually hs, hClim.eventually eventually_pi_four,
      eventually_gt_atTop (1 : ℕ)] with x hl hp hx
  have hpos : 0 < log x := log_pos (by exact_mod_cast hx)
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), one_mul] at hl
  have hsq : (A : ℝ) * (Nat.sqrt (C*x) : ℝ) ≤ (x : ℝ) / log x := by
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ A * √((C * x : ℕ) : ℝ) * log x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg _)) hpos.le
      _ = (A * √(C : ℝ) * log x) * √(x : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
      _ ≤ √(x : ℝ) * √(x : ℝ) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = x := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hpi : (C : ℝ) * ((C*x).primeCounting : ℝ) ≤
      4 * (C : ℝ)^2 * ((x : ℝ) / log x) := by
    have hge : log x ≤ log ((C * x : ℕ) : ℝ) :=
      log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left x hC))
    calc
      _ ≤ (C : ℝ) * (4 * ((C * x : ℕ) : ℝ) / log x) :=
        mul_le_mul_of_nonneg_left (hp.trans
          (div_le_div_of_nonneg_left (by positivity) hpos hge)) (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.cast_mul]; ring
  rw [add_mul, one_mul]
  exact add_le_add hsq hpi

end Erdos687

/-!
# A superlinear lower bound for the prime covering function

For a fixed multiplier `C`, use residue zero for the primes in `[k, x]`.
Every survivor up to `C * x` is either smooth or a multiple of a prime
above `x` with cofactor at most `C`. A greedy choice for primes below
`k` makes the number of survivors smaller than the number of primes
in `(x, 32 * x]`. These last primes can cover the survivors singly.
-/

namespace Erdos687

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

/-- Greedy sieving with a finite set of moduli. We keep only the linear
contribution of the reciprocal sum, which is sufficient here. -/
theorem greedy_residue_cover (s t : Finset ℕ) (ht : ∀ p ∈ t, 0 < p) :
    ∃ (a : ℕ → ℕ) (r : Finset ℕ),
      (∀ n ∈ s, n ∈ r ∨ ∃ p ∈ t, n ≡ a p [MOD p]) ∧
      (1 + ∑ p ∈ t, 1 / (p : ℝ)) * (r.card : ℝ) ≤ s.card := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, s, fun _ hn => Or.inl hn, by simp⟩
  | @insert p t hp ih =>
    have hp' := ht p (mem_insert_self p t)
    obtain ⟨a, r, cover, bound⟩ := ih (fun q hq => ht q (mem_insert_of_mem hq))
    obtain ⟨b, hb, hb'⟩ := one_class r p hp'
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
      have hv : ((r \ B).card : ℝ) ≤ r.card := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := r) (t := B))
      have h₁ := mul_le_mul_of_nonneg_left hv
        (show 0 ≤ (∑ q ∈ t, 1 / (q : ℝ)) by positivity)
      have h₂ := (mul_le_mul_of_nonneg_left hv
        (show 0 ≤ 1 / (p : ℝ) by positivity)).trans hb'
      change 1 / (p : ℝ) * ((r \ B).card : ℝ) ≤ B.card at h₂
      rw [Finset.sum_insert hp]
      exact le_trans (by linarith only [h₁, h₂, split]) bound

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

private theorem large_reciprocal_sum (D : ℝ) :
    ∃ k : ℕ, D ≤ ∑ p ∈ k.primesBelow, 1 / (p : ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := D) (fun n => ?_) (fun k => ?_)
  · simp only [Set.indicator_apply]
    split <;> positivity
  · simpa only [Nat.primesBelow, Finset.sum_filter, Set.indicator_apply, Set.mem_ofPred_eq]
      using (h k).le

private def candidates (C x k : ℕ) : Finset ℕ :=
  (C * x).smoothNumbersUpTo k ∪
    ((Icc 1 C ×ˢ (C * x).primesLE).image fun t => t.1 * t.2)

private theorem candidates_card (C x k : ℕ) :
    (candidates C x k).card ≤
      2 ^ k.primesBelow.card * (C * x).sqrt + C * (C * x).primeCounting := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Nat.smoothNumbersUpTo_card_le _ _) (Finset.card_image_le.trans ?_))
  rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting]
  simp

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
  have hpn : p ≤ n := Nat.le_of_dvd hn1 hd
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
  exact Finset.mem_image.mpr ⟨(m, p), Finset.mem_product.mpr
    ⟨mem_Icc.mpr ⟨hm1, hmC⟩, Nat.mem_primesLE.mpr ⟨hpn.trans hnC, hprime⟩⟩,
    (Nat.mul_comm m p).trans hm.symm⟩

/-- A finite covering criterion with a freely chosen small-prime cutoff. -/
theorem cover_of_sieve_budget {C x k X : ℕ} (hk : k ≤ x) (hx : x ≤ X)
    (budget : (2 ^ k.primesBelow.card : ℝ) * (C * x : ℕ).sqrt +
        (C : ℝ) * (C * x : ℕ).primeCounting ≤
        (1 + ∑ p ∈ k.primesBelow, 1 / (p : ℝ)) *
        ((X.primeCounting : ℝ) - x.primeCounting)) :
    Green46.IsCoveredByResidues X (C * x) := by
  obtain ⟨a, r, cover, bound⟩ := greedy_residue_cover (candidates C x k) k.primesBelow
    (fun _ h => (Nat.prime_of_mem_primesBelow h).pos)
  let T := X.primesLE \ x.primesLE
  have Tcard : (T.card : ℝ) = (X.primeCounting : ℝ) - x.primeCounting := by
    have h := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono hx)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have hr : r.card ≤ T.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Tcard]
    apply le_of_mul_le_mul_left _ (show 0 < 1 + (∑ p ∈ k.primesBelow, 1 / (p : ℝ)) by positivity)
    exact bound.trans (le_trans (by exact_mod_cast candidates_card C x k) budget)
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

/-- With a fixed multiplier, the reserve of primes eventually suffices. -/
theorem eventually_scaled_cover (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ x : ℕ in atTop, Green46.IsCoveredByResidues (32 * x) (C * x) := by
  obtain ⟨k, hk⟩ := large_reciprocal_sum (4 * (C : ℝ) ^ 2)
  filter_upwards [prime_room, small_room C (2 ^ k.primesBelow.card) hC,
    eventually_ge_atTop k, eventually_gt_atTop (1 : ℕ)] with x hpr hsr hkx hx
  apply cover_of_sieve_budget hkx (by omega)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hsr
  have hxlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  refine hsr.trans ?_
  exact mul_le_mul (add_le_add_right hk 1) (le_sub_iff_add_le.mpr hpr)
    (by positivity) (by positivity)

/-- The maximal length dominates every fixed linear function eventually. -/
theorem Y_superlinear (K : ℕ) : ∀ᶠ x : ℕ in atTop, K * x ≤ Y x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_scaled_cover ((K + 1) * 64) (by omega))
  filter_upwards [eventually_ge_atTop (32 * (N + 1))] with x hx
  have cov := hN (x / 32) (by omega)
  have sub : Green46.IsCoveredByResidues x (K * x) := by
    obtain ⟨a, ha⟩ := cov
    refine ⟨a, fun m hm => ?_⟩
    have hle : K * x ≤ (K + 1) * 64 * (x / 32) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨p, hp, hprime, he⟩ := ha m
      (Finset.mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hle⟩)
    exact ⟨p, by omega, hprime, he⟩
  exact le_csSup (s := {y | Green46.IsCoveredByResidues x y})
    ⟨primorial x, fun _ h => (lt_primorial_of_isCoveredByResidues h).le⟩ sub

/-- Equivalently, the identity function is little-o of the maximal length. -/
theorem id_isLittleO_Y :
    (fun x : ℕ => (x : ℝ)) =o[atTop] (fun x => (Y x : ℝ)) := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  filter_upwards [Y_superlinear K] with x hx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h₁ : 1 ≤ ε * (K : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hK).le
  calc
    _ ≤ (ε * (K : ℝ)) * x := le_mul_of_one_le_left (Nat.cast_nonneg _) h₁
    _ = ε * ((K * x : ℕ) : ℝ) := by rw [Nat.cast_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) hε.le

end Erdos687

#print axioms PrimeWalk.local_factors
#print axioms PrimeWalk.Y_lt_two_pow_primeCounting
#print axioms PrimeWalk.accuracy
#print axioms PrimeWalk.equiv
#print axioms PrimeWalk.comparison
#print axioms Erdos687.id_isLittleO_Y
