import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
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
# Erdős 687(i) · Exact recovery from a finite walk

The test for an odd length and the single observation formula are unconditional.
The main results are PrimeWalk.Exact.test and PrimeWalk.Exact.exact_formula.
The final section takes an external Jacobsthal estimate as an explicit hypothesis
and derives the upper bound and shorter observation time. No such hypothesis
is used in exact_formula. The formula still involves a very large computation.

Run with lake env lean -s65536 Exact687.lean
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
# An elementary bound for Erdős 687

One residue per prime gives a product of binomials in roots of unity.
Expanding the product yields at most `2 ^ x.primeCounting` geometric
sequences. An elementary recurrence bounds the initial run of zeros.
-/

namespace Erdos687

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
  exact (lt_irrefl _) (lt_primorial_of_isCoveredByResidues impossible)

theorem Y_lt_two_pow_primeCounting (x : ℕ) : Y x < 2 ^ x.primeCounting := by
  have bdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
    ⟨primorial x, fun _ h => (lt_primorial_of_isCoveredByResidues h).le⟩
  apply lt_two_pow_primeCounting_of_isCoveredByResidues
  exact Nat.sSup_mem (s := {y : ℕ | Green46.IsCoveredByResidues x y})
    ⟨0, fun _ => 0, fun m hm => by simp at hm⟩ bdd

end Erdos687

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

lemma sin_angle_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sin (angle d) :=
  sin_pos_of_pos_of_lt_pi (angle_pos hd) (by linarith [angle_le hd, pi_pos])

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
open Erdos687 Real Finset
noncomputable section

theorem Y_odd (x : ℕ) (hx : 2 ≤ x) : Odd (Y x) := by
  obtain ⟨a, _, ha⟩ := block x 0
  obtain ⟨j, hj, h₀⟩ := rough x a
  have hj0 : j = 0 := by
    by_contra hn
    exact ha j (by omega) hj h₀
  obtain ⟨i, hi, h₁⟩ := rough x (a+1)
  have hiY : i = Y x := by
    by_contra hn
    exact ha (i+1) (by omega) (by omega) (by rwa [show a+(i+1)=a+1+i by omega])
  have odd_of_coprime (n : ℕ) (hc : n.Coprime (primorial x)) : n % 2 = 1 := by
    by_contra hn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2, Nat.prime_two, by omega, Nat.prime_two.dvd_primorial_iff.mpr hx⟩) hc
  have := odd_of_coprime _ h₁
  have := odd_of_coprime _ h₀
  exact ⟨Y x / 2, by omega⟩

lemma rate_mono {d e : ℕ} (hd : 2 ≤ d) (h : d ≤ e) : rate d ≤ rate e := by
  have he : 2 ≤ e := hd.trans h
  apply Real.antitoneOn_cos
  · exact ⟨(angle_pos he).le, (angle_le he).trans (by linarith [pi_pos])⟩
  · exact ⟨(angle_pos hd).le, (angle_le hd).trans (by linarith [pi_pos])⟩
  · exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by exact_mod_cast h)

lemma rate_half {d : ℕ} (hd : 3 ≤ d) : 1/2 ≤ rate d := by
  have h : rate 3 = 1/2 := by simp [rate, angle, Real.cos_pi_div_three]
  exact h.symm.le.trans (rate_mono (by decide) hd)

/-- Add waves one unit apart. This shifts the upper comparison by half
a lattice spacing, so that two successive odd gap lengths separate. -/
def arch (d i : ℕ) := wave d i + wave d (i+1)

lemma arch_rec (d i : ℕ) :
    arch d i + arch d (i+2) = 2 * rate d * arch d (i+1) := by
  unfold arch
  linarith only [wave_rec d i, wave_rec d (i+1)]

lemma arch_ge {d i : ℕ} (hd : 3 ≤ d) (hi : i < d) :
    sin (angle d) ≤ arch d i := by
  unfold arch
  by_cases h : i = 0
  · simp [h, wave]
  have hp := wave_ge (i := i) (by omega) hi
  by_cases ht : i+1 = d
  · rw [ht, wave_end (by omega), add_zero]
    exact hp
  exact hp.trans (le_add_of_nonneg_right
    ((sin_angle_pos (d:=d) (by omega)).le.trans (wave_ge (by omega) (by omega))))

lemma arch_one {d : ℕ} (hd : 3 ≤ d) :
    arch d 1 ≤ 4 * rate d * sin (angle d) := by
  have h := mul_le_mul_of_nonneg_right (rate_half hd) (sin_angle_pos (d:=d) (by omega)).le
  rw [arch, show 1+1 = (2:ℕ) by decide, wave_two, wave, Nat.cast_one, one_mul]
  linarith

lemma arch_le (d i : ℕ) : arch d i ≤ 2 := by
  unfold arch wave
  exact (add_le_add (sin_le_one _) (sin_le_one _)).trans (by norm_num)

end
end PrimeWalk

namespace PrimeWalk.Exact
open Erdos687 Real Finset
noncomputable section

/-- Survival through t tests from site a+t. A step goes left or right with equal
probability. At a site coprime to the primorial, the walk stops with
probability three quarters. The offset keeps every index in the natural numbers. -/
def heat (x : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, a => (heat x t a + heat x t (a+2)) /
      (if (a+t+1).Coprime (primorial x) then 8 else 2)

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
lemma lower_wave (x b m : ℕ) (hy : 1 ≤ m)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ m → ¬ (b+i).Coprime (primorial x))
    (t a i : ℕ) (he : a + t = b + i) (hi : i ≤ m + 1) :
    rate (m+1) ^ t * wave (m+1) i ≤ heat x t a := by
  induction t generalizing a i with
  | zero =>
    rw [heat, pow_zero, one_mul]
    exact sin_le_one _
  | succ t ih =>
    by_cases h0 : i = 0
    · subst i
      simpa [wave] using heat_nn x (t+1) a
    by_cases htop : i = m + 1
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
    change _ * wave (m+1) (j+1) ≤ _
    linarith only [hs]

/-- For an odd test length the sine function has a lattice point at
its peak. This removes a prefactor in the lower estimate. -/
theorem mass_lower {x m : ℕ} (hm : Odd m) (h : m ≤ Y x) (t : ℕ) :
    rate (m+1) ^ t ≤ mass x t := by
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨b,hb,hc⟩ := block x t
  have hw := lower_wave x b (2*j+1) (by omega)
    (fun i h₁ h₂ => hc i h₁ (h₂.trans h)) t (b+(j+1)-t) (j+1) (by omega) (by omega)
  have hpeak : wave (2*j+1+1) (j+1) = 1 := by
    have he := angle_mul (d:=2*j+1+1) (by omega)
    rw [wave, show ((j+1 : ℕ) : ℝ) * angle (2*j+1+1) = π/2 by
      push_cast at he ⊢
      linarith, Real.sin_pi_div_two]
  rw [hpeak,mul_one] at hw
  exact hw.trans (heat_le_mass _ _ _)

end
end PrimeWalk.Exact

namespace PrimeWalk.Exact
open Finset
noncomputable section

/-- The local factor at p counts the residues missed by a finite pattern. -/
def factors (x : ℕ) (s : Finset ℕ) : ℝ :=
  ((∏ p ∈ x.primesLE, (p - (s.image (fun j => j % p)).card) : ℕ) : ℝ)

/-- A finite recursion on prime pattern counts. Each step averages the
two possible directions and subtracts three quarters the contribution with one
additional marked point. This definition requires neither shifts over a
primorial period nor a search over coverings. -/
def response (x : ℕ) : ℕ → ℕ → Finset ℕ → ℝ
  | 0, _, s => factors x s
  | t+1, a, s =>
    (response x t a s + response x t (a+2) s) / 2 -
    3 * (response x t a (insert (a+t+1) s) +
      response x t (a+2) (insert (a+t+1) s)) / 8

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
      ← sum_add_distrib, ← sum_add_distrib, mul_sum, div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [heat, show b + a + t + 1 = b + (a+t+1) by omega, ← Nat.add_assoc b a 2]
    split <;> ring

theorem euler_mass
    (x t : ℕ) : response x t 0 ∅ = mass x t := by
  rw [response_eq]
  simp [active, mass]

end
end PrimeWalk.Exact

namespace PrimeWalk.Exact
open Erdos687 Real Finset
noncomputable section

/-- Between two rough sites both sine waves, measured from one site or
the other, are upper barriers. At a rough site use the bound at distance
one on each side. Survival with probability one quarter pays for both slopes. -/
lemma upper_wave (x t a i j : ℕ) (hx : 2 ≤ x) (ha : Y x < a) (hi : i ≤ a+t)
    (hs : i+j ≤ Y x + 1) (hl : (a+t-i).Coprime (primorial x))
    (hr : (a+t+j).Coprime (primorial x)) :
    heat x t a * sin (angle (Y x+2)) ≤ rate (Y x+2)^t * arch (Y x+2) i ∧
    heat x t a * sin (angle (Y x+2)) ≤ rate (Y x+2)^t * arch (Y x+2) j := by
  let d := Y x + 2
  have hd : 3 ≤ d := by unfold d; have := linear x; omega
  induction t generalizing a i j with
  | zero =>
    rw [heat, one_mul, pow_zero, one_mul, one_mul]
    exact ⟨arch_ge hd (by omega), arch_ge hd (by omega)⟩
  | succ t ih =>
    by_cases hc : (a+t+1).Coprime (primorial x)
    · obtain ⟨u, hu, hcu⟩ := rough x (a+t-Y x)
      obtain ⟨v, hv, hcv⟩ := rough x (a+t+2)
      have h₁ := (ih a (Y x-u) 1 ha (by omega) (by omega)
        (by rw [show a+t-(Y x-u) = a+t-Y x+u by omega]; exact hcu) hc).2
      have h₂ := (ih (a+2) 1 v (by omega) (by omega) (by omega)
        (by rw [show a+2+t-1 = a+t+1 by omega]; exact hc)
        (by rw [show a+2+t+v = a+t+2+v by omega]; exact hcv)).1
      have hab := mul_le_mul_of_nonneg_left (arch_one hd)
        (pow_nonneg (rate_nonneg (d:=d) (by omega)) t)
      have h₃ := h₁.trans hab
      have h₄ := h₂.trans hab
      have hq : heat x (t+1) a * sin (angle d) ≤ rate d ^ (t+1) * sin (angle d) := by
        rw [heat, if_pos hc, pow_succ]
        unfold d
        unfold d at h₃ h₄
        linarith only [h₃,h₄]
      have hpow := pow_nonneg (rate_nonneg (d := d) (by omega)) (t+1)
      exact ⟨hq.trans (mul_le_mul_of_nonneg_left (arch_ge hd (by unfold d; omega)) hpow),
        hq.trans (mul_le_mul_of_nonneg_left (arch_ge hd (by unfold d; omega)) hpow)⟩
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
        rw [← mul_add, arch_rec] at hsum
        change _ ≤ _ * arch _ (k+1)
        linarith only [hsum]
      · have hsum := add_le_add h₂.2 h₁.2
        rw [← mul_add, arch_rec] at hsum
        change _ ≤ _ * arch _ (l+1)
        linarith only [hsum]

lemma point_upper (x t a : ℕ) (hx : 2 ≤ x) :
    heat x t a ≤ 2 * ((Y x+2 : ℕ) : ℝ) * rate (Y x+2)^t := by
  let b := a + primorial x * 1
  have hb : Y x < b := by unfold b; rw [mul_one]; have := lt_period x; omega
  obtain ⟨i,j,hi,hs,hl,hr⟩ := bracket x (b+t) (by omega)
  have hu := (upper_wave x t b i j hx hb hi hs hl hr).1
  have he : heat x t b = heat x t a := shift _ _ _ _
  rw [he] at hu
  have h := hu.trans (mul_le_mul_of_nonneg_left (arch_le _ _) (pow_nonneg (rate_nonneg (by omega)) _))
  calc
    _ ≤ heat x t a * (((Y x+2 : ℕ) : ℝ) * sin (angle (Y x+2))) :=
      le_mul_of_one_le_right (heat_nn _ _ _) (sine_lower (by omega))
    _ = ((Y x+2 : ℕ) : ℝ) * (heat x t a * sin (angle (Y x+2))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

theorem mass_upper (x t : ℕ) (hx : 2 ≤ x) :
    mass x t ≤ (primorial x : ℝ) * (2 * ((Y x+2 : ℕ) : ℝ)) * rate (Y x+2)^t := by
  unfold mass
  refine (sum_le_sum (s := range (primorial x)) (fun a _ => point_upper x t a hx)).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc, le_refl]

end
end PrimeWalk.Exact

namespace PrimeWalk.Exact
open Erdos687 Real Finset
noncomputable section

/-- A sufficient observation time for testing a single odd length m. -/
def time (x m : ℕ) := (m+1)^3 * (4*x+4)
def signal (x m : ℕ) := response x (time x m) 0 ∅
def threshold (x m : ℕ) := rate (m+1) ^ time x m

lemma cost (x : ℕ) :
    2 * ((primorial x : ℝ) * (2 * ((Y x + 2 : ℕ) : ℝ))) ≤ 2^(4*x+4) := by
  have h := lt_period x
  have hp := primorial_le_four_pow x
  have hp' : 1 ≤ (4 : ℕ)^x := Nat.one_le_pow _ _ (by decide)
  have hu : 2 * primorial x ≤ 4^(x+1) := by rw [pow_succ]; omega
  have hv : 2 * (Y x + 2) ≤ 4^(x+1) := by rw [pow_succ]; omega
  have he : (4 : ℕ)^(x+1) * 4^(x+1) = 2^(4*x+4) := by
    rw [← pow_add, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    congr 1
    omega
  rw [← mul_assoc]
  exact_mod_cast (Nat.mul_le_mul hu hv).trans_eq he

/-- The two regimes differ by a factor of at least two. -/
theorem separates (x m : ℕ) (hx : 2 ≤ x) (hm : Odd m) (hm3 : 3 ≤ m) :
    (m ≤ Y x → threshold x m ≤ signal x m) ∧
    (Y x < m → 2 * signal x m ≤ threshold x m) := by
  unfold signal threshold
  rw [euler_mass]
  constructor
  · exact fun h => mass_lower hm h _
  · intro h
    have hgap : Y x + 2 ≤ m := by
      obtain ⟨k,hk⟩ := Y_odd x hx
      obtain ⟨l,hl⟩ := hm
      omega
    calc
      _ ≤ 2 * ((primorial x : ℝ) * (2 * ((Y x+2 : ℕ) : ℝ)) *
                rate (Y x+2)^time x m) :=
        mul_le_mul_of_nonneg_left (mass_upper x _ hx) (by norm_num)
      _ ≤ (2 : ℝ)^(4*x+4) * rate m ^ time x m := by
        rw [← mul_assoc]
        exact mul_le_mul (cost x)
          (pow_le_pow_left₀ (rate_nonneg (by omega)) (rate_mono (by omega) hgap) _)
          (pow_nonneg (rate_nonneg (by omega)) _) (by positivity)
      _ ≤ _ := amplify (d:=m) (B:=m+1) (by omega) le_rfl _

lemma threshold_pos (x m : ℕ) (h : 3 ≤ m) : 0 < threshold x m :=
  pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (rate_half (by omega))) _

/-- Exact comparison, with a nonzero margin on both sides of the cutoff. -/
theorem test (x m : ℕ) (hx : 2 ≤ x) (hm : Odd m) (hm3 : 3 ≤ m) :
    m ≤ Y x ↔ 3 * threshold x m < 4 * signal x m := by
  obtain ⟨h₁,h₂⟩ := separates x m hx hm hm3
  have h := threshold_pos x m hm3
  constructor
  · intro ht
    linarith [h₁ ht]
  · intro ht
    by_contra! hn
    linarith [h₂ hn]

theorem exact_value (x m : ℕ) (hx : 2 ≤ x) (hm : Odd m) (hm3 : 3 ≤ m) :
    Y x = m ↔ (3 * threshold x m < 4 * signal x m ∧
      4 * signal x (m+2) ≤ 3 * threshold x (m+2)) := by
  have hm' : Odd (m+2) := by obtain ⟨k,hk⟩ := hm; exact ⟨k+1,by omega⟩
  rw [← test x m hx hm hm3, ← not_lt (a:=3 * threshold x (m+2)) (b:=4 * signal x (m+2)), ← test x (m+2) hx hm' (by omega)]
  obtain ⟨k,hk⟩ := Y_odd x hx
  obtain ⟨l,hl⟩ := hm
  omega

end
end PrimeWalk.Exact

namespace PrimeWalk.Exact
open Erdos687 Real Finset Filter
noncomputable section

/-- A single observation gives a length, without a search through candidate gaps. -/
def steps (x B : ℕ) := B^3 * (4*x+4)
def decode (x B : ℕ) : ℕ :=
  let t := steps x B
  2 * ⌊(π / arccos ((response x t 0 ∅) ^ ((t : ℝ)⁻¹))) / 2⌋₊ - 1

lemma inverse_rate {d : ℕ} (hd : 2 ≤ d) :
    arccos (rate d) = angle d :=
  Real.arccos_cos (angle_pos hd).le (by linarith [angle_le hd, pi_pos])

theorem one_observation (x B : ℕ) (hx : 3 ≤ x) (hb : Y x + 3 ≤ B) :
    decode x B = Y x := by
  have hy : 2 ≤ Y x := by have := linear x; omega
  have hl : 2 ≤ Y x + 1 := by omega
  have hu : 2 ≤ Y x + 3 := by omega
  let t := steps x B
  have ht : t ≠ 0 := by
    have hb' : 0 < B := by omega
    unfold t steps
    positivity
  have lo := mass_lower (Y_odd x (by omega)) le_rfl t
  have pos : 0 < mass x t := lt_of_lt_of_le
    (pow_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (rate_half (by omega))) _) lo
  have hi : mass x t < rate (Y x+3)^t := by
    calc
      _ < 2 * mass x t := by linarith
      _ ≤ 2 * ((primorial x : ℝ) * (2 * ((Y x+2 : ℕ) : ℝ)) *
                rate (Y x+2)^t) :=
        mul_le_mul_of_nonneg_left (mass_upper x _ (by omega)) (by norm_num)
      _ ≤ (2 : ℝ)^(4*x+4) * rate (Y x+2) ^ t := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (cost x) (pow_nonneg (rate_nonneg (by omega)) _)
      _ ≤ _ := amplify (d:=Y x+2) (B:=B) (by omega) hb _
  let r := (mass x t) ^ ((t : ℝ)⁻¹)
  have low : rate (Y x+1) ≤ r := by
    have h := Real.rpow_le_rpow (pow_nonneg (rate_nonneg hl) _) lo
      (show 0 ≤ (t : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (rate_nonneg hl) ht] at h
  have high : r < rate (Y x+3) := by
    have h := Real.rpow_lt_rpow pos.le hi (show 0 < (t : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (rate_nonneg hu) ht] at h
  have h₁ : arccos r ≤ angle (Y x+1) := by
    rw [← inverse_rate hl]
    exact antitone_arccos low
  have h₂ : angle (Y x+3) < arccos r := by
    rw [← inverse_rate hu]
    have hr : 0 ≤ r := (rate_nonneg hl).trans low
    have he : rate (Y x+3) ≤ 1 := cos_le_one _
    exact strictAntiOn_arccos ⟨by linarith,high.le.trans he⟩ ⟨by linarith,he⟩ high
  have ha := (angle_pos hu).trans h₂
  have h₃ : ((Y x + 1 : ℕ) : ℝ) ≤ π / arccos r := by
    apply (le_div_iff₀ ha).mpr
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans_eq (angle_mul hl)
  have h₄ : π / arccos r < ((Y x + 3 : ℕ) : ℝ) := by
    apply (div_lt_iff₀ ha).mpr
    exact (angle_mul hu).symm.trans_lt
      (mul_lt_mul_of_pos_left h₂ (by exact_mod_cast (show 0 < Y x+3 by omega)))
  obtain ⟨k,hk⟩ := Y_odd x (by omega)
  rw [hk] at h₃ h₄
  push_cast at h₃ h₄
  have hf : ⌊(π / arccos r) / 2⌋₊ = k+1 := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (π / arccos r) / 2)).mpr
    push_cast
    constructor <;> linarith
  unfold decode
  simp only [euler_mass]
  change 2 * ⌊(π / arccos r) / 2⌋₊ - 1 = Y x
  omega

/-- No external upper bound on the growth rate is needed here. -/
theorem exact_formula (x : ℕ) (hx : 3 ≤ x) :
    decode x (2^x.primeCounting + 2) = Y x :=
  one_observation x _ hx (by have := Y_lt_two_pow_primeCounting x; omega)

end
end PrimeWalk.Exact

namespace PrimeWalk.Exact
open Erdos687 Filter Real
open scoped Topology
noncomputable section

/-- The statement of Jacobsthal.interval_saving in
xiao-qiu-qiu/jacobsthal-superlogarithmic-lean, v1.0.0.
We take it as an explicit hypothesis since that project uses Lean 4.36.0. -/
def IntervalSaving : Prop := ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧
    ∀ᶠ budget : ℕ in atTop, ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
      ∀ start : ℤ, ∃ point : ℕ,
        (point : ℝ) < constant * ((budget : ℝ) ^ 2 * exp (-rate * log (log budget) ^ 2)) ∧
          Int.gcd (start + point) modulus = 1

/-- The Jacobsthal interval estimate applies to the product of the primes up to x. -/
theorem transfer (h : IntervalSaving) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ℕ, x.primeCounting ≤ k →
      (Y x : ℝ) < C * ((k : ℝ)^2 * exp (-c * log (log k)^2)) := by
  obtain ⟨c,C,hc,hC,bound⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [bound] with k hk x hx
  obtain ⟨a,_,cover⟩ := block x 0
  have size : (primorial x).primeFactors.card ≤ k := by
    rwa [primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  obtain ⟨j,hj,hg⟩ := hk (primorial x) (primorial_pos x).ne' size ((a+1:ℕ):ℤ)
  have jlarge : Y x ≤ j := by
    by_contra! hlt
    apply cover (j+1) (by omega) (by omega)
    rw [← Nat.cast_add] at hg
    rw [show a + (j+1) = a+1+j by omega]
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] using hg
  exact lt_of_le_of_lt (by exact_mod_cast jlarge) hj

theorem pi_bound (h : IntervalSaving) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      (Y x : ℝ) < C * ((x.primeCounting : ℝ)^2 *
        exp (-c * log (log x.primeCounting)^2)) := by
  obtain ⟨c,C,hc,hC,bound⟩ := transfer h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [Nat.tendsto_primeCounting.eventually bound] with x hx
  exact hx x le_rfl

private lemma pi_le (x : ℕ) : x.primeCounting ≤ x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ (Finset.Icc 1 x).card := Finset.card_le_card (by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.one_lt_of_mem_primesLE hp).le, Nat.le_of_mem_primesLE hp⟩)
    _ = _ := by simp

theorem superlog (h : IntervalSaving) (A : ℝ) :
    Tendsto (fun x : ℕ => (Y x : ℝ) * log x ^ A / (x : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,bound⟩ := transfer h
  have hlog : Tendsto (fun x : ℕ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun x : ℕ => C * exp (-log (log x))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℕ => -log (log x)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hlog
    simpa using (tendsto_exp_atBot.comp hneg).const_mul C
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with x hx
    have hl : 0 < log x := log_pos (by exact_mod_cast hx)
    positivity
  filter_upwards [bound, eventually_gt_atTop (1 : ℕ), hlog.eventually (eventually_ge_atTop 0),
    hlog.eventually (eventually_ge_atTop ((A+1)/c))] with x hb hx h0 hA
  have hl : 0 < log x := log_pos (by exact_mod_cast hx)
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have he : -c * log (log x)^2 + log (log x)*A ≤ -log (log x) := by
    have hv := (div_le_iff₀ hc).mp hA
    nlinarith only [mul_le_mul_of_nonneg_right hv h0]
  apply (div_le_iff₀ (by positivity : 0 < (x : ℝ)^2)).mpr
  calc
    _ ≤ C * ((x : ℝ)^2 * exp (-c * log (log x)^2)) * log x ^ A :=
      mul_le_mul_of_nonneg_right (hb x (pi_le x)).le (by positivity)
    _ = C * exp (-c * log (log x)^2 + log (log x)*A) * (x : ℝ)^2 := by
      rw [Real.rpow_def_of_pos hl, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

theorem polynomial_steps (h : IntervalSaving) :
    ∀ᶠ x : ℕ in atTop, decode x (x^2) = Y x := by
  have hz : Tendsto (fun x : ℕ => (Y x : ℝ) / (x : ℝ)^2) atTop (𝓝 0) := by
    simpa using superlog h 0
  filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (3 : ℕ)] with x hr hx
  apply one_observation x _ hx
  have hp : 0 < (x : ℝ)^2 := by exact_mod_cast (by positivity : 0 < x^2)
  have hhalf : 2 * Y x < x^2 := by
    have hh := (div_lt_iff₀ hp).mp hr
    exact_mod_cast (by linarith : 2 * (Y x : ℝ) < (x : ℝ)^2)
  have hs : 9 ≤ x^2 := by nlinarith
  omega

end
end PrimeWalk.Exact

#print axioms PrimeWalk.Exact.test
#print axioms PrimeWalk.Exact.exact_value
#print axioms PrimeWalk.Exact.one_observation
#print axioms PrimeWalk.Exact.exact_formula
#print axioms PrimeWalk.Exact.pi_bound
#print axioms PrimeWalk.Exact.superlog
#print axioms PrimeWalk.Exact.polynomial_steps
