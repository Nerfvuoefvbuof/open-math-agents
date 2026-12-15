import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Erdős 687(i) · Testing covers by prime permutations

Formalization of a first-free-position argument and the parity reduction.
See Ziller and Morack, Algorithmic concepts for the computation of
Jacobsthal's function, https://arxiv.org/abs/1611.03310, Sections 1 and 2.
The general argument allows arbitrary finite point sets and moduli.
The final numerical examples are checked by kernel reduction.

Run with lake env lean -s65536 Search687.lean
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
# Testing prime covers by greedy permutations

For a fixed ordering of the primes, each prime covers the residue of the
least surviving integer. A successful order exists exactly when a cover
exists. The same equivalence holds for any finite point set and moduli.
-/

namespace Erdos687.Greedy

open Finset

/-- The value at the empty set is immaterial, since filtering it changes nothing. -/
def first (s : Finset ℕ) : ℕ :=
  if hs : s.Nonempty then s.min' hs else 0

/-- Remove the whole congruence class of the smallest remaining point. -/
def step (p : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun n => n % p ≠ first s % p

/-- The survivors after processing the list from left to right. -/
def survivors : List ℕ → Finset ℕ → Finset ℕ
  | [], s => s
  | p :: ps, s => survivors ps (step p s)

@[simp] theorem survivors_empty (ps : List ℕ) : survivors ps ∅ = ∅ := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa only [survivors, step, filter_empty] using ih

/-- Use the original assignment to choose the next modulus. It covers
the least remaining point, so the greedy choice has the same residue. -/
theorem order_of_assignment (t s : Finset ℕ) (a : ℕ → ℕ)
    (h : ∀ n ∈ s, ∃ p ∈ t, n ≡ a p [MOD p]) :
    ∃ ps : List ℕ, ps.Nodup ∧ ps.toFinset = t ∧ survivors ps s = ∅ := by
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    by_cases hs : s.Nonempty
    · have hf : first s ∈ s := by rw [first, dif_pos hs]; exact min'_mem _ _
      obtain ⟨p, hp, hfirst⟩ := h (first s) hf
      have rem : ∀ n ∈ step p s, ∃ q ∈ t.erase p, n ≡ a q [MOD q] := by
        intro n hn
        obtain ⟨hn', hne⟩ := mem_filter.mp hn
        obtain ⟨q, hq, hmod⟩ := h n hn'
        have hqp : q ≠ p := by
          rintro rfl
          exact hne (hmod.trans hfirst.symm)
        exact ⟨q, mem_erase.mpr ⟨hqp, hq⟩, hmod⟩
      obtain ⟨ps, hnd, ht, he⟩ := ih _ (erase_ssubset hp) (step p s) rem
      have hnot : p ∉ ps := by
        intro hmem
        have : p ∈ ps.toFinset := List.mem_toFinset.mpr hmem
        rw [ht] at this
        exact notMem_erase _ _ this
      exact ⟨p :: ps, List.nodup_cons.mpr ⟨hnot, hnd⟩,
        by rw [List.toFinset_cons, ht, insert_erase hp], he⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨t.toList, t.nodup_toList, t.toList_toFinset, survivors_empty _⟩

/-- Distinct moduli let us record each step without changing any later choice. -/
theorem assignment_of_order (ps : List ℕ) (s : Finset ℕ)
    (hnd : ps.Nodup) (he : survivors ps s = ∅) :
    ∃ a : ℕ → ℕ, ∀ n ∈ s, ∃ p ∈ ps.toFinset, n ≡ a p [MOD p] := by
  induction ps generalizing s with
  | nil =>
    change s = ∅ at he
    exact ⟨fun _ => 0, by simp [he]⟩
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    obtain ⟨a, ha⟩ := ih (step p s) hps he
    rw [List.toFinset_cons]
    refine ⟨fun q => if q = p then first s else a q, fun n hn => ?_⟩
    by_cases hm : n % p = first s % p
    · exact ⟨p, mem_insert_self _ _, by simpa only [if_true] using
        (show n ≡ first s [MOD p] from hm)⟩
    · obtain ⟨q, hq, hmod⟩ := ha n (mem_filter.mpr ⟨hn, hm⟩)
      have hqp : q ≠ p := by rintro rfl; exact hp (List.mem_toFinset.mp hq)
      exact ⟨q, mem_insert_of_mem hq, by simpa only [if_neg hqp] using hmod⟩

theorem covered_iff_order (x y : ℕ) :
    Green46.IsCoveredByResidues x y ↔
      ∃ ps : List ℕ, ps.Nodup ∧ ps.toFinset = x.primesLE ∧
        survivors ps (Icc 1 y) = ∅ := by
  constructor
  · rintro ⟨a, ha⟩
    apply order_of_assignment _ _ a
    intro n hn
    obtain ⟨p, hp, hprime, hm⟩ := ha n hn
    exact ⟨p, Nat.mem_primesLE.mpr ⟨hp, hprime⟩, hm⟩
  · rintro ⟨ps, hnd, ht, he⟩
    obtain ⟨a, ha⟩ := assignment_of_order ps _ hnd he
    rw [ht] at ha
    refine ⟨a, fun n hn => ?_⟩
    obtain ⟨p, hp, hm⟩ := ha n hn
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact ⟨p, hle, hprime, hm⟩

/-- A finite, executable test for a proposed length. -/
def accepts (x y : ℕ) : Bool :=
  (x.primesLE.sort (· ≤ ·)).permutations.any fun ps =>
    decide (survivors ps (Icc 1 y) = ∅)

theorem accepts_iff_covered (x y : ℕ) :
    accepts x y = true ↔ Green46.IsCoveredByResidues x y := by
  rw [accepts, List.any_eq_true, covered_iff_order]
  simp only [List.mem_permutations, decide_eq_true_eq]
  constructor
  · rintro ⟨ps, he, h⟩
    exact ⟨ps, he.nodup_iff.mpr (Finset.sort_nodup _ _),
      (List.toFinset_eq_of_perm _ _ he).trans (Finset.sort_toFinset _ _), h⟩
  · rintro ⟨ps, hnd, ht, h⟩
    exact ⟨ps, List.perm_of_nodup_nodup_toFinset_eq hnd (Finset.sort_nodup _ _)
      (by rw [ht, Finset.sort_toFinset]), h⟩

theorem accepts_iff_le_Y (x y : ℕ) :
    accepts x y = true ↔ y ≤ Y x := by
  have hb : BddAbove {z : ℕ | Green46.IsCoveredByResidues x z} :=
    ⟨primorial x, fun _ h => (lt_primorial_of_isCoveredByResidues h).le⟩
  rw [accepts_iff_covered]
  constructor
  · exact fun h => le_csSup hb h
  · intro h
    have hc : Green46.IsCoveredByResidues x (Y x) := Nat.sSup_mem
      (s := {z : ℕ | Green46.IsCoveredByResidues x z})
      ⟨0, fun _ => 0, fun n hn => by simp at hn⟩ hb
    obtain ⟨a, ha⟩ := hc
    refine ⟨a, fun n hn => ha n ?_⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans h⟩

theorem exact_value (x y : ℕ) :
    Y x = y ↔ accepts x y = true ∧ accepts x (y+1) = false := by
  rw [← Bool.not_eq_true, accepts_iff_le_Y, accepts_iff_le_Y]
  omega

end Erdos687.Greedy

/-!
# Removing the prime two

Deleting one parity leaves a progression of difference two. Index its
first `y / 2` points by consecutive integers. Multiplication by two is
invertible modulo each remaining prime.
-/

namespace Erdos687.Greedy

open Finset

def oddCover (x n : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 n, ∃ p ∈ x.primesLE.erase 2, m ≡ a p [MOD p]

theorem covered_iff_oddCover (x y : ℕ) (hx : 2 ≤ x) :
    Green46.IsCoveredByResidues x y ↔ oddCover x (y / 2) := by
  constructor
  · rintro ⟨a, ha⟩
    let b := 1 - a 2 % 2
    refine ⟨fun p => ((p+1)/2) * (a p + b), fun n hn => ?_⟩
    obtain ⟨hn1, hny⟩ := mem_Icc.mp hn
    have hb : b ≤ 1 := by unfold b; omega
    obtain ⟨p, hpx, hp, hm⟩ := ha (2 * n - b) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      change (2 * n - b) % 2 = a 2 % 2 at hm
      unfold b at hm
      omega
    refine ⟨p, mem_erase.mpr ⟨hp2, Nat.mem_primesLE.mpr ⟨hpx, hp⟩⟩, ?_⟩
    have hinv : ((p+1)/2) * 2 ≡ 1 [MOD p] := by
      have ho := hp.eq_two_or_odd.resolve_left hp2
      rw [show (p+1)/2 * 2 = p + 1 by omega]
      exact Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)
    have hstep := (hm.add_right b).mul_left ((p+1)/2)
    rw [Nat.sub_add_cancel (by omega : b ≤ 2*n), ← Nat.mul_assoc] at hstep
    have hundo := hinv.mul_right n
    rw [Nat.one_mul] at hundo
    exact hundo.symm.trans hstep
  · rintro ⟨a, ha⟩
    refine ⟨fun p => if p = 2 then 1 else 2 * a p, fun m hm => ?_⟩
    obtain ⟨hm1, hmy⟩ := mem_Icc.mp hm
    by_cases ho : m % 2 = 1
    · exact ⟨2, hx, Nat.prime_two, by simpa only [if_true] using
        (show m ≡ 1 [MOD 2] from ho)⟩
    · obtain ⟨p, hp, hmod⟩ := ha (m/2) (mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨hp2, hp'⟩ := mem_erase.mp hp
      obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.mp hp'
      have hd := hmod.mul_left 2
      rw [show 2 * (m/2) = m by omega] at hd
      exact ⟨p, hpx, hprime, by simpa only [if_neg hp2] using hd⟩

def acceptsOdd (x n : ℕ) : Bool :=
  ((x.primesLE.erase 2).sort (· ≤ ·)).permutations.any fun ps =>
    decide (survivors ps (Icc 1 n) = ∅)

theorem acceptsOdd_iff (x n : ℕ) : acceptsOdd x n = true ↔ oddCover x n := by
  rw [acceptsOdd, List.any_eq_true]
  simp only [List.mem_permutations, decide_eq_true_eq]
  constructor
  · rintro ⟨ps, he, h⟩
    have ha := assignment_of_order ps _ (he.nodup_iff.mpr (Finset.sort_nodup _ _)) h
    rw [List.toFinset_eq_of_perm _ _ he, Finset.sort_toFinset] at ha
    exact ha
  · rintro ⟨a, ha⟩
    obtain ⟨ps, hnd, ht, h⟩ := order_of_assignment _ _ a ha
    exact ⟨ps, List.perm_of_nodup_nodup_toFinset_eq hnd (Finset.sort_nodup _ _)
      (by rw [ht, Finset.sort_toFinset]), h⟩

theorem odd_test (x y : ℕ) (hx : 2 ≤ x) :
    y ≤ Y x ↔ acceptsOdd x (y / 2) = true := by
  rw [← accepts_iff_le_Y, accepts_iff_covered, covered_iff_oddCover _ _ hx, acceptsOdd_iff]

theorem odd_exact_value (x n : ℕ) (hx : 2 ≤ x) :
    Y x = 2 * n + 1 ↔ acceptsOdd x n = true ∧ acceptsOdd x (n+1) = false := by
  have h₁ := odd_test x (2*n+1) hx
  have h₂ := odd_test x (2*n+2) hx
  rw [show (2*n+1)/2 = n by omega] at h₁
  rw [show (2*n+2)/2 = n+1 by omega] at h₂
  rw [← Bool.not_eq_true, ← h₁, ← h₂]
  omega

end Erdos687.Greedy

namespace Erdos687.Greedy
open Finset

/-- Putting the odd primes in a list avoids sorting during kernel reduction. -/
private theorem on_list {x n : ℕ} (ps : List ℕ)
    (hnd : ps.Nodup) (hps : ps.toFinset = x.primesLE.erase 2) :
    acceptsOdd x n = ps.permutations'.any (fun qs => decide ((survivors qs (Icc 1 n)).card = 0)) := by
  apply Bool.eq_iff_iff.mpr
  rw [acceptsOdd_iff, List.any_eq_true]
  simp only [List.mem_permutations', decide_eq_true_eq, Finset.card_eq_zero]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨l, hl, hh, he⟩ := order_of_assignment _ _ a ha
    exact ⟨l, List.perm_of_nodup_nodup_toFinset_eq hl hnd (hh.trans hps.symm), he⟩
  · rintro ⟨l,h,he⟩
    have := assignment_of_order l _ (h.nodup_iff.mpr hnd) he
    rw [List.toFinset_eq_of_perm _ _ h,hps] at this
    exact this

set_option maxHeartbeats 4000000 in
theorem value_2 : Y 2 = 1 := by
  have eq : ([] : List ℕ).toFinset = (Nat.primesLE 2).erase 2 := by decide +kernel
  apply (odd_exact_value 2 0 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_3 : Y 3 = 3 := by
  have eq : ([3] : List ℕ).toFinset = (Nat.primesLE 3).erase 2 := by decide +kernel
  apply (odd_exact_value 3 1 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_5 : Y 5 = 5 := by
  have eq : ([3,5] : List ℕ).toFinset = (Nat.primesLE 5).erase 2 := by decide +kernel
  apply (odd_exact_value 5 2 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_7 : Y 7 = 9 := by
  have eq : ([3,5,7] : List ℕ).toFinset = (Nat.primesLE 7).erase 2 := by decide +kernel
  apply (odd_exact_value 7 4 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_11 : Y 11 = 13 := by
  have eq : ([3,5,7,11] : List ℕ).toFinset = (Nat.primesLE 11).erase 2 := by decide +kernel
  apply (odd_exact_value 11 6 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_13 : Y 13 = 21 := by
  have eq : ([3,5,7,11,13] : List ℕ).toFinset = (Nat.primesLE 13).erase 2 := by decide +kernel
  apply (odd_exact_value 13 10 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_17 : Y 17 = 25 := by
  have eq : ([3,5,7,11,13,17] : List ℕ).toFinset = (Nat.primesLE 17).erase 2 := by decide +kernel
  apply (odd_exact_value 17 12 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem value_19 : Y 19 = 33 := by
  have eq : ([3,5,7,11,13,17,19] : List ℕ).toFinset = (Nat.primesLE 19).erase 2 := by decide +kernel
  apply (odd_exact_value 19 16 (by decide)).mpr
  rw [on_list _ (by decide) eq, on_list _ (by decide) eq]
  decide +kernel

end Erdos687.Greedy

#print axioms Erdos687.Greedy.covered_iff_order
#print axioms Erdos687.Greedy.accepts_iff_le_Y
#print axioms Erdos687.Greedy.exact_value
#print axioms Erdos687.Greedy.covered_iff_oddCover
#print axioms Erdos687.Greedy.odd_exact_value
#print axioms Erdos687.Greedy.value_2
#print axioms Erdos687.Greedy.value_3
#print axioms Erdos687.Greedy.value_5
#print axioms Erdos687.Greedy.value_7
#print axioms Erdos687.Greedy.value_11
#print axioms Erdos687.Greedy.value_13
#print axioms Erdos687.Greedy.value_17
#print axioms Erdos687.Greedy.value_19
