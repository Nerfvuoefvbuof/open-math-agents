import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Erdős 687(i) · From bounds on admissible sets to bounds on covers

The main finite results in Erdos687.Cover are sieve_transfer for the
cube-root strategy, admissible_transfer for two prime ranges, and
rule_out_cover to conclude an upper bound on Y. None of the analytic
estimates in the accompanying paper notes is assumed as an axiom.
The sieve hypotheses are explicit and the admissible maximum is
defined by a finite family of subsets.

Tested with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run with lake env lean -s65536 PowerRoute687.lean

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


end Erdos687.TwoStage

namespace Erdos687.Cover
open Finset
noncomputable section

/-- Number of positions in the longest p-class in the interval. -/
def width (y p : ℕ) := (y+p-1)/p

private theorem shift_class {n r p : ℕ} (hn : 1 ≤ n) (hp : 0 < p) (hm : n % p = r % p) :
    (n-1) % p = (r + (p-1)) % p := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hn, Nat.add_assoc, Nat.sub_add_cancel hp]
  exact Nat.modEq_add_modulus_iff.mpr hm

/-- In a progression of prime step p the indices inherit all forbidden
classes at primes q different from p. The range z can exceed p. -/
theorem reindex (y p z : ℕ) (hp : p.Prime) (a : ℕ → ℕ) (S : Finset ℕ)
    (hs : S ⊆ Icc 1 y) (hr : ∀ n ∈ S, n%p = a p%p)
    (hm : ∀ n ∈ S, ∀ q ∈ z.primesLE, q ≠ p → n%q ≠ a q%q) :
    ∃ A : Finset ℕ, A ⊆ range (width y p) ∧ A.card = S.card ∧
      ∀ q ∈ z.primesLE, q ≠ p → ∃ r : ℕ, ∀ k ∈ A, k%q ≠ r%q := by
  let f := fun n : ℕ => (n-1)/p
  have bounds (n : ℕ) (hn : n ∈ S) : 1 ≤ n ∧ n ≤ y := mem_Icc.mp (hs hn)
  have coord (n : ℕ) (hn : n ∈ S) :
      (a p + (p-1)) % p + p*f n = n-1 := by
    rw [← shift_class (bounds n hn).1 hp.pos (hr n hn)]
    exact Nat.mod_add_div _ _
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    change (n-1)/p + 1 ≤ (y+p-1)/p
    rw [← Nat.add_div_right (n-1) hp.pos]
    have := bounds n hn
    exact Nat.div_le_div_right (by omega)
  · apply card_image_iff.mpr
    intro n hn m hm' he
    have h₁ := coord n hn
    rw [he, coord m hm'] at h₁
    have := (bounds n hn).1
    have := (bounds m hm').1
    omega
  · intro q hq hne
    have hprime := Nat.prime_of_mem_primesLE hq
    have hcop := (Nat.coprime_primes hp hprime).mpr (Ne.symm hne)
    let r := Nat.chineseRemainder hcop (a p + (p-1)) (a q + (q-1))
    refine ⟨r.val / p, ?_⟩
    intro k hk he
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hmod : n-1 ≡ r.val [MOD q] := by
      have hj : f n ≡ r.val / p [MOD q] := he
      have ht := (hj.mul_left p).add_left ((a p + (p-1)) % p)
      have heq : r.val % p = (a p + (p-1)) % p := r.property.1
      rw [coord n hn, ← heq, Nat.mod_add_div] at ht
      exact ht
    have bad := (hmod.trans r.property.2).add_right 1
    rw [Nat.sub_add_cancel (bounds n hn).1, Nat.add_assoc,
      Nat.sub_add_cancel hprime.pos] at bad
    exact hm n hn q hq hne (Nat.modEq_add_modulus_iff.mp bad)

/-- A finite upper sieve at a specified level. -/
def sieveCap (M z : ℕ) (b : ℝ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ range M →
    (∀ q ∈ z.primesLE, ∃ r : ℕ, ∀ k ∈ A, k%q ≠ r%q) → (A.card:ℝ) ≤ b

/-- Pull back an upper sieve on the index interval. -/
theorem apply_cap (y p z : ℕ) (hp : p.Prime) (hz : z < p)
    (a : ℕ → ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 y)
    (hr : ∀ n ∈ S, n%p = a p%p)
    (hm : ∀ n ∈ S, ∀ q ∈ z.primesLE, n%q ≠ a q%q)
    (b : ℝ) (hc : sieveCap (width y p) z b) : (S.card:ℝ) ≤ b := by
  obtain ⟨A,hA,he,hmiss⟩ := reindex y p z hp a S hs hr (fun n hn q hq _ => hm n hn q hq)
  rw [← he]
  refine hc A hA fun q hq => hmiss q hq ?_
  exact ne_of_lt (lt_of_le_of_lt (Nat.mem_primesLE.mp hq).1 hz)

/-- Exact endpoint check for the fourth-root starting prime. -/
theorem fourth_root_width (y p : ℕ) (hp : 0 < p) (hy : y ≤ p^4) :
    width y p ≤ p^3 := by
  apply Nat.le_of_lt_succ
  rw [width, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
  rw [show p^4 = p^3*p by rw [show (4:ℕ) = 3+1 from rfl, pow_succ]] at hy
  omega

end
end Erdos687.Cover

/-! Greedy completion of a partially admissible set. -/

namespace Erdos687.Cover

open Finset
noncomputable section

def admissible (A : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ n ∈ A, n % q ≠ r % q

def peak (M : ℕ) : ℕ := by
  classical
  exact ((range M).powerset.filter admissible).sup Finset.card

def cost (M : ℕ) (P : Finset ℕ) : ℝ :=
  (peak M : ℝ) / ∏ q ∈ P, (1 - 1 / (q : ℝ))

theorem peak_bound (M : ℕ) (A : Finset ℕ) (ha : A ⊆ range M) (had : admissible A) :
    A.card ≤ peak M := by
  classical
  unfold peak
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ha, had⟩)

theorem peak_attained (M : ℕ) :
    ∃ A ⊆ range M, admissible A ∧ A.card = peak M := by
  classical
  let F := (range M).powerset.filter admissible
  have hF : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    exact fun _ _ => ⟨0, fun n hn => (notMem_empty n hn).elim⟩
  obtain ⟨A, ha, hm⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hs, had⟩ := mem_filter.mp ha
  have hsub := mem_powerset.mp hs
  exact ⟨A, hsub, had, le_antisymm (peak_bound M A hsub had) (Finset.sup_le hm)⟩

private theorem proportion_pos (q : ℕ) (hq : q.Prime) :
    0 < 1 - 1 / (q : ℝ) := by
  have h : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < q)).mpr h)

/-- Deleting a least occupied residue loses at most the average class size. -/
private theorem small_class (A : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    ∃ r < q, ((A.filter fun n => n % q = r).card : ℝ) ≤
      (1 / (q : ℝ)) * A.card := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have maps : ∀ n ∈ A, n % q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt _ hq)
  have hsum : (∑ _n ∈ A, (1 : ℝ)) ≤ (range q).card • ((1 / (q : ℝ)) * A.card) := by
    rw [card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hq']
    simp
  obtain ⟨r, hr, h⟩ := Finset.exists_sum_fiber_le_of_maps_to_of_sum_le_nsmul
    (f := fun n => n % q) maps ⟨0, mem_range.mpr hq⟩ hsum
  exact ⟨r, mem_range.mp hr, by simpa using h⟩

theorem greedy_completion (P A : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    ∃ B ⊆ A, (∀ q ∈ P, ∃ r : ℕ, ∀ n ∈ B, n % q ≠ r % q) ∧
      (A.card : ℝ) * (∏ q ∈ P, (1 - 1 / (q : ℝ))) ≤ B.card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨A, Subset.rfl, by simp, by simp⟩
  | @insert q P hq ih =>
    have hprime := hp q (mem_insert_self q P)
    obtain ⟨B, hB, hmiss, hbound⟩ := ih (fun p h => hp p (mem_insert_of_mem h))
    obtain ⟨r, hr, hsmall⟩ := small_class B q hprime.pos
    let D := B.filter fun n => n % q = r
    have hd : D ⊆ B := filter_subset _ _
    refine ⟨B \ D, (sdiff_subset).trans hB, ?_, ?_⟩
    · intro p h
      rcases mem_insert.mp h with rfl | h
      · refine ⟨r, fun n hn he => ?_⟩
        rw [Nat.mod_eq_of_lt hr] at he
        exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1, he⟩)
      · obtain ⟨s, hs⟩ := hmiss p h
        exact ⟨s, fun n hn => hs n (mem_sdiff.mp hn).1⟩
    · have split : ((B \ D).card : ℝ) + (D.card : ℝ) = B.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hd
      change (D.card : ℝ) ≤ (1 / (q : ℝ)) * B.card at hsmall
      rw [prod_insert hq, mul_comm (1 - 1 / (q : ℝ)), ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hbound (proportion_pos q hprime).le).trans ?_
      linarith only [split, hsmall]

/-- A set in the interval missing a class at every relevant prime outside
P can exceed the admissible maximum by at most the reciprocal product. -/
theorem completion_bound (M : ℕ) (P A : Finset ℕ) (hp : ∀ q ∈ P, q.Prime)
    (ha : A ⊆ range M)
    (hm : ∀ q ∈ M.primesLE, q ∉ P → ∃ r : ℕ, ∀ n ∈ A, n % q ≠ r % q) :
    (A.card : ℝ) ≤ cost M P := by
  obtain ⟨B, hB, hmiss, hbound⟩ := greedy_completion P A hp
  have had : admissible B := by
    intro q hq
    by_cases h : q ∈ P
    · exact hmiss q h
    by_cases hle : q ≤ M
    · obtain ⟨r, hr⟩ := hm q (Nat.mem_primesLE.mpr ⟨hle, hq⟩) h
      exact ⟨r, fun n hn => hr n (hB hn)⟩
    · have hlt := lt_of_not_ge hle
      refine ⟨M, fun n hn => ?_⟩
      have hnM := mem_range.mp (ha (hB hn))
      rw [Nat.mod_eq_of_lt (hnM.trans hlt), Nat.mod_eq_of_lt hlt]
      exact hnM.ne
  unfold cost
  rw [le_div_iff₀ (Finset.prod_pos fun q h => proportion_pos q (hp q h))]
  exact hbound.trans (Nat.cast_le.mpr (peak_bound M B (hB.trans ha) had))

end
end Erdos687.Cover

/-!
# Counting the first hit and counting single hits

A point that disappears between two sieve cutoffs has a least hitting prime.
Counting every hit and counting a single hit once more gives each such point
weight at least two, without assuming that the cutoffs are ordered.
-/

noncomputable section

namespace Erdos687.Cover

open Finset

/-- The points whose first hit is at p. -/
def firstHits (p y : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (TwoStage.survivors (p - 1) y a).filter fun n => n % p = a p % p

/-- The points surviving through w that are hit at p. -/
def raw (w p y : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (TwoStage.survivors w y a).filter fun n => n % p = a p % p

/-- The points in raw whose only hit through z is at p. -/
def single (w z p y : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (raw w p y a).filter fun n => ∀ q ∈ z.primesLE, q ≠ p → n % q ≠ a q % q

private theorem firstHit_of_sdiff {x z y n : ℕ} {a : ℕ → ℕ}
    (hn : n ∈ TwoStage.survivors z y a \ TwoStage.survivors x y a) :
    ∃ p ∈ x.primesLE \ z.primesLE, n ∈ firstHits p y a := by
  obtain ⟨hz, hx⟩ := mem_sdiff.mp hn
  obtain ⟨hi, hmiss⟩ := mem_filter.mp hz
  let T := x.primesLE.filter fun p => n % p = a p % p
  have hT : T.Nonempty := by
    by_contra h
    apply hx
    exact mem_filter.mpr ⟨hi, fun p hp he => h ⟨p, mem_filter.mpr ⟨hp, he⟩⟩⟩
  let p := T.min' hT
  have hp : p ∈ T := min'_mem T hT
  obtain ⟨hpx, he⟩ := mem_filter.mp hp
  refine ⟨p, mem_sdiff.mpr ⟨hpx, fun h => hmiss p h he⟩, mem_filter.mpr ⟨?_, he⟩⟩
  refine mem_filter.mpr ⟨hi, ?_⟩
  intro q hq heq
  have hp0 : 0 < p := (Nat.prime_of_mem_primesLE hpx).pos
  have hqx := Nat.primesLE_mono (Nat.sub_le p 1 |>.trans (Nat.mem_primesLE.mp hpx).1) hq
  have hle : p ≤ q := min'_le T q (mem_filter.mpr ⟨hqx, heq⟩)
  have hlt := (Nat.mem_primesLE.mp hq).1
  omega

theorem first_charge (x z y : ℕ) (a : ℕ → ℕ) :
    ((TwoStage.survivors z y a).card : ℝ) ≤
      ((TwoStage.survivors x y a).card : ℝ) +
        ∑ p ∈ x.primesLE \ z.primesLE, ((firstHits p y a).card : ℝ) := by
  let T := x.primesLE \ z.primesLE
  have sub : TwoStage.survivors z y a ⊆ TwoStage.survivors x y a ∪
      T.biUnion (fun p => firstHits p y a) := by
    intro n hn
    by_cases hx : n ∈ TwoStage.survivors x y a
    · exact mem_union.mpr (Or.inl hx)
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        (firstHit_of_sdiff (mem_sdiff.mpr ⟨hn, hx⟩))))
  have h : (TwoStage.survivors z y a).card ≤ (TwoStage.survivors x y a).card +
      ∑ p ∈ T, (firstHits p y a).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  exact_mod_cast h

private theorem incidence_le (S T : Finset ℕ) (f : ℕ → Finset ℕ) :
    (∑ n ∈ S, (T.filter fun p => n ∈ f p).card) ≤ ∑ p ∈ T, (f p).card := by
  calc
    _ = ∑ n ∈ S, ∑ p ∈ T, if n ∈ f p then 1 else 0 := by simp
    _ = ∑ p ∈ T, ∑ n ∈ S, if n ∈ f p then 1 else 0 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun p _ => ?_
      simpa only [Finset.sum_boole, Nat.cast_id] using card_le_card
        (show (S.filter fun n => n ∈ f p) ⊆ f p from fun _ hn => (mem_filter.mp hn).2)

theorem single_charge (w z y : ℕ) (a : ℕ → ℕ) :
    2 * (((TwoStage.survivors w y a).card : ℝ) -
      ((TwoStage.survivors z y a).card : ℝ)) ≤
        ∑ p ∈ z.primesLE \ w.primesLE,
          (((raw w p y a).card : ℝ) + ((single w z p y a).card : ℝ)) := by
  let S := TwoStage.survivors w y a \ TwoStage.survivors z y a
  let T := z.primesLE \ w.primesLE
  let R := fun p => raw w p y a
  let P := fun p => single w z p y a
  have pointwise : ∀ n ∈ S, 2 ≤ (T.filter fun p => n ∈ R p).card +
      (T.filter fun p => n ∈ P p).card := by
    intro n hn
    obtain ⟨p, hp, hfirst⟩ := firstHit_of_sdiff hn
    have hw := (mem_sdiff.mp hn).1
    have hr : n ∈ R p := mem_filter.mpr ⟨hw, (mem_filter.mp hfirst).2⟩
    have hpR : p ∈ T.filter fun q => n ∈ R q := mem_filter.mpr ⟨hp, hr⟩
    by_cases h : (T.filter fun q => n ∈ R q).card ≤ 1
    · have hs : n ∈ P p := by
        refine mem_filter.mpr ⟨hr, ?_⟩
        intro q hq hne he
        have hqw : q ∉ w.primesLE := fun hqw => (mem_filter.mp hw).2 q hqw he
        have hqR : q ∈ T.filter fun t => n ∈ R t :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq, hqw⟩, mem_filter.mpr ⟨hw, he⟩⟩
        exact hne (card_le_one.mp h q hqR p hpR)
      have hpP : p ∈ T.filter fun q => n ∈ P q := mem_filter.mpr ⟨hp, hs⟩
      exact Nat.add_le_add (card_pos.mpr ⟨p, hpR⟩) (card_pos.mpr ⟨p, hpP⟩)
    · omega
  have h : 2 * S.card ≤ ∑ p ∈ T, ((R p).card + (P p).card) := by
    calc
      _ = ∑ _n ∈ S, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ S, ((T.filter fun p => n ∈ R p).card +
          (T.filter fun p => n ∈ P p).card) := sum_le_sum pointwise
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib]
        exact Nat.add_le_add (incidence_le S T R) (incidence_le S T P)
  have hd : (TwoStage.survivors w y a).card ≤ S.card + (TwoStage.survivors z y a).card :=
    card_le_card_sdiff_add_card
  have hr : 2 * (TwoStage.survivors w y a).card ≤
      (∑ p ∈ T, ((R p).card + (P p).card)) + 2 * (TwoStage.survivors z y a).card := by
    omega
  rw [mul_sub, sub_le_iff_le_add]
  exact_mod_cast hr

end Erdos687.Cover

end

namespace Erdos687.Cover
open Finset TwoStage
noncomputable section

/-- Retain missing residues through z, and pay the loss for any
other primes needed to make the progression indices admissible. -/
def extensionCost (y p z : ℕ) : ℝ :=
  cost (width y p) (insert p ((width y p).primesLE \ z.primesLE))

theorem progression_cost (y p z : ℕ) (hp : p.Prime) (a : ℕ → ℕ) (S : Finset ℕ)
    (hs : S ⊆ Icc 1 y) (hr : ∀ n ∈ S, n%p = a p%p)
    (hm : ∀ n ∈ S, ∀ q ∈ z.primesLE, q ≠ p → n%q ≠ a q%q) :
    (S.card:ℝ) ≤ extensionCost y p z := by
  obtain ⟨A,hA,he,hmiss⟩ := reindex y p z hp a S hs hr hm
  rw [← he]
  refine completion_bound _ _ A ?_ hA ?_
  · intro q hq
    rcases mem_insert.mp hq with rfl | hn
    · exact hp
    exact Nat.prime_of_mem_primesLE (mem_sdiff.mp hn).1
  · intro q hq hn
    exact hmiss q (by
      by_contra hj
      exact hn (mem_insert_of_mem (mem_sdiff.mpr ⟨hq,hj⟩)))
      (fun h => hn (mem_insert.mpr (Or.inl h)))

theorem first_cost (p y : ℕ) (hp : p.Prime) (a : ℕ → ℕ) :
    ((firstHits p y a).card:ℝ) ≤ extensionCost y p (p-1) := by
  exact progression_cost y p (p-1) hp a _
    (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1)
    (fun _ hn => (mem_filter.mp hn).2)
    (fun _ hn q hq _ => (mem_filter.mp (mem_filter.mp hn).1).2 q hq)

theorem single_cost (w z p y : ℕ) (hp : p.Prime) (a : ℕ → ℕ) :
    ((single w z p y a).card:ℝ) ≤ extensionCost y p z := by
  exact progression_cost y p z hp a _
    (fun _ hn => (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1)
    (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).2)
    (fun _ hn => (mem_filter.mp hn).2)

/-- Finite first-hit inequality. An upper sieve at any level up to p−1
can be used through monotonicity. -/
theorem sieve_transfer (x z y : ℕ) (a : ℕ → ℕ) (H : ℕ → ℝ) (level : ℕ → ℕ)
    (hc : ∀ p ∈ x.primesLE \ z.primesLE, level p < p ∧
      sieveCap (width y p) (level p) (H p)) :
    ((survivors z y a).card:ℝ) ≤ ((survivors x y a).card:ℝ) +
      ∑ p ∈ x.primesLE \ z.primesLE, H p := by
  refine (first_charge x z y a).trans (add_le_add le_rfl (sum_le_sum fun p hp => ?_))
  obtain ⟨hl,hcap⟩ := hc p hp
  have hq := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  exact apply_cap y p (level p) hq hl a (firstHits p y a)
    (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1)
    (fun _ hn => (mem_filter.mp hn).2)
    (by
      intro n hn q hj
      have ht : n ∈ survivors (p-1) y a := (mem_filter.mp hn).1
      unfold survivors at ht
      exact (mem_filter.mp ht).2 q (Nat.primesLE_mono (show level p ≤ p-1 by omega) hj)) _ hcap

def allowedHits (w z x y : ℕ) (H : ℕ → ℝ) : ℝ :=
  (∑ p ∈ z.primesLE \ w.primesLE, (H p + extensionCost y p z))/2 +
    ∑ p ∈ x.primesLE \ z.primesLE, extensionCost y p (p-1)

/-- A finite bound using all incidences and single hits in the first
band, then the first hit of each remaining point in the second band. -/
theorem admissible_transfer (w z x y : ℕ) (a : ℕ → ℕ) (H : ℕ → ℝ)
    (hc : ∀ p ∈ z.primesLE \ w.primesLE, sieveCap (width y p) w (H p)) :
    ((survivors w y a).card:ℝ) ≤ ((survivors x y a).card:ℝ) +
      allowedHits w z x y H := by
  have early : 2 * (((survivors w y a).card:ℝ) - ((survivors z y a).card:ℝ)) ≤
      ∑ p ∈ z.primesLE \ w.primesLE, (H p + extensionCost y p z) := by
    refine (single_charge w z y a).trans (sum_le_sum fun p hp => ?_)
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    have hq := Nat.prime_of_mem_primesLE h₁
    have hlt : w < p := lt_of_not_ge (fun h => h₂ (Nat.mem_primesLE.mpr ⟨h,hq⟩))
    refine add_le_add ?_ (single_cost w z p y hq a)
    exact apply_cap y p w hq hlt a _
      (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1)
      (fun _ hn => (mem_filter.mp hn).2)
      (fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).2) _ (hc p hp)
  have late : ((survivors z y a).card:ℝ) ≤ ((survivors x y a).card:ℝ) +
      ∑ p ∈ x.primesLE \ z.primesLE, extensionCost y p (p-1) := by
    refine (first_charge x z y a).trans (add_le_add le_rfl (sum_le_sum fun p hp =>
      first_cost p y (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) a))
  unfold allowedHits
  linarith only [early,late]

/-- A strict comparison rules out any cover of this length. -/
theorem rule_out_cover (w z x y : ℕ) (H : ℕ → ℝ)
    (hc : ∀ p ∈ z.primesLE \ w.primesLE, sieveCap (width y p) w (H p))
    (h : ∀ a : ℕ → ℕ, allowedHits w z x y H < ((survivors w y a).card:ℝ)) :
    Y x < y := by
  by_contra! hxy
  obtain ⟨a,ha⟩ := (le_Y_iff_covered x y).mp hxy
  have he : survivors x y a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hi,hmiss⟩ := mem_filter.mp hn
    obtain ⟨p,hpx,hp,hmod⟩ := ha n hi
    exact hmiss p (Nat.mem_primesLE.mpr ⟨hpx,hp⟩) hmod
  have hu := admissible_transfer w z x y a H hc
  rw [he,card_empty,Nat.cast_zero,zero_add] at hu
  exact (not_lt.mpr hu) (h a)

end
end Erdos687.Cover

#print axioms Erdos687.Cover.reindex
#print axioms Erdos687.Cover.apply_cap
#print axioms Erdos687.Cover.fourth_root_width
#print axioms Erdos687.Cover.peak_bound
#print axioms Erdos687.Cover.peak_attained
#print axioms Erdos687.Cover.greedy_completion
#print axioms Erdos687.Cover.completion_bound
#print axioms Erdos687.Cover.first_charge
#print axioms Erdos687.Cover.single_charge
#print axioms Erdos687.Cover.progression_cost
#print axioms Erdos687.Cover.first_cost
#print axioms Erdos687.Cover.single_cost
#print axioms Erdos687.Cover.sieve_transfer
#print axioms Erdos687.Cover.admissible_transfer
#print axioms Erdos687.Cover.rule_out_cover
