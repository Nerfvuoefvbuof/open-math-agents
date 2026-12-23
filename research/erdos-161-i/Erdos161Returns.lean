/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Forced red links and reverse incidences
@Nerfvuoefvbuof with Codex
-/
import Erdos161Crossing

namespace Returns161
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

/-- A separated group counts once even when several members are hit. -/
theorem replace_group {I X : Type*} [DecidableEq I] (old : Finset I) (i : I)
    (hit : X → Prop) [DecidablePred hit] (P : Finset X) (r : ℕ)
    (ok : old.card ≤ r)
    (single : ∀ x ∈ P, (if hit x then insert i old else old).card ≤ r) :
    (if ∃ x ∈ P, hit x then insert i old else old).card ≤ r := by
  split
  · rename_i h
    obtain ⟨x,hx,hh⟩ := h
    simpa only [if_pos hh] using single x hx
  · exact ok

/-- For a fixed suffix there are at most a^q choices of the old
    group if every point must lie in a set of size at most a. -/
theorem small_fibers {I : Type*} (S : Finset I) (weight : I → ℕ)
    (a q : ℕ) (h : ∀ i ∈ S, weight i ≤ a^q) :
    ∑ i ∈ S, weight i ≤ S.card * a^q := by
  simpa using (sum_le_sum h)

/-- Pigeonhole over possible new packets. The weights count
    suffixes admitting each packet, possibly with multiplicity. -/
theorem exchange {I : Type*} (S : Finset I) (w : I → ℝ)
    {m small cost bound : ℝ}
    (hm : 0 < m) (hc : 0 < cost) (hb : 0 < bound)
    (hs : small ≤ m/2) (hn : (S.card : ℝ) ≤ bound)
    (h : m ≤ small + cost * ∑ i ∈ S, w i) :
    ∃ i ∈ S, m / (2 * cost * bound) ≤ w i := by
  by_contra! hx
  have pos : 0 < m / (2 * cost * bound) := by positivity
  have l : (∑ i ∈ S, w i) < bound * (m / (2 * cost * bound)) := by
    rcases S.eq_empty_or_nonempty with hz|hz
    · rw [hz, sum_empty]
      exact mul_pos hb pos
    calc
      _ < ∑ _i ∈ S, m / (2 * cost * bound) := sum_lt_sum_of_nonempty hz hx
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hn pos.le
  have z := mul_lt_mul_of_pos_left l hc
  have eq : cost * (bound * (m / (2 * cost * bound))) = m/2 := by
    field_simp
  rw [eq] at z
  linarith

/-- Comparison with the term one step shorter in the maximum. -/
theorem maximal {m prev cost : ℝ} (h : 0 < cost) {l : ℕ}
    (best : prev / cost^l ≤ m / cost^(l+1)) :
    prev * cost ≤ m := by
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)] at best
  apply le_of_mul_le_mul_right _ (show 0 < cost^l by positivity)
  linarith only [best]

/-- Potential remains positive until at least half of the m packets. -/
theorem progress {m q h j phi : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hj : 0 ≤ j) (hj' : j ≤ m/2) (large : 10*(h+1) ≤ q)
    (down : 2*m*q/5 - j*(q/2 + h+1) ≤ phi) :
    0 < phi := by
  nlinarith only [mul_pos hm hq,down,
    mul_le_mul_of_nonneg_left large hj,mul_le_mul_of_nonneg_right hj' hq.le]

/-- The three 26-vertex contradictions, in red counts. -/
theorem eight_receivers :
    8 * Nat.choose 18 2 + 23 * 18 + 6 * Nat.choose 12 2 = 2034 ∧
    Nat.choose 26 3 < 2034 + 572 := by decide

theorem nine_receivers :
    9 * Nat.choose 17 2 + 27 * 17 + 5 * Nat.choose 12 2 + 27 = 2040 ∧
    Nat.choose 26 3 < 2040 + 572 := by decide

theorem ten_receivers :
    10 * (Nat.choose 16 2 - Nat.choose 3 2) + 39 * 16 +
      3 * Nat.choose 13 2 + 1 = 2029 ∧ Nat.choose 26 3 < 2029 + 572 := by decide

/-- General counting form. Triangles of the two mixed orientations and
    the two internal counts are disjoint. -/
theorem contradiction26 {u v w b z : ℕ}
    (sum : u+v+w+b+z = 2600) (hz : 572 ≤ z)
    (case1 : 1224 ≤ u ∧ 414 ≤ v ∧ 396 ≤ w ∨
             1224 ≤ u ∧ 459 ≤ v ∧ 330 ≤ w ∧ 27 ≤ b) : False := by
  omega

/-- Two-level count of red neighbors in a set where every link
    has at most cap copies, with a loss for the exceptional links. -/
theorem averaging {I : Type*} (S : Finset I) (w e : I → ℝ)
    {a b E : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ S, w i ≤ a + b * e i)
    (he : ∑ i ∈ S, e i ≤ E) :
    ∑ i ∈ S, w i ≤ S.card * a + b * E := by
  have H := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hb))

end Returns161

#print axioms Returns161.replace_group
#print axioms Returns161.small_fibers
#print axioms Returns161.exchange
#print axioms Returns161.maximal
#print axioms Returns161.progress
#print axioms Returns161.eight_receivers
#print axioms Returns161.nine_receivers
#print axioms Returns161.ten_receivers
#print axioms Returns161.contradiction26
#print axioms Returns161.averaging
