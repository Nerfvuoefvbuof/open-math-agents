/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Rounding the two-scale bound at high prices
@Nerfvuoefvbuof with Codex

Partial results. See Rounding.md and Threshold.md.
-/
import Erdos161Separation

open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical
namespace Round161

variable {n t A s g L w : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

/-- The rounded degree bound at the first price. -/
lemma rounded_degree (ht : 0 < t) (hn : 2*t^2 ≤ n) (hu : A < (g+1)*s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F) : 3 * holes S F ≤ g*t := by
  have htn : 2*t ≤ n := by nlinarith
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin]
    omega
  have hdeg (i : Fin t) (hi : i ∈ S) : deg S F i ≤ g := by
    have hz : s * deg S F i ≤ A := degree_bound hw p hi
    by_contra! he
    have := Nat.mul_le_mul_right s (show g+1 ≤ deg S F i by omega)
    rw [Nat.mul_comm (deg S F i)] at this
    omega
  exact (by
    rw [← sum_degrees]
    have hb := sum_le_sum (s := S) (f := deg S F) (g := fun _ => g) hdeg
    rw [sum_const, smul_eq_mul, Nat.mul_comm] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ S)))

theorem offset (ht : 0 < t) (hn : 2*t^2 ≤ n) (ha : A = g*s+w) (hw : w < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    5 * (s*holes S F + 2*s*holes S' F') + w*t ≤ 3*(A*t)+2 := by
  have hu : A < (g+1)*s := by rw [Nat.add_mul, one_mul]; omega
  have deg := rounded_degree ht hn hu p
  have h := pay_two ht hn p q
  rw [ha] at h ⊢
  linarith only [h,Nat.mul_le_mul_left s deg]

/-- The pair cost is a multiple of s. In the indicated range no partial
    recovery of the degree remainder is possible. -/
theorem lattice (ht : 0 < t) (hn : 2*t^2 ≤ n) (ha : A = g*s+w)
    (hw : 2*(w*t)+2 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    5 * (s*holes S F + 2*s*holes S' F') + 3*(w*t) ≤ 3*(A*t) := by
  have hws : w < s := by have := Nat.le_mul_of_pos_right w ht; omega
  have h := offset ht hn ha hws p q
  have cap : 5 * (holes S F + 2*holes S' F') ≤ 3*(g*t) := by
    by_contra! he
    have hu := Nat.mul_le_mul_left s (Nat.succ_le_of_lt he)
    rw [ha] at h
    linarith only [hu,h,hw]
  rw [ha]
  linarith only [Nat.mul_le_mul_left s cap]

/-- A simultaneous additive saving, including both very small and
    nonzero remainders. -/
theorem high (ht : 0 < t) (hn : 2*t^2 ≤ n) (hg : 0 < g)
    (hs : 2*g*t ≤ 2^s) (ha : A = g*s+w) (hw : w < s)
    (hL : 32*(g+2)*2^L ≤ t) (hbig : 6*(L*t)+6 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    5 * (s*holes S F + 2*s*holes S' F') + 3*(L*t) ≤ 3*(A*t) := by
  by_cases hsm : w ≤ L
  · have bound : 32*(g+2)*2^(A-g*s) ≤ t := by
      apply le_trans _ hL
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hu : A < (g+1)*s := by rw [Nat.add_mul, one_mul]; omega
    have h := saving ht hn hg hs (by omega : g*s ≤ A) hu bound p q
    have h₁ : 12*g*(L*t) + 8*g ≤ 3*(A*t) := by
      have hz : 4*(L*t)+3 ≤ s*t := by have := Nat.le_mul_of_pos_right s ht; omega
      rw [ha]
      linarith only [Nat.mul_le_mul_left g hz,Nat.zero_le (w*t),hg]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*g by positivity)
    linarith only [h,h₁]
  by_cases hmid : 2*(w*t)+2 < s
  · have h := lattice ht hn ha hmid p q
    have := Nat.mul_le_mul_right t (Nat.le_of_lt (lt_of_not_ge hsm))
    omega
  have h := offset ht hn ha hw p q
  omega

theorem high_q (ht : 0 < t) (hn : 2*t^2 ≤ n) (hg : 0 < g)
    (hs : 2*g*t ≤ 2^s) (ha : A = g*s+w) (hw : w < s)
    (hL : 32*(g+2)*2^L ≤ t) (hbig : 6*(L*t)+6 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    5*Separate161.pair n t A s c b S S' F F' + 3*((L:ℝ)*t) ≤ 3*((A:ℝ)*t) := by
  calc
    _ ≤ 5*(↑(s*holes S F + 2*s*holes S' F' : ℕ) : ℝ) + 3*((L:ℝ)*t) :=
      add_le_add (mul_le_mul_of_nonneg_left (Separate161.pair_le ..) (by norm_num)) le_rfl
    _ ≤ _ := by exact_mod_cast high ht hn hg hs ha hw hL hbig p q

end Round161

#print axioms Round161.rounded_degree
#print axioms Round161.offset
#print axioms Round161.lattice
#print axioms Round161.high
#print axioms Round161.high_q
