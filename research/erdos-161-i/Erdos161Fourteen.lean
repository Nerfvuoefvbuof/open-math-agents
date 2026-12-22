/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | A 14-vertex triple system with six completions per pair
@Nerfvuoefvbuof with Codex

See Fourteen.md. Only the finite design and rounding step are formalized here.
-/
import Erdos161Rounding

open Finset Transfer161 Local161 Rows161
namespace Fourteen161

abbrev V := Fin 14

def pos (i j : V) : Bool :=
  if i.val = 13 ∨ j.val = 13 then true else
    let r := (i.val+13-j.val)%13
    decide (r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 10 ∨ r = 12)

def edge (i j k : V) : Bool :=
  (pos i j ^^ pos j k) ^^ pos k i

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem symm : ∀ i j : V, pos i j = pos j i := by decide +kernel

theorem turn (i j k : V) : edge i j k = edge j k i := by
  unfold edge
  cases pos i j <;> cases pos j k <;> cases pos k i <;> rfl

theorem swap (i j k : V) : edge i j k = edge j i k := by
  unfold edge
  rw [symm j i, symm i k, symm k j]
  cases pos i j <;> cases pos j k <;> cases pos k i <;> rfl

def degree (i j : V) :=
  (univ.filter fun k : V => k ≠ i ∧ k ≠ j ∧ edge i j k = true).card

theorem six : ∀ i j : V, i ≠ j → degree i j = 6 := by decide +kernel

theorem rounded {n t A s w : ℕ} {c : Col n} {b : Bool}
    {S S' : Edge t} {F F' : Pattern t}
    (ht : 0 < t) (hn : 2*t^2 ≤ n) (ha : A = 78*s+w)
    (hw : 2*(w*t)+2 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    5*Separate161.pair n t A s c b S S' F F' ≤ 234*(s:ℝ)*t := by
  have h := Round161.lattice ht hn ha hw p q
  rw [ha] at h
  have hn' : 5*(s*holes S F + 2*s*holes S' F') ≤ 234*s*t := by linarith
  calc
    _ ≤ 5*(↑(s*holes S F + 2*s*holes S' F' : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Separate161.pair_le ..) (by norm_num)
    _ ≤ _ := by exact_mod_cast hn'


/-- Equality at the rounded boundary forces all first-price degrees
    to attain their individual cap. -/
theorem rigid {n t A s w : ℕ} {c : Col n} {b : Bool}
    {S S' : Edge t} {F F' : Pattern t}
    (ht : 0 < t) (hn : 2*t^2 ≤ n) (ha : A = 78*s+w)
    (hw : 2*(w*t)+2 < s)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F')
    (eq : 234*(s:ℝ)*t ≤ 5*Separate161.pair n t A s c b S S' F F') :
    holes S F = 26*t ∧ 5*holes S' F' = 52*t ∧ S = univ ∧
    ∀ i, Twin161.deg S F i = 78 := by
  have hb : 234*(s:ℝ)*t ≤ 5*↑(s*holes S F + 2*s*holes S' F' : ℕ) :=
    eq.trans (mul_le_mul_of_nonneg_left (Separate161.pair_le ..) (by norm_num))
  have he : 234*s*t ≤ 5*(s*holes S F + 2*s*holes S' F') := by exact_mod_cast hb
  have hi := Round161.lattice ht hn ha hw p q
  have hr := Twin161.pay_two ht hn p q
  rw [ha] at hi hr
  have hp : 0 < s := by omega
  have hws : w < s := by have := Nat.le_mul_of_pos_right w ht; omega
  have hu : A < (78+1)*s := by omega
  have hc := Round161.rounded_degree ht hn hu p
  have heq : holes S F = 26*t := by
    by_contra! h
    have hle : holes S F + 1 ≤ 26*t := by omega
    linarith only [he, hr, hw, Nat.mul_le_mul_left s hle]
  have heq' : 5*holes S' F' = 52*t := by
    rw [heq] at he hi
    apply Nat.eq_of_mul_eq_mul_left hp
    linarith only [he,hi]
  have ht2 : t ≤ n := by nlinarith
  have hw₀ : 0 < (tuples n t).card := by
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using ht2))
  have hd (i : Fin t) (h : i ∈ S) : Twin161.deg S F i ≤ 78 := by
    have hs : s*Twin161.deg S F i ≤ A := Match161.degree_bound hw₀ p h
    by_contra! h'
    have := Nat.mul_le_mul_left s (show 79 ≤ Twin161.deg S F i by omega)
    omega
  have sum := Twin161.sum_degrees S F
  rw [heq] at sum
  have hcard : S.card ≤ t := by simpa using card_le_univ S
  have hsum : ∑ i ∈ S, Twin161.deg S F i ≤ ∑ _i ∈ S, 78 := sum_le_sum hd
  rw [sum_const,smul_eq_mul] at hsum
  have hall : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin]; omega)
  refine ⟨heq,heq',hall,?_⟩
  intro i
  have hi : i ∈ S := by rw [hall]; simp
  by_contra! hh
  have hu' : ∑ i ∈ S, Twin161.deg S F i < ∑ _i ∈ S, 78 :=
    sum_lt_sum hd ⟨i,hi,lt_of_le_of_ne (hd i hi) hh⟩
  rw [sum_const,smul_eq_mul] at hu'
  omega

end Fourteen161

#print axioms Fourteen161.symm
#print axioms Fourteen161.turn
#print axioms Fourteen161.swap
#print axioms Fourteen161.six
#print axioms Fourteen161.rounded
#print axioms Fourteen161.rigid
