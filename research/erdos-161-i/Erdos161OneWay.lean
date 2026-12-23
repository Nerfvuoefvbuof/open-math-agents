/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | One-way red completions
@Nerfvuoefvbuof with Codex
-/
import Erdos161Returns

namespace OneWay161
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

/-- The three copied roles have at most one blue triple internally. -/
theorem source23 :
    Nat.choose 11 3 + 3 * (Nat.choose 4 2 * (23 - 4) + 1) = 510 ∧
    510 + 23 * Nat.choose 4 2 + 1 = 649 ∧
    649 < Cover161.floorBlue 27 := by decide

/-- No assumption on the other orientation of mixed triples. -/
theorem forward {inside outside back total : ℕ}
    (hi : inside ≤ 510) (ho : outside ≤ 1) (hb : back ≤ 23 * 6)
    (h : total = inside + outside + back)
    (test : 650 ≤ total) : False := by omega

theorem clique_receiver :
    439 + 22 * Nat.choose 4 2 < Cover161.floorBlue 26 ∧
    511 + 23 * Nat.choose 4 2 < Cover161.floorBlue 27 := by decide

/-- A center in a link with three mutually adjacent leaves. -/
theorem star4 : Nat.choose 4 3 - Nat.choose 3 2 = 1 := by decide

/-- Select a least-degree role by averaging over the finite roles. -/
theorem least_role {I : Type*} (S : Finset I) (d : I → ℕ) {m : ℕ}
    (hs : S.Nonempty) (count : ∑ x ∈ S, d x ≤ 3 * m) :
    ∃ x ∈ S, d x ≤ 3*m / S.card := by
  by_contra! hall
  have h : (∑ _x ∈ S, (3*m / S.card + 1)) ≤ ∑ x ∈ S, d x :=
    sum_le_sum fun x hx => hall x hx
  rw [sum_const,smul_eq_mul] at h
  have hs' := card_pos.mpr hs
  have b := Nat.mod_lt (3*m) hs'
  have a := Nat.mod_add_div (3*m) S.card
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

def cutoff (r : ℕ) : ℕ :=
  [3,39,75,111,147,183,226,296,368,440,512][r-13]?.getD 0

def step (r m : ℕ) : ℕ := m + 3*m/r + (r-1)

def iterate (r m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => iterate (r+1) (step r m) k

theorem step_mono {r i j : ℕ} (h : i ≤ j) :
    step r i ≤ step r j := by
  have a : 3*i/r ≤ 3*j/r := Nat.div_le_div_right (Nat.mul_le_mul_left 3 h)
  unfold step
  omega

theorem iterate_mono {r i j : ℕ} (k : ℕ) (h : i ≤ j) :
    iterate r i k ≤ iterate r j k := by
  induction k generalizing r i j with
  | zero => exact h
  | succ k ih =>
    rw [iterate,iterate]
    exact ih (step_mono h)

theorem to22 : ∀ i : Fin 9,
    iterate (13+i.val) (cutoff (13+i.val)-1) (9-i.val) < 440 := by decide +kernel

theorem exact_last : step 21 367 = 439 ∧ cutoff 22 = 440 := by decide

/-- Repeating the same copying argument with one role at each step. -/
theorem all_rows (i : Fin 9) (m : ℕ) (h : m < cutoff (13+i.val)) :
    iterate (13+i.val) m (9-i.val) < 440 :=
  lt_of_le_of_lt (iterate_mono _ (by omega)) (to22 i)

theorem exponents :
    4^3 = (64:ℕ) ∧ 64*14 < 2048 ∧ 2^9 * 23 < (20000:ℕ) ∧
    3 * (4^2 + 4 + 1) + 64 * 14 < (2048:ℕ) := by decide

theorem packet_union {u h n t C cost : ℝ}
    (hh : 0 < h) (hn : 0 < n) (ht : 0 < t) (hc : 0 < C)
    (small : u ≤ h*n/(512*C*t))
    (bound : cost ≤ (C*t/h) * u * (8*C*t/n)) :
    cost ≤ C*t/64 := by
  have z := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left small (show 0 ≤ C*t/h by positivity))
    (show 0 ≤ 8*C*t/n by positivity)
  apply bound.trans
  apply z.trans
  field_simp
  norm_num


def loss (a b : ℕ) := a * Nat.choose b 2 + Nat.choose b 3

theorem three_layers :
    Nat.choose 12 3 + loss 12 6 + loss 18 3 + loss 21 3 + loss 24 2 = 563 ∧
    563 + 8 < Cover161.floorBlue 26 := by decide

theorem two_layers :
    Nat.choose 12 3 + 2 * loss 16 4 + loss 20 3 + loss 23 3 = 551 ∧
    551 + 20 < Cover161.floorBlue 26 := by decide

theorem separated_centers :
    Nat.choose 11 3 + loss 23 3 + loss 14 4 + loss 18 4 + loss 22 4 = 571 ∧
    571 < Cover161.floorBlue 26 := by decide

/-- The charge for a role copy, including triples with both copies. -/
theorem copy_bound {r m j l total : ℕ} (hj : j ≤ 3*m/r)
    (hl : l ≤ r-1) (h : total ≤ m+j+l) : total ≤ step r m := by
  unfold step
  omega

end OneWay161

#print axioms OneWay161.source23
#print axioms OneWay161.forward
#print axioms OneWay161.clique_receiver
#print axioms OneWay161.star4
#print axioms OneWay161.least_role
#print axioms OneWay161.step_mono
#print axioms OneWay161.iterate_mono
#print axioms OneWay161.to22
#print axioms OneWay161.exact_last
#print axioms OneWay161.all_rows
#print axioms OneWay161.exponents
#print axioms OneWay161.packet_union
#print axioms OneWay161.three_layers
#print axioms OneWay161.two_layers
#print axioms OneWay161.separated_centers
#print axioms OneWay161.copy_bound
