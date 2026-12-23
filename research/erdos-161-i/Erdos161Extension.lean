/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Approximate one-way extensions
@Nerfvuoefvbuof with Codex
-/
import Erdos161OneWay

namespace Extension161
open Finset
open scoped Classical
set_option maxHeartbeats 6000000

/-- Repeated anchor roles. Internal triples in threes are red. -/
def repeatLoss (r z v : ℕ) : ℕ :=
  let m := z/r
  let h := z%r
  (r-h) * ((v-m) * m.choose 2) + h * ((v-(m+1)) * (m+1).choose 2)

def pairWeight (r z : ℕ) : ℕ :=
  let m := z/r
  let h := z%r
  z.choose 2 - ((r-h) * m.choose 2 + h * (m+1).choose 2)

def tripleWeight (r z : ℕ) : ℕ :=
  let m := z/r
  let h := z%r
  z.choose 3 - (repeatLoss r z z + (r-h) * m.choose 3 + h * (m+1).choose 3)

def fixedCost (r v u : ℕ) : ℕ :=
  let z := v-u
  repeatLoss r z v + u.choose 3 + (z-((z+r-1)/r))*u.choose 2

def threshold (v : ℕ) := if v = 22 then 440 else 512

/-- Denominators cleared in the strict average-weight test. -/
def test (r d b v u : ℕ) : Bool :=
  let z := v-u
  let denom := (r.choose 2)*(r.choose 3)
  decide ((v = 22 ∨ v = 23) ∧ 2 ≤ u ∧ u ≤ 5 ∧ 6 ≤ r ∧ r ≤ z ∧ z ≤ 3*r ∧
    fixedCost r v u * denom +
    b * tripleWeight r z * r.choose 2 +
    u * d * pairWeight r z * r.choose 3 < threshold v * denom)

def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (6, 0, 0, 22, 4),
  (7, 0, 3, 22, 3), (7, 1, 2, 22, 3), (7, 2, 1, 22, 2), (7, 4, 0, 23, 2),
  (8, 0, 9, 22, 3), (8, 1, 8, 22, 4), (8, 2, 6, 22, 3), (8, 4, 4, 22, 2),
  (9, 0, 19, 22, 4), (9, 1, 17, 22, 3), (9, 2, 15, 22, 3), (9, 4, 12, 22, 3),
  (10, 0, 31, 22, 4), (10, 1, 29, 22, 4), (10, 2, 27, 22, 3), (10, 4, 24, 22, 3),
  (11, 0, 47, 23, 4), (11, 1, 44, 22, 4), (11, 2, 42, 23, 4), (11, 4, 38, 22, 3),
  (12, 0, 67, 22, 4), (12, 1, 64, 22, 4), (12, 2, 61, 22, 4), (12, 4, 56, 22, 3),
  (13, 0, 93, 22, 4), (13, 1, 90, 22, 4), (13, 2, 87, 22, 4), (13, 4, 81, 22, 4),
  (14, 0, 126, 22, 5), (14, 1, 122, 22, 4), (14, 2, 119, 22, 4), (14, 4, 113, 22, 4),
  (15, 0, 167, 22, 5), (15, 1, 163, 22, 5), (15, 2, 159, 22, 4), (15, 4, 152, 22, 4),
  (16, 0, 218, 22, 5), (16, 1, 214, 22, 5), (16, 2, 209, 22, 5), (16, 4, 199, 22, 4),
  (17, 0, 272, 23, 5), (17, 1, 268, 22, 4), (17, 2, 264, 22, 4), (17, 4, 256, 22, 4),
  (18, 0, 333, 22, 4), (18, 1, 329, 22, 4), (18, 2, 325, 22, 4), (18, 4, 317, 22, 4),
  (19, 0, 399, 23, 4), (19, 1, 395, 23, 4), (19, 2, 391, 23, 4), (19, 4, 383, 23, 4),
  (20, 0, 453, 23, 3), (20, 1, 450, 23, 3), (20, 2, 447, 23, 3), (20, 4, 441, 23, 3),
  (21, 0, 491, 23, 2), (21, 1, 489, 23, 2), (21, 2, 487, 23, 2), (21, 4, 483, 23, 2)]

theorem profile_check :
    rows.length = 61 ∧
    rows.all (fun (r,d,b,v,u) => test r d b v u) = true := by decide +kernel

theorem good_assignment {I : Type*} (S : Finset I) (f : I → ℕ) (c k : ℕ)
    (small : S.card * c + ∑ i ∈ S, f i < S.card*k) :
    ∃ i ∈ S, c + f i < k := by
  by_contra! h
  have hs : ∑ _i ∈ S, k ≤ ∑ i ∈ S, (c + f i) := sum_le_sum h
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs
  omega

/-- Receivers may miss different pairs under one assignment. -/
theorem varying_receivers {I : Type*} (S : Finset I) (f : I → ℕ)
    (c k : ℕ) (hS : S.Nonempty)
    (h : ∀ i ∈ S, c + S.card * f i < k) :
    c + ∑ i ∈ S, f i < k := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image f hS
  have hn : ∑ j ∈ S, f j ≤ ∑ _j ∈ S, f i := sum_le_sum hm
  rw [sum_const,smul_eq_mul] at hn
  exact lt_of_le_of_lt (Nat.add_le_add_left hn c) (h i hi)

theorem six_triangle :
    6 * (19 * Nat.choose 3 2) + Nat.choose 4 3 + 18 * Nat.choose 4 2
       = 439 + 3 * 5 := by decide

theorem six_double :
    6 * (19 * Nat.choose 3 2) + Nat.choose 4 3 + 18 * Nat.choose 4 2
       = 430 + 3 * 8 := by decide

theorem seven_two :
    6 * (19 * Nat.choose 3 2 + Nat.choose 3 3) +
    18 * Nat.choose 4 2 + 1 + 2 * 3^3 = 439 + 6 * 4 * Nat.choose 3 2 := by decide

theorem copying_budget :
    3^7 < (3000 : ℕ) ∧ 4*3^6 < (3000 : ℕ) ∧
    23*10000 < (400000 : ℕ) ∧ 3000*3 < (10000 : ℕ) := by decide

theorem stopping_budget {p h t : ℕ}
    (hp : p ≤ t) (hh : h ≤ 4 * p) : p + h ≤ 5*t := by omega

theorem local_step {a b t : ℝ} (hp : 0 < t)
    (hb : b ≤ t * (a / (2*t))) : a / 2 ≤ a-b := by
  have he : t * (a / (2*t)) = a/2 := by field_simp
  linarith

def cap : ℕ → ℕ
  | 0 => 0
  | i+1 => cap i + i^2/3

theorem two_caps :
    cap 22 + 441 = Nat.choose 22 3 ∧ cap 23 + 511 = Nat.choose 23 3 ∧
    8*7*2 + 7*7 = (161:ℕ) := by decide +kernel

theorem cap_add (a b : ℕ) :
    cap a + b*(a^2/3) + cap b ≤ cap (a+b) := by
  induction b with
  | zero => simp [cap]
  | succ b ih =>
    change cap a + b.succ*(a^2/3) + (cap b + b^2/3) ≤
      cap (a+b) + (a+b)^2/3
    rw [Nat.succ_mul]
    have h : a^2 + b^2 ≤ (a+b)^2 := by nlinarith [Nat.zero_le (a*b)]
    omega

theorem thinning_exponents :
    2 * 70 + 20 = 161 - (1:ℕ) ∧ 3 * 70 + 1 = (211:ℕ) ∧
    2 * 71 < (211:ℕ) := by decide

end Extension161

#print axioms Extension161.profile_check
#print axioms Extension161.good_assignment
#print axioms Extension161.varying_receivers
#print axioms Extension161.six_triangle
#print axioms Extension161.six_double
#print axioms Extension161.seven_two
#print axioms Extension161.copying_budget
#print axioms Extension161.stopping_budget
#print axioms Extension161.local_step
#print axioms Extension161.two_caps
#print axioms Extension161.cap_add
#print axioms Extension161.thinning_exponents
