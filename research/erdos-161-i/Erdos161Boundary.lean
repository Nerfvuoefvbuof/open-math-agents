/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Finite checks for the two neighboring sizes
@Nerfvuoefvbuof with Codex

The conditional construction and asymptotics are written in Boundary.md.
-/
import Erdos161Capacity

open Finset
namespace Boundary161

abbrev V := Fin 14

def adjacent (i j : V) : Bool :=
  decide ((i.val+1)%14 = j.val ∨ (j.val+1)%14 = i.val)

def step (i j k : V) : Bool :=
  decide ((i.val+2)%14 = j.val ∧ (i.val+4)%14 = k.val)

def edge (i j k : V) : Bool :=
  adjacent i j || adjacent j k || adjacent k i ||
  step i j k || step i k j || step j k i || step j i k || step k i j || step k j i

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem turn : ∀ i j k : V, edge i j k = edge j k i := by decide +kernel

theorem swap : ∀ i j k : V, edge i j k = edge j i k := by decide +kernel

def count (i j : V) :=
  (univ.filter fun k : V => i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ edge i j k = true).card

theorem pair : ∀ i j : V, i ≠ j → 2 ≤ count i j := by decide +kernel

/-- Each edge at i contributes twice. -/
theorem degree : ∀ i : V, ∑ j : V, count i j = 2*36 := by decide +kernel

theorem residue (r : ℕ) : 2^(78*(2*r+1)) % 30 = 4 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 78*(2*(r+1)+1) = 78*(2*r+1)+156 by omega,pow_add,Nat.mul_mod,ih]
    decide

theorem sizes {K : ℕ} (h : K % 30 = 4) :
    210 ∣ 7*(K-4) ∧ 70 ∣ 7*(K+6) ∧ 7*(K-4)+70 = 7*(K+6) := by omega

/-- The probability gain for a layer-0 vacancy is strictly below K.
    Here u bounds the additional contribution of the second layer to N/n. -/
theorem vacancy {T K u : ℝ} (ht : 372 ≤ T) (hk : K = T/7+4) (hu : u ≤ 1) :
    (T*(T/2)/7+u)/(T/2-13) < K := by
  rw [div_lt_iff₀ (by linarith : 0 < T/2-13),hk]
  linarith

/-- Cancellation of the terms of order sT in the first-price comparison. -/
theorem margin (T s w : ℝ) :
    (78*s+w)*(T-13*T/15) + 12*s*(13*T/15) + (6*s+w)*(13*T/15) - 26*s*T
      - (13*T/15+13*T)/14*w = T*w/105 := by ring

end Boundary161

#print axioms Boundary161.turn
#print axioms Boundary161.swap
#print axioms Boundary161.pair
#print axioms Boundary161.degree
#print axioms Boundary161.residue
#print axioms Boundary161.sizes
#print axioms Boundary161.vacancy
#print axioms Boundary161.margin
