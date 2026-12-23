/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Sparse receivers with dense sets in every red link
@Nerfvuoefvbuof with Codex
-/
import Erdos161ThinLinks

namespace Concentration161
open Finset
open scoped Classical
set_option maxHeartbeats 3000000

def T (r : ℕ) : ℕ :=
  [0,0,0,0,1,3,6,12,20,30,44,61,82,107,137,172,212,258,310,369,435,508,589,678][r]?.getD 0

theorem deletion {r b prev : ℕ} (h : r*prev ≤ (r-3)*b)
    (hr : 4 ≤ r) : (r*prev+(r-4))/(r-3) ≤ b := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r-3), Nat.succ_mul, Nat.mul_comm b]
  omega

theorem rounding : ∀ i : Fin 19, let r := 5+i.val
    r = 7 ∨ r = 10 ∨ T r = (r*T (r-1)+(r-4))/(r-3) := by decide +kernel

theorem seven_degrees {n3 n4 n5 : ℕ}
    (ct : n3+n4+n5 = 7) (total : 3*n3+4*n4+5*n5 = 33) :
    (n3 = 1 ∧ n4 = 0 ∧ n5 = 6) ∨ (n3 = 0 ∧ n4 = 2 ∧ n5 = 5) := by omega

theorem low_low {pair lowTriples highTriples : ℕ}
    (pairCount : 5 + pair = 2*4)
    (lowCount : pair + lowTriples = 4)
    (allCount : highTriples + 2*lowTriples + pair = 11) :
    pair = 3 ∧ lowTriples = 1 ∧ highTriples = 6 ∧
    highTriples + 3*lowTriples < Nat.choose 5 3 := by
  have : Nat.choose 5 3 = 10 := by decide
  omega

theorem ten_gap {d p : ℕ} (total : d + 9*13 = 3*43)
    (regular : d = 10+p) (incidence : 9*p = 2*d) : False := by omega

theorem hash_gap {r L : ℕ} (hr : r ≤ 23) (h : r < L) :
    100*r + 76 ≤ 99*L := by omega

theorem pair_blocks {I : Type*} (S : Finset I) (size : I → ℕ)
    (k : ℕ) (h : ∀ i ∈ S, size i ≤ k) :
    2 * (∑ i ∈ S, (size i).choose 2) ≤ k * ∑ i ∈ S, (size i - 1) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have e : 2 * (size i).choose 2 ≤ size i * (size i-1) := by
    rw [Nat.choose_two_right]
    omega
  exact e.trans (Nat.mul_le_mul_right _ (h i hi))

theorem one_role {r j total rest : ℕ}
    (ha : total ≤ r) (hb : rest+j ≤ total) :
    rest*(j+1) ≤ (r-j)*(j+1) ∧
    rest*(rest+1) ≤ (r-j)*(r-j+1) := by
  have hh : rest ≤ r-j := by omega
  constructor
  · exact Nat.mul_le_mul_right _ hh
  · exact Nat.mul_le_mul hh (Nat.add_le_add_right hh 1)

theorem base_attached {k b d : ℕ}
    (ha : T k ≤ b) (hb : T (k+1) ≤ b+d)
    (hc : k.choose 3 ≤ b+(k-2)*d) :
    max (T k) (max (T (k+1)-d) (k.choose 3-(k-2)*d)) ≤ b := by omega

theorem mixed_loss {r k pairs l : ℕ}
    (h1 : 2*l ≤ k*r) (h2 : l ≤ k*pairs) :
    l ≤ min (k*r/2) (k*pairs) := by omega

theorem receiver_bound {I V : Type*} (S : Finset I) (N : I → Finset V)
    (b : ℕ) (hs : S.card ≤ 210) (hd : ∀ x ∈ S, (N x).card ≤ b) :
    (S.biUnion N).card ≤ 210*b := by
  apply card_biUnion_le.trans
  have h : ∑ x ∈ S, (N x).card ≤ ∑ _x ∈ S, b := sum_le_sum hd
  rw [sum_const, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right b hs)

theorem triple_roles {s t blue : ℕ} (hs : s ≤ 3)
    (h : blue ≤ s*t) : blue < 3*t+1 := by
  have := Nat.mul_le_mul_right t hs
  omega

end Concentration161

#print axioms Concentration161.deletion
#print axioms Concentration161.rounding
#print axioms Concentration161.seven_degrees
#print axioms Concentration161.low_low
#print axioms Concentration161.ten_gap
#print axioms Concentration161.hash_gap
#print axioms Concentration161.pair_blocks
#print axioms Concentration161.one_role
#print axioms Concentration161.base_attached
#print axioms Concentration161.mixed_loss
#print axioms Concentration161.receiver_bound
#print axioms Concentration161.triple_roles
