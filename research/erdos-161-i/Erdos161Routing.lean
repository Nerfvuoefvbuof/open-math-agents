/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Three orders, routing, and high red completion counts
@Nerfvuoefvbuof with Codex
-/
import Erdos161Cover

namespace Routing161
open Nine161 Cover161 Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The second moment bound for duplicating a role in a uniform experiment. -/
theorem doubling {ι : Type*} (S : Finset ι) (p : ℝ) (x : ι → ℝ)
    (h : ∑ i ∈ S, x i = S.card * p) :
    (S.card : ℝ)*p^2 ≤ ∑ i ∈ S, (x i)^2 := by
  have h' := sum_nonneg (s := S) (fun i _ => sq_nonneg (x i - p))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, nsmul_eq_mul] at h'
  rw [h] at h'
  linarith

def row (v : ℕ) : Bool :=
  let y := 26-v
  let d := 24*y
  decide (y ≤ v ∧ y ≤ 11 ∧ floorBlue v > 0 ∧
    d*H v+(floorBlue v-1)*(H 26-d) < 572*H v)

theorem collapse : ∀ i : Fin 10, row (i.val+15) = true := by decide +kernel

theorem average28 : 28*650 = 25*728 ∧ floorBlue 28 = 728 := by decide

theorem margins : 2^11*2 = 4096 ∧ (24:ℕ)*4096 < 200000 ∧
    H 26 = 2600 ∧ H 27 = 2925 ∧ C 27 = 351 ∧
    5*(3*(27-3)+1)+H 12 = 585 ∧ (585:ℕ) < 650 ∧
    3^5 = (243:ℕ) ∧ (17:ℕ)*243 < 5000 := by decide

/-- a remaining red steps, b remaining blue steps. -/
def cap : ℕ → ℕ → ℕ
  | 0, _ => 11
  | _+1, 0 => 0
  | a+1, b+1 => 1 + cap a (b+1) + cap (a+1) b

theorem cap_bound (a b : ℕ) : cap a b + 1 ≤ 12 * Nat.choose (a+b) a := by
  induction a generalizing b with
  | zero => simp [cap]
  | succ a ha =>
    induction b with
    | zero => simp [cap]
    | succ b hb =>
      have h := ha (b+1)
      rw [cap, show a + 1 + (b+1) = (a+b+1)+1 by omega, Nat.choose_succ_succ]
      rw [show a+1+b = a+b+1 by omega] at hb
      rw [show a+(b+1) = a+b+1 by omega] at h
      rw [Nat.succ_eq_add_one a]
      omega

theorem route {t b : ℕ} (ht : 0 < t) (hb : b ≤ t) :
    (1:ℝ)/2 ≤ (1-1/(2*(t:ℝ)))^b := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have one : (1:ℝ) ≤ t := by exact_mod_cast ht
  let x := 1/(2*(t:ℝ))
  have h1 : (0:ℝ) ≤ 1-x := sub_nonneg.mpr (by
    unfold x
    exact (div_le_iff₀ (by positivity)).mpr (by linarith))
  have bern : ∀ j : ℕ, 1 - (j:ℝ)*x ≤ (1-x)^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have h2 := mul_le_mul_of_nonneg_right ih h1
      have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg x)
      linarith only [hp,h2]
  refine le_trans ?_ (bern b)
  have hh : (b:ℝ) ≤ t := by exact_mod_cast hb
  unfold x
  field_simp
  linarith

/-- Pay for one removed vertex and the conditional losses. -/
theorem reserve {d k n m : ℕ} (hd : 2 ≤ d)
    (hn : d^(k+1) ≤ n) (hm : n-1 ≤ d*m) :
    d^k ≤ m := by
  by_contra! h
  have h' := Nat.mul_le_mul_left d (show m+1 ≤ d^k by omega)
  rw [mul_add, mul_one] at h'
  rw [pow_succ, mul_comm] at hn
  omega

theorem packed : H 26 = 2600 ∧ 2*H 13 = 572 ∧ 4*4*5 = (80:ℕ) ∧
    C 13 = 78 ∧ 3*80 = (240:ℕ) ∧ (13:ℕ)*78*20 < 80*14*19 := by decide

theorem unpacked {r n : ℕ} (hr : 1 ≤ r)
    (h : 80*14*(r-1) ≤ 78*n) :
    20*13*r ≤ 19*n + 260 := by omega

theorem tag {t : ℕ} (ht : 12 ≤ t) :
    t/3 + (t-1)/2 < t ∧ (t-1) * t < t*t := by
  refine ⟨by omega, Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩

end Routing161

#print axioms Routing161.doubling
#print axioms Routing161.collapse
#print axioms Routing161.average28
#print axioms Routing161.margins
#print axioms Routing161.cap_bound
#print axioms Routing161.route
#print axioms Routing161.reserve
#print axioms Routing161.packed
#print axioms Routing161.unpacked
#print axioms Routing161.tag


