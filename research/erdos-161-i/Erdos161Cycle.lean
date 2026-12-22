/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | The integer score on an exact cycle
@Nerfvuoefvbuof with Codex
-/
import Erdos161Nine

namespace Cycle161

open Nine161
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem small : ∀ i : Fin 14,
    78*i.val+66*(10-i.val) ≤ 728+H i.val := by decide +kernel

theorem intermediate : (1456:ℕ)+H 11+11*30-78*11 = 1093 ∧
    1456+H 13+13*30-78*13 = 1118 := by decide

/-- The first-price bound on 28 points implies a strictly profitable
    deletion beyond 28 by the average internal blue degree. -/
theorem larger {v : ℕ} (hv : 28 < v) : 9*78 < (v-1)*(v-2) := by
  have hh := Nat.mul_le_mul (show 28 ≤ v-1 by omega) (show 27 ≤ v-2 by omega)
  omega

/-- Count red triples with a covering graph.
    A triple with j marked edges returns at least two thirds of
    binom(j,2) in overcount for j ≥ 1. -/
theorem triangle : ∀ i : Fin 3, 3 + 2*C (i.val+1) ≤ 3*(i.val+1) := by
  decide +kernel

theorem wedge_bound {v h e w H0 : ℝ} (hv : 0 < v)
    (h1 : 3*(H0-h)+2*w ≤ 3*(v-2)*e)
    (h2 : e*(2*e-v) ≤ v*w) :
    3*v*H0+4*e^2 ≤ 3*v*h + (3*v*(v-2)+2*v)*e := by
  linarith only [mul_le_mul_of_nonneg_left h1 hv.le, h2]

/-- u is capped at thirteen. This checks strict loss for an oversized
    group followed by a nonempty group if the combined size is at least 28. -/
def strictPair (v u e : ℕ) : Bool :=
  let blue := (3*v*H v+4*e^2) - ((3*v*(v-2)+2*v)*e)
  decide (v+u < 28 ∨ 3*v*(78*(v+u)) < 3*v*(1456+H u+u*e)+blue)

theorem strict : ∀ v : Fin 14, ∀ u : Fin 13, ∀ e : Fin 79,
    strictPair (v.val+15) (u.val+1) e.val = true := by decide +kernel

/-- Sum of the potential inequalities around a permutation. -/
theorem cycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (S P : ι → ℝ) (h : ∀ i, S i ≤ 728 + P i - P (σ i)) :
    ∑ i, S i ≤ Fintype.card ι * (728:ℝ) :=
  Batches161.cycle σ S P 728 h

/-- Enough 13-slot groups remain to pay for all oversized tests. -/
theorem capacity {q j : ℕ} (hj : 16*j ≤ q) :
    28*j+13*(q-j) ≤ 14*q := by omega

theorem losses {b : ℕ} : 2*(728*b) < 2000*b+1 := by omega

/-- The one-part test for every successor load implies the potential
    inequality for loads up to 28 once the red triples are covered. -/
def f (v : ℕ) : ℤ := 78*(v:ℤ)-H v
def P (v : ℕ) : ℤ := f (min v 13)

theorem local_to_potential {v u h e : ℕ}
    (hsize : e ≤ C v)
    (cover : H v ≤ h + (v-2)*e)
    (test : ∀ i : Fin 14, (78:ℤ)*v-(h:ℤ) ≤
        1456 - f i.val + (i.val:ℤ)*e) :
    (78:ℤ)*v-h-(u:ℤ)*e ≤ 728 + P v - P u := by
  let i : Fin 14 := ⟨min u 13, by omega⟩
  have hi : i.val ≤ u := by simp [i]
  have h1 : P u = f i.val := rfl
  rw [h1]
  by_cases hv : 13 ≤ v
  · have hv' : P v = 728 := by
      unfold P
      rw [min_eq_right hv]
      decide
    have h2 := Nat.mul_le_mul_right e hi
    have ht := test i
    rw [hv']
    omega
  · have hv' : P v = (78:ℤ)*v - H v := by
      unfold P f
      rw [min_eq_left (by omega : v ≤ 13)]
    have h66 : e ≤ 66 := hsize.trans (by
      unfold C
      have hx := Nat.mul_le_mul (by omega : v ≤ 12) (by omega : v-1 ≤ 11)
      omega)
    have h2 := Nat.mul_le_mul_right e (show v-2 ≤ u + (10-i.val) by omega)
    rw [add_mul] at h2
    have h3 := Nat.mul_le_mul_left (10-i.val) h66
    rw [mul_comm (10-i.val) 66] at h3
    have ht := small i
    rw [hv']
    unfold f
    omega

theorem eight : 4*3+4*2 = (20:ℕ) ∧
    4*(3*17+1)+4*18 < (296:ℕ) ∧ 8*2^4*3^4 = (10368:ℕ) := by decide

end Cycle161

#print axioms Cycle161.small
#print axioms Cycle161.intermediate
#print axioms Cycle161.larger
#print axioms Cycle161.triangle
#print axioms Cycle161.wedge_bound
#print axioms Cycle161.strict
#print axioms Cycle161.cycle
#print axioms Cycle161.capacity
#print axioms Cycle161.losses
#print axioms Cycle161.local_to_potential
#print axioms Cycle161.eight
