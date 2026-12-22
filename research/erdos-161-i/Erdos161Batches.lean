/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Finite checks for conditional sharpness
@Nerfvuoefvbuof with Codex

The conditional construction and asymptotics are written in Batches.md.
-/
import Erdos161Sparse

open Finset
namespace Batches161

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def triples (v : ℕ) := v * (v-1) * (v-2) / 6

/-- Outside the stated rectangle the potential gap is strictly
    greater than the upper bound on the gain. -/
def transition (D B M v u : ℕ) : Bool :=
  decide ((v ≤ B ∧ B-1 ≤ u) ∨
    8*(triples (min v B) + D*min u B + D*v) + v*(v-u-1)^2 <
    8*(M + D*min v B + triples (min u B) + triples v))

theorem first : ∀ (v : Fin 29) (i : Fin 28),
    transition 78 14 728 v.val (i.val+1) = true := by decide +kernel

theorem second : ∀ (v : Fin 21) (i : Fin 20),
    transition 39 10 270 v.val (i.val+1) = true := by decide +kernel

noncomputable def gain (v u r : ℝ) := r*(r-1)/2*(v-r-u)

theorem upper (v u r : ℝ) (hr : 1 ≤ r) :
    8*gain v u r ≤ r*(max (v-u-1) 0)^2 := by
  unfold gain
  rcases le_total 0 (v-u-1) with h | h
  · rw [max_eq_left h]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg (2*r-1-v+u))]
  · rw [max_eq_right h]
    have hp : 0 ≤ r*(r-1)/2 := by
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp (by linarith : v-r-u ≤ 0)]

theorem merge (v a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : 3*(a+b) ≤ 2*v) :
    gain v 0 a + gain v 0 b < gain v 0 (a+b) := by
  have h1 : 0 < a*b*(v-3*(a+b)/2+1) :=
    mul_pos (mul_pos ha hb) (by linarith)
  unfold gain
  linarith only [h1]

theorem cycle {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (w p : ι → ℝ) (M : ℝ)
    (h : ∀ i, w i ≤ M + p i - p (σ i)) :
    ∑ i, w i ≤ Fintype.card ι * M := by
  calc
    _ ≤ ∑ i, (M + p i - p (σ i)) := sum_le_sum fun i _ => h i
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp σ p,sum_const,card_univ,
        nsmul_eq_mul]
      ring

theorem vacancy {T b u : ℝ} (ht : 2000 ≤ T) (hb : T/2 ≤ b) (hu : u ≤ 1) :
    (T*b/7+u)/(b-13) < T/7+4-1/10 := by
  rw [div_lt_iff₀ (by linarith : 0 < b-13)]
  linarith

theorem constants : 3*(14:ℝ)^2 / (8/15) = 2205/2 ∧
    3*(14:ℝ)^2 / (2/3) = 882 := by norm_num

end Batches161

#print axioms Batches161.first
#print axioms Batches161.second
#print axioms Batches161.upper
#print axioms Batches161.merge
#print axioms Batches161.cycle
#print axioms Batches161.vacancy
#print axioms Batches161.constants
