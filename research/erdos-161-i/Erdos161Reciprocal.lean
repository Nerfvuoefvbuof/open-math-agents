/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Mutual incidence and row selection
@Nerfvuoefvbuof with Codex
-/
import Erdos161Diffuse

namespace Reciprocal161
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

/-- Cutting a row by its mean adjacency. -/
theorem row_cut {X : Type*} (S : Finset X)
    (μ v q u w : X → ℝ) (θ : ℝ)
    (hv : ∀ i ∈ S, 0 ≤ μ i ∧ 0 ≤ v i ∧ 0 ≤ q i ∧ 0 ≤ w i)
    (mean : (∑ i ∈ S, μ i * v i * w i) = ∑ i ∈ S, μ i * q i * w i)
    (hθ : ∀ i ∈ S, q i ≤ θ)
    (err : ℝ) (h : (∑ i ∈ S, μ i * v i * (u i - w i)) ≤ err) :
    (∑ i ∈ S, μ i * v i * u i) ≤ err + θ * ∑ i ∈ S, μ i * w i := by
  have hh : (∑ i ∈ S, μ i * q i * w i) ≤ θ * ∑ i ∈ S, μ i * w i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have z := mul_le_mul_of_nonneg_left (hθ i hi)
      (mul_nonneg (hv i hi).1 (hv i hi).2.2.2)
    linarith only [z]
  simp only [mul_sub, sum_sub_distrib] at h
  linarith

/-- The averaged row bound, avoiding an assumption on the individual rows. -/
theorem row_average {I J : Type*} (A : Finset I) (S : Finset J)
    (v : I → J → ℝ) (q w : J → ℝ)
    (h : ∀ j ∈ S, ∑ i ∈ A, v i j = (A.card : ℝ) * q j) :
    (∑ i ∈ A, ∑ j ∈ S, v i j * w j) = (A.card : ℝ) * ∑ j ∈ S, q j * w j := by
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul,h j hj,mul_assoc]

/-- Numerical form of the triangle-free independent set argument.
    The real parameter L is log base two of the degree cap.
    z is the number of subsets of the available neighbors. -/
theorem conditional {D L z j : ℝ} (hD : 0 < D) (hL : 0 ≤ L)
    (hz : 1 ≤ z) (hj : 0 ≤ j)
    (cases' : L ≤ 2*j ∨ L*(1+z) ≤ 8*D) :
    L/8 ≤ D*(1/(1+z)) + j*z/(2*(1+z)) := by
  have hp : 0 < 1+z := by linarith
  have h : L*(1+z) ≤ 8*D+4*j*z := by
    rcases cases' with h|h
    · nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ z by linarith)]
    · nlinarith
  field_simp
  linarith

theorem independent {D L n total : ℝ} (hd : 0 < D)
    (h : n*(L/8) ≤ D*total + D*total) : n*L/(16*D) ≤ total := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem release {C D t n Δ L : ℝ} (hc : 0 < C) (hd : 0 < D)
    (ht : 0 < t) (hn : C*t/4 ≤ n) (he : Δ = 128*D*C)
    (hl : 10000*D ≤ L) : t < n*L/(16*Δ) := by
  rw [he, lt_div_iff₀ (by positivity)]
  have hp : 0 < L := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_left hl (mul_pos hc ht).le, mul_pos hd (mul_pos hc ht)]

theorem heavy {C D t θ h : ℝ} (hc : 0 < C) (ht : 0 < t)
    (hθ : 0 < θ) (hh : 0 < h) (bound : 128*D*C ≤ θ*h) :
    4*D*C^2*t/(θ*h) ≤ C*t/32 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right bound (mul_pos hc ht).le]

theorem exceptions {C δ t : ℝ} (hc : 0 < C) (ht : 0 < t)
    (bound : 192*δ*C ≤ 1) :
    2*δ*C^2*t + 4*δ*C^2*t ≤ C*t/32 := by
  nlinarith only [mul_le_mul_of_nonneg_right bound (mul_pos hc ht).le]

theorem budget {C D t a b c e x : ℝ} (hc : 0 < C) (hd : 0 < D) (ht : 0 < t)
    (ha : a ≤ C*t/32) (hb : b ≤ C*t/32) (hx : x ≤ C*t/32)
    (he : e ≤ 8*D*C^2*t) (start : C*t/2 ≤ c) :
    C*t/4 ≤ c-a-b-x-2*e/(128*D*C) := by
  have h : 2*e/(128*D*C) ≤ C*t/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  nlinarith only [mul_pos hc ht,ha,hb,hx,h,start]

/-- The 26-test witness uses five tripled positions. -/
theorem core26 : 5*(3*(26-3)+1)+Nine161.H 11 = 515 ∧
    515 < Cover161.floorBlue 26 ∧ (3:ℕ)^5 = 243 := by decide

/-- Weighted local degrees of a vertex, summed over destination groups. -/
theorem group_square {I J : Type*} (A : Finset I) (U : I → Finset J)
    (f : J → ℝ) (H : ℝ) (h : ∀ i ∈ A, ((U i).card : ℝ) ≤ H) :
    (∑ i ∈ A, (∑ x ∈ U i, f x)^2) ≤ H * ∑ i ∈ A, ∑ x ∈ U i, (f x)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have cs := sum_mul_sq_le_sq_mul_sq (U i) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right (h i hi)
    (sum_nonneg fun _ _ => sq_nonneg _))

/-- A pair of choices with disjoint sets of marked destinations has
    the product survival probability, including the two extra coins. -/
theorem thin {I : Type*} (S T : Finset I) (p : ℝ) (L : ℕ)
    (h : Disjoint S T) (hs : S.card ≤ L) (ht : T.card ≤ L) :
    p^(S ∪ T).card * p^(L-S.card) * p^(L-T.card) = (p^L)^2 := by
  rw [card_union_of_disjoint h, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end Reciprocal161

#print axioms Reciprocal161.row_cut
#print axioms Reciprocal161.row_average
#print axioms Reciprocal161.conditional
#print axioms Reciprocal161.independent
#print axioms Reciprocal161.release
#print axioms Reciprocal161.heavy
#print axioms Reciprocal161.exceptions
#print axioms Reciprocal161.budget
#print axioms Reciprocal161.core26
#print axioms Reciprocal161.group_square
#print axioms Reciprocal161.thin
