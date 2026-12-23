/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Crossing edges between rows
@Nerfvuoefvbuof with Codex
-/
import Erdos161Reciprocal

namespace Crossing161
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

/-- Cauchy for a signed row approximation error. -/
theorem row_error {I : Type*} (S : Finset I) (u v w : I → ℝ)
    {E W : ℝ} (he : 0 ≤ E) (hw : 0 ≤ W)
    (hu : ∑ i ∈ S, (u i - v i)^2 ≤ E^2)
    (hz : ∑ i ∈ S, (w i)^2 ≤ W^2) :
    ∑ i ∈ S, u i * w i ≤ (∑ i ∈ S, v i * w i) + E*W := by
  have cs := sum_mul_sq_le_sq_mul_sq S (fun i => u i - v i) w
  have h := cs.trans (mul_le_mul hu hz (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [sub_mul, sum_sub_distrib] at h
  nlinarith only [h, mul_nonneg he hw]

/-- Adjacency applied twice gives the square of the one-step norm. -/
theorem gram {I : Type*} (S : Finset I) (G : I → I → ℝ) (w : I → ℝ)
    (hs : ∀ i j, G i j = G j i) :
    (∑ i ∈ S, (∑ j ∈ S, G i j * w j)^2) =
    ∑ i ∈ S, w i * ∑ j ∈ S, (∑ k ∈ S, G i k * G k j) * w j := by
  calc
    _ = ∑ k ∈ S, ∑ i ∈ S, w i * G i k * ∑ j ∈ S, G k j * w j := by
      apply sum_congr rfl
      intro k hk
      rw [← sum_mul, sq]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [hs k i, mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      simp only [mul_assoc, ← mul_sum]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      simp only [sum_mul,mul_assoc]

/-- Averaging a profile constant on each row replaces the weights by
    their row means. The equality hypothesis is per row. -/
theorem means {I R : Type*} (T : Finset R) (U : R → Finset I)
    (w f : I → ℝ) (a : R → ℝ) {L : ℝ}
    (hw : ∀ i ∈ T, ∑ x ∈ U i, w x ≤ L * (U i).card)
    (ha : ∀ i ∈ T, 0 ≤ a i ∧ ((U i).card : ℝ) * a i = ∑ x ∈ U i, f x) :
    (∑ i ∈ T, ∑ x ∈ U i, w x * a i) ≤ L * ∑ i ∈ T, ∑ x ∈ U i, f x := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_mul, ← (ha i hi).2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i hi) (ha i hi).1

/-- Pointwise diffuse neighborhood bound. g = G w, b = G² w,
    a is the row average of b, E bounds the error in b. -/
theorem diffuse {I : Type*} (S : Finset I) (w g b a : I → ℝ)
    {E A R : ℝ} (he : 0 ≤ E) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hn : ∑ i ∈ S, (w i)^2 ≤ R) (hm : ∑ i ∈ S, w i ≤ A)
    (identity : (∑ i ∈ S, (g i)^2) = ∑ i ∈ S, w i * b i)
    (err : ∀ i ∈ S, b i ≤ a i + E)
    {B : ℝ} (averaged : ∑ i ∈ S, w i * a i ≤ B) :
    (∑ i ∈ S, w i * g i)^2 ≤ R * (B + A * E) := by
  have m : (∑ i ∈ S, (g i)^2) ≤ B + A * E := by
    rw [identity]
    calc
      _ ≤ ∑ i ∈ S, w i * (a i + E) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (err i hi) (hw i hi)
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul]
        exact add_le_add averaged (mul_le_mul_of_nonneg_right hm he)
  exact (sum_mul_sq_le_sq_mul_sq S w g).trans
    (mul_le_mul hn m (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans hn))

/-- Activating in round j after surviving all earlier rounds. -/
theorem telescope {q M n N : ℝ} (hn : 0 < n) (hm : 0 < M) (hN : 0 < N)
    (hq : q = 1/(M*n)) : q * (n/N) = 1/(M*N) := by
  rw [hq]
  field_simp

/-- Endpoint bounds for good pairs and triples in the selection. -/
theorem good_pair {H h N t D C : ℝ}
    (hh : 0 < h) (hH : 0 < H) (hn : 0 < N)
    (ht : 0 < t) (hd : 0 < D) (hc : 0 < C) :
    (2^10 * D*C^2*t*H^2/h^2) * (128*h*N/H)^2 * (2*(128/N)^2)
       ≤ 2^42 * D*C^2*t := by
  field_simp
  norm_num

theorem good_triangle {H h N t τ C : ℝ}
    (hh : 0 < h) (hH : 0 < H) (hn : 0 < N)
    (ht : 0 < t) (hd : 0 < τ) (hc : 0 < C) :
    (2^10 * τ*C^3*t*H^3/h^3) * (128*h*N/H)^3 * (2*(128/N)^3)
       ≤ 2^59 * τ*C^3*t := by
  field_simp
  norm_num

theorem flags {H h N t D C θ : ℝ}
    (hh : 0 < h) (hH : 0 < H) (hn : 0 < N) (hθ : 0 < θ)
    (ht : 0 < t) (hd : 0 < D) (hc : 0 < C) (bound : 2^40*D*C ≤ h*θ) :
    (2^8*D*C/(h*θ) * (C*t/h)*H) * (128*h*N/H) * (128/N) ≤ C*t/32 := by
  field_simp
  nlinarith only [bound,mul_pos hd hc]

/-- The residual crossing graph is made triangle-free with a degree cap. -/
theorem budget {C D t a b c e x y τ : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ D) (ht : 0 < t)
    (ha : a ≤ C*t/32) (hb : b ≤ 2^59*τ*C^3*t) (hx : x ≤ C*t/128)
    (hy : y ≤ C*t/128) (hτ : 2^100*τ*C^2 ≤ 1)
    (he : e ≤ 2^42*D*C^2*t) (start : 3*C*t/8 ≤ c) :
    C*t/4 ≤ c-a-b-x-2*(e+y)/(2^60*D*C) := by
  have c0 : 0 < C := by linarith
  have d0 : 0 < D := by linarith
  have z := mul_pos c0 ht
  have g : C*t ≤ D*C^2*t := by
    have u : 1 ≤ D*C := one_le_mul_of_one_le_of_one_le hd hc
    linarith only [mul_le_mul_of_nonneg_right u z.le]
  have h : 2*(e+y)/(2^60*D*C) ≤ C*t/32 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [he,hy,g,z]
  have k : b ≤ C*t/32 := by
    linarith only [hb, z, mul_le_mul_of_nonneg_right hτ z.le]
  linarith only [ha,hx,h,k,start,z]

theorem release {C D t n Δ L : ℝ} (hc : 0 < C) (hd : 0 < D)
    (ht : 0 < t) (hn : C*t/4 ≤ n) (he : Δ = 2^60*D*C)
    (hl : 2^80*D ≤ L) : 2*t < n*L/(16*Δ) := by
  rw [he, lt_div_iff₀ (by positivity)]
  have hp : 0 < L := by linarith
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_left hl (mul_pos hc ht).le, mul_pos hd (mul_pos hc ht)]

end Crossing161

#print axioms Crossing161.row_error
#print axioms Crossing161.gram
#print axioms Crossing161.means
#print axioms Crossing161.diffuse
#print axioms Crossing161.telescope
#print axioms Crossing161.good_pair
#print axioms Crossing161.good_triangle
#print axioms Crossing161.flags
#print axioms Crossing161.budget
#print axioms Crossing161.release
