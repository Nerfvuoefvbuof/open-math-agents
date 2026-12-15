import Events

/-!
# Numerical bounds for paths between planted variables

Two positions per hyperedge may be lost, one from planting and
one from the previous hyperedge of the path. A geometric sum pays
for all possible lengths without introducing a factor of H.
-/

namespace Erdos77Bounds
open Finset Real

variable {m n s H d c : ℕ} {δ p : ℝ}

theorem path_scale (hm : 2 ≤ m) (hn : n ≤ m*m) :
    exp (2/(m:ℝ)^2)^n ≤ 8 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h : (n:ℝ) ≤ (m:ℝ)^2 := by rw [pow_two]; exact_mod_cast hn
  rw [← exp_nat_mul]
  calc
    _ ≤ exp (1+1) := by
      apply exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    _ ≤ 8 := by
      rw [exp_add, ← pow_two]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2).trans (by norm_num)

theorem path_support_cost (hm : 2 ≤ m) (hs : s ≤ m) (hlo : s*(m-2) ≤ n)
    (hhi : n ≤ s*m) (heq : p = 10 * Real.log m / m) (hp : 0 ≤ p) (H : ℕ) :
    exp H * exp (2/(m:ℝ)^2)^n * 2^s * ((1+p)/2)^n ≤
      exp H * 8 * (8 * (m:ℝ)^10 / 2^m)^s := by
  have hz := path_scale hm (hhi.trans (Nat.mul_le_mul_right _ hs))
  have hq := q_size (by omega : 1 ≤ m) hhi heq hp
  have hpow : ((2:ℝ)^m)^s = 2^(s*(m-2)) * (2^2)^s := by
    rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm 2, ← Nat.mul_add,
      Nat.sub_add_cancel hm, Nat.mul_comm]
  have hq' := hq.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlo))
  calc
    _ ≤ exp H * 8 * 2^s * (((m:ℝ)^10)^s / 2^(s*(m-2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz (exp_pos _).le) (by positivity))
        hq' (by positivity) (by positivity)
    _ = _ := by
      rw [div_pow, hpow, mul_pow, show (8:ℝ) = 2*2^2 by norm_num, mul_pow]
      field_simp

theorem path_count_cost (hs : 2 ≤ s) (hd : (d:ℝ)/2^m ≤ 1)
    (hc : (c:ℝ) ≤ d*δ) (hδ : 0 ≤ δ) (H : ℕ) :
    (((m*d)^(s-1) * (m^2*c) : ℕ) : ℝ) * (exp H * 8 * (8 * (m:ℝ)^10 / 2^m)^s) ≤
      exp H * 8 * m * δ * (8 * (m:ℝ)^11)^s := by
  have hcut : ((m:ℝ)*d)^(s-1) * ((m:ℝ)^2*c) ≤
      (m:ℝ) * δ * ((m:ℝ)*d)^s := by
    calc
      _ ≤ ((m:ℝ)*d)^(s-1) * ((m:ℝ)^2*(d*δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
      _ = _ := by
        rw [show ((m:ℝ)*d)^s = ((m:ℝ)*d)^(s-1) * ((m:ℝ)*d) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]]
        ring
  have hstep : ((m:ℝ)*d) * (8 * (m:ℝ)^10 / 2^m) ≤ 8 * (m:ℝ)^11 := by
    calc
      _ = ((d:ℝ) / 2^m) * (8 * (m:ℝ)^11) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hd
  push_cast
  apply (mul_le_mul_of_nonneg_right hcut (by positivity :
    0 ≤ exp H * 8 * (8 * (m:ℝ)^10 / 2^m)^s)).trans
  calc
    _ = exp H * 8 * m * δ * (((m:ℝ)*d) * (8 * (m:ℝ)^10 / 2^m))^s := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hstep _) (by positivity)

theorem path_sum_cost (hm : 2 ≤ m) (hδ : 0 ≤ δ) (H : ℕ) :
    (∑ s ∈ Icc 2 H, exp H * 8 * m * δ * (8 * (m:ℝ)^11)^s) ≤
      exp H * 9 * m * δ * (8 * (m:ℝ)^11)^H := by
  let b := 8 * (m:ℝ)^11
  have hb : 9 ≤ b := by
    have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold b
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 11]
  have hb' : 0 ≤ b := by linarith
  have hg (k : ℕ) : (∑ s ∈ range (k+1), 8 * b^s) ≤ 9 * b^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      linarith [mul_le_mul_of_nonneg_left hb (pow_nonneg hb' k)]
  have hg' : (∑ s ∈ Icc 2 H, 8 * b^s) ≤ 9 * b^H := by
    apply le_trans _ (hg H)
    exact sum_le_sum_of_subset_of_nonneg (fun _ hs =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hs).2)) (fun _ _ _ => by positivity)
  rw [← mul_sum] at hg'
  have h := mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ exp H * m * δ)
  rw [← mul_sum]
  calc
    _ = exp H * m * δ * (8 * ∑ s ∈ Icc 2 H, b^s) := by unfold b; ring
    _ ≤ exp H * m * δ * (9 * b^H) := h
    _ = _ := by unfold b; ring

end Erdos77Bounds

#print axioms Erdos77Bounds.path_support_cost
#print axioms Erdos77Bounds.path_count_cost
#print axioms Erdos77Bounds.path_sum_cost
