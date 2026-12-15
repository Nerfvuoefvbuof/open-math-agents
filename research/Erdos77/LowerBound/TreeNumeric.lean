import Cutoff
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Probability factors for the blocks of a tree

The block sizes are m minus the numbers of children. The total number
of children is s-1. This controls the product of reciprocal block sizes.
For a terminal trace the root block contains only non-free variables.
-/

namespace Erdos77Bounds

open Real Finset Filter
open scoped Topology

variable {m H s : ℕ}

private lemma tree_size_le (hH : 1 ≤ H) (hm : 10*H^2 ≤ m) : 2*H ≤ m := by
  nlinarith

private lemma reciprocal_block {a : ℕ} (hm : 0 < m) (ha : 2*a ≤ m) :
    (1 : ℝ) / ((m-a : ℕ) : ℝ) ≤ Real.exp (2 * a / (m:ℝ)) / m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha' : 2 * (a:ℝ) ≤ m := by exact_mod_cast ha
  have hma : 0 < (m:ℝ) - a := by linarith
  have h : (m:ℝ) / ((m:ℝ)-a) ≤ Real.exp (2 * a / (m:ℝ)) := by
    calc
      _ = (a:ℝ) / ((m:ℝ)-a) + 1 := by field_simp; ring
      _ ≤ 2 * a / (m:ℝ) + 1 := by
        apply add_le_add_left _ _
        rw [div_le_div_iff₀ hma hm']
        nlinarith [mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℝ) a)]
      _ ≤ _ := Real.add_one_le_exp _
  rw [Nat.cast_sub (by omega : a ≤ m), div_le_div_iff₀ hma hm', one_mul]
  exact (div_le_iff₀ hma).mp h

/-- Multiply the costs of the prescribed minima of the non-root blocks. -/
theorem tree_weight_product (hs : 1 ≤ s) (hsH : s ≤ H) (hm : 10*H^2 ≤ m)
    (root : Fin s) (a : Fin s → ℕ) (ha : ∀ x, a x ≤ H)
    (hsum : ∑ x, a x = s-1) :
    (∏ x ∈ univ.erase root, (1 : ℝ) / ((m-a x : ℕ) : ℝ)) ≤
      Real.exp (2 * (H:ℝ) / m) / (m:ℝ)^(s-1) := by
  have hsize := tree_size_le (hs.trans hsH) hm
  have hm0 : 0 < m := by omega
  have hsum' : (∑ x ∈ univ.erase root, (a x : ℝ)) ≤ H := by
    calc
      _ ≤ ∑ x, (a x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
      _ ≤ _ := by
        rw [← Nat.cast_sum, hsum]
        exact_mod_cast (show s-1 ≤ H by omega)
  calc
    _ ≤ ∏ x ∈ univ.erase root, Real.exp (2 * (a x : ℝ) / m) / m := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro x _
      exact reciprocal_block hm0 ((Nat.mul_le_mul_left 2 (ha x)).trans hsize)
    _ ≤ _ := by
      rw [prod_div_distrib, ← Real.exp_sum, prod_const, card_erase_of_mem (mem_univ root),
        card_univ, Fintype.card_fin, ← Finset.sum_div, ← mul_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum' (by norm_num)) (by positivity)

/-- The terminal root block incurs the additional m⁻⁵ factor. -/
theorem tree_root_penalty {a : ℕ} {p : ℝ} (hH : 1 ≤ H) (hm : 10*H^2 ≤ m)
    (ha : a ≤ H) (heq : p = 10 * Real.log (m:ℝ) / m) (hp : p ≤ 1) :
    (1-p)^(m-a) ≤ (1 : ℝ) / (m:ℝ)^5 := by
  have hsize := tree_size_le hH hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : 0 < (m:ℝ) := by linarith
  have hroot : (m:ℝ) ≤ 2 * ((m-a : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 2*(m-a) by omega)
  have hlog := Real.log_nonneg hm1
  calc
    _ ≤ Real.exp (-p) ^ (m-a) := pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (((m-a : ℕ) : ℝ) * (-p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log ((m:ℝ)^5)) := by
      apply Real.exp_le_exp.mpr
      rw [heq, Real.log_pow]
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hroot hlog]
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- Both rounded cutoffs fit the quadratic size restriction for every
fixed rate strictly between zero and one. -/
theorem tree_cutoffs {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ m : ℕ in atTop,
      let p := 10 * Real.log (m : ℝ) / m
      let D := ⌈300 * Real.log (m : ℝ)⌉₊
      let h := ⌈5 * Real.log (m : ℝ) / (-Real.log r)⌉₊
      let H := 1 + D*h
      10*H^2 ≤ m ∧ 2 ≤ h ∧ 0 < p ∧ p < 1/4 := by
  have hden : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr')
  let a : ℝ := 5 / (-Real.log r)
  let C : ℝ := 1 + 301 * (a+1)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < C := by unfold C; positivity
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => Real.log (m : ℝ)^4 / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (-Real.log r)),
    hlim.eventually (gt_mem_nhds (by positivity : 0 < 1/(10*C^2)))] with m hm hl hrm hs
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hl' : 0 < Real.log (m : ℝ) := lt_of_lt_of_le zero_lt_one hl
  have hb : 10*C^2 * Real.log (m : ℝ)^4 < m := by
    have h := (div_lt_div_iff₀ hm' (by positivity : 0 < 10*C^2)).mp hs
    linarith
  dsimp only
  refine ⟨?_, ?_, by positivity, ?_⟩
  · have hD : (⌈300 * Real.log (m : ℝ)⌉₊ : ℝ) ≤ 301 * Real.log (m : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 300 * Real.log (m : ℝ))]
    have hh : (⌈5 * Real.log (m : ℝ) / (-Real.log r)⌉₊ : ℝ) ≤
        (a+1) * Real.log (m : ℝ) := by
      have h := Nat.ceil_lt_add_one (by positivity :
        0 ≤ 5 * Real.log (m : ℝ) / (-Real.log r))
      rw [mul_div_right_comm] at h ⊢
      unfold a
      linarith
    have hprod := mul_le_mul hD hh (Nat.cast_nonneg _) (by positivity)
    have hH := add_le_add (one_le_pow₀ hl (n := 2)) hprod
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    apply le_trans _ hb.le
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH 2)
      (by norm_num : (0:ℝ) ≤ 10)).trans
    unfold C
    exact le_of_eq (by ring)
  · apply (Nat.lt_ceil (n := 1)).mpr
    rw [Nat.cast_one, lt_div_iff₀ hden]
    linarith
  · rw [div_lt_div_iff₀ hm' (by norm_num : (0:ℝ) < 4)]
    have hc' : 40 ≤ 10*C^2 := by
      have : 2 ≤ C := by unfold C; linarith
      nlinarith
    have hpow : Real.log (m:ℝ) ≤ Real.log (m:ℝ)^4 :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ hl (by decide : 1 ≤ 4))
    linarith [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ Real.log (m:ℝ)^4)]

end Erdos77Bounds
