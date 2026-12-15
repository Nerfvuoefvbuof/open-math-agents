import Rare
import TreeNumeric

/-!
# Uniform margins for the cost of one tree placement

The pair budget already gives enough decay for the loss of candidate
leaves. The quadratic size bound absorbs the remaining exponential
factors uniformly in the size of the placement.
-/

namespace Erdos77Bounds

open Real Filter

private lemma normalized_codegree {m H d C : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hd : (d:ℝ) * 2 / 2^m < 1)
    (hc : (C:ℝ) ≤ d * δ) (hδ : 0 ≤ δ)
    (hbudget : rareBudget m H δ ≤ 1/(m:ℝ)^4) :
    (C:ℝ) * (m:ℝ)^4 ≤ (2:ℝ)^(m-1) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ 2^(m-1) := by
    have he : (2:ℝ)^m = 2^(m-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [div_lt_iff₀ (by positivity), he] at hd
    linarith
  have hx : (m:ℝ)^4 * δ ≤ 1 := by
    calc
      _ ≤ 12 * (m:ℝ)^20 * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        exact (pow_le_pow_right₀ hm1 (by decide : 4 ≤ 20)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
      _ ≤ rareBudget m H δ := by
        unfold rareBudget
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact le_add_of_nonneg_left (by positivity)
      _ ≤ 1/(m:ℝ)^4 := hbudget
      _ ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hm1)
  calc
    _ ≤ ((d:ℝ) * δ) * (m:ℝ)^4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (d:ℝ) * ((m:ℝ)^4 * δ) := by ring
    _ ≤ _ := (mul_le_of_le_one_right (by positivity) hx).trans hd'

private lemma cost_exp {m H : ℕ} (hH : 3 ≤ H) (hm : 10 * H^2 ≤ m) :
    Real.exp (1/10 + 2 * (H:ℝ) / m +
      (H:ℝ)*(1/(m:ℝ)^2 + 20/(m:ℝ)) + (H:ℝ)/m) ≤ 4 := by
  have hH' : (3:ℝ) ≤ H := by exact_mod_cast hH
  have hm' : 10 * (H:ℝ)^2 ≤ m := by exact_mod_cast hm
  have h30 : 30 * (H:ℝ) ≤ m := by nlinarith
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hratio : (H:ℝ) / m ≤ 1/30 := by
    rw [div_le_div_iff₀ hm0 (by norm_num)]
    linarith
  have hinv : 1/(m:ℝ)^2 ≤ 1/(m:ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) hm0
    nlinarith
  apply le_trans _ (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_three])
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 1/10 + 2 * (H:ℝ) / m + (H:ℝ)*(1/(m:ℝ) + 20/(m:ℝ)) + (H:ℝ)/m := by
      exact add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hinv _) (Nat.cast_nonneg H)) _) _
    _ = 1/10 + 24 * ((H:ℝ)/m) := by ring
    _ ≤ 1 := by linarith

/-- The order, tree cutoffs, codegree and multiplicative factors all
satisfy the required inequalities on one common tail. -/
theorem cost_cutoffs {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ k : ℕ in atTop,
      let n := ⌊ramseyTarget k⌋₊
      let m := k.choose 2
      let D := ⌈300 * Real.log (m:ℝ)⌉₊
      let h := ⌈5 * Real.log (m:ℝ) / (-Real.log r)⌉₊
      let H := 1 + D*h
      2 ≤ k ∧ 2 ≤ m ∧ 20 ≤ m ∧ 2 ≤ H ∧ H ≤ m ∧
      ((n-3).choose (k-3) : ℝ) * (m:ℝ)^4 ≤ (2:ℝ)^(m-1) ∧
      Real.exp (1/10 + 2 * (H:ℝ) / m +
        (H:ℝ)*(1/(m:ℝ)^2 + 20/(m:ℝ)) + (H:ℝ)/m) ≤ 4 := by
  have he : Real.exp (-0.967) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  filter_upwards [eventually_ge_atTop 24, degree_eventually he, budget_eventually hr hr',
    pairCount_tendsto.eventually (cutoffs hr hr'),
    pairCount_tendsto.eventually (tree_cutoffs hr hr')] with k hk hd hbudget hc ht
  let m := k.choose 2
  let D := ⌈300 * Real.log (m:ℝ)⌉₊
  let h := ⌈5 * Real.log (m:ℝ) / (-Real.log r)⌉₊
  let H := 1 + D*h
  have hm : 20 ≤ m :=
    (by decide : 20 ≤ Nat.choose 24 2).trans (Nat.choose_le_choose 2 hk)
  have hD : 0 < D := hc.2.2.1
  have hh : 2 ≤ h := ht.2.1
  have hH : 3 ≤ H := Nat.add_le_add_left (hh.trans (Nat.le_mul_of_pos_left h hD)) 1
  have hHm : H ≤ m := hc.2.2.2.2.1
  obtain ⟨hkn, hn, _⟩ := ramseyTarget_window hk
  exact ⟨by omega, (by decide : 2 ≤ 20).trans hm, hm, (by decide : 2 ≤ 3).trans hH,
    hHm, normalized_codegree ((by decide : 1 ≤ 20).trans hm) hd
      (cycle_codegree hk hkn hn) (by positivity) hbudget, cost_exp hH ht.1⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.cost_cutoffs
