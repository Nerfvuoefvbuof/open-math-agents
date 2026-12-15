import LocalBits
import CycleCost

/-!
# The rare-event inequality at the proposed graph order

All three exceptional-event terms are bounded in the finite experiment
used by massInputs. The estimate holds simultaneously for every subset
and every variable to which the deletion induction applies.
-/

namespace Erdos77Bounds
open Finset Real Filter Classical

theorem rare_finite {k n h D H : ℕ} {p : ℝ} (hk : 24 ≤ k) (hkn : k ≤ n)
    (hn : (k:ℝ) * 2 ^ ((k:ℝ)/2) / 4 ≤ n)
    (hp : 0 < p) (hp1 : p < 1) (heq : p = 10 * log (k.choose 2) / k.choose 2)
    (hD : 300 * log (k.choose 2) ≤ D) (hH : H ≤ k.choose 2)
    (hd : ((n-2).choose (k-2) : ℝ) / 2^(k.choose 2) ≤ 1)
    (hov : (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤ 1/(2:ℝ)^((k:ℝ)/8))
    (hbudget : rareBudget (k.choose 2) H (1 / 2^((k:ℝ)/8)) ≤ 1/(k.choose 2 : ℝ)^4) :
    rareEstimate ((univ : Finset (Fin n)).powersetCard k) pairsIn p h D H (k.choose 2) := by
  intro S ih v hv
  let I := (univ : Finset (Fin n)).powersetCard k
  let m := k.choose 2
  let L := survives I pairsIn h (guardOn I pairsIn D H) (S.erase v)
  let Q := guardedMass I pairsIn p h D H (S.erase v)
  have hm : 2 ≤ m := (by decide : 2 ≤ Nat.choose 24 2).trans (Nat.choose_le_choose 2 hk)
  have he : ∀ i ∈ I, (pairsIn i).card = m := by
    intro i hi
    rw [pairsIn_card, (mem_powersetCard.mp hi).2, ← Nat.choose_two_right]
  have B : BitBounds L p Q m D :=
    bit_bounds I pairsIn h D H m hp hp1 (by omega) heq hD hv ih
  have hdeg : ((fromVar I pairsIn v).card : ℝ) / 2^m ≤ 1 := by
    unfold fromVar I
    rw [pair_degree (by omega : 2 ≤ k)]
    exact hd
  have h1 := heavy_cost I pairsIn m D v hp hp1 B he hdeg
  have h2 := (double_cost I pairsIn m D v hp hp1 B he hm heq).trans
    (pair_numeric (by omega : 2 ≤ k) v hd hov B.pos)
  have h3 := cycle_cost I pairsIn v hp hp1 B hm heq hH he
    (fun x => (pair_degree (by omega : 2 ≤ k) x).le)
    (fun _ _ hne => pair_codegree_nat (by omega : 3 ≤ k) hne)
    hd (cycle_codegree hk hkn hn) (by positivity)
  let A := fun y => L y ∧ ¬ guardOn I pairsIn D H S y
  let U := fun y => L y ∧ heavyAt I pairsIn D v y
  let W := fun y => L y ∧ doubleAt I pairsIn v y
  let Z := fun y => L y ∧ cycleAt I pairsIn m H v y
  have hcov (y) (hy : A y) : U y ∨ (W y ∨ Z y) := by
    rcases rare_cases I pairsIn m D H S v he y hy.1.1 hy.2 with ha | ha | ha
    · exact .inl ⟨hy.1,ha⟩
    · exact .inr (.inl ⟨hy.1,ha⟩)
    · exact .inr (.inr ⟨hy.1,ha⟩)
  have hc := (event_split hp hp1 hcov).trans (add_le_add h1
    ((event_split hp hp1 (A := fun y => W y ∨ Z y) (B := W) (C := Z)
      (fun _ hx => hx)).trans (add_le_add h2 h3)))
  have hA : (∑ y, exceptionalLoss I pairsIn h p (guardOn I pairsIn D H) S v y) =
      eventMass p A := by
    apply sum_congr rfl
    intro y _
    unfold exceptionalLoss A L
    split_ifs <;> rfl
  rw [hA]
  apply le_trans hc
  apply le_trans _ (mul_le_mul_of_nonneg_right hbudget B.pos)
  unfold rareBudget m
  rw [add_mul, add_mul, add_assoc]

theorem rare_verified {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ k : ℕ in atTop,
      let n := ⌊ramseyTarget k⌋₊
      let m := k.choose 2
      let p := 10 * log (m:ℝ) / m
      let D := ⌈300 * log (m:ℝ)⌉₊
      let h := ⌈5 * log (m:ℝ) / (-log r)⌉₊
      rareEstimate ((univ : Finset (Fin n)).powersetCard k) pairsIn p h D (1+D*h) m := by
  have ha : exp (-0.967) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  filter_upwards [eventually_ge_atTop 24, degree_eventually ha, eventually_target_overlap,
    pairCount_tendsto.eventually (cutoffs hr hr'), budget_eventually hr hr'] with k hk hd hov hc hbud
  obtain ⟨hp,hp1,_,_,hH,_⟩ := hc
  obtain ⟨hkn,hn,_⟩ := ramseyTarget_window hk
  apply rare_finite hk hkn hn hp hp1 rfl (Nat.le_ceil _) hH _ hov hbud
  rw [div_lt_iff₀ (by positivity)] at hd
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) ((⌊ramseyTarget k⌋₊-2).choose (k-2))]

end Erdos77Bounds

#print axioms Erdos77Bounds.rare_verified
