import LocalBound
import TreeCost
import Experiment
import Leaf

/-!
# The proposed additive improvement, conditional on a local counting estimate

The missing assertion is 'localCliqueEstimate'. It concerns the one-coordinate
loss of surviving mass in the explicit experiment. Every result here that
requires it takes it as a hypothesis. No assertion of that hypothesis is made.
-/

open Finset Real Filter SimpleGraph
namespace Erdos77Bounds

/-- A usable bound on a leaf with a restricted number of available choices.
The fraction x is measured relative to the common degree cap. The fraction
y remains after deleting candidates touching other witness coordinates. -/
theorem leaf_with_deletions {b x y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : x ≤ 1) :
    x * g (b*y) ≤ g b + b * (x-y) / 4 := by
  have hx0 := hy.trans hyx
  have hxy := g_lipschitz (mul_nonneg hb hy) (mul_nonneg hb hx0)
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hyx hb))] at hxy
  have h := (le_abs_self _).trans hxy
  have h' := mul_le_mul_of_nonneg_left h hx0
  have h'' := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ b * (x-y) / 4 by have := sub_nonneg.mpr hyx; positivity)
  linarith [mul_g_le b hx0 hx]

theorem sparse_leaf {b x : ℝ} (hb : b ≤ 0.4) (hx : x ≤ 1/2) : x ≤ g b := by
  linarith [g_linear b]

theorem subcritical_degree :
    ∃ b : ℝ, 0 < b ∧ b < 0.4 ∧ mapRate b (g b) < 1 ∧
      ∀ᶠ k : ℕ in atTop,
        (((⌊ramseyTarget k⌋₊-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^(k.choose 2) < b := by
  obtain ⟨b, hb, hb', hr, hdeg⟩ := degree_slack
  refine ⟨b, hb, hb', lt_of_le_of_lt ?_ hr, hdeg⟩
  unfold mapRate
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right (g_quartic hb.le) _) (by norm_num)) hb.le

/-- The precise finite experiment at order n. The optional predicates aux
can exclude exceptional configurations such as short dangerous cycles. -/
def cliqueStep (n k : ℕ) (b : ℝ) : Prop :=
  ∃ (p : ℝ) (h H : ℕ) (aux : Finset (Pair n) → Draw (Pair n) → Prop),
    0 < p ∧ p < 1 ∧ 1 ≤ h ∧ h ≤ H ∧ H ≤ k.choose 2 ∧ (∀ y, aux ∅ y) ∧
      localEstimate (k.choose 2 : ℝ) b (g b) H
        (survivalMass ((univ : Finset (Fin n)).powersetCard k) pairsIn h p aux)

/-- The remaining combinatorial probability estimate. -/
def localCliqueEstimate : Prop :=
  ∀ b : ℝ, 0 < b → b < 0.4 → mapRate b (g b) < 1 →
    ∀ᶠ k : ℕ in atTop,
      (((⌊ramseyTarget k⌋₊-2).choose (k-2) : ℕ) : ℝ) * 2 / 2^(k.choose 2) < b →
        cliqueStep ⌊ramseyTarget k⌋₊ k b

theorem finite_of_cliqueStep {n k : ℕ} {b : ℝ} (hk : 7 ≤ k)
    (hb : 0 ≤ b) (hr : mapRate b (g b) < 1) (hs : cliqueStep n k b) :
    n < diagonalRamsey k := by
  have hm : 20 ≤ k.choose 2 :=
    (by decide : 20 ≤ Nat.choose 7 2).trans (Nat.choose_le_choose 2 hk)
  obtain ⟨p,h,H,aux,hp,hp1,_,_,hH,ha,he⟩ := hs
  have hi : ∀ i ∈ (univ : Finset (Fin n)).powersetCard k, (pairsIn i).Nonempty := by
    intro i hi
    rw [← card_pos, pairsIn_card, (mem_powersetCard.mp hi).2, ← Nat.choose_two_right]
    omega
  have h₀ := survival_empty (h := h) hi hp hp1 ha
  have hQ := tree_survival (by exact_mod_cast hm : 20 ≤ (k.choose 2 : ℝ))
    hb (g_nonneg b) hr (by exact_mod_cast hH) h₀ he
  obtain ⟨c, hc⟩ := survival_colouring (hQ univ).1
  obtain ⟨C, hC, hCc⟩ := exists_graph_of_good c hc
  exact diagonalRamsey_gt_of_counterexample C hC hCc

/-- Conditional conclusion. Inspect the hypothesis with '#print localCliqueEstimate'. -/
theorem improvement_of_local_estimate (h : localCliqueEstimate) :
    ∀ᶠ k : ℕ in atTop, √2 / exp 1 * (√2)^k *
      ((k : ℝ) + log k / 2 + log (2 * π) / 2 - 2.967) < (diagonalRamsey k : ℝ) := by
  obtain ⟨b, hb, hb', hr, hd⟩ := subcritical_degree
  filter_upwards [eventually_ge_atTop 7, hd, h b hb hb' hr] with k hk hdeg hstep
  have hnat := finite_of_cliqueStep hk hb.le hr (hstep hdeg)
  exact (Nat.lt_floor_add_one (ramseyTarget k)).trans_le
    (by exact_mod_cast Nat.succ_le_of_lt hnat)

end Erdos77Bounds

#print Erdos77Bounds.localCliqueEstimate
#print axioms Erdos77Bounds.subcritical_degree
#print axioms Erdos77Bounds.finite_of_cliqueStep
#print axioms Erdos77Bounds.improvement_of_local_estimate
