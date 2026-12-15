import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

open Filter SimpleGraph
open scoped Topology

namespace Erdos77Bounds

/-- A forcing result for cliques gives an upper bound for exactly the
    containment-based Ramsey number in formal-conjectures. -/
theorem of_forcing {n k : ℕ} (h : ∀ G : SimpleGraph (Fin n),
    ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S) :
    diagonalRamsey k ≤ n := by
  unfold diagonalRamsey classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro G
  obtain ⟨S, hS | hS⟩ := h G
  · exact Or.inl ((not_cliqueFree_iff_top_isContained k).mp fun hf => hf S hS)
  · exact Or.inr ((not_cliqueFree_iff_top_isContained k).mp fun hf => hf S hS)

/-- The floor bound and the root bound hold together on a full tail of the sequence. -/
theorem transfer {b : ℝ} (hb : 0 ≤ b)
    (h : ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → b ^ k < (n : ℝ) + 1 →
      ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S) :
    ∀ᶠ k : ℕ in atTop, diagonalRamsey k ≤ ⌊b ^ k⌋₊ ∧
      (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) ≤ b := by
  obtain ⟨K, hK⟩ := h
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk hk0
  have hf := of_forcing (hK k ⌊b ^ k⌋₊ hk (Nat.lt_floor_add_one _))
  have hpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn : (diagonalRamsey k : ℝ) ≤ b ^ k :=
    (Nat.cast_le.mpr hf).trans (Nat.floor_le (pow_nonneg hb _))
  refine ⟨hf, ?_⟩
  calc
    _ ≤ (b ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
    _ = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb, one_div, mul_inv_cancel₀ hpos.ne',
        Real.rpow_one]

/-- Any tail bound controls both the upper limit and every proposed solution. -/
theorem consequences {b : ℝ} (h : ∀ᶠ k : ℕ in atTop,
    (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) ≤ b) :
    limsup (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop ≤ b ∧
    ∀ L : ℝ, Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 L) →
      L ≤ b := by
  have hc : IsCoboundedUnder (· ≤ ·) atTop
      (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) :=
    isCoboundedUnder_le_of_le atTop (fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨limsup_le_of_le hc h, fun _ hL => le_of_tendsto hL h⟩

end Erdos77Bounds

