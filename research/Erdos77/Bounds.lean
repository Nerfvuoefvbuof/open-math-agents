import Refined
import Transfer

/-!
# Consequences for the Ramsey number in Erdős problem 77

These are upper bounds. No convergence assumption is used in obtaining them.
The only reference to a putative limit is in the last corollary.
-/

open Filter SimpleGraph Real DiagonalRamseyImpl DiagonalRamseyImpl.Cert
open scoped Topology

namespace Erdos77Bounds

/-- A simultaneous upper estimate with a constant independent of both clique orders. -/
theorem uniform_from_line {Γ : Set (ℝ × ℝ)} {a b : ℝ} (hc : ClosedFamily Γ)
    (hi : Improves Γ a b) :
    ∃ A : ℝ, 0 < A ∧ ∀ k l : ℕ,
      (classicalRamsey k l : ℝ) ≤ A * exp (a * k + b * l) + 1 := by
  obtain ⟨δ, hδ⟩ := (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ}
    (G : SimpleGraph (Fin n)), Fits Γ G C → Plane G (C - δ) a b from hi).exists
  obtain ⟨C, hfit, hnew⟩ := (hc.uniform.and hδ).exists
  refine ⟨exp (C - δ), exp_pos _, fun k l => ?_⟩
  let y := exp (a * k + b * l + (C - δ))
  let n := ⌊y⌋₊ + 1
  have hy : y < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one y
  have hR : classicalRamsey k l ≤ n := by
    unfold classicalRamsey graphRamsey
    apply Nat.sInf_le
    intro G
    rw [← not_cliqueFree_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
    by_contra! h
    have hk : Avoid G Finset.univ k := fun S _ => h.1 S
    have hl : Avoid Gᶜ Finset.univ l := fun S _ => h.2 S
    apply hy.not_ge
    simpa [y] using hnew G (hfit G) _ _ _ hk hl
  refine (Nat.cast_le.mpr hR).trans ?_
  rw [← exp_add, add_comm (C - δ)]
  change ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ y + 1
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (exp_pos _).le) _

/-- The two-color estimate at the final symmetric coefficients. -/
theorem uniform :
    ∃ A : ℝ, 0 < A ∧ ∀ k l : ℕ,
      (classicalRamsey k l : ℝ) ≤ A * exp (0.56758108 * k + 0.56758108 * l) + 1 := by
  have h := uniform_from_line extended_closed refined_line
  norm_num [val, scale] at h ⊢
  exact h

/-- Every base strictly larger than the certified exponential rate works. -/
theorem above_rate {b : ℝ} (h : exp 1.13516216 < b) :
    ∀ᶠ k : ℕ in atTop, diagonalRamsey k ≤ ⌊b ^ k⌋₊ ∧
      (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) ≤ b := by
  have hb := (exp_pos _).trans h
  apply transfer hb.le
  apply close_new extended_closed refined_line (val_nn _) hb
  have hlog := Real.log_lt_log (exp_pos _) h
  rw [Real.log_exp] at hlog
  norm_num [val, scale] at *
  exact hlog

/-- Real limsup of the exact sequence on the problem page. -/
theorem upper_limit :
    limsup (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop ≤
      exp 1.13516216 := by
  by_contra! h
  obtain ⟨b, hb, hlt⟩ := exists_between h
  exact hlt.not_ge (consequences ((above_rate hb).mono fun _ hk => hk.2)).1

/-- An explicit rational upper approximation with the rounding verified in Lean. -/
theorem rate_lt : exp 1.13516216 < 31116781 / 10000000 := by
  have hu : val 113516216000 < log ((31116781 : ℝ) / 10000000) :=
    diagonal_log (n := 31116781) (d := 10000000) (by decide +kernel) (by decide) (by decide)
  have hval : val 113516216000 = 1.13516216 := by norm_num [val, scale]
  rw [hval] at hu
  exact (Real.exp_lt_exp.mpr hu).trans_eq (exp_log (by norm_num))

theorem floor_bound :
    ∀ᶠ k : ℕ in atTop, diagonalRamsey k ≤ ⌊(31116781 / 10000000 : ℝ) ^ k⌋₊ :=
  (above_rate rate_lt).mono fun _ hk => hk.1

theorem possible_answer {L : ℝ}
    (h : Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 L)) :
    L ≤ exp 1.13516216 := by
  by_contra! hlt
  obtain ⟨b, hb, hu⟩ := exists_between hlt
  exact hu.not_ge ((consequences ((above_rate hb).mono fun _ hk => hk.2)).2 L h)

end Erdos77Bounds

#print axioms Erdos77Bounds.upper_limit
#print axioms Erdos77Bounds.floor_bound
#print axioms Erdos77Bounds.possible_answer
#print axioms Erdos77Bounds.uniform
