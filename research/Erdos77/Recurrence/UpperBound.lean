import Sharp
import Transfer
import Lower

/-!
# Consequences for the Ramsey number in Erdős problem 77

These are upper bounds. No convergence assumption is used in obtaining them.
The statements about a putative limit are conditional corollaries.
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
      (classicalRamsey k l : ℝ) ≤ A * exp (0.5669794101 * k + 0.5669794101 * l) + 1 := by
  have h := uniform_from_line sharp_closed sharp_line
  norm_num [val, scale] at h ⊢
  exact h

/-- Every base strictly larger than the certified exponential rate works. -/
theorem above_rate {b : ℝ} (h : exp 1.1339588202 < b) :
    ∀ᶠ k : ℕ in atTop, diagonalRamsey k ≤ ⌊b ^ k⌋₊ ∧
      (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) ≤ b := by
  have hb := (exp_pos _).trans h
  apply transfer hb.le
  apply close_new sharp_closed sharp_line (val_nn _) hb
  have hlog := Real.log_lt_log (exp_pos _) h
  rw [Real.log_exp] at hlog
  norm_num [val, scale] at *
  exact hlog

/-- Real limsup of the exact sequence on the problem page. -/
theorem upper_limit :
    limsup (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop ≤
      exp 1.1339588202 := by
  by_contra! h
  obtain ⟨b, hb, hlt⟩ := exists_between h
  exact hlt.not_ge (consequences ((above_rate hb).mono fun _ hk => hk.2)).1

/-- An explicit rational upper approximation with the rounding verified in Lean. -/
theorem rate_lt : exp 1.1339588202 < 310793594 / 100000000 := by
  have hu : val 113395882020 < log ((310793594 : ℝ) / 100000000) :=
    diagonal_log (n := 310793594) (d := 100000000) (by decide +kernel) (by decide) (by decide)
  have hval : val 113395882020 = 1.1339588202 := by norm_num [val, scale]
  rw [hval] at hu
  exact (Real.exp_lt_exp.mpr hu).trans_eq (exp_log (by norm_num))

/-- The new upper endpoint strictly improves on the old unrounded endpoint. -/
theorem rate_strictly_better : exp 1.1339588202 < exp 1.13516216 := by
  exact exp_lt_exp.mpr (by norm_num)

/-- The improvement persists after rounding the new base. -/
theorem rounded_better : (3.10793594 : ℝ) < exp 1.13516216 := by
  have hp := DiagonalRamseyImpl.Cert.plus_sound
    (n := 310793594) (d := 100000000) (x := 113516216000) (by decide +kernel) (by decide)
  norm_num [val, scale] at hp ⊢
  exact hp

theorem floor_bound :
    ∀ᶠ k : ℕ in atTop, diagonalRamsey k ≤ ⌊(310793594 / 100000000 : ℝ) ^ k⌋₊ :=
  (above_rate rate_lt).mono fun _ hk => hk.1

theorem possible_answer {L : ℝ}
    (h : Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 L)) :
    L ≤ exp 1.1339588202 := by
  by_contra! hlt
  obtain ⟨b, hb, hu⟩ := exists_between hlt
  exact hu.not_ge ((consequences ((above_rate hb).mono fun _ hk => hk.2)).2 L h)

end Erdos77Bounds

/-!
# The interval for Erdős problem 77

Both extremal limits refer to the exact sequence in the problem.
The conclusion leaves a strict numerical gap between the two bounds.
-/

open SimpleGraph Filter Real
open scoped Topology

namespace Erdos77Bounds

theorem interval :
    let u := fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    sqrt 2 ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧
      limsup u atTop ≤ exp 1.1339588202 ∧ exp 1.1339588202 < 3.10793594 := by
  intro u
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨_, (above_rate rate_lt).mono fun _ hk => hk.2⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨sqrt 2, (eventually_ge_atTop 5).mono fun _ hk => (root_lower hk).le⟩
  refine ⟨lower_limit, liminf_le_limsup hu hl, upper_limit, ?_⟩
  exact rate_lt.trans_eq (by norm_num)

theorem any_limit {L : ℝ}
    (h : Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 L)) :
    sqrt 2 ≤ L ∧ L < 3.10793594 := by
  exact ⟨possible_answer_lower h, ((possible_answer h).trans_lt rate_lt).trans_eq (by norm_num)⟩

/-- A direct statement for the sequence used in the problem, with no limit hypothesis. -/
theorem improved_upper :
    limsup (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop <
      3.10793594 :=
  upper_limit.trans_lt (rate_lt.trans_eq (by norm_num))

end Erdos77Bounds

/-! ## Direct audit of the Ramsey definitions, theorems and axioms -/

#print SimpleGraph.diagonalRamsey
#print SimpleGraph.classicalRamsey
#print SimpleGraph.graphRamsey
#check Erdos77Bounds.uniform
#print axioms Erdos77Bounds.uniform
#check Erdos77Bounds.above_rate
#print axioms Erdos77Bounds.above_rate
#check Erdos77Bounds.floor_bound
#print axioms Erdos77Bounds.floor_bound
#check Erdos77Bounds.upper_limit
#print axioms Erdos77Bounds.upper_limit
#check Erdos77Bounds.rate_lt
#print axioms Erdos77Bounds.rate_lt
#check Erdos77Bounds.rate_strictly_better
#print axioms Erdos77Bounds.rate_strictly_better
#check Erdos77Bounds.rounded_better
#print axioms Erdos77Bounds.rounded_better
#check Erdos77Bounds.interval
#print axioms Erdos77Bounds.interval
#check Erdos77Bounds.any_limit
#print axioms Erdos77Bounds.any_limit
#check Erdos77Bounds.improved_upper
#print axioms Erdos77Bounds.improved_upper
