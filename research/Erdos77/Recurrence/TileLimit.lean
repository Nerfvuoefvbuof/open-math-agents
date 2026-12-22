import Deficit

/-! The extremal LP has exactly the same logarithmic limit problem. -/
open SimpleGraph Finset Filter
noncomputable section
namespace RamseyGrowth

def ambient (n : ℕ) := 3*n*4^n + 1

def optimum (n : ℕ) := sSup (objectives (Fin (ambient n)) (n-1))

def tileRate (n : ℕ) := Real.log (optimum n + 1) / n

theorem value_at_ambient {k : ℕ} (hk : 0 < k) :
    optimum (k+1) = (coreBound k : ℝ) := by
  have mono : diagonalRamsey k ≤ 4^(k+1) :=
    (diagonal_mono (Nat.le_succ k)).trans (diagonal_upper _)
  have hN : tileThreshold k 1 < Fintype.card (Fin (ambient (k+1))) := by
    rw [Fintype.card_fin]
    unfold ambient tileThreshold
    rw [one_mul]
    have t := Nat.mul_le_mul_left (2*k) mono
    have s := Nat.mul_le_mul_left k (diagonal_upper (k+1))
    nlinarith
  exact (exact_dual hk hN).csSup_eq

theorem squeeze_tile {n : ℕ} (hn : 1 < n) :
    a n / n - Real.log 2 / n ≤ tileRate n ∧ tileRate n ≤ a n / n := by
  obtain _ | k := n
  · omega
  have hk : 0 < k := by omega
  have e : optimum (k+1) + 1 = (classicalRamsey k (k+1) : ℝ) := by
    rw [value_at_ambient hk]
    exact_mod_cast Nat.sub_add_cancel (off_pos hk)
  have hp : (0:ℝ) < classicalRamsey k (k+1) := by exact_mod_cast off_pos hk
  have pos : (0:ℝ) < diagonalRamsey (k+1) := by
    exact_mod_cast (Nat.zero_lt_succ k).trans_le (le_diagonal _)
  have up := Real.log_le_log hp (by exact_mod_cast off_le_diag k :
    (classicalRamsey k (k+1) : ℝ) ≤ diagonalRamsey (k+1))
  have low := Real.log_le_log pos (by exact_mod_cast pascal_diag hk :
    (diagonalRamsey (k+1) : ℝ) ≤ 2 * classicalRamsey k (k+1))
  rw [Real.log_mul (by norm_num) hp.ne'] at low
  unfold tileRate a
  rw [e, ← sub_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right up (Nat.cast_nonneg _)⟩

theorem tile_iff (c : ℝ) :
    Tendsto tileRate atTop (nhds c) ↔
    Tendsto (fun n : ℕ => a n / n) atTop (nhds c) := by
  have tiny : Tendsto (fun n : ℕ => Real.log 2 / (n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · intro h
    have plus := h.add tiny
    rw [add_zero] at plus
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h plus ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with n hn
      exact (squeeze_tile hn).2
    · filter_upwards [eventually_gt_atTop 1] with n hn
      exact sub_le_iff_le_add.mp (squeeze_tile hn).1
  · intro h
    have sub := h.sub tiny
    rw [sub_zero] at sub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' sub h ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with n hn
      exact (squeeze_tile hn).1
    · filter_upwards [eventually_gt_atTop 1] with n hn
      exact (squeeze_tile hn).2

theorem ramsey_iff_tiles :
    (∃ L : ℝ, Tendsto (fun n : ℕ => (diagonalRamsey n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds L)) ↔
    (∃ c : ℝ, Tendsto tileRate atTop (nhds c)) := by
  rw [roots_iff]
  exact exists_congr fun c => (tile_iff c).symm

end RamseyGrowth
