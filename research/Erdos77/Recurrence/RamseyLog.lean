import Lower

/-!
# Logarithms and roots of diagonal Ramsey numbers

We use the Ramsey number defined by containment of complete graphs. At
index zero the logarithm is interpreted using Lean's convention `log 0 = 0`.
All identities involving division by the index are needed only for positive indices.
-/

open SimpleGraph Filter

namespace RamseyGrowth

noncomputable def a (n : ℕ) : ℝ := Real.log (diagonalRamsey n : ℝ)

private def forcing (k : ℕ) : Set ℕ :=
  { n | ∀ G : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ }

private lemma forcing_pow (k : ℕ) : 2 ^ (k + k) ∈ forcing k := by
  intro G
  exact Erdos77Bounds.ramsey_exists_aux (k + k) k k rfl (Fin _) (by simp) G

private lemma forcing_diag (k : ℕ) : diagonalRamsey k ∈ forcing k :=
  Nat.sInf_mem ⟨_, forcing_pow k⟩

theorem diagonal_mono : Monotone diagonalRamsey := by
  intro m n h
  have hc : (completeGraph (Fin m)).IsContained (completeGraph (Fin n)) :=
    isContained_top_iff.mpr ⟨Fin.castLEEmb h⟩
  change sInf (forcing m) ≤ diagonalRamsey n
  apply Nat.sInf_le
  intro G
  exact (forcing_diag n G).imp hc.trans hc.trans

theorem le_diagonal (n : ℕ) : n ≤ diagonalRamsey n := by
  have hc : (completeGraph (Fin n)).IsContained (completeGraph (Fin (diagonalRamsey n))) := by
    rcases forcing_diag n (completeGraph (Fin (diagonalRamsey n))) with h | h
    · exact h
    · exact h.mono_right le_top
  obtain ⟨e⟩ := isContained_top_iff.mp hc
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e

theorem diagonal_upper (n : ℕ) : diagonalRamsey n ≤ 4 ^ n := by
  have h : diagonalRamsey n ≤ 2 ^ (n + n) := Nat.sInf_le (forcing_pow n)
  rw [← two_mul, pow_mul] at h
  exact h

theorem a_nn (n : ℕ) : 0 ≤ a n := by
  unfold a
  rcases Nat.eq_zero_or_pos (diagonalRamsey n) with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

theorem a_mono : Monotone a := by
  intro m n h
  rcases Nat.eq_zero_or_pos (diagonalRamsey m) with hm | hm
  · simpa only [a, hm, Nat.cast_zero, Real.log_zero] using a_nn n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast diagonal_mono h)

theorem a_upper (n : ℕ) : a n ≤ n * Real.log 4 := by
  rcases Nat.eq_zero_or_pos (diagonalRamsey n) with hn | hn
  · simp only [a, hn, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast diagonal_upper n)

theorem root_eq_exp {k : ℕ} (hk : 0 < k) :
    (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) = Real.exp (a k / k) := by
  have hR : (0 : ℝ) < diagonalRamsey k := by exact_mod_cast hk.trans_le (le_diagonal k)
  rw [Real.rpow_def_of_pos hR, a, mul_one_div]

theorem roots_iff :
    (∃ L : ℝ, Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (nhds L)) ↔
    (∃ c : ℝ, Tendsto (fun k : ℕ => a k / k) atTop (nhds c)) := by
  constructor
  · rintro ⟨L, hL⟩
    have hpos : 0 < L := lt_of_lt_of_le (by positivity) (Erdos77Bounds.possible_answer_lower hL)
    refine ⟨Real.log L, (hL.log hpos.ne').congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [root_eq_exp hk, Real.log_exp]
  · rintro ⟨c, hc⟩
    refine ⟨Real.exp c, hc.rexp.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (root_eq_exp hk).symm

end RamseyGrowth
