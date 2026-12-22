import FlatRate

/-! Asymptotic consequences for actual values of diagonal Ramsey numbers. -/
open SimpleGraph Finset Filter
noncomputable section
namespace RamseyGrowth

/-- The tile has size j+1. -/
def BelowHalfFailure (α : ℝ) (k : ℕ) : Prop :=
  ∃ (j N : ℕ) (G : SimpleGraph (Fin N)), 0 < j ∧ 2*(j+1) ≤ k ∧
    (j:ℝ)+1 ≤ α*k ∧ Avoids G k ∧
    7*(diagonalRamsey k-1) ≤ 8*N ∧
    3*(diagonalRamsey k-1) ≤ 3*N+diagonalRamsey (k+1-j) ∧ Deficient G j

theorem repeated_dual_gap {α : ℝ} (ha : 0 < α)
    (h : ∃ᶠ k in atTop, BelowHalfFailure α k) :
    lowRate ≤ α * highRate := by
  by_contra! bad
  have sep := separate_orders ha bad (by decide : 0 < 256) 1
  obtain ⟨K,hK⟩ := eventually_atTop.1 sep
  obtain ⟨k,hf,hk⟩ := (h.and_eventually (eventually_ge_atTop (2*K))).exists
  obtain ⟨j,N,G,hj,hh,ha',hg,hn,hl,hd⟩ := hf
  rw [← Fintype.card_fin N] at hn hl
  rcases necessary_gap hj hh hg hn hl hd with hbig|hsmall
  · have hmn : ((j+1:ℕ):ℝ) ≤ α*k + 3 := by push_cast; linarith
    have u := hK k (by omega) (j+1) (by omega) hmn
    rw [pow_one] at u
    exact u.not_ge hbig
  · have hq : 0 < cutSize k j := by unfold cutSize; omega
    have cu := cut_ratio hj hh ha.le ha'
    have u := hK (k+1-j) (by omega) (cutSize k j) hq (by linarith)
    rw [pow_one] at u
    exact u.not_ge (hsmall.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem low_pos : 0 < lowRate := by
  have lb : Real.log (Real.sqrt 2) ≤ lowRate := by
    apply le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge rate_top)
    filter_upwards [eventually_ge_atTop 5] with n hn
    have h := Erdos77Bounds.root_lower hn
    rw [root_eq_exp (by omega : 0 < n)] at h
    exact (Real.log_le_iff_le_exp (by positivity : 0 < Real.sqrt 2)).mpr h.le
  exact lt_of_lt_of_le (Real.log_pos (by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])) lb

theorem repeated_dual_no_limit {α : ℝ} (ha : 0 < α) (hsmall : α < 1)
    (h : ∃ᶠ k in atTop, BelowHalfFailure α k) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (diagonalRamsey n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds L) := by
  intro hd
  obtain ⟨c,hc⟩ := roots_iff.mp hd
  change Tendsto logRate atTop (nhds c) at hc
  have eq : highRate = lowRate := hc.limsup_eq.trans hc.liminf_eq.symm
  have g := repeated_dual_gap ha h
  rw [eq] at g
  exact (mul_lt_of_lt_one_left low_pos hsmall).not_ge g

/-- Can also be used with a separate graph-theoretic proof of a polynomial comparison. -/
theorem repeated_flat_gap {α : ℝ} (ha : 0 < α) {C : ℕ} (hc : 0 < C) (d : ℕ)
    (h : ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ α*n+3 ∧
      diagonalRamsey n ≤ C*n^d*diagonalRamsey m) : lowRate ≤ α*highRate := by
  by_contra! bad
  obtain ⟨n,⟨m,hm,hmn,hflat⟩,sep⟩ :=
    (h.and_eventually (separate_orders ha bad hc d)).exists
  exact (sep m hm hmn).not_ge hflat

end RamseyGrowth
