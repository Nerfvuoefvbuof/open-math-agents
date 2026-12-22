import MixedCore

/-! A quantitative dual certificate for fractional tilings. -/

open Finset SimpleGraph
noncomputable section

namespace RamseyGrowth
variable {V : Type} [Fintype V]

def Admissible (G : SimpleGraph V) (k : ℕ) (y : V → ℝ) : Prop :=
  (∀ x, y x ≤ 1) ∧
  ∀ C : Finset V, (G.IsNClique (k+1) C ∨ Gᶜ.IsNClique (k+1) C) → ∑ x ∈ C, y x ≤ 0

def debt (y : V → ℝ) := ∑ x, max (-y x) 0

theorem debt_nonneg (y : V → ℝ) : 0 ≤ debt y :=
  sum_nonneg fun _x _ => le_max_right _ _

theorem size_positive {G : SimpleGraph V} {k : ℕ} {y : V → ℝ} (hy : Admissible G k y) :
    (univ.filter fun x => 0 < y x).card < diagonalRamsey (k+1) := by
  have aux (C : Finset V) (h : C ⊆ univ.filter fun x => 0 < y x)
      (hc : C.card = k+1) : 0 < ∑ x ∈ C, y x :=
    sum_pos (fun i hi => (mem_filter.mp (h hi)).2) (card_pos.mp (by omega))
  apply diagonal_cap G
  · intro C h hc
    exact (aux C h hc.card_eq).not_ge (hy.2 C (.inl hc))
  · intro C h hc
    exact (aux C h hc.card_eq).not_ge (hy.2 C (.inr hc))

theorem mild_many {k m A : ℕ} {y : V → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hpay : debt y = (m : ℝ)*t)
    (hN : A + k*m < Fintype.card V) :
    A < (univ.filter fun x => -t ≤ k*y x).card := by
  classical
  let Q := univ.filter fun x => ¬ -t ≤ k*y x
  have hsplit : (univ.filter fun x => -t ≤ k*y x).card + Q.card = Fintype.card V := by
    unfold Q
    rw [card_filter_add_card_filter_not, card_univ]
  by_contra! small
  have hq : k*m < Q.card := by omega
  have cost : ∑ _x ∈ Q, t < ∑ x ∈ Q, (k:ℝ) * max (-y x) 0 := by
    refine sum_lt_sum_of_nonempty (card_pos.mp (by omega)) ?_
    intro x hx
    have e := lt_of_not_ge (mem_filter.mp hx).2
    have u := mul_le_mul_of_nonneg_left (le_max_left (-y x) (0:ℝ)) (Nat.cast_nonneg (α:=ℝ) k)
    linarith
  have total : ∑ x ∈ Q, max (-y x) 0 ≤ debt y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun x _ _ => le_max_right _ _
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at cost
  have hcast : (k:ℝ) * m ≤ Q.card := by exact_mod_cast hq.le
  have hn := mul_le_mul_of_nonneg_right hcast ht
  have hh := mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α:=ℝ) k)
  rw [hpay] at hh
  linarith

theorem protected_heavy {G : SimpleGraph V} {k : ℕ} {y : V → ℝ}
    (hk : 0 < k) (hy : Admissible G k y) (t : ℝ) :
    Protected G k (univ.filter fun x => t < y x) (univ.filter fun x => -t ≤ k*y x) := by
  classical
  intro C hC hhit hc
  obtain ⟨u, hu, hu'⟩ := hhit
  have high := (mem_filter.mp hu').2
  have sz : C.card = k+1 := hc.elim IsNClique.card_eq IsNClique.card_eq
  have sc : (C.erase u).card = k := by rw [card_erase_of_mem hu, sz]; omega
  have bound : ∑ _x ∈ C.erase u, -t ≤ ∑ x ∈ C.erase u, (k:ℝ)*y x :=
    sum_le_sum fun x hx => (mem_filter.mp (hC (mem_of_mem_erase hx))).2
  rw [sum_const, nsmul_eq_mul, sc, ← mul_sum] at bound
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have e := le_of_mul_le_mul_left bound kp
  have f := hy.2 C hc
  rw [← sum_erase_add _ _ hu] at f
  linarith

omit [Fintype V] in
theorem protected_small {G : SimpleGraph V} {k : ℕ} {H Y : Finset V} (hk : 0 < k)
    (hs : H ⊆ Y) (hp : Protected G k H Y) (hY : 2*k*diagonalRamsey k < Y.card) :
    H.card < classicalRamsey k (k+1) := by
  have forbid (C : Finset V) (hc : C ⊆ H) (hsz : C.card = k+1) :
      ¬ (G.IsNClique (k+1) C ∨ Gᶜ.IsNClique (k+1) C) := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
    exact hp C (hc.trans hs) ⟨x,hx,hc hx⟩
  rcases mixed_core G hk hs hp hY with hr | hb
  · exact off_cap G H hr (fun C h hc => forbid C h hc.card_eq (.inr hc))
  · apply off_cap Gᶜ H hb
    rw [compl_compl]
    exact fun C h hc => forbid C h hc.card_eq (.inl hc)

theorem tail_mass {G : SimpleGraph V} {k : ℕ} {y : V → ℝ}
    (hy : Admissible G k y) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, y x + debt y ≤ (∑ x ∈ univ.filter (fun x => t < y x), y x) +
      (diagonalRamsey (k+1) : ℝ)*t := by
  classical
  have bound : ∑ x, (y x + max (-y x) 0) ≤
      ∑ x, ((if t < y x then y x else 0) + (if 0 < y x then t else 0)) := by
    apply sum_le_sum
    intro x _
    split_ifs <;> simp only [max_def] <;> split <;> linarith
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul] at bound
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (size_positive hy).le) ht))

end RamseyGrowth
