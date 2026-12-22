import Overlap

/-! The two sides compete for additional copies via their cross edges. -/
open Finset SimpleGraph

namespace RamseyGrowth
variable {V : Type} {G : SimpleGraph V} {k p : ℕ}

private theorem cross_arithmetic {a b m : ℕ} (ha : 2*a≤m) (hb : 2*b≤m)
    (hc : 5*(a*b) ≤ m*(a+b)) : 6*(a+b) ≤ 5*m := by
  have ha' : 2*(a:ℝ) ≤ m := by exact_mod_cast ha
  have hb' : 2*(b:ℝ) ≤ m := by exact_mod_cast hb
  have hc' : 5*((a:ℝ)*b) ≤ m*((a:ℝ)+b) := by exact_mod_cast hc
  by_cases h : 0 < m
  · have hm : 0 < (m:ℝ) := by positivity
    have e : 6*((a:ℝ)+b) ≤ 5*m := by
      apply le_of_mul_le_mul_left _ hm
      linarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
    exact_mod_cast e
  omega

private theorem price {X : Finset V} (hg : ∀ T, ¬G.IsNClique k T)
    (hx : ∀ T : Finset V, T ⊆ X → ¬Gᶜ.IsNClique p T) (h : 2*(p-1)<k)
    (y : V) [DecidablePred (G.Adj y)] :
    2*X.card + (X.filter (G.Adj y)).card ≤ diagonalRamsey k-1 := by
  classical
  suffices 2*X.card + (X.filter (G.Adj y)).card < diagonalRamsey k by omega
  refine overlap_bound X _ (filter_subset _ _) hg hx ?_ h
  intro A ha hA
  have H : G.IsNClique A.card A := ⟨hA,rfl⟩
  have ins := H.insert (a:=y) (fun _ hx' => (mem_filter.mp (ha hx')).2)
  rw [← ins.card_eq]
  exact clique_cap ins.isClique hg

private theorem side (X Y : Finset V) (hg : ∀ T, ¬G.IsNClique k T)
    (hx : ∀ T : Finset V, T ⊆ X → ¬Gᶜ.IsNClique p T) (h : 2*(p-1)<k)
    [DecidableRel G.Adj] :
    Y.card*(2*X.card) + ∑ y ∈ Y, (X.filter (G.Adj y)).card ≤ Y.card*(diagonalRamsey k-1) := by
  have aux := sum_le_sum (s := Y) fun y _ => price hg hx h y
  simpa only [sum_add_distrib, sum_const, smul_eq_mul] using aux

theorem cross_limit (hg : Avoids G k) (U W : Finset V) (hd : Disjoint U W)
    (hu : ∀ T : Finset V, T ⊆ U → ¬G.IsNClique p T)
    (hw : ∀ T : Finset V, T ⊆ W → ¬Gᶜ.IsNClique p T)
    (h : 2*(p-1)<k) :
    6*(U.card+W.card) ≤ 5*(diagonalRamsey k-1) := by
  classical
  have hu' : ∀ T : Finset V, T ⊆ U → ¬ Gᶜᶜ.IsNClique p T := by
    rw [compl_compl]; exact hu
  by_cases hnu : U.Nonempty
  · obtain ⟨x,hx⟩ := hnu
    apply cross_arithmetic
    · have := price hg.2 hu' h x
      omega
    · have := price hg.1 hw h x
      omega
    have red := side W U hg.1 hw h
    have blue := side U W hg.2 hu' h
    have total : (∑ x ∈ U, (W.filter (G.Adj x)).card) +
        (∑ y ∈ W, (U.filter (Gᶜ.Adj y)).card) = U.card*W.card := by
      simp only [card_filter]
      rw [sum_comm (s:=W), ← sum_add_distrib]
      conv_rhs => rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro a ha
      rw [← sum_add_distrib]
      conv_rhs => rw [← mul_one W.card, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro b hb
      have ne : b ≠ a := fun e => Finset.disjoint_left.mp hd ha (e ▸ hb)
      by_cases e : G.Adj a b
      · have he : ¬Gᶜ.Adj b a := fun f => ((compl_adj _ _ _).mp f).2 e.symm
        simp [he,e]
      · have he : Gᶜ.Adj b a := (compl_adj _ _ _).mpr ⟨ne,fun f => e f.symm⟩
        simp [he,e]
    linarith
  · have sz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hnu)
    by_cases hnw : W.Nonempty
    · obtain ⟨x,_⟩ := hnw
      have := price hg.1 hw h x
      omega
    · have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hnw)
      omega

end RamseyGrowth
