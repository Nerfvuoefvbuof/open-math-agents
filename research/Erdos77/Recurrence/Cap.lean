import RamseyLog

/-!
# Finite Ramsey bounds on a set of vertices

The asymmetric bound follows by retaining one unit of slack at each
step of the two-color neighborhood recurrence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open SimpleGraph Finset

namespace RamseyGrowth

private theorem weighted_cap_aux {a b : ℝ} (ha : 1 ≤ a) (hb' : 1 ≤ b)
    (hab : b + a = a * b) {V : Type} (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ (S : Finset V) (k l : ℕ), k + l ≤ n →
      (∀ T : Finset V, T ⊆ S → ¬ G.IsNClique k T) →
      (∀ T : Finset V, T ⊆ S → ¬ Gᶜ.IsNClique l T) →
      (S.card : ℝ) + 1 ≤ a^k * b^l := by
  classical
  intro n
  induction n with
  | zero =>
    intro S k l hkl hr _
    have hk : k = 0 := by omega
    subst k
    exact False.elim (hr ∅ (empty_subset _) (isNClique_zero.mpr rfl))
  | succ n ih =>
    intro S k l hkl hr hb
    cases k with
    | zero => exact False.elim (hr ∅ (empty_subset _) (isNClique_zero.mpr rfl))
    | succ k =>
      cases l with
      | zero => exact False.elim (hb ∅ (empty_subset _) (isNClique_zero.mpr rfl))
      | succ l =>
        rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
        · simp only [card_empty, Nat.cast_zero, zero_add]
          exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb')
        let R := (S.erase x).filter (G.Adj x)
        let B := (S.erase x).filter (fun y => ¬ G.Adj x y)
        have rsub : R ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
        have bsub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
        have hR : (R.card : ℝ) + 1 ≤ a^k * b^(l+1) := by
          refine ih R k (l+1) (by omega) ?_ (fun T h => hb T (h.trans rsub))
          intro T h hT
          exact hr (insert x T) (insert_subset hx (h.trans rsub))
            (hT.insert fun y hy => (mem_filter.mp (h hy)).2)
        have hB : (B.card : ℝ) + 1 ≤ a^(k+1) * b^l := by
          refine ih B (k+1) l (by omega) (fun T h => hr T (h.trans bsub)) ?_
          intro T h hT
          apply hb (insert x T) (insert_subset hx (h.trans bsub))
          apply hT.insert
          intro y hy
          have hmem := mem_filter.mp (h hy)
          rw [compl_adj]
          exact ⟨(mem_erase.mp hmem.1).1.symm, hmem.2⟩
        have hc : R.card + B.card + 1 = S.card := by
          unfold R B
          rw [card_filter_add_card_filter_not, card_erase_add_one hx]
        calc
          (S.card : ℝ) + 1 = (R.card + 1 : ℝ) + (B.card + 1 : ℝ) := by
            rw [← hc]
            push_cast
            ring
          _ ≤ _ := add_le_add hR hB
          _ = a^k * b^l * (b+a) := by rw [pow_succ, pow_succ]; ring
          _ = a^(k+1) * b^(l+1) := by rw [hab, pow_succ, pow_succ]; ring

theorem weighted_cap {d : ℕ} (hd : 2 ≤ d) {V : Type} (G : SimpleGraph V)
    (S : Finset V) {k l : ℕ}
    (hr : ∀ T : Finset V, T ⊆ S → ¬ G.IsNClique k T)
    (hb : ∀ T : Finset V, T ⊆ S → ¬ Gᶜ.IsNClique l T) :
    (S.card : ℝ) ≤ ((d : ℝ)/(d-1))^k * (d : ℝ)^l := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d - 1 := by linarith
  have ha : (1 : ℝ) ≤ d / ((d : ℝ) - 1) := (le_div_iff₀ hpos).mpr (by linarith)
  have hb' : (1 : ℝ) ≤ d := by linarith
  have hab : (d : ℝ) + d / ((d : ℝ) - 1) = d / ((d : ℝ) - 1) * d := by
    have h := div_mul_cancel₀ (d : ℝ) hpos.ne'
    rw [mul_sub, mul_one] at h
    linarith
  exact (le_add_of_nonneg_right zero_le_one).trans
    (weighted_cap_aux ha hb' hab G (k+l) S k l le_rfl hr hb)

private theorem cap_force (k : ℕ) (G : SimpleGraph (Fin (diagonalRamsey k))) :
    (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ := by
  let W : Set ℕ := {n | ∀ H : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained H ∨ (completeGraph (Fin k)).IsContained Hᶜ}
  have hw : W.Nonempty :=
    ⟨2 ^ (k + k), fun H => Erdos77Bounds.ramsey_exists_aux (k + k) k k rfl (Fin _) (by simp) H⟩
  have hm : diagonalRamsey k ∈ W := Nat.sInf_mem hw
  exact hm G

private theorem cap_lift {V : Type} {k : ℕ} {S : Finset V}
    (e : Fin (diagonalRamsey k) ↪ V) (he : ∀ i, e i ∈ S) {G : SimpleGraph V}
    (h : (completeGraph (Fin k)).IsContained (G.comap e)) :
    ∃ T ⊆ S, G.IsNClique k T := by
  obtain ⟨f⟩ := h
  have hc : (G.comap e).IsNClique k (univ.map f.toEmbedding) := by
    simpa only [Fintype.card_fin] using isNClique_map_copy_top f
  refine ⟨(univ.map f.toEmbedding).map e, ?_, IsNClique.mono (map_comap_le e G) hc.map⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact he i

theorem diagonal_cap {V : Type} (G : SimpleGraph V) (S : Finset V) {k : ℕ}
    (hr : ∀ T : Finset V, T ⊆ S → ¬ G.IsNClique k T)
    (hb : ∀ T : Finset V, T ⊆ S → ¬ Gᶜ.IsNClique k T) :
    S.card < SimpleGraph.diagonalRamsey k := by
  by_contra! h
  let e₀ : Fin (diagonalRamsey k) ↪ ↥S :=
    (Fin.castLEEmb h).trans (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding
  let e : Fin (diagonalRamsey k) ↪ V :=
    e₀.trans (Function.Embedding.subtype (· ∈ S))
  have he : ∀ i, e i ∈ S := fun i => (e₀ i).2
  rcases cap_force k (G.comap e) with hred | hblue
  · obtain ⟨T,hT,hc⟩ := cap_lift e he hred
    exact hr T hT hc
  · have eq : (G.comap e)ᶜ = Gᶜ.comap e := by
      ext i j
      simp only [compl_adj, comap_adj, e.injective.ne_iff]
    rw [eq] at hblue
    obtain ⟨T,hT,hc⟩ := cap_lift e he hblue
    exact hb T hT hc

end RamseyGrowth
