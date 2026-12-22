import Cap

/-! The heavy vertices in a large set cannot support both colors of smaller cliques
when all larger monochromatic cliques avoid them. -/

open Finset SimpleGraph

namespace RamseyGrowth

variable {V : Type}

private theorem off_force (k l : ℕ) (G : SimpleGraph (Fin (classicalRamsey k l))) :
    (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin l)).IsContained Gᶜ := by
  let W : Set ℕ := {n | ∀ H : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained H ∨ (completeGraph (Fin l)).IsContained Hᶜ}
  have hw : W.Nonempty :=
    ⟨2 ^ (k + l), fun H => Erdos77Bounds.ramsey_exists_aux (k + l) k l rfl (Fin _) (by simp) H⟩
  have hm : classicalRamsey k l ∈ W := Nat.sInf_mem hw
  exact hm G

private theorem off_lift {n k : ℕ} {S : Finset V}
    (e : Fin n ↪ V) (he : ∀ i, e i ∈ S) {G : SimpleGraph V}
    (h : (completeGraph (Fin k)).IsContained (G.comap e)) :
    ∃ T ⊆ S, G.IsNClique k T := by
  obtain ⟨f⟩ := h
  have hc : (G.comap e).IsNClique k (univ.map f.toEmbedding) := by
    simpa only [Fintype.card_fin] using isNClique_map_copy_top f
  refine ⟨(univ.map f.toEmbedding).map e, ?_, IsNClique.mono (map_comap_le e G) hc.map⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact he i

theorem off_cap (G : SimpleGraph V) (S : Finset V) {k l : ℕ}
    (hr : ∀ T : Finset V, T ⊆ S → ¬ G.IsNClique k T)
    (hb : ∀ T : Finset V, T ⊆ S → ¬ Gᶜ.IsNClique l T) :
    S.card < classicalRamsey k l := by
  by_contra! h
  let e₀ : Fin (classicalRamsey k l) ↪ ↥S :=
    (Fin.castLEEmb h).trans (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding
  let e : Fin (classicalRamsey k l) ↪ V :=
    e₀.trans (Function.Embedding.subtype (· ∈ S))
  have he : ∀ i, e i ∈ S := fun i => (e₀ i).2
  rcases off_force k l (G.comap e) with hred | hblue
  · obtain ⟨T,hT,hc⟩ := off_lift e he hred
    exact hr T hT hc
  · have eq : (G.comap e)ᶜ = Gᶜ.comap e := by
      ext i j
      simp only [compl_adj, comap_adj, e.injective.ne_iff]
    rw [eq] at hblue
    obtain ⟨T,hT,hc⟩ := off_lift e he hblue
    exact hb T hT hc

def Protected (G : SimpleGraph V) (k : ℕ) (H Y : Finset V) : Prop :=
  ∀ C : Finset V, C ⊆ Y → (∃ x ∈ C, x ∈ H) →
    ¬ (G.IsNClique (k+1) C ∨ Gᶜ.IsNClique (k+1) C)

theorem mixed_core (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) {H Y : Finset V}
    (hsub : H ⊆ Y) (hp : Protected G k H Y)
    (hY : 2*k*diagonalRamsey k < Y.card) :
    (∀ S ⊆ H, ¬ G.IsNClique k S) ∨ (∀ T ⊆ H, ¬ Gᶜ.IsNClique k T) := by
  classical
  by_contra! h
  obtain ⟨⟨S, hS, cs⟩, T, hT, ct⟩ := h
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < S.card by rwa [cs.card_eq])
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < T.card by rwa [ct.card_eq])
  let X := Y \ (S ∪ T)
  have sub : X ⊆ Y := sdiff_subset
  let M (a b : V) := X.filter (fun x => G.Adj a x ∧ Gᶜ.Adj b x)
  have cap (a b : V) (ha : a ∈ H) (hb : b ∈ H) :
      (M a b).card ≤ diagonalRamsey k - 1 := by
    have msub : M a b ⊆ Y := (filter_subset _ _).trans sub
    suffices (M a b).card < diagonalRamsey k by omega
    apply diagonal_cap G
    · intro C hC hc
      exact hp (insert a C) (insert_subset (hsub ha) (hC.trans msub))
        ⟨a, mem_insert_self _ _, ha⟩
        (.inl (hc.insert fun x hx => (mem_filter.mp (hC hx)).2.1))
    · intro C hC hc
      exact hp (insert b C) (insert_subset (hsub hb) (hC.trans msub))
        ⟨b, mem_insert_self _ _, hb⟩
        (.inr (hc.insert fun x hx => (mem_filter.mp (hC hx)).2.2))
  have cover : X ⊆ (S.biUnion (M u)) ∪ (T.biUnion fun v => M v u) := by
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    by_cases hux : G.Adj u x
    · apply mem_union.mpr
      left
      by_contra hn'
      apply hp (insert x S) (insert_subset (sub hx) (hS.trans hsub))
        ⟨u, mem_insert_of_mem hu, hS hu⟩
      left
      apply cs.insert
      intro v hv
      by_contra hvx
      have hne : v ≠ x := fun e => hn (mem_union_left _ (e ▸ hv : x ∈ S))
      exact hn' (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr
        ⟨hx, hux, (compl_adj _ _ _).mpr ⟨hne, fun h' => hvx h'.symm⟩⟩⟩)
    · have hne : u ≠ x := fun e => hn (mem_union_left _ (e ▸ hu : x ∈ S))
      apply mem_union.mpr
      right
      by_contra hn'
      apply hp (insert x T) (insert_subset (sub hx) (hT.trans hsub))
        ⟨w, mem_insert_of_mem hw, hT hw⟩
      right
      apply ct.insert
      intro v hv
      rw [compl_adj]
      refine ⟨fun e => hn (mem_union_right _ (e.symm ▸ hv : x ∈ T)), ?_⟩
      exact fun h' => hn' (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr
        ⟨hx,h'.symm,(compl_adj _ _ _).mpr ⟨hne,hux⟩⟩⟩)
  have bound : X.card ≤ k*(diagonalRamsey k - 1) + k*(diagonalRamsey k - 1) := by
    apply (card_le_card cover).trans
    apply (card_union_le _ _).trans
    refine add_le_add (card_biUnion_le.trans ?_) (card_biUnion_le.trans ?_)
    · simpa [cs.card_eq] using sum_le_sum (s := S) (fun v hv => cap u v (hS hu) (hS hv))
    · simpa [ct.card_eq] using sum_le_sum (s := T) (fun v hv => cap v u (hT hv) (hS hu))
  have hst := card_union_le S T
  rw [cs.card_eq, ct.card_eq] at hst
  have big : Y ⊆ X ∪ (S ∪ T) := by
    intro y hy
    by_cases h' : y ∈ S ∪ T
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h'⟩)
  have tot := (card_le_card big).trans (card_union_le _ _)
  have dp : 0 < diagonalRamsey k := by
    have he : (∅ : Finset V).card < diagonalRamsey k := by
      apply diagonal_cap G <;> intro A hA hC <;>
        have := card_le_card hA <;> rw [hC.card_eq, card_empty] at this <;> omega
    omega
  have he : k * (diagonalRamsey k - 1) + k = k * diagonalRamsey k := by
    simpa [Nat.sub_add_cancel dp] using (Nat.mul_succ k (diagonalRamsey k - 1)).symm
  rw [mul_assoc, two_mul] at hY
  omega

end RamseyGrowth
