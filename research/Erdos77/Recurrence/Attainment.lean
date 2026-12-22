import Stability

/-! The protected core construction on any sufficiently large ambient vertex set. -/
open Finset SimpleGraph
noncomputable section
namespace RamseyGrowth

variable {V : Type} {k : ℕ}

theorem off_pos (hk : 0 < k) : 0 < classicalRamsey k (k+1) := by
  change (∅ : Finset Unit).card < _
  apply off_cap ⊥ <;> intro T h hc <;> have := card_le_card h <;>
    rw [hc.card_eq, card_empty] at this <;> omega

theorem off_le_diag (k : ℕ) : classicalRamsey k (k+1) ≤ diagonalRamsey (k+1) := by
  have hc : (completeGraph (Fin k)).IsContained (completeGraph (Fin (k+1))) :=
    isContained_top_iff.mpr ⟨Fin.castLEEmb (Nat.le_succ k)⟩
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro G
  have hs : (completeGraph (Fin (k+1))).IsContained G ∨
      (completeGraph (Fin (k+1))).IsContained Gᶜ := by
    by_contra hn
    rw [not_or] at hn
    have h := diagonal_cap G univ (k:=k+1)
      (fun _ _ t => hn.1 ((not_cliqueFree_iff_top_isContained _).mp t.not_cliqueFree))
      (fun _ _ t => hn.2 ((not_cliqueFree_iff_top_isContained _).mp t.not_cliqueFree))
    simp at h
  exact hs.imp hc.trans id

private theorem embed_mono {C : Finset V} {n r : ℕ} (hc : C.card = n)
    (e : ↥C ↪ Fin r) {B : SimpleGraph (Fin r)}
    (hedge : ∀ i j, i ≠ j → B.Adj (e i) (e j)) :
    (completeGraph (Fin n)).IsContained B := by
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans hc)).symm
  exact ⟨{ toHom := { toFun := fun i => e (f i)
                      map_rel' := fun h => hedge _ _ (f.injective.ne h) }
           injective' := e.injective.comp f.injective }⟩

theorem build_core (hk : 0 < k) (H : Finset V) (hcard : H.card = coreBound k)
    [Fintype V] : ∃ G : SimpleGraph V, Protected G k H univ := by
  classical
  obtain ⟨B, hr, hb⟩ : ∃ B : SimpleGraph (Fin (coreBound k)),
      ¬ (completeGraph (Fin k)).IsContained B ∧
      ¬ (completeGraph (Fin (k+1))).IsContained Bᶜ := by
    by_contra h
    have bad : classicalRamsey k (k+1) ≤ coreBound k := by
      unfold classicalRamsey graphRamsey
      apply Nat.sInf_le
      intro G
      apply or_iff_not_imp_left.mpr
      exact fun hn => by_contradiction fun hn2 => h ⟨G,hn,hn2⟩
    unfold coreBound at bad
    have := off_pos hk
    omega
  let f := Fintype.equivFinOfCardEq ((Fintype.card_coe H).trans hcard)
  let rel (x z : V) : Prop :=
    if hx : x ∈ H then (if hz : z ∈ H then B.Adj (f ⟨x,hx⟩) (f ⟨z,hz⟩) else True)
    else z ∈ H
  let G : SimpleGraph V :=
    { Adj := rel
      symm := ⟨by
        intro x z
        by_cases hx : x ∈ H <;> by_cases hz : z ∈ H <;> simp [rel,hx,hz]
        exact Adj.symm⟩
      loopless := ⟨by
        intro x
        by_cases hx : x ∈ H <;> simp [rel,hx]⟩ }
  let emb (D : Finset V) (hs : D ⊆ H) : ↥D ↪ Fin (coreBound k) :=
    (Function.Embedding.subtypeMap (Function.Embedding.refl V)
      (fun _ ha => hs ha)).trans f.toEmbedding
  have adj {D : Finset V} (hs : D ⊆ H) (i j : ↥D) :
      G.Adj i j ↔ B.Adj (emb D hs i) (emb D hs j) := by
    change rel _ _ ↔ _
    simp only [rel,dif_pos (hs i.2),dif_pos (hs j.2)]
    rfl
  refine ⟨G,?_⟩
  intro C _ hhit hmono
  obtain ⟨x,hx,hxH⟩ := hhit
  rcases hmono with hc | hc
  · obtain ⟨D,hd,hsz⟩ : ∃ D : Finset V, D ⊆ C ∧ D ⊆ H ∧ D.card = k := by
      by_cases hs : C ⊆ H
      · exact ⟨C.erase x,erase_subset _ _,(erase_subset _ _).trans hs,
          by rw [card_erase_of_mem hx, hc.card_eq]; omega⟩
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hs
      refine ⟨C.erase v,erase_subset _ _,?_,by rw [card_erase_of_mem hv,hc.card_eq]; omega⟩
      intro u hu
      have ha := hc.isClique hv (mem_of_mem_erase hu) (mem_erase.mp hu).1.symm
      change rel v u at ha
      simpa only [rel,dif_neg hv'] using ha
    apply hr
    apply embed_mono hsz.2 (emb D hsz.1)
    intro i j hij
    exact (adj hsz.1 i j).mp (hc.isClique (hd i.2) (hd j.2) (fun e => hij (Subtype.ext e)))
  · have hs : C ⊆ H := by
      intro v hv
      by_contra hn
      have hne : v ≠ x := fun h => hn (h ▸ hxH)
      have hn' := ((compl_adj _ _ _).mp (hc.isClique hv hx hne)).2
      apply hn'
      change rel v x
      simp only [rel,dif_neg hn,hxH]
    apply hb
    apply embed_mono hc.card_eq (emb C hs)
    intro i j hij
    rw [compl_adj]
    refine ⟨(emb C hs).injective.ne hij,?_⟩
    rw [← adj hs]
    exact ((compl_adj _ _ _).mp (hc.isClique i.2 j.2 (fun e => hij (Subtype.ext e)))).2

end RamseyGrowth
