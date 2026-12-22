import Resilience

/-! Every nontrivial cut in a sufficiently large surviving set is crossed. -/
open Finset SimpleGraph
namespace RamseyGrowth

variable {V : Type} {G : SimpleGraph V} {k j : ℕ}

private theorem meet_cut {Y A T : Finset V} {o : V → V}
    (hj : 2 ≤ j) (hs : T ⊆ Y) (ht : G.IsNClique j T)
    (inside : ∀ x ∈ Y, o x ∈ Y)
    (opp : ∀ x, o x ∈ A ↔ x ∉ A)
    (same : ∀ x z, (x ∈ A ↔ z ∈ A) → o x = o z)
    (adj : ∀ x ∈ T, G.Adj (o x) x) :
    ∃ C : Finset V, C ⊆ Y ∧ (∃ x ∈ C, x ∈ A) ∧ (∃ y ∈ C, y ∉ A) ∧ G.IsNClique j C := by
  classical
  by_cases cut : (∃ x ∈ T, x ∈ A) ∧ (∃ y ∈ T, y ∉ A)
  · exact ⟨T,hs,cut.1,cut.2,ht⟩
  have sz := ht.card_eq
  obtain ⟨D,hd,hdc⟩ := exists_subset_card_eq (show j-1 ≤ T.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
  have step : G.IsNClique (j-1) D := ⟨ht.isClique.subset hd,hdc⟩
  have full : G.IsNClique j (insert (o v) D) := by
    have conn : ∀ z ∈ D, G.Adj (o v) z := by
      intro z hz
      have eq : v ∈ A ↔ z ∈ A := ⟨fun h => by
        by_contra hn
        exact cut ⟨⟨v,hd hv,h⟩,⟨z,hd hz,hn⟩⟩, fun h => by
        by_contra hn
        exact cut ⟨⟨z,hd hz,h⟩,⟨v,hd hv,hn⟩⟩⟩
      rw [same v z eq]
      exact adj z (hd hz)
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using (step.insert conn)
  refine ⟨_,insert_subset (inside v (hs (hd hv))) (hd.trans hs),?_,?_,full⟩
  · by_cases h : v ∈ A
    · exact ⟨v,mem_insert_of_mem hv,h⟩
    exact ⟨o v,mem_insert_self _ _,(opp v).mpr h⟩
  · by_cases h : v ∈ A
    · exact ⟨o v,mem_insert_self _ _,fun f => (opp v).mp f h⟩
    exact ⟨v,mem_insert_of_mem hv,h⟩

theorem crossing (hg : Avoids G k) (hj : 2 ≤ j) (half : 2*(j-1)<k)
    {Y A : Finset V} (hs : A ⊆ Y) (hne : A.Nonempty) (hother : ∃ y ∈ Y, y ∉ A)
    (big : 5*(diagonalRamsey k-1)<6*Y.card) :
    ∃ C : Finset V, C ⊆ Y ∧ (∃ x ∈ C, x ∈ A) ∧ (∃ y ∈ C, y ∉ A) ∧
      (G.IsNClique j C ∨ Gᶜ.IsNClique j C) := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hya⟩ := hother
  let o : V → V := fun z => if z ∈ A then y else x
  have inside : ∀ z ∈ Y, o z ∈ Y := by
    intro z _
    unfold o
    split
    · exact hy
    exact hs hx
  have opp : ∀ z, o z ∈ A ↔ z ∉ A := by
    intro z
    by_cases h : z ∈ A <;> simp [o,h,hya,hx]
  have same : ∀ v z, (v ∈ A ↔ z ∈ A) → o v = o z := by
    intro v z hz
    simp [o,hz]
  let R := Y.filter (fun z => G.Adj (o z) z)
  let B := Y.filter (fun z => ¬G.Adj (o z) z)
  have sz : R.card+B.card = Y.card := card_filter_add_card_filter_not _
  have dis : Disjoint R B :=
    Finset.disjoint_left.mpr fun _ hR hB => (mem_filter.mp hB).2 (mem_filter.mp hR).2
  by_contra h
  have r (C : Finset V) (hc : C ⊆ R) (ht : G.IsNClique j C) : False := by
    obtain ⟨D,s,a,b,e⟩ := meet_cut hj (hc.trans (filter_subset _ _)) ht inside opp same
      (fun _ hz => (mem_filter.mp (hc hz)).2)
    exact h ⟨D,s,a,b,.inl e⟩
  have b (C : Finset V) (hc : C ⊆ B) (ht : Gᶜ.IsNClique j C) : False := by
    have conn : ∀ z ∈ C, Gᶜ.Adj (o z) z := by
      intro z hz
      refine (compl_adj _ _ _).mpr ⟨?_,(mem_filter.mp (hc hz)).2⟩
      intro e
      have ho := opp z
      rw [e] at ho
      tauto
    obtain ⟨D,s,a,b',e⟩ := meet_cut hj (hc.trans (filter_subset _ _)) ht inside opp same conn
    exact h ⟨D,s,a,b',.inr e⟩
  have limit := cross_limit hg R B dis r b half
  omega

end RamseyGrowth
