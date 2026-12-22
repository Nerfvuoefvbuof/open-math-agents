import Critical

/-! A second threshold from taking multiple disjoint copies in one color. -/
open SimpleGraph Finset
noncomputable section
namespace RamseyGrowth

variable {V : Type} {j k d : ℕ} {G : SimpleGraph V}

theorem join_bound (hj : 0 < j) (hk : 0 < k) (hd : d*(j-1) < k) :
    d * (classicalRamsey j k - 1) < diagonalRamsey k := by
  classical
  let r := classicalRamsey j k - 1
  have pos : 0 < classicalRamsey j k := by
    change (∅ : Finset Unit).card < _
    apply off_cap ⊥ <;> intro T h hc <;> have := card_le_card h <;>
      rw [hc.card_eq, card_empty] at this <;> omega
  obtain ⟨B,hr,hb⟩ : ∃ B : SimpleGraph (Fin r),
      ¬ (completeGraph (Fin j)).IsContained B ∧
      ¬ (completeGraph (Fin k)).IsContained Bᶜ := by
    by_contra hn
    have bad : classicalRamsey j k ≤ r := by
      unfold classicalRamsey graphRamsey
      apply Nat.sInf_le
      intro H
      apply or_iff_not_imp_left.mpr
      exact fun h => by_contradiction fun h' => hn ⟨H,h,h'⟩
    unfold r at bad
    omega
  let A : SimpleGraph (Fin d × Fin r) :=
    { Adj := fun x y => x.1 ≠ y.1 ∨ B.Adj x.2 y.2
      symm := ⟨fun _ _ h => h.imp Ne.symm Adj.symm⟩
      loopless := ⟨by intro a; simp⟩ }
  let f (i : Fin d) : Fin r ↪ (Fin d × Fin r) :=
    ⟨fun z => (i,z), fun _ _ h => (Prod.mk.inj h).2⟩
  have cap : (univ : Finset (Fin d × Fin r)).card < diagonalRamsey k := by
    apply diagonal_cap A
    · intro C _ hc
      let D (i : Fin d) := univ.filter fun a : Fin r => (i,a) ∈ C
      have bound (i : Fin d) : (D i).card ≤ j-1 := by
        by_contra! h
        obtain ⟨T,hT,hs⟩ := exists_subset_card_eq (show j ≤ (D i).card by omega)
        apply hr
        apply (not_cliqueFree_iff_top_isContained _).mp
        suffices B.IsNClique j T from this.not_cliqueFree
        refine ⟨?_,hs⟩
        intro a ha b hb' hab
        have e : A.Adj (i,a) (i,b) := hc.isClique
          (mem_filter.mp (hT ha)).2 (mem_filter.mp (hT hb')).2 (by simp [hab])
        exact e.resolve_left (not_not.mpr rfl)
      have sub : C ⊆ univ.biUnion (fun i => (D i).map (f i)) := by
        rintro ⟨i,a⟩ h
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr
          ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
      have total : C.card ≤ d*(j-1) := by
        refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
        simpa using sum_le_sum (s := univ) (fun i _ => show
          ((D i).map (f i)).card ≤ j-1 by rw [card_map]; exact bound i)
      rw [hc.card_eq] at total
      omega
    · intro C _ hc
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by rw [hc.card_eq]; exact hk)
      have same (a : Fin d × Fin r) (ha : a ∈ C) : a.1 = x.1 := by
        by_contra hn
        have hne : a ≠ x := fun e => hn (congrArg Prod.fst e)
        exact ((compl_adj _ _ _).mp (hc.isClique ha hx hne)).2 (Or.inl hn)
      let D := univ.filter fun a : Fin r => (x.1,a) ∈ C
      have sub : C ⊆ D.map (f x.1) := by
        intro a ha
        have e : (x.1,a.2) = a := Prod.ext (same a ha).symm rfl
        exact mem_map.mpr ⟨a.2,mem_filter.mpr ⟨mem_univ _,e.symm ▸ ha⟩,e⟩
      have size := card_le_card sub
      rw [card_map,hc.card_eq] at size
      obtain ⟨T,hT,hs⟩ := exists_subset_card_eq size
      apply hb
      apply (not_cliqueFree_iff_top_isContained _).mp
      suffices Bᶜ.IsNClique k T from this.not_cliqueFree
      refine ⟨?_,hs⟩
      intro a ha b hb' hab
      have e : Aᶜ.Adj (x.1,a) (x.1,b) := hc.isClique
        (mem_filter.mp (hT ha)).2 (mem_filter.mp (hT hb')).2 (by simp [hab])
      exact (compl_adj _ _ _).mpr ⟨hab, fun h => ((compl_adj _ _ _).mp e).2 (.inr h)⟩
  simpa [r] using cap

theorem small_neighborhoods (hg : Avoids G k)
    {H Y : Finset V} (hp : Protected G j H Y) (sub : H ⊆ Y) (h : H.Nonempty) :
    Y.card ≤ 2*(classicalRamsey j k - 1) + 1 := by
  classical
  obtain ⟨x,hx⟩ := h
  let S := Y.erase x
  let A := S.filter (G.Adj x)
  let B := S.filter (fun v => ¬ G.Adj x v)
  have ha : A.card < classicalRamsey j k := by
    apply off_cap G
    · intro C hC ht
      apply hp (insert x C) (insert_subset (sub hx)
        (hC.trans ((filter_subset _ _).trans (erase_subset _ _)))) ⟨x,mem_insert_self _ _,hx⟩
      exact .inl (ht.insert (fun _ hu => (mem_filter.mp (hC hu)).2))
    · exact fun C _ => hg.2 C
  have hb : B.card < classicalRamsey j k := by
    apply off_cap Gᶜ
    · intro C hC ht
      apply hp (insert x C) (insert_subset (sub hx)
        (hC.trans ((filter_subset _ _).trans (erase_subset _ _)))) ⟨x,mem_insert_self _ _,hx⟩
      right
      apply ht.insert
      intro u hu
      have hv := mem_filter.mp (hC hu)
      exact (compl_adj _ _ _).mpr ⟨(mem_erase.mp hv.1).1.symm,hv.2⟩
    · rw [compl_compl]
      exact fun C _ => hg.1 C
  have eq : A.card + B.card + 1 = Y.card := by
    unfold A B S
    rw [card_filter_add_card_filter_not,card_erase_add_one (sub hx)]
  omega

end RamseyGrowth
