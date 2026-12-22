import ManyCopies

/-! A small clique of protected vertices bounds the whole ambient set. -/

open SimpleGraph Finset
namespace RamseyGrowth

variable {V : Type} {G : SimpleGraph V} {k j q w : ℕ} {H Y : Finset V}

private theorem glue_sets [DecidableEq V] {S T : Finset V} (hs : G.IsNClique q S)
    (ht : G.IsNClique w T) (cross : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) :
    G.IsNClique (q+w) (S ∪ T) := by
  have dis : Disjoint S T := disjoint_left.mpr fun x hx hy => (cross x hx x hy).ne rfl
  refine ⟨?_,by rw [card_union_of_disjoint dis,hs.card_eq,ht.card_eq]⟩
  intro x hx y hy ne
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with l|l
  · exact hs.isClique h l ne
  · exact cross x h y l
  · exact (cross y l x h).symm
  · exact ht.isClique h l ne

theorem protected_one_color (hg : Avoids G k) (hp : Protected G j H Y)
    (sub : H ⊆ Y) (hq : 0 < q) (he : q+w=j+1)
    {S : Finset V} (hS : S ⊆ H) (cs : G.IsNClique q S) :
    Y.card ≤ (classicalRamsey j k - 1) + (classicalRamsey w k - 1) + q + q*diagonalRamsey j := by
  classical
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by rwa [cs.card_eq])
  let A := Y.filter (fun y => ∀ x ∈ S, G.Adj x y)
  let B := Y.filter (Gᶜ.Adj u)
  let D (x : V) := Y.filter (fun y => G.Adj u y ∧ Gᶜ.Adj x y)
  have ha : A.card < classicalRamsey w k := by
    apply off_cap G
    · intro T hT ct
      have join := glue_sets cs ct (fun x hx y hy => (mem_filter.mp (hT hy)).2 x hx)
      rw [he] at join
      exact hp _ (union_subset (hS.trans sub) (hT.trans (filter_subset _ _)))
        ⟨u,mem_union_left _ hu,hS hu⟩ (.inl join)
    · exact fun T _ => hg.2 T
  have hb : B.card < classicalRamsey j k := by
    apply off_cap Gᶜ
    · intro T hT ct
      exact hp (insert u T) (insert_subset (sub (hS hu)) (hT.trans (filter_subset _ _)))
        ⟨u,mem_insert_self _ _,hS hu⟩
        (.inr (ct.insert fun y hy => (mem_filter.mp (hT hy)).2))
    · rw [compl_compl]
      exact fun T _ => hg.1 T
  have hd (x) (hx : x ∈ S) : (D x).card ≤ diagonalRamsey j := by
    apply le_of_lt
    apply diagonal_cap G
    · intro T hT ct
      exact hp (insert u T) (insert_subset (sub (hS hu)) (hT.trans (filter_subset _ _)))
        ⟨u,mem_insert_self _ _,hS hu⟩
        (.inl (ct.insert fun y hy => (mem_filter.mp (hT hy)).2.1))
    · intro T hT ct
      exact hp (insert x T) (insert_subset (sub (hS hx)) (hT.trans (filter_subset _ _)))
        ⟨x,mem_insert_self _ _,hS hx⟩
        (.inr (ct.insert fun y hy => (mem_filter.mp (hT hy)).2.2))
  have bound : (S.biUnion D).card ≤ q*diagonalRamsey j := by
    apply card_biUnion_le.trans
    simpa [cs.card_eq] using sum_le_sum hd
  have cover : Y ⊆ (B ∪ A) ∪ (S ∪ S.biUnion D) := by
    intro y hy
    by_cases h : y ∈ S
    · exact mem_union_right _ (mem_union_left _ h)
    have neq (x) (hx : x ∈ S) : x ≠ y := fun e => h (e ▸ hx)
    by_cases hue : G.Adj u y
    · by_cases e : ∀ x ∈ S, G.Adj x y
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,e⟩))
      push Not at e
      obtain ⟨x,hx,hn⟩ := e
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨hy,hue,(compl_adj _ _ _).mpr ⟨neq x hx,hn⟩⟩⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hy,(compl_adj _ _ _).mpr ⟨neq u hu,hue⟩⟩))
  have e := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [cs.card_eq] at e
  omega

theorem protected_cut (hg : Avoids G k) (hp : Protected G j H Y)
    (sub : H ⊆ Y) (hq : 0 < q) (he : q+w=j+1)
    (big : (classicalRamsey j k - 1) + (classicalRamsey w k - 1) + q +
      q*diagonalRamsey j < Y.card) : H.card < diagonalRamsey q := by
  apply diagonal_cap G
  · exact fun S hS cs => big.not_ge (protected_one_color hg hp sub hq he hS cs)
  have hg' : Avoids Gᶜ k := ⟨hg.2,by rw [compl_compl]; exact hg.1⟩
  have hp' : Protected Gᶜ j H Y := by
    intro C hs h
    rw [compl_compl, or_comm]
    exact hp C hs h
  exact fun S hS cs => big.not_ge (protected_one_color hg' hp' sub hq he hS cs)

theorem protected_six (hg : Avoids G k) (hp : Protected G j H Y)
    (sub : H ⊆ Y) (hj : 0 < j) (hq : 0 < q) (hw : 0 < w) (he : q+w=j+1)
    (h2 : 2*(j-1)<k) (h3 : 3*(w-1)<k)
    (big : 5*(diagonalRamsey k - 1) + 6*(q+q*diagonalRamsey j) < 6*Y.card) :
    H.card < diagonalRamsey q := by
  have hA := join_bound hj (by omega : 0 < k) h2
  have hB := join_bound hw (by omega : 0 < k) h3
  apply protected_cut hg hp sub hq he
  omega

end RamseyGrowth
