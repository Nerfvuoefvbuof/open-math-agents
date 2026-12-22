import Recurring

/-!
The equal-copy case of Xu, Xie and Radziszowski, Construction 1 and Theorem 2.
https://www.cs.rit.edu/~spr/PUBL/paper45.pdf
The first color has budget k, the second has budget p.
-/
open SimpleGraph Finset

namespace RamseyGrowth
variable {V : Type} {G : SimpleGraph V} {k p : ℕ}

def overlap (G : SimpleGraph V) (S : Finset V) : SimpleGraph (V ⊕ V ⊕ V) where
  Adj i j := match i,j with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr (.inl y) => x = y ∧ x ∈ S
    | .inl x, .inr (.inr y) => G.Adj x y
    | .inr (.inl x), .inl y => y = x ∧ y ∈ S
    | .inr (.inl x), .inr (.inl y) => G.Adj x y
    | .inr (.inl x), .inr (.inr y) => G.Adj x y
    | .inr (.inr x), .inl y => G.Adj x y
    | .inr (.inr x), .inr (.inl y) => G.Adj x y
    | .inr (.inr x), .inr (.inr y) => G.Adj x y
  symm := ⟨by
    rintro (x|x|x) (y|y|y) h <;> first | exact h | exact Adj.symm h⟩
  loopless := ⟨by rintro (x|x|x) <;> simp⟩

theorem clique_cap {C : Finset V} (hc : G.IsClique (C : Set V))
    (ng : ∀ T, ¬G.IsNClique k T) : C.card < k := by
  by_contra! h
  obtain ⟨T,hs,sz⟩ := exists_subset_card_eq h
  exact ng T ⟨hc.subset (fun _ h' => hs h'),sz⟩

private theorem bundle [DecidableEq V] {A C : Finset V}
    (a : G.IsClique (A : Set V)) (c : G.IsClique (C : Set V))
    (e : ∀ x ∈ A, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    G.IsClique ↑(A ∪ C) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with g|g <;> rcases mem_union.mp hy with h|h
  · exact a g h ne
  · exact e _ g _ h ne
  · exact (e _ h _ g ne.symm).symm
  · exact c g h ne

theorem overlap_first {S : Finset V} {T : Finset (V ⊕ V ⊕ V)}
    (ng : ∀ A, ¬ G.IsNClique k A) (small : ∀ A : Finset V, A ⊆ S →
      G.IsClique (A : Set V) → A.card + 1 < k)
    (hs : T.toRight.toRight ⊆ S) (ht : (overlap G S).IsClique (T : Set (V ⊕ V ⊕ V))) :
    T.card < k := by
  classical
  let A := T.toLeft
  let B := T.toRight.toLeft
  let C := T.toRight.toRight
  have sz : T.card = A.card + (B.card+C.card) := by
    unfold A B C
    rw [card_toLeft_add_card_toRight,card_toLeft_add_card_toRight]
  have ha : G.IsClique (A : Set V) :=
    fun _ hx _ hy h => ht (mem_toLeft.mp hx) (mem_toLeft.mp hy) (by simpa using h)
  have hb : G.IsClique (B : Set V) :=
    fun _ hx _ hy h => ht (mem_toRight.mp (mem_toLeft.mp hx))
      (mem_toRight.mp (mem_toLeft.mp hy)) (by simpa using h)
  have hc : G.IsClique (C : Set V) :=
    fun _ hx _ hy h => ht (mem_toRight.mp (mem_toRight.mp hx))
      (mem_toRight.mp (mem_toRight.mp hy)) (by simpa using h)
  have ac : ∀ x ∈ A, ∀ y ∈ C, G.Adj x y :=
    fun _ hx _ hy => ht (mem_toLeft.mp hx) (mem_toRight.mp (mem_toRight.mp hy)) (by simp)
  have bc : ∀ x ∈ B, ∀ y ∈ C, G.Adj x y :=
    fun _ hx _ hy => ht (mem_toRight.mp (mem_toLeft.mp hx))
      (mem_toRight.mp (mem_toRight.mp hy)) (by simp)
  have ab : ∀ x ∈ A, ∀ y ∈ B, x=y ∧ x ∈ S :=
    fun _ hx _ hy => ht (mem_toLeft.mp hx) (mem_toRight.mp (mem_toLeft.mp hy)) (by simp)
  have gac := bundle ha hc (fun x hx y hy _ => ac x hx y hy)
  have gbc := bundle hb hc (fun x hx y hy _ => bc x hx y hy)
  have sa : (A∪C).card = A.card+C.card :=
    card_union_of_disjoint (disjoint_left.mpr fun x hx hy => (ac x hx x hy).ne rfl)
  have sb : (B∪C).card = B.card+C.card :=
    card_union_of_disjoint (disjoint_left.mpr fun x hx hy => (bc x hx x hy).ne rfl)
  by_cases a : A.Nonempty
  · by_cases b : B.Nonempty
    · obtain ⟨x,hx⟩ := a
      obtain ⟨y,hy⟩ := b
      have one : B.card ≤ 1 :=
        card_le_one.mpr fun z hz v hv => (ab x hx z hz).1.symm.trans (ab x hx v hv).1
      have sub : A ⊆ S := fun _ h => (ab _ h _ hy).2
      have bound := small (A∪C) (union_subset sub hs) gac
      omega
    · have : B.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp b)
      have := clique_cap gac ng
      omega
  · have : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp a)
    have := clique_cap gbc ng
    omega

theorem overlap_second {S U : Finset V} {T : Finset (V ⊕ V ⊕ V)}
    (ng : ∀ A : Finset V, A ⊆ U → ¬ Gᶜ.IsNClique p A)
    (sa : T.toLeft ⊆ U) (sb : T.toRight.toLeft ⊆ U) (su : S ⊆ U)
    (hs : T.toRight.toRight ⊆ S) (ht : (overlap G S)ᶜ.IsClique (T : Set (V ⊕ V ⊕ V))) :
    T.card ≤ 2*(p-1) := by
  classical
  let A := T.toLeft
  let B := T.toRight.toLeft
  let C := T.toRight.toRight
  have sz : T.card = A.card + (B.card+C.card) := by
    unfold A B C
    rw [card_toLeft_add_card_toRight,card_toLeft_add_card_toRight]
  have ha : Gᶜ.IsClique (A : Set V) := by
    intro x hx y hy h
    simpa [compl_adj,overlap] using ht (mem_toLeft.mp hx) (mem_toLeft.mp hy) (by simp [h])
  have hb : Gᶜ.IsClique (B : Set V) := by
    intro x hx y hy h
    simpa [compl_adj,overlap] using ht (mem_toRight.mp (mem_toLeft.mp hx))
      (mem_toRight.mp (mem_toLeft.mp hy)) (by simp [h])
  have hc : Gᶜ.IsClique (C : Set V) := by
    intro x hx y hy h
    simpa [compl_adj,overlap] using ht (mem_toRight.mp (mem_toRight.mp hx))
      (mem_toRight.mp (mem_toRight.mp hy)) (by simp [h])
  have ac : ∀ x ∈ A, ∀ y ∈ C, x ≠ y → Gᶜ.Adj x y := by
    intro x hx y hy ne
    exact (compl_adj _ _ _).mpr ⟨ne,((compl_adj _ _ _).mp
      (ht (mem_toLeft.mp hx) (mem_toRight.mp (mem_toRight.mp hy)) (by simp))).2⟩
  have bc : ∀ x ∈ B, ∀ y ∈ C, x ≠ y → Gᶜ.Adj x y := by
    intro x hx y hy ne
    exact (compl_adj _ _ _).mpr ⟨ne,((compl_adj _ _ _).mp
      (ht (mem_toRight.mp (mem_toLeft.mp hx)) (mem_toRight.mp (mem_toRight.mp hy)) (by simp))).2⟩
  have triple : Disjoint (A ∩ C) (B ∩ C) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((compl_adj _ _ _).mp (ht (mem_toLeft.mp (mem_inter.mp hi).1)
      (mem_toRight.mp (mem_toLeft.mp (mem_inter.mp hj).1)) (by simp))).2 ⟨rfl,hs (mem_inter.mp hi).2⟩
  have bound {X : Finset V} (hX : X ⊆ U) (hx : Gᶜ.IsClique (X : Set V)) : X.card < p := by
    by_contra! h
    obtain ⟨R,hR,hr⟩ := exists_subset_card_eq h
    exact ng R (hR.trans hX) ⟨hx.subset (fun _ ht' => hR ht'),hr⟩
  have u := bound (union_subset sa (hs.trans su)) (bundle ha hc ac)
  have v := bound (union_subset sb (hs.trans su)) (bundle hb hc bc)
  have size := card_le_card (show (A∩C) ∪ (B∩C) ⊆ C from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint triple] at size
  change (A∪C).card < p at u
  change (B∪C).card < p at v
  have s1 := card_union_add_card_inter A C
  have s2 := card_union_add_card_inter B C
  omega

theorem overlap_bound (U S : Finset V) (su : S ⊆ U)
    (ng : ∀ A, ¬ G.IsNClique k A) (nb : ∀ A : Finset V, A ⊆ U → ¬ Gᶜ.IsNClique p A)
    (small : ∀ A : Finset V, A ⊆ S → G.IsClique (A : Set V) → A.card + 1 < k)
    (hp : 2*(p-1)<k) :
    2*U.card + S.card < diagonalRamsey k := by
  let X := U.disjSum (U.disjSum S)
  have sub (T : Finset (V ⊕ V ⊕ V)) (h : T ⊆ X) : T.toRight.toRight ⊆ S := by
    simpa [X] using toRight_subset_toRight (toRight_subset_toRight h)
  have cap : X.card < diagonalRamsey k := by
    apply diagonal_cap (overlap G S)
    · intro T h hc
      exact (overlap_first ng small (sub T h) hc.isClique).ne hc.card_eq
    · intro T h hc
      have sa : T.toLeft ⊆ U := by simpa [X] using toLeft_subset_toLeft h
      have sb : T.toRight.toLeft ⊆ U := by
        simpa [X] using toLeft_subset_toLeft (toRight_subset_toRight h)
      have := overlap_second nb sa sb su (sub T h) hc.isClique
      rw [hc.card_eq] at this
      omega
  simpa [X,two_mul,add_assoc] using cap

end RamseyGrowth
