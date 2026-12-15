import PathFamily
import GridFailure

/-!
# A short path witnessing a multiple hit on the planted coordinates

Choose two distinct hit coordinates and a shortest walk between them
in the intersecting family. Removing unnecessary segments shows that
the walk has no repeated hyperedges or chords. The final link is
different from the second hit coordinate, giving a codegree step.
-/

namespace Erdos77Bounds
open Finset

variable {V ι : Type*} [DecidableEq V] {I J : Finset ι} {E : ι → Finset V}
  {R T : Finset V} {x z : V} {n m H M : ℕ} {y : Grid V M}

private def joinsVars (J : Finset ι) (E : ι → Finset V) (x z : V) (n : ℕ) : Prop :=
  ∃ f : ℕ → ι, (∀ j, j ≤ n → f j ∈ J) ∧
    (∀ j, j < n → (E (f j) ∩ E (f (j+1))).Nonempty) ∧
    x ∈ E (f 0) ∧ z ∈ E (f n)

private theorem exists_join (hl : linkedCliques E J)
    (hx : x ∈ J.biUnion E) (hz : z ∈ J.biUnion E) : ∃ n, joinsVars J E x z n := by
  let P (i : ι) := ∃ (n : ℕ) (f : ℕ → ι), (∀ j, j ≤ n → f j ∈ J) ∧
    (∀ j, j < n → (E (f j) ∩ E (f (j+1))).Nonempty) ∧ x ∈ E (f 0) ∧ f n = i
  have hnext (i : ι) (_ : i ∈ J) (j : ι) (hj : j ∈ J)
      (hadj : (E i ∩ E j).Nonempty) (hi : P i) : P j := by
    obtain ⟨n,f,hf,ha,hx,rfl⟩ := hi
    let g (k : ℕ) := if k ≤ n then f k else j
    refine ⟨n+1,g,?_,?_,by simpa [g] using hx,if_neg (by omega)⟩
    · intro k _
      unfold g
      split
      · exact hf _ (by assumption)
      exact hj
    · intro k hk
      unfold g
      rw [if_pos (by omega : k ≤ n)]
      split
      · exact ha _ (by omega)
      obtain rfl : k = n := by omega
      exact hadj
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hzj⟩ := mem_biUnion.mp hz
  have hiP : P i := ⟨0,fun _ => i,fun _ _ => hi,fun _ h => by omega,hxi,rfl⟩
  obtain ⟨n,f,hf,ha,hx,rfl⟩ := hl P hnext i hi hiP j hj
  exact ⟨n,f,hf,ha,hx,hzj⟩

/-- Delete k steps immediately after i. At the join one either needs
one new adjacency, or a certificate that the new endpoint contains z. -/
private theorem shortcut {f : ℕ → ι} (hf : ∀ j, j ≤ n → f j ∈ J)
    (ha : ∀ j, j < n → (E (f j) ∩ E (f (j+1))).Nonempty)
    (hx : x ∈ E (f 0)) (hz : z ∈ E (f n)) (i k : ℕ) (hi : i+k ≤ n)
    (he : i+k = n → z ∈ E (f i))
    (hlink : i+k < n → (E (f i) ∩ E (f (i+k+1))).Nonempty) :
    joinsVars J E x z (n-k) := by
  let g (j : ℕ) := if j ≤ i then f j else f (j+k)
  refine ⟨g, ?_, ?_, by simpa [g] using hx, ?_⟩
  · intro j hj
    unfold g
    split <;> exact hf _ (by omega)
  · intro j hj
    unfold g
    by_cases hji : j < i
    · rw [if_pos hji.le, if_pos (show j+1 ≤ i from hji)]
      exact ha j (by omega)
    by_cases heq : j = i
    · subst j
      rw [if_pos le_rfl, if_neg (by omega : ¬ i+1 ≤ i), show i+1+k = i+k+1 by omega]
      exact hlink (by omega)
    rw [if_neg (by omega : ¬ j ≤ i), if_neg (by omega : ¬ j+1 ≤ i),
      show j+1+k = j+k+1 by omega]
    exact ha (j+k) (by omega)
  · unfold g
    split
    · rw [show n-k = i by omega]
      exact he (by omega)
    rwa [Nat.sub_add_cancel (by omega : k ≤ n)]

private theorem shortest_join (hl : linkedCliques E J)
    (hx : x ∈ J.biUnion E) (hz : z ∈ J.biUnion E) :
    ∃ (n : ℕ) (f : ℕ → ι), (∀ j, j ≤ n → f j ∈ J) ∧
      (∀ j, j < n → (E (f j) ∩ E (f (j+1))).Nonempty) ∧ x ∈ E (f 0) ∧ z ∈ E (f n) ∧
      (∀ i j, i < j → j ≤ n → f i ≠ f j) ∧
      (∀ i j, i+1 < j → j ≤ n → Disjoint (E (f i)) (E (f j))) ∧
      (∀ i, i < n → z ∉ E (f i)) := by
  classical
  have h := exists_join hl hx hz
  let n := Nat.find h
  obtain ⟨f,hf,ha,hx',hz'⟩ : joinsVars J E x z n := Nat.find_spec h
  have hno (i k : ℕ) (hk : 0 < k) (hi : i+k ≤ n)
      (he : i+k = n → z ∈ E (f i))
      (hlink : i+k < n → (E (f i) ∩ E (f (i+k+1))).Nonempty) : False :=
    Nat.find_min h (show n-k < n by omega) (shortcut hf ha hx' hz' i k hi he hlink)
  refine ⟨n,f,hf,ha,hx',hz',?_,?_,?_⟩
  · intro i j hij hj heq
    apply hno i (j-i) (by omega) (by omega)
    · intro he
      rw [heq, show j = n by omega]
      exact hz'
    · intro he
      rw [heq, Nat.add_sub_of_le hij.le]
      exact ha _ (by omega)
  · intro i j hij hj
    by_contra hhit
    apply hno i (j-i-1) (by omega) (by omega) (fun h => by omega)
    intro _
    rw [show i+(j-i-1)+1 = j by omega]
    exact not_disjoint_iff_nonempty_inter.mp hhit
  · intro i hi hz''
    exact hno i (n-i) (by omega) (by omega) (fun _ => hz'') (fun h => by omega)

variable [DecidableEq ι]

private theorem path_support_lower (f : ℕ → ι) (hf : ∀ j, j ≤ n → (E (f j)).card = m)
    (hR : ∀ j, j ≤ n → (E (f j) ∩ R).card ≤ 1)
    (hpair : ∀ j, j < n → (E (f (j+1)) ∩ E (f j)).card ≤ 1)
    (hfar : ∀ i j, i+1 < j → j ≤ n → Disjoint (E (f i)) (E (f j))) :
    (n+1)*(m-2) ≤ (((range (n+1)).image f).biUnion E \ R).card := by
  by_cases hm : m ≤ 2
  · simp [Nat.sub_eq_zero_of_le hm]
  let W (k : ℕ) := ((range k).image f).biUnion E
  have hmeet (k : ℕ) (hk : k ≤ n) : (E (f k) ∩ W k).card ≤ 1 := by
    cases k with
    | zero => simp [W]
    | succ k =>
      refine le_trans (card_le_card ?_) (hpair k hk)
      intro x hx
      obtain ⟨hxk,hxW⟩ := mem_inter.mp hx
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hxW
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hj' := mem_range.mp hj
      by_cases he : j = k
      · exact mem_inter.mpr ⟨hxk,he ▸ hxi⟩
      exact (disjoint_left.mp (hfar j (k+1) (by omega) hk) hxi hxk).elim
  have bound (k : ℕ) (hk : k ≤ n+1) : k*(m-2) ≤ (W k \ R).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ n := by omega
      have hprev := ih (by omega)
      have h1 := card_sdiff_add_card_inter (E (f k)) R
      rw [hf k hk'] at h1
      have h2 := hR k hk'
      have h3 : ((E (f k) \ R) ∩ (W k \ R)).card ≤ 1 := by
        refine le_trans (card_le_card ?_) (hmeet k hk')
        intro x hx
        obtain ⟨ha,hb⟩ := mem_inter.mp hx
        exact mem_inter.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩
      have h4 := card_union_add_card_inter (E (f k) \ R) (W k \ R)
      have hs : W (k+1) = E (f k) ∪ W k := by
        unfold W
        rw [range_add_one, image_insert, biUnion_insert]
      rw [hs, union_sdiff_distrib, Nat.succ_mul]
      omega
  exact bound _ le_rfl

/-- A multiple hit on a linear dangerous family forces either a
multiple hit on one hyperedge, or a short path in the finite cover. -/
theorem linearDanger.path_cover (hm : ∀ i ∈ I, (E i).card = m)
    (hl : linearDanger I E H T y) (hh : 2 ≤ (T ∩ R).card) :
    (∃ i ∈ I, E i ⊆ T ∧ 2 ≤ (E i ∩ R).card ∧
      ∃ b, Dangerous E (gridColor y) (gridWeight y) 1 i b) ∨
    ∃ s ∈ Icc 2 H, ∃ J ∈ pathFamily I E R m s, J.biUnion E ⊆ T ∧
      ∀ i ∈ J, ∃ b, Dangerous E (gridColor y) (gridWeight y) 1 i b := by
  obtain ⟨J,hJ,hH,rfl,hpair⟩ := hl
  by_cases h : ∃ i ∈ J, 2 ≤ (E i ∩ R).card
  · obtain ⟨i,hi,h₂⟩ := h
    exact .inl ⟨i,hJ.valid hi,fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩,h₂,hJ.danger i hi⟩
  right
  have hR (i : ι) (hi : i ∈ J) : (E i ∩ R).card ≤ 1 :=
    Nat.le_of_not_gt fun h₂ => h ⟨i,hi,h₂⟩
  obtain ⟨x,hx,z,hz,hne⟩ := one_lt_card.mp hh
  obtain ⟨hxJ,hxR⟩ := mem_inter.mp hx
  obtain ⟨hzJ,hzR⟩ := mem_inter.mp hz
  obtain ⟨n,f,hf,ha,hx',hz',hinj,hfar,hlast⟩ := shortest_join hJ.linked hxJ hzJ
  have hn : 1 ≤ n := by
    by_contra! hh'
    obtain rfl : n = 0 := by omega
    exact hne (card_le_one.mp (hR _ (hf _ le_rfl)) _ (mem_inter.mpr ⟨hx',hxR⟩)
      _ (mem_inter.mpr ⟨hz',hzR⟩))
  let W := (range (n+1)).image f
  have hW : W ⊆ J := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hf j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hc : W.card = n+1 := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (hinj i j h (by omega) he).elim
    · exact h
    exact (hinj j i h (by omega) he.symm).elim
  have hsize : n+1 ≤ H := hc.symm.trans_le ((card_le_card hW).trans hH)
  refine ⟨n+1, mem_Icc.mpr ⟨by omega,hsize⟩, W, ?_, ?_, fun i hi => hJ.danger i (hW hi)⟩
  · refine mem_pathFamily f hn (fun j hj => hJ.valid (hf j hj))
      ⟨x, mem_inter.mpr ⟨hx',hxR⟩⟩ ha ?_ hc ?_ ?_
    · obtain ⟨u,hu⟩ := ha (n-1) (by omega)
      rw [Nat.sub_add_cancel hn] at hu
      obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
      exact ⟨z,hzR,u,hu₁,fun e => hlast (n-1) (by omega) (e.symm ▸ hu₁),hz',hu₂⟩
    · exact path_support_lower f (fun j hj => hm _ (hJ.valid (hf j hj)))
        (fun j hj => hR _ (hf j hj))
        (fun j hj => hpair _ (hf (j+1) hj) _ (hf j hj.le)
          (hinj j (j+1) (Nat.lt_succ_self _) hj).symm) hfar
    · apply le_trans (card_le_card sdiff_subset)
      change (W.biUnion E).card ≤ (n+1)*m
      rw [← hc]
      exact card_biUnion_le_card_mul W E m fun i hi => (hm i (hJ.valid (hW hi))).le
  · intro a ha
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hW hi,hx⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.linearDanger.path_cover
