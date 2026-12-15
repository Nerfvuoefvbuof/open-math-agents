import GridSurvival

/-!
# Connected witnesses for minimal failures

A failure on a minimal support is covered by at most H dangerous
cliques. Connectivity is expressed by propagation of a predicate across
nonempty intersections, and also by the equivalent cut condition.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*} [DecidableEq V] {I J : Finset ι} {E : ι → Finset V}
  {c : V → Bool} {w : V → ℝ} {h D H : ℕ}

def linkedCliques (E : ι → Finset V) (J : Finset ι) : Prop :=
  ∀ P : ι → Prop, (∀ i ∈ J, ∀ j ∈ J, (E i ∩ E j).Nonempty → P i → P j) →
    ∀ i ∈ J, P i → ∀ j ∈ J, P j

private theorem linked_of_root (r : ι)
    (hp : ∀ P : ι → Prop, (∀ i ∈ J, ∀ j ∈ J, (E i ∩ E j).Nonempty → P i → P j) →
      P r → ∀ j ∈ J, P j) : linkedCliques E J := by
  intro P h i hi hpi
  apply hp P h
  by_contra hn
  have h' (a : ι) (ha : a ∈ J) (b : ι) (hb : b ∈ J) (he : (E a ∩ E b).Nonempty) :
      ¬ P a → ¬ P b := by
    rw [inter_comm] at he
    exact mt (h b hb a ha he)
  exact hp (fun a => ¬ P a) h' hn i hi hpi

theorem linkedCliques.cut (h : linkedCliques E J) {A : Finset ι}
    (ha : A ⊆ J) (hne : A.Nonempty) (hne' : A ≠ J) :
    ∃ i ∈ A, ∃ j ∈ J \ A, (E i ∩ E j).Nonempty := by
  by_contra hn
  obtain ⟨i,hi⟩ := hne
  apply hne'
  apply Subset.antisymm ha
  have hs (a : ι) (_ : a ∈ J) (b : ι) (hb : b ∈ J) (he : (E a ∩ E b).Nonempty)
      (ha : a ∈ A) : b ∈ A := by
    by_contra h
    exact hn ⟨a,ha,b,mem_sdiff.mpr ⟨hb,h⟩,he⟩
  exact fun j hj => h (· ∈ A) hs i (ha hi) hi j hj

structure DangerCluster (I : Finset ι) (E : ι → Finset V) (c : V → Bool) (w : V → ℝ)
    (J : Finset ι) : Prop where
  valid : J ⊆ I
  nonempty : J.Nonempty
  danger : ∀ i ∈ J, ∃ b, Dangerous E c w 1 i b
  linked : linkedCliques E J

private def FlipCover (I : Finset ι) (E : ι → Finset V) (c : V → Bool) (w : V → ℝ)
    (x : V) (s : ℕ) (J : Finset ι) : Prop :=
  DangerCluster I E c w J ∧ J.card ≤ s ∧ (∃ i ∈ J, x ∈ E i) ∧ CanFlip J E c w 1 x s

omit [DecidableEq V] in
private theorem flip_enlarge {x : V} {s : ℕ} (h : CanFlip J E c w 1 x s)
    (hJI : J ⊆ I) : CanFlip I E c w 1 x s :=
  h.order_transfer hJI (fun _ _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ _ _ => Iff.rfl)

private theorem merge_covers {i : ι} {b : Bool} {sizes : V → ℕ}
    (hi : i ∈ I) (hc : ∀ x ∈ oppLabels E c i b, CanFlip I E c w 1 x (sizes x))
    (hs : ∀ x ∈ oppLabels E c i b, ∃ J, FlipCover I E c w x (sizes x) J) :
    ∃ J, DangerCluster I E c w J ∧ J.card ≤ 1 + ∑ x ∈ oppLabels E c i b, sizes x ∧
      i ∈ J ∧ ∀ x ∈ oppLabels E c i b, CanFlip J E c w 1 x (sizes x) := by
  let L := oppLabels E c i b
  choose! F hF using hs
  let J := insert i (L.biUnion F)
  have hroot : i ∈ J := mem_insert_self _ _
  have hsub (x : V) (hx : x ∈ L) : F x ⊆ J :=
    fun _ hj => mem_insert_of_mem (mem_biUnion.mpr ⟨x,hx,hj⟩)
  refine ⟨J, ⟨?_, ⟨i,hroot⟩, ?_, ?_⟩, ?_, hroot,
    fun x hx => flip_enlarge (hF x hx).2.2.2 (hsub x hx)⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hi
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    exact (hF x hx).1.valid hj
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨b, dangerous_of_children hc⟩
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    exact (hF x hx).1.danger j hj
  · apply linked_of_root i
    intro P hP hpi j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hpi
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    obtain ⟨k,hk,hxk⟩ := (hF x hx).2.2.1
    have hp := hP i hroot k (hsub x hx hk)
      ⟨x,mem_inter.mpr ⟨(mem_filter.mp hx).1,hxk⟩⟩ hpi
    exact (hF x hx).1.linked P (fun a ha b hb =>
      hP a (hsub x hx ha) b (hsub x hx hb)) k hk hp j hj
  · calc
      J.card ≤ (L.biUnion F).card + 1 := card_insert_le _ _
      _ = 1 + (L.biUnion F).card := add_comm _ _
      _ ≤ _ := Nat.add_le_add_left
        (card_biUnion_le.trans (sum_le_sum fun x hx => (hF x hx).2.1)) _

private theorem flip_cover {x : V} {s : ℕ} (hf : CanFlip I E c w 1 x s) :
    ∃ J, FlipCover I E c w x s J := by
  induction hf with
  | step i b x sizes hi hx hcx hwx hmin ch ih =>
    obtain ⟨J,hJ,hn,hi',hch⟩ := merge_covers hi ch ih
    exact ⟨J,hJ,hn,⟨i,hi',hx⟩, CanFlip.step i b x sizes hi' hx hcx hwx hmin hch⟩

private def FamilySafe (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)
    (c : V → Bool) (w : V → ℝ) : Prop :=
  (¬ HeavyDanger I E c w 1 D ∧ TraceSparse (DangerFamily I E c w 1) H) ∧
    ¬ TerminalTrace I E c w 1 h ∧ ¬ LargeTrace I E c w 1 h

private def HasCover (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)
    (c : V → Bool) (w : V → ℝ) : Prop :=
  ∃ J, DangerCluster I E c w J ∧ J.card ≤ H ∧ ∀ K, J ⊆ K → ¬ FamilySafe K E h D H c w

private theorem trace_cover {i : ι} {b : Bool} {sizes : V → ℕ} (hi : i ∈ I)
    (hc : ∀ x ∈ oppLabels E c i b, sizes x < h ∧ CanFlip I E c w 1 x (sizes x))
    (hn : 1 + ∑ x ∈ oppLabels E c i b, sizes x ≤ H)
    (ht : h ≤ 1 + ∑ x ∈ oppLabels E c i b, sizes x ∨
      ∀ x ∈ E i, c x = b → 1 < w x) : HasCover I E h D H c w := by
  have hch (x : V) (hx : x ∈ oppLabels E c i b) := (hc x hx).2
  obtain ⟨J,hJ,hN,hi',hch'⟩ := merge_covers hi hch (fun x hx => flip_cover (hch x hx))
  refine ⟨J,hJ,hN.trans hn,?_⟩
  intro K hK hs
  rcases ht with hl | ht
  · exact hs.2.2 ⟨i,hK hi',b,sizes,
      fun x hx => ⟨(hc x hx).1, flip_enlarge (hch' x hx) hK⟩, hl⟩
  · exact hs.2.1 ⟨i,hK hi',b,
      fun x hx => ⟨sizes x,(hc x hx).1,flip_enlarge (hch' x hx) hK⟩, ht⟩

private theorem heavy_cover (h₂ : 2 ≤ H) (hh : HeavyDanger I E c w 1 D) :
    HasCover I E h D H c w := by
  obtain ⟨i,hi,b,hd,hN⟩ := hh
  refine ⟨{i}, ⟨singleton_subset_iff.mpr hi,singleton_nonempty _,?_,?_⟩,
    by rw [card_singleton]; omega, ?_⟩
  · simpa using (show ∃ b, Dangerous E c w 1 i b from ⟨b,hd⟩)
  · intro P _
    simp
  · exact fun K hk hs => hs.1.1 ⟨i,hk (mem_singleton_self _),b,hd,hN⟩

private theorem pair_cover (h₂ : 2 ≤ H) {A B : Finset V}
    (hA : DangerFamily I E c w 1 A) (hB : DangerFamily I E c w 1 B) (hne : A ≠ B)
    (hN : ¬(A ∩ B).card ≤ 1) : HasCover I E h D H c w := by
  obtain ⟨i,hi,a,ha,hd⟩ := hA
  obtain ⟨j,hj,b,hb,hd'⟩ := hB
  have he : (E i ∩ E j).Nonempty := by
    rw [ha,hb, ← card_pos]
    omega
  have hmem : i ∈ ({i,j} : Finset ι) := by simp
  have hmem' : j ∈ ({i,j} : Finset ι) := by simp
  refine ⟨{i,j}, ⟨?_, ⟨i,hmem⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  · intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨a,hd⟩
    · exact ⟨b,hd'⟩
  · apply linked_of_root i
    intro P hP hp k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hp
    · exact hP _ hmem _ hmem' he hp
  · exact (card_insert_le _ _).trans (by rw [card_singleton]; exact h₂)
  · intro K hK hs
    exact hN (hs.1.2.pair A B ⟨i,hK hmem,a,ha,hd⟩ ⟨j,hK hmem',b,hb,hd'⟩ hne)

private theorem cycle_cover {d : ℕ} {F : ℕ → Finset V} {u : ℕ → V} {v : V}
    (hd : d+1 ≤ H) (hF : ∀ j, j ≤ d → DangerFamily I E c w 1 (F j))
    (hcy : LooseCycle d F u v) : HasCover I E h D H c w := by
  have hf (j : ℕ) (hj : j ≤ d) : ∃ i ∈ I, E i = F j ∧ ∃ b, Dangerous E c w 1 i b := by
    obtain ⟨i,hi,b,he,hb⟩ := hF j hj
    exact ⟨i,hi,he,b,hb⟩
  have : Nonempty ι := ⟨(hf 0 (Nat.zero_le d)).choose⟩
  choose! f hv he hb using hf
  let J := (range (d+1)).image f
  have hmem (j : ℕ) (hj : j ≤ d) : f j ∈ J := mem_image_of_mem f (mem_range.mpr (by omega))
  refine ⟨J, ⟨?_, ⟨f 0,hmem _ (Nat.zero_le _)⟩,?_,?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hv j (Nat.le_of_lt_succ (mem_range.mp hj))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hb j (Nat.le_of_lt_succ (mem_range.mp hj))
  · apply linked_of_root (f 0)
    intro P hP h₀ i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    clear hj hi
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have hle : j ≤ d := by omega
      refine hP _ (hmem _ hle) _ (hmem _ hj') ?_ (ih hle)
      rw [he _ hle, he _ hj', hcy.consecutive j (by omega)]
      exact singleton_nonempty _
  · exact card_image_le.trans ((card_range _).le.trans hd)
  · intro K hK hs
    apply hs.1.2.cycle d F u v hd _ hcy
    intro j hj
    obtain ⟨b,hb'⟩ := hb j hj
    exact ⟨f j,hK (hmem _ hj),b,he j hj,hb'⟩

private theorem failure_cover (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H)
    (hbad : ¬ FamilySafe I E h D H c w) : HasCover I E h D H c w := by
  by_contra hn
  apply hbad
  have hlight : ¬ HeavyDanger I E c w 1 D := fun hh => hn (heavy_cover h₂ hh)
  refine ⟨⟨hlight,⟨?_,?_⟩⟩,?_,?_⟩
  · intro A B hA hB hne
    by_contra hN
    exact hn (pair_cover h₂ hA hB hne hN)
  · exact fun _ _ _ _ hd hf hcy => hn (cycle_cover hd hf hcy)
  · rintro ⟨i,hi,b,hch,ht⟩
    let sizes (x : V) := if hx : x ∈ oppLabels E c i b then (hch x hx).choose else 0
    have hc (x : V) (hx : x ∈ oppLabels E c i b) :
        sizes x < h ∧ CanFlip I E c w 1 x (sizes x) := by
      simpa only [sizes, dif_pos hx] using (hch x hx).choose_spec
    exact hn (trace_cover hi hc ((trace_size_le hlight hi hc).trans hH) (.inr ht))
  · intro hl
    obtain ⟨i,hi,b,sizes,hc,ht,hN⟩ := hl.bounded hlight
    exact hn (trace_cover hi hc (hN.trans hH) (.inl ht))

variable {M : ℕ} {U T : Finset V} {y : Grid V M}

def gridMinimal (I : Finset ι) (E : ι → Finset V) (h D H : ℕ) (T : Finset V)
    (y : Grid V M) : Prop :=
  ¬gridSurvives I E h D H T y ∧ ∀ W ⊂ T, gridSurvives I E h D H W y

theorem gridMinimal_exists (hb : ¬gridSurvives I E h D H U y) :
    ∃ T ⊆ U, gridMinimal I E h D H T y := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ha : ∀ T ⊂ U, gridSurvives I E h D H T y
    · exact ⟨U,Subset.rfl,hb,ha⟩
    push Not at ha
    obtain ⟨T,hT,ht⟩ := ha
    obtain ⟨W,hW,hw⟩ := ih T hT ht
    exact ⟨W,hW.trans hT.1, hw⟩

theorem gridMinimal_local {y' : Grid V M} (hy : ∀ v ∈ T, y v = y' v) :
    gridMinimal I E h D H T y ↔ gridMinimal I E h D H T y' := by
  unfold gridMinimal
  refine and_congr (not_congr (gridSurvives_local hy)) ?_
  exact forall_congr' fun W => forall_congr' fun hW =>
    gridSurvives_local (fun v hv => hy v (hW.1 hv))

/-- Minimality forces the connected witness to cover the entire support. -/
theorem gridMinimal.cluster (hb : gridMinimal I E h D H T y) (h₂ : 2 ≤ H)
    (hH : 1 + D*(h-1) ≤ H) :
    ∃ J, DangerCluster I E (gridColor y) (gridWeight y) J ∧ J.card ≤ H ∧ T = J.biUnion E := by
  obtain ⟨J,hJ,hN,hb'⟩ := failure_cover (I := allowedCliques I E T)
    (E := E) (c := gridColor y) (w := gridWeight y) h₂ hH hb.1
  have hj : J ⊆ I := fun _ hi => (mem_filter.mp (hJ.valid hi)).1
  have hsub : J.biUnion E ⊆ T := by
    intro v hv
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (hJ.valid hi)).2 he
  refine ⟨J,⟨hj,hJ.nonempty,hJ.danger,hJ.linked⟩, hN, ?_⟩
  apply Subset.antisymm _ hsub
  by_contra hn
  have hcover : J ⊆ allowedCliques I E (J.biUnion E) := by
    intro i hi
    exact mem_filter.mpr ⟨hj hi, fun v hv => mem_biUnion.mpr ⟨i,hi,hv⟩⟩
  exact hb' _ hcover (hb.2 _ ⟨hsub,hn⟩)

theorem gridMinimal.card_le (hb : gridMinimal I E h D H T y) (h₂ : 2 ≤ H)
    (hH : 1 + D*(h-1) ≤ H) {m : ℕ} (he : ∀ i ∈ I, (E i).card ≤ m) :
    T.card ≤ H*m := by
  obtain ⟨J,hJ,hN,rfl⟩ := hb.cluster h₂ hH
  calc
    _ ≤ ∑ i ∈ J, (E i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ J, m := sum_le_sum fun i hi => he i (hJ.valid hi)
    _ = J.card*m := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hN

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridMinimal.cluster
#print axioms Erdos77Bounds.gridMinimal.card_le
