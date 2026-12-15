import FormalConjectures.ErdosProblems.«601»

/-!
# Erdős 601 via point-finite families of ordinal intervals

Credit: @Nerfvuoefvbuof

The answer is a structural criterion in the given set-theoretic universe.
Index nonempty closed intervals below the successor cardinal of |α| by α.
If each point belongs to only finitely many intervals, can we always pick
pairwise disjoint intervals whose indices have type α?

The test has no graph or infinite path quantifier. The interval intersection
graphs being tested can contain rays, for example [n, n+1] for natural n.
The forward direction removes crossings in two steps, then uses the
well-order of the endpoints to handle nesting. For the reverse implication
we construct an interval cover of every rayless graph and compress the
endpoints. Greedy packing also gives the result at every infinite initial
ordinal, including singular cardinals.

The criterion can have different truth values in different models.
At ω₁^(ω+2), see Baumgartner and Larson (1990), doi 10.1016/0168-0072(90)90013-R,
and Larson (1990), doi 10.1016/0168-0072(90)90015-T, for the contrasting
results under diamond and under Martin's axiom with large continuum.
Those consistency results are background and are not assumed in the proof.
-/

open Ordinal SimpleGraph

namespace OMA.I601

def NoRay {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n+1))

/-- An interval model here only has to preserve edges. Nonedges may overlap. -/
def Models {V : Type} (G : SimpleGraph V) (s : Set V) : Prop :=
  ∃ l r : V → Ordinal.{0}, (∀ i ∈ s, l i ≤ r i) ∧
    (∀ t, {i | i ∈ s ∧ l i ≤ t ∧ t ≤ r i}.Finite) ∧
    (∀ x ∈ s, ∀ y ∈ s, G.Adj x y → l x ≤ r y ∧ l y ≤ r x)

lemma thin {α : Ordinal.{0}} (hp : Erdos601.HasPathOrIndepSetOfType α)
    (G : SimpleGraph α.ToType) (hG : NoRay G) :
    ∃ e : α.ToType ↪o α.ToType, ∀ x y, ¬ G.Adj (e x) (e y) := by
  obtain ⟨s, hi, hs⟩ := (hp G).resolve_left hG
  obtain ⟨f⟩ := Ordinal.type_eq.mp ((Ordinal.type_toType α).trans hs.symm)
  let e : α.ToType ≃o s := OrderIso.ofRelIsoLT f
  refine ⟨e.toOrderEmbedding.trans (OrderEmbedding.subtype _), fun x y h => ?_⟩
  exact (isIndepSet_iff G).mp hi (e x).property (e y).property h.ne h

private lemma finiteWalkBall {V : Type} (G : SimpleGraph V)
    (hG : ∀ x, {y | G.Adj x y}.Finite) (n : ℕ) (x : V) :
    {y | ∃ p : G.Walk x y, p.length ≤ n}.Finite := by
  induction n generalizing x with
  | zero =>
    refine (Set.finite_singleton x).subset ?_
    rintro y ⟨p, hp⟩
    cases p with
    | nil => exact rfl
    | cons => simp at hp
  | succ n ih =>
    refine ((Set.finite_singleton x).union ((hG x).biUnion (fun y _ => ih y))).subset ?_
    rintro y ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h p =>
      exact Or.inr (Set.mem_biUnion h ⟨p, by simpa using hp⟩)

/-- Two overlapping partitions into pairs of consecutive distance levels cover
every edge. In either partition the pieces inside each component are finite. -/
theorem thinLocal {α : Ordinal.{0}} (hp : Erdos601.HasPathOrIndepSetOfType α)
    (G : SimpleGraph α.ToType) (hG : ∀ x, {y | G.Adj x y}.Finite) :
    ∃ e : α.ToType ↪o α.ToType, ∀ x y, ¬ G.Adj (e x) (e y) := by
  classical
  let root (x : α.ToType) := (G.connectedComponentMk x).out
  have hr (x) : G.Reachable (root x) x :=
    ConnectedComponent.exact (G.connectedComponentMk x).out_eq
  have he {x y} (h : G.Adj x y) : root x = root y :=
    congrArg (fun c : G.ConnectedComponent => c.out) (ConnectedComponent.sound h.reachable)
  let d x := G.dist (root x) x
  let H (b : ℕ) : SimpleGraph α.ToType :=
    { Adj := fun x y => G.Adj x y ∧ (d x + b) / 2 = (d y + b) / 2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hH (b) : NoRay (H b) := by
    rintro ⟨f, hf, ha⟩
    have hfix (n : ℕ) : root (f n) = root (f 0) ∧
        (d (f n) + b) / 2 = (d (f 0) + b) / 2 := by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        exact ⟨(he (ha n).1).symm.trans ih.1, (ha n).2.symm.trans ih.2⟩
    apply Set.infinite_range_of_injective hf
    refine (finiteWalkBall G hG (d (f 0) + 1) (root (f 0))).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [← (hfix n).1]
    obtain ⟨p, hlen⟩ := (hr (f n)).exists_walk_length_eq_dist
    refine ⟨p, ?_⟩
    rw [hlen]
    change d (f n) ≤ d (f 0) + 1
    have := (hfix n).2
    omega
  obtain ⟨e, he0⟩ := thin hp (H 0) (hH 0)
  have hr1 : NoRay ((H 1).comap e) := by
    rintro ⟨f, hf, ha⟩
    exact hH 1 ⟨e ∘ f, e.injective.comp hf, ha⟩
  obtain ⟨g, hg1⟩ := thin hp _ hr1
  refine ⟨g.trans e, ?_⟩
  intro x y
  change ¬ G.Adj (e (g x)) (e (g y))
  intro h
  have h0 : (d (e (g x)) + 0) / 2 ≠ (d (e (g y)) + 0) / 2 :=
    fun h' => he0 (g x) (g y) ⟨h, h'⟩
  apply hg1 x y
  refine ⟨h, ?_⟩
  unfold d at h0 ⊢
  rw [← he h] at h0 ⊢
  have hd := h.diff_dist_adj (u := root (e (g x)))
  omega

/-- Nested intervals in a point-finite laminar family cannot form a ray. -/
theorem nested_noRay {V : Type} (G : SimpleGraph V) (l r : V → Ordinal.{0})
    (hle : ∀ i, l i ≤ r i)
    (hf : ∀ t, {i | l i ≤ t ∧ t ≤ r i}.Finite)
    (hadj : ∀ x y, G.Adj x y →
      (l x ≤ l y ∧ r y ≤ r x) ∨ (l y ≤ l x ∧ r x ≤ r y))
    (hlam : ∀ x y, l x ≤ r y → l y ≤ r x →
      (l x ≤ l y ∧ r y ≤ r x) ∨ (l y ≤ l x ∧ r x ≤ r y)) :
    NoRay G := by
  rintro ⟨f, hinj, hedge⟩
  have hfin (t : Ordinal.{0}) : {i : ℕ | l (f i) ≤ t ∧ t ≤ r (f i)}.Finite :=
    (hf t).preimage hinj.injOn
  -- In any tail, the least left endpoint occurs only finitely often.
  -- Its last occurrence is a strict minimum of the remaining tail.
  let T := {n : ℕ | ∀ m, n < m → l (f n) < l (f m)}
  have htail (k : ℕ) : ∃ n ∈ T, k ≤ n := by
    obtain ⟨_, ⟨i, hi, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      ((fun i : ℕ => l (f i)) '' Set.Ici k) ⟨_, k, Set.mem_Ici.mpr le_rfl, rfl⟩
    change k ≤ i at hi
    let A := {m : ℕ | l (f m) = l (f i)}
    have hA : A.Finite := (hfin (l (f i))).subset (by
      intro m hm
      change l (f m) = l (f i) at hm
      exact ⟨hm.le, hm.ge.trans (hle _)⟩)
    obtain ⟨n, hn, hmax⟩ := Set.exists_max_image A id hA ⟨i, rfl⟩
    have hkn : k ≤ n := le_trans hi (hmax i rfl)
    refine ⟨n, ?_, hkn⟩
    intro m hnm
    change l (f n) = l (f i) at hn
    rw [hn]
    exact lt_of_le_of_ne (le_of_not_gt (hmin _ ⟨m, Set.mem_Ici.mpr (hkn.trans hnm.le), rfl⟩))
      (fun heq => (not_le_of_gt hnm) (hmax m heq.symm))
  -- Among strict left minima choose one with least right endpoint.
  obtain ⟨i, hi, _⟩ := htail 0
  obtain ⟨_, ⟨n, hn, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun i : ℕ => r (f i)) '' T) ⟨_, i, hi, rfl⟩
  -- The ray cannot leave this interval: the next interval overlaps it
  -- and has strictly larger left endpoint, hence lies inside it.
  have hbound (m : ℕ) (hm : n ≤ m) : r (f m) ≤ r (f n) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hlt := hn (j + 1) (Nat.lt_succ_of_le hj)
      have hleft : l (f (j + 1)) ≤ r (f n) := by
        rcases hadj _ _ (hedge j) with h | h
        · exact (hle _).trans (h.2.trans ih)
        · exact h.1.trans ((hle _).trans ih)
      exact ((hlam _ _ (hlt.le.trans (hle _)) hleft).resolve_right
        (fun h => (not_le_of_gt hlt) h.1)).2
  -- Every later strict left minimum contains this same right endpoint.
  obtain ⟨b, hb⟩ := (hfin (r (f n))).bddAbove
  obtain ⟨m, hm, hmb⟩ := htail (max n (b + 1))
  have hnm := (le_max_left n (b + 1)).trans hmb
  have hbm := (le_max_right n (b + 1)).trans hmb
  exact (not_le_of_gt hbm) (hb (show m ∈ {i : ℕ | l (f i) ≤ r (f n) ∧ r (f n) ≤ r (f i)}
    from ⟨(hle _).trans (hbound m hnm), le_of_not_gt (hmin _ ⟨m, hm, rfl⟩)⟩))

/-- First remove crossings, then thin the laminar family to disjoint intervals. -/
theorem forward {α : Ordinal.{0}} (hp : Erdos601.HasPathOrIndepSetOfType α)
    (l r : α.ToType → Ordinal.{0}) (hle : ∀ i, l i ≤ r i)
    (hf : ∀ t, {i | l i ≤ t ∧ t ≤ r i}.Finite) :
    ∃ e : α.ToType ↪o α.ToType, ∀ x y, x ≠ y →
      r (e x) < l (e y) ∨ r (e y) < l (e x) := by
  let nested (x y : α.ToType) :=
    (l x ≤ l y ∧ r y ≤ r x) ∨ (l y ≤ l x ∧ r x ≤ r y)
  let C : SimpleGraph α.ToType :=
    { Adj := fun x y => l x ≤ r y ∧ l y ≤ r x ∧ ¬ nested x y
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, fun hn => h.2.2 (Or.symm hn)⟩⟩
      loopless := ⟨fun _ h => h.2.2 (Or.inl ⟨le_rfl, le_rfl⟩)⟩ }
  -- A crossing neighbor covers one of the two endpoints.
  have hc (x) : {y | C.Adj x y}.Finite := by
    refine ((hf (l x)).union (hf (r x))).subset ?_
    intro y h
    rcases le_total (l y) (l x) with h₁ | h₁
    · exact Or.inl ⟨h₁, h.1⟩
    · exact Or.inr ⟨h.2.1, le_of_not_gt (fun h₂ => h.2.2 (Or.inl ⟨h₁, h₂.le⟩))⟩
  obtain ⟨e, he⟩ := thinLocal hp C hc
  have hlam (x y) (h₁ : l (e x) ≤ r (e y)) (h₂ : l (e y) ≤ r (e x)) :
      nested (e x) (e y) := by
    by_contra h
    exact he x y ⟨h₁, h₂, h⟩
  let H : SimpleGraph α.ToType :=
    { Adj := fun x y => x ≠ y ∧ l (e x) ≤ r (e y) ∧ l (e y) ≤ r (e x)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hn : NoRay H :=
    nested_noRay H (l ∘ e) (r ∘ e) (fun i => hle (e i))
      (fun t => (hf t).preimage e.injective.injOn)
      (fun x y h => hlam x y h.2.1 h.2.2) hlam
  obtain ⟨g, hg⟩ := thin hp H hn
  refine ⟨g.trans e, fun x y hxy => ?_⟩
  apply or_iff_not_imp_left.mpr
  intro h
  exact lt_of_not_ge (fun h' => hg x y ⟨g.injective.ne hxy, h', le_of_not_gt h⟩)

/-- Put the interval models of disjoint parts into separate ordinal blocks. -/
lemma glue {V : Type} (G : SimpleGraph V) (s : Set V) (P : Set (Set V))
    (hu : ∀ x ∈ s, ∃ D ∈ P, x ∈ D)
    (hd : ∀ D ∈ P, ∀ E ∈ P, ∀ x ∈ D, x ∈ E → D = E)
    (hsep : ∀ D ∈ P, ∀ x ∈ D, ∀ y ∈ s, G.Adj x y → y ∈ D)
    (h : ∀ D ∈ P, Models G D) : Models G s := by
  classical
  choose! C hC hm using hu
  unfold Models at h
  choose! l r hle hf he using h
  let κ : Ordinal.{0} := ⨆ x : V, r (C x) x + 1
  let idx : Set V → Ordinal.{0} := typein WellOrderingRel
  let off (D : Set V) := κ * idx D
  refine ⟨fun x => off (C x) + l (C x) x, fun x => off (C x) + r (C x) x, ?_, ?_, ?_⟩
  · intro x hx
    exact (add_le_add_iff_left _).2 (hle _ (hC x hx) x (hm x hx))
  · intro t
    have block (x : V) (hl : off (C x) + l (C x) x ≤ t)
        (hr : t ≤ off (C x) + r (C x) x) : t / κ = idx (C x) := by
      apply Ordinal.div_eq (le_self_add.trans hl)
      rw [mul_add_one]
      exact hr.trans_lt ((add_lt_add_iff_left _).2
        (Ordinal.lt_iSup_add_one (fun y => r (C y) y) x))
    by_cases hn : ∃ x ∈ s, off (C x) + l (C x) x ≤ t ∧ t ≤ off (C x) + r (C x) x
    · obtain ⟨x, hx, hxl, hxr⟩ := hn
      refine (hf _ (hC x hx) (t - off (C x))).subset ?_
      rintro y ⟨hy, hyl, hyr⟩
      have eq : C x = C y := typein_injective WellOrderingRel
        ((block x hxl hxr).symm.trans (block y hyl hyr))
      rw [eq]
      exact ⟨hm y hy, Ordinal.le_sub_of_add_le hyl, Ordinal.sub_le.mpr hyr⟩
    · exact Set.finite_empty.subset fun x hx => (hn ⟨x, hx⟩).elim
  · intro x hx y hy hxy
    have hmy := hsep _ (hC x hx) x (hm x hx) y hy hxy
    have eq := hd _ (hC y hy) _ (hC x hx) y (hm y hy) hmy
    dsimp only
    rw [eq]
    obtain ⟨h₁, h₂⟩ := he _ (hC x hx) x (hm x hx) y hmy hxy
    exact ⟨(add_le_add_iff_left _).2 h₁, (add_le_add_iff_left _).2 h₂⟩

variable {V : Type}

/-- Adding one vertex costs just one interval covering all the others. -/
lemma addVertex (G : SimpleGraph V) (s : Set V) (v : V)
    (h : Models G (s \ {v})) : Models G s := by
  classical
  obtain ⟨l, r, hle, hf, hadj⟩ := h
  let b := ⨆ w, r w + 1
  have hb (w) : r w ≤ b := (Ordinal.lt_iSup_add_one r w).le
  refine ⟨fun i => if i = v then 0 else l i, fun i => if i = v then b else r i,
    ?_, ?_, ?_⟩
  · intro i hi
    by_cases he : i = v
    · simpa only [if_pos he] using (show (0 : Ordinal) ≤ b from zero_le)
    · simpa only [if_neg he] using hle i ⟨hi, he⟩
  · intro t
    refine ((hf t).insert v).subset ?_
    rintro i ⟨hi, hl, hr⟩
    by_cases he : i = v
    · exact Or.inl he
    · simp only [if_neg he] at hl hr
      exact Or.inr ⟨⟨hi, he⟩, hl, hr⟩
  · intro x hx y hy hxy
    by_cases ex : x = v
    · have ey : y ≠ v := fun he => hxy.ne (ex.trans he.symm)
      simp only [if_pos ex, if_neg ey]
      exact ⟨zero_le, (hle y ⟨hy, ey⟩).trans (hb y)⟩
    · by_cases ey : y = v
      · simp only [if_neg ex, if_pos ey]
        exact ⟨(hle x ⟨hx, ex⟩).trans (hb x), zero_le⟩
      · simp only [if_neg ex, if_neg ey]
        exact hadj x ⟨hx, ex⟩ y ⟨hy, ey⟩ hxy

/-- No edge within s leaves D. -/
def ClosedIn (G : SimpleGraph V) (s D : Set V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ s, G.Adj x y → y ∈ D

def OnePiece (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ D : Set V, ClosedIn G s D → D.Nonempty → D ⊆ s → s ⊆ D

/-- A set with no interval model has a connected component with no model. -/
lemma badPart (G : SimpleGraph V) (s : Set V) (bad : ¬ Models G s) :
    ∃ D : Set V, D ⊆ s ∧ D.Nonempty ∧ ClosedIn G s D ∧ OnePiece G D ∧ ¬ Models G D := by
  classical
  let P := {D : Set V | D ⊆ s ∧ D.Nonempty ∧ ClosedIn G s D ∧ OnePiece G D}
  by_contra hn
  apply bad
  apply glue G s P
  · intro x hx
    let C := {y | y ∈ s ∧ ∀ B, ClosedIn G s B → x ∈ B → y ∈ B}
    have hC : x ∈ C := ⟨hx, fun _ _ h => h⟩
    have hs : C ⊆ s := fun _ h => h.1
    have hc : ClosedIn G s C := by
      intro i hi j hj e
      exact ⟨hj, fun B hB h => hB i (hi.2 B hB h) j hj e⟩
    refine ⟨C, ⟨hs, ⟨x, hC⟩, hc, ?_⟩, hC⟩
    intro D hD hne hsub
    have hd : ClosedIn G s D := fun i hi j hj e =>
      hD i hi j (hc i (hsub hi) j hj e) e
    have hcomp : ClosedIn G s (s \ D) := fun i hi j hj e =>
      ⟨hj, fun hjD => hi.2 (hd j hjD i hi.1 e.symm)⟩
    have hxD : x ∈ D := by
      by_contra hx'
      obtain ⟨z, hz⟩ := hne
      exact ((hsub hz).2 (s \ D) hcomp ⟨hx, hx'⟩).2 hz
    exact fun _ hy => hy.2 D hd hxD
  · intro D hD E hE x hx hx'
    have aux (A B : Set V) (ha : A ∈ P) (hb : B ∈ P) (xa : x ∈ A) (xb : x ∈ B) :
        A ⊆ B := by
      have h : ClosedIn G A (A ∩ B) := fun i hi j hj e =>
        ⟨hj, hb.2.2.1 i hi.2 j (ha.1 hj) e⟩
      exact (ha.2.2.2 _ h ⟨x, xa, xb⟩ Set.inter_subset_left).trans Set.inter_subset_right
    exact Set.Subset.antisymm (aux D E hD hE hx hx') (aux E D hE hD hx' hx)
  · exact fun _ h => h.2.2.1
  · exact fun D h => by
      by_contra hb
      exact hn ⟨D, h.1, h.2.1, h.2.2.1, h.2.2.2, hb⟩

/-- In a connected set without a model, delete the marked vertex and
choose a component which still has no model. The new mark can be taken
adjacent to the old one. -/
lemma represent (G : SimpleGraph V) (hr : NoRay G) : Models G Set.univ := by
  classical
  by_contra h
  let State := {p : Set V × V // p.2 ∈ p.1 ∧ OnePiece G p.1 ∧ ¬ Models G p.1}
  let S (p : State) := p.val.1
  let x (p : State) := p.val.2
  have step (p : State) : ∃ q : State, S q ⊆ S p \ {x p} ∧ G.Adj (x p) (x q) := by
    have hdel : ¬ Models G (S p \ {x p}) := fun h' =>
      p.property.2.2 (addVertex G (S p) (x p) h')
    obtain ⟨D, hd, hn, hc, ho, hb⟩ := badPart G _ hdel
    have ha : ∃ y ∈ D, G.Adj (x p) y := by
      by_contra hno
      have hclosed : ClosedIn G (S p) D := by
        intro i hi j hj e
        have hj' : j ≠ x p := by
          rintro rfl
          exact hno ⟨i, hi, e.symm⟩
        exact hc i hi j ⟨hj, hj'⟩ e
      have hsub : S p ⊆ D := p.property.2.1 D hclosed hn (fun _ hi => (hd hi).1)
      exact (hd (hsub p.property.1)).2 rfl
    obtain ⟨y, hy, he⟩ := ha
    exact ⟨⟨(D,y), hy, ho, hb⟩, hd, he⟩
  choose next hsub hadj using step
  obtain ⟨D, _, ⟨v, hv⟩, _, ho, hb⟩ := badPart G _ h
  let a : ℕ → State := Nat.rec (motive := fun _ => State)
    ⟨(D, v), hv, ho, hb⟩ (fun _ p => next p)
  have desc (i j : ℕ) (hij : i ≤ j) : S (a j) ⊆ S (a i) := by
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact fun _ hm => ih (hsub (a j) hm).1
  have sep (i j : ℕ) (hij : i < j) : x (a j) ≠ x (a i) :=
    (hsub (a i) (desc (i+1) j hij (a j).property.1)).2
  refine hr ⟨fun i => x (a i), ?_, fun i => hadj (a i)⟩
  intro i j he
  rcases lt_trichotomy i j with hl | heq | hg
  · exact (sep i j hl he.symm).elim
  · exact heq
  · exact (sep j i hg he).elim

/-- Sort the right endpoints, breaking ties by the original well-order.
Compress each left endpoint to the first right endpoint that reaches it. -/
lemma bounded {α : Ordinal.{0}} (l r : α.ToType → Ordinal.{0})
    (hle : ∀ i, l i ≤ r i) (hf : ∀ t, {i | l i ≤ t ∧ t ≤ r i}.Finite) :
    ∃ l' r' : α.ToType → Ordinal.{0}, (∀ i, l' i ≤ r' i) ∧
      (∀ i, (r' i).card ≤ α.card) ∧ (∀ t, {i | l' i ≤ t ∧ t ≤ r' i}.Finite) ∧
      (∀ i j, r' i < l' j → r i < l j) := by
  let f (i : α.ToType) := (r i, i)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  let R : (Ordinal.{0} × α.ToType) → (Ordinal.{0} × α.ToType) → Prop :=
    Prod.Lex (· < ·) (· < ·)
  let T := R.onFun f
  let : IsWellOrder α.ToType T := hi.isWellOrder R
  let p : α.ToType → Ordinal.{0} := typein T
  have hlt {i j} (h : r i < r j) : p i < p j :=
    (typein_lt_typein T).mpr (Prod.Lex.left _ _ h)
  have wf : WellFounded T := IsWellFounded.wf
  have hstart (i : α.ToType) :
      ∃ j, l i ≤ r j ∧ ∀ k, l i ≤ r k → p j ≤ p k := by
    obtain ⟨j, hj, hm⟩ := wf.has_min {k | l i ≤ r k} ⟨i, hle i⟩
    exact ⟨j, hj, fun k hk => (typein_le_typein T).mpr (hm k hk)⟩
  choose m hm hmin using hstart
  refine ⟨fun i => p (m i), p, fun i => hmin i i (hle i), ?_, ?_, ?_⟩
  · intro i
    have h := Ordinal.card_le_card (typein_lt_type T i).le
    rw [Ordinal.card_type, Cardinal.mk_toType] at h
    exact h
  · intro t
    let s := {i | p (m i) ≤ t ∧ t ≤ p i}
    change s.Finite
    rcases s.eq_empty_or_nonempty with he | hn
    · rw [he]
      exact Set.finite_empty
    obtain ⟨j, hj, hfirst⟩ := wf.has_min s hn
    refine (hf (r j)).subset ?_
    intro i hi
    have hji : p j ≤ p i := (typein_le_typein T).mpr (hfirst i hi)
    exact ⟨le_of_not_gt fun h => (hlt (h.trans_le (hm i))).not_ge (hi.1.trans hj.2),
      le_of_not_gt fun h => (hlt h).not_ge hji⟩
  · intro i j hij
    exact lt_of_not_ge fun h => hij.not_ge (hmin j i h)

end OMA.I601

open Cardinal Ordinal SimpleGraph

namespace OMA.I601

/-- Greedy interval packing. A selected right endpoint certifies that an interval
has escaped all earlier selected points. Choose one such witness per point. -/
theorem packing {V : Type} [Infinite V] (l r : V → Ordinal.{0})
    (hle : ∀ i, l i ≤ r i)
    (hf : ∀ t, {i | l i ≤ t ∧ t ≤ r i}.Finite) :
    ∃ s : Set V, #V ≤ #s ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x < l y ∨ r y < l x := by
  classical
  let F (t : Ordinal.{0}) (earlier : ∀ u : Ordinal.{0}, u < t → Prop) :=
    ∃ i, r i = t ∧ ∀ u (hu : u < t), earlier u hu → u < l i
  let p : Ordinal.{0} → Prop := wellFounded_lt.fix F
  have hp (t : Ordinal.{0}) : p t ↔ ∃ i, r i = t ∧ ∀ u, u < t → p u → u < l i := by
    exact Iff.of_eq (WellFounded.fix_eq wellFounded_lt F t)
  choose! g hg hsep using fun t => (hp t).mp
  let s : Set V := {i | p (r i) ∧ g (r i) = i}
  have hit (i : V) : ∃ t, l i ≤ t ∧ t ≤ r i ∧ p t := by
    by_contra h
    refine h ⟨r i, hle i, le_rfl, (hp _).mpr ⟨i, rfl, ?_⟩⟩
    exact fun u hu hpu => lt_of_not_ge fun hle' => h ⟨u, hle', hu.le, hpu⟩
  let U (j : s) := {i | l i ≤ r j.val ∧ r j.val ≤ r i}
  have hfin (j : s) : (U j).Finite := hf _
  have hcover : (⋃ j, U j) = Set.univ := by
    refine Set.eq_univ_of_forall fun i => ?_
    obtain ⟨t, ht₁, ht₂, ht⟩ := hit i
    have hgs : g t ∈ s := by
      change p (r (g t)) ∧ g (r (g t)) = g t
      rw [hg t ht]
      exact ⟨ht, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨g t, hgs⟩, ?_⟩
    change l i ≤ r (g t) ∧ r (g t) ≤ r i
    rw [hg t ht]
    exact ⟨ht₁, ht₂⟩
  have hs : Infinite s := by
    by_contra! h
    have hsub := Set.finite_iUnion hfin
    rw [hcover] at hsub
    exact Set.infinite_univ hsub
  refine ⟨s, ?_, ?_⟩
  · calc
      #V = #(⋃ j, U j) := by rw [hcover, mk_univ]
      _ ≤ #s * ⨆ j, #(U j) := mk_iUnion_le U
      _ ≤ #s * ℵ₀ := mul_le_mul_right (ciSup_le' fun j =>
        (lt_aleph0_iff_subtype_finite.mpr (hfin j)).le) _
      _ = #s := mk_mul_aleph0_eq
  · rintro x ⟨hpx, hx⟩ y ⟨hpy, hy⟩ hxy
    rcases lt_trichotomy (r x) (r y) with h | h | h
    · exact Or.inl (hy ▸ hsep _ hpy _ h hpx)
    · exact False.elim (hxy (hx.symm.trans ((congrArg g h).trans hy)))
    · exact Or.inr (hx ▸ hsep _ hpx _ h hpy)

theorem initial {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) :
    Erdos601.HasPathOrIndepSetOfType κ.ord := by
  intro G
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨l, r, hle, hf, he⟩ := represent G h
  have : Infinite κ.ord.ToType := Cardinal.infinite_iff.mpr (by
    rw [mk_toType, card_ord]
    exact hκ)
  have hfin (t) : {i | l i ≤ t ∧ t ≤ r i}.Finite :=
    (hf t).subset (fun _ hi => ⟨Set.mem_univ _, hi⟩)
  obtain ⟨s, hs, hsep⟩ := packing l r (fun i => hle _ (Set.mem_univ i)) hfin
  refine ⟨s, (isIndepSet_iff G).mpr ?_, le_antisymm ?_ ?_⟩
  · intro x hx y hy hxy hEdge
    obtain ⟨h₁, h₂⟩ := he x (Set.mem_univ _) y (Set.mem_univ _) hEdge
    exact (hsep x hx y hy hxy).elim (not_lt_of_ge h₂) (not_lt_of_ge h₁)
  · exact (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
  · rw [mk_toType, card_ord] at hs
    exact (ord_le_ord.mpr hs).trans (ord_le_type _)

end OMA.I601

/-- The interval criterion. It suffices to test endpoints strictly below
the successor cardinal of the size of the index order. -/
def OMA.answer : Ordinal.{0} → Prop := fun α =>
  ∀ l r : α.ToType → Ordinal.{0},
    (∀ i, l i ≤ r i) → (∀ i, (r i).card ≤ α.card) →
    (∀ t, {i | l i ≤ t ∧ t ≤ r i}.Finite) →
    ∃ e : α.ToType ↪o α.ToType, ∀ x y, x ≠ y →
      r (e x) < l (e y) ∨ r (e y) < l (e x)

namespace OMA.I601

/-- Both implications work without a limit assumption. -/
theorem criterion (α : Ordinal.{0}) : Erdos601.HasPathOrIndepSetOfType α ↔ OMA.answer α := by
  constructor
  · exact fun hp l r hle _ hf => forward hp l r hle hf
  intro pack G
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨l, r, hle, hf, he⟩ := represent G h
  obtain ⟨L, R, hLR, hcard, hfin, hsep⟩ := bounded l r
    (fun i => hle i (Set.mem_univ _)) (fun t => (hf t).subset
      (fun _ hi => ⟨Set.mem_univ _, hi⟩))
  obtain ⟨e, hp⟩ := pack L R hLR hcard hfin
  refine ⟨Set.range e, (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
    obtain ⟨h₁, h₂⟩ := he _ (Set.mem_univ _) _ (Set.mem_univ _) hadj
    rcases hp i j (fun heq => hne (congrArg e heq)) with hij | hji
    · exact (hsep _ _ hij).not_ge h₂
    · exact (hsep _ _ hji).not_ge h₁
  · exact (OrderEmbedding.orderIso (f := e)).ordinalType_congr.symm.trans
      (Ordinal.type_toType α)

end OMA.I601

theorem OMA.solution : Erdos601.erdos_601.answer = OMA.answer → type_of% @Erdos601.erdos_601 := by
  intro h
  rw [h]
  exact fun α _ => OMA.I601.criterion α
