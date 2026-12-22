/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Common completions and disagreement graphs
@Nerfvuoefvbuof with Codex
-/
import Erdos161Edges

open Finset
open scoped Classical
namespace Common161
variable {α ι : Type*}

/-- Both orientations appear here, avoiding a symmetry side condition. -/
def complete (E : α → α → Prop) (V : Finset α) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → E x y

noncomputable def height (E : α → α → Prop) (V : Finset α) : ℕ :=
  (V.powerset.filter (complete E)).sup Finset.card

theorem attained (E : α → α → Prop) (V : Finset α) :
    ∃ W ⊆ V, complete E W ∧ W.card = height E V := by
  have he : complete E ∅ := by simp [complete]
  obtain ⟨T,hT,ht⟩ := exists_mem_eq_sup (V.powerset.filter (complete E))
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩ Finset.card
  exact ⟨T,mem_powerset.mp (mem_filter.mp hT).1,(mem_filter.mp hT).2,ht.symm⟩

theorem upper {E : α → α → Prop} {U V : Finset α} (hs : U ⊆ V)
    (hc : complete E U) : U.card ≤ height E V :=
  le_sup (mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩)

theorem height_mono (E : α → α → Prop) {U V : Finset α} (hs : U ⊆ V) :
    height E U ≤ height E V := by
  obtain ⟨W,hW,hc,hw⟩ := attained E U
  exact hw.symm.le.trans (upper (hW.trans hs) hc)

variable [DecidableEq α]
noncomputable def nb (E : α → α → Prop) (V : Finset α) (x : α) :=
  V.filter (fun y => x ≠ y ∧ E x y ∧ E y x)

theorem drop (E : α → α → Prop) {V : Finset α} {x : α} (hx : x ∈ V) :
    height E (nb E V x) < height E V := by
  obtain ⟨W,hW,hc,hw⟩ := attained E (nb E V x)
  have hw' : ∀ y ∈ W, y ∈ V ∧ x ≠ y ∧ E x y ∧ E y x :=
    fun _ hy => mem_filter.mp (hW hy)
  have hn : x ∉ W := fun h => (hw' x h).2.1 rfl
  have hi : complete E (insert x W) := by
    intro a ha b hb hne
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · exact (hne (ha'.trans hb'.symm)).elim
    · rw [ha']; exact (hw' _ hb').2.2.1
    · rw [hb']; exact (hw' _ ha').2.2.2
    · exact hc _ ha' _ hb' hne
  have ht : insert x W ⊆ V := insert_subset hx (fun y hy => (hw' y hy).1)
  have h := upper ht hi
  rw [card_insert_of_notMem hn, hw] at h
  exact h

noncomputable def potential (E : ι → α → α → Prop) (I : Finset ι) (U : Finset α) :=
  ∑ i ∈ I, height (E i) U

omit [DecidableEq α] in
theorem potential_mono (E : ι → α → α → Prop) (I : Finset ι) {U V : Finset α}
    (hs : U ⊆ V) : potential E I U ≤ potential E I V :=
  sum_le_sum (fun i _ => height_mono (E i) hs)

theorem potential_drop (E : ι → α → α → Prop) {I : Finset ι} {V : Finset α}
    {i : ι} (hi : i ∈ I) {x : α} (hx : x ∈ V) :
    potential E I (nb (E i) V x) < potential E I V := by
  have hs : nb (E i) V x ⊆ V := filter_subset _ _
  exact sum_lt_sum (fun j _ => height_mono (E j) hs) ⟨i,hi,drop (E i) hx⟩

/-- Add up the exceptions at a pivot and choose one of two reference colors. -/
theorem keep_half (V N : Finset α) (B : ι → Finset α) (I : Finset ι)
    (f : α → Bool) (D L : ℕ) (hd : 0 < D)
    (hdens : V.card ≤ D*N.card) (hL : D*(I.card+2) ≤ L)
    (hsmall : ∀ i ∈ I, L*(B i).card ≤ V.card) :
    ∃ c : Bool, ∃ W ⊆ N, V.card ≤ L*W.card ∧
      ∀ y ∈ W, f y = c ∧ ∀ i ∈ I, y ∉ B i := by
  let T := I.biUnion B
  let U := N \ T
  have hs : L*T.card ≤ I.card*V.card := by
    calc
      L*T.card ≤ L*(∑ i ∈ I, (B i).card) := Nat.mul_le_mul_left L card_biUnion_le
      _ = ∑ i ∈ I, L*(B i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, V.card := sum_le_sum hsmall
      _ = I.card*V.card := by rw [sum_const,smul_eq_mul]
  have hnu : N.card ≤ U.card+T.card := card_le_card_sdiff_add_card
  have h2 : 2*V.card ≤ L*U.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    have ha := Nat.mul_le_mul_right V.card hL
    have hb := Nat.mul_le_mul_left L hdens
    have hc := Nat.mul_le_mul_left (D*L) hnu
    have he := Nat.mul_le_mul_left D hs
    nlinarith only [ha,hb,hc,he]
  obtain ⟨c,hc⟩ : ∃ c : Bool, U.card ≤ 2*(U.filter (fun x => f x = c)).card := by
    have he : U.filter (fun x => f x = false) = U.filter (fun x => ¬ f x = true) := by
      ext x; simp
    have h := card_filter_add_card_filter_not (s := U) (fun x => f x = true)
    rw [← he] at h
    by_cases ht : U.card ≤ 2*(U.filter (fun x => f x = true)).card
    · exact ⟨true,ht⟩
    · exact ⟨false,by omega⟩
  refine ⟨c,U.filter (fun x => f x = c), (filter_subset _ _).trans sdiff_subset, ?_, ?_⟩
  · have ha := Nat.mul_le_mul_left L hc
    rw [← mul_assoc, mul_comm L 2, mul_assoc] at ha
    omega
  · intro y hy
    exact ⟨(mem_filter.mp hy).2, fun i hi h => (mem_sdiff.mp (mem_filter.mp hy).1).2
      (mem_biUnion.mpr ⟨i,hi,h⟩)⟩

variable [DecidableEq ι]
/-- Abstract nested choices. Every pivot adds up to a new block of tests. -/
def chain (E : ι → α → α → Prop) (add : α → Finset ι)
    (J : α → α → Prop) (f : α → α → Bool) :
    ℕ → Finset ι → Finset α → Prop
  | 0, _, _ => True
  | q+1, I, V => ∃ x ∈ V, ∃ c : Bool, ∃ W ⊆ nb J V x,
    (∀ y ∈ W, f x y = c ∧ ∀ i ∈ I, y ∉ nb (E i) V x) ∧
    chain E add J f q (I ∪ add x) W

omit [DecidableEq ι] in
theorem prune (E : ι → α → α → Prop) (I : Finset ι)
    (L d : ℕ) (hL : 1 ≤ L) (V : Finset α)
    (hs : L^(d + potential E I V) ≤ V.card) :
    ∃ U ⊆ V, L^(d + potential E I U) ≤ U.card ∧
      ∀ x ∈ U, ∀ i ∈ I, L*(nb (E i) U x).card ≤ U.card := by
  by_cases h : ∀ x ∈ V, ∀ i ∈ I, L*(nb (E i) V x).card ≤ V.card
  · exact ⟨V,Subset.rfl,hs,h⟩
  push Not at h
  obtain ⟨x,hx,i,hi,hd⟩ := h
  let T := nb (E i) V x
  have ht : T ⊆ V := filter_subset _ _
  have hp : potential E I T < potential E I V := potential_drop E hi hx
  have hnew : L^(d + potential E I T) ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < L by omega)
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right hL (show d + potential E I T + 1 ≤ d + potential E I V
      by omega)).trans (hs.trans hd.le)
  obtain ⟨U,hu,hs',ha⟩ := prune E I L d hL T hnew
  exact ⟨U,hu.trans ht,hs',ha⟩
termination_by potential E I V

/-- Even when each new pivot introduces more graphs, a sufficiently
    large pool gives a sequence meeting all previous tests. -/
theorem select_chain (E : ι → α → α → Prop) (add : α → Finset ι)
    (J : α → α → Prop) (f : α → α → Bool)
    (V : Finset α) (D L a r : ℕ) (hd : 0 < D) (hl : 1 ≤ L)
    (degree : ∀ U ⊆ V, D ≤ U.card → ∃ x ∈ U, U.card ≤ D*(nb J U x).card)
    (newtests : ∀ x ∈ V, (add x).card ≤ a)
    (cost : ∀ x ∈ V, ∀ W ⊆ nb J V x, potential E (add x) W ≤ r)
    (q : ℕ) (I : Finset ι) (S : Finset α) (hsub : S ⊆ V)
    (hbud : D*(I.card+q*a+2) ≤ L)
    (hs : L^(q*(r+1)+potential E I S) ≤ S.card) :
    chain E add J f q I S := by
  induction q generalizing I S with
  | zero => trivial
  | succ q ih =>
    obtain ⟨U,hu,hn,hsparse⟩ := prune E I L ((q+1)*(r+1)) hl S hs
    have huv := hu.trans hsub
    have hL : D*(I.card+2) ≤ L := le_trans (Nat.mul_le_mul_left D (by omega)) hbud
    have hD : D ≤ U.card := by
      calc
        D ≤ D*(I.card+2) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ L := hL
        _ = L^1 := by simp
        _ ≤ L^((q+1)*(r+1)+potential E I U) := Nat.pow_le_pow_right hl (by
          rw [Nat.succ_mul]; omega)
        _ ≤ U.card := hn
    obtain ⟨x,hx,hdeg⟩ := degree U huv hD
    obtain ⟨c,W,hw,hsize,hf⟩ := keep_half U (nb J U x)
      (fun i => nb (E i) U x) I (f x) D L hd hdeg hL (hsparse x hx)
    have hwu : W ⊆ U := hw.trans (filter_subset _ _)
    have hnb : ∀ T : Finset α, U ⊆ T → W ⊆ nb J T x := by
      intro T hT y hy
      exact mem_filter.mpr ⟨hT (hwu hy),(mem_filter.mp (hw hy)).2⟩
    rw [chain]
    refine ⟨x,hu hx,c,W,hnb S hu,?_,?_⟩
    · intro y hy
      refine ⟨(hf y hy).1,fun i hi hh => (hf y hy).2 i hi ?_⟩
      exact mem_filter.mpr ⟨hwu hy,(mem_filter.mp hh).2⟩
    · apply ih _ _ (hwu.trans huv)
      · have hi := card_union_le I (add x)
        have hc := newtests x (huv hx)
        apply le_trans _ hbud
        apply Nat.mul_le_mul_left
        rw [Nat.succ_mul]
        omega
      · have ha := cost x (huv hx) W (hnb V huv)
        have hb := potential_mono E I hwu
        have hsum : potential E (I ∪ add x) W ≤ potential E I W + potential E (add x) W := by
          unfold potential
          rw [← sum_union_inter]
          exact Nat.le_add_right _ _
        apply Nat.le_of_mul_le_mul_left _ (show 0 < L by omega)
        rw [← pow_succ']
        refine le_trans (Nat.pow_le_pow_right hl ?_) (hn.trans hsize)
        rw [Nat.succ_mul]
        omega

theorem mixed26 {x y : ℕ} (hx : x ≤ 286) (hy : y ≤ 286)
    (h : 572 ≤ x+y) : x = 286 ∧ y = 286 := by omega


/-- A disagreement with the reference color, split according to that color. -/
def diff (J : α → α → Prop) (f : α → α → Bool)
    (c : Finset α → Bool) (i : α × Bool) (x y : α) : Prop :=
  J x y ∧ f x y = i.2 ∧ c {i.1,x,y} ≠ i.2

def tests (x : α) : Finset (α × Bool) := {(x,true),(x,false)}

structure good (J : α → α → Prop) (f : α → α → Bool)
    (c : Finset α → Bool) (I : Finset (α × Bool))
    (V : Finset α) (b : Bool) (S : Finset α) : Prop where
  sub : S ⊆ V
  pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    J x y ∧ f x y = b ∧ ∀ i ∈ I, ¬diff J f c i x y
  tri : ∀ T ⊆ S, T.card = 3 → c T = b

variable {J : α → α → Prop} {f : α → α → Bool} {c : Finset α → Bool}
    {I : Finset (α × Bool)} {V W S : Finset α} {b : Bool} {x : α}

theorem good.relax (h : good J f c (I ∪ tests x) W b S) (hw : W ⊆ V) :
    good J f c I V b S := by
  refine ⟨h.sub.trans hw, ?_, h.tri⟩
  intro y hy z hz hne
  obtain ⟨hj,hf,ha⟩ := h.pair y hy z hz hne
  exact ⟨hj,hf,fun i hi => ha i (mem_union_left _ hi)⟩

theorem good.prepend (js : ∀ x y, J x y → J y x)
    (fs : ∀ x y, f x y = f y x)
    (hx : x ∈ V) (hw : W ⊆ nb J V x)
    (hstep : ∀ y ∈ W, f x y = b ∧ ∀ i ∈ I, y ∉ nb (diff J f c i) V x)
    (h : good J f c (I ∪ tests x) W b S) :
    good J f c I V b (insert x S) := by
  have hr := h.relax (hw.trans (filter_subset _ _))
  have hn : ∀ y ∈ S, y ∈ V ∧ x ≠ y ∧ J x y ∧ J y x :=
    fun y hy => mem_filter.mp (hw (h.sub hy))
  have both : ∀ i y, diff J f c i x y ↔ diff J f c i y x := by
    intro i y
    have he : ({i.1,x,y} : Finset α) = {i.1,y,x} := by
      ext z; simp [or_left_comm,or_comm]
    unfold diff
    rw [he, fs x y, show J x y ↔ J y x from ⟨js _ _,js _ _⟩]
  have ha : ∀ y ∈ S, ∀ i ∈ I, ¬diff J f c i x y := by
    intro y hy i hi he
    exact (hstep y (h.sub hy)).2 i hi (mem_filter.mpr
      ⟨(hn _ hy).1,(hn _ hy).2.1,he,(both i y).mp he⟩)
  refine ⟨insert_subset hx hr.sub,?_,?_⟩
  · intro y hy z hz hne
    rcases mem_insert.mp hy with hy'|hy' <;> rcases mem_insert.mp hz with hz'|hz'
    · exact (hne (hy'.trans hz'.symm)).elim
    · rw [hy']
      exact ⟨(hn _ hz').2.2.1,(hstep _ (h.sub hz')).1,ha _ hz'⟩
    · rw [hz',fs y x]
      exact ⟨(hn _ hy').2.2.2,(hstep _ (h.sub hy')).1,
        fun i hi he => ha _ hy' i hi ((both i y).mpr he)⟩
    · exact hr.pair y hy' z hz' hne
  · intro T ht hc
    by_cases hm : x ∈ T
    · have h2 : (T.erase x).card = 2 := by rw [card_erase_of_mem hm,hc]
      obtain ⟨y,z,hne,he⟩ := card_eq_two.mp h2
      have hh : T.erase x ⊆ S := by
        intro v hv
        obtain ⟨hv1,hv2⟩ := mem_erase.mp hv
        exact (mem_insert.mp (ht hv2)).resolve_left hv1
      rw [he] at hh
      obtain ⟨hj,hf,hd⟩ := h.pair y (hh (by simp)) z (hh (by simp)) hne
      have hi : (x,b) ∈ I ∪ tests x := by cases b <;> simp [tests]
      rw [← insert_erase hm,he]
      exact not_ne_iff.mp (fun hbad => hd (x,b) hi ⟨hj,hf,hbad⟩)
    · apply hr.tri T _ hc
      intro v hv
      exact (mem_insert.mp (ht hv)).resolve_left (fun he => hm (he ▸ hv))

theorem middle (js : ∀ x y, J x y → J y x) (fs : ∀ x y, f x y = f y x)
    (q : ℕ) (h : chain (diff J f c) tests J f q I V) :
    ∃ A B, good J f c I V true A ∧ good J f c I V false B ∧ A.card+B.card=q := by
  induction q generalizing V I with
  | zero =>
    refine ⟨∅,∅,?_,?_,by simp⟩ <;>
      refine ⟨empty_subset _, by simp, ?_⟩ <;>
      intro T ht hc <;> simp [subset_empty.mp ht] at hc
  | succ q ih =>
    rw [chain] at h
    obtain ⟨x,hx,v,W,hw,hstep,hc⟩ := h
    obtain ⟨A,B,hA,hB,hs⟩ := ih hc
    have hn : x ∉ W := fun hh => (mem_filter.mp (hw hh)).2.1 rfl
    have hw' : W ⊆ V := hw.trans (filter_subset _ _)
    cases v with
    | true =>
      refine ⟨insert x A,B,hA.prepend js fs hx hw hstep,hB.relax hw',?_⟩
      rw [card_insert_of_notMem (fun h => hn (hA.sub h))]
      omega
    | false =>
      refine ⟨A,insert x B,hA.relax hw',hB.prepend js fs hx hw hstep,?_⟩
      rw [card_insert_of_notMem (fun h => hn (hB.sub h))]
      omega


/-- If the triple coloring has neither prohibited clique, every symmetric
    reference coloring has a clique of pairs with an opposite common apex. -/
theorem common (js : ∀ x y, J x y → J y x) (fs : ∀ x y, f x y = f y x)
    (D L k t : ℕ) (hd : 0 < D) (hl : 1 ≤ L)
    (degree : ∀ U ⊆ V, D ≤ U.card → ∃ x ∈ U, U.card ≤ D*(nb J U x).card)
    (budget : D*((t+26)*2+2) ≤ L)
    (size : L^((t+26)*(2*k+1)) ≤ V.card)
    (red : ∀ S ⊆ V, (∀ T ⊆ S, T.card = 3 → c T = true) → S.card < 26)
    (blue : ∀ S ⊆ V, (∀ T ⊆ S, T.card = 3 → c T = false) → S.card < t) :
    ∃ x ∈ V, ∃ Y ⊆ nb J V x, k ≤ Y.card ∧
      ∃ b : Bool, complete (diff J f c (x,b)) Y := by
  by_contra h
  have cost : ∀ x ∈ V, ∀ W ⊆ nb J V x,
      potential (diff J f c) (tests x) W ≤ 2*k := by
    intro x hx W hw
    have each : ∀ i ∈ tests x, height (diff J f c i) W ≤ k := by
      intro i hi
      obtain ⟨Y,hy,hc,he⟩ := attained (diff J f c i) W
      have hi' : i = (x,i.2) := by
        simp only [tests,mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl <;> rfl
      by_contra! hbig
      exact h ⟨x,hx,Y,hy.trans hw,by omega,i.2,by rw [← hi']; exact hc⟩
    unfold potential
    have hc : (tests x).card = 2 := by simp [tests]
    have ht := sum_le_sum each
    rw [sum_const,smul_eq_mul,hc] at ht
    exact ht
  have hq := select_chain (diff J f c) tests J f V D L 2 (2*k) hd hl degree
    (by intro x _; simp [tests]) cost (t+26) ∅ V Subset.rfl
    (by simpa using budget) (by simpa [potential] using size)
  obtain ⟨A,B,ha,hb,hn⟩ := middle js fs (t+26) hq
  have hA := red A ha.sub ha.tri
  have hB := blue B hb.sub hb.tri
  omega


/-- One fixed graph H and six possible disagreement graphs for each pivot.
    A tag in Fin 3 can encode the pair receiving the red triple. -/
abbrev Index (α : Type*) := Option ((α × Bool) × Fin 3)

def six (x : α) : Finset (Index α) :=
  univ.image (fun p : Bool × Fin 3 => some ((x,p.1),p.2))

theorem six_mem (x : α) (i : Index α) :
    i ∈ six x ↔ ∃ b j, i = some ((x,b),j) := by
  simp [six, Prod.exists, eq_comm]

theorem six_le (x : α) : (six x).card ≤ 6 := by
  unfold six
  exact card_image_le.trans (by simp)

def checkPair (J H : α → α → Prop) (f : α → α → Bool)
    (c : Finset α → Bool) (tag : α → α → α → Fin 3) :
    Index α → α → α → Prop
  | none => H
  | some (i,j) => fun x y =>
    J i.1 x ∧ J i.1 y ∧ diff J f c i x y ∧ tag i.1 x y = j

variable {E H : α → α → Prop} {tag : α → α → α → Fin 3}

/-- Forget the tags and recover the chain for the graph with H removed. -/
theorem recover (js : ∀ x y, J x y → J y x)
    (hs : ∀ x y, H x y → H y x)
    (split : ∀ x y, E x y → ¬H x y → J x y)
    (ts : ∀ z x y, tag z x y = tag z y x)
    (q : ℕ) {T : Finset (Index α)}
    (hn : none ∈ T) (hall : ∀ i ∈ I, ∀ j, some (i,j) ∈ T)
    (hp : ∀ i ∈ I, ∀ y ∈ V, J i.1 y)
    (h : chain (checkPair J H f c tag) six E f q T V) :
    chain (diff J f c) tests J f q I V := by
  induction q generalizing V I T with
  | zero => trivial
  | succ q ih =>
    rw [chain] at h ⊢
    obtain ⟨x,hx,b,U,hu,hstep,hc⟩ := h
    have sub : U ⊆ V := hu.trans (filter_subset _ _)
    have adj : ∀ y ∈ U, J x y := by
      intro y hy
      obtain ⟨hv,ne,he,_⟩ := mem_filter.mp (hu hy)
      apply split x y he
      intro he'
      exact (hstep y hy).2 none hn (mem_filter.mpr ⟨hv,ne,he',hs x y he'⟩)
    refine ⟨x,hx,b,U,?_,?_,?_⟩
    · exact fun y hy => mem_filter.mpr ⟨sub hy,(mem_filter.mp (hu hy)).2.1,
        adj y hy,js _ _ (adj y hy)⟩
    · intro y hy
      refine ⟨(hstep y hy).1,?_⟩
      intro i hi he
      obtain ⟨hv,ne,h1,h2⟩ := mem_filter.mp he
      have px := hp i hi x hx
      have py := hp i hi y hv
      exact (hstep y hy).2 _ (hall i hi (tag i.1 x y)) (mem_filter.mpr
        ⟨hv,ne,⟨px,py,h1,rfl⟩,⟨py,px,h2,ts _ _ _⟩⟩)
    · refine ih (mem_union_left _ hn) ?_ ?_ hc
      · intro i hi j
        rcases mem_union.mp hi with h1|h1
        · exact mem_union_left _ (hall _ h1 _)
        · apply mem_union_right
          apply (six_mem _ _).mpr
          simp only [tests,mem_insert,mem_singleton] at h1
          rcases h1 with rfl|rfl <;> exact ⟨_,_,rfl⟩
      · intro i hi y hy
        rcases mem_union.mp hi with h1|h1
        · exact hp i h1 y (sub hy)
        · simp only [tests,mem_insert,mem_singleton] at h1
          rcases h1 with rfl|rfl <;> exact adj y hy

/-- Selection with a fixed exceptional graph and an arbitrary three-way
    split of each disagreement graph. J consists of the usable pairs. -/
theorem common_tagged (js : ∀ x y, J x y → J y x)
    (hs : ∀ x y, H x y → H y x)
    (split : ∀ x y, E x y → ¬H x y → J x y)
    (fs : ∀ x y, f x y = f y x) (ts : ∀ z x y, tag z x y = tag z y x)
    (D L k t : ℕ) (hd : 0 < D) (hl : 1 ≤ L)
    (degree : ∀ U ⊆ V, D ≤ U.card → ∃ x ∈ U, U.card ≤ D*(nb E U x).card)
    (budget : D*((t+26)*6+3) ≤ L)
    (size : L^((t+26)*(6*k+1)+height H V) ≤ V.card)
    (red : ∀ S ⊆ V, (∀ T ⊆ S, T.card = 3 → c T = true) → S.card < 26)
    (blue : ∀ S ⊆ V, (∀ T ⊆ S, T.card = 3 → c T = false) → S.card < t) :
    ∃ x ∈ V, ∃ Y ⊆ nb J V x, k ≤ Y.card ∧
      ∃ b : Bool, ∃ j : Fin 3,
        complete (fun u v => diff J f c (x,b) u v ∧ tag x u v = j) Y := by
  by_contra h
  let B := checkPair J H f c tag
  have cost : ∀ x ∈ V, ∀ W ⊆ nb E V x, potential B (six x) W ≤ 6*k := by
    intro x hx W hw
    have each : ∀ i ∈ six x, height (B i) W ≤ k := by
      intro i hi
      obtain ⟨b,j,rfl⟩ := (six_mem _ _).mp hi
      obtain ⟨Y,hy,hc,he⟩ := attained (B (some ((x,b),j))) W
      by_contra! big
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Y.card by omega)
      have sub : Y.erase z ⊆ nb J V x := by
        intro y hyy
        obtain ⟨ne,hm⟩ := mem_erase.mp hyy
        obtain ⟨hv,ne',_⟩ := mem_filter.mp (hw (hy hm))
        have hj : J x y := (hc y hm z hz ne).1
        exact mem_filter.mpr ⟨hv,ne',hj,js _ _ hj⟩
      apply h
      refine ⟨x,hx,Y.erase z,sub,?_,b,j,?_⟩
      · rw [card_erase_of_mem hz]
        omega
      · intro u hu v hv ne
        exact (hc u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) ne).2.2
    unfold potential
    apply le_trans (sum_le_sum each)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right k (six_le x)
  have hq := select_chain B six E f V D L 6 (6*k) hd hl degree
    (fun x _ => six_le x) cost (t+26) {none} V Subset.rfl
    (by
      rw [card_singleton, show 1+(t+26)*6+2 = (t+26)*6+3 by omega]
      exact budget)
    (by simpa [potential,B,checkPair] using size)
  have hc := recover (I := ∅) js hs split ts (t+26) (by simp) (by simp) (by simp) hq
  obtain ⟨A,B',ha,hb,hn⟩ := middle js fs (t+26) hc
  have hA := red A ha.sub ha.tri
  have hB := blue B' hb.sub hb.tri
  omega

end Common161

#print axioms Common161.attained
#print axioms Common161.upper
#print axioms Common161.height_mono
#print axioms Common161.drop
#print axioms Common161.potential_mono
#print axioms Common161.potential_drop
#print axioms Common161.keep_half
#print axioms Common161.prune
#print axioms Common161.select_chain
#print axioms Common161.mixed26
#print axioms Common161.middle
#print axioms Common161.common
#print axioms Common161.six_mem
#print axioms Common161.six_le
#print axioms Common161.recover
#print axioms Common161.common_tagged
