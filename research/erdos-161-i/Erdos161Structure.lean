/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | A quadratic Ramsey bound for a class of triple colorings
@Nerfvuoefvbuof with Codex

Partial result. The unconditional part covers binary hierarchies.
The comparison theorem requires a lower-density hypothesis on pair tests.
Neither hypothesis is assumed for a general triple coloring.
See Structure.md for the proof in words, limitations and source credits.
-/
import Erdos161Multiplicity

/-! ## Mixed triples and joining two sets -/

open Finset Mubayi.Ramsey

namespace Split161

variable {n : ℕ} {c : Finset (Fin n) → Bool} {b : Bool} {X Y : Finset (Fin n)}

def Across (c : Finset (Fin n) → Bool) (b : Bool) (X Y : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ z ∈ Y, c {x,y,z} = b

lemma Across.shrink {A B : Finset (Fin n)} (h : Across c b X Y)
    (ha : A ⊆ X) (hb : B ⊆ Y) : Across c b A B := by
  intro x hx y hy hxy z hz
  exact h x (ha hx) y (ha hy) hxy z (hb hz)

lemma join_mono (hd : Disjoint X Y) (hx : Mono 3 c b X) (hy : Mono 3 c b Y)
    (hxy : Across c b X Y) (hyx : Across c b Y X) : Mono 3 c b (X ∪ Y) := by
  -- The split is disjoint in applications. The membership argument also works for overlaps.
  have _ := hd
  intro e he hc
  obtain ⟨x,y,z,hne,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  simp only [insert_subset_iff, singleton_subset_iff, mem_union] at he
  have h₁ : ({x,y,z} : Finset (Fin n)) = {x,z,y} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  have h₂ : ({x,y,z} : Finset (Fin n)) = {y,z,x} := by
    ext a
    simp only [mem_insert, mem_singleton]
    tauto
  rcases he with ⟨hx'|hx',hy'|hy',hz'|hz'⟩
  · exact hx _ (by simp [insert_subset_iff, hx', hy', hz']) hc
  · exact hxy x hx' y hy' hne z hz'
  · rw [h₁]
    exact hxy x hx' z hz' hxz y hy'
  · rw [h₂]
    exact hyx y hy' z hz' hyz x hx'
  · rw [h₂]
    exact hxy y hy' z hz' hyz x hx'
  · rw [h₁]
    exact hyx x hx' z hz' hxz y hy'
  · exact hyx x hx' y hy' hne z hz'
  · exact hy _ (by simp [insert_subset_iff, hx', hy', hz']) hc

end Split161

/-! ## A product criterion for general triple colorings -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Split161

variable {n : ℕ} {c : Finset (Fin n) → Bool} {S T X Y : Finset (Fin n)} {b : Bool}

noncomputable def cap (c : Finset (Fin n) → Bool) (b : Bool) (S : Finset (Fin n)) : ℕ :=
  (S.powerset.filter (Mono 3 c b)).sup Finset.card

lemma attain (c : Finset (Fin n) → Bool) (b : Bool) (S : Finset (Fin n)) :
    ∃ T ⊆ S, Mono 3 c b T ∧ T.card = cap c b S := by
  have empty : Mono 3 c b ∅ := by
    intro e he h3
    simp [subset_empty.mp he] at h3
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup (S.powerset.filter (Mono 3 c b))
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩ Finset.card
  exact ⟨T,mem_powerset.mp (mem_filter.mp hT).1,(mem_filter.mp hT).2,he.symm⟩

lemma le_cap (hs : T ⊆ S) (hm : Mono 3 c b T) : T.card ≤ cap c b S :=
  le_sup (mem_filter.mpr ⟨mem_powerset.mpr hs,hm⟩)

lemma cap_mono (c : Finset (Fin n) → Bool) (b : Bool) (hs : T ⊆ S) :
    cap c b T ≤ cap c b S := by
  obtain ⟨W,hw,hm,he⟩ := attain c b T
  exact he.symm.le.trans (le_cap (hw.trans hs) hm)

lemma small_le_cap (c : Finset (Fin n) → Bool) (b : Bool) {r : ℕ}
    (hr : r ≤ 2) (hs : r ≤ S.card) : r ≤ cap c b S := by
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hs
  apply he.symm.le.trans
  apply le_cap ht
  intro e hu h3
  have := card_le_card hu
  omega

/-- Only triples meeting both parts are prescribed. -/
structure Block (c : Finset (Fin n) → Bool) (b : Bool) (S X Y : Finset (Fin n)) : Prop where
  left : X ⊆ S
  right : Y ⊆ S
  posL : X.Nonempty
  posR : Y.Nonempty
  disj : Disjoint X Y
  lr : Across c b X Y
  rl : Across c b Y X

lemma Block.cap_add (h : Block c b S X Y) :
    cap c b X + cap c b Y ≤ cap c b S := by
  obtain ⟨A,ha,ma,ea⟩ := attain c b X
  obtain ⟨B,hb,mb,eb⟩ := attain c b Y
  have hd := Disjoint.mono ha hb h.disj
  rw [← ea,← eb,← card_union_of_disjoint hd]
  exact le_cap (union_subset (ha.trans h.left) (hb.trans h.right))
    (join_mono hd ma mb (h.lr.shrink ha hb) (h.rl.shrink hb ha))

/-- No relation between the two choices of blocks is required. -/
def Rich (c : Finset (Fin n) → Bool) (D : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ X Y Z W : Finset (Fin n), Block c true S X Y ∧ Block c false S Z W ∧
    S.card^2 ≤ 2^(D*(cap c true S + cap c false S)) * (X.card*Y.card) * (Z.card*W.card)

noncomputable def cost (c : Finset (Fin n) → Bool) (D : ℕ) (S : Finset (Fin n)) : ℕ :=
  2*D*((cap c true S - 1)*(cap c false S - 1))

lemma Block.product_le {D : ℕ} (h : Block c b S X Y)
    (ih : ∀ T ⊂ S, T.card ≤ 2^(cost c D T)) :
    X.card * Y.card ≤ 2^(2*D*((cap c b S-2)*(cap c (!b) S-1))) := by
  have hx : X ⊂ S := by
    obtain ⟨y,hy⟩ := h.posR
    exact (ssubset_iff_of_subset h.left).mpr ⟨y,h.right hy,disjoint_left.mp h.disj.symm hy⟩
  have hy : Y ⊂ S := by
    obtain ⟨x,hx'⟩ := h.posL
    exact (ssubset_iff_of_subset h.right).mpr ⟨x,h.left hx',disjoint_left.mp h.disj hx'⟩
  have one := small_le_cap c b (by decide : 1 ≤ 2) (card_pos.mpr h.posL)
  have two := small_le_cap c b (by decide : 1 ≤ 2) (card_pos.mpr h.posR)
  have sum := h.cap_add
  have est (T : Finset (Fin n)) (ht : T ⊆ S) :
      cost c D T ≤ 2*D*((cap c b T-1)*(cap c (!b) S-1)) := by
    have e : cost c D T = 2*D*((cap c b T-1)*(cap c (!b) T-1)) := by
      cases b <;> simp [cost,mul_comm]
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (cap_mono c (!b) ht) 1))
  refine (Nat.mul_le_mul (ih X hx) (ih Y hy)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add (est X h.left) (est Y h.right)).trans ?_
  rw [← mul_add, ← add_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma budget_finish {a b D : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    D*(a+b) + 2*D*((a-2)*(b-1)) + 2*D*((b-2)*(a-1)) ≤
      2*D*((a-1)*(b-1)) * 2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 2+i-1 = i+1 by omega,show 2+j-1 = j+1 by omega,
    show 2+i-2 = i by omega,show 2+j-2 = j by omega]
  nlinarith [Nat.zero_le (D*i),Nat.zero_le (D*j)]

theorem rich_bound {D : ℕ}
    (h : ∀ T ⊆ S, 2 ≤ T.card → Rich c D T) : S.card ≤ 2^(cost c D S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : 2 ≤ S.card
    · have ih' (T : Finset (Fin n)) (ht : T ⊂ S) : T.card ≤ 2^(cost c D T) :=
        ih T ht (fun U hu => h U (hu.trans ht.1))
      obtain ⟨X,Y,Z,W,hr,hb,sz⟩ := h S (Subset.refl _) hs
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      refine sz.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (hr.product_le ih'))
        (hb.product_le ih')).trans ?_)
      simp only [Bool.not_true,Bool.not_false,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (budget_finish (small_le_cap c true le_rfl hs) (small_le_cap c false le_rfl hs))
    · exact (by omega : S.card ≤ 1).trans (Nat.one_le_pow _ _ (by decide))

end Split161
#print axioms Split161.rich_bound

/-! ## Graph Ramsey on a sequence of leaves -/

open Finset Mubayi.Ramsey
namespace Split161
variable {n : ℕ} {c : Finset (Fin n) → Bool} {S : Finset (Fin n)}

/-- On a canonical set, the first two vertices in the specified order
    determine the color of a triple. -/
def Canonical (c : Finset (Fin n) → Bool) (S : Finset (Fin n)) : Prop :=
  ∃ p : Finset (Fin n) → Bool, ∃ ord : Fin n → ℕ, Set.InjOn ord ↑S ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ord x < ord y → ord y < ord z → c {x,y,z} = p {x,y}

private theorem pair_singleton (p : Finset (Fin n) → Bool) (d : Bool)
    (hs : 0 < S.card) : Clique 2 1 p d S := by
  obtain ⟨v,hv⟩ := card_pos.mp hs
  refine ⟨{v},singleton_subset_iff.mpr hv,card_singleton _,?_⟩
  intro E he he2
  have h := card_le_card he
  rw [he2,card_singleton] at h
  omega

/-- Use the neighborhood recursion with clique sizes indexed from one. -/
private theorem pair_bound (a b : ℕ) : Bound 2 (a+1) (b+1) (2^(a+b)) := by
  induction a generalizing b with
  | zero =>
    intro n U h p
    exact .inl (pair_singleton p false (lt_of_lt_of_le (by positivity) h))
  | succ a left =>
    induction b with
    | zero =>
      intro n U h p
      exact .inr (pair_singleton p true (lt_of_lt_of_le (by positivity) h))
    | succ b right =>
      intro n U h p
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card from lt_of_lt_of_le (by positivity) h)
      have hh : 2^(a+(b+1)) + 2^(a+1+b) - 1 ≤ (U.erase v).card := by
        rw [card_erase_of_mem hv]
        rw [← Nat.add_assoc,pow_succ] at h
        rw [show a+(b+1) = a+1+b by omega]
        omega
      rcases BalanceClassification.vertices _ _ n (U.erase v) hh
          (fun E => p (insert v E)) with hl | hr
      · obtain ⟨V,hV,sz,link⟩ := hl
        rcases left (b+1) n V sz.ge p with small | done
        · exact .inl (Mubayi.Ramsey.attach p hv hV link small)
        · exact .inr (clique_mono (hV.trans (erase_subset ..)) done)
      · obtain ⟨V,hV,sz,link⟩ := hr
        rcases right n V sz.ge p with done | small
        · exact .inl (clique_mono (hV.trans (erase_subset ..)) done)
        · exact .inr (Mubayi.Ramsey.attach p hv hV link small)

theorem canonical_bound {a b : ℕ} (hc : Canonical c S)
    (ha : ∀ T ⊆ S, Mono 3 c true T → T.card ≤ a)
    (hb : ∀ T ⊆ S, Mono 3 c false T → T.card ≤ b) :
    S.card ≤ 2^(a+b) := by
  obtain ⟨p,ord,hi,hp⟩ := hc
  have liftMono (T : Finset (Fin n)) (hT : T ⊆ S) (d : Bool) (hm : Mono 2 p d T) :
      Mono 3 c d T := by
    intro E he he3
    have test (x y z : Fin n) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
        (h : ord x < ord y) (h' : ord y < ord z) : c E = d := by
      have hxy : x ≠ y := fun e => h.ne (congrArg ord e)
      have hxz : x ≠ z := fun e => (h.trans h').ne (congrArg ord e)
      have hyz : y ≠ z := fun e => h'.ne (congrArg ord e)
      have eq : {x,y,z} = E := eq_of_subset_of_card_le
        (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
        (by rw [he3,card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩])
      rw [← eq,hp x (hT (he hx)) y (hT (he hy)) z (hT (he hz)) h h']
      exact hm _ (insert_subset (he hx) (singleton_subset_iff.mpr (he hy)))
        (card_eq_two.mpr ⟨x,y,hxy,rfl⟩)
    obtain ⟨x,y,z,hxy,hxz,hyz,eq⟩ := card_eq_three.mp he3
    have hx : x ∈ E := by simp [eq]
    have hy : y ∈ E := by simp [eq]
    have hz : z ∈ E := by simp [eq]
    have h1 : ord x ≠ ord y := fun e => hxy (hi (hT (he hx)) (hT (he hy)) e)
    have h2 : ord x ≠ ord z := fun e => hxz (hi (hT (he hx)) (hT (he hz)) e)
    have h3 : ord y ≠ ord z := fun e => hyz (hi (hT (he hy)) (hT (he hz)) e)
    rcases lt_or_gt_of_ne h1 with h | h
    · rcases lt_or_gt_of_ne h3 with h' | h'
      · exact test x y z hx hy hz h h'
      · rcases lt_or_gt_of_ne h2 with e | e
        · exact test x z y hx hz hy e h'
        · exact test z x y hz hx hy e h
    · rcases lt_or_gt_of_ne h2 with h' | h'
      · exact test y x z hy hx hz h h'
      · rcases lt_or_gt_of_ne h3 with e | e
        · exact test y z x hy hz hx e h'
        · exact test z y x hz hy hx e h
  by_contra! hs
  rw [add_comm a b] at hs
  rcases pair_bound b a n S hs.le p with ⟨T,hT,sz,hm⟩ | ⟨T,hT,sz,hm⟩
  · have h := hb T hT (liftMono T hT false hm)
    omega
  · have h := ha T hT (liftMono T hT true hm)
    omega

end Split161

/-! ## Binary hierarchies and auxiliary definitions -/

open Finset Mubayi.Ramsey
namespace Split161
variable {n : ℕ}

def Uniform (c : Finset (Fin n) → Bool) (S X Y : Finset (Fin n)) : Prop :=
  ∀ z : Fin n, z ∉ S → ∃ b, ∀ x ∈ X, ∀ y ∈ Y, c {x,y,z} = b

def Twins (c : Finset (Fin n) → Bool) (X Y : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ z ∈ Y, ∀ w ∈ Y, c {x,y,z} = c {x,y,w}

inductive Tree (c : Finset (Fin n) → Bool) : Finset (Fin n) → Prop where
  | leaf {S} : S.card ≤ 1 → Tree c S
  | node {X Y} : Tree c X → Tree c Y → Disjoint X Y →
      Uniform c (X ∪ Y) X Y → Twins c X Y → Twins c Y X → Tree c (X ∪ Y)

def Trail (c : Finset (Fin n) → Bool) (S W : Finset (Fin n)) : Prop :=
  ∃ p : Finset (Fin n) → Bool, ∃ ord : Fin n → ℕ, Set.InjOn ord ↑W ∧
    ∀ x, (x ∈ W ∨ x ∉ S) → ∀ y ∈ W, ∀ z ∈ W, (x ∈ W → ord x < ord y) →
      ord y < ord z → c {x,y,z} = p {x,y}

def Cover (c : Finset (Fin n) → Bool) (X Y : Finset (Fin n)) : Prop :=
  ∃ A ⊆ X, ∃ B ⊆ X, A.Nonempty ∧ B.Nonempty ∧ Across c true A Y ∧
    Across c false B Y ∧ X.card ≤ A.card*B.card

end Split161

/-! ## The two link graphs at a split -/

open Finset
namespace Split161
variable {n : ℕ} {c : Finset (Fin n) → Bool} {X Y A B : Finset (Fin n)}

private lemma unite_across {b : Bool} (hx : Across c b X B) (hy : Across c b Y B)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ B, c {x,y,z} = b) :
    Across c b (X ∪ Y) B := by
  intro x h1 y h2 hne z hz
  rcases mem_union.mp h1 with h1|h1 <;> rcases mem_union.mp h2 with h2|h2
  · exact hx x h1 y h2 hne z hz
  · exact h x h1 y h2 z hz
  · rw [insert_comm x y]
    exact h y h2 x h1 z hz
  · exact hy x h1 y h2 hne z hz

private lemma larger_across {b : Bool} (hx : X ⊆ A) (hy : Y ⊆ A)
    (hxn : X.Nonempty) (hyn : Y.Nonempty) (h1 : Across c b X B) (h2 : Across c b Y B) :
    ∃ Z ⊆ A, Z.Nonempty ∧ Across c b Z B ∧ X.card ≤ Z.card ∧ Y.card ≤ Z.card := by
  rcases le_total X.card Y.card with hl|hl
  · exact ⟨Y,hy,hyn,h2,hl,le_rfl⟩
  · exact ⟨X,hx,hxn,h1,le_rfl,hl⟩

/-- Every subset of the tree has the clique and independent set product
    bound for the link graph of any vertex on the other side. -/
lemma cover_of_tree (hx : Tree c X) (hd : Disjoint X Y) (h : Twins c X Y)
    (ha : A ⊆ X) (hb : B ⊆ Y) (hne : A.Nonempty) (hne' : B.Nonempty) :
    Cover c A B := by
  induction hx generalizing A with
  | leaf hs =>
    have small := (card_le_card ha).trans hs
    have ac (b : Bool) : Across c b A B := by
      intro x hx y hy hxy
      exact False.elim (small.not_gt (one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩))
    exact ⟨A,Subset.refl _,A,Subset.refl _,hne,hne,ac true,ac false,
      Nat.le_mul_of_pos_right _ (card_pos.mpr hne)⟩
  | @node L R _ _ hdis hu _ _ il ir =>
    have hL : L ⊆ L ∪ R := subset_union_left
    have hR : R ⊆ L ∪ R := subset_union_right
    have tl : Twins c L Y :=
      fun x hx y hy hne => h x (hL hx) y (hL hy) hne
    have tr : Twins c R Y :=
      fun x hx y hy hne => h x (hR hx) y (hR hy) hne
    by_cases hln : (A ∩ L).Nonempty
    · by_cases hrn : (A ∩ R).Nonempty
      · obtain ⟨L₁,hl₁,L₂,hl₂,nl₁,nl₂,cl₁,cl₂,szl⟩ := il (Disjoint.mono_left hL hd) tl inter_subset_right hln
        obtain ⟨R₁,hr₁,R₂,hr₂,nr₁,nr₂,cr₁,cr₂,szr⟩ := ir (Disjoint.mono_left hR hd) tr inter_subset_right hrn
        obtain ⟨w,hw⟩ := hne'
        obtain ⟨b,cm⟩ := hu w (disjoint_left.mp hd.symm (hb hw))
        have cross : ∀ x ∈ L, ∀ y ∈ R, ∀ z ∈ B, c {x,y,z} = b := by
          intro x hx y hy z hz
          have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp hdis hx hy
          exact (h x (hL hx) y (hR hy) ne z (hb hz) w (hb hw)).trans (cm x hx y hy)
        have sz : A.card ≤ L₁.card * L₂.card + R₁.card * R₂.card := by
          have eq : A = (A ∩ L) ∪ (A ∩ R) := by
            ext x
            simp only [mem_union,mem_inter]
            have := fun hx : x ∈ A => mem_union.mp (ha hx)
            tauto
          calc
            A.card = ((A ∩ L) ∪ (A ∩ R)).card := congrArg Finset.card eq
            _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add szl szr)
        cases b with
        | true =>
          obtain ⟨Z,hz,nz,cz,lz,rz⟩ := larger_across (hl₂.trans inter_subset_left)
            (hr₂.trans inter_subset_left) nl₂ nr₂ cl₂ cr₂
          have subl : L₁ ⊆ L := hl₁.trans inter_subset_right
          have subr : R₁ ⊆ R := hr₁.trans inter_subset_right
          refine ⟨L₁ ∪ R₁,union_subset (hl₁.trans inter_subset_left) (hr₁.trans inter_subset_left),
            Z,hz,nl₁.mono subset_union_left,nz,unite_across cl₁ cr₁
              (fun x hx y hy => cross x (subl hx) y (subr hy)),cz,sz.trans ?_⟩
          rw [card_union_of_disjoint (Disjoint.mono subl subr hdis),add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ lz) (Nat.mul_le_mul_left _ rz)
        | false =>
          obtain ⟨Z,hz,nz,cz,lz,rz⟩ := larger_across (hl₁.trans inter_subset_left)
            (hr₁.trans inter_subset_left) nl₁ nr₁ cl₁ cr₁
          have subl : L₂ ⊆ L := hl₂.trans inter_subset_right
          have subr : R₂ ⊆ R := hr₂.trans inter_subset_right
          refine ⟨Z,hz,L₂ ∪ R₂,union_subset (hl₂.trans inter_subset_left) (hr₂.trans inter_subset_left),
            nz,nl₂.mono subset_union_left,cz,unite_across cl₂ cr₂
              (fun x hx y hy => cross x (subl hx) y (subr hy)),sz.trans ?_⟩
          rw [card_union_of_disjoint (Disjoint.mono subl subr hdis),mul_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ lz) (Nat.mul_le_mul_right _ rz)
      · refine il (Disjoint.mono_left hL hd) tl ?_ hne
        intro x hx
        exact (mem_union.mp (ha hx)).resolve_right fun hr => hrn ⟨x,mem_inter.mpr ⟨hx,hr⟩⟩
    · refine ir (Disjoint.mono_left hR hd) tr ?_ hne
      intro x hx
      exact (mem_union.mp (ha hx)).resolve_left fun hl => hln ⟨x,mem_inter.mpr ⟨hx,hl⟩⟩

end Split161

/-! ## Prepending a leaf from a sibling branch -/

open Finset
namespace Split161
variable {n : ℕ} {c : Finset (Fin n) → Bool} {X Y W : Finset (Fin n)} {v : Fin n}

lemma trail_single (X : Finset (Fin n)) (c : Finset (Fin n) → Bool) (v : Fin n) :
    Trail c X {v} := by
  refine ⟨c,fun _ => 0,?_,?_⟩
  · intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  · intro x _ y _ z _ _ h
    exact (Nat.lt_irrefl 0 h).elim

lemma Trail.canonical (ht : Trail c Y W) : Canonical c W := by
  obtain ⟨p,ord,hi,hp⟩ := ht
  exact ⟨p,ord,hi,fun x hx y hy z hz h => hp x (.inl hx) y hy z hz (fun _ => h)⟩

/-- Place v first. The new pair colors for an external vertex and v
    come from the uniformity of the split. -/
lemma trail_step (hd : Disjoint X Y) (hu : Uniform c (X ∪ Y) X Y)
    (hv : v ∈ X) (hw : W ⊆ Y) (ht : Trail c Y W) :
    Trail c (X ∪ Y) (insert v W) := by
  by_cases hW : W.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hW]
    exact trail_single _ _ _
  obtain ⟨w,hw'⟩ := hW
  obtain ⟨p,ord,hi,hp⟩ := ht
  have hvy : v ∉ Y := disjoint_left.mp hd hv
  have hvw : v ∉ W := fun h => hvy (hw h)
  let p' (e : Finset (Fin n)) :=
    if v ∈ e ∧ ¬ e ⊆ X ∪ Y then c (insert w e) else p e
  let ord' (x : Fin n) := if x = v then 0 else ord x + 1
  have hv0 : ord' v = 0 := by simp [ord']
  have hsucc (x : Fin n) (hx : x ∈ W) : ord' x = ord x + 1 :=
    if_neg (fun e : x = v => hvw (e ▸ hx))
  refine ⟨p',ord',?_,?_⟩
  · intro x hx y hy he
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with h | hy
    · exact h.symm
    · rw [hv0,hsucc y hy] at he
      omega
    · rw [h,hv0,hsucc x hx] at he
      omega
    · rw [hsucc x hx,hsucc y hy] at he
      exact hi hx hy (Nat.succ.inj he)
  intro x hx y hy z hz hxy hyz
  have hz' : z ∈ W := by
    rcases mem_insert.mp hz with rfl | h
    · rw [hv0] at hyz
      omega
    · exact h
  rcases mem_insert.mp hy with hyv | hy'
  · subst y
    have hout : x ∉ X ∪ Y := by
      rcases hx with h | h
      · have hlt := hxy h
        rw [hv0] at hlt
        omega
      · exact h
    have hpair : v ∈ ({x,v} : Finset (Fin n)) ∧ ¬ ({x,v} : Finset (Fin n)) ⊆ X ∪ Y :=
      ⟨by simp, fun h => hout (h (by simp))⟩
    obtain ⟨b,hb⟩ := hu x hout
    simp only [p',if_pos hpair]
    calc
      c {x,v,z} = c {v,z,x} := by rw [insert_comm x v, pair_comm x z]
      _ = b := hb v hv z (hw hz')
      _ = c {v,w,x} := (hb v hv w (hw hw')).symm
      _ = c {w,x,v} := by rw [insert_comm v w, pair_comm v x]
  · have hx' : x ∈ W ∨ x ∉ Y := by
      rcases hx with h | h
      · rcases mem_insert.mp h with rfl | h
        · exact .inr hvy
        · exact .inl h
      · exact .inr fun h' => h (mem_union_right X h')
    have hpair : ¬ (v ∈ ({x,y} : Finset (Fin n)) ∧ ¬ ({x,y} : Finset (Fin n)) ⊆ X ∪ Y) := by
      rintro ⟨h,hnot⟩
      rcases mem_insert.mp h with h | h
      · exact hnot (insert_subset (mem_union_left Y (h ▸ hv))
          (singleton_subset_iff.mpr (mem_union_right X (hw hy'))))
      · exact hvw ((mem_singleton.mp h).symm ▸ hy')
    simp only [p',if_neg hpair]
    refine hp x hx' y hy' z hz' ?_ ?_
    · intro h
      have hl := hxy (mem_insert_of_mem h)
      rw [hsucc x h,hsucc y hy'] at hl
      omega
    · rw [hsucc y hy',hsucc z hz'] at hyz
      omega

end Split161

/-! ## Every split has a small side if the product criterion fails -/

open Finset Mubayi.Ramsey
namespace Split161
variable {n : ℕ} {c : Finset (Fin n) → Bool}
  {X Y S T W : Finset (Fin n)}

lemma Uniform.swap (h : Uniform c (X ∪ Y) X Y) : Uniform c (Y ∪ X) Y X := by
  intro z hz
  rw [union_comm] at hz
  obtain ⟨b,hb⟩ := h z hz
  refine ⟨b,fun y hy x hx => ?_⟩
  rw [insert_comm]
  exact hb x hx y hy

lemma Trail.up (h : Trail c X W) (hs : X ⊆ S) : Trail c S W := by
  obtain ⟨p,o,hi,hp⟩ := h
  exact ⟨p,o,hi,fun x hx => hp x (hx.imp_right (fun h' h'' => h' (hs h'')))⟩

lemma rich_of_covers (hx : X ⊆ S) (hy : Y ⊆ S) (hd : Disjoint X Y)
    (hxy : Cover c X Y) (hyx : Cover c Y X)
    (hs : S.card ≤ 2^(cap c true S + cap c false S) * min X.card Y.card) :
    Rich c 2 S := by
  obtain ⟨A,ha,B,hb,pa,pb,ra,rb,ex⟩ := hxy
  obtain ⟨C,hc,D,hd',pc,pd,rc,rd,ey⟩ := hyx
  refine ⟨A,C,B,D,⟨ha.trans hx,hc.trans hy,pa,pc,Disjoint.mono ha hc hd,
    ra.shrink (Subset.refl _) hc,rc.shrink (Subset.refl _) ha⟩,
    ⟨hb.trans hx,hd'.trans hy,pb,pd,Disjoint.mono hb hd' hd,
    rb.shrink (Subset.refl _) hd',rd.shrink (Subset.refl _) hb⟩,?_⟩
  refine (Nat.pow_le_pow_left hs 2).trans ?_
  rw [mul_pow,← pow_mul,mul_comm (cap c true S + cap c false S) 2,
    sq (min _ _)]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul ((min_le_left _ _).trans ex)
    ((min_le_right _ _).trans ey))).trans ?_
  exact le_of_eq (by ac_rfl)

/-- If the product criterion fails, every split with the two coverings
    has a small side. -/
lemma poor {S : Finset (Fin n)} (hs : 2 ≤ S.card) (h : ¬Rich c 2 S) :
    ∃ m : ℕ, 1 ≤ m ∧ 2^(cap c true S + cap c false S) * m < S.card ∧
      ∀ X ⊆ S, ∀ Y ⊆ S, Disjoint X Y → Cover c X Y → Cover c Y X →
        min X.card Y.card ≤ m := by
  let p := 2^(cap c true S + cap c false S)
  have hp : 0 < p := by unfold p; positivity
  have a (X : Finset (Fin n)) (hx : X ⊆ S) (Y : Finset (Fin n)) (hy : Y ⊆ S)
      (hd : Disjoint X Y) (h1 : Cover c X Y) (h2 : Cover c Y X) :
      min X.card Y.card ≤ (S.card-1)/p := by
    have hlt : p * min X.card Y.card < S.card :=
      lt_of_not_ge (fun hh => h (rich_of_covers hx hy hd h1 h2 hh))
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  have single (x y : Fin n) : Cover c {x} {y} := by
    refine ⟨{x},Subset.refl _,{x},Subset.refl _,singleton_nonempty _,singleton_nonempty _,?_,?_,by simp⟩
    all_goals simp [Across]
  refine ⟨(S.card-1)/p,?_,?_,a⟩
  · simpa using a {x} (singleton_subset_iff.mpr hx) {y} (singleton_subset_iff.mpr hy)
      (by simpa using hxy) (single x y) (single y x)
  · exact lt_of_le_of_lt (Nat.mul_div_le (S.card-1) p) (by omega)

end Split161

/-! ## The quadratic bound for binary hierarchies -/

open Finset Mubayi.Ramsey
namespace Split161
variable {n m : ℕ} {c : Finset (Fin n) → Bool}
  {X Y S U : Finset (Fin n)}

def Spanned (c : Finset (Fin n) → Bool) (m : ℕ) (S U : Finset (Fin n)) : Prop :=
  ∃ W ⊆ S ∩ U, Trail c S W ∧ (S ∩ U).card ≤ W.card*m

lemma take_side (hd : Disjoint X Y) (hu : Uniform c (X ∪ Y) X Y)
    (hs : (X ∩ U).card ≤ m) (h : Spanned c m Y U) : Spanned c m (X ∪ Y) U := by
  obtain ⟨W,hw,ht,hc⟩ := h
  have hle : ((X ∪ Y) ∩ U).card ≤ (X ∩ U).card + (Y ∩ U).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have sub : W ⊆ (X ∪ Y) ∩ U := by
    rw [union_inter_distrib_right]
    exact hw.trans (subset_union_right ..)
  rcases (X ∩ U).eq_empty_or_nonempty with he|he
  · rw [he,card_empty] at hle
    exact ⟨W,sub,ht.up (subset_union_right ..),by omega⟩
  obtain ⟨v,hv⟩ := he
  have hvx := (mem_inter.mp hv).1
  have hwy : W ⊆ Y := hw.trans (inter_subset_left ..)
  have hvw : v ∉ W := fun hv' => disjoint_left.mp hd hvx (hwy hv')
  refine ⟨insert v W,insert_subset (mem_inter.mpr ⟨mem_union_left _ hvx,
    (mem_inter.mp hv).2⟩) sub,trail_step hd hu hvx hwy ht,?_⟩
  rw [card_insert_of_notMem hvw,add_mul,one_mul]
  omega

lemma Tree.collect (h : Tree c S) (hm : 1 ≤ m)
    (hs : ∀ A ⊆ U, ∀ B ⊆ U, Disjoint A B → Cover c A B → Cover c B A →
      min A.card B.card ≤ m) : Spanned c m S U := by
  induction h with
  | @leaf S ht =>
    rcases (S ∩ U).eq_empty_or_nonempty with he|he
    · refine ⟨∅,empty_subset _,⟨c,fun _ => 0,?_,?_⟩,by simp [he]⟩
      · simp
      · simp
    obtain ⟨v,hv⟩ := he
    refine ⟨{v},singleton_subset_iff.mpr hv,trail_single _ _ _,?_⟩
    rw [card_singleton,one_mul]
    exact (card_le_card inter_subset_left).trans (ht.trans hm)
  | @node X Y tx ty hd hu tl tr ix iy =>
    have hmin : min (X ∩ U).card (Y ∩ U).card ≤ m := by
      rcases (X ∩ U).eq_empty_or_nonempty with hx|hx
      · simp [hx]
      rcases (Y ∩ U).eq_empty_or_nonempty with hy|hy
      · simp [hy]
      exact hs _ inter_subset_right _ inter_subset_right
        (Disjoint.mono inter_subset_left inter_subset_left hd)
        (cover_of_tree tx hd tl inter_subset_left inter_subset_left hx hy)
        (cover_of_tree ty hd.symm tr inter_subset_left inter_subset_left hy hx)
    rcases min_le_iff.mp hmin with hx|hy
    · exact take_side hd hu hx iy
    · rw [union_comm]
      exact take_side hd.symm hu.swap hy ix

theorem Tree.rich (h : Tree c S) (hU : U ⊆ S) (hu : 2 ≤ U.card) : Rich c 2 U := by
  by_contra hbad
  obtain ⟨m,hm,hsmall,hpoor⟩ := poor hu hbad
  obtain ⟨W,hw,ht,hc⟩ := h.collect hm hpoor
  have sub : W ⊆ U := hw.trans inter_subset_right
  have sz := canonical_bound ht.canonical
    (fun _ hs hmono => le_cap (hs.trans sub) hmono)
    (fun _ hs hmono => le_cap (hs.trans sub) hmono)
  rw [inter_eq_right.mpr hU] at hc
  exact hsmall.not_ge (hc.trans (Nat.mul_le_mul_right _ sz))

theorem Tree.bound (h : Tree c S) :
    S.card ≤ 2^(4*((cap c true S-1)*(cap c false S-1))) :=
  rich_bound (D:=2) (fun _ hs => h.rich hs)

/-- No binary hierarchy of this kind can have a superquadratic
    logarithmic Ramsey lower bound. -/
theorem Tree.ramsey {k : ℕ} (h : Tree c S) (hs : 2^(4*k^2) < S.card) :
    ∃ b, ∃ T ⊆ S, T.card = k+1 ∧ Mono 3 c b T := by
  by_contra! he
  have small (b : Bool) : cap c b S ≤ k := by
    obtain ⟨V,hv,hm,sz⟩ := attain c b S
    by_contra! hb
    obtain ⟨T,ht,hk⟩ := exists_subset_card_eq (by omega : k+1 ≤ V.card)
    exact he b T (ht.trans hv) hk (fun e hu => hm e (hu.trans ht))
  apply hs.not_ge
  refine h.bound.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.sub_le _ _).trans (small true))
    ((Nat.sub_le _ _).trans (small false)))

end Split161

#print axioms Split161.Tree.rich
#print axioms Split161.Tree.bound
#print axioms Split161.Tree.ramsey

/-! ## Relative density on intersections of three pair tests -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Transfer161
variable {n t : ℕ}
abbrev Ω (n t : ℕ) := Fin t → Fin n
abbrev Col (n : ℕ) := Finset (Fin n) → Bool
abbrev Pattern (t : ℕ) := Finset (Finset (Fin t))

def OK (c : Col n) (b : Bool) (x : Ω n t) (e : Finset (Fin t)) : Prop :=
  (e.image x).card = 3 ∧ c (e.image x) = b

noncomputable def mass (g c : Col n) (b : Bool) (S : Finset (Fin t)) (F : Pattern t) : ℕ :=
  (univ.filter (fun x : Ω n t => (∀ e ∈ S.powersetCard 3, OK g b x e) ∧
    ∀ e ∈ F, OK c b x e)).card

def Ignores (i : Fin t) (P : Ω n t → Prop) : Prop :=
  ∀ x y : Ω n t, (∀ j, j ≠ i → x j = y j) → P x → P y

def Triad (e : Finset (Fin t)) (P : Ω n t → Prop) : Prop :=
  ∃ A : Fin t → Ω n t → Prop, (∀ i ∈ e, Ignores i (A i)) ∧
    ∀ x, P x ↔ ∀ i ∈ e, A i x

def Relative (g c : Col n) (b : Bool) (t B D : ℕ) : Prop :=
  ∀ e : Finset (Fin t), e.card = 3 → ∀ P Q : Ω n t → Prop,
    Triad e P → (∀ i ∈ e, Ignores i Q) →
    D * (univ.filter (fun x => Q x ∧ P x ∧ OK g b x e)).card ≤
      D * B * (univ.filter (fun x => Q x ∧ P x ∧ OK g b x e ∧ OK c b x e)).card +
      (univ.filter Q).card

end Transfer161

/-! ## Requiring agreement on another triple -/

open Finset Mubayi.Ramsey
open scoped Classical
namespace Transfer161
variable {n t B D : ℕ} {g c : Col n} {b : Bool} {S e : Finset (Fin t)} {F : Pattern t}

private lemma ignores_edge (i : Fin t) (h : i ∉ e) :
    Ignores i (fun x => OK c b x e) := by
  intro x y hxy hx
  have he : e.image x = e.image y :=
    image_congr fun j hj => hxy j (fun eq => h (eq ▸ hj))
  unfold OK at hx ⊢
  rwa [← he]

/-- A different triple omits some coordinate of e. Group its constraints
    under each such coordinate to write their conjunction as a triad. -/
lemma replace_one (h : Relative g c b t B D) (hf : F ⊆ S.powersetCard 3)
    (he : e ∈ S.powersetCard 3) (he' : e ∉ F) :
    D * mass g c b S F ≤ D * B * mass g c b S (insert e F) +
      mass g c b (S \ e) (F ∩ (S \ e).powersetCard 3) := by
  let P (x : Ω n t) := ∀ u ∈ S.powersetCard 3, u ≠ e →
    OK g b x u ∧ (u ∈ F → OK c b x u)
  let Q (x : Ω n t) := (∀ u ∈ (S \ e).powersetCard 3, OK g b x u) ∧
    ∀ u ∈ F ∩ (S \ e).powersetCard 3, OK c b x u
  have he3 := (mem_powersetCard.mp he).2
  have hp : Triad e P := by
    refine ⟨fun i x => ∀ u ∈ S.powersetCard 3, i ∉ u →
      OK g b x u ∧ (u ∈ F → OK c b x u),?_,?_⟩
    · intro i _ x y hxy hx u hu hi
      obtain ⟨hg,hc⟩ := hx u hu hi
      exact ⟨ignores_edge i hi x y hxy hg,fun hF => ignores_edge i hi x y hxy (hc hF)⟩
    · intro x
      constructor
      · intro hx i hi u hu hnot
        exact hx u hu (fun eq => hnot (eq.symm ▸ hi))
      · intro hx u hu hne
        have miss : ∃ i ∈ e, i ∉ u := by
          by_contra! hn
          exact hne (eq_of_subset_of_card_le (show e ⊆ u from fun i hi => hn i hi)
            ((mem_powersetCard.mp hu).2.trans he3.symm).le).symm
        obtain ⟨i,hi,hnot⟩ := miss
        exact hx i hi u hu hnot
  have hq : ∀ i ∈ e, Ignores i Q := by
    intro i hi x y hxy hx
    have miss (u) (hu : u ∈ (S \ e).powersetCard 3) : i ∉ u :=
      fun hmem => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 hmem)).2 hi
    exact ⟨fun u hu => ignores_edge i (miss u hu) x y hxy (hx.1 u hu),
      fun u hu => ignores_edge i (miss u (mem_inter.mp hu).2) x y hxy (hx.2 u hu)⟩
  have event (x : Ω n t) : (Q x ∧ P x ∧ OK g b x e) ↔
      (∀ u ∈ S.powersetCard 3, OK g b x u) ∧ ∀ u ∈ F, OK c b x u := by
    constructor
    · rintro ⟨_,hx,hg⟩
      constructor
      · intro u hu
        by_cases eq : u = e
        · rwa [eq]
        · exact (hx u hu eq).1
      · intro u hu
        exact (hx u (hf hu) (fun eq => he' (eq ▸ hu))).2 hu
    · rintro ⟨hg,hc⟩
      refine ⟨⟨?_,fun u hu => hc u (mem_inter.mp hu).1⟩,
        fun u hu _ => ⟨hg u hu,hc u⟩,hg e he⟩
      intro u hu
      obtain ⟨hs,h3⟩ := mem_powersetCard.mp hu
      exact hg u (mem_powersetCard.mpr ⟨hs.trans (sdiff_subset ..),h3⟩)
  have left : (univ.filter (fun x => Q x ∧ P x ∧ OK g b x e)).card =
      mass g c b S F := by
    unfold mass
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,event]
  have right : (univ.filter (fun x => Q x ∧ P x ∧ OK g b x e ∧ OK c b x e)).card =
      mass g c b S (insert e F) := by
    unfold mass
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,forall_mem_insert]
    exact (show (Q x ∧ P x ∧ OK g b x e ∧ OK c b x e) ↔
        (∀ u ∈ S.powersetCard 3, OK g b x u) ∧ OK c b x e ∧ ∀ u ∈ F, OK c b x u from by
      have heq := event x
      tauto)
  have step := h e he3 P Q hp hq
  rw [← left,← right]
  unfold mass
  convert! step using 1 <;> congr!

end Transfer161

/-! ## Cost of deleting three positions -/

open Finset
namespace Transfer161
variable {t : ℕ} {S e : Finset (Fin t)} {F : Pattern t}

/-- Deleting the three positions of an edge discards at most three
    single-vertex stars, each determined by a pair of other positions. -/
lemma drop_bound (hf : F ⊆ S.powersetCard 3) (he : e ∈ S.powersetCard 3) :
    F.card ≤ (F ∩ (S \ e).powersetCard 3).card + 3*t^2 := by
  let star (v : Fin t) : Pattern t :=
    ((univ : Finset (Fin t)).powersetCard 2).image (fun a => insert v a)
  have size (v : Fin t) : (star v).card ≤ t^2 := by
    unfold star
    refine card_image_le.trans ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow t 2
  have cover : F ⊆ (F ∩ (S \ e).powersetCard 3) ∪ e.biUnion star := by
    intro a ha
    obtain ⟨has,hcard⟩ := mem_powersetCard.mp (hf ha)
    by_cases h : ∃ v ∈ e, v ∈ a
    · obtain ⟨v,hv,hva⟩ := h
      refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨v,hv,?_⟩))
      refine mem_image.mpr ⟨a.erase v, mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        insert_erase hva⟩
      rw [card_erase_of_mem hva,hcard]
    · refine mem_union.mpr (.inl (mem_inter.mpr ⟨ha,mem_powersetCard.mpr ⟨?_,hcard⟩⟩))
      intro v hv
      exact mem_sdiff.mpr ⟨has hv,fun hve => h ⟨v,hve,hv⟩⟩
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  calc
    (e.biUnion star).card ≤ ∑ v ∈ e, (star v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ e, t^2 := sum_le_sum fun v _ => size v
    _ = 3*t^2 := by rw [sum_const,smul_eq_mul,(mem_powersetCard.mp he).2]

end Transfer161

/-! ## Initial and final counts -/

open Finset Mubayi.Ramsey
open scoped Classical

namespace Transfer161

variable {n t k : ℕ} {g c : Col n} {b : Bool} {S : Finset (Fin t)}

/-- Each pair in S belongs to a tested triple, so a surviving map is injective on S. -/
lemma full_clique (hk : 3 ≤ k) (hs : k ≤ S.card)
    (hm : 0 < mass g c b S (S.powersetCard 3)) :
    ∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T := by
  unfold mass at hm
  obtain ⟨x, hx⟩ := card_pos.mp hm
  have good := (mem_filter.mp hx).2.2
  have hinj : Set.InjOn x ↑S := by
    intro i hi j hj he
    have hij : ({i,j} : Finset (Fin t)) ⊆ S :=
      insert_subset hi (singleton_subset_iff.mpr hj)
    obtain ⟨e, hpair, hsub, h3⟩ := exists_subsuperset_card_eq hij
      (card_le_two.trans (by decide : 2 ≤ 3)) (hk.trans hs)
    have hi' : Set.InjOn x ↑e := card_image_iff.mp
      ((good e (mem_powersetCard.mpr ⟨hsub, h3⟩)).1.trans h3.symm)
    exact hi' (hpair (by simp)) (hpair (by simp)) he
  have hc : k ≤ (S.image x).card := by
    rw [card_image_iff.mpr hinj]
    exact hs
  obtain ⟨T, ht, sz⟩ := exists_subset_card_eq hc
  refine ⟨T, sz, ?_⟩
  intro Y hy h3
  obtain ⟨e, he, rfl⟩ := subset_image_iff.mp (hy.trans ht)
  have hinje : Set.InjOn x ↑e := hinj.mono (Finset.coe_subset.mpr he)
  rw [card_image_iff.mpr hinje] at h3
  exact (good e (mem_powersetCard.mpr ⟨he, h3⟩)).2

/-- Sorting a clique gives a tuple counted before any tests in the second coloring. -/
lemma initial_mass (g c : Col n) (b : Bool) (t : ℕ) :
    (Erdos161Sup.Clique t 3 g b).card ≤ mass g c b (univ : Finset (Fin t)) ∅ := by
  unfold mass
  refine le_trans ?_ (card_image_le (f := fun x : Ω n t => univ.image x))
  apply card_le_card
  intro T ht
  obtain ⟨hT, hmono⟩ := mem_filter.mp ht
  have hs : T.card = t := (mem_powersetCard.mp hT).2
  let x := T.orderEmbOfFin hs
  refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_, by simp⟩,
    T.image_orderEmbOfFin_univ hs⟩
  intro e he
  have hh : (e.image x).card = 3 := by
    rw [card_image_of_injective _ x.injective]
    exact (mem_powersetCard.mp he).2
  refine ⟨hh, of_decide_eq_true (hmono (e.image x) ?_ hh)⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact T.orderEmbOfFin_mem hs i

end Transfer161

/-! ## Maximizing a weighted count of partial constraints -/

open Finset
open scoped Classical
namespace Transfer161
variable {n t R B : ℕ} {g c : Col n} {b : Bool}
  {S e : Finset (Fin t)} {F : Pattern t}

def weight (R B : ℕ) (S : Finset (Fin t)) (F : Pattern t) : ℕ :=
  R^S.card * (4*B)^F.card

def gap (t R B : ℕ) := R^3 * (4*B)^(3*t^2)

noncomputable def score (g c : Col n) (b : Bool) (R B : ℕ)
    (S : Finset (Fin t)) (F : Pattern t) : ℕ :=
  weight R B S F * mass g c b S F

lemma new_cost (he' : e ∉ F) :
    weight R B S (insert e F) = 4*B*weight R B S F := by
  rw [weight,weight,card_insert_of_notMem he',pow_succ]
  ac_rfl

lemma cost_drop (hr : 0 < R) (hb : 0 < B) (he : e ∈ S.powersetCard 3)
    (hf : F.card ≤ (F ∩ (S \ e).powersetCard 3).card + 3*t^2) :
    weight R B S F ≤ gap t R B * weight R B (S \ e) (F ∩ (S \ e).powersetCard 3) := by
  obtain ⟨hs,h3⟩ := mem_powersetCard.mp he
  have le : S.card ≤ (S \ e).card + 3 := by
    rw [card_sdiff_of_subset hs,h3]
    omega
  unfold gap weight
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right hr le)
    (Nat.pow_le_pow_right (by positivity : 0 < 4*B) hf)).trans ?_
  rw [pow_add,pow_add]
  exact le_of_eq (by ac_rfl)

lemma improvement {G w w' x y z : ℕ} (hg : 0 < G) (hw : w ≤ G*w')
    (hm : 0 < w*x) (h : 4*G*x ≤ 4*G*B*y+z)
    (h₁ : 4*B*w*y ≤ w*x) (h₂ : w'*z ≤ w*x) : False := by
  have hl : 4*(G*(w*x)) ≤ G*(w*x)+G*(w*x) := calc
    _ = w*(4*G*x) := by ac_rfl
    _ ≤ w*(4*G*B*y+z) := Nat.mul_le_mul_left _ h
    _ = G*(4*B*w*y)+w*z := by ring
    _ ≤ G*(w*x)+(G*w')*z := Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
      (Nat.mul_le_mul_right _ hw)
    _ ≤ _ := by rw [mul_assoc G w' z]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _
  have : 0 < G*(w*x) := Nat.mul_pos hg hm
  omega

lemma upper_score {k : ℕ} (hr : 0 < R) (hb : 0 < B)
    (hf : F ⊆ S.powersetCard 3) (hs : S.card ≤ k) :
    score g c b R B S F ≤ R^k * (4*B)^(t^3) * n^t := by
  have sz : S.card ≤ t := by simpa using S.card_le_univ
  have hF : F.card ≤ t^3 := by
    refine (card_le_card hf).trans ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left sz _)
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hr hs)
    (Nat.pow_le_pow_right (by positivity : 0 < 4*B) hF)) ?_
  unfold mass
  apply (card_filter_le _ _).trans
  simp [Ω]

lemma maximize (g c : Col n) (b : Bool) (t R B : ℕ) :
    ∃ S : Finset (Fin t), ∃ F : Pattern t, F ⊆ S.powersetCard 3 ∧
      ∀ U : Finset (Fin t), ∀ H : Pattern t, H ⊆ U.powersetCard 3 →
        score g c b R B U H ≤ score g c b R B S F := by
  let A := univ.filter fun q : Finset (Fin t) × Pattern t => q.2 ⊆ q.1.powersetCard 3
  have ne : A.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,empty_subset _⟩⟩
  obtain ⟨⟨S,F⟩,hf,hm⟩ := A.exists_max_image (fun q => score g c b R B q.1 q.2) ne
  exact ⟨S,F,(mem_filter.mp hf).2,
    fun U H hH => hm (U,H) (mem_filter.mpr ⟨mem_univ _,hH⟩)⟩

end Transfer161

/-! ## Explicit constants in the comparison theorem -/

open Finset
namespace Transfer161
variable {n t k R B A : ℕ}

/-- Constants for the relative comparison. Increasing k leaves the error
    reciprocal exponential in k squared. -/
def scale (A k : ℕ) := 2^((8*(A+4)+1)*k^2)

lemma error_size (A k : ℕ) :
    4 * gap (2*k) (scale A k) 4 = 2^((24*A+147)*k^2+2) := by
  unfold gap scale
  rw [show (4:ℕ)*4 = 2^4 by decide,← pow_mul,← pow_mul (2:ℕ) 4,
    show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
  congr 1
  ring

lemma start {L : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : n^(2*k) ≤ 2^(A*(2*k)^3) * L) :
    (scale A k)^k * (4*4)^((2*k)^3) * n^(2*k) < (scale A k)^(2*k) * L := by
  have hL : 0 < L := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h)
  have hp : (scale A k)^k * (4*4)^((2*k)^3) * 2^(A*(2*k)^3) < (scale A k)^(2*k) := by
    unfold scale
    rw [show (4:ℕ)*4 = 2^4 by decide, ← pow_mul, ← pow_mul (2:ℕ) 4,
      ← pow_mul (2:ℕ) ((8*(A+4)+1)*k^2), ← pow_add, ← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith [show 0 < k^3 by positivity]
  calc
    _ ≤ (scale A k)^k * (4*4)^((2*k)^3) * (2^(A*(2*k)^3) * L) :=
      Nat.mul_le_mul_left _ h
    _ < _ := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hp hL

end Transfer161

/-! ## Counting monochromatic sets in the reference coloring -/

open Finset Erdos161Sup
open scoped Classical

namespace Transfer161

/-- The incidence count from Erdos161Sup.mono_count, adapted to a fixed coloring
    whose large subsets contain monochromatic sets. Source: TheWaler, PR 9460,
    https://github.com/lefttosolve2/open-math-agents/pull/9460 (Apache 2.0),
    as included in Erdos161Multiplicity. -/
private lemma local_count {d n R : ℕ} (hdR : d ≤ R) (hRn : R ≤ n)
    (col : Col n) (ram : ∀ X : Finset (Fin n), X.card = R →
      ∃ b : Bool, ∃ Y ∈ Erdos161Sup.Clique d 3 col b, Y ⊆ X) :
    ∃ b : Bool, n.choose d ≤ (2*R.choose d) * (Erdos161Sup.Clique d 3 col b).card := by
  let A := (univ : Finset (Fin n)).powersetCard R
  let K := Erdos161Sup.Clique d 3 col false ∪ Erdos161Sup.Clique d 3 col true
  let extd (Y : Finset (Fin n)) := A.filter (Y ⊆ ·)
  have cover : A ⊆ K.biUnion extd := by
    intro X hX
    obtain ⟨b,Y,hY,hsub⟩ := ram X (mem_powersetCard.mp hX).2
    have hK : Y ∈ K := by
      cases b
      · exact mem_union_left _ hY
      · exact mem_union_right _ hY
    exact mem_biUnion.mpr ⟨Y,hK,mem_filter.mpr ⟨hX,hsub⟩⟩
  have extend_size (Y : Finset (Fin n)) (hY : Y ∈ K) : (extd Y).card ≤ (n-d).choose (R-d) := by
    have sz : Y.card = d := by
      rcases mem_union.mp hY with h|h <;> exact (mem_powersetCard.mp (mem_filter.mp h).1).2
    unfold extd A
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (sz ▸ hdR), sz]
    simp
  have hcard := (card_le_card cover).trans (card_biUnion_le_card_mul K extd _ extend_size)
  have hraw : n.choose R ≤ K.card * (n-d).choose (R-d) := by simpa [A] using hcard
  have fac := Nat.choose_mul (n:=n) hdR
  have big : n.choose d ≤ K.card * R.choose d := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : R-d ≤ n-d))
    calc
      n.choose d * (n-d).choose (R-d) = n.choose R * R.choose d := fac.symm
      _ ≤ (K.card * (n-d).choose (R-d)) * R.choose d := Nat.mul_le_mul_right _ hraw
      _ = _ := by ac_rfl
  have hK : K.card ≤ (Erdos161Sup.Clique d 3 col false).card + (Erdos161Sup.Clique d 3 col true).card := card_union_le _ _
  rcases le_total (Erdos161Sup.Clique d 3 col false).card (Erdos161Sup.Clique d 3 col true).card with h|h
  · refine ⟨true, big.trans ?_⟩
    have hs : K.card ≤ 2*(Erdos161Sup.Clique d 3 col true).card := by omega
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (R.choose d) hs
  · refine ⟨false, big.trans ?_⟩
    have hs : K.card ≤ 2*(Erdos161Sup.Clique d 3 col false).card := by omega
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (R.choose d) hs

open Split161

theorem tree_count {n t : ℕ} {g : Col n} (h : Split161.Tree g Finset.univ)
    (ht : 1 ≤ t) (hn : 2^(4*t^2) ≤ n) :
    ∃ b : Bool, n^t ≤ 2^(6*t^3) * (Erdos161Sup.Clique t 3 g b).card := by
  let R := 2^(4*t^2)
  have hsq : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ ht
  have htR : t ≤ R :=
    (hsq.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))).trans Nat.lt_two_pow_self.le
  have localRamsey (X : Finset (Fin n)) (hX : X.card = R) :
      ∃ b : Bool, ∃ Y ∈ Erdos161Sup.Clique t 3 g b, Y ⊆ X := by
    have bd : X.card ≤ 2^(4*((cap g true X-1)*(cap g false X-1))) :=
      rich_bound (D:=2) (fun _ hs => h.rich (hs.trans (subset_univ _)))
    have large : ∃ b, t ≤ cap g b X := by
      by_contra! hbad
      rw [hX] at bd
      apply (show 2^(4*((cap g true X-1)*(cap g false X-1))) < R from ?_).not_ge bd
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      apply Nat.mul_lt_mul_of_pos_left _ (by decide : 0 < 4)
      rw [sq]
      have ht1 := hbad true
      have ht2 := hbad false
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    obtain ⟨b,hb⟩ := large
    obtain ⟨V,hv,hm,hvsz⟩ := attain g b X
    obtain ⟨Y,hy,hysz⟩ := exists_subset_card_eq (show t ≤ V.card by omega)
    refine ⟨b,Y,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hysz⟩,?_⟩,hy.trans hv⟩
    intro e he he3
    exact decide_eq_true (hm e (he.trans hy) he3)
  obtain ⟨b,hb⟩ := local_count htR hn g localRamsey
  have first : n^t ≤ n.choose t * t^t := by
    simpa using Multiplicity161.choose_ratio (htR.trans hn) 1 t
  have second : 2 * R.choose t * t^t ≤ 2^(6*t^3) := by
    calc
      _ ≤ 2 * R^t * (2^t)^t := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(1 + 4*t^2*t + t*t) := by
        unfold R
        rw [pow_add,pow_add,pow_one,pow_mul (2:ℕ) (4*t^2) t,pow_mul (2:ℕ) t t]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        have one : 1 ≤ t^3 := Nat.one_le_pow _ _ ht
        have two : t^2 ≤ t^3 := Nat.pow_le_pow_right ht (by decide)
        nlinarith
  refine ⟨b,first.trans ((Nat.mul_le_mul_right _ hb).trans ?_)⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ second

end Transfer161

/-! ## Transfer to a second coloring -/

open Finset Mubayi.Ramsey
namespace Transfer161
variable {n t k R B : ℕ} {g c : Col n} {b : Bool}

/-- A constraint can always be imposed at a positive maximizer.
    The alternative of deleting three positions accounts for the additive error. -/
lemma saturation (hr : 0 < R) (hb : 0 < B)
    (h : Relative g c b t B (4 * gap t R B))
    {S : Finset (Fin t)} {F : Pattern t} (hf : F ⊆ S.powersetCard 3)
    (hmax : ∀ U : Finset (Fin t), ∀ H : Pattern t, H ⊆ U.powersetCard 3 →
        score g c b R B U H ≤ score g c b R B S F)
    (hp : 0 < score g c b R B S F) :
    F = S.powersetCard 3 := by
  refine Subset.antisymm hf ?_
  intro e he
  by_contra he'
  have inc := hmax S (insert e F) (insert_subset he hf)
  unfold score at inc
  rw [new_cost he'] at inc
  have del := hmax (S \ e) (F ∩ (S \ e).powersetCard 3) inter_subset_right
  have pos : 0 < gap t R B := by unfold gap; positivity
  exact improvement pos (cost_drop hr hb he (drop_bound hf he)) hp
    (replace_one h hf he he') inc del

/-- Transfer a cubic count in one color to a clique of that color
    in a second coloring via one-sided tests against pairs. -/
theorem transfer {A : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (hcount : n^(2*k) ≤ 2^(A*(2*k)^3) * (Erdos161Sup.Clique (2*k) 3 g b).card)
    (h : Relative g c b (2*k) 4 (2^((24*A+147)*k^2+2))) :
    ∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T := by
  obtain ⟨S,F,hf,hmax⟩ := maximize g c b (2*k) (scale A k) 4
  have sz : (scale A k)^k * (4*4)^((2*k)^3) * n^(2*k) < score g c b (scale A k) 4 S F := by
    have init := hmax univ ∅ (empty_subset _)
    refine (start hn (by omega) hcount).trans_le (le_trans ?_ init)
    unfold score weight
    simp only [card_univ,Fintype.card_fin,card_empty,pow_zero,mul_one]
    exact Nat.mul_le_mul_left _ (initial_mass ..)
  have hr : 0 < scale A k := by unfold scale; positivity
  have hs : k ≤ S.card := by
    by_contra! hsmall
    exact sz.not_ge (upper_score hr (by decide) hf hsmall.le)
  rw [← error_size] at h
  have hp := lt_of_le_of_lt (Nat.zero_le _) sz
  have eq := saturation hr (by decide) h hf hmax hp
  rw [eq] at hp
  exact full_clique hk hs (Nat.pos_of_mul_pos_left hp)

/-- Even after many entries in a binary hierarchy are changed, a local
    lower-density test on each color still guarantees a k-clique. -/
theorem robust_tree (hk : 3 ≤ k) (hn : 2^(16*k^2) ≤ n)
    (htree : Split161.Tree g univ)
    (h : ∀ b, Relative g c b (2*k) 4 (2^(291*k^2+2))) :
    ∃ b, ∃ T : Finset (Fin n), T.card = k ∧ Mono 3 c b T := by
  obtain ⟨b,hb⟩ := tree_count htree (by omega : 1 ≤ 2*k)
    (by rw [show 4*(2*k)^2 = 16*k^2 by ring]; exact hn)
  exact ⟨b,transfer hk (lt_of_lt_of_le (by positivity) hn) hb (h b)⟩

end Transfer161
#print axioms Transfer161.transfer
#print axioms Transfer161.robust_tree
