/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | A one-scale test for the triples endpoint
@Nerfvuoefvbuof with Codex

Partial result. The uniformity-three endpoint remains unresolved.
See Bands.md and Matching.md for proofs and qualifications.
-/
import Erdos161Bands

/-! ## What a dense comparison pattern forces -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Match161

/-- Delete one position from each unconstrained triple. The surviving
positions map injectively to a monochromatic set. -/
lemma delete_holes {n t r : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F : Pattern t} (hw : ∀ x ∈ W, Function.Injective x)
    (ha : ∀ T, Mubayi.Ramsey.Mono 3 c b T → T.card ≤ r)
    (hp : 0 < (keep W c b F).card) : S.card ≤ r + holes S F := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hxW,hxF⟩ := mem_filter.mp hx
  let f : Fin t ↪ Fin n := ⟨x,hw x hxW⟩
  let M := S.powersetCard 3 \ F
  have pick : ∀ e : ↥M, ∃ i, i ∈ e.val := by
    intro e
    have h3 := (mem_powersetCard.mp (mem_sdiff.mp e.property).1).2
    exact card_pos.mp (by omega)
  choose v hv using pick
  let D := M.attach.image v
  have hD : D.card ≤ holes S F := by
    calc
      D.card ≤ M.attach.card := card_image_le
      _ = holes S F := card_attach
  have hsub : D ⊆ S := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact (mem_powersetCard.mp (mem_sdiff.mp e.property).1).1 (hv e)
  have hmono : Mubayi.Ramsey.Mono 3 c b ((S \ D).map f) := by
    intro E hE hE3
    obtain ⟨e,he,rfl⟩ := subset_map_iff.mp hE
    rw [card_map] at hE3
    have heF : e ∈ F := by
      by_contra heF
      have hem : e ∈ M := mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨he.trans sdiff_subset,hE3⟩,heF⟩
      let u : ↥M := ⟨e,hem⟩
      exact (mem_sdiff.mp (he (hv u))).2 (mem_image.mpr ⟨u,mem_attach _ _,rfl⟩)
    rw [map_eq_image]
    exact (hxF e heF).2
  have hbound := ha _ hmono
  rw [card_map, card_sdiff_of_subset hsub] at hbound
  omega

/-- Compare the optimum against a dense reference pattern with at most q
omissions when a full monochromatic set has size at most t−q. -/
lemma force_holes {n t A s C q : ℕ} {W : Family n t} {c : Col n} {b : Bool}
    {S : Edge t} {F H : Pattern t} (hw : 0 < W.card)
    (p : Best W c b (2^s) (2^A) S F) (hs : s < A)
    (hH : H ⊆ univ.powersetCard 3) (hholes : holes univ H ≤ q)
    (hc : W.card ≤ 2^C * (keep W c b H).card)
    (havoid : S.card ≤ t - q + holes S F) (hq : q ≤ t) :
    (A-s)*q ≤ (A-s)*holes S F + C := by
  have hcmp := p.2 univ H hH
  rw [card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hcmp
  have hpow : 2^(A*t + s*holes S F) ≤ 2^(C + A*S.card + s*holes univ H) := by
    apply Nat.le_of_mul_le_mul_right _ hw
    calc
      2^(A*t + s*holes S F) * W.card ≤
          2^(A*t + s*holes S F) * (2^C * (keep W c b H).card) :=
        Nat.mul_le_mul_left _ hc
      _ = 2^C * (2^(A*t) * (keep W c b H).card * 2^(s*holes S F)) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 2^C * (2^(A*S.card) * (keep W c b F).card * 2^(s*holes univ H)) :=
        Nat.mul_le_mul_left _ hcmp
      _ = 2^(C + A*S.card + s*holes univ H) * (keep W c b F).card := by
        rw [pow_add, pow_add]
        ac_rfl
      _ ≤ 2^(C + A*S.card + s*holes univ H) * W.card :=
        Nat.mul_le_mul_left _ (card_filter_le _ _)
  have hcost : A*t + s*holes S F ≤ C + A*S.card + s*holes univ H := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge hpow
  have hscale := Nat.mul_le_mul_left A havoid
  rw [Nat.mul_add, Nat.mul_sub] at hscale
  have hsize := Nat.mul_le_mul_left A hq
  have hbudget := Nat.mul_le_mul_left s hholes
  have hsq := Nat.mul_le_mul_right q hs.le
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

end Match161

/-! ## A perfect matching of omitted triples -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Match161

/-- At this scale the loss of a single omission would exceed the entire
    reference cost. The matching must therefore cover every position. -/
theorem rigid {n t q A s C : ℕ} (ht : t = 3*q) (htn : t ≤ n)
    {c : Col n} {b : Bool} {S : Edge t} {F H : Pattern t}
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (hs : s+C < A) (hbig : A < 2*s) (hH : H ⊆ univ.powersetCard 3)
    (hholes : holes univ H ≤ q)
    (hc : (tuples n t).card ≤ 2^C * (keep (tuples n t) c b H).card)
    (ha : ∀ V, Mubayi.Ramsey.Mono 3 c b V → V.card ≤ 2*q) :
    S = univ ∧ holes S F = q ∧
      (↑(S.powersetCard 3 \ F) : Set (Edge t)).Pairwise Disjoint := by
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  have hinj : ∀ x ∈ tuples n t, Function.Injective x := by
    intro x hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    exact f.injective
  have hp : 0 < (keep (tuples n t) c b F).card := by
    have start : (tuples n t).card ≤ (2^s)^F.card * (keep (tuples n t) c b F).card := by
      simpa [keep] using p.fixed (by positivity) (by positivity) (empty_subset _)
    exact Nat.pos_of_mul_pos_left (hw.trans_le start)
  have hdel : S.card ≤ 2*q + holes S F := delete_holes hinj ha hp
  have hforced := force_holes hw p (by omega : s < A) hH hholes hc (by omega) (by omega)
  have hlo : q ≤ holes S F := by
    by_contra! hlt
    have hstep := Nat.mul_le_mul_left (A-s) (show holes S F + 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  obtain ⟨hpairs,hupper⟩ := matching hw p hbig
  have hall : S.card ≤ (univ : Edge t).card := card_le_card (subset_univ _)
  have sz : (univ : Edge t).card = t := by rw [card_univ,Fintype.card_fin]
  exact ⟨eq_of_subset_of_card_le (subset_univ _) (by omega),by omega,hpairs⟩

end Match161

/-! ## Three tags per group -/

open Finset Transfer161
open scoped Classical

namespace Match161

abbrev Tag (q : ℕ) := Fin q × Fin 3
abbrev Vertex (q n : ℕ) := Tag q × Fin n

variable {q n k : ℕ}

/-- Red is true. Each tag carries the original coloring. Between tags, red
requires three distinct tags that do not all belong to one group. -/
noncomputable def lift (c : Col n) (E : Finset (Vertex q n)) : Bool :=
  if (E.image Prod.fst).card ≤ 1 then c (E.image Prod.snd)
  else decide ((E.image Prod.fst).card = 3 ∧ 1 < (E.image (fun v => v.1.1)).card)

lemma lift_transversal (c : Col n) {E : Finset (Vertex q n)}
    (ht : (E.image Prod.fst).card = 3) (hg : 1 < (E.image (fun v => v.1.1)).card) :
    lift c E = true := by
  simp [lift, ht, hg]

private lemma count_fibers {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β)
    (m : ℕ) (h : ∀ a : β, (S.filter fun x => f x = a).card ≤ m) :
    S.card ≤ (S.image f).card * m := by
  let C (a : β) := S.filter fun x => f x = a
  have sub : S ⊆ (S.image f).biUnion C := by
    intro x hx
    exact mem_biUnion.mpr ⟨f x, mem_image_of_mem f hx, mem_filter.mpr ⟨hx,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ C _ (fun a _ => h a))

private lemma one_tag (c : Col n)
    (avoid : ∀ b T, Mubayi.Ramsey.Mono 3 c b T → T.card < k)
    (b : Bool) (S : Finset (Vertex q n))
    (h : ∀ E ⊆ S, E.card = 3 → lift c E = b) :
    ∀ a : Tag q, (S.filter fun x => x.1 = a).card ≤ k := by
  intro a
  let V := S.filter fun x => x.1 = a
  have inj : Set.InjOn Prod.snd (↑V : Set (Vertex q n)) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  change V.card ≤ k
  rw [← card_image_iff.mpr inj]
  apply le_of_lt
  apply avoid b
  intro U hu h3
  obtain ⟨E, he, rfl⟩ := subset_image_iff.mp hu
  have inj' : Set.InjOn Prod.snd (↑E : Set (Vertex q n)) := inj.mono (coe_subset.mpr he)
  rw [card_image_iff.mpr inj'] at h3
  have small : (E.image Prod.fst).card ≤ 1 := by
    have sub : E.image Prod.fst ⊆ {a} := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (mem_filter.mp (he hx)).2
    exact (card_le_card sub).trans_eq (card_singleton _)
  have hh := h E (he.trans (filter_subset ..)) h3
  rwa [lift, if_pos small] at hh

/-- In a red clique that meets different tags, no tag occurs twice. -/
private lemma red_injective (c : Col n) (S : Finset (Vertex q n))
    (h : ∀ E ⊆ S, E.card = 3 → lift c E = true)
    (hs : 1 < (S.image Prod.fst).card) :
    Set.InjOn Prod.fst (↑S : Set (Vertex q n)) := by
  intro x hx y hy he
  by_contra hxy
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hs
  obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  have other : ∃ z ∈ S, y.1 ≠ z.1 := by
    by_cases eq : y.1 = u'.1
    · exact ⟨v',hv',eq ▸ huv⟩
    · exact ⟨u',hu',eq⟩
  obtain ⟨z,hz,hyz⟩ := other
  have xz : x ≠ z := fun e => hyz (he.symm.trans (congrArg Prod.fst e))
  have yz : y ≠ z := fun e => hyz (congrArg Prod.fst e)
  have hh := h {x,y,z} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    (card_eq_three.mpr ⟨x,y,z,hxy,xz,yz,rfl⟩)
  have size : (({x,y,z} : Finset (Vertex q n)).image Prod.fst).card = 2 := by
    simp only [image_insert, image_singleton, he, insert_idem]
    exact card_eq_two.mpr ⟨y.1,z.1,hyz,rfl⟩
  rw [lift, size] at hh
  simp at hh

private lemma red_bound (c : Col n) (S : Finset (Vertex q n))
    (h : ∀ E ⊆ S, E.card = 3 → lift c E = true)
    (hs : 1 < (S.image Prod.fst).card) : S.card ≤ 2*q := by
  have inj := red_injective c S h hs
  let group := fun x : Vertex q n => x.1.1
  have small (i : Fin q) : (S.filter fun x => group x = i).card ≤ 2 := by
    by_contra! large
    obtain ⟨E, he, h3⟩ := exists_subset_card_eq (show 3 ≤ (S.filter fun x => group x = i).card by omega)
    have sub : E ⊆ S := he.trans (filter_subset ..)
    have eq : (E.image Prod.fst).card = 3 :=
      (card_image_iff.mpr (inj.mono (coe_subset.mpr sub))).trans h3
    have hg : E.image group ⊆ {i} := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (mem_filter.mp (he hx)).2
    have low : (E.image group).card ≤ 1 := (card_le_card hg).trans_eq (card_singleton _)
    have hh := h E sub h3
    simp [lift, eq] at hh
    exact low.not_gt hh
  have bound : (S.image group).card ≤ q := by simpa using card_le_univ (S.image group)
  exact (count_fibers S group 2 small).trans ((Nat.mul_le_mul_right 2 bound).trans_eq (Nat.mul_comm _ _))

private lemma blue_tags (c : Col n) (S : Finset (Vertex q n))
    (h : ∀ E ⊆ S, E.card = 3 → lift c E = false) :
    (S.image Prod.fst).card ≤ 3 := by
  let V := S.image Prod.fst
  by_contra! large
  have hg : 1 < (V.image Prod.fst).card := by
    by_contra! small
    have inj : Set.InjOn Prod.snd (↑V : Set (Tag q)) := by
      intro x hx y hy he
      exact Prod.ext (card_le_one.mp small _ (mem_image_of_mem Prod.fst hx)
        _ (mem_image_of_mem Prod.fst hy)) he
    have bound : (V.image Prod.snd).card ≤ 3 := by simpa using card_le_univ (V.image Prod.snd)
    rw [card_image_iff.mpr inj] at bound
    exact large.not_ge bound
  obtain ⟨_,hi,_,hj,hij⟩ := one_lt_card.mp hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  have hab : a ≠ b := fun eq => hij (congrArg Prod.fst eq)
  have other : ∃ u ∈ V, u ∉ ({a,b} : Finset (Tag q)) := by
    by_contra! incl
    have bound := (card_le_card (show V ⊆ {a,b} from fun u hu => incl u hu)).trans card_le_two
    exact large.not_ge (bound.trans (by decide))
  obtain ⟨z,hz,hz'⟩ := other
  have haz : a ≠ z := fun eq => hz' (by simp [eq])
  have hbz : b ≠ z := fun eq => hz' (by simp [eq])
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have hxy : x ≠ y := fun eq => hab (congrArg Prod.fst eq)
  have hxw : x ≠ w := fun eq => haz (congrArg Prod.fst eq)
  have hyw : y ≠ w := fun eq => hbz (congrArg Prod.fst eq)
  have hh := h {x,y,w} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hw)))
    (card_eq_three.mpr ⟨x,y,w,hxy,hxw,hyw,rfl⟩)
  have ht : (({x,y,w} : Finset (Vertex q n)).image Prod.fst).card = 3 := by
    simp only [image_insert, image_singleton]
    exact card_eq_three.mpr ⟨x.1,y.1,w.1,hab,haz,hbz,rfl⟩
  have hg' : 1 < (({x,y,w} : Finset (Vertex q n)).image fun v => v.1.1).card :=
    one_lt_card.mpr ⟨x.1.1, mem_image_of_mem _ (by simp), y.1.1, mem_image_of_mem _ (by simp), hij⟩
  rw [lift_transversal c ht hg'] at hh
  contradiction

lemma lift_blue (c : Col n)
    (avoid : ∀ b T, Mubayi.Ramsey.Mono 3 c b T → T.card < k)
    (S : Finset (Vertex q n))
    (h : ∀ E ⊆ S, E.card = 3 → lift c E = false) : S.card ≤ 3*k :=
  (count_fibers S Prod.fst k (one_tag c avoid false S h)).trans
    (Nat.mul_le_mul_right k (blue_tags c S h))

theorem lift_bound (c : Col n) (hq : 3*k ≤ 2*q)
    (avoid : ∀ b T, Mubayi.Ramsey.Mono 3 c b T → T.card < k)
    (b : Bool) (S : Finset (Vertex q n))
    (h : ∀ E ⊆ S, E.card = 3 → lift c E = b) : S.card ≤ 2*q := by
  have basic := count_fibers S Prod.fst k (one_tag c avoid b S h)
  by_cases small : (S.image Prod.fst).card ≤ 3
  · exact basic.trans ((Nat.mul_le_mul_right _ small).trans hq)
  cases b
  · exact (small (blue_tags c S h)).elim
  · exact red_bound c S h (by omega)

end Match161

/-! ## Color symmetry and the clique bound -/

open Finset Transfer161 Mubayi.Ramsey
open scoped Classical
namespace Match161

variable {q n k N : ℕ}

def side (e : Fin N ≃ Bool × Vertex q n) (b : Bool) : Vertex q n ↪ Fin N :=
  ⟨fun x => e.symm (b,x), fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2⟩

@[simp] lemma read_side (e : Fin N ≃ Bool × Vertex q n) (b : Bool) (x : Vertex q n) :
    e (side e b x) = (b,x) := e.apply_symm_apply _

/-- In the half marked b the transversals favor b. A mixed triple
    gets the opposite of the mark occurring twice. -/
noncomputable def doubled (e : Fin N ≃ Bool × Vertex q n) (c : Col n) : Col N :=
  fun E =>
    if ∀ x ∈ E, (e x).1 = true then lift c (E.image fun x => (e x).2)
    else if ∀ x ∈ E, (e x).1 = false then !lift c (E.image fun x => (e x).2)
    else decide (∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ (e x).1 = false ∧ (e y).1 = false)

lemma doubled_pure (e : Fin N ≃ Bool × Vertex q n) (c : Col n)
    (b : Bool) (V : Finset (Vertex q n)) (hV : V.Nonempty) :
    doubled e c (V.map (side e b)) = (if b then lift c V else !lift c V) := by
  have h (v : Bool) : (∀ x ∈ V.map (side e b), (e x).1 = v) ↔ b = v := by
    constructor
    · intro hx
      obtain ⟨x,hx'⟩ := hV
      simpa using hx (side e b x) (mem_map_of_mem _ hx')
    · intro eq x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      simpa using eq
  have eq : ((V.map (side e b)).image fun x => (e x).2) = V := by
    ext x
    simp only [mem_image, mem_map]
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,h'⟩
      simp at h'
      exact h' ▸ hv
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,by simp⟩
  unfold doubled
  simp only [eq, h]
  cases b <;> simp

lemma doubled_mixed (e : Fin N ≃ Bool × Vertex q n) (c : Col n) (b : Bool)
    (x y z : Vertex q n) (hxy : x ≠ y) :
    doubled e c {side e b x,side e b y,side e (!b) z} = !b := by
  have h : side e b x ≠ side e b y := (side e b).injective.ne hxy
  cases b <;> simp [doubled, h]

theorem doubled_bound (e : Fin N ≃ Bool × Vertex q n) (c : Col n)
    (hq : 3*k < 2*q) (avoid : ∀ b T, Mono 3 c b T → T.card < k)
    (b : Bool) (S : Finset (Fin N)) (hS : Mono 3 (doubled e c) b S) :
    S.card ≤ 2*q := by
  let P (u : Bool) := univ.filter (fun x : Vertex q n => side e u x ∈ S)
  have sub (u : Bool) : (P u).map (side e u) ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hy).2
  have cover : S.card ≤ (P b).card + (P (!b)).card := by
    have incl : S ⊆ (P b).map (side e b) ∪ (P (!b)).map (side e (!b)) := by
      intro x hx
      have inv : side e (e x).1 (e x).2 = x := e.symm_apply_apply x
      have hh : x ∈ (P (e x).1).map (side e (e x).1) :=
        mem_map.mpr ⟨(e x).2,mem_filter.mpr ⟨mem_univ _,by rw [inv]; exact hx⟩,inv⟩
      rcases show (e x).1 = b ∨ (e x).1 = !b by cases b <;> cases (e x).1 <;> simp with hb|hb
      · rw [hb] at hh
        exact mem_union_left _ hh
      · rw [hb] at hh
        exact mem_union_right _ hh
    simpa using (card_le_card incl).trans (card_union_le _ _)
  have pure (u : Bool) (E : Finset (Vertex q n)) (he : E ⊆ P u) (hc : E.card = 3) :
      (if u then lift c E else !lift c E) = b := by
    rw [← doubled_pure e c u E (card_pos.mp (by omega))]
    exact hS _ ((map_subset_map.mpr he).trans (sub _)) ((card_map ..).trans hc)
  have small : (P (!b)).card ≤ 3*k := by
    refine lift_blue c avoid _ ?_
    intro E he hc
    have hh := pure (!b) E he hc
    cases b <;> simpa using hh
  by_cases empty : P (!b) = ∅
  · have large : (P b).card ≤ 2*q := by
      apply lift_bound c hq.le avoid true
      intro E he hc
      have hh := pure b E he hc
      cases b <;> simpa using hh
    rw [empty,card_empty] at cover
    omega
  have little : (P b).card ≤ 1 := by
    by_contra! hh
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hh
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
    have diff (w : Vertex q n) : side e b w ≠ side e (!b) z := by
      intro heq
      have := congrArg e heq
      simp at this
    have same := hS {side e b x,side e b y,side e (!b) z}
      (insert_subset (mem_filter.mp hx).2 (insert_subset (mem_filter.mp hy).2
        (singleton_subset_iff.mpr (mem_filter.mp hz).2)))
      (card_eq_three.mpr ⟨_,_,_,(side e b).injective.ne hxy,diff x,diff y,rfl⟩)
    rw [doubled_mixed e c b x y z hxy] at same
    simp at same
  omega

end Match161

/-! ## Counting choices of one vertex per tag -/

open Finset Transfer161 Local161 Rows161
open scoped Classical

namespace Match161

/-- Pick one vertex independently from each tag. The only omitted triples
of positions are the blocks consisting of the three tags of one index. -/
lemma template {q n N : ℕ} (_hn : 0 < n) (hN : N ≤ (2*q*3)*n)
    (e : ((Fin q × Fin 3) × Fin n) ↪ Fin N) (c : Col N) (b : Bool)
    (hc : ∀ x y z : (Fin q × Fin 3) × Fin n,
      x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
      ¬ (x.1.1 = y.1.1 ∧ y.1.1 = z.1.1) → c {e x,e y,e z} = b) :
    ∃ H : Pattern (q*3), H ⊆ univ.powersetCard 3 ∧ holes univ H ≤ q ∧
      (tuples N (q*3)).card ≤ (2*q*3)^(q*3) * (keep (tuples N (q*3)) c b H).card := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (q*3)) (β := Fin q × Fin 3) (by simp)
  let block (a : Fin q) := univ.filter fun i => (p i).1 = a
  have block_size (a : Fin q) : (block a).card ≤ 3 := by
    calc
      (block a).card ≤ (univ : Finset (Fin 3)).card := by
        refine card_le_card_of_injOn (fun i => (p i).2) (fun _ _ => mem_univ _) ?_
        intro i hi j hj hij
        exact p.injective (Prod.ext
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij)
      _ = 3 := by simp
  let H := ((univ : Edge (q*3)).powersetCard 3) \ univ.image block
  have hholes : holes univ H ≤ q := by
    have hm : (univ : Edge (q*3)).powersetCard 3 \ H ⊆ univ.image block := by
      intro E hE
      obtain ⟨hE',hE''⟩ := mem_sdiff.mp hE
      exact by_contra fun h => hE'' (mem_sdiff.mpr ⟨hE',h⟩)
    exact (card_le_card hm).trans (card_image_le.trans (by simp))
  let f (u : Fin (q*3) → Fin n) (i : Fin (q*3)) := e (p i, u i)
  have inject (u : Fin (q*3) → Fin n) : Function.Injective (f u) := by
    intro i j hij
    exact p.injective (congrArg Prod.fst (e.injective hij))
  have good (u : Fin (q*3) → Fin n) : f u ∈ keep (tuples N (q*3)) c b H := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨⟨f u,inject u⟩,mem_univ _,rfl⟩,?_⟩
    intro E hE
    obtain ⟨hE',hE''⟩ := mem_sdiff.mp hE
    have h3 := (mem_powersetCard.mp hE').2
    refine ⟨(card_image_of_injective _ (inject u)).trans h3,?_⟩
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h3
    simp only [image_insert, image_singleton]
    refine hc (p i,u i) (p j,u j) (p k,u k) (p.injective.ne hij)
      (p.injective.ne hik) (p.injective.ne hjk) ?_
    rintro ⟨h₁,h₂⟩
    apply hE''
    refine mem_image.mpr ⟨(p j).1,mem_univ _,?_⟩
    symm
    refine eq_of_subset_of_card_le ?_ ((block_size _).trans h3.ge)
    exact insert_subset (mem_filter.mpr ⟨mem_univ _,h₁⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,rfl⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,h₂.symm⟩)))
  have lower : n^(q*3) ≤ (keep (tuples N (q*3)) c b H).card := by
    calc
      n^(q*3) = (univ : Finset (Fin (q*3) → Fin n)).card := by simp
      _ ≤ (keep (tuples N (q*3)) c b H).card := by
        refine card_le_card_of_injOn f (fun u _ => good u) ?_
        intro u _ v _ huv
        funext i
        exact congrArg Prod.snd (e.injective (congrFun huv i))
  refine ⟨H,sdiff_subset,hholes,?_⟩
  rw [tuples_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  calc
    N.descFactorial (q*3) ≤ N^(q*3) := Nat.descFactorial_le_pow _ _
    _ ≤ ((2*q*3)*n)^(q*3) := Nat.pow_le_pow_left hN _
    _ = (2*q*3)^(q*3) * n^(q*3) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ lower

end Match161

/-! ## All optima in both colors have a perfect matching -/

open Finset Transfer161 Local161 Rows161 Mubayi.Ramsey
open scoped Classical

namespace Match161

variable {q n N k a : ℕ}

lemma both_templates (e : Fin N ≃ Bool × Vertex q n) (c : Col n) (hn : 0 < n)
    (hN : N ≤ 2*q*3*n) (b : Bool) :
    ∃ H : Pattern (q*3), H ⊆ univ.powersetCard 3 ∧ holes univ H ≤ q ∧
      (tuples N (q*3)).card ≤ (2*q*3)^(q*3) *
        (keep (tuples N (q*3)) (doubled e c) b H).card := by
  refine template hn hN (side e b) (doubled e c) b ?_
  intro x y z xy xz yz h
  have t : (({x,y,z} : Finset (Vertex q n)).image Prod.fst).card = 3 := by
    simp only [image_insert,image_singleton]
    exact card_eq_three.mpr ⟨_,_,_,xy,xz,yz,rfl⟩
  have u : 1 < (({x,y,z} : Finset (Vertex q n)).image (fun v => v.1.1)).card := by
    by_contra! small
    have eq := card_le_one.mp small
    apply h
    exact ⟨eq _ (mem_image_of_mem _ (by simp : x ∈ ({x,y,z} : Finset (Vertex q n))))
      _ (mem_image_of_mem _ (by simp : y ∈ ({x,y,z} : Finset (Vertex q n)))),
      eq _ (mem_image_of_mem _ (by simp : y ∈ ({x,y,z} : Finset (Vertex q n))))
      _ (mem_image_of_mem _ (by simp : z ∈ ({x,y,z} : Finset (Vertex q n))))⟩
  have good := doubled_pure e c b {x,y,z} (by simp)
  rw [lift_transversal c t u] at good
  cases b <;> simpa using good

theorem saturate (c : Col n) (hn : 0 < n) (hk : 0 < k) (ha : 8 ≤ a)
    (avoid : ∀ b V, Mono 3 c b V → V.card < k) :
    ∃ g : Col (2*(2*k)*3*n), ∀ (b : Bool) (S : Edge (6*k)) (F : Pattern (6*k)),
      Best (tuples (2*(2*k)*3*n) (6*k)) g b
        (2^(3*a*(6*k)^2)) (2^(4*a*(6*k)^2)) S F →
      S = univ ∧ holes S F = 2*k ∧
        (↑(S.powersetCard 3 \ F) : Set (Edge (6*k))).Pairwise Disjoint := by
  let N := 2*(2*k)*3*n
  let e : Fin N ≃ Bool × Vertex (2*k) n :=
    Fintype.equivOfCardEq (by simp [N,Vertex,Tag]; ring)
  have htn : 6*k ≤ N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hn)
  refine ⟨doubled e c,?_⟩
  intro b S F hp
  have temp := both_templates e c hn le_rfl b
  rw [show 2*k*3 = 6*k by omega, show 2*(2*k)*3 = 2*(6*k) by omega] at temp
  obtain ⟨H,hH,hholes,hc⟩ := temp
  have power : (2*(6*k))^(6*k) ≤ 2^(2*(6*k)^2) := by
    rw [show 2*(6*k)^2 = 2*(6*k)*(6*k) by ring, pow_mul (2 : ℕ) (2*(6*k)) (6*k)]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have low : 3*a*(6*k)^2 + 2*(6*k)^2 < 4*a*(6*k)^2 := by
    rw [← add_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have high : 4*a*(6*k)^2 < 2*(3*a*(6*k)^2) := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact rigid (by omega) htn hp low high hH hholes (hc.trans (Nat.mul_le_mul_right _ power))
    (doubled_bound e c (by omega) avoid b)

end Match161

/-! ## A strict gap from quadratic Ramsey growth -/

open Finset Transfer161 Local161 Rows161 Mubayi.Ramsey
open scoped Classical

namespace Match161

/-- At one fixed penalty, some maximizing pattern has fewer than a third
as many omitted triples as there are positions. -/
def Gap : Prop :=
  ∃ a : ℕ, 8 ≤ a ∧ ∀ k : ℕ, 0 < k → ∀ N : ℕ, 2^(a*(6*k)^2) ≤ N → ∀ c : Col N,
    ∃ (b : Bool) (S : Edge (6*k)) (F : Pattern (6*k)),
      Best (tuples N (6*k)) c b (2^(3*a*(6*k)^2)) (2^(4*a*(6*k)^2)) S F ∧
      3 * holes S F < 6*k

/-- A version directly about the expected number of local obstructions. -/
def SmallAverage : Prop :=
  ∃ a : ℕ, 8 ≤ a ∧ ∀ k : ℕ, 0 < k → ∀ N : ℕ, 2^(a*(6*k)^2) ≤ N → ∀ c : Col N,
    ∃ (b : Bool) (S : Edge (6*k)) (F : Pattern (6*k)),
      Best (tuples N (6*k)) c b (2^(3*a*(6*k)^2)) (2^(4*a*(6*k)^2)) S F ∧
      4 * imbalance (tuples N (6*k)) c b (2^(3*a*(6*k)^2)) (2^(4*a*(6*k)^2)) S F < (↑(6*k : ℕ) : ℝ)

private lemma complete_count {C t N : ℕ} (hC : 0 < C) (ht : 0 < t)
    (ram : ∀ c : Col (2^(C*t^2)), ∃ S : Finset (Fin (2^(C*t^2))),
      S.card = t ∧ ∃ b, Mono 3 c b S)
    (hn : 2^(C*t^2) ≤ N) (c : Col N) :
    ∃ b : Bool, (tuples N t).card ≤
      2^(1+C*t^3) * (keep (tuples N t) c b (univ.powersetCard 3)).card := by
  let H := (univ : Edge t).powersetCard 3
  let P (b : Bool) (f : Fin t ↪ Fin N) := ∀ e ∈ H, OK c b f e
  have htM : t ≤ 2^(C*t^2) := by
    have sqt : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ ht
    exact (sqt.trans (Nat.le_mul_of_pos_left _ hC)).trans Nat.lt_two_pow_self.le
  have localCount (V : Finset (Fin N)) (hv : V.card = 2^(C*t^2)) :
      ∃ b : Bool, ∃ f : Fin t ↪ Fin N, P b f ∧ ∀ i, f i ∈ V := by
    obtain ⟨b, U, hu, hsub⟩ := Erdos161Sup.lift_ramsey (d := t) (t := 3) ram V hv c
    obtain ⟨hU, hmono⟩ := mem_filter.mp hu
    have sz := (mem_powersetCard.mp hU).2
    let f := (U.orderEmbOfFin sz).toEmbedding
    refine ⟨b, f, ?_, fun i => hsub (U.orderEmbOfFin_mem sz i)⟩
    intro e he
    have h3 : (e.image f).card = 3 :=
      (card_image_of_injective _ f.injective).trans (mem_powersetCard.mp he).2
    refine ⟨h3, of_decide_eq_true (hmono (e.image f) ?_ h3)⟩
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact U.orderEmbOfFin_mem sz i
  obtain ⟨b, hb⟩ := Rows161.cover htM hn P localCount
  refine ⟨b, ?_⟩
  rw [tuples_card, show C*t^3 = C*t^2*t by ring, pow_add, pow_one, pow_mul (2:ℕ) (C*t^2) t]
  refine hb.trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun f : Fin t ↪ Fin N => (f : Fin t → Fin N)) ?_
    Function.Embedding.coe_injective.injOn
  intro f hf
  refine mem_filter.mpr ⟨mem_image.mpr ⟨f, mem_univ _, rfl⟩, ?_⟩
  let _ : DecidablePred (P b) := fun _ => Classical.propDecidable _
  change f ∈ univ.filter (P b) at hf
  exact (mem_filter.mp hf).2

private lemma compare_complete {N t s R C : ℕ} {c : Col N} {b : Bool}
    {W : Family N t} {S : Edge t} {F : Pattern t}
    (hw : 0 < W.card) (hr : 0 < R)
    (p : Best W c b (2^s) R S F)
    (hc : W.card ≤ 2^C * (keep W c b (univ.powersetCard 3)).card) :
    s * holes S F ≤ C := by
  let H := (univ : Edge t).powersetCard 3
  have zero : holes univ H = 0 := by simp [holes,H]
  have cmp := p.2 univ H (Subset.refl _)
  rw [card_univ, Fintype.card_fin, zero, pow_zero, mul_one] at cmp
  have hz : 0 < (keep W c b H).card := Nat.pos_of_mul_pos_left (hw.trans_le hc)
  have bound : (2^s)^holes S F ≤ 2^C := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos hr (n := t)) hz)
    refine cmp.trans ?_
    have size : S.card ≤ t := by simpa using card_le_univ S
    calc
      _ ≤ R^t * W.card := Nat.mul_le_mul (Nat.pow_le_pow_right hr size) (card_filter_le ..)
      _ ≤ R^t * (2^C * (keep W c b H).card) := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [Nat.mul_comm (2^C) _, ← Nat.mul_assoc]
  rw [← pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem forward_average : Multiplicity161.Quadratic → SmallAverage := by
  rintro ⟨C,hC,ram⟩
  let a := 2*C+8
  refine ⟨a, by unfold a; omega, ?_⟩
  intro k hk N hN c
  let t := 6*k
  have ht : 0 < t := by unfold t; positivity
  have hn : 2^(C*t^2) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (t^2)
      (show C ≤ a by unfold a; omega))).trans hN
  obtain ⟨b,hc⟩ := complete_count hC ht (ram t ht) hn c
  have htn : t ≤ N := by
    have sqt : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ ht
    exact (sqt.trans (Nat.le_mul_of_pos_left _ hC)).trans (Nat.lt_two_pow_self.le.trans hn)
  have hw : 0 < (tuples N t).card := by
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  let R := 2^(4*a*t^2)
  obtain ⟨S,F,p⟩ := exists_best (tuples N t) c b R
    (by positivity : 0 < 2^(3*a*t^2))
  refine ⟨b,S,F,p,?_⟩
  have cost := compare_complete hw (by unfold R; positivity) p hc
  have bound : 4 * holes S F < t := by
    by_contra! bad
    have impossible : (3*a)*t^3 ≤ 4*(1+C*t^3) := by
      calc
        _ = 3*a*t^2*t := by ring
        _ ≤ 3*a*t^2*(4*holes S F) := Nat.mul_le_mul_left _ bad
        _ = 4*(3*a*t^2*holes S F) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 4 cost
    have pos : 0 < t^3 := by positivity
    rw [show 3*a = 6*C+24 by unfold a; omega,add_mul, mul_assoc] at impossible
    omega
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (imbalance_le ..) (by norm_num))
    (by exact_mod_cast bound)

theorem from_average : SmallAverage → Gap := by
  rintro ⟨a,ha,h⟩
  refine ⟨a,ha,?_⟩
  intro k hk N hn c
  obtain ⟨b,S,F,p,avg⟩ := h k hk N hn c
  refine ⟨b,S,F,p,?_⟩
  have ht : 0 < 6*k := by positivity
  have htn : 6*k ≤ N := by
    have sqt : 6*k ≤ (6*k)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ ht
    exact (sqt.trans (Nat.le_mul_of_pos_left _ (show 0 < a by omega))).trans
      (Nat.lt_two_pow_self.le.trans hn)
  have hw : 0 < (tuples N (6*k)).card := by
    rw [tuples_card]
    exact Fintype.card_pos_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa using htn))
  have scale : 16 ≤ 2^(3*a*(6*k)^2) := by
    have h4 : 4 ≤ 3*a*(6*k)^2 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h4)
  have lo := le_imbalance p hw scale (by positivity)
  have small : 3 * (holes S F : ℝ) < (↑(6*k:ℕ) : ℝ) := by linarith
  exact_mod_cast small

theorem forward : Multiplicity161.Quadratic → Gap := fun h => from_average (forward_average h)

end Match161

/-! ## The reverse implication and the endpoint -/

open Finset Transfer161 Local161 Rows161 Mubayi.Ramsey Filter Asymptotics
open scoped Classical

namespace Match161

theorem reverse_gap : Gap → Multiplicity161.Quadratic := by
  rintro ⟨a,ha,gap⟩
  refine ⟨36*a,by omega,?_⟩
  intro k hk c
  by_contra no
  let n := 2^(36*a*k^2)
  have hn : 0 < n := by unfold n; positivity
  have avoid : ∀ b T, Mono 3 c b T → T.card < k := by
    intro b T hm
    by_contra! he
    obtain ⟨V,hv,hs⟩ := exists_subset_card_eq he
    exact no ⟨V,hs,b,fun E hE => hm E (hE.trans hv)⟩
  obtain ⟨g,hg⟩ := saturate c hn hk ha avoid
  have big : 2^(a*(6*k)^2) ≤ 2*(2*k)*3*n := by
    rw [show a*(6*k)^2 = 36*a*k^2 by ring]
    exact Nat.le_mul_of_pos_left n (by positivity)
  obtain ⟨b,S,F,h,small⟩ := gap k hk _ big g
  have sat := (hg b S F h).2.1
  omega

theorem quadratic_iff_gap : Multiplicity161.Quadratic ↔ Gap := ⟨forward, reverse_gap⟩

theorem gap_endpoint {α : ℝ} (ha : 0 < α) (hu : α < 1/2) :
    ((fun n => (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
       (fun n => (Hypergraph.balancedColoringThreshold n 3 0 : ℝ))) ↔ Gap :=
  (Multiplicity161.triple_endpoint ha hu).trans
    (Multiplicity161.quadratic_iff_cubic.symm.trans quadratic_iff_gap)

theorem average_endpoint {α : ℝ} (ha : 0 < α) (hu : α < 1/2) :
    ((fun n => (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
       (fun n => (Hypergraph.balancedColoringThreshold n 3 0 : ℝ))) ↔ SmallAverage :=
  (gap_endpoint ha hu).trans ⟨fun h => forward_average (reverse_gap h), from_average⟩

end Match161

#print axioms Match161.rigid
#print axioms Match161.doubled_bound
#print axioms Match161.template
#print axioms Match161.saturate
#print axioms Match161.forward
#print axioms Match161.quadratic_iff_gap
#print axioms Match161.gap_endpoint
#print axioms Match161.average_endpoint
