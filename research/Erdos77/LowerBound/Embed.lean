import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted placements of rooted trees in a finite hypergraph

Start at the distinguished node and grow a connected set of assigned
nodes. Each new node touches one old hyperedge. The common variable
provides at most m choices, then the degree bound pays for the new
hyperedge. An original leaf other than the distinguished node is always
attached to its actual parent, so it receives the weighted degree bound.
-/

namespace Erdos77Bounds

open Finset

variable {α ι V : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [DecidableEq V]

/-- Vertices receiving no parent map arrow from a non-root vertex. -/
def parentLeaves (r : α) (par : α → α) : Finset α :=
  univ.filter fun x => ∀ y, y ≠ r → par y ≠ x

private structure EmbedBounds (I : Finset ι) (E : ι → Finset V)
    (label : ι → ι → V) (w : V → ℝ) (m : ℕ) (d ρ : ℝ) : Prop where
  size : ∀ i ∈ I, (E i).card ≤ m
  lab : ∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j
  pos : 0 ≤ d
  rho : 0 ≤ ρ
  weights : ∀ u, 0 ≤ w u
  degree : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) ≤ d
  weighted : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) * w u ≤ d * ρ

variable {I : Finset ι} {E : ι → Finset V} {label : ι → ι → V}
  {w : V → ℝ} {m : ℕ} {d ρ : ℝ} {r t : α} {par : α → α} {v : V}
  {B L : Finset α} {x z : α} {a : ι}

omit [Fintype ι] [DecidableEq ι] in
/-- Group possible extensions by the variable shared with an already
assigned hyperedge. The extension is determined by its new hyperedge. -/
private lemma EmbedBounds.one_choice (h : EmbedBounds I E label w m d ρ)
    {β : Type*} (U : Finset β) (i : β → ι) (hinj : Set.InjOn i U)
    (j : ι) (hj : j ∈ I)
    (hu : ∀ b ∈ U, i b ∈ I ∧ (E (i b) ∩ E j).Nonempty)
    (leaf : Prop) [Decidable leaf] (f : β → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ b ∈ U, f b = c * (if leaf then w (label (i b) j) else 1)) :
    (∑ b ∈ U, f b) ≤ c * (m * d) * (if leaf then ρ else 1) := by
  have hρ := h.rho
  have hd := h.pos
  have hl (b : β) (hb : b ∈ U) : label (i b) j ∈ E (i b) ∩ E j :=
    h.lab _ (hu b hb).1 _ hj (hu b hb).2
  let g := fun b => label (i b) j
  have hg : ∀ b ∈ U, g b ∈ E j := fun b hb => (mem_inter.mp (hl b hb)).2
  rw [← sum_fiberwise_of_maps_to (g := g) hg]
  calc
    _ ≤ ∑ _ ∈ E j, c * (d * (if leaf then ρ else 1)) := by
      apply sum_le_sum
      intro u _
      let T := U.filter (fun b => g b = u)
      have ht : T.card ≤ (I.filter fun i => u ∈ E i).card := by
        apply card_le_card_of_injOn i
        · intro b hb
          obtain ⟨hb, hbu⟩ := mem_filter.mp hb
          exact mem_filter.mpr ⟨(hu b hb).1, hbu ▸ (mem_inter.mp (hl b hb)).1⟩
        · intro b hb b' hb' he
          exact hinj (mem_filter.mp hb).1 (mem_filter.mp hb').1 he
      have ht' : (T.card : ℝ) ≤ ((I.filter fun i => u ∈ E i).card : ℝ) := by
        exact_mod_cast ht
      calc
        _ = ∑ _ ∈ T, c * (if leaf then w u else 1) := by
          apply sum_congr rfl
          intro b hb
          obtain ⟨hb, he⟩ := mem_filter.mp hb
          rw [hf b hb, show label (i b) j = u from he]
        _ = c * (T.card * (if leaf then w u else 1)) := by
          rw [sum_const, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hc
          by_cases he : leaf
          · simp only [if_pos he]
            exact (mul_le_mul_of_nonneg_right ht' (h.weights u)).trans (h.weighted u)
          · simp only [if_neg he, mul_one]
            exact ht'.trans (h.degree u)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have he : ((E j).card : ℝ) ≤ m := by exact_mod_cast h.size j hj
      have hfactor : 0 ≤ (if leaf then ρ else (1 : ℝ)) := by split <;> positivity
      exact (mul_le_mul_of_nonneg_right he (by positivity :
        0 ≤ c * (d * (if leaf then ρ else 1)))).trans_eq (by ring)

/-- A nonempty proper subset has a tree edge crossing its boundary. -/
private lemma crossing_edge (hp : ∀ S : Finset α, S.Nonempty → r ∉ S →
    ∃ y ∈ S, par y ∉ S) (ht : t ∈ B) (hb : B.card < Fintype.card α) :
    ∃ x ∉ B, ∃ z ∈ B, (x ≠ r ∧ par x = z) ∨ (z ≠ r ∧ par z = x) := by
  by_cases hr : r ∈ B
  · have hc : (univ \ B).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ B), card_univ]
      omega
    obtain ⟨x, hx, hx'⟩ := hp _ hc (by simp [hr])
    have hxB := (mem_sdiff.mp hx).2
    have hz : par x ∈ B := by simpa using hx'
    exact ⟨x, hxB, par x, hz, .inl ⟨ne_of_mem_of_not_mem hr hxB |>.symm, rfl⟩⟩
  · obtain ⟨z, hz, hz'⟩ := hp B ⟨t, ht⟩ hr
    exact ⟨par z, hz', z, hz, .inr ⟨ne_of_mem_of_not_mem hz hr, rfl⟩⟩

/-- Unassigned coordinates are fixed to a common default so each partial
placement occurs exactly once. -/
private def partialMaps (I : Finset ι) (E : ι → Finset V) (v : V)
    (r t : α) (par : α → α) (a : ι) (B : Finset α) : Finset (α → ι) :=
  univ.filter fun φ => (∀ y ∈ B, φ y ∈ I) ∧ (∀ y ∉ B, φ y = a) ∧
    v ∈ E (φ t) ∧ ∀ y ∈ B, y ≠ r → par y ∈ B → (E (φ y) ∩ E (φ (par y))).Nonempty

private noncomputable def embedWeight (par : α → α) (label : ι → ι → V)
    (w : V → ℝ) (L B : Finset α) (φ : α → ι) : ℝ :=
  ∏ y ∈ B ∩ L, w (label (φ y) (φ (par y)))

private lemma forget_coord {φ : α → ι} (ht : t ∈ B) (hx : x ∉ B)
    (hφ : φ ∈ partialMaps I E v r t par a (insert x B)) :
    Function.update φ x a ∈ partialMaps I E v r t par a B := by
  obtain ⟨_, hI, hfix, hv, he⟩ := mem_filter.mp hφ
  have hsame (y : α) (hy : y ∈ B) : Function.update φ x a y = φ y :=
    Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hsame y hy]
    exact hI y (mem_insert_of_mem hy)
  · intro y hy
    by_cases hyx : y = x
    · subst y
      exact Function.update_self _ _ _
    rw [Function.update_of_ne hyx]
    exact hfix y (by simp [hyx, hy])
  · rwa [hsame t ht]
  · intro y hy hyr hpy
    rw [hsame y hy, hsame _ hpy]
    exact he y (mem_insert_of_mem hy) hyr (mem_insert_of_mem hpy)

private lemma EmbedBounds.step (h : EmbedBounds I E label w m d ρ)
    (a : ι) (v : V) (ht : t ∈ B) (hx : x ∉ B) (hz : z ∈ B)
    (hadj : (x ≠ r ∧ par x = z) ∨ (z ≠ r ∧ par z = x))
    (hparent : x ∈ L → par x = z)
    (hclosed : ∀ y ∈ B ∩ L, par y ∈ B) :
    (∑ φ ∈ partialMaps I E v r t par a (insert x B), embedWeight par label w L (insert x B) φ)
      ≤ (∑ φ ∈ partialMaps I E v r t par a B, embedWeight par label w L B φ) *
        (m * d) * (if x ∈ L then ρ else 1) := by
  let U := partialMaps I E v r t par a (insert x B)
  let fix := fun φ : α → ι => Function.update φ x a
  have hmap : ∀ φ ∈ U, fix φ ∈ partialMaps I E v r t par a B :=
    fun _ hφ => forget_coord ht hx hφ
  rw [← sum_fiberwise_of_maps_to (g := fix) hmap, sum_mul, sum_mul]
  apply sum_le_sum
  intro φ hφ
  let T := U.filter fun ψ => fix ψ = φ
  have hsame (ψ : α → ι) (hψ : ψ ∈ T) (y : α) (hy : y ≠ x) : ψ y = φ y := by
    have he : Function.update ψ x a y = φ y := congrFun (mem_filter.mp hψ).2 y
    rwa [Function.update_of_ne hy] at he
  have hinj : Set.InjOn (fun ψ : α → ι => ψ x) T := by
    intro ψ hψ χ hχ he
    funext y
    by_cases hy : y = x
    · subst y
      exact he
    exact (hsame ψ hψ y hy).trans (hsame χ hχ y hy).symm
  have hz' := ne_of_mem_of_not_mem hz hx
  have hj := (mem_filter.mp hφ).2.1 z hz
  have hu (ψ : α → ι) (hψ : ψ ∈ T) : ψ x ∈ I ∧ (E (ψ x) ∩ E (φ z)).Nonempty := by
    obtain ⟨_, hI, _, _, he⟩ := mem_filter.mp (mem_filter.mp hψ).1
    refine ⟨hI x (mem_insert_self _ _), ?_⟩
    rw [← hsame ψ hψ z hz']
    rcases hadj with ⟨hx', hp⟩ | ⟨hzr, hp⟩
    · rw [← hp]
      exact he x (mem_insert_self _ _) hx' (by rw [hp]; exact mem_insert_of_mem hz)
    · rw [inter_comm, ← hp]
      exact he z (mem_insert_of_mem hz) hzr (by rw [hp]; exact mem_insert_self _ _)
  refine h.one_choice T (fun ψ => ψ x) hinj (φ z) hj hu (x ∈ L) _ _ ?_ ?_
  · exact prod_nonneg (fun _ _ => h.weights _)
  · intro ψ hψ
    have hprev : embedWeight par label w L B ψ = embedWeight par label w L B φ := by
      apply prod_congr rfl
      intro y hy
      rw [hsame ψ hψ _ (ne_of_mem_of_not_mem (mem_inter.mp hy).1 hx),
        hsame ψ hψ _ (ne_of_mem_of_not_mem (hclosed y hy) hx)]
    unfold embedWeight at hprev ⊢
    by_cases hl : x ∈ L
    · have hn : x ∉ B ∩ L := fun h' => hx (mem_inter.mp h').1
      rw [insert_inter_of_mem hl, prod_insert hn, hprev, if_pos hl, hparent hl,
        hsame ψ hψ z hz', mul_comm]
    · rw [insert_inter_of_notMem hl, hprev, if_neg hl, mul_one]

private lemma EmbedBounds.grow (h : EmbedBounds I E label w m d ρ)
    (a : ι) (v : V)
    (hp : ∀ S : Finset α, S.Nonempty → r ∉ S → ∃ x ∈ S, par x ∉ S)
    (ht : t ∉ L) (hl : ∀ x ∈ L, ∀ y, y ≠ r → par y ≠ x)
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ Fintype.card α) :
    ∃ B : Finset α, B.card = n ∧ t ∈ B ∧ (∀ y ∈ B ∩ L, par y ∈ B) ∧
      (∑ φ ∈ partialMaps I E v r t par a B, embedWeight par label w L B φ) ≤
        d * (m*d)^(n-1) * ρ^(B ∩ L).card := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : ({t} : Finset α) ∩ L = ∅ := by
      ext y
      simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, hy⟩
      exact ht hy
    refine ⟨{t}, card_singleton _, mem_singleton_self _, ?_, ?_⟩
    · simp [he]
    · let T := partialMaps I E v r t par a {t}
      have hc : T.card ≤ (I.filter fun i => v ∈ E i).card := by
        apply card_le_card_of_injOn (fun φ => φ t)
        · intro φ hφ
          obtain ⟨_, hI, _, hv, _⟩ := mem_filter.mp hφ
          exact mem_filter.mpr ⟨hI _ (mem_singleton_self _), hv⟩
        · intro φ hφ ψ hψ heq
          funext y
          by_cases hy : y = t
          · subst y
            exact heq
          have hy' : y ∉ ({t} : Finset α) := by simpa using hy
          exact ((mem_filter.mp hφ).2.2.1 y hy').trans ((mem_filter.mp hψ).2.2.1 y hy').symm
      have hcard : (T.card : ℝ) ≤ d := (Nat.cast_le.mpr hc).trans (h.degree v)
      simpa [T, embedWeight, he] using hcard
  | succ n hn ih =>
    obtain ⟨B, hb, htB, hclosed, hbound⟩ := ih (by omega)
    obtain ⟨x, hx, z, hz, hadj⟩ := crossing_edge hp htB (by omega)
    have hparent (hxL : x ∈ L) : par x = z := by
      rcases hadj with h' | h'
      · exact h'.2
      · exact (hl x hxL z h'.1 h'.2).elim
    refine ⟨insert x B, by rw [card_insert_of_notMem hx, hb], mem_insert_of_mem htB, ?_, ?_⟩
    · intro y hy
      obtain ⟨hby, hly⟩ := mem_inter.mp hy
      rcases mem_insert.mp hby with rfl | hy'
      · rw [hparent hly]
        exact mem_insert_of_mem hz
      · exact mem_insert_of_mem (hclosed y (mem_inter.mpr ⟨hy', hly⟩))
    · have hd := h.pos
      have hρ := h.rho
      have hfactor : 0 ≤ (if x ∈ L then ρ else (1 : ℝ)) := by split <;> positivity
      apply (h.step a v htB hx hz hadj hparent hclosed).trans
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (m : ℝ)*d)) hfactor).trans
      rw [show n+1-1 = n-1+1 by omega, pow_succ]
      apply le_of_eq
      by_cases hxL : x ∈ L
      · have hn' : x ∉ B ∩ L := fun hx' => hx (mem_inter.mp hx').1
        rw [if_pos hxL, insert_inter_of_mem hxL, card_insert_of_notMem hn', pow_succ]
        ring
      · rw [if_neg hxL, insert_inter_of_notMem hxL]
        ring

/-- The sum over all placements of a parent map with a fixed root and a
distinguished node. The distinguished node must cover the specified
variable. No injectivity of the placement is required. -/
theorem weighted_embeddings (I : Finset ι) (E : ι → Finset V) (v : V)
    (r t : α) (par : α → α) (label : ι → ι → V) (w : V → ℝ)
    (hp : ∀ B : Finset α, B.Nonempty → r ∉ B → ∃ x ∈ B, par x ∉ B)
    (hm : ∀ i ∈ I, (E i).card ≤ m)
    (hlab : ∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j)
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hw : ∀ u, 0 ≤ w u)
    (hdeg : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) ≤ d)
    (hweight : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) * w u ≤ d * ρ) :
    (∑ φ ∈ (univ : Finset (α → ι)).filter
      (fun φ => (∀ x, φ x ∈ I) ∧ v ∈ E (φ t) ∧
        ∀ x, x ≠ r → (E (φ x) ∩ E (φ (par x))).Nonempty),
      ∏ x ∈ (parentLeaves r par).erase t, w (label (φ x) (φ (par x)))) ≤
        d * (m*d)^(Fintype.card α - 1) * ρ^((parentLeaves r par).card - 1) := by
  let L := (parentLeaves r par).erase t
  have h : EmbedBounds I E label w m d ρ := ⟨hm, hlab, hd, hρ, hw, hdeg, hweight⟩
  have hl : ∀ x ∈ L, ∀ y, y ≠ r → par y ≠ x :=
    fun _ hx => (mem_filter.mp (mem_erase.mp hx).2).2
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨t⟩
  rcases isEmpty_or_nonempty ι with he | ha
  · have : IsEmpty (α → ι) := ⟨fun φ => he.false (φ t)⟩
    rw [univ_eq_empty, filter_empty, sum_empty]
    positivity
  obtain ⟨B, hb, _, _, hh⟩ := h.grow ha.some v hp (notMem_erase t _) hl _ hpos le_rfl
  have hB := eq_univ_of_card B hb
  subst B
  simp [partialMaps, embedWeight] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ hρ' pred_card_le_card_erase) (by positivity))

end Erdos77Bounds
