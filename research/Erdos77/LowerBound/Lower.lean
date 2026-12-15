import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# The classical lower bound in Erdős problem 77

The graph-theoretic portion through `exists_ramsey_counterexample` is adapted from
@TheWaler, proofs/Erdos78.erdos_78.variants.nonconstructive.lean in
https://github.com/lefttosolve2/open-math-agents (Apache-2.0).
Changes include a quantitative induction, a sharp exponential base in the
finite first-moment argument and a lower bound on the limit inferior.
-/

namespace Erdos77Bounds

open SimpleGraph

private def copy_comap {α β γ : Type*} {G : SimpleGraph α} {H : SimpleGraph γ}
    (e : β ↪ γ) (f : Copy G (H.comap e)) : Copy G H where
  toHom :=
    { toFun := fun x => e (f x)
      map_rel' := fun h => f.toHom.map_rel' h }
  injective' := e.injective.comp f.injective

private def copy_comap_compl {α β γ : Type*} {G : SimpleGraph α} {H : SimpleGraph γ}
    (e : β ↪ γ) (f : Copy G (H.comap e)ᶜ) : Copy G Hᶜ where
  toHom :=
    { toFun := fun x => e (f x)
      map_rel' := fun h => by
        have h' := f.toHom.map_rel' h
        rw [SimpleGraph.compl_adj] at h' ⊢
        exact ⟨fun heq => h'.1 (e.injective heq), h'.2⟩ }
  injective' := e.injective.comp f.injective

private def extend_complete_copy {V : Type*} {C : SimpleGraph V} {k : ℕ}
    (v₀ : V) (S : Finset V) (hS : ∀ v ∈ S, v ≠ v₀ ∧ C.Adj v₀ v)
    (f : Copy (completeGraph (Fin k)) (C.comap (Function.Embedding.subtype (· ∈ S)))) :
    Copy (completeGraph (Fin (k + 1))) C where
  toHom :=
    { toFun := fun i => if h : i.1 < k then (f ⟨i.1, h⟩).1 else v₀
      map_rel' := by
        intro i j hij
        change i ≠ j at hij
        by_cases hi : i.1 < k
        · by_cases hj : j.1 < k
          · simp only [hi, hj, ↓reduceDIte]
            have hne : (⟨i.1, hi⟩ : Fin k) ≠ ⟨j.1, hj⟩ := by
              intro heq
              apply hij
              have hval : i.1 = j.1 := congrArg (fun x : Fin k => x.1) heq
              exact Fin.ext hval
            exact f.toHom.map_rel' hne
          · simp only [hi, hj, ↓reduceDIte]
            exact (C.adj_comm _ _).mp (hS (f ⟨i.1, hi⟩).1 (f ⟨i.1, hi⟩).2).2
        · by_cases hj : j.1 < k
          · simp only [hi, hj, ↓reduceDIte]
            exact (hS (f ⟨j.1, hj⟩).1 (f ⟨j.1, hj⟩).2).2
          · exfalso
            apply hij
            apply Fin.ext
            omega }
  injective' := by
    intro i j hij
    change (if h : i.1 < k then (f ⟨i.1, h⟩).1 else v₀) =
      (if h : j.1 < k then (f ⟨j.1, h⟩).1 else v₀) at hij
    by_cases hi : i.1 < k
    · by_cases hj : j.1 < k
      · simp only [hi, hj, ↓reduceDIte] at hij
        have heq : f ⟨i.1, hi⟩ = f ⟨j.1, hj⟩ := Subtype.ext hij
        have hval : i.1 = j.1 := congrArg (fun x : Fin k => x.1) (f.injective heq)
        exact Fin.ext hval
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij (hS (f ⟨i.1, hi⟩).1 (f ⟨i.1, hi⟩).2).1
    · by_cases hj : j.1 < k
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (hS (f ⟨j.1, hj⟩).1 (f ⟨j.1, hj⟩).2).1
      · apply Fin.ext
        omega

private lemma ramsey_exists_aux : ∀ s k l : ℕ, k + l = s →
    ∀ (V : Type) [Fintype V], 2 ^ s ≤ Fintype.card V →
      ∀ C : SimpleGraph V,
        (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro k l hkl
    have hk : k = 0 := by omega
    subst hk
    exact fun V _ _ C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩
  | succ s ih =>
    intro k l hkl
    cases k with
    | zero =>
      exact fun V _ _ C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩
    | succ k' =>
      cases l with
      | zero =>
        exact fun V _ _ C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩
      | succ l' =>
        have hN₁ := ih k' (l' + 1) (by omega)
        have hN₂ := ih (k' + 1) l' (by omega)
        
        intro V _ hcard C
        classical
        rw [pow_succ] at hcard
        have hpos : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hcard
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
        let S₁ : Finset V := Finset.univ.filter (fun v => v ≠ v₀ ∧ C.Adj v₀ v)
        let S₂ : Finset V := Finset.univ.filter (fun v => v ≠ v₀ ∧ ¬ C.Adj v₀ v)
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          exact hv2.2 hv1.2
        have hunion : S₁ ∪ S₂ = Finset.univ.erase v₀ := by
          ext v
          simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          tauto
        have hsum : S₁.card + S₂.card = Fintype.card V - 1 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
        have hsplit : 2 ^ s ≤ S₁.card ∨ 2 ^ s ≤ S₂.card := by omega
        rcases hsplit with h1 | h2
        · let e₁ : {v : V // v ∈ S₁} ↪ V := Function.Embedding.subtype (· ∈ S₁)
          have hcard1 : 2 ^ s ≤ Fintype.card {v : V // v ∈ S₁} := by
            simpa [Fintype.card_coe] using h1
          rcases hN₁ {v : V // v ∈ S₁} hcard1 (C.comap e₁) with hf | hf
          · rcases (hf : Nonempty _) with ⟨f⟩
            left
            refine ⟨extend_complete_copy v₀ S₁ ?_ f⟩
            intro v hv
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨hv.1, hv.2⟩
          · rcases (hf : Nonempty _) with ⟨f⟩
            right
            exact ⟨copy_comap_compl e₁ f⟩
        · let e₂ : {v : V // v ∈ S₂} ↪ V := Function.Embedding.subtype (· ∈ S₂)
          have hcard2 : 2 ^ s ≤ Fintype.card {v : V // v ∈ S₂} := by
            simpa [Fintype.card_coe] using h2
          rcases hN₂ {v : V // v ∈ S₂} hcard2 (C.comap e₂) with hf | hf
          · rcases (hf : Nonempty _) with ⟨f⟩
            left
            exact ⟨copy_comap e₂ f⟩
          · rcases (hf : Nonempty _) with ⟨f⟩
            right
            have hcompl_eq : (C.comap e₂)ᶜ = Cᶜ.comap e₂ := by
              ext x y
              simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, e₂,
                Function.Embedding.coe_subtype, ne_eq, Subtype.ext_iff]
            rw [hcompl_eq] at f
            refine ⟨extend_complete_copy v₀ S₂ ?_ f⟩
            intro v hv
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨hv.1, by rw [SimpleGraph.compl_adj]; exact ⟨hv.1.symm, hv.2⟩⟩

lemma diagonalRamsey_gt_of_counterexample {n k : ℕ}
    (C : SimpleGraph (Fin n))
    (h1 : ¬ (completeGraph (Fin k)).IsContained C)
    (h2 : ¬ (completeGraph (Fin k)).IsContained Cᶜ) :
    n < SimpleGraph.diagonalRamsey k := by
  let S : Set ℕ :=
    { m : ℕ | ∀ (G : SimpleGraph (Fin m)),
      (completeGraph (Fin k)).IsContained G ∨ (completeGraph (Fin k)).IsContained Gᶜ }
  have hne : S.Nonempty := by
    have hN := ramsey_exists_aux (k + k) k k rfl
    exact ⟨2 ^ (k + k), fun G => hN (Fin _) (by simp) G⟩
  have hmem : SimpleGraph.diagonalRamsey k ∈ S := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  let e : Fin (SimpleGraph.diagonalRamsey k) ↪ Fin n := Fin.castLEEmb hle
  rcases hmem (C.comap e) with hf | hf
  · rcases (hf : Nonempty _) with ⟨f⟩
    exact h1 ⟨copy_comap e f⟩
  · rcases (hf : Nonempty _) with ⟨f⟩
    exact h2 ⟨copy_comap_compl e f⟩

abbrev Pair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private def toGraph {n : ℕ} (c : Pair n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    if h : u < v then c ⟨(u, v), h⟩ = true
    else if h' : v < u then c ⟨(v, u), h'⟩ = true
    else False
  symm := ⟨by
    intro u v huv
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt_of_gt h1
      simp only [h1, h2, ↓reduceDIte] at huv ⊢
      exact huv
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at huv ⊢
        exact huv
      · simp only [h1, h2, ↓reduceDIte] at huv⟩
  loopless := ⟨by
    intro u
    simp⟩

private lemma toGraph_adj_of_lt {n : ℕ} (c : Pair n → Bool) {u v : Fin n} (h : u < v) :
    (toGraph c).Adj u v ↔ c ⟨(u, v), h⟩ = true := by
  simp [toGraph, h]

private lemma toGraph_compl_adj_of_lt {n : ℕ} (c : Pair n → Bool) {u v : Fin n} (h : u < v) :
    (toGraph c)ᶜ.Adj u v ↔ c ⟨(u, v), h⟩ = false := by
  simp [SimpleGraph.compl_adj, ne_of_lt h, toGraph, h]

def pairsIn {n : ℕ} (s : Finset (Fin n)) : Finset (Pair n) :=
  Finset.univ.filter (fun p => p.1.1 ∈ s ∧ p.1.2 ∈ s)

lemma pairsIn_card {n : ℕ} (s : Finset (Fin n)) :
    (pairsIn s).card = s.card * (s.card - 1) / 2 := by
  let L : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.1 < p.2)
  let G : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.2 < p.1)
  let D : Finset (Fin n × Fin n) := (s ×ˢ s).filter (fun p => p.1 = p.2)
  have hPL : (pairsIn s).card = L.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [L, Finset.mem_filter, Finset.mem_product]
      exact ⟨hp, p.2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro q hq
      simp only [L, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨⟨q, hq.2⟩, by simp [pairsIn, hq.1], rfl⟩
  have hLG : L.card = G.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [L, Finset.mem_filter, Finset.mem_product] at hp
      simp only [G, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      simp only [G, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [L, hq.1.1, hq.1.2, hq.2], by simp⟩
  have hDs : D.card = s.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · intro x hx
      exact ⟨(x, x), by simp [D, hx], rfl⟩
  have hdisj1 : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [L, G, Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hdisj2 : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with h1 | h1
    · exact ne_of_lt h1.2 hp2.2
    · exact ne_of_gt h1.2 hp2.2
  have hunion : (L ∪ G) ∪ D = s ×ˢ s := by
    ext ⟨u, v⟩
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have htotal : 2 * (pairsIn s).card + s.card = s.card * s.card := by
    have hc : ((L ∪ G) ∪ D).card = (s ×ˢ s).card := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_product, ← hLG, ← hPL, hDs] at hc
    omega
  cases hk : s.card with
  | zero =>
    rw [hk] at htotal
    omega
  | succ m =>
    rw [hk] at htotal
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [hmul] at htotal
    have h2 : 2 * (pairsIn s).card = (m + 1) * m := by omega
    simp only [Nat.add_sub_cancel]
    omega

private def monoGraphs {n : ℕ} (s : Finset (Fin n)) (b : Bool) : Finset (Pair n → Bool) :=
  Finset.univ.filter (fun c => ∀ p ∈ pairsIn s, c p = b)

private lemma monoGraphs_card_mul {n : ℕ} (s : Finset (Fin n)) (b : Bool) :
    (monoGraphs s b).card * 2 ^ (pairsIn s).card ≤ 2 ^ Fintype.card (Pair n) := by
  let res : (Pair n → Bool) → ({p : Pair n // p ∉ pairsIn s} → Bool) :=
    fun c p => c p.1
  have hinj : Set.InjOn res (monoGraphs s b) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, monoGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext p
    by_cases hp : p ∈ pairsIn s
    · rw [hc₁ p hp, hc₂ p hp]
    · exact congrFun heq ⟨p, hp⟩
  have hle : (monoGraphs s b).card ≤ Fintype.card ({p : Pair n // p ∉ pairsIn s} → Bool) := by
    have h := Finset.card_le_card_of_injOn res (fun _ _ => Finset.mem_univ _) hinj
    simpa [Finset.card_univ] using h
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe] at hle
  have hsub : (pairsIn s).card ≤ Fintype.card (Pair n) := Finset.card_le_univ (pairsIn s)
  have hmul := Nat.mul_le_mul_right (2 ^ (pairsIn s).card) hle
  rwa [← pow_add, Nat.sub_add_cancel hsub] at hmul

/-- Convert a proper two-coloring of the clique hypergraph into a Ramsey witness. -/
lemma exists_graph_of_good {n k : ℕ} (c : Pair n → Bool)
    (hc : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ¬ ∃ b : Bool, ∀ x ∈ pairsIn s, c x = b) :
    ∃ C : SimpleGraph (Fin n),
      ¬ (completeGraph (Fin k)).IsContained C ∧ ¬ (completeGraph (Fin k)).IsContained Cᶜ := by
  refine ⟨toGraph c, ?_, ?_⟩
  · intro hf
    rcases (hf : Nonempty _) with ⟨f⟩
    let s : Finset (Fin n) := Finset.univ.image f
    have hscard : s.card = k := by
      dsimp only [s]
      rw [← SimpleGraph.Copy.coe_toHom, Finset.card_image_of_injective _ f.injective,
        Finset.card_univ, Fintype.card_fin]
    have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩
    have hc_mono : c ∈ monoGraphs s true := by
      simp only [monoGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp.1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp.2
      have hij : i ≠ j := by
        intro h
        subst h
        exact ne_of_lt p.2 (hi.symm.trans hj)
      have hadj : (toGraph c).Adj p.1.1 p.1.2 := by
        rw [← hi, ← hj]
        exact f.toHom.map_rel' hij
      exact (toGraph_adj_of_lt c p.2).mp hadj
    exact hc s hs_mem ⟨true, (Finset.mem_filter.mp hc_mono).2⟩
  · intro hf
    rcases (hf : Nonempty _) with ⟨f⟩
    let s : Finset (Fin n) := Finset.univ.image f
    have hscard : s.card = k := by
      dsimp only [s]
      rw [← SimpleGraph.Copy.coe_toHom, Finset.card_image_of_injective _ f.injective,
        Finset.card_univ, Fintype.card_fin]
    have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hscard⟩
    have hc_mono : c ∈ monoGraphs s false := by
      simp only [monoGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp.1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp.2
      have hij : i ≠ j := by
        intro h
        subst h
        exact ne_of_lt p.2 (hi.symm.trans hj)
      have hadj : (toGraph c)ᶜ.Adj p.1.1 p.1.2 := by
        rw [← hi, ← hj]
        exact f.toHom.map_rel' hij
      exact (toGraph_compl_adj_of_lt c p.2).mp hadj
    exact hc s hs_mem ⟨false, (Finset.mem_filter.mp hc_mono).2⟩

private lemma exists_ramsey_counterexample {n k : ℕ}
    (hlt : 2 * n.choose k < 2 ^ (k * (k - 1) / 2)) :
    ∃ C : SimpleGraph (Fin n),
      ¬ (completeGraph (Fin k)).IsContained C ∧ ¬ (completeGraph (Fin k)).IsContained Cᶜ := by
  let Bad : Finset (Pair n → Bool) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
      (fun s => monoGraphs s true ∪ monoGraphs s false)
  have hbad_mul : Bad.card * 2 ^ (k * (k - 1) / 2) ≤
      (2 * n.choose k) * 2 ^ Fintype.card (Pair n) := by
    have h1 : Bad.card ≤
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (monoGraphs s true ∪ monoGraphs s false).card :=
      Finset.card_biUnion_le
    calc Bad.card * 2 ^ (k * (k - 1) / 2)
        ≤ (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (monoGraphs s true ∪ monoGraphs s false).card) * 2 ^ (k * (k - 1) / 2) :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (monoGraphs s true ∪ monoGraphs s false).card * 2 ^ (k * (k - 1) / 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (2 * 2 ^ Fintype.card (Pair n)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
          have hpcard : (pairsIn s).card = k * (k - 1) / 2 := by
            rw [pairsIn_card, hscard]
          rw [← hpcard]
          have hu := Finset.card_union_le (monoGraphs s true) (monoGraphs s false)
          calc (monoGraphs s true ∪ monoGraphs s false).card * 2 ^ (pairsIn s).card
              ≤ ((monoGraphs s true).card + (monoGraphs s false).card) * 2 ^ (pairsIn s).card :=
                Nat.mul_le_mul_right _ hu
            _ = (monoGraphs s true).card * 2 ^ (pairsIn s).card +
                (monoGraphs s false).card * 2 ^ (pairsIn s).card :=
                Nat.add_mul _ _ _
            _ ≤ 2 ^ Fintype.card (Pair n) + 2 ^ Fintype.card (Pair n) :=
                Nat.add_le_add (monoGraphs_card_mul s true) (monoGraphs_card_mul s false)
            _ = 2 * 2 ^ Fintype.card (Pair n) := by ring
      _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card *
            (2 * 2 ^ Fintype.card (Pair n)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * n.choose k) * 2 ^ Fintype.card (Pair n) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  have hbad_lt_mul : Bad.card * 2 ^ (k * (k - 1) / 2) <
      2 ^ (k * (k - 1) / 2) * 2 ^ Fintype.card (Pair n) :=
    lt_of_le_of_lt hbad_mul (Nat.mul_lt_mul_of_pos_right hlt (by positivity))
  have hbad_lt : Bad.card < (Finset.univ : Finset (Pair n → Bool)).card := by
    have hlt' : Bad.card < 2 ^ Fintype.card (Pair n) := by
      rw [mul_comm (2 ^ (k * (k - 1) / 2))] at hbad_lt_mul
      exact Nat.lt_of_mul_lt_mul_right hbad_lt_mul
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using hlt'
  have hex : ∃ c : Pair n → Bool, c ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Pair n → Bool)) ⊆ Bad := fun c _ => hall c
    exact not_le_of_gt hbad_lt (Finset.card_le_card hsub)
  obtain ⟨c, hc⟩ := hex
  refine exists_graph_of_good c ?_
  rintro s hs ⟨b, hb⟩
  apply hc
  apply Finset.mem_biUnion.mpr
  refine ⟨s, hs, ?_⟩
  cases b
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

/-- A coarse factorial estimate suffices once we square the target inequality. -/
private lemma factorial_bound {k : ℕ} (hk : 5 ≤ k) :
    2 * 2 ^ k < k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right k.factorial (show 2 ≤ k + 1 by omega)]

private lemma union_bound {k : ℕ} (hk : 5 ≤ k) :
    2 * (Nat.sqrt (2 ^ k)).choose k < 2 ^ (k * (k - 1) / 2) := by
  let n := Nat.sqrt (2 ^ k)
  let e := k * (k - 1) / 2
  have he : 2 * e = k * (k - 1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
  have hexp : k * k ≤ (k + e) * 2 := by
    have h := Nat.mul_sub_left_distrib k k 1
    rw [mul_one] at h
    omega
  have hpow : n ^ k ≤ 2 ^ k * 2 ^ e := by
    apply (Nat.pow_le_pow_iff_left (show (2 : ℕ) ≠ 0 by decide)).mp
    calc
      (n ^ k) ^ 2 = (n * n) ^ k := by rw [← sq, ← pow_mul, ← pow_mul, mul_comm k 2]
      _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (Nat.sqrt_le _) _
      _ ≤ (2 ^ k * 2 ^ e) ^ 2 := by
        rw [← pow_add, ← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) hexp
  by_contra! h
  change 2 ^ e ≤ 2 * n.choose k at h
  have hpos : 0 < n.choose k := by
    have h' : 0 < 2 ^ e := by positivity
    omega
  have hlt := Nat.mul_lt_mul_of_pos_right (factorial_bound hk) hpos
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at hlt
  have hb := (Nat.descFactorial_le_pow n k).trans hpow
  have hc := Nat.mul_le_mul_left (2 ^ k) h
  rw [← mul_assoc, mul_comm (2 ^ k) 2] at hc
  exact (hlt.trans_le (hb.trans hc)).false

/-- The finite first-moment bound at the sharp classical base. -/
theorem two_pow_lt_ramsey_sq {k : ℕ} (hk : 5 ≤ k) :
    2 ^ k < diagonalRamsey k * diagonalRamsey k := by
  obtain ⟨C, hC, hc⟩ := exists_ramsey_counterexample (union_bound hk)
  exact Nat.sqrt_lt.mp (diagonalRamsey_gt_of_counterexample C hC hc)

/-- The actual roots are strictly above √2 on this tail. -/
theorem root_lower {k : ℕ} (hk : 5 ≤ k) :
    Real.sqrt 2 < (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) := by
  have hs : (Real.sqrt 2) ^ k < (diagonalRamsey k : ℝ) := by
    have hsq : ((Real.sqrt 2) ^ k) ^ 2 < (diagonalRamsey k : ℝ) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num), sq]
      exact_mod_cast two_pow_lt_ramsey_sq hk
    nlinarith [Nat.cast_nonneg (α := ℝ) (diagonalRamsey k)]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [one_div]
  have hr := Real.rpow_lt_rpow (by positivity) hs (inv_pos.mpr hk')
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hr

open Filter

/-- The Ramsey induction also supplies the upper bound needed to form a real liminf. -/
private lemma root_upper {k : ℕ} (hk : 0 < k) :
    (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)) ≤ 4 := by
  have ha : diagonalRamsey k ≤ 2 ^ (k + k) := by
    unfold diagonalRamsey classicalRamsey graphRamsey
    apply Nat.sInf_le
    intro G
    exact ramsey_exists_aux (k + k) k k rfl (Fin _) (by simp) G
  have hb : (diagonalRamsey k : ℝ) ≤ 4 ^ k := by
    rw [← two_mul, pow_mul] at ha
    exact_mod_cast ha
  rw [one_div]
  have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hb (inv_nonneg.mpr (Nat.cast_nonneg k))
  rwa [Real.pow_rpow_inv_natCast (by norm_num) hk.ne'] at hr

/-- Classical lower limit, without assuming that the roots converge. -/
theorem lower_limit :
    Real.sqrt 2 ≤ liminf (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  refine le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ?_) ?_
  · exact ⟨4, (eventually_gt_atTop 0).mono fun _ hk => root_upper hk⟩
  · exact (eventually_ge_atTop 5).mono fun _ hk => (root_lower hk).le

/-- Consequently any explicit value proposed for the limit is at least √2. -/
theorem possible_answer_lower {L : ℝ}
    (h : Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop
      (nhds L)) : Real.sqrt 2 ≤ L :=
  ge_of_tendsto h ((eventually_ge_atTop 5).mono fun _ hk => (root_lower hk).le)

end Erdos77Bounds

#print axioms Erdos77Bounds.two_pow_lt_ramsey_sq
#print axioms Erdos77Bounds.root_lower
#print axioms Erdos77Bounds.lower_limit
#print axioms Erdos77Bounds.possible_answer_lower
