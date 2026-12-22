import TileLimit
import Mathlib.Data.Finset.Sum

/-! Transfer a local failure of coverage to a larger Ramsey coloring. -/
open SimpleGraph Finset
noncomputable section

namespace RamseyGrowth

variable {V W : Type} {k j t : ℕ}

def graft (G : SimpleGraph V) (S : Finset V) (x : V) (B : SimpleGraph W) :
    SimpleGraph (↥S ⊕ W) where
  Adj a b := match a,b with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr _ => G.Adj u x
    | .inr _, .inl v => G.Adj x v
    | .inr i, .inr l => B.Adj i l
  symm := ⟨by intro a b; cases a <;> cases b <;> exact Adj.symm⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

theorem graft_flip (G : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∉ S) (B : SimpleGraph W) :
    (graft G S x B)ᶜ = graft Gᶜ S x Bᶜ := by
  ext i l
  cases i with
  | inl u =>
    have hu : (u:V) ≠ x := fun e => hx (e ▸ u.2)
    cases l <;> simp [graft, compl_adj,hu]
  | inr u =>
    cases l with
    | inl v =>
      have hv : x ≠ (v:V) := fun e => hx (e.symm ▸ v.2)
      simp [graft,compl_adj,hv]
    | inr v => simp [graft,compl_adj]

theorem graft_avoids {G : SimpleGraph V} {S : Finset V} {x : V} {B : SimpleGraph W}
    (ht : k + 1 = j + t)
    (hg : ∀ C, ¬ G.IsNClique k C) (hb : ∀ C, ¬ B.IsNClique t C)
    (hp : ∀ D : Finset V, D ⊆ S → G.IsNClique j D → (∀ u ∈ D, G.Adj x u) → False)
    (C : Finset (↥S ⊕ W)) : ¬ (graft G S x B).IsNClique k C := by
  classical
  intro hc
  let e : ↥S ↪ V := Function.Embedding.subtype (· ∈ S)
  let A := C.toLeft.map e
  have hsub : A ⊆ S := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hv
    exact u.2
  have clique : G.IsClique (A : Set V) := by
    intro u hu v hv huv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb',rfl⟩ := mem_map.mp hv
    exact hc.isClique (mem_toLeft.mp ha) (mem_toLeft.mp hb')
      (fun h => huv (congrArg e (Sum.inl.inj h)))
  have cb : B.IsClique (C.toRight : Set W) := by
    intro u hu v hv huv
    exact hc.isClique (mem_toRight.mp hu) (mem_toRight.mp hv) (fun h => huv (Sum.inr.inj h))
  have small : C.toRight.card < t := by
    by_contra! h
    obtain ⟨T,hT,sz⟩ := exists_subset_card_eq h
    exact hb T ⟨cb.subset (fun _ h' => hT h'),sz⟩
  have total : A.card + C.toRight.card = k := by
    unfold A
    rw [card_map, card_toLeft_add_card_toRight, hc.card_eq]
  by_cases h : C.toRight.card = 0
  · exact hg A ⟨clique,by omega⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.toRight.card by omega)
  obtain ⟨D,hD,sz⟩ := exists_subset_card_eq (show j ≤ A.card by omega)
  apply hp D (hD.trans hsub) ⟨clique.subset (fun _ h' => hD h'),sz⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_map.mp (hD hv)
  exact hc.isClique (mem_toRight.mp hi) (mem_toLeft.mp ha) (by simp)

def Avoids (G : SimpleGraph V) (n : ℕ) : Prop :=
  (∀ C, ¬ G.IsNClique n C) ∧ (∀ C, ¬ Gᶜ.IsNClique n C)

theorem avoider_exists (ht : 0 < t) :
    ∃ B : SimpleGraph (Fin (diagonalRamsey t - 1)), Avoids B t := by
  by_contra hn
  have bad : diagonalRamsey t ≤ diagonalRamsey t - 1 := by
    change sInf {n | ∀ B : SimpleGraph (Fin n), (completeGraph (Fin t)).IsContained B ∨
      (completeGraph (Fin t)).IsContained Bᶜ} ≤ _
    apply Nat.sInf_le
    intro B
    by_contra hc
    rw [not_or] at hc
    exact hn ⟨B,(fun _ f => hc.1 ((not_cliqueFree_iff_top_isContained _).mp f.not_cliqueFree)),
      fun _ f => hc.2 ((not_cliqueFree_iff_top_isContained _).mp f.not_cliqueFree)⟩
  have := le_diagonal t
  omega

theorem clone_bound {G : SimpleGraph V} {S : Finset V} {x : V}
    (ht : 0 < t) (he : k+1 = j+t) (hg : Avoids G k) (hx : x ∉ S)
    (hp : ∀ D : Finset V, D ⊆ S →
      ¬ ((G.IsNClique j D ∧ ∀ u ∈ D, G.Adj x u) ∨ (Gᶜ.IsNClique j D ∧ ∀ u ∈ D, Gᶜ.Adj x u))) :
    S.card + (diagonalRamsey t - 1) < diagonalRamsey k := by
  obtain ⟨B,hB⟩ := avoider_exists ht
  have h := diagonal_cap (graft G S x B) univ (k:=k)
    (fun C _ => graft_avoids he hg.1 hB.1 (fun D hD hc ha => hp D hD (.inl ⟨hc,ha⟩)) C)
    (by
      rw [graft_flip G hx]
      exact fun C _ => graft_avoids he hg.2 hB.2
        (fun D hD hc ha => hp D hD (.inr ⟨hc,ha⟩)) C)
  simpa using h

end RamseyGrowth
