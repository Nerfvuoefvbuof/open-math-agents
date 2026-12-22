import Attainment

/-! Exact extremal objective for the fractional cover dual. -/
open Finset SimpleGraph
noncomputable section
namespace RamseyGrowth

variable {V : Type} [Fintype V] {k : ℕ}

theorem protected_witness {G : SimpleGraph V} {H : Finset V} (hp : Protected G k H univ) :
    ∃ y : V → ℝ, Admissible G k y ∧ ∑ x, y x = (H.card : ℝ) := by
  classical
  let y (x : V) : ℝ := if x ∈ H then 1 else 0
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro x
    unfold y
    split <;> norm_num
  · intro C hc
    apply le_of_eq
    apply sum_eq_zero
    intro x hx
    exact if_neg (fun h => hp C (subset_univ _) ⟨x,hx,h⟩ hc)
  · simp [y]

def objectives (V : Type) [Fintype V] (k : ℕ) : Set ℝ :=
  {z | ∃ (G : SimpleGraph V) (y : V → ℝ), Admissible G k y ∧ ∑ x, y x = z}

theorem exact_dual (hk : 0 < k) (hN : tileThreshold k 1 < Fintype.card V) :
    IsGreatest (objectives V k) (coreBound k : ℝ) := by
  have bound : coreBound k ≤ (univ : Finset V).card := by
    rw [card_univ]
    have ha := off_le_diag k
    have hb := Nat.le_mul_of_pos_left (diagonalRamsey (k+1)) hk
    unfold tileThreshold at hN
    rw [one_mul] at hN
    unfold coreBound
    omega
  obtain ⟨H, _, hs⟩ := exists_subset_card_eq bound
  obtain ⟨G,hp⟩ := build_core hk H hs
  obtain ⟨y,hy,he⟩ := protected_witness hp
  refine ⟨⟨G,y,hy,by rwa [hs] at he⟩, ?_⟩
  rintro z ⟨B,w,hw,rfl⟩
  simpa using robust_bound hk (by decide : 0 < 1) hN hw

theorem gap_iff {G : SimpleGraph V} {L : ℕ} (hk : 0 < k) (hL : 1 < L)
    (hN : tileThreshold k L < Fintype.card V) :
    (∃ y : V → ℝ, Admissible G k y ∧
       (coreBound k : ℝ) - 1 + 1/(L : ℝ) < ∑ x, y x) ↔
    (∃ H : Finset V, H.card = coreBound k ∧ Protected G k H univ) := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact isolated_core hk hL hN hy he
  rintro ⟨H,hs,hp⟩
  obtain ⟨y,hy,he⟩ := protected_witness hp
  refine ⟨y,hy,?_⟩
  rw [he,hs]
  have hh : (1:ℝ) < L := by exact_mod_cast hL
  have sm : (1:ℝ) / L < 1 := (div_lt_one (by linarith : (0:ℝ) < L)).mpr hh
  linarith

theorem pascal_diag (hk : 0 < k) : diagonalRamsey (k+1) ≤ 2 * classicalRamsey k (k+1) := by
  classical
  change sInf {n | ∀ G : SimpleGraph (Fin n), (completeGraph (Fin (k+1))).IsContained G ∨
    (completeGraph (Fin (k+1))).IsContained Gᶜ} ≤ 2 * classicalRamsey k (k+1)
  apply Nat.sInf_le
  intro G
  by_contra hc
  rw [not_or] at hc
  have hr (C) (ht : G.IsNClique (k+1) C) :=
    hc.1 ((not_cliqueFree_iff_top_isContained _).mp ht.not_cliqueFree)
  have hb (C) (ht : Gᶜ.IsNClique (k+1) C) :=
    hc.2 ((not_cliqueFree_iff_top_isContained _).mp ht.not_cliqueFree)
  · let v : Fin (2 * classicalRamsey k (k+1)) := ⟨0,Nat.mul_pos (by decide) (off_pos hk)⟩
    let S := univ.erase v
    let A := S.filter (G.Adj v)
    let B := S.filter (fun x => ¬ G.Adj v x)
    have ha : A.card < classicalRamsey k (k+1) := by
      apply off_cap G
      · intro C h ht
        exact hr _ (ht.insert (a := v) (fun x hx => (mem_filter.mp (h hx)).2))
      · exact fun C _ => hb C
    have hbb : B.card < classicalRamsey k (k+1) := by
      apply off_cap Gᶜ
      · intro C h ht
        apply hb _ (ht.insert (a:=v) ?_)
        intro x hx
        have h' := mem_filter.mp (h hx)
        exact (compl_adj _ _ _).mpr ⟨(mem_erase.mp h'.1).1.symm,h'.2⟩
      · rw [compl_compl]
        exact fun C _ => hr C
    have total : A.card + B.card + 1 = 2 * classicalRamsey k (k+1) := by
      unfold A B S
      rw [card_filter_add_card_filter_not, card_erase_add_one (mem_univ v), card_univ,
        Fintype.card_fin]
    omega


end RamseyGrowth
