import TwoSides

/-! Forcing a clique through any surviving vertex, after arbitrary deletions. -/
open Finset SimpleGraph Filter
noncomputable section
namespace RamseyGrowth

variable {V : Type} {G : SimpleGraph V} {k j : ℕ}

theorem cover_through (hg : Avoids G k) (hj : 2*(j-1)<k)
    (Y : Finset V) (x : V) (hx : x ∈ Y)
    (large : 5*(diagonalRamsey k - 1)+6 < 6*Y.card) :
    ∃ C : Finset V, C ⊆ Y ∧ x ∈ C ∧ (G.IsNClique (j+1) C ∨ Gᶜ.IsNClique (j+1) C) := by
  classical
  by_contra h
  let R := (Y.erase x).filter (G.Adj x)
  let B := (Y.erase x).filter (fun z => ¬G.Adj x z)
  have sz : R.card+B.card+1 = Y.card := by
    unfold R B
    rw [card_filter_add_card_filter_not, card_erase_add_one hx]
  have dis : Disjoint R B :=
    Finset.disjoint_left.mpr fun _ hR hB => (mem_filter.mp hB).2 (mem_filter.mp hR).2
  have r (C : Finset V) (hs : C ⊆ R) (hc : G.IsNClique j C) : False :=
    h ⟨insert x C,insert_subset hx (hs.trans ((filter_subset _ _).trans (erase_subset _ _))),
      mem_insert_self _ _,.inl (hc.insert fun _ hv => (mem_filter.mp (hs hv)).2)⟩
  have b (C : Finset V) (hs : C ⊆ B) (hc : Gᶜ.IsNClique j C) : False := by
    apply h
    refine ⟨insert x C,insert_subset hx (hs.trans ((filter_subset _ _).trans (erase_subset _ _))),
      mem_insert_self _ _,.inr (hc.insert ?_)⟩
    intro v hv
    have e := mem_filter.mp (hs hv)
    exact (compl_adj _ _ _).mpr ⟨(mem_erase.mp e.1).1.symm,e.2⟩
  have limit := cross_limit hg R B dis r b hj
  omega

theorem no_protected (hg : Avoids G k) (hj : 2*(j-1)<k)
    {H Y : Finset V} (hp : Protected G j H Y) (sub : H ⊆ Y)
    (large : 5*(diagonalRamsey k - 1)+6 < 6*Y.card) : H = ∅ := by
  by_contra hn
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨C,hs,hc,he⟩ := cover_through hg hj Y x (sub hx) large
  exact hp C hs ⟨x,hc,hx⟩ he

variable [Fintype V]

theorem perfect_resilient (hg : Avoids G k) (hj : 0<j) (half : 2*(j-1)<k)
    (hsize : 5*(diagonalRamsey k - 1)+6+6*(j*diagonalRamsey (j+1)) < 6*Fintype.card V)
    {y : V → ℝ} (hy : Admissible G j y) : ∑ x, y x ≤ 0 := by
  classical
  let m := diagonalRamsey (j+1)
  have mp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt (size_positive hy)
  let s := debt y / m
  have hs : 0 ≤ s := div_nonneg (debt_nonneg y) mp.le
  have pay : debt y = (m:ℝ)*s := (mul_div_cancel₀ _ mp.ne').symm
  let H := univ.filter (fun x => s < y x)
  let Y := univ.filter (fun x => -s ≤ j*y x)
  have large : 5*(diagonalRamsey k - 1)+6 < 6*Y.card := by
    have h := mild_many (k:=j) (A:=(5*(diagonalRamsey k - 1)+6)/6) hs pay (by unfold m; omega)
    change _ < Y.card at h
    omega
  have sub : H ⊆ Y := by
    intro x hx
    have high := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (neg_nonpos.mpr hs).trans
      (mul_nonneg (Nat.cast_nonneg _) (hs.trans high.le))⟩
  have empty : H=∅ := no_protected hg half (protected_heavy hj hy s) sub large
  have bound : ∑ x, y x + debt y ≤ (∑ x ∈ H, y x) + (m:ℝ)*s := tail_mass hy hs
  rw [empty, sum_empty, ← pay] at bound
  linarith

theorem single_obstruction (hj : 0 < j) (half : 2*(j+1) ≤ k+1)
    (hg : Avoids G k) (near : 7*(diagonalRamsey k-1) ≤ 8*Fintype.card V)
    (bad : Deficient G j) :
    diagonalRamsey k ≤ 25*k*diagonalRamsey (j+1) := by
  obtain ⟨y,hy,hpos⟩ := bad
  have h : ¬(5*(diagonalRamsey k - 1)+6+6*(j*diagonalRamsey (j+1)) < 6*Fintype.card V) :=
    fun f => hpos.not_ge (perfect_resilient hg hj (by omega) f hy)
  have b : j + 1 ≤ k := by omega
  have c := le_diagonal (j+1)
  have d := Nat.mul_le_mul_right (diagonalRamsey (j+1)) b
  rw [add_mul,one_mul] at d
  rw [mul_assoc]
  omega

def EighthFailure (α : ℝ) (k : ℕ) : Prop :=
  ∃ (j N : ℕ) (G : SimpleGraph (Fin N)), 0 < j ∧ 2*(j+1) ≤ k+1 ∧
    (j:ℝ)+1 ≤ α*k+1 ∧ Avoids G k ∧
    7*(diagonalRamsey k-1) ≤ 8*N ∧ Deficient G j

theorem repeated_eighth_gap {α : ℝ} (ha : 0 < α)
    (h : ∃ᶠ k in atTop, EighthFailure α k) :
    lowRate ≤ α * highRate := by
  apply repeated_flat_gap ha (by decide : 0 < 25) 1
  apply h.mono
  rintro k ⟨j,N,G,hj,half,hp,hg,hn,hbad⟩
  refine ⟨j+1,by omega,?_,?_⟩
  · push_cast
    linarith
  rw [pow_one]
  exact single_obstruction hj half hg (by simpa using hn) hbad

theorem repeated_eighth_no_limit {α : ℝ} (ha : 0 < α) (hsmall : α < 1)
    (h : ∃ᶠ k in atTop, EighthFailure α k) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => (diagonalRamsey n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds L) := by
  intro hd
  obtain ⟨c,hc⟩ := roots_iff.mp hd
  change Tendsto logRate atTop (nhds c) at hc
  have eq : highRate = lowRate := hc.limsup_eq.trans hc.liminf_eq.symm
  have g := repeated_eighth_gap ha h
  rw [eq] at g
  exact (mul_lt_of_lt_one_left low_pos hsmall).not_ge g

end RamseyGrowth
