import Cloning

/-! A near-critical Ramsey coloring has no positive fractional deficit
at smaller orders when there is a sufficient gap in diagonal Ramsey numbers. -/

open SimpleGraph Finset
noncomputable section

namespace RamseyGrowth

variable {V : Type} {k j t : ℕ} {G : SimpleGraph V}

theorem clone_protected (ht : 0 < t) (he : k+1 = j+t) (hg : Avoids G k)
    {H Y : Finset V} (hp : Protected G j H Y) (sub : H ⊆ Y) (h : H.Nonempty) :
    Y.card + diagonalRamsey t ≤ diagonalRamsey k + 1 := by
  classical
  obtain ⟨x,hx⟩ := h
  have v := sub hx
  · have cap : (Y.erase x).card + (diagonalRamsey t - 1) < diagonalRamsey k := by
      apply clone_bound ht he hg (notMem_erase x Y)
      intro C hC hc
      apply hp (insert x C) (insert_subset v (hC.trans (erase_subset _ _)))
        ⟨x,mem_insert_self _ _,hx⟩
      exact hc.imp (fun c => c.1.insert c.2) (fun c => c.1.insert c.2)
    rw [card_erase_of_mem v] at cap
    omega

variable [Fintype V]

theorem perfect_dual (hj : 0 < j) (ht : 0 < t) (he : k+1 = j+t)
    (hg : Avoids G k)
    (hsize : diagonalRamsey k + 2 + j * diagonalRamsey (j+1) ≤
      Fintype.card V + diagonalRamsey t)
    {y : V → ℝ} (hy : Admissible G j y) : ∑ x, y x ≤ 0 := by
  classical
  let m := diagonalRamsey (j+1)
  have mp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt (size_positive hy)
  let s := debt y / m
  have hs : 0 ≤ s := div_nonneg (debt_nonneg y) mp.le
  have pay : debt y = (m:ℝ)*s := (mul_div_cancel₀ _ mp.ne').symm
  let H := univ.filter (fun x => s < y x)
  let Y := univ.filter (fun x => -s ≤ j*y x)
  have mono := diagonal_mono (show t ≤ k by omega)
  have large : diagonalRamsey k + 1 - diagonalRamsey t < Y.card := by
    apply mild_many hs pay
    unfold m
    omega
  have sub : H ⊆ Y := by
    intro x hx
    have high := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (neg_nonpos.mpr hs).trans
      (mul_nonneg (Nat.cast_nonneg _) (hs.trans high.le))⟩
  have empty : H = ∅ := by
    by_contra hn
    have cap := clone_protected ht he hg (protected_heavy hj hy s) sub
      (nonempty_iff_ne_empty.mpr hn)
    change Y.card + diagonalRamsey t ≤ diagonalRamsey k + 1 at cap
    omega
  have bound : ∑ x, y x + debt y ≤ (∑ x ∈ H, y x) + (m:ℝ)*s := tail_mass hy hs
  rw [empty, sum_empty, ← pay] at bound
  linarith

theorem perfect_critical (hj : 0 < j) (ht : 0 < t) (he : k+1 = j+t)
    (hg : Avoids G k) (hn : Fintype.card V + 1 = diagonalRamsey k)
    (gap : j * diagonalRamsey (j+1) + 3 ≤ diagonalRamsey t) :
    IsGreatest {z : ℝ | ∃ y, Admissible G j y ∧ ∑ x, y x = z} 0 := by
  refine ⟨⟨fun _ => 0, ⟨fun _ => zero_le_one, fun _ _ => by simp⟩,by simp⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  exact perfect_dual hj ht he hg (by omega) hy

end RamseyGrowth
