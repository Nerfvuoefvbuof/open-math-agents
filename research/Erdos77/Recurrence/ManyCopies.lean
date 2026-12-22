import Joins

/-! A sufficient condition for perfect fractional tiling using only diagonal numbers. -/
open SimpleGraph Finset
noncomputable section
namespace RamseyGrowth

variable {V : Type} [Fintype V] {j k d : ℕ} {G : SimpleGraph V}

theorem perfect_off (hj : 0 < j) (hg : Avoids G k)
    (hsize : 2 * (classicalRamsey j k - 1) + 1 + j * diagonalRamsey (j+1) < Fintype.card V)
    {y : V → ℝ} (hy : Admissible G j y) : ∑ x, y x ≤ 0 := by
  classical
  let m := diagonalRamsey (j+1)
  have mp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt (size_positive hy)
  let s := debt y / m
  have hs : 0 ≤ s := div_nonneg (debt_nonneg y) mp.le
  have pay : debt y = (m:ℝ)*s := (mul_div_cancel₀ _ mp.ne').symm
  let H := univ.filter (fun x => s < y x)
  let Y := univ.filter (fun x => -s ≤ j*y x)
  have large : 2*(classicalRamsey j k - 1) + 1 < Y.card := mild_many hs pay hsize
  have sub : H ⊆ Y := by
    intro x hx
    have high := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (neg_nonpos.mpr hs).trans
      (mul_nonneg (Nat.cast_nonneg _) (hs.trans high.le))⟩
  have empty : H = ∅ := by
    by_contra hn
    exact large.not_ge (small_neighborhoods hg (protected_heavy hj hy s) sub
      (nonempty_iff_ne_empty.mpr hn))
  have bound : ∑ x, y x + debt y ≤ (∑ x ∈ H, y x) + (m:ℝ)*s := tail_mass hy hs
  rw [empty, sum_empty, ← pay] at bound
  linarith

theorem perfect_many (hj : 0 < j) (hd : d*(j-1) < k)
    (hg : Avoids G k)
    (hsize : 2*(diagonalRamsey k - 1) + d*(1+j*diagonalRamsey (j+1)) < d*Fintype.card V) :
    IsGreatest {z : ℝ | ∃ y, Admissible G j y ∧ ∑ x, y x = z} 0 := by
  have joined := join_bound hj (by omega : 0 < k) hd
  have h : 2 * (classicalRamsey j k - 1) + 1 + j * diagonalRamsey (j+1) < Fintype.card V := by
    by_contra! hn
    have u := Nat.mul_le_mul_left d hn
    have t : d*(classicalRamsey j k - 1) ≤ diagonalRamsey k - 1 := by omega
    linarith
  refine ⟨⟨fun _ => 0, ⟨fun _ => zero_le_one, fun _ _ => by simp⟩,by simp⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  exact perfect_off hj hg h hy

end RamseyGrowth
