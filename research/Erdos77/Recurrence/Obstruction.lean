import TwoLevels

/-! Numerically scaled consequences of failure. The tile size is j+1. -/
open SimpleGraph Finset
noncomputable section
namespace RamseyGrowth

variable {V : Type} [Fintype V] {G : SimpleGraph V} {j k : ℕ}

def Deficient (G : SimpleGraph V) (j : ℕ) : Prop :=
  ∃ y, Admissible G j y ∧ 0 < ∑ x, y x

def cutSize (k j : ℕ) := max 1 (j+1 - (k+2)/3)

theorem necessary_gap (hj : 0 < j) (half : 2*(j+1) ≤ k)
    (hg : Avoids G k)
    (near : 7*(diagonalRamsey k-1) ≤ 8*Fintype.card V)
    (localSize : 3*(diagonalRamsey k-1) ≤
      3*Fintype.card V + diagonalRamsey (k+1-j))
    (bad : Deficient G j) :
    diagonalRamsey k ≤ 256*k*diagonalRamsey (j+1) ∨
    diagonalRamsey (k+1-j) ≤ 16*(k+1-j)*diagonalRamsey (cutSize k j) := by
  let q := cutSize k j
  let t := k+1-j
  let w := j+1-q
  have hq : 0 < q := by unfold q cutSize; omega
  have hqj : q ≤ j := by unfold q cutSize; omega
  have hw : 0 < w := by unfold w; omega
  have h3 : 3*(w-1)<k := by unfold w q cutSize; omega
  have ht : j ≤ t := by unfold t; omega
  have htp : 0 < t := by omega
  by_contra hb
  rw [not_or] at hb
  have large : 5*(diagonalRamsey k-1) +
      6*(q+q*diagonalRamsey j+j*(2*diagonalRamsey (j+1))) < 6*Fintype.card V := by
    have hr := le_diagonal (j+1)
    have a1 : q ≤ k*diagonalRamsey (j+1) :=
      le_trans (by omega : q ≤ k) (Nat.le_mul_of_pos_right _ (by omega))
    have a2 : q*diagonalRamsey j ≤ k*diagonalRamsey (j+1) :=
      Nat.mul_le_mul (by omega) (diagonal_mono (Nat.le_succ _))
    have a3 : j*diagonalRamsey (j+1) ≤ k*diagonalRamsey (j+1) :=
      Nat.mul_le_mul_right _ (by omega)
    have a4 := hb.1
    have a5 := le_diagonal k
    have a6 : 0 < k*diagonalRamsey (j+1) := by omega
    have a7 : j*(2*diagonalRamsey (j+1)) = 2*(j*diagonalRamsey (j+1)) := by ring
    rw [a7]
    rw [mul_assoc] at a4
    omega
  have gap : diagonalRamsey k+2+j*(2*diagonalRamsey q) ≤
      Fintype.card V + diagonalRamsey t := by
    have a1 : j*diagonalRamsey q ≤ t*diagonalRamsey q := Nat.mul_le_mul_right _ ht
    have a2 : ¬ diagonalRamsey t ≤ 16*t*diagonalRamsey q := hb.2
    rw [mul_assoc] at a2
    have a3 : j*(2*diagonalRamsey q) = 2*(j*diagonalRamsey q) := by ring
    rw [a3]
    have a4 := Nat.mul_pos htp (hq.trans_le (le_diagonal q))
    change 3*(diagonalRamsey k-1) ≤ 3*Fintype.card V + diagonalRamsey t at localSize
    omega
  obtain ⟨y,hy,pos⟩ := bad
  have g := perfect_two hj htp hq hw (by unfold w; omega) (by unfold t; omega)
    (by omega) h3 hg large gap
  exact pos.not_ge (g.2 ⟨y,hy,rfl⟩)

theorem cut_ratio (hj : 0 < j) (half : 2*(j+1) ≤ k)
    {α : ℝ} (ha : 0 ≤ α) (hs : (j:ℝ)+1 ≤ α*k) :
    (cutSize k j : ℝ) ≤ α*(k+1-j : ℕ)+1 := by
  have pos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have t : ((k+1-j : ℕ) : ℝ) = (k:ℝ)+1-j := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  by_cases h : cutSize k j ≤ 1
  · exact (show (cutSize k j:ℝ) ≤ 1 by exact_mod_cast h).trans
      (le_add_of_nonneg_left (mul_nonneg ha (Nat.cast_nonneg _)))
  have num : 3*cutSize k j + k ≤ 3*(j+1) := by unfold cutSize at *; omega
  have hn : 3*(cutSize k j:ℝ) + k ≤ 3*((j:ℝ)+1) := by exact_mod_cast num
  have hf : 2*((j:ℝ)+1) ≤ k := by exact_mod_cast half
  rw [t]
  apply le_of_mul_le_mul_right _ pos
  have e := mul_le_mul_of_nonneg_right hs (show 0 ≤ (k:ℝ)+1-j by linarith)
  have f := mul_le_mul_of_nonneg_right hn pos.le
  have u := mul_self_le_mul_self (by positivity) hf
  nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]

end RamseyGrowth
