import Agreement

/-! Combining two choices of the threshold in the fractional covering dual. -/
open SimpleGraph Finset
noncomputable section
namespace RamseyGrowth

variable {V : Type} [Fintype V] {G : SimpleGraph V} {j k t q w : ℕ} {y : V → ℝ}

private theorem mild_sub {s : ℝ} (hs : 0 ≤ s) :
    univ.filter (fun x => s < y x) ⊆ univ.filter (fun x => -s ≤ j*y x) := by
  intro x hx
  have high := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, (neg_nonpos.mpr hs).trans
    (mul_nonneg (Nat.cast_nonneg _) (hs.trans high.le))⟩

theorem top_mass (hj : 0 < j) (ht : 0 < t) (he : k+1 = j+t) (hg : Avoids G k)
    (hy : Admissible G j y) {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hp : debt y = (m:ℝ)*s)
    (big : diagonalRamsey k + 2 + j*m ≤ Fintype.card V + diagonalRamsey t) :
    ∀ x, y x ≤ s := by
  classical
  have mono := diagonal_mono (show t ≤ k by omega)
  let Y := univ.filter (fun x => -s ≤ j*y x)
  have large : diagonalRamsey k + 1 - diagonalRamsey t < Y.card :=
    mild_many hs hp (by omega)
  intro x
  by_contra! hu
  have cap := clone_protected ht he hg (protected_heavy hj hy s) (mild_sub hs)
    ⟨x,mem_filter.mpr ⟨mem_univ x,hu⟩⟩
  change Y.card + diagonalRamsey t ≤ diagonalRamsey k + 1 at cap
  omega

theorem few_high (hj : 0 < j) (hq : 0 < q) (hw : 0 < w)
    (he : q+w=j+1) (h2 : 2*(j-1)<k) (h3 : 3*(w-1)<k)
    (hg : Avoids G k) (hy : Admissible G j y)
    {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hp : debt y = (m:ℝ)*s)
    (big : 5*(diagonalRamsey k - 1) + 6*(q+q*diagonalRamsey j+j*m) < 6*Fintype.card V) :
    (univ.filter (fun x => s < y x)).card < diagonalRamsey q := by
  apply protected_six hg (protected_heavy hj hy s) (mild_sub hs) hj hq hw he h2 h3
  have h := mild_many (k := j) (A := (5*(diagonalRamsey k - 1) +
    6*(q+q*diagonalRamsey j))/6) hs hp (by omega)
  omega

theorem perfect_two (hj : 0 < j) (ht : 0 < t) (hq : 0 < q) (hw : 0 < w)
    (he : q+w=j+1) (hd : k+1 = j+t) (h2 : 2*(j-1)<k) (h3 : 3*(w-1)<k)
    (hg : Avoids G k)
    (large : 5*(diagonalRamsey k - 1) +
      6*(q+q*diagonalRamsey j+j*(2*diagonalRamsey (j+1))) < 6*Fintype.card V)
    (gap : diagonalRamsey k + 2 + j*(2*diagonalRamsey q) ≤
       Fintype.card V + diagonalRamsey t) :
    IsGreatest {z : ℝ | ∃ y, Admissible G j y ∧ ∑ x, y x = z} 0 := by
  refine ⟨⟨fun _ => 0, ⟨fun _ => zero_le_one, fun _ _ => by simp⟩,by simp⟩,?_⟩
  rintro z ⟨y,hy,rfl⟩
  have rj : 0 < diagonalRamsey (j+1) := Nat.zero_lt_of_lt (size_positive hy)
  have rq : 0 < diagonalRamsey q := hq.trans_le (le_diagonal q)
  let a := 2*diagonalRamsey (j+1)
  let b := 2*diagonalRamsey q
  have pa : (0:ℝ) < a := by unfold a; positivity
  have pb : (0:ℝ) < b := by unfold b; positivity
  let s := debt y / a
  let u := debt y / b
  have hs : 0 ≤ s := div_nonneg (debt_nonneg y) pa.le
  have hu : 0 ≤ u := div_nonneg (debt_nonneg y) pb.le
  have ea : debt y = (a:ℝ)*s := (mul_div_cancel₀ _ pa.ne').symm
  have eb : debt y = (b:ℝ)*u := (mul_div_cancel₀ _ pb.ne').symm
  have hcap := few_high hj hq hw he h2 h3 hg hy hs ea large
  have top := top_mass hj ht hd hg hy hu eb gap
  let H := univ.filter (fun x => s < y x)
  have sumH : ∑ x ∈ H, y x ≤ (diagonalRamsey q:ℝ) * u := by
    apply (sum_le_sum (s := H) (fun x _ => top x)).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap.le) hu
  have e : ∑ x, y x + debt y ≤ (∑ x ∈ H, y x) + (diagonalRamsey (j+1):ℝ)*s :=
    tail_mass hy hs
  unfold a at ea
  unfold b at eb
  push_cast at ea eb
  linarith

end RamseyGrowth
