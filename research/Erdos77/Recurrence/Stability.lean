import DualTable

/-! The worst possible fractional deficit, with a gap for non-extremal colorings. -/

open Finset SimpleGraph
noncomputable section
namespace RamseyGrowth

def coreBound (k : ℕ) := classicalRamsey k (k+1) - 1
def tileThreshold (k L : ℕ) :=
  2*k*diagonalRamsey k + k*(L*diagonalRamsey (k+1))

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k L : ℕ} {y : V → ℝ}

theorem heavy_set (hk : 0 < k) (hL : 0 < L) (hN : tileThreshold k L < Fintype.card V)
    (hy : Admissible G k y) :
    ∃ H : Finset V, H.card ≤ coreBound k ∧
      (∑ x, y x) + debt y ≤ (∑ x ∈ H, y x) + debt y / L := by
  have dr : 0 < diagonalRamsey (k+1) := Nat.zero_lt_of_lt (size_positive hy)
  let m := L * diagonalRamsey (k+1)
  have mp : (0:ℝ) < m := by unfold m; positivity
  let t := debt y / m
  have ht : 0 ≤ t := div_nonneg (debt_nonneg y) mp.le
  have pay : debt y = (m:ℝ)*t := (mul_div_cancel₀ _ mp.ne').symm
  let H := univ.filter fun x => t < y x
  let Y := univ.filter fun x => -t ≤ k*y x
  have ys : 2*k*diagonalRamsey k < Y.card := mild_many ht pay hN
  have hs : H ⊆ Y := by
    intro x hx
    have hp := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (neg_nonpos.mpr ht).trans
      (mul_nonneg (Nat.cast_nonneg _) (ht.trans hp.le))⟩
  have cap := protected_small hk hs (protected_heavy hk hy t) ys
  have eq : (diagonalRamsey (k+1) : ℝ)*t = debt y / L := by
    apply (eq_div_iff (show (L : ℝ) ≠ 0 by positivity)).mpr
    unfold m at pay
    rw [Nat.cast_mul] at pay
    linarith
  refine ⟨H, by unfold coreBound; omega, ?_⟩
  simpa only [eq] using tail_mass hy ht

omit [Fintype V] in
theorem bounded_sum (hy : Admissible G k y) (H : Finset V) :
    ∑ x ∈ H, y x ≤ (H.card : ℝ) := by
  simpa using sum_le_sum (s := H) (fun x _ => hy.1 x)

theorem robust_bound (hk : 0 < k) (hL : 0 < L) (hN : tileThreshold k L < Fintype.card V)
    (hy : Admissible G k y) :
    (∑ x, y x) + (1 - 1 / (L:ℝ))*debt y ≤ (coreBound k : ℝ) := by
  obtain ⟨H,hc,he⟩ := heavy_set hk hL hN hy
  have f : ∑ x ∈ H, y x ≤ (coreBound k : ℝ) :=
    (bounded_sum hy H).trans (by exact_mod_cast hc)
  rw [one_div, sub_mul, one_mul, mul_comm (L:ℝ)⁻¹, ← div_eq_mul_inv]
  linarith

theorem hit_debt (hy : Admissible G k y) {C : Finset V} {v : V}
    (hv : v ∈ C) (hc : G.IsNClique (k+1) C ∨ Gᶜ.IsNClique (k+1) C) :
    y v ≤ debt y := by
  classical
  have lo : ∑ x ∈ C.erase v, -y x ≤ debt y := by
    refine (sum_le_sum (s := C.erase v) (fun x _ => le_max_left (-y x) 0)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  have f := hy.2 _ hc
  rw [sum_neg_distrib] at lo
  rw [← sum_erase_add _ _ hv] at f
  linarith

theorem isolated_core (hk : 0 < k) (hL : 1 < L) (hN : tileThreshold k L < Fintype.card V)
    (hy : Admissible G k y)
    (hbig : (coreBound k : ℝ) - 1 + 1/(L : ℝ) < ∑ x, y x) :
    ∃ H : Finset V, H.card = coreBound k ∧ Protected G k H univ := by
  classical
  have hLp : 0 < L := by omega
  have lp : (1:ℝ) < L := by exact_mod_cast hL
  have hdiv : (0:ℝ) < 1 / L := by positivity
  have hs : (1:ℝ) / L < 1 := (div_lt_one (by linarith : (0:ℝ) < L)).mpr lp
  obtain ⟨H,hc,he⟩ := heavy_set hk hLp hN hy
  have bd := robust_bound hk hLp hN hy
  have d : debt y < 1 := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.le)
    linarith
  have sm : debt y / L < 1 / (L:ℝ) :=
    div_lt_div_of_pos_right d (by positivity)
  have high : (coreBound k:ℝ) - 1 + debt y < ∑ x ∈ H, y x := by linarith
  have eq : H.card = coreBound k := by
    by_contra hn
    have hcard : (H.card:ℝ) + 1 ≤ coreBound k := by
      exact_mod_cast (show H.card + 1 ≤ coreBound k by omega)
    linarith [bounded_sum hy H, debt_nonneg y]
  refine ⟨H,eq,?_⟩
  intro C _ hhit hc'
  obtain ⟨x,hx,hx'⟩ := hhit
  have card : ((H.erase x).card : ℝ) + 1 = coreBound k := by
    exact_mod_cast (card_erase_add_one hx').trans eq
  rw [← sum_erase_add _ _ hx'] at high
  linarith [bounded_sum hy (H.erase x), hit_debt hy hx hc']

end RamseyGrowth
