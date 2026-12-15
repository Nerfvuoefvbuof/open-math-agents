import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The overlap sum for two cliques

For a fixed k-clique there are C(k,j) C(n-k,k-j) second k-cliques
sharing exactly j vertices. Charge each such clique for the edges it
does not share. The two ranges j ≤ k/2 and j > k/2 give geometric tails
starting at opposite ends of the interval.
-/

namespace Erdos77Bounds

open Finset

variable {n k j : ℕ}

/-- The weight of the family of cliques sharing exactly j vertices. -/
noncomputable def overlapTerm (n k j : ℕ) : ℝ :=
  (k.choose j : ℝ) * (n-k).choose (k-j) * 2 ^ (j.choose 2) / 2 ^ (k.choose 2)

/-- Ratio for the geometric series in increasing order of j. -/
noncomputable def overlapSmallRatio (n k : ℕ) : ℝ :=
  (k : ℝ)^2 * 2 ^ (((k : ℝ) + 2) / 4) / n

/-- Ratio for the geometric series in decreasing order of j. -/
noncomputable def overlapLargeRatio (n k : ℕ) : ℝ :=
  (k : ℝ) * n / 2 ^ ((3 * (k : ℝ) - 2) / 4)

/-- Fixing one more vertex costs at most k/n of the previous choices. -/
private lemma choose_step (hjk : j < k) (hkn : k ≤ n) :
    ((n-(j+1)).choose (k-(j+1)) : ℝ) ≤ (n-j).choose (k-j) * ((k : ℝ) / n) := by
  have hpos : (j : ℝ) < n := by exact_mod_cast hjk.trans_le hkn
  have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn : 0 < (n : ℝ) := (Nat.cast_nonneg j).trans_lt hpos
  have he := Nat.choose_mul (n := n-j) (k := k-j) (s := 1) (by omega)
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.sub_sub, Nat.sub_sub] at he
  have he' : ((n-j).choose (k-j) : ℝ) * ((k : ℝ)-j) =
      ((n : ℝ)-j) * (n-(j+1)).choose (k-(j+1)) := by
    rw [← Nat.cast_sub hjk.le, ← Nat.cast_sub (hjk.le.trans hkn)]
    exact_mod_cast he
  calc
    _ = (n-j).choose (k-j) * (((k : ℝ)-j) / ((n : ℝ)-j)) := by
      rw [← mul_div_assoc, eq_div_iff (sub_pos.mpr hpos).ne', mul_comm]
      exact he'.symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (sub_pos.mpr hpos) hn]
      nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) j)]

private lemma choose_ratio (hkn : k ≤ n) (hj : 2 ≤ j) (hjk : j ≤ k) :
    ((n-j).choose (k-j) : ℝ) ≤ (n-2).choose (k-2) * ((k : ℝ) / n) ^ (j-2) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show j+1-2 = j-2+1 by omega, pow_succ, ← mul_assoc]
    exact (choose_step (by omega : j < k) hkn).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

private lemma small_exponent (hj : 2 ≤ j) (hjk : 2*j ≤ k) :
    (2 : ℝ) ^ (j.choose 2) ≤ 2 * (2 ^ (((k : ℝ)+2)/4)) ^ (j-2) := by
  calc
    _ = (2 : ℝ) ^ (j.choose 2 : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (1 + (((k : ℝ)+2)/4) * ((j-2 : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_choose_two, Nat.cast_sub hj, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (2 : ℝ)*j ≤ k := by exact_mod_cast hjk
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

private lemma large_exponent (hjk : k < 2*j) (hjk' : j ≤ k) :
    (2 : ℝ) ^ (j.choose 2) * (2 ^ ((3*(k : ℝ)-2)/4)) ^ (k-j) ≤
      2 ^ (k.choose 2) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast 2 (j.choose 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast 2 (k.choose 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hjk']
  have h1 : (j : ℝ) ≤ k := by exact_mod_cast hjk'
  have h2 : (k : ℝ) ≤ 2*j := by exact_mod_cast hjk.le
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Bound the low-overlap terms by fixing the shared vertices in sequence. -/
theorem overlap_small (hkn : k ≤ n)
    (hd : ((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2) ≤ 1)
    (hj : 3 ≤ j) (hjk : 2*j ≤ k) :
    overlapTerm n k j ≤ 2 * (k : ℝ)^2 * overlapSmallRatio n k ^ (j-2) := by
  have ha : (k.choose j : ℝ) ≤ (k : ℝ)^j := by exact_mod_cast Nat.choose_le_pow k j
  have hb : ((n-k).choose (k-j) : ℝ) ≤ ((n-j).choose (k-j) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k-j) (by omega : n-k ≤ n-j)
  have hc := hb.trans (choose_ratio hkn (by omega) (by omega))
  have he := small_exponent (by omega) hjk
  have hp : (k : ℝ)^j = (k : ℝ)^2 * (k : ℝ)^(j-2) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ j)]
  unfold overlapTerm overlapSmallRatio
  calc
    _ ≤ (k : ℝ)^j * ((n-2).choose (k-2) * ((k : ℝ)/n)^(j-2)) *
        (2 * (2 ^ (((k : ℝ)+2)/4)) ^ (j-2)) / 2 ^ (k.choose 2) := by gcongr
    _ = 2 * (k : ℝ)^2 * ((k : ℝ)^2 * 2 ^ (((k : ℝ)+2)/4) / n) ^ (j-2) *
        (((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2)) := by
      rw [hp]
      simp only [div_pow, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hd

/-- Bound the high-overlap terms by choosing the vertices outside the
intersection in each of the two cliques. -/
theorem overlap_large (hjk : k < 2*j) (hj : j < k) :
    overlapTerm n k j ≤ overlapLargeRatio n k ^ (k-j) := by
  have ha : (k.choose j : ℝ) ≤ (k : ℝ)^(k-j) := by
    rw [← Nat.choose_symm hj.le]
    exact_mod_cast Nat.choose_le_pow k (k-j)
  have hb : ((n-k).choose (k-j) : ℝ) ≤ (n : ℝ)^(k-j) := by
    exact_mod_cast (Nat.choose_le_choose (k-j) (Nat.sub_le n k)).trans
      (Nat.choose_le_pow n (k-j))
  unfold overlapTerm overlapLargeRatio
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (large_exponent hjk hj.le) (by positivity) (by positivity)

private lemma geometric_image_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (g : ℕ → ℕ) (hinj : Set.InjOn g ↑(Ico 3 k))
    (hrange : ∀ j ∈ Ico 3 k, g j ∈ Ico 1 k) :
    (∑ j ∈ Ico 3 k, r ^ (g j)) ≤ r / (1 - r) := by
  have hsub : (Ico 3 k).image g ⊆ Ico 1 k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact hrange j hj
  rw [← sum_image hinj]
  calc
    _ ≤ ∑ i ∈ Ico 1 k, r ^ i :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := k) hr hr'

/-- The full overlap sum is bounded by two geometric tails, one for
small intersections and the other for small differences. -/
theorem overlap_sum_le (hkn : k ≤ n)
    (hd : ((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2) ≤ 1)
    (hs : overlapSmallRatio n k < 1) (hl : overlapLargeRatio n k < 1) :
    (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤
      2 * (k : ℝ)^2 * (overlapSmallRatio n k / (1 - overlapSmallRatio n k)) +
        overlapLargeRatio n k / (1 - overlapLargeRatio n k) := by
  have hs0 : 0 ≤ overlapSmallRatio n k := by unfold overlapSmallRatio; positivity
  have hl0 : 0 ≤ overlapLargeRatio n k := by unfold overlapLargeRatio; positivity
  calc
    _ ≤ ∑ j ∈ Ico 3 k, (2 * (k : ℝ)^2 * overlapSmallRatio n k ^ (j-2) +
        overlapLargeRatio n k ^ (k-j)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
      rcases le_or_gt (2*j) k with h | h
      · exact le_add_of_le_of_nonneg (overlap_small hkn hd hj h) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity) (overlap_large h hj')
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply geometric_image_le hs0 hs (fun j => j-2)
        · intro i hi j hj he
          simp only [mem_coe, mem_Ico] at hi hj he
          omega
        · intro i hi
          simp only [mem_Ico] at hi ⊢
          omega
      · apply geometric_image_le hl0 hl (fun j => k-j)
        · intro i hi j hj he
          simp only [mem_coe, mem_Ico] at hi hj he
          omega
        · intro i hi
          simp only [mem_Ico] at hi ⊢
          omega

private lemma ratio_times_pow {a b c : ℝ} (h : a + 2*b ≤ 1 + c) :
    (2 : ℝ)^a * ((2 : ℝ)^b)^2 ≤ 2 * (2 : ℝ)^c := by
  rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2) b b,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 : ℝ) ^ (1+c) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

private lemma ratio_bounds (hk : 1 ≤ k)
    (hnl : (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ n)
    (hnu : (n : ℝ) ≤ 2 * k * 2 ^ ((k : ℝ)/2)) :
    overlapSmallRatio n k * ((2 : ℝ) ^ ((k : ℝ)/8))^2 ≤ 8 * (k : ℝ)^2 ∧
    overlapLargeRatio n k * ((2 : ℝ) ^ ((k : ℝ)/8))^2 ≤ 8 * (k : ℝ)^2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < (2 : ℝ) ^ ((k : ℝ)/2) := by positivity
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hnl
  have ht' : (2 : ℝ) ^ ((k : ℝ)/2) ≤ 4*n := by
    nlinarith [mul_le_mul_of_nonneg_right hk' ht.le]
  constructor
  · have h := ratio_times_pow (a := ((k : ℝ)+2)/4) (b := (k : ℝ)/8)
      (c := (k : ℝ)/2) (by linarith)
    unfold overlapSmallRatio
    rw [div_mul_eq_mul_div, div_le_iff₀ hn, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.trans (by linarith : _ ≤ 8 * (n : ℝ)))
      (sq_nonneg (k : ℝ))).trans_eq (by ring)
  · have h := ratio_times_pow (a := (k : ℝ)/2) (b := (k : ℝ)/8)
      (c := (3*(k : ℝ)-2)/4) (by linarith)
    unfold overlapLargeRatio
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ (k : ℝ) * (2 * k * 2 ^ ((k : ℝ)/2)) * ((2 : ℝ) ^ ((k : ℝ)/8))^2 := by
        gcongr
      _ = 2 * (k : ℝ)^2 * (2 ^ ((k : ℝ)/2) * ((2 : ℝ) ^ ((k : ℝ)/8))^2) := by ring
      _ ≤ 2 * (k : ℝ)^2 * (2 * 2 ^ ((3*(k : ℝ)-2)/4)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (k : ℝ)]

private lemma tail_bound {r y z : ℝ} (hy : 1 ≤ y) (hz : 48 * y^4 ≤ z)
    (hr : r * z^2 ≤ 8 * y^2) :
    r < 1 ∧ r / (1-r) * z^2 ≤ 16 * y^2 := by
  have h1 : 1 ≤ y^2 := one_le_pow₀ hy
  have h2 : y^2 ≤ y^4 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]
  have hz' : 1 ≤ z := by linarith
  have h3 : 16*y^2 ≤ z^2 := by nlinarith
  have hr' : r ≤ 1/2 := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < z^2)).mp
    linarith
  refine ⟨by linarith, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1-r)]
  nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg y)]

/-- An explicit exponential estimate, uniform in n throughout a fixed
window around k · 2^(k/2), once the degree condition holds. -/
theorem overlap_exponential (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : ((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2) ≤ 1)
    (hnl : (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ n)
    (hnu : (n : ℝ) ≤ 2 * k * 2 ^ ((k : ℝ)/2))
    (hgrowth : 48 * (k : ℝ)^4 ≤ 2 ^ ((k : ℝ)/8)) :
    (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤ 1 / (2 : ℝ) ^ ((k : ℝ)/8) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz : 0 < (2 : ℝ) ^ ((k : ℝ)/8) := by positivity
  obtain ⟨hs, hl⟩ := ratio_bounds hk hnl hnu
  obtain ⟨hs1, hs'⟩ := tail_bound hk' hgrowth hs
  obtain ⟨hl1, hl'⟩ := tail_bound hk' hgrowth hl
  apply (le_div_iff₀ hz).mpr
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [one_mul, mul_assoc, ← sq]
  apply le_trans _ hgrowth
  apply (mul_le_mul_of_nonneg_right (overlap_sum_le hkn hd hs1 hl1) (sq_nonneg _)).trans
  rw [add_mul, mul_assoc]
  apply (add_le_add (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2 * (k : ℝ)^2))
    hl').trans
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hk' (n := 2)) (sq_nonneg (k : ℝ))]

open Filter

/-- The growth assumption in `overlap_exponential` holds for all sufficiently
large k, independently of n. -/
theorem eventually_overlap_exponential :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
      ((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2) ≤ 1 →
      (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ n →
      (n : ℝ) ≤ 2 * k * 2 ^ ((k : ℝ)/2) →
      (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤ 1 / (2 : ℝ) ^ ((k : ℝ)/8) := by
  have hbase : 1 < (2 : ℝ) ^ ((1 : ℝ)/8) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 4 hbase
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1/48))] with k hk hs
  intro n hkn hd hnl hnu
  refine overlap_exponential hk hkn hd hnl hnu ?_
  change (k : ℝ)^4 / ((2 : ℝ) ^ ((1 : ℝ)/8))^k < 1/48 at hs
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (1 : ℝ)/8*k = (k : ℝ)/8 by ring, div_lt_iff₀ (by positivity)] at hs
  linarith

end Erdos77Bounds
