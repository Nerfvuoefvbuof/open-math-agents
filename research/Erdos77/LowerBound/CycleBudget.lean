import Events
import CliqueCounts
import RareBudget

/-!
# Summing the exceptional pair and cycle costs

The final step in counting a loose cycle has two prescribed variables,
so the count includes one codegree factor. The degree bound pays for
all other clique choices. For a pair the sum is exactly the weighted
overlap estimate multiplied by a common factor.
-/

namespace Erdos77Bounds

open Finset

/-- The charge for a cycle after accounting for its number of embeddings. -/
theorem cycle_numeric {m d D s : ℕ} {δ Q : ℝ} (hm : 2 ≤ m) (hs : 3 ≤ s)
    (hd : (d : ℝ) / 2^m ≤ 1) (hcode : (D : ℝ) ≤ d * δ)
    (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) :
    ((d * (m*d)^(s-2) * (m^2*D) : ℕ) : ℝ) *
        (3 * Q * (4 * (m:ℝ)^10 / 2^m)^s) ≤
      3 * δ * (4 * (m:ℝ)^11)^s * Q := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : (d : ℝ) * ((m:ℝ)*d)^(s-2) * ((m:ℝ)^2*D) ≤
      δ * ((m:ℝ)*d)^s := by
    calc
      _ ≤ (d : ℝ) * ((m:ℝ)*d)^(s-2) * ((m:ℝ)^2*(d*δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcode (pow_nonneg hm'.le _))
          (by positivity)
      _ = _ := by
        rw [show ((m:ℝ)*d)^s = ((m:ℝ)*d)^(s-2) * ((m:ℝ)*d)^2 by
          rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ s)]]
        ring
  have hstep : ((m:ℝ)*d) * (4 * (m:ℝ)^10 / 2^m) ≤ 4 * (m:ℝ)^11 := by
    calc
      _ = ((d : ℝ) / 2^m) * (4 * (m:ℝ)^11) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hd
  push_cast
  apply (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ 3 * Q * (4 * (m:ℝ)^10 / 2^m)^s)).trans
  calc
    _ = 3 * δ * (((m:ℝ)*d) * (4 * (m:ℝ)^10 / 2^m))^s * Q := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep _) (by positivity)) hQ

/-- At the target order the codegree is an exponentially small
fraction of the degree. -/
theorem cycle_codegree {n k : ℕ} (hk : 24 ≤ k) (hkn : k ≤ n)
    (hn : (k : ℝ) * 2 ^ ((k : ℝ)/2) / 4 ≤ n) :
    ((n-3).choose (k-3) : ℝ) ≤
      ((n-2).choose (k-2) : ℝ) * (1 / 2 ^ ((k:ℝ)/8)) := by
  rw [pair_codegree_eq (by omega : 3 ≤ k) hkn, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ratio_bound hk hkn hn) (by positivity)

/-- Sum the fixed-pair bound over all ordered intersecting clique pairs
whose first clique contains v. -/
theorem pair_numeric {n k : ℕ} {δ Q : ℝ} (hk : 2 ≤ k) (v : Pair n)
    (hd : ((n-2).choose (k-2) : ℝ) / 2 ^ (k.choose 2) ≤ 1)
    (hoverlap : (∑ j ∈ Ico 3 k, overlapTerm n k j) ≤ δ) (hQ : 0 ≤ Q) :
    (∑ A ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun A => v ∈ pairsIn A),
      ∑ B ∈ ((univ : Finset (Fin n)).powersetCard k).filter
        (fun B => B ≠ A ∧ 2 ≤ (pairsIn A ∩ pairsIn B).card),
          12 * (k.choose 2 : ℝ)^20 * Q *
            (2 ^ (pairsIn A ∩ pairsIn B).card / 2 ^ (2 * k.choose 2))) ≤
      12 * (k.choose 2 : ℝ)^20 * δ * Q := by
  have h0 : 0 ≤ ∑ j ∈ Ico 3 k, overlapTerm n k j := by
    apply sum_nonneg
    intro j _
    unfold overlapTerm
    positivity
  have h := (weighted_pair_overlap hk v).trans
    ((mul_le_of_le_one_left h0 hd).trans hoverlap)
  simp only [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 12 * (k.choose 2 : ℝ)^20 * Q)).trans_eq (by ring)

end Erdos77Bounds
