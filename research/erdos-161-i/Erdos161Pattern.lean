/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Exact pattern estimates at a nearly maximal pair
@Nerfvuoefvbuof with Codex

Partial result. Pattern.md gives the rest of the argument in writing.
-/
import Erdos161Sizes

open Finset Transfer161 Local161 Rows161 Match161 Twin161 Size161
open scoped Classical
namespace ExactCost161

variable {n t A s : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

/-- Expected number of omitted triples actually carrying the target color. -/
noncomputable def fits (n t : ℕ) (c : Col n) (b : Bool) (S : Edge t)
    (F : Pattern t) : ℝ :=
  let X := keep (tuples n t) c b F
  let M := S.powersetCard 3 \ F
  (↑(∑ x ∈ X, (M.filter (OK c b x)).card) : ℝ) / X.card

lemma disjoint_count (n t B R : ℕ) (c : Col n) (b : Bool) (S : Edge t)
    (F : Pattern t) :
    imbalance (tuples n t) c b B R S F + fits n t c b S F ≤ (holes S F : ℝ) := by
  let X := keep (tuples n t) c b F
  let M := S.powersetCard 3 \ F
  let P := Strong (tuples n t) c b F B R
  let J := fun x => (M.filter (P x)).card
  let K := fun x => (M.filter (OK c b x)).card
  have hk (x : Ω n t) : J x + K x ≤ M.card := by
    have hd : Disjoint (M.filter (P x)) (M.filter (OK c b x)) := by
      refine disjoint_left.mpr fun e he hf => ?_
      exact (mem_filter.mp he).2.1 (mem_filter.mp hf).2
    unfold J K
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  change (↑(∑ x ∈ X, J x) : ℝ) / X.card + (↑(∑ x ∈ X, K x) : ℝ) / X.card ≤ M.card
  by_cases h : X.card = 0
  · simp [h]
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [← add_div, div_le_iff₀ hx]
  have H : (∑ x ∈ X, J x) + (∑ x ∈ X, K x) ≤ M.card * X.card := by
    rw [← sum_add_distrib, Nat.mul_comm]
    simpa [sum_const,smul_eq_mul] using sum_le_sum (s := X) (fun x _ => hk x)
  exact_mod_cast H

/-- A single deficit bounds the information cost and all agreements on the
    omitted triples. E is an integer upper bound on information plus inactivity. -/
theorem deficit (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (p : Best (tuples n t) c b (2^s) (2^A) S F)
    (q : Best (tuples n t) c b (2^(2*s)) (2^A) S' F') :
    ∃ E : ℕ,
      2^(A*t)*(tuples n t).card ≤ 2^(E+A*S.card)*(keep (tuples n t) c b F).card ∧
      5 * Separate161.pair n t A s c b S S' F F' +
      5 * (s:ℝ) * fits n t c b S F + 3 * E ≤ 3*((A:ℝ)*t+1) := by
  have P := original.mpr p
  have Q := original.mpr q
  obtain ⟨w,hw,hx,hw'⟩ := bits ht hn P
  obtain ⟨u,hu,hy,_⟩ := bits ht hn Q
  have cp := compare_bits P hw hu.1 Q.2.1 Q.1
  rw [Nat.mul_assoc 2] at hy
  let E := A*t+1-w
  refine ⟨E,?_,?_⟩
  · calc
      _ ≤ 2^(A*t)*(2*(n-t+1)^t) := Nat.mul_le_mul_left _ (workspace ht hn)
      _ = 2^E*(2^w*(n-t+1)^t) := by
        rw [← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_add,
          show E+w = A*t+1 by unfold E; omega]
      _ ≤ _ := by rw [pow_add, mul_assoc]; exact Nat.mul_le_mul_left _ hw.1
  · have hi : 5*(s*holes S F+2*(s*holes S' F')) + 3*E ≤ 3*(A*t+1) := by
      unfold E
      omega
    have hj : 5*((s:ℝ)*holes S F+2*(s*holes S' F')) + 3*E ≤ 3*((A:ℝ)*t+1) := by
      exact_mod_cast hi
    unfold Separate161.pair
    have hb := disjoint_count n t (2^s) (2^A) c b S F
    have hc := imbalance_le (tuples n t) c b (2^(2*s)) (2^A) S' F'
    linarith only [hj, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg s),
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s)]

/-- For a prescribed crossing pattern, one slot can be copied across an
    entire list with no decrease of the number of realizations. -/
lemma copy_exact {Y : Type} [Fintype Y] {m : ℕ} (hm : 0 < m)
    (f : Fin m → Y → ℕ) :
    ∃ i : Fin m, (∑ y, ∏ j, f j y) ≤ ∑ y, (f i y)^m := by
  have hold : (∑ y, ∏ j, f j y)^m ≤ ∏ j, ∑ y, (f j y)^m := by
    have H := Erdos161Holder.finite_holder hm (fun i y => (f i y : ℝ))
      (fun i y => Nat.cast_nonneg _)
    exact_mod_cast H
  obtain ⟨i,_,hi⟩ := (univ : Finset (Fin m)).exists_max_image (fun j => ∑ y, (f j y)^m)
    ⟨⟨0,hm⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  by_contra! h
  have ht := Nat.pow_lt_pow_left h hm.ne'
  have hprod : (∏ j, ∑ y, (f j y)^m) ≤ ∏ _j : Fin m, ∑ y, (f i y)^m :=
    prod_le_prod (fun _ _ => Nat.zero_le _) hi
  exact ht.not_ge (hold.trans (by simpa using hprod))

/-- Extending a homogeneous list to k times its length gives probability
    at least the kth power of the old probability. -/
lemma lengthen {Y : Type} [Fintype Y] {m k : ℕ}
    (hk : 0 < k) (f : Y → ℕ) :
    (∑ y, (f y)^m)^k ≤ (∑ y, (f y)^(m*k)) * (Fintype.card Y)^(k-1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨j,rfl⟩
  let g := Fin.cons (fun y => (f y)^m) (fun _ : Fin j => fun _ => 1)
    (α := fun _ => Y → ℕ)
  have hold : (∑ y, ∏ i, g i y)^(j+1) ≤ ∏ i, ∑ y, (g i y)^(j+1) := by
    have H := Erdos161Holder.finite_holder hk (fun i y => (g i y : ℝ))
      (fun i y => Nat.cast_nonneg _)
    exact_mod_cast H
  rw [Fin.prod_univ_succ] at hold
  have h (y : Y) : (∏ i, g i y) = (f y)^m := by rw [Fin.prod_univ_succ]; simp [g]
  simp_rw [h] at hold
  simpa [g,prod_const,sum_const,smul_eq_mul,pow_mul] using hold

end ExactCost161

#print axioms ExactCost161.disjoint_count
#print axioms ExactCost161.deficit
#print axioms ExactCost161.copy_exact
#print axioms ExactCost161.lengthen
