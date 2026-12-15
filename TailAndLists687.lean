import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Erdős 687(i) · Random residues and short lists

Standalone finite proofs for two approaches to the covering problem.
The hypotheses of the four highlighted results are explicit.

Erdos687.Results.weighted_tail       A one-sided probability bound over a CRT period
Erdos687.Results.adaptive_cover      A finite family can depend on the outcome
Erdos687.Results.forced_lists        Discarding long lists and counting exceptions

Erdos687.Rarity.group_disagreement_bound   A competing choice forces residues absent from a group

The proof uses discrete sampling, Parseval, squarefree denominators,
incidence counts and exponential moments. No analytic large-sieve estimate
is postulated. The stronger asymptotic estimates, sharp constants, and
packing argument in the accompanying notes are separate paper arguments.

Run with lake env lean -s65536 TailAndLists687.lean
using Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The initial definitions and primorial lemma are extracted from Green 46
and Erdős 687 in google-deepmind/formal-conjectures, revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53. The imports are adapted
for standalone verification. The original license notice follows.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace Green46
def IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

end Green46
namespace Erdos687
noncomputable def Y (x : ℕ) : ℕ :=
  sSup {y : ℕ | Green46.IsCoveredByResidues x y}

theorem lt_primorial_of_isCoveredByResidues {x y : ℕ} (h : Green46.IsCoveredByResidues x y) :
    y < primorial x := by
  obtain ⟨a, ha⟩ := h
  refine lt_of_not_ge fun hy ↦ ?_
  let t := (Finset.range (x + 1)).filter Nat.Prime
  have hs : ∀ p ∈ t, (fun p : ℕ ↦ p) p ≠ 0 := fun p hp ↦ (Finset.mem_filter.1 hp).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ ↦ p) :=
    fun p hp q hq hpq ↦
      (Nat.coprime_primes (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2).2 hpq
  -- By the Chinese remainder theorem, `k ≡ a p + 1 (mod p)` for every prime `p ≤ x`.
  let k := Nat.chineseRemainderOfFinset (fun p ↦ a p + 1) (fun p ↦ p) t hs pp
  have hk : (k : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hs pp
  -- Shift `k` into `[1, primorial x]` without changing its residues.
  obtain ⟨m, hm1, hmP, hmk⟩ :
      ∃ m, 1 ≤ m ∧ m ≤ primorial x ∧ ∀ p ∈ t, m ≡ k [MOD p] := by
    by_cases h0 : (k : ℕ) = 0
    · refine ⟨primorial x, primorial_pos x, le_rfl, fun p hp ↦ ?_⟩
      have hp' := Finset.mem_filter.1 hp
      rw [h0]
      exact Nat.modEq_zero_iff_dvd.2
        (hp'.2.dvd_primorial_iff.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp'.1)))
    · exact ⟨k, Nat.one_le_iff_ne_zero.2 h0, hk.le, fun p _ ↦ Nat.ModEq.refl _⟩
  obtain ⟨p, hpx, hp, hpm⟩ := ha m (Finset.mem_Icc.2 ⟨hm1, hmP.trans hy⟩)
  have hpt : p ∈ t := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpx), hp⟩
  have h1 : a p ≡ a p + 1 [MOD p] := hpm.symm.trans ((hmk p hpt).trans (k.2 p hpt))
  have hd : p ∣ 1 := by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right (a p) 1)).1 h1
  exact hp.not_dvd_one hd

end Erdos687

namespace Erdos687.Progression
open Finset
noncomputable section

/-- The Chinese remainder theorem averages a product of independent local functions. -/
theorem crt_average (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ range (∏ p ∈ s, p), ∏ p ∈ s, g p (n % p) =
      ∏ p ∈ s, ∑ i ∈ range p, g p i := by
  rw [Finset.prod_sum]
  let M := ∏ p ∈ s, p
  refine Finset.sum_bij (fun n _ p _ => n % p) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_pi.mpr fun p hp => mem_range.mpr (Nat.mod_lt _ (hs p hp).pos)
  · intro a ha b hb he
    have ha' : a < M := mem_range.mp ha
    have hb' : b < M := mem_range.mp hb
    have aux {a b : ℕ} (hab : a ≤ b) (h : b < M)
        (heq : ∀ p ∈ s, a % p = b % p) : a = b := by
      have hd : M ∣ b-a := by
        refine prod_primes_dvd _ (fun p hp => (hs p hp).prime) ?_
        intro p hp
        exact (Nat.modEq_iff_dvd' hab).mp (heq p hp)
      by_contra hne
      have := Nat.le_of_dvd (by omega : 0 < b-a) hd
      omega
    rcases le_total a b with h|h
    · exact aux h hb' (fun p hp => congrArg (fun f : ∀ p ∈ s, ℕ => f p hp) he)
    · exact (aux h ha' (fun p hp => congrArg (fun f : ∀ p ∈ s, ℕ => f p hp) he.symm)).symm
  · intro f hf
    let a : ℕ → ℕ := fun p => if h : p ∈ s then f p h else 0
    have h0 : ∀ p ∈ s, id p ≠ 0 := fun p hp => (hs p hp).ne_zero
    have hpair : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
    let n := Nat.chineseRemainderOfFinset a id s h0 hpair
    refine ⟨n,mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod _ _ h0 hpair),?_⟩
    funext p hp
    have hm : (n : ℕ) ≡ f p hp [MOD p] := by
      simpa only [a,dif_pos hp,id_eq] using n.2 p hp
    exact Nat.mod_eq_of_modEq hm (mem_range.mp (mem_pi.mp hf p hp))
  · intro n hn
    exact (Finset.prod_attach s (fun p => g p (n % p))).symm

end
end Erdos687.Progression

/-! A lower bound for the reciprocal sum over squarefree integers. -/

namespace Erdos687.Progression

open Finset

/-- The majorant `2/m - 2/(m+1)` telescopes. -/
private theorem sum_inverse_squares (Q : ℕ) :
    (∑ m ∈ Icc 1 Q, ((m : ℝ) ^ 2)⁻¹) ≤ 2 - 2 / ((Q : ℝ) + 1) := by
  induction Q with
  | zero => norm_num
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hstep : (((Q : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / (Q + 1 : ℝ) - 2 / ((Q : ℝ) + 1 + 1) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) Q]
    linarith

/-- Every positive integer factors as a square times a squarefree integer.
Extending both factors up to `Q` can only increase the sum. -/
theorem square_sum_two (Q : ℕ) :
    Real.log Q ≤ 2 * (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (d : ℝ)⁻¹) := by
  let S := (Icc 1 Q).filter Squarefree
  let f : ℕ × ℕ → ℕ := fun z => z.1 ^ 2 * z.2
  have sub : Icc 1 Q ⊆ ((Icc 1 Q) ×ˢ S).image f := by
    intro n hn
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hn
    obtain ⟨d, m, hd, hm, hprod, hfree⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have hdQ := (Nat.le_of_dvd hn1 (show d ∣ n from ⟨m ^ 2, by rw [mul_comm, hprod]⟩)).trans hnQ
    have hmQ := (Nat.le_of_dvd hn1 (show m ∣ n from ⟨m * d, by rw [← mul_assoc, ← sq, hprod]⟩)).trans hnQ
    exact mem_image.mpr ⟨(m, d), mem_product.mpr ⟨mem_Icc.mpr ⟨hm, hmQ⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hdQ⟩, hfree⟩⟩, hprod⟩
  have hlog := log_le_harmonic_floor (Q : ℝ) (Nat.cast_nonneg _)
  simp only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] at hlog
  calc
    Real.log Q ≤ ∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹ := hlog
    _ ≤ ∑ n ∈ ((Icc 1 Q) ×ˢ S).image f, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ z ∈ (Icc 1 Q) ×ˢ S, (f z : ℝ)⁻¹ :=
      Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ m ∈ Icc 1 Q, ((m : ℝ) ^ 2)⁻¹) * ∑ d ∈ S, (d : ℝ)⁻¹ := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [f, Nat.cast_mul, Nat.cast_pow, mul_inv, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((sum_inverse_squares Q).trans (sub_le_self _ (by positivity))) (by positivity)

theorem square_sum (Q : ℕ) :
    Real.log Q ≤ 4 * (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, (d : ℝ)⁻¹) :=
  (square_sum_two Q).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end Erdos687.Progression

namespace Erdos687.Progression
open Finset
noncomputable section

def moduli (Q : ℕ) := (Icc 1 Q).filter Squarefree
def mass (Q : ℕ) : ℝ := ∑ d ∈ moduli Q, (d : ℝ)⁻¹
end
end Erdos687.Progression

/-! A finite exponential moment estimate for bounded centered variables. -/

namespace Erdos687.Rarity

open Finset Real

theorem exp_quadratic_bound (u : ℝ) :
    exp u ≤ 1 + u + u ^ 2 * exp |u| := by
  have h : exp u - 1 ≤ u * exp u := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    linarith
  calc
    _ ≤ 1 + u + u * (exp u - 1) := by linarith
    _ ≤ _ := by
      apply add_le_add_right
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left h hu
      · have hlow : u ≤ exp u - 1 := by linarith [Real.add_one_le_exp u]
        calc
          _ ≤ u * u := mul_le_mul_of_nonpos_left hlow hu
          _ ≤ _ := by
            rw [← sq]
            exact le_mul_of_one_le_right (sq_nonneg u) (Real.one_le_exp_iff.mpr (abs_nonneg u))

theorem mgf {p : ℕ} (X : ℕ → ℝ) (μ B t V : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (hV : 0 ≤ V) (hmean : ∑ i ∈ range p, (X i - μ) = 0)
    (hB : ∀ i ∈ range p, |X i - μ| ≤ B)
    (hvar : ∑ i ∈ range p, (X i - μ)^2 ≤ p * V) :
    ∑ i ∈ range p, exp (t * (X i - μ)) ≤
      (p : ℝ) * exp (t^2 * exp (t * B) * V) := by
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hp.le
  let c := t^2 * exp (t * B)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ i ∈ range p, (1 + t * (X i - μ) + (X i - μ)^2 * c) := by
      refine Finset.sum_le_sum fun i hi => (exp_quadratic_bound _).trans ?_
      have he : exp |t * (X i - μ)| ≤ exp (t * B) := by
        rw [Real.exp_le_exp, abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hB i hi) ht
      have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (t * (X i - μ)))
      unfold c
      linarith only [hh]
    _ = (p : ℝ) + (∑ i ∈ range p, (X i - μ)^2) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hmean, Finset.sum_const, Finset.card_range]
      simp
    _ ≤ (p : ℝ) + (p * V) * c :=
      add_le_add_right (mul_le_mul hvar le_rfl hc (mul_nonneg hp0 hV)) _
    _ = (p : ℝ) * (c * V + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp0

end Erdos687.Rarity

namespace Erdos687.Rarity
open Finset Real
noncomputable section

/-- The integers in one CRT period represent independent uniform residue choices. -/
def excess (P : Finset ℕ) (X : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (d : ℝ) :=
  (range (∏ p ∈ P, p)).filter (fun b => d ≤ ∑ p ∈ P, (X p (b % p) - μ p))

/-- Exponential bound for the number of choices giving high total multiplicity. -/
theorem crt_excess (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (X : ℕ → ℕ → ℝ) (μ V : ℕ → ℝ) (d B t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ p ∈ P, 0 ≤ V p)
    (hm : ∀ p ∈ P, ∑ i ∈ range p, (X p i - μ p) = 0)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, |X p i - μ p| ≤ B)
    (hvar : ∀ p ∈ P, ∑ i ∈ range p, (X p i - μ p)^2 ≤ (p:ℝ) * V p) :
    ((excess P X μ d).card:ℝ) ≤ ((∏ p ∈ P, p : ℕ):ℝ) *
      exp (t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d) := by
  let g := fun p i => exp (t * (X p i - μ p))
  let W := ∏ p ∈ P, p
  rw [exp_sub,← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ = ∑ _b ∈ excess P X μ d, exp (t*d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ excess P X μ d, ∏ p ∈ P, g p (b%p) := by
      refine sum_le_sum fun b he => ?_
      unfold g
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp he).2 ht)
    _ ≤ ∑ b ∈ range W, ∏ p ∈ P, g p (b%p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => (exp_pos _).le
    _ = ∏ p ∈ P, ∑ i ∈ range p, g p i := Progression.crt_average P hp g
    _ ≤ ∏ p ∈ P, (p:ℝ)*exp (t^2 * exp (t * B) * V p) := by
      exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        fun p h => mgf (X p) (μ p) B t (V p) (hp p h).pos ht (hv p h) (hm p h) (hb p h) (hvar p h)
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_prod]

def hits (S : Finset ℕ) (p i : ℕ) : ℝ := ((S.filter fun n => n % p = i).card:ℝ)
def untouched (S P : Finset ℕ) (b : ℕ) :=
  S.filter fun n => ∀ p ∈ P, n % p ≠ b % p

lemma hit_mean (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ i ∈ range p, (hits S p i - (S.card:ℝ)/p) = 0 := by
  have hz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsum : ∑ i ∈ range p, hits S p i = (S.card:ℝ) := by
    simp only [hits, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,Nat.cast_one]
    rw [sum_comm]
    simp [Finset.sum_ite_eq, Nat.mod_lt _ hp]
  rw [sum_sub_distrib, hsum, sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

lemma union_loss (S P : Finset ℕ) (b : ℕ) :
    (S.card : ℝ) ≤ ((untouched S P b).card : ℝ) + ∑ p ∈ P, hits S p (b%p) := by
  let F := fun p => S.filter fun n => n%p = b%p
  have hs : S ⊆ untouched S P b ∪ P.biUnion F := by
    intro n hn
    by_cases h : ∀ p ∈ P, n % p ≠ b % p
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    push Not at h
    obtain ⟨p,hp,he⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,he⟩⟩)
  have h := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (s:=P) (t:=F)) _))
  unfold hits
  exact_mod_cast h

theorem rare_cover (S P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (V : ℕ → ℝ) (R d B t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ p ∈ P, 0 ≤ V p)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card:ℝ)/p| ≤ B)
    (hvar : ∀ p ∈ P, ∑ i ∈ range p, (hits S p i - (S.card:ℝ)/p)^2 ≤ (p:ℝ) * V p)
    (hd : R + d + (∑ p ∈ P, (S.card:ℝ) / p) ≤ S.card) :
    (((range (∏ p ∈ P, p)).filter fun b => ((untouched S P b).card:ℝ) ≤ R).card:ℝ) ≤
      ((∏ p ∈ P, p : ℕ):ℝ) * exp (t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d) := by
  refine le_trans ?_ (crt_excess P hp (hits S) (fun p => (S.card:ℝ) / p) V d B t ht hv
    (fun p h => hit_mean S (hp p h).pos) hb hvar)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h₁,?_⟩
  rw [sum_sub_distrib]
  linarith only [hd,h₂,union_loss S P b]

/-- A union bound valid even if the set to be covered is chosen after the
random classes are revealed. Both the threshold and the variance data may
depend on the set. -/
theorem adaptive (F : Finset (Finset ℕ)) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (R : Finset ℕ → ℝ) (g : ℝ)
    (hdata : ∀ S ∈ F, ∃ (V : ℕ → ℝ) (d B t : ℝ), 0 ≤ t ∧
      (∀ p ∈ P, 0 ≤ V p) ∧
      (∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card:ℝ)/p| ≤ B) ∧
      (∀ p ∈ P, ∑ i ∈ range p, (hits S p i - (S.card:ℝ)/p)^2 ≤ (p:ℝ) * V p) ∧
      R S + d + (∑ p ∈ P, (S.card:ℝ) / p) ≤ S.card ∧
      t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d ≤ -g) :
    (((range (∏ p ∈ P, p)).filter fun b => ∃ S ∈ F, ((untouched S P b).card:ℝ) ≤ R S).card:ℝ)
      ≤ (F.card:ℝ) * (((∏ p ∈ P, p : ℕ):ℝ) * exp (-g)) := by
  classical
  let W := ∏ p ∈ P, p
  let bad := fun S => (range W).filter fun b => ((untouched S P b).card:ℝ) ≤ R S
  have sub : ((range W).filter fun b => ∃ S ∈ F, ((untouched S P b).card:ℝ) ≤ R S) ⊆
      F.biUnion bad := by
    intro b hb
    obtain ⟨hw,S,hs,h⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨hw,h⟩⟩
  have hc := (card_le_card sub).trans card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _S ∈ F, (W:ℝ) * exp (-g) := by
      refine sum_le_sum fun S hs => ?_
      obtain ⟨V,d,B,t,ht,hv,hb,hvar,hd,he⟩ := hdata S hs
      exact (rare_cover S P hp V (R S) d B t ht hv hb hvar hd).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (Nat.cast_nonneg _))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end
end Erdos687.Rarity

/-!
# Private positions and exceptions to a residue list

All sums here are finite. The simultaneous residue choices are represented
by one integer b, using the Chinese remainder parameterization.
-/

namespace Erdos687.Rarity

open Finset
noncomputable section

def multiplicity (P : Finset ℕ) (b n : ℕ) : ℕ :=
  (P.filter fun p => n % p = b % p).card

def privateHits (S P : Finset ℕ) (b p : ℕ) : ℝ :=
  hits (S.filter fun n => multiplicity P b n = 1) p (b % p)

def shortList (S : Finset ℕ) (T : ℝ) (p : ℕ) : Finset ℕ :=
  (range p).filter fun i => T / p ≤ hits S p i

theorem privateHits_le (S P : Finset ℕ) (b p : ℕ) :
    privateHits S P b p ≤ hits S p (b % p) := by
  unfold privateHits hits
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩

private theorem total_hits (S P : Finset ℕ) (b : ℕ) :
    (∑ p ∈ P, hits S p (b % p)) = ∑ n ∈ S, (multiplicity P b n : ℝ) := by
  simp only [hits, multiplicity, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]

private theorem untouched_count (S P : Finset ℕ) (b : ℕ) :
    ((untouched S P b).card : ℝ) = ∑ n ∈ S, if multiplicity P b n = 0 then 1 else 0 := by
  have he : untouched S P b = S.filter fun n => multiplicity P b n = 0 := by
    ext n
    simp [untouched, multiplicity, Finset.filter_eq_empty_iff]
  rw [he, Finset.card_filter, Nat.cast_sum]
  simp

private theorem total_balance (S P : Finset ℕ) (b : ℕ) :
    (∑ p ∈ P, hits S p (b % p)) + ((untouched S P b).card : ℝ) =
      (S.card : ℝ) + ∑ n ∈ S, ((multiplicity P b n - 1 : ℕ) : ℝ) := by
  have hS : (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
  rw [total_hits, untouched_count, hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases multiplicity P b n with
  | zero => simp
  | succ k => simp [add_comm]

/-- Identity (6). Every repeated incidence counts as one unit of lost capacity. -/
theorem loss_identity (S P : Finset ℕ) (b : ℕ) (H : ℕ → ℝ) :
    (∑ p ∈ P, (H p - hits S p (b % p))) +
        (∑ n ∈ S, ((multiplicity P b n - 1 : ℕ) : ℝ)) =
      (∑ p ∈ P, H p) - S.card + (untouched S P b).card := by
  rw [Finset.sum_sub_distrib]
  linarith only [total_balance S P b]

private theorem nonprivate_bound (S P : Finset ℕ) (b : ℕ) :
    (∑ p ∈ P, hits S p (b % p)) - (∑ p ∈ P, privateHits S P b p) ≤
      2 * ∑ n ∈ S, ((multiplicity P b n - 1 : ℕ) : ℝ) := by
  unfold privateHits
  rw [total_hits, total_hits, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases h : multiplicity P b n = 1
  · simp [h]
  rw [if_neg h, sub_zero]
  exact_mod_cast (show multiplicity P b n ≤ 2 * (multiplicity P b n - 1) by omega)

theorem private_loss (S P : Finset ℕ) (b : ℕ) (H : ℕ → ℝ)
    (hH : ∀ p ∈ P, hits S p (b % p) ≤ H p) :
    (∑ p ∈ P, (H p - privateHits S P b p)) ≤
      2 * ((∑ p ∈ P, H p) - S.card + (untouched S P b).card) := by
  have h := loss_identity S P b H
  rw [Finset.sum_sub_distrib] at h ⊢
  linarith only [h, nonprivate_bound S P b, Finset.sum_le_sum hH]

private theorem charge (P : Finset ℕ) (H R : ℕ → ℝ) (T g : ℝ)
    (hH : ∀ p ∈ P, R p ≤ H p) (hgap : ∀ p ∈ P, T/p + g/p ≤ H p) :
    g * (∑ p ∈ P with R p < T/p, 1 / (p : ℝ)) ≤ ∑ p ∈ P, (H p - R p) := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun p => R p < T/p) P)
    (fun p hp _ => sub_nonneg.mpr (hH p hp)))
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hp, hbad⟩ := Finset.mem_filter.mp hp
  rw [mul_one_div]
  linarith only [hgap p hp, hbad]

/-- The small private counts are charged to the total deficit, with factor two. -/
theorem private_exceptions (S P : Finset ℕ) (b : ℕ) (H : ℕ → ℝ) (T g : ℝ)
    (_hp : ∀ p ∈ P, 0 < p) (hH : ∀ p ∈ P, hits S p (b % p) ≤ H p)
    (hgap : ∀ p ∈ P, T/p + g/p ≤ H p) :
    g * (∑ p ∈ P with privateHits S P b p < T/p, 1 / (p : ℝ)) ≤
      2 * ((∑ p ∈ P, H p) - S.card + (untouched S P b).card) :=
  (charge P H (privateHits S P b) T g
    (fun p hp => (privateHits_le S P b p).trans (hH p hp)) hgap).trans
    (private_loss S P b H hH)

/-- For raw list exceptions there is no factor of two. -/
theorem list_exceptions (S P : Finset ℕ) (b : ℕ) (H : ℕ → ℝ) (T g : ℝ)
    (hp : ∀ p ∈ P, 0 < p) (hH : ∀ p ∈ P, hits S p (b % p) ≤ H p)
    (hgap : ∀ p ∈ P, T/p + g/p ≤ H p) :
    g * (∑ p ∈ P with b % p ∉ shortList S T p, 1 / (p : ℝ)) ≤
      (∑ p ∈ P, H p) - S.card + (untouched S P b).card := by
  have hfilter : (P.filter fun p => b % p ∉ shortList S T p) =
      (P.filter fun p => hits S p (b % p) < T/p) := by
    refine Finset.filter_congr fun p h => ?_
    simp [shortList, Nat.mod_lt b (hp p h)]
  rw [hfilter, ← loss_identity]
  exact (charge P H (fun p => hits S p (b % p)) T g hH hgap).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))

end
end Erdos687.Rarity

/-! Private points under one assignment and disagreements with another. -/

namespace Erdos687.Rarity

open Finset
noncomputable section

def privateSet (S P : Finset ℕ) (b p : ℕ) : Finset ℕ :=
  (S.filter fun n => multiplicity P b n = 1).filter fun n => n % p = b % p

private lemma unique_modulus {S P : Finset ℕ} {b n p q : ℕ}
    (hp : p ∈ P) (hn : n ∈ privateSet S P b p) (hq : q ∈ P)
    (he : n % q = b % q) : q = p := by
  obtain ⟨hS, hnp⟩ := mem_filter.mp hn
  have hone := (mem_filter.mp hS).2
  unfold multiplicity at hone
  obtain ⟨r, hr⟩ := card_eq_one.mp hone
  have hpr : p ∈ P.filter fun j => n % j = b % j := mem_filter.mpr ⟨hp, hnp⟩
  have hqr : q ∈ P.filter fun j => n % j = b % j := mem_filter.mpr ⟨hq, he⟩
  rw [hr, mem_singleton] at hpr hqr
  exact hqr.trans hpr.symm

/-- Private points lost to holes in the second assignment are disjoint
as the modulus of the first assignment varies. -/
theorem private_holes (S P : Finset ℕ) (b c : ℕ) :
    (∑ p ∈ P, (privateSet S P b p ∩ untouched S P c).card) ≤
      (untouched S P c).card := by
  let A := fun p => privateSet S P b p ∩ untouched S P c
  have hd : (P : Set ℕ).PairwiseDisjoint A := by
    intro p hp q hq hpq
    refine disjoint_left.mpr fun n hnp hnq => ?_
    exact hpq (unique_modulus hq (mem_inter.mp hnq).1 hp
      (mem_filter.mp (mem_inter.mp hnp).1).2)
  rw [← card_biUnion hd]
  apply card_le_card
  intro n hn
  obtain ⟨p, _, ha⟩ := mem_biUnion.mp hn
  exact (mem_inter.mp ha).2

/-- A private point hit by the second assignment has to move to another
changed modulus if the original modulus has changed. -/
theorem private_disagreement_subset (S P : Finset ℕ) (b c p : ℕ)
    (hp : p ∈ P) (hd : b % p ≠ c % p) :
    privateSet S P b p \ untouched S P c ⊆
      (P.filter fun q => q ≠ p ∧ b % q ≠ c % q).biUnion
        fun q => (privateSet S P b p).filter fun n => n % q = c % q := by
  intro n hn
  obtain ⟨ha, hc⟩ := mem_sdiff.mp hn
  have hmiss : ¬ ∀ q ∈ P, n % q ≠ c % q := fun h =>
    hc (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, h⟩)
  push Not at hmiss
  obtain ⟨q, hq, he⟩ := hmiss
  have hqp : q ≠ p := by
    rintro rfl
    exact hd ((mem_filter.mp ha).2.symm.trans he)
  have hdiff : b % q ≠ c % q := fun h =>
    hqp (unique_modulus hp ha hq (he.trans h.symm))
  exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq, hqp, hdiff⟩, mem_filter.mpr ⟨ha, he⟩⟩

theorem private_disagreement (S P : Finset ℕ) (b c p : ℕ)
    (hp : p ∈ P) (hd : b % p ≠ c % p) :
    (privateSet S P b p \ untouched S P c).card ≤
      ∑ q ∈ P with q ≠ p ∧ b % q ≠ c % q,
        ((privateSet S P b p).filter fun n => n % q = c % q).card :=
  (card_le_card (private_disagreement_subset S P b c p hp hd)).trans card_biUnion_le

/-- The disagreement inequality for a modulus with many private points
and few holes among them. -/
theorem private_disagreement_bound (S P : Finset ℕ) (b c p : ℕ)
    (hp : p ∈ P) (hd : b % p ≠ c % p) (ε H : ℝ)
    (hmany : (1 - ε) * H ≤ privateHits S P b p)
    (hfew : ((privateSet S P b p ∩ untouched S P c).card : ℝ) ≤ ε * H) :
    (1 - 2 * ε) * H ≤
      ∑ q ∈ P with q ≠ p ∧ b % q ≠ c % q, hits (privateSet S P b p) q (c % q) := by
  have hsum : ((privateSet S P b p \ untouched S P c).card : ℝ) ≤
      ∑ q ∈ P with q ≠ p ∧ b % q ≠ c % q, hits (privateSet S P b p) q (c % q) := by
    unfold hits
    exact_mod_cast private_disagreement S P b c p hp hd
  have htotal : ((privateSet S P b p \ untouched S P c).card : ℝ) +
      ((privateSet S P b p ∩ untouched S P c).card : ℝ) = privateHits S P b p := by
    change _ = ((privateSet S P b p).card : ℝ)
    rw [← Nat.cast_add, card_sdiff_add_card_inter]
  linarith only [hmany, hfew, hsum, htotal]

end
end Erdos687.Rarity


namespace Erdos687.Rarity
open Finset
noncomputable section

/-- If a whole group shares a class, a rival using another class there
must cover the common private positions by classes absent from the group.
The right side counts incidences on one member's private set. -/
theorem group_disagreement_bound (S P G : Finset ℕ) (a c p : ℕ)
    (hp : p ∈ P) (ha : a ∈ G)
    (hsame : ∀ b ∈ G, b % p = a % p) (hd : a % p ≠ c % p)
    (ε H : ℝ) (hcap : hits S p (a % p) ≤ H)
    (hmany : ∀ b ∈ G, (1 - ε)*H ≤ privateHits S P b p)
    (hfew : ((privateSet S P a p ∩ untouched S P c).card : ℝ) ≤ ε*H) :
    (1 - ((G.card:ℝ)+1)*ε)*H ≤
      ∑ q ∈ P with q ≠ p ∧ ∀ b ∈ G, b % q ≠ c % q,
        hits (privateSet S P a p) q (c % q) := by
  let T := S.filter fun n => n % p = a % p
  let D := fun b => T \ privateSet S P b p
  let R := P.filter fun q => q ≠ p ∧ ∀ b ∈ G, b % q ≠ c % q
  let I := fun q => (privateSet S P a p).filter fun n => n % q = c % q
  let U := privateSet S P a p ∩ untouched S P c
  have hsub (b : ℕ) (hb : b ∈ G) : privateSet S P b p ⊆ T := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2.trans (hsame b hb)⟩
  have hcov : T ⊆ (G.biUnion D ∪ U) ∪ R.biUnion I := by
    intro n hn
    by_cases hx : n ∈ G.biUnion D
    · exact mem_union_left _ (mem_union_left _ hx)
    have hall (b : ℕ) (hb : b ∈ G) : n ∈ privateSet S P b p := by
      by_contra h
      exact hx (mem_biUnion.mpr ⟨b,hb,mem_sdiff.mpr ⟨hn,h⟩⟩)
    by_cases hu : n ∈ untouched S P c
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hall a ha, hu⟩))
    have hmiss : ¬ ∀ q ∈ P, n % q ≠ c % q := fun h =>
      hu (mem_filter.mpr ⟨(mem_filter.mp hn).1,h⟩)
    push Not at hmiss
    obtain ⟨q,hq,he⟩ := hmiss
    have hqp : q ≠ p := by
      rintro rfl
      exact hd ((mem_filter.mp hn).2.symm.trans he)
    have hr : q ∈ R := mem_filter.mpr ⟨hq,hqp, fun b hb h =>
      hqp (unique_modulus hp (hall b hb) hq (he.trans h.symm))⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hr,mem_filter.mpr ⟨hall a ha,he⟩⟩)
  have hc : T.card ≤ (∑ b ∈ G, (D b).card) + U.card + ∑ q ∈ R, (I q).card := by
    exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)) card_biUnion_le))
  have hc' : (T.card:ℝ) ≤ (∑ b ∈ G, ((D b).card:ℝ)) + (U.card:ℝ) +
      ∑ q ∈ R, ((I q).card:ℝ) := by exact_mod_cast hc
  have hd' : ∑ b ∈ G, ((D b).card:ℝ) ≤ (G.card:ℝ)*((T.card:ℝ)-(1-ε)*H) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun b hb => ?_
    have he : ((D b).card:ℝ) + privateHits S P b p = (T.card:ℝ) := by
      change _ + ((privateSet S P b p).card:ℝ) = _
      rw [← Nat.cast_add, card_sdiff_add_card_eq_card (hsub b hb)]
    linarith only [he, hmany b hb]
  have h1 : 0 ≤ (G.card:ℝ)-1 := by
    have h : 1 ≤ G.card := Finset.card_pos.mpr ⟨a,ha⟩
    exact sub_nonneg.mpr (by exact_mod_cast h)
  change (T.card:ℝ) ≤ H at hcap
  change (U.card:ℝ) ≤ ε*H at hfew
  change _ ≤ ∑ q ∈ R, ((I q).card:ℝ)
  linarith only [hc', hd', hfew, mul_nonneg h1 (sub_nonneg.mpr hcap)]

end
end Erdos687.Rarity

/-!
# Two consequences of a common bound on residue discrepancies

The variance of the hit count for a uniformly chosen class is the
discrepancy energy divided by the square of the modulus. A second use of
the same energy is to bound how many classes can have high hit counts.
-/

namespace Erdos687.Rarity

open Finset Real
noncomputable section

def varianceEnergy (S : Finset ℕ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ i ∈ range p, (hits S p i - (S.card : ℝ) / p)^2

theorem energy_nonneg (S : Finset ℕ) (p : ℕ) : 0 ≤ varianceEnergy S p := by
  unfold varianceEnergy
  positivity

theorem total_variance_bound (S P : Finset ℕ) (Q : ℕ) (hQ : 0 < Q)
    (hmin : ∀ p ∈ P, Q ≤ p) (E : ℝ) (hres : ∑ p ∈ P, varianceEnergy S p ≤ E) :
    (∑ p ∈ P, varianceEnergy S p / (p : ℝ)^2) ≤ E / (Q : ℝ)^2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right hres (sq_nonneg (Q : ℝ)))
  rw [div_eq_mul_inv (∑ p ∈ P, varianceEnergy S p), Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (energy_nonneg S p) (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hmin p hp)) _)

/-- Bound the proportion of nearly complete covers using one total energy estimate. -/
theorem rare_cover_energy (S P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (Q : ℕ) (hQ : 0 < Q) (hmin : ∀ p ∈ P, Q ≤ p)
    (E R d B t : ℝ) (ht : 0 ≤ t)
    (hres : ∑ p ∈ P, varianceEnergy S p ≤ E)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card : ℝ)/p| ≤ B)
    (hd : R + d + (∑ p ∈ P, (S.card : ℝ) / p) ≤ S.card) :
    (((range (∏ p ∈ P, p)).filter fun b => ((untouched S P b).card : ℝ) ≤ R).card : ℝ) ≤
      ((∏ p ∈ P, p : ℕ) : ℝ) * exp (t^2 * exp (t*B) * (E / (Q : ℝ)^2) - t*d) := by
  let V := fun p : ℕ => varianceEnergy S p / (p : ℝ)^2
  have hv : ∀ p ∈ P, 0 ≤ V p := fun p _ => div_nonneg (energy_nonneg S p) (sq_nonneg _)
  have hvar (p : ℕ) (h : p ∈ P) :
      ∑ i ∈ range p, (hits S p i - (S.card : ℝ)/p)^2 ≤ (p : ℝ) * V p := by
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hp p h).pos
    unfold V varianceEnergy
    apply le_of_eq
    generalize (∑ i ∈ range p, (hits S p i - (S.card : ℝ) / p)^2) = Z
    field_simp
  refine (rare_cover S P hp V R d B t ht hv hb hvar hd).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  have hbnd : (∑ p ∈ P, V p) ≤ E / (Q : ℝ)^2 :=
    total_variance_bound S P Q hQ hmin E hres
  linarith only [mul_le_mul_of_nonneg_left hbnd
    (show 0 ≤ t^2 * exp (t*B) by positivity)]

/-- Each class on the list contributes at least (T − |S|)² / p. -/
theorem one_list_energy (S : Finset ℕ) (p : ℕ) (hp : 0 < p)
    (T : ℝ) (hT : (S.card : ℝ) < T) :
    (T - S.card)^2 * (((shortList S T p).card : ℝ)/p) ≤ varianceEnergy S p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let D := fun i => (hits S p i - (S.card : ℝ) / p)^2
  have hs : (∑ _i ∈ shortList S T p, ((T - S.card) / p)^2) ≤ ∑ i ∈ range p, D i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show shortList S T p ⊆ range p from filter_subset _ _)
      (fun i _ _ => sq_nonneg _))
    refine sum_le_sum fun i hi => ?_
    have hit : T / p ≤ hits S p i := (mem_filter.mp hi).2
    have hle : (T - S.card) / p ≤ hits S p i - (S.card : ℝ) / p := by
      rw [sub_div]
      linarith only [hit]
    exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hT.le) hp'.le) hle _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hp'.le)
  rw [Finset.sum_const, nsmul_eq_mul]
  apply le_of_eq
  field_simp

theorem weighted_list_energy (S P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (T E : ℝ) (hT : (S.card : ℝ) < T)
    (hres : ∑ p ∈ P, w p * varianceEnergy S p ≤ E) :
    (T - S.card)^2 * (∑ p ∈ P, w p * (((shortList S T p).card : ℝ)/p)) ≤ E := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun p h => ?_) hres
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_list_energy S p (hp p h) T hT) (hw p h)

theorem list_energy (S P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
    (T E : ℝ) (hT : (S.card : ℝ) < T)
    (hres : ∑ p ∈ P, varianceEnergy S p ≤ E) :
    (T - S.card)^2 * (∑ p ∈ P, ((shortList S T p).card : ℝ)/p) ≤ E := by
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun p h => one_list_energy S p (hp p h) T hT) hres

end
end Erdos687.Rarity

/-! Discarding long lists and allowing a family of possible survivor sets. -/

namespace Erdos687.Rarity

open Finset Real

theorem discarded_lists (S P : Finset ℕ) (w : ℕ → ℝ) (T E W : ℝ) (B : ℕ)
    (hp : ∀ p ∈ P, 0 < p) (hT : (S.card : ℝ) < T) (hW : 0 < W) (hB : 0 < B)
    (hw : ∀ p ∈ P, W ≤ w p)
    (hres : ∑ p ∈ P, w p * varianceEnergy S p ≤ E) :
    (∑ p ∈ P with B < (shortList S T p).card, 1 / (p : ℝ)) ≤
      E / ((T - S.card)^2 * (W * B)) := by
  have hpos : 0 < T - S.card := sub_pos.mpr hT
  have hnon : ∀ p ∈ P, 0 ≤ w p := fun p h => hW.le.trans (hw p h)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc]
  refine le_trans ?_ (weighted_list_energy S P hp w hnon T E hT hres)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun p => B < (shortList S T p).card) P)
    (fun p h _ => mul_nonneg (hnon p h) (by positivity)))
  refine Finset.sum_le_sum fun p h => ?_
  obtain ⟨hpP, hc⟩ := mem_filter.mp h
  rw [mul_one_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (hw p hpP) (Nat.cast_le.mpr hc.le) (Nat.cast_nonneg _) (hnon p hpP)

/-- Every exception either uses a list longer than B or misses its list.
The two costs have independent inputs, the weighted discrepancy bound and
the slack in the sum of the pointwise capacities. -/
theorem trimmed_list (S P : Finset ℕ) (b : ℕ) (H w : ℕ → ℝ)
    (T E g W : ℝ) (B : ℕ) (hp : ∀ p ∈ P, 0 < p)
    (hT : (S.card : ℝ) < T) (hg : 0 < g) (hW : 0 < W) (hB : 0 < B)
    (hw : ∀ p ∈ P, W ≤ w p)
    (hres : ∑ p ∈ P, w p * varianceEnergy S p ≤ E)
    (hH : ∀ p ∈ P, hits S p (b % p) ≤ H p)
    (hgap : ∀ p ∈ P, T/p + g/p ≤ H p) :
    (∑ p ∈ P with B < (shortList S T p).card ∨ b % p ∉ shortList S T p,
      1 / (p : ℝ)) ≤
        E / ((T - S.card)^2 * (W * B)) +
        ((∑ p ∈ P, H p) - S.card + (untouched S P b).card) / g := by
  let D := P.filter fun p => B < (shortList S T p).card
  let U := P.filter fun p => b % p ∉ shortList S T p
  have hd : (∑ p ∈ D, 1 / (p : ℝ)) ≤ E / ((T - S.card)^2 * (W * B)) :=
    discarded_lists S P w T E W B hp hT hW hB hw hres
  have hu : (∑ p ∈ U, 1 / (p : ℝ)) ≤
      ((∑ p ∈ P, H p) - S.card + (untouched S P b).card) / g := by
    rw [le_div_iff₀ hg, mul_comm]
    exact list_exceptions S P b H T g hp hH hgap
  have he : (P.filter fun p => B < (shortList S T p).card ∨ b % p ∉ shortList S T p)
      = D ∪ U := by unfold D U; rw [Finset.filter_union_right]
  rw [he]
  refine le_trans ?_ (add_le_add hd hu)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- Each possible initial survivor set may have its own total energy bound,
deviation level and exponential moment parameters. -/
theorem adaptive_energy (F : Finset (Finset ℕ)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (Q : ℕ) (hQ : 0 < Q) (hmin : ∀ p ∈ P, Q ≤ p)
    (R : Finset ℕ → ℝ) (g : ℝ)
    (hdata : ∀ S ∈ F, ∃ E d B t : ℝ, 0 ≤ t ∧
      (∑ p ∈ P, varianceEnergy S p) ≤ E ∧
      (∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card : ℝ) / p| ≤ B) ∧
      R S + d + (∑ p ∈ P, (S.card : ℝ) / p) ≤ S.card ∧
      t^2 * exp (t*B) * (E / (Q : ℝ)^2) - t*d ≤ -g) :
    (((range (∏ p ∈ P, p)).filter fun b => ∃ S ∈ F,
      ((untouched S P b).card : ℝ) ≤ R S).card : ℝ) ≤
      (F.card : ℝ) * (((∏ p ∈ P, p : ℕ) : ℝ) * exp (-g)) := by
  apply adaptive F P hp R g
  intro S hS
  obtain ⟨E, d, B, t, ht, hres, hb, hd, he⟩ := hdata S hS
  let V := fun p : ℕ => varianceEnergy S p / (p : ℝ)^2
  refine ⟨V, d, B, t, ht, fun p _ => div_nonneg (energy_nonneg S p) (sq_nonneg _),
    hb, ?_, hd, ?_⟩
  · intro p h
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hp p h).pos
    unfold V varianceEnergy
    apply le_of_eq
    generalize (∑ i ∈ range p, (hits S p i - (S.card : ℝ) / p)^2) = Z
    field_simp
  · have hv : (∑ p ∈ P, V p) ≤ E / (Q : ℝ)^2 :=
      total_variance_bound S P Q hQ hmin E hres
    linarith only [he, mul_le_mul_of_nonneg_left hv
      (show 0 ≤ t^2 * exp (t*B) by positivity)]

end Erdos687.Rarity

namespace Erdos687.Spectral

/-- A trigonometric polynomial with frequencies in a finite set of natural numbers. -/
noncomputable def F (S : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * m * θ)

end Erdos687.Spectral

/-! Discrete Parseval and the variance of residue counts. -/

namespace Erdos687.Spectral

open Finset
open scoped ComplexConjugate

noncomputable section

private def root (K : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / K)

private lemma root_primitive {K : ℕ} (hK : 0 < K) :
    IsPrimitiveRoot (root K) K := Complex.isPrimitiveRoot_exp K hK.ne'

private lemma F_grid (S : Finset ℕ) (c : ℕ → ℂ) (a K : ℕ) :
    F S c ((a : ℝ) / K) = ∑ m ∈ S, c m * (root K ^ m) ^ a := by
  unfold F root
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  congr 2
  ring

private lemma orthogonality {K m n : ℕ} (hK : 0 < K) (hm : m < K) (hn : n < K) :
    (∑ a ∈ range K, (root K ^ m * conj (root K ^ n)) ^ a) =
      if n = m then (K : ℂ) else 0 := by
  have hz := root_primitive hK
  have hnorm : ‖root K ^ n‖ = 1 := by rw [norm_pow, hz.norm'_eq_one hK.ne', one_pow]
  by_cases he : n = m
  · rw [if_pos he, ← he, Complex.mul_conj', hnorm]
    simp
  rw [if_neg he]
  let w := root K ^ m * conj (root K ^ n)
  have hw : w ^ K = 1 := by
    unfold w
    rw [mul_pow, ← map_pow, pow_right_comm (root K) n K, pow_right_comm (root K) m K,
      hz.pow_eq_one, one_pow, one_pow, map_one, one_mul]
  have hw' : w ≠ 1 := by
    intro h
    have hsame : root K ^ m = root K ^ n := by
      unfold w at h
      rw [← Complex.inv_eq_conj hnorm, ← div_eq_mul_inv] at h
      exact (div_eq_one_iff_eq (by exact pow_ne_zero _ (Complex.exp_ne_zero _))).mp h
    rw [(hz.isOfFinOrder hK.ne').pow_inj_mod, ← hz.eq_orderOf,
        Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hsame
    exact he hsame.symm
  exact (mul_eq_zero.mp ((geom_sum_mul w K).trans (sub_eq_zero.mpr hw))).resolve_right
    (sub_ne_zero.mpr hw')

private lemma weighted_orthogonal (c : ℕ → ℂ) {K m n : ℕ}
    (hK : 0 < K) (hm : m < K) (hn : n < K) :
    (∑ a ∈ range K, (c m * (root K ^ m) ^ a) * conj (c n * (root K ^ n) ^ a)) =
      if n = m then K * (c m * conj (c m)) else 0 := by
  calc
    _ = (c m * conj (c n)) * ∑ a ∈ range K, (root K ^ m * conj (root K ^ n)) ^ a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, map_pow, mul_pow]
      ring
    _ = _ := by
      rw [orthogonality hK hm hn]
      split
      · subst n
        rw [mul_comm]
      · rw [mul_zero]

/-- Parseval on a uniform grid. The frequencies are distinct modulo the grid size. -/
theorem parseval (S : Finset ℕ) (c : ℕ → ℂ) {K : ℕ} (hK : 0 < K)
    (hs : S ⊆ range K) :
    (∑ a ∈ range K, ‖F S c ((a : ℝ) / K)‖ ^ 2) =
      (K : ℝ) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, F_grid]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmlt := Finset.mem_range.mp (hs hm)
  calc
    _ = ∑ n ∈ S, if n = m then K * (c m * conj (c m)) else 0 :=
      Finset.sum_congr rfl fun n hn =>
        weighted_orthogonal c hK hmlt (Finset.mem_range.mp (hs hn))
    _ = _ := by simp [hm]

private lemma F_counts (S : Finset ℕ) {p : ℕ} (hp : 0 < p) (a : ℕ) :
    F (range p) (fun i => (Rarity.hits S p i : ℂ)) ((a : ℝ) / p) =
      F S (fun _ => 1) ((a : ℝ) / p) := by
  rw [F_grid, F_grid]
  simp only [one_mul]
  have hmap : ∀ m ∈ S, m % p ∈ range p := fun m _ => mem_range.mpr (Nat.mod_lt m hp)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % p) hmap
    (fun m => (root p ^ m) ^ a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rarity.hits, Complex.ofReal_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hres : root p ^ (m % p) = root p ^ m := by
    simpa only [← (root_primitive hp).eq_orderOf] using pow_mod_orderOf (root p) m
  rw [← (mem_filter.mp hm).2, hres]

private lemma hits_variance (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) * (∑ r ∈ range p, (Rarity.hits S p r - (S.card : ℝ) / p) ^ 2) =
      (p : ℝ) * (∑ r ∈ range p, (Rarity.hits S p r) ^ 2) - (S.card : ℝ) ^ 2 := by
  have hm := Rarity.hit_mean S hp
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_eq_zero] at hm
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hm]
  field_simp
  ring

/-- Removing the zero frequency from Parseval leaves exactly the scaled
variance of the occupation counts of the residue classes. -/
theorem variance (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) * (∑ r ∈ range p, (Rarity.hits S p r - (S.card : ℝ) / p) ^ 2) =
      ∑ a ∈ Ico 1 p, ‖F S (fun _ => 1) ((a : ℝ) / p)‖ ^ 2 := by
  have h := parseval (range p) (fun i => (Rarity.hits S p i : ℂ)) hp (by exact subset_rfl)
  have hr (i : ℕ) : ‖(Rarity.hits S p i : ℂ)‖ ^ 2 = Rarity.hits S p i ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [F_counts S hp, hr] at h
  rw [Finset.sum_range_eq_add_Ico _ hp] at h
  have hz : ‖F S (fun _ => 1) ((0 : ℕ) / (p : ℝ))‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    simp [F]
  rw [hz] at h
  rw [hits_variance S hp]
  linarith

end
end Erdos687.Spectral

/-! A common integer grid for the nonzero fractions with distinct prime denominators. -/

namespace Erdos687.Spectral

open Finset

def pairs (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  P.biUnion fun p => (Ico 1 p).image fun a => (p, a)

theorem mem_pairs {P : Finset ℕ} {i : ℕ × ℕ} :
    i ∈ pairs P ↔ i.1 ∈ P ∧ 1 ≤ i.2 ∧ i.2 < i.1 := by
  rcases i with ⟨p,a⟩
  simp [pairs]

theorem sum_pairs (P : Finset ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ i ∈ pairs P, f i = ∑ p ∈ P, ∑ a ∈ Finset.Ico 1 p, f (p,a) := by
  unfold pairs
  rw [Finset.sum_biUnion]
  · refine sum_congr rfl fun p _ => Finset.sum_image ?_
    exact fun a _ b _ he => congrArg Prod.snd he
  · intro p _ q _ hne
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨a, _, h₁⟩ := mem_image.mp hi
    obtain ⟨b, _, h₂⟩ := mem_image.mp hj
    exact hne (congrArg Prod.fst (h₁.trans h₂.symm))

private theorem distinct_cross {i j : ℕ × ℕ}
    (hi : i.1.Prime) (hj : j.1.Prime) (ha : 1 ≤ i.2) (hlt : i.2 < i.1)
    (hne : i ≠ j) : i.2 * j.1 ≠ j.2 * i.1 := by
  intro he
  have hd : i.1 ∣ i.2 * j.1 := he.symm ▸ dvd_mul_left _ _
  have hnot : ¬ i.1 ∣ i.2 := fun h => hlt.not_ge (Nat.le_of_dvd ha h)
  have he₁ := (Nat.prime_dvd_prime_iff_eq hi hj).mp ((hi.dvd_mul.mp hd).resolve_left hnot)
  rw [← he₁] at he
  exact hne (Prod.ext he₁ (Nat.mul_right_cancel hi.pos he))

/-- Scale a strict cross-product inequality by the common denominator. -/
private theorem scaled_gap {p q a b c d H R : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ha : c * p = a * (H * R)) (hb : d * q = b * (H * R)) (hpq : p * q ≤ R)
    (hlt : a * q < b * p) : c + H ≤ d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  calc
    (c + H) * (p * q) = (c * p) * q + H * (p * q) := by ring
    _ ≤ (a * (H * R)) * q + H * R :=
      Nat.add_le_add (by rw [ha]) (Nat.mul_le_mul_left H hpq)
    _ = (a * q + 1) * (H * R) := by ring
    _ ≤ (b * p) * (H * R) := Nat.mul_le_mul_right _ hlt
    _ = d * (p * q) := by rw [show d * (p * q) = (d * q) * p by ring, hb]; ring

theorem prime_grid (P : Finset ℕ) {M R : ℕ} (hR : M^2 ≤ R) (hpos : 0 < R)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ M) :
    ∃ (H : ℕ) (k : ℕ × ℕ → ℕ), 0 < H ∧
      (∀ i ∈ pairs P, (k i : ℝ) / ((H*R : ℕ) : ℝ) = (i.2 : ℝ) / i.1) ∧
      (∀ i ∈ pairs P, k i + H ≤ H*R) ∧
      (∀ i ∈ pairs P, ∀ j ∈ pairs P, i ≠ j → k i + H ≤ k j ∨ k j + H ≤ k i) := by
  let H := M.factorial
  let k := fun i : ℕ × ℕ => i.2 * ((H * R) / i.1)
  have hH : 0 < H := Nat.factorial_pos _
  have he (i : ℕ × ℕ) (hi : i ∈ pairs P) : k i * i.1 = i.2 * (H * R) := by
    obtain ⟨hprime, hle⟩ := hp i.1 (mem_pairs.mp hi).1
    have hd : i.1 ∣ H * R := dvd_mul_of_dvd_left (Nat.dvd_factorial hprime.pos hle) _
    unfold k
    rw [Nat.mul_assoc, Nat.div_mul_cancel hd]
  refine ⟨H, k, hH, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 := (hp i.1 (mem_pairs.mp hi).1).1.pos
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast he i hi
  · intro i hi
    obtain ⟨hiP, _, hlt⟩ := mem_pairs.mp hi
    obtain ⟨hprime, hle⟩ := hp i.1 hiP
    have hbound : i.1 * 1 ≤ R := by rw [Nat.mul_one]; exact hle.trans (by nlinarith)
    exact scaled_gap (q := 1) (b := 1) hprime.pos (by decide)
      (he i hi) (by simp) hbound (by simpa)
  · intro i hi j hj hne
    obtain ⟨hiP, ha, hlt⟩ := mem_pairs.mp hi
    obtain ⟨hpi, hiM⟩ := hp i.1 hiP
    obtain ⟨hpj, hjM⟩ := hp j.1 (mem_pairs.mp hj).1
    have hbound : i.1 * j.1 ≤ R := (Nat.mul_le_mul hiM hjM).trans (by rwa [← sq])
    rcases lt_or_gt_of_ne (distinct_cross hpi hpj ha hlt hne) with hij | hji
    · exact Or.inl (scaled_gap hpi.pos hpj.pos (he i hi) (he j hj) hbound hij)
    · exact Or.inr (scaled_gap hpj.pos hpi.pos (he j hj) (he i hi)
        (by rwa [Nat.mul_comm]) hji)

end Erdos687.Spectral

namespace Erdos687.Spectral
open Finset Real
noncomputable section

/-- A sample is controlled by the mean square and the mean square of the
discrete derivative over the block to its right. -/
lemma sample_one (f : ℕ → ℂ) (k H : ℕ) :
    (H:ℝ) * ‖f k‖^2 ≤
      ∑ j ∈ range H, (2 * ‖f (k+j)‖^2 +
        2 * (H:ℝ)^2 * ‖f (k+j+1) - f (k+j)‖^2) := by
  let D := fun i => ‖f (k+i+1) - f (k+i)‖
  have point (j : ℕ) (hj : j ∈ range H) :
      ‖f k‖^2 ≤ 2 * ‖f (k+j)‖^2 + 2 * (H:ℝ) * ∑ i ∈ range H, D i ^ 2 := by
    have htri : ‖f k‖ ≤ ‖f (k+j)‖ + ∑ i ∈ range H, D i := by
      have htel : ∑ i ∈ range j, (f (k+i+1) - f (k+i)) = f (k+j) - f k := by
        simpa only [Nat.add_zero,Nat.add_assoc] using sum_range_sub (fun n => f (k+n)) j
      have hdiff : ‖f (k+j) - f k‖ ≤ ∑ i ∈ range H, D i := by
        rw [← htel]
        exact (norm_sum_le ..).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (mem_range.mp hj).le) (fun _ _ _ => norm_nonneg _))
      linarith [abs_le.mp (abs_norm_sub_norm_le (f (k+j)) (f k)) |>.1]
    have hsq : (∑ i ∈ range H, D i)^2 ≤ (H:ℝ) * ∑ i ∈ range H, D i ^ 2 := by
      simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s:=range H) (f:=D)
    have hu := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hu,hsq,sq_nonneg (‖f (k+j)‖ - ∑ i ∈ range H, D i)]
  have h := sum_le_sum point
  simp only [sum_add_distrib, sum_const, card_range,nsmul_eq_mul] at h
  rw [sum_add_distrib, ← Finset.mul_sum (s:=range H) (a:=2 * (H:ℝ)^2)]
  unfold D at h
  linarith only [h]

lemma sample_many {ι : Type*} (s : Finset ι) (k : ι → ℕ) (K H : ℕ)
    (hstop : ∀ i ∈ s, k i + H ≤ K)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → k i + H ≤ k j ∨ k j + H ≤ k i)
    (f : ℕ → ℂ) :
    (H:ℝ) * ∑ i ∈ s, ‖f (k i)‖^2 ≤
      2 * (∑ j ∈ range K, ‖f j‖^2) +
      2 * (H:ℝ)^2 * ∑ j ∈ range K, ‖f (j+1) - f j‖^2 := by
  classical
  let b (j : ℕ) := 2 * ‖f j‖^2 + 2 * (H:ℝ)^2 * ‖f (j+1) - f j‖^2
  let r := fun ij : ι × ℕ => k ij.1 + ij.2
  have inj : Set.InjOn r (↑(s ×ˢ range H) : Set (ι × ℕ)) := by
    rintro ⟨i,a⟩ ha ⟨j,c⟩ hc he
    have ⟨hi,ha'⟩ := mem_product.mp ha
    have ⟨hj,hc'⟩ := mem_product.mp hc
    have haH : a < H := mem_range.mp ha'
    have hcH : c < H := mem_range.mp hc'
    change k i + a = k j + c at he
    have hij : i = j := by by_contra hn; rcases hsep i hi j hj hn with h|h <;> omega
    subst j
    exact Prod.ext rfl (Nat.add_left_cancel he)
  have sub : (s ×ˢ range H).image r ⊆ range K := by
    intro n hn
    obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,ha⟩ := mem_product.mp h
    exact mem_range.mpr (lt_of_lt_of_le (Nat.add_lt_add_left (mem_range.mp ha) _) (hstop i hi))
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ range H, b (k i+j) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => sample_one f (k i) H
    _ = ∑ j ∈ (s ×ˢ range H).image r, b j := by
      rw [Finset.sum_image inj,Finset.sum_product]
    _ ≤ ∑ j ∈ range K, b j := sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => by unfold b; positivity)
    _ = _ := by simp only [b, sum_add_distrib,Finset.mul_sum]

end
end Erdos687.Spectral

namespace Erdos687.Spectral
open Finset Real
noncomputable section

def diffCoeff (c : ℕ → ℂ) (K m : ℕ) :=
  c m * (Complex.exp (Complex.I * ((2 * π * m / K : ℝ) : ℂ)) - 1)

lemma diff_grid (S : Finset ℕ) (c : ℕ → ℂ) (K j : ℕ) :
    F S c (((j+1:ℕ):ℝ) / K) - F S c ((j:ℝ) / K) =
      F S (diffCoeff c K) ((j:ℝ) / K) := by
  unfold F
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold diffCoeff
  push_cast
  rw [show 2 * (π:ℂ) * Complex.I * m * (((j:ℂ)+1) / K) =
      Complex.I * (2 * (π:ℂ) * m / K) + 2 * (π:ℂ) * Complex.I * m * ((j:ℂ) / K)
    by ring, Complex.exp_add]
  ring

lemma diff_norm (c : ℕ → ℂ) {H R m : ℕ} (hH : 0 < H) (hR : 0 < R) (hm : m < R) :
    (H:ℝ) * ‖diffCoeff c (H*R) m‖ ≤ 2 * π * ‖c m‖ := by
  have a : 0 < (H:ℝ) := by exact_mod_cast hH
  have b : 0 < (R:ℝ) := by exact_mod_cast hR
  rw [diffCoeff,norm_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:= 2 * π * m / ((H * R : ℕ):ℝ))
  rw [Real.norm_of_nonneg (by positivity)] at h
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _)) a.le) ?_
  rw [Nat.cast_mul]
  have he : (H:ℝ) * (‖c m‖ * (2 * π * m / (H * (R:ℝ)))) =
      2 * π * ‖c m‖ * ((m:ℝ)/R) := by field_simp
  rw [he]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one b).mpr (by exact_mod_cast hm.le))

/-- A large sieve estimate obtained by sampling at separated points of a grid.
The factor 2 + 8π² suffices for the applications here. -/
theorem separated_grid {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    {H R : ℕ} (hH : 0 < H) (hR : 0 < R)
    (hstop : ∀ i ∈ s, k i + H ≤ H*R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → k i + H ≤ k j ∨ k j + H ≤ k i)
    (S : Finset ℕ) (hs : S ⊆ range R) (c : ℕ → ℂ) :
    (∑ i ∈ s, ‖F S c ((k i:ℝ)/((H*R:ℕ):ℝ))‖^2) ≤
      (2 + 8*π^2) * R * ∑ m ∈ S, ‖c m‖^2 := by
  have hk : 0 < H*R := Nat.mul_pos hH hR
  have hs' : S ⊆ range (H*R) := hs.trans (range_mono (Nat.le_mul_of_pos_left _ hH))
  have h := sample_many s k (H*R) H hstop hsep (fun j => F S c ((j:ℝ)/((H*R:ℕ):ℝ)))
  simp only [diff_grid] at h
  rw [parseval S c hk hs',parseval S (diffCoeff c (H*R)) hk hs',Nat.cast_mul] at h
  have he : (H:ℝ)^2 * ∑ m ∈ S, ‖diffCoeff c (H*R) m‖^2 ≤
      (2*π)^2 * ∑ m ∈ S, ‖c m‖^2 := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun m hm => ?_
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity)
      (diff_norm c hH hR (mem_range.mp (hs hm))) 2
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by exact_mod_cast hH)
  simp only [Nat.cast_mul]
  refine h.trans ?_
  have hp : 0 ≤ 2 * (H:ℝ) * R := by positivity
  linarith only [mul_le_mul_of_nonneg_left he hp]

end
end Erdos687.Spectral



namespace Erdos687.Spectral
open Real Finset
noncomputable section

/-- The additive large sieve specialized to all nonzero fractions with selected
prime denominators. -/
theorem prime_sieve (S P : Finset ℕ) {M N : ℕ} (hn : 0 < N) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ M) (c : ℕ → ℂ) :
    (∑ p ∈ P, ∑ a ∈ Ico 1 p, ‖F S c ((a:ℝ)/p)‖^2) ≤
      (2+8*Real.pi^2) * ((N+M^2:ℕ):ℝ) * ∑ m ∈ S, ‖c m‖^2 := by
  let R := N+M^2
  have hR : 0 < R := by unfold R; omega
  have hs' : S ⊆ range R := hs.trans (range_mono (Nat.le_add_right ..))
  obtain ⟨H,k,hH,he,hst,hsep⟩ := prime_grid P (M:=M) (R:=R) (Nat.le_add_left ..) hR hp
  refine le_trans ?_ (separated_grid (pairs P) k hH hR hst hsep S hs' c)
  rw [← sum_pairs P (fun i => ‖F S c ((i.2:ℝ)/i.1)‖^2)]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [he i hi])

theorem residue_bound (S P : Finset ℕ) {M N : ℕ} (hn : 0 < N) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ M) :
    (∑ p ∈ P, (p:ℝ) * ∑ i ∈ range p, (Rarity.hits S p i - (S.card:ℝ)/p)^2) ≤
      (2+8*Real.pi^2) * ((N+M^2:ℕ):ℝ) * S.card := by
  have h := prime_sieve S P hn hs hp (fun _ => 1)
  simp only [norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact le_trans (le_of_eq (sum_congr rfl fun p h' => variance S (hp p h').1.pos)) h

end
end Erdos687.Spectral

/-! Additive large sieve in terms of weighted counts in residue classes. -/

namespace Erdos687.Spectral

open Finset

private lemma reduce_frequency {p : ℕ} (hp : 0 < p) (m a : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (m % p : ℕ) * (((a : ℝ) / p : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * m * (((a : ℝ) / p : ℝ) : ℂ)) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / p)
  have hprim : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p hp.ne'
  have he (n : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * n * (((a : ℝ) / p : ℝ) : ℂ)) = (z ^ n) ^ a := by
    unfold z
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    congr 1
    ring
  have hres : z ^ (m % p) = z ^ m := by
    simpa only [← hprim.eq_orderOf] using pow_mod_orderOf z m
  rw [he, he, hres]

private lemma F_fibers (S : Finset ℕ) {p : ℕ} (hp : 0 < p) (g : ℕ → ℝ) (a : ℕ) :
    F (range p) (fun i => ((∑ m ∈ S with m % p = i, g m : ℝ) : ℂ)) ((a : ℝ) / p) =
      F S (fun m => (g m : ℂ)) ((a : ℝ) / p) := by
  have hmap : ∀ m ∈ S, m % p ∈ range p := fun m _ => mem_range.mpr (Nat.mod_lt m hp)
  unfold F
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % p) hmap
    (fun m => (g m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * m * (((a : ℝ) / p : ℝ) : ℂ)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← (mem_filter.mp hm).2, reduce_frequency hp m a]

/-- For arbitrary signed real weights the nonzero Fourier modes give
the variance of the total weight in each residue class. -/
theorem weighted_variance (S : Finset ℕ) {p : ℕ} (hp : 0 < p) (g : ℕ → ℝ) :
    (p : ℝ) * (∑ r ∈ range p,
      ((∑ m ∈ S with m % p = r, g m) - (∑ m ∈ S, g m) / p) ^ 2) =
      ∑ a ∈ Ico 1 p, ‖F S (fun m => (g m : ℂ)) ((a : ℝ) / p)‖ ^ 2 := by
  let h := fun r : ℕ => ∑ m ∈ S with m % p = r, g m
  have hm : ∑ r ∈ range p, h r = ∑ m ∈ S, g m :=
    Finset.sum_fiberwise_of_maps_to (g := fun m => m % p)
      (fun m _ => mem_range.mpr (Nat.mod_lt m hp)) g
  have hv : (p : ℝ) * (∑ r ∈ range p, (h r - (∑ m ∈ S, g m) / p) ^ 2) =
      (p : ℝ) * (∑ r ∈ range p, h r ^ 2) - (∑ m ∈ S, g m) ^ 2 := by
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hm]
    field_simp
    ring
  have hpv := parseval (range p) (fun i => (h i : ℂ)) hp (by exact subset_rfl)
  have hr (u : ℝ) : ‖(u : ℂ)‖ ^ 2 = u ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf (a : ℕ) : F (range p) (fun i => (h i : ℂ)) ((a : ℝ) / p) =
      F S (fun m => (g m : ℂ)) ((a : ℝ) / p) := F_fibers S hp g a
  simp only [hf, hr] at hpv
  rw [Finset.sum_range_eq_add_Ico _ hp] at hpv
  have hz : ‖F S (fun m => (g m : ℂ)) ((0 : ℕ) / (p : ℝ))‖ ^ 2 = (∑ m ∈ S, g m) ^ 2 := by
    simpa only [F, Nat.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, Complex.ofReal_sum] using hr (∑ m ∈ S, g m)
  rw [hz] at hpv
  exact hv.trans (by rw [← hpv, add_sub_cancel_left])

/-- The large sieve bounds the sum over prime moduli of the scaled variances. -/
theorem weighted_residue_bound (S P : Finset ℕ) {M N : ℕ} (hn : 0 < N) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ M) (g : ℕ → ℝ) :
    (∑ p ∈ P, (p : ℝ) * ∑ r ∈ range p,
      ((∑ m ∈ S with m % p = r, g m) - (∑ m ∈ S, g m) / p) ^ 2) ≤
      (2 + 8 * Real.pi ^ 2) * ((N + M ^ 2 : ℕ) : ℝ) * ∑ m ∈ S, (g m) ^ 2 := by
  have h := prime_sieve S P hn hs hp (fun m => (g m : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact le_trans (le_of_eq (sum_congr rfl fun p h' => weighted_variance S (hp p h').1.pos g)) h

end Erdos687.Spectral

namespace Erdos687.Spectral

open Finset

def unitsBelow (p : ℕ) := (range p).filter fun b => b.Coprime p

def reduced (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  P.biUnion fun p => (unitsBelow p).image fun a => (p, a)

theorem mem_reduced {P : Finset ℕ} {i : ℕ × ℕ} :
    i ∈ reduced P ↔ i.1 ∈ P ∧ i.2.Coprime i.1 ∧ i.2 < i.1 := by
  rcases i with ⟨p,a⟩
  simp [reduced,unitsBelow,and_comm]

theorem sum_reduced (P : Finset ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ i ∈ reduced P, f i = ∑ p ∈ P, ∑ a ∈ unitsBelow p, f (p,a) := by
  unfold reduced
  rw [Finset.sum_biUnion]
  · refine sum_congr rfl fun p _ => Finset.sum_image ?_
    exact fun a _ b _ he => congrArg Prod.snd he
  · intro p _ q _ hne
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨a, _, h₁⟩ := mem_image.mp hi
    obtain ⟨b, _, h₂⟩ := mem_image.mp hj
    exact hne (congrArg Prod.fst (h₁.trans h₂.symm))


private theorem reduced_distinct {i j : ℕ × ℕ}
    (hi : 0 < i.1) (ha : i.2.Coprime i.1) (hb : j.2.Coprime j.1)
    (hne : i ≠ j) : i.2 * j.1 ≠ j.2 * i.1 := by
  intro he
  have hd : i.1 ∣ i.2 * j.1 := he.symm ▸ dvd_mul_left _ _
  have hd' : j.1 ∣ j.2 * i.1 := he ▸ dvd_mul_left _ _
  have he₁ := Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left hd)
    (hb.symm.dvd_of_dvd_mul_left hd')
  rw [← he₁] at he
  exact hne (Prod.ext he₁ (Nat.mul_right_cancel hi he))

/-- Scale a strict cross-product inequality by the common denominator. -/
private theorem scaled_gap_reduced {p q a b c d H R : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ha : c * p = a * (H * R)) (hb : d * q = b * (H * R)) (hpq : p * q ≤ R)
    (hlt : a * q < b * p) : c + H ≤ d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  calc
    (c + H) * (p * q) = (c * p) * q + H * (p * q) := by ring
    _ ≤ (a * (H * R)) * q + H * R :=
      Nat.add_le_add (by rw [ha]) (Nat.mul_le_mul_left H hpq)
    _ = (a * q + 1) * (H * R) := by ring
    _ ≤ (b * p) * (H * R) := Nat.mul_le_mul_right _ hlt
    _ = d * (p * q) := by rw [show d * (p * q) = (d * q) * p by ring, hb]; ring

theorem reduced_grid (P : Finset ℕ) {M R : ℕ} (hR : M^2 ≤ R) (hpos : 0 < R)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ M) :
    ∃ (H : ℕ) (k : ℕ × ℕ → ℕ), 0 < H ∧
      (∀ i ∈ reduced P, (k i : ℝ) / ((H*R : ℕ) : ℝ) = (i.2 : ℝ) / i.1) ∧
      (∀ i ∈ reduced P, k i + H ≤ H*R) ∧
      (∀ i ∈ reduced P, ∀ j ∈ reduced P, i ≠ j → k i + H ≤ k j ∨ k j + H ≤ k i) := by
  let H := M.factorial
  let k := fun i : ℕ × ℕ => i.2 * ((H * R) / i.1)
  have hH : 0 < H := Nat.factorial_pos _
  have he (i : ℕ × ℕ) (hi : i ∈ reduced P) : k i * i.1 = i.2 * (H * R) := by
    obtain ⟨hprime, hle⟩ := hp i.1 (mem_reduced.mp hi).1
    have hd : i.1 ∣ H * R := dvd_mul_of_dvd_left (Nat.dvd_factorial hprime hle) _
    unfold k
    rw [Nat.mul_assoc, Nat.div_mul_cancel hd]
  refine ⟨H, k, hH, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 := (hp i.1 (mem_reduced.mp hi).1).1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast he i hi
  · intro i hi
    obtain ⟨hiP, _, hlt⟩ := mem_reduced.mp hi
    obtain ⟨hprime, hle⟩ := hp i.1 hiP
    have hbound : i.1 * 1 ≤ R := by rw [Nat.mul_one]; exact hle.trans (by nlinarith)
    exact scaled_gap_reduced (q := 1) (b := 1) hprime (by decide)
      (he i hi) (by simp) hbound (by simpa)
  · intro i hi j hj hne
    obtain ⟨hiP, ha, hlt⟩ := mem_reduced.mp hi
    obtain ⟨hpi, hiM⟩ := hp i.1 hiP
    obtain ⟨hpj, hjM⟩ := hp j.1 (mem_reduced.mp hj).1
    have hbound : i.1 * j.1 ≤ R := (Nat.mul_le_mul hiM hjM).trans (by rwa [← sq])
    rcases lt_or_gt_of_ne (reduced_distinct hpi ha (mem_reduced.mp hj).2.1 hne) with hij | hji
    · exact Or.inl (scaled_gap_reduced hpi hpj (he i hi) (he j hj) hbound hij)
    · exact Or.inr (scaled_gap_reduced hpj hpi (he j hj) (he i hi)
        (by rwa [Nat.mul_comm]) hji)



open Real
theorem reduced_sieve (S P : Finset ℕ) {M N : ℕ} (hn : 0 < N) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ M) (c : ℕ → ℂ) :
    (∑ p ∈ P, ∑ a ∈ unitsBelow p, ‖F S c ((a:ℝ)/p)‖^2) ≤
      (2+8*Real.pi^2) * ((N+M^2:ℕ):ℝ) * ∑ m ∈ S, ‖c m‖^2 := by
  let R := N+M^2
  have hR : 0 < R := by unfold R; omega
  have hs' : S ⊆ range R := hs.trans (range_mono (Nat.le_add_right ..))
  obtain ⟨H,k,hH,he,hst,hsep⟩ := reduced_grid P (M:=M) (R:=R) (Nat.le_add_left ..) hR hp
  refine le_trans ?_ (separated_grid (reduced P) k hH hR hst hsep S hs' c)
  rw [← sum_reduced P (fun i => ‖F S c ((i.2:ℝ)/i.1)‖^2)]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [he i hi])


end Erdos687.Spectral

namespace Erdos687.Spectral
open Finset Real
noncomputable section

/-- Squared exponential sum for the indicator of S. -/
def powerAt (S : Finset ℕ) (θ : ℝ) : ℝ := ‖F S (fun _ => 1) θ‖^2

lemma plus_nat (S : Finset ℕ) (θ : ℝ) (t : ℕ) :
    powerAt S (θ + t) = powerAt S θ := by
  have he : F S (fun _ => 1) (θ+t) = F S (fun _ => 1) θ := by
    unfold F
    apply sum_congr rfl
    intro m _
    rw [Complex.ofReal_add, Complex.ofReal_natCast, mul_add, Complex.exp_add]
    rw [show 2 * (π:ℂ) * Complex.I * (m:ℂ) * t = ((m*t:ℕ):ℂ) * (2 * π * Complex.I)
      by push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [powerAt,he]
  rfl

lemma shifted_power (S : Finset ℕ) {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (a b : ℕ) :
    powerAt S ((a:ℝ) / p + (b:ℝ) / d) =
    powerAt S ((((a*d+b*p) % (p*d):ℕ):ℝ) / ((p*d:ℕ):ℝ)) := by
  let c := a*d+b*p
  have hpd : (0:ℝ) < ↑(p*d:ℕ) := by positivity
  have he : (a:ℝ) / p + (b:ℝ) / d =
      ((c % (p*d):ℕ):ℝ) / ((p*d:ℕ):ℝ) + ((c/(p*d):ℕ):ℝ) := by
    calc
      _ = (c:ℝ) / ((p*d:ℕ):ℝ) := by unfold c; push_cast; field_simp
      _ = _ := by
        have hv : ((c % (p*d):ℕ):ℝ) + ↑(p*d:ℕ) * ↑(c/(p*d):ℕ) = c := by
          exact_mod_cast Nat.mod_add_div c (p*d)
        apply (div_eq_iff hpd.ne').mpr
        rw [add_mul, div_mul_cancel₀ _ hpd.ne']
        linarith only [hv]
  rw [he,plus_nat]

lemma packed (S : Finset ℕ) {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : d < p) :
    (∑ a ∈ Ico 1 p, ∑ b ∈ unitsBelow d, powerAt S ((a:ℝ)/p + (b:ℝ)/d)) ≤
      ∑ r ∈ unitsBelow (p*d), powerAt S ((r:ℝ)/((p*d:ℕ):ℝ)) := by
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hd h))
  let A := (Ico 1 p) ×ˢ unitsBelow d
  let enc := fun v : ℕ × ℕ => (v.1*d+v.2*p) % (p*d)
  have sub : A.image enc ⊆ unitsBelow (p*d) := by
    intro r hr
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := mem_Ico.mp ha
    have hc : p.Coprime a := hp.coprime_iff_not_dvd.mpr
      (fun h => ha'.2.not_ge (Nat.le_of_dvd ha'.1 h))
    have hb' : b.Coprime d := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hd)),?_⟩
    change ((a*d+b*p) % (p*d)).Coprime (p*d)
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    change (p*d).Coprime (a*d+b*p)
    rw [Nat.coprime_mul_iff_left,Nat.coprime_add_mul_right_right,
      Nat.coprime_add_iff_right (dvd_mul_left d a)]
    exact ⟨hc.mul_right hcop,hb'.symm.mul_right hcop.symm⟩
  have hinj : Set.InjOn enc (↑A : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hi ⟨u,v⟩ hj heq
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    obtain ⟨hu,hv⟩ := mem_product.mp hj
    have he : a*d + b*p ≡ u*d + v*p [MOD p*d] := heq
    have ht : a*d ≡ u*d [MOD p] := by
      have he' := he.of_dvd (dvd_mul_right p d)
      exact ((Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl (a*d))).trans he').trans
        (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl (u*d))).symm
    have ht' : b*p ≡ v*p [MOD d] := by
      have he' := he.of_dvd (dvd_mul_left d p)
      exact ((Nat.modEq_mul_modulus_add_iff.mpr (Nat.ModEq.refl (b*p))).trans he').trans
        (Nat.modEq_mul_modulus_add_iff.mpr (Nat.ModEq.refl (v*p))).symm
    exact Prod.ext ((Nat.ModEq.cancel_right_of_coprime hcop ht).eq_of_lt_of_lt
      (mem_Ico.mp ha).2 (mem_Ico.mp hu).2)
      ((Nat.ModEq.cancel_right_of_coprime hcop.symm ht').eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hb).1) (mem_range.mp (mem_filter.mp hv).1))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image hinj]
  unfold A
  rw [Finset.sum_product]
  exact le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => shifted_power S hp.pos hd a b)

end
end Erdos687.Spectral

/-! Amplifying a Fourier coefficient by squarefree denominators. -/

namespace Erdos687.Spectral

open Finset ArithmeticFunction
open scoped ComplexConjugate

noncomputable section

private lemma coprime_weight {d : ℕ} (hd : d ≠ 0) (b : ℕ) :
    (∑ e ∈ d.divisors with e ∣ b, (moebius e : ℂ)) =
      if b.Coprime d then (1 : ℂ) else 0 := by
  have hs : d.divisors.filter (fun e => e ∣ b) = (b.gcd d).divisors := by
    ext e
    have hg := (Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hd)).ne'
    simp only [mem_filter, Nat.mem_divisors, hd, hg, ne_eq, not_false_eq_true, and_true]
    exact ⟨fun h => Nat.dvd_gcd h.2 h.1,
      fun h => ⟨h.trans (Nat.gcd_dvd_right b d), h.trans (Nat.gcd_dvd_left b d)⟩⟩
  rw [hs]
  have hi : (∑ e ∈ (b.gcd d).divisors, moebius e) =
      if b.Coprime d then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast hi

private lemma multiples_sum (z : ℂ) {e : ℕ} (he : 0 < e) (k : ℕ) :
    (∑ b ∈ range (e * k) with e ∣ b, z ^ b) = ∑ i ∈ range k, (z ^ e) ^ i := by
  symm
  refine Finset.sum_bij (fun i _ => e * i) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left
      (mem_range.mp hi) he), dvd_mul_right e i⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left he hij
  · intro b hb
    obtain ⟨hbk, i, rfl⟩ := mem_filter.mp hb
    exact ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hbk)), rfl⟩
  · intro i _
    exact (pow_mul z e i).symm

/-- Möbius inversion removes the non-unit frequencies. Each proper
divisor contributes a full geometric sum with nontrivial ratio. -/
private lemma ramanujan {d : ℕ} (hd : d ≠ 0) (z : ℂ) (hz : z ^ d = 1)
    (hproper : ∀ e, e ∣ d → e ≠ d → z ^ e ≠ 1) :
    (∑ b ∈ range d with b.Coprime d, z ^ b) = (moebius d : ℂ) := by
  have factor (b : ℕ) : (if b.Coprime d then z ^ b else 0) =
      ∑ e ∈ d.divisors, if e ∣ b then (moebius e : ℂ) * z ^ b else 0 := by
    rw [← sum_filter, ← Finset.sum_mul, coprime_weight hd]
    split <;> simp
  rw [sum_filter]
  simp_rw [factor]
  rw [sum_comm, Finset.sum_eq_single_of_mem d (Nat.mem_divisors_self d hd)]
  · rw [← sum_filter, ← Finset.mul_sum]
    have hsum := multiples_sum z (Nat.pos_of_ne_zero hd) 1
    rw [Nat.mul_one, sum_range_one, pow_zero] at hsum
    rw [hsum, mul_one]
  · intro e he hne
    rw [← sum_filter, ← Finset.mul_sum]
    have hep := Nat.pos_of_mem_divisors he
    have hneq := hproper e (Nat.dvd_of_mem_divisors he) hne
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors he
    have hzk : (z ^ e) ^ k = 1 := by rw [← pow_mul, ← hk, hz]
    have hzero := (mul_eq_zero.mp ((geom_sum_mul (z ^ e) k).trans
      (sub_eq_zero.mpr hzk))).resolve_right (sub_ne_zero.mpr hneq)
    rw [hk, multiples_sum z hep k, hzero, mul_zero]

private lemma miss_lift (S : Finset ℕ) {d : ℕ}
    (hmiss : ∀ q ∈ d.primeFactors, ∃ r : ℕ, ∀ m ∈ S, m % q ≠ r % q) :
    ∃ R : ℕ, ∀ m ∈ S, ∀ q ∈ d.primeFactors, ¬ m ≡ R [MOD q] := by
  choose! r hr using hmiss
  have hpos : ∀ q ∈ d.primeFactors, (fun q : ℕ => q) q ≠ 0 :=
    fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hp : Set.Pairwise (d.primeFactors : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun q hq r' hr' hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr')).mpr hne
  let R := Nat.chineseRemainderOfFinset r (fun q => q) d.primeFactors hpos hp
  refine ⟨R.val, fun m hm q hq h => ?_⟩
  exact hr q hq m hm (h.trans (R.property q hq))

private lemma phase_sum {d m R : ℕ} (hd : d ≠ 0) {z : ℂ} (hz : IsPrimitiveRoot z d)
    (hmiss : ∀ q ∈ d.primeFactors, ¬ m ≡ R [MOD q]) :
    (∑ b ∈ range d with b.Coprime d, (z ^ m * conj (z ^ R)) ^ b) =
      (moebius d : ℂ) := by
  apply ramanujan hd
  · rw [mul_pow, ← map_pow, pow_right_comm z R d, pow_right_comm z m d,
      hz.pow_eq_one, one_pow, one_pow, map_one, one_mul]
  intro e he hne h
  have he0 : e ≠ 0 := by rintro rfl; exact hd (zero_dvd_iff.mp he)
  have hnorm : ‖(z ^ R) ^ e‖ = 1 := by
    rw [norm_pow, norm_pow, hz.norm'_eq_one hd, one_pow, one_pow]
  rw [mul_pow, ← map_pow, ← Complex.inv_eq_conj hnorm, ← div_eq_mul_inv] at h
  have hEq := (div_eq_one_iff_eq (show (z ^ R) ^ e ≠ 0 from
    norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero))).mp h
  rw [← pow_mul, ← pow_mul, (hz.isOfFinOrder hd).pow_eq_pow_iff_modEq, ← hz.eq_orderOf] at hEq
  obtain ⟨k, hk⟩ := he
  have hk1 : k ≠ 1 := fun hk1 => hne (by simpa [hk1] using hk.symm)
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqd : q ∣ d := hk.symm ▸ dvd_mul_of_dvd_right hqk e
  rw [hk, mul_comm e k] at hEq
  exact hmiss q (hq.mem_primeFactors hqd hd)
    (Nat.ModEq.of_dvd hqk (Nat.ModEq.mul_right_cancel' he0 hEq))

private lemma phase_identity (S : Finset ℕ) {d R : ℕ} (hd : d ≠ 0) (θ : ℝ)
    (z : ℂ) (hz : z = Complex.exp (2 * Real.pi * Complex.I / d))
    (hmiss : ∀ m ∈ S, ∀ q ∈ d.primeFactors, ¬ m ≡ R [MOD q]) :
    (∑ b ∈ range d with b.Coprime d,
      (conj (z ^ R)) ^ b * F S (fun _ => 1) (θ + (b : ℝ) / d)) =
      (moebius d : ℂ) * F S (fun _ => 1) θ := by
  have hprim : IsPrimitiveRoot z d := hz.symm ▸ Complex.isPrimitiveRoot_exp d hd
  unfold F
  simp only [one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← phase_sum hd hprim (hmiss m hm), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_pow]
  have hphase : Complex.exp (2 * Real.pi * Complex.I * m * (((b : ℝ) / d : ℝ) : ℂ)) =
      (z ^ m) ^ b := by
    rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    congr 1
    ring
  rw [hphase]
  ring

/-- If every prime divisor of a squarefree modulus has a missing residue
on the support, the reduced frequencies amplify any Fourier coefficient. -/
theorem amplify (S : Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hmiss : ∀ q ∈ d.primeFactors, ∃ r : ℕ, ∀ m ∈ S, m % q ≠ r % q) (θ : ℝ) :
    ‖F S (fun _ => 1) θ‖ ^ 2 / (d : ℝ) ≤
      ∑ b ∈ (range d).filter (fun b => b.Coprime d),
        ‖F S (fun _ => 1) (θ + (b : ℝ) / d)‖ ^ 2 := by
  obtain ⟨R, hR⟩ := miss_lift S hmiss
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  let T := (range d).filter (fun b => b.Coprime d)
  let G := fun b : ℕ => F S (fun _ => 1) (θ + (b : ℝ) / d)
  have hz : ‖z‖ = 1 := (Complex.isPrimitiveRoot_exp d hd.ne_zero).norm'_eq_one hd.ne_zero
  have hμ : ‖(moebius d : ℂ)‖ = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hd, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  have hnorm : ‖F S (fun _ => 1) θ‖ ≤ ∑ b ∈ T, ‖G b‖ := by
    calc
      _ = ‖(moebius d : ℂ) * F S (fun _ => 1) θ‖ := by rw [norm_mul, hμ, one_mul]
      _ = ‖∑ b ∈ T, (conj (z ^ R)) ^ b * G b‖ := by
        rw [phase_identity S hd.ne_zero θ z rfl hR]
      _ ≤ ∑ b ∈ T, ‖(conj (z ^ R)) ^ b * G b‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, norm_pow, Complex.norm_conj, hz, one_pow, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun b => ‖G b‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : T.card ≤ d := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  apply (div_le_iff₀' (show 0 < (d : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero)).mpr
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hcs.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)))

end
end Erdos687.Spectral

namespace Erdos687.Spectral
open Finset Real Rarity
noncomputable section

def blockEnergy (S : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ a ∈ unitsBelow q, powerAt S ((a:ℝ)/q)

lemma amplified_term (S : Finset ℕ) {d p : ℕ} (hp : p.Prime)
    (hd : Squarefree d) (hlt : d < p)
    (hmiss : ∀ q ∈ d.primeFactors, ∃ r : ℕ, ∀ m ∈ S, m % q ≠ r % q) :
    (d:ℝ)⁻¹ * varianceEnergy S p ≤ blockEnergy S (p*d) := by
  unfold varianceEnergy
  rw [variance S hp.pos, Finset.mul_sum]
  refine le_trans ?_ (packed S hp (Nat.pos_of_ne_zero hd.ne_zero) hlt)
  refine sum_le_sum fun a _ => ?_
  rw [← div_eq_inv_mul]
  exact amplify S hd hmiss _

/-- Different large primes label disjoint families of reduced denominators. -/
lemma no_collision {p q d e w : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpw : w ≤ p) (he : 0 < e) (hel : e < w) (h : p*d = q*e) :
    p = q ∧ d = e := by
  have hd : p ∣ q*e := h ▸ dvd_mul_right _ _
  have hn : ¬p ∣ e := fun h' => (hel.trans_le hpw).not_ge (Nat.le_of_dvd he h')
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd).resolve_right hn)
  subst q
  exact ⟨rfl,Nat.mul_left_cancel hp.pos h⟩

/-- A log-weighted large sieve for the residue counts of an already sifted set.
The weight is the squarefree reciprocal sum through M/p. -/
theorem amplified_energy (S P : Finset ℕ) {N M w : ℕ} (hn : 0 < N)
    (hs : S ⊆ range N) (hw : M < w*w) (hp : ∀ p ∈ P, p.Prime ∧ w ≤ p)
    (hmiss : ∀ q < w, Nat.Prime q → ∃ r : ℕ, ∀ m ∈ S, m % q ≠ r % q) :
    (∑ p ∈ P, Progression.mass (M/p) * varianceEnergy S p) ≤
      (2+8*π^2) * ((N+M^2:ℕ):ℝ) * S.card := by
  let D := fun p => Progression.moduli (M/p)
  let I := P.sigma (fun p => D p)
  let den : (Σ _ : ℕ, ℕ) → ℕ := fun v => v.1 * v.2
  have hd (p : ℕ) (h : p ∈ P) (d : ℕ) (hd : d ∈ D p) :
      1 ≤ d ∧ d < w ∧ p*d ≤ M ∧ Squarefree d := by
    obtain ⟨hi,hf⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    have hh : p*d ≤ M := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (hp p h).1.pos).mp h₂
    have hl : d < w := by
      by_contra! hn
      exact hw.not_ge ((Nat.mul_le_mul (hp p h).2 hn).trans hh)
    exact ⟨h₁,hl,hh,hf⟩
  have inj : Set.InjOn den (↑I : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p,d⟩ hi ⟨q,e⟩ hj heq
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hi
    obtain ⟨h₃,h₄⟩ := mem_sigma.mp hj
    have h₅ := hd q h₃ e h₄
    obtain ⟨rfl,rfl⟩ := no_collision (hp p h₁).1 (hp q h₃).1 (hp p h₁).2 h₅.1 h₅.2.1 heq
    rfl
  have hmod : ∀ d ∈ I.image den, 0 < d ∧ d ≤ M := by
    intro n hn
    obtain ⟨⟨p,d⟩,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hi
    have h := hd p h₁ d h₂
    exact ⟨Nat.mul_pos (hp p h₁).1.pos h.1, h.2.2.1⟩
  calc
    _ ≤ ∑ p ∈ P, ∑ d ∈ D p, blockEnergy S (p*d) := by
      refine sum_le_sum fun p h => ?_
      rw [Progression.mass, Finset.sum_mul]
      refine sum_le_sum fun d h' => ?_
      obtain ⟨hpos,hlt,_,hf⟩ := hd p h d h'
      refine amplified_term S (hp p h).1 hf (hlt.trans_le (hp p h).2) ?_
      intro q hq
      exact hmiss q ((Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hq)).trans_lt hlt)
        (Nat.prime_of_mem_primeFactors hq)
    _ = ∑ n ∈ I.image den, blockEnergy S n := by
      rw [Finset.sum_image inj]
      unfold I
      rw [Finset.sum_sigma]
    _ ≤ _ := by
      have h := reduced_sieve S (I.image den) hn hs hmod (fun _ => 1)
      simp only [norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
      exact h

end
end Erdos687.Spectral

namespace Erdos687.Results
open Finset Real Rarity Spectral
noncomputable section

/-- Tail choices whose mean hit count falls short of what is needed for
coverage are exponentially rare under the displayed finite inequalities.
There is no variance or large-sieve hypothesis in this statement. -/
theorem adaptive_cover {N M Q : ℕ} (hn : 0 < N) (hq : 0 < Q)
    (F : Finset (Finset ℕ)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Q ≤ p ∧ p ≤ M)
    (R : Finset ℕ → ℝ) (g : ℝ)
    (hdata : ∀ S ∈ F, S ⊆ range N ∧ ∃ d B t : ℝ, 0 ≤ t ∧
      (∀ p ∈ P, ∀ i ∈ range p, |hits S p i - (S.card:ℝ) / p| ≤ B) ∧
      R S + d + (∑ p ∈ P, (S.card:ℝ)/p) ≤ S.card ∧
      t^2 * exp (t*B) * ((2+8*π^2) * ((N+M^2:ℕ):ℝ) * S.card / (Q : ℝ)^2) - t*d ≤ -g) :
    (((range (∏ p ∈ P, p)).filter fun b => ∃ S ∈ F,
      ((untouched S P b).card : ℝ) ≤ R S).card : ℝ) ≤
      (F.card : ℝ) * (((∏ p ∈ P, p : ℕ) : ℝ) * exp (-g)) := by
  refine adaptive_energy F P (fun p h => (hp p h).1) Q hq (fun p h => (hp p h).2.1) R g ?_
  intro S h
  obtain ⟨hS,d,B,t,ht,hb,hd,he⟩ := hdata S h
  exact ⟨_,d,B,t,ht,residue_bound S P (M:=M) hn hS
    (fun p h' => ⟨(hp p h').1,(hp p h').2.2⟩),hb,hd,he⟩

/-- Take P in the band [w,M] with M < w². S must miss a class at each
prime below w. The large sieve and squarefree amplifier bound the weighted
cost of removing long lists, and the incidence deficit pays for missing lists. -/
theorem forced_lists {N M w Q : ℕ} (hn : 0 < N) (hw : M < w*w)
    (S P : Finset ℕ) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, p.Prime ∧ w ≤ p ∧ Q ≤ M/p)
    (hmiss : ∀ q < w, Nat.Prime q → ∃ r : ℕ, ∀ m ∈ S, m % q ≠ r % q)
    (b : ℕ) (H : ℕ → ℝ) (T g : ℝ) (B : ℕ)
    (hT : (S.card:ℝ) < T) (hg : 0 < g) (hB : 0 < B) (hQ : 1 < Q)
    (hH : ∀ p ∈ P, hits S p (b%p) ≤ H p)
    (hgap : ∀ p ∈ P, T/p + g/p ≤ H p) :
    (∑ p ∈ P with B < (shortList S T p).card ∨ b%p ∉ shortList S T p, 1 / (p:ℝ)) ≤
       (2+8*π^2) * ((N+M^2:ℕ):ℝ) * S.card / ((T-S.card)^2 * ((log Q/2)*B)) +
       ((∑ p ∈ P, H p) - S.card + (untouched S P b).card) / g := by
  have hq : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog : 0 < log Q := log_pos hq
  refine trimmed_list S P b H (fun p => Progression.mass (M/p))
    T _ g (log Q/2) B (fun p h => (hp p h).1.pos) hT hg (by positivity) hB ?_
    (amplified_energy S P hn hs hw (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hmiss) hH hgap
  intro p h
  have hq' := log_le_log (by linarith : (0:ℝ)<Q) (Nat.cast_le.mpr (hp p h).2.2)
  have hsum : log ((M/p:ℕ):ℝ) ≤ 2 * Progression.mass (M/p) :=
    Progression.square_sum_two (M/p)
  linarith

end
end Erdos687.Results

namespace Erdos687.Rarity
open Finset Real

/-- The exponential moment only needs a bound from above. -/
theorem exp_upper {v B : ℝ} (hb : 0 ≤ B) (hv : v ≤ B) :
    exp v ≤ 1 + v + v^2 * exp B := by
  by_cases h : 0 ≤ v
  · have hw : |v| ≤ B := by rwa [abs_of_nonneg h]
    exact (exp_quadratic_bound v).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hw) (sq_nonneg _)) _)
  · have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
    have hd := mul_le_mul_of_nonpos_left (Real.add_one_le_exp v) (le_of_not_ge h)
    have hx := le_mul_of_one_le_right (sq_nonneg v) (Real.one_le_exp_iff.mpr hb)
    linarith

theorem mgf_upper {p : ℕ} (X : ℕ → ℝ) (μ B t V : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (hb : 0 ≤ B) (hV : 0 ≤ V) (hmean : ∑ i ∈ range p, (X i - μ) = 0)
    (hB : ∀ i ∈ range p, X i - μ ≤ B)
    (hvar : ∑ i ∈ range p, (X i - μ)^2 ≤ p * V) :
    ∑ i ∈ range p, exp (t * (X i - μ)) ≤
      (p : ℝ) * exp (t^2 * exp (t * B) * V) := by
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hp.le
  let c := t^2 * exp (t * B)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ i ∈ range p, (1 + t * (X i - μ) + (X i - μ)^2 * c) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := exp_upper (mul_nonneg ht hb) (mul_le_mul_of_nonneg_left (hB i hi) ht)
      unfold c
      linarith only [h]
    _ = (p : ℝ) + (∑ i ∈ range p, (X i - μ)^2) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hmean, Finset.sum_const, Finset.card_range]
      simp
    _ ≤ (p : ℝ) + (p * V) * c :=
      add_le_add_right (mul_le_mul hvar le_rfl hc (mul_nonneg hp0 hV)) _
    _ = (p : ℝ) * (c * V + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp0

/-- Exponential bound for the number of choices giving high total multiplicity. -/
theorem crt_upper (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (X : ℕ → ℕ → ℝ) (μ V : ℕ → ℝ) (d B t : ℝ) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hv : ∀ p ∈ P, 0 ≤ V p)
    (hm : ∀ p ∈ P, ∑ i ∈ range p, (X p i - μ p) = 0)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, X p i - μ p ≤ B)
    (hvar : ∀ p ∈ P, ∑ i ∈ range p, (X p i - μ p)^2 ≤ (p:ℝ) * V p) :
    ((excess P X μ d).card:ℝ) ≤ ((∏ p ∈ P, p : ℕ):ℝ) *
      exp (t^2 * exp (t*B) * (∑ p ∈ P, V p) - t*d) := by
  let g := fun p i => exp (t * (X p i - μ p))
  let W := ∏ p ∈ P, p
  rw [exp_sub,← mul_div_assoc]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ = ∑ _b ∈ excess P X μ d, exp (t*d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ excess P X μ d, ∏ p ∈ P, g p (b%p) := by
      refine sum_le_sum fun b he => ?_
      unfold g
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp he).2 ht)
    _ ≤ ∑ b ∈ range W, ∏ p ∈ P, g p (b%p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => (exp_pos _).le
    _ = ∏ p ∈ P, ∑ i ∈ range p, g p i := Progression.crt_average P hp g
    _ ≤ ∏ p ∈ P, (p:ℝ)*exp (t^2 * exp (t * B) * V p) := by
      exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        fun p h => mgf_upper (X p) (μ p) B t (V p) (hp p h).pos ht hB (hv p h) (hm p h) (hb p h) (hvar p h)
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_prod]


end Erdos687.Rarity

namespace Erdos687.Results
open Spectral Rarity Finset Real
noncomputable section

def fiberWeight (S : Finset ℕ) (g : ℕ → ℝ) (p i : ℕ) :=
  ∑ m ∈ S with m%p = i, g m

/-- A one-sided tail estimate on an arbitrary prime block. Negative weights
are allowed, so a lower tail can be handled by changing the signs.
Multiplying by the CRT period expresses the result as an exact count. -/
theorem weighted_tail (S P : Finset ℕ) {Q M N : ℕ}
    (hQ : 0 < Q) (hn : 0 < N) (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, p.Prime ∧ Q ≤ p ∧ p ≤ M)
    (g : ℕ → ℝ) (d B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hb : ∀ p ∈ P, ∀ i ∈ range p, fiberWeight S g p i - (∑ m ∈ S, g m) / p ≤ B) :
    ((excess P (fiberWeight S g) (fun p => (∑ m ∈ S, g m) / p) d).card:ℝ) ≤
      ((∏ p ∈ P, p : ℕ):ℝ) *
      exp (t^2 * exp (t*B) *
        (((2+8*π^2) * ((N+M^2:ℕ):ℝ) * ∑ m ∈ S, (g m)^2)/(Q:ℝ)^2) - t*d) := by
  let X := fiberWeight S g
  let μ := fun p : ℕ => (∑ m ∈ S, g m) / p
  let A := fun p : ℕ => ∑ i ∈ range p, (X p i - μ p)^2
  let V := fun p : ℕ => A p / p
  have hpos (p : ℕ) (h : p ∈ P) : 0 < (p : ℝ) := by exact_mod_cast (hp p h).1.pos
  have ha (p : ℕ) : 0 ≤ A p := sum_nonneg fun i _ => sq_nonneg _
  have hvar (p : ℕ) (h : p ∈ P) : A p ≤ (p:ℝ) * V p := by
    rw [show V p = A p / p from rfl, mul_div_cancel₀ _ (hpos p h).ne']
  have hm (p : ℕ) (h : p ∈ P) : ∑ i ∈ range p, (X p i - μ p) = 0 := by
    have hmap : ∀ m ∈ S, m % p ∈ range p := fun m _ => mem_range.mpr (Nat.mod_lt m (hp p h).1.pos)
    have hsum : ∑ i ∈ range p, X p i = ∑ m ∈ S, g m :=
      Finset.sum_fiberwise_of_maps_to (g:=fun m => m%p) hmap g
    rw [sum_sub_distrib,hsum,sum_const,card_range,nsmul_eq_mul]
    unfold μ
    rw [mul_div_cancel₀ _ (hpos p h).ne', sub_self]
  have he : (∑ p ∈ P, V p) * (Q:ℝ)^2 ≤ ∑ p ∈ P, (p:ℝ) * A p := by
    rw [sum_mul]
    apply sum_le_sum
    intro p h
    have hh : (Q:ℝ) ≤ p := by exact_mod_cast (hp p h).2.1
    calc
      V p * (Q:ℝ)^2 ≤ V p * (p:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
          (div_nonneg (ha _) (by positivity))
      _ = _ := by
        unfold V
        have := hpos p h
        field_simp
  have hres := he.trans (weighted_residue_bound S P (M:=M) hn hs
    (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) g)
  have hv := (le_div_iff₀ (by positivity : 0 < (Q:ℝ)^2)).mpr hres
  refine le_trans (crt_upper P (fun p h => (hp p h).1) X μ V d B t ht hB
    (fun p _ => div_nonneg (ha p) (by positivity)) hm hb hvar) ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  exact sub_le_sub (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl

end
end Erdos687.Results

#print axioms Erdos687.Rarity.loss_identity
#print axioms Erdos687.Rarity.private_exceptions
#print axioms Erdos687.Rarity.list_exceptions
#print axioms Erdos687.Rarity.private_holes
#print axioms Erdos687.Rarity.private_disagreement_bound
#print axioms Erdos687.Rarity.group_disagreement_bound
#print axioms Erdos687.Spectral.variance
#print axioms Erdos687.Spectral.sample_many
#print axioms Erdos687.Spectral.separated_grid
#print axioms Erdos687.Spectral.prime_sieve
#print axioms Erdos687.Spectral.residue_bound
#print axioms Erdos687.Spectral.weighted_residue_bound
#print axioms Erdos687.Spectral.reduced_sieve
#print axioms Erdos687.Spectral.amplify
#print axioms Erdos687.Spectral.amplified_energy
#print axioms Erdos687.Results.forced_lists
#print axioms Erdos687.Results.adaptive_cover
#print axioms Erdos687.Results.weighted_tail
