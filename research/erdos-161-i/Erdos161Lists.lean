/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Conditional list counting and the initial interval
@Nerfvuoefvbuof with Codex

Partial result. The application to rows and the collision argument are
written proofs in Lists.md. This file verifies the copying inequalities
and the deduction from the resulting coverage bound.
-/
import Erdos161Prefix

open Finset Transfer161 Local161 Rows161 Prefix161
open scoped Classical

namespace Lists161

/-- For each exterior y, there are a y choices for each list entry,
    of which b y pass the new test. Count the first entry, then all entries. -/
theorem copy {Y : Type} [Fintype Y] {d R M : ℕ} (hd : 0 < d)
    (a b : Y → ℕ) (total : M = ∑ y, (a y)^d)
    (first : M ≤ R * ∑ y, b y * (a y)^(d-1)) :
    M ≤ R^d * ∑ y, (b y)^d := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩
  let f := Fin.cons b (fun _ : Fin k => a) (α := fun _ => Y → ℕ)
  have hold : (∑ y, ∏ u, f u y)^(k+1) ≤ ∏ u, ∑ y, (f u y)^(k+1) := by
    have H := Erdos161Holder.finite_holder hd (fun u y => (f u y : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
    exact_mod_cast H
  rw [Fin.prod_univ_succ] at hold
  have eprod (y : Y) : (∏ u, f u y) = b y * (a y)^k := by
    rw [Fin.prod_univ_succ]
    simp [f]
  simp_rw [eprod] at hold
  simp [f, prod_const] at hold
  by_cases h : M = 0
  · simp [h]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero h) k)
  have e : M * M^k = M^(k+1) := by rw [pow_succ, Nat.mul_comm]
  rw [e]
  calc
    _ ≤ (R * ∑ y, b y * (a y)^k)^(k+1) := Nat.pow_le_pow_left first _
    _ = R^(k+1) * (∑ y, b y * (a y)^k)^(k+1) := mul_pow ..
    _ ≤ _ := by rw [mul_assoc, total]; exact Nat.mul_le_mul_left _ hold

/-- Apply the conditional copying inequality in the three directions. -/
theorem rectangle {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {m n p M : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (a b : X → ℕ) (c d : Y → ℕ) (e f : Z → ℕ)
    (h₁ : M = ∑ x, (a x)^m) (h₂ : M = ∑ y, (c y)^n) (h₃ : M = ∑ z, (e z)^p)
    (h : M ≤ 2 * ∑ x, b x * (a x)^(m-1))
    (step₁ : ∑ x, (b x)^m = ∑ y, d y * (c y)^(n-1))
    (step₂ : ∑ y, (d y)^n = ∑ z, f z * (e z)^(p-1)) :
    M ≤ 2^(m*n*p) * ∑ z, (f z)^p := by
  have q := copy hm a b h₁ h
  rw [step₁] at q
  have t := copy hn c d h₂ q
  rw [step₂] at t
  rw [pow_mul, pow_mul]
  exact copy hp e f h₃ t

end Lists161


open Finset Transfer161 Local161 Rows161 Prefix161
open scoped Classical

namespace Lists161

/-- An initial interval with fixed budget, assuming the row count expressed
    as a covering property. See Lists.md for the combinatorial argument. -/
theorem bound {n t a d B r m : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (htB : t ≤ 2^B) (hB : 2^B ≤ n) (ha : 10000 ≤ a) (hd : 0 < d)
    (hcost : 50*B ≤ a*t^2) (hholes : 2*d*r ≤ t^3) (hcut : 40*m ≤ 23*a*d)
    {c : Col n} (hc : Cover t (2^B) r c) :
    ∃ b : Bool, ∀ (s : ℕ), s ≤ m → ∀ (S S' : Edge t) (F F' : Pattern t),
      Best (tuples n t) c b (2^s) (2^(a*t^2)) S F →
      Best (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F' →
      200*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^(a*t^2)) S F +
        2*s*imbalance (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F') ≤
          117*((a:ℝ)*t^3) := by
  obtain ⟨b,h⟩ := Prefix161.interval ht hn htB hB hc (a*t^2) m
  refine ⟨b,?_⟩
  intro s hs S S' F F' p p'
  have h0 := h s hs S S' F F' p p'
  have h₁ : 50*(B*t) ≤ a*t^3 := by
    rw [← Nat.mul_assoc, show a*t^3 = a*t^2*t by ring]
    exact Nat.mul_le_mul_right _ hcost
  have h₂ : 80*(m*r) ≤ 23*(a*t^3) := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = 2*d*r*(40*m) := by ring
      _ ≤ 2*d*r*(23*a*d) := Nat.mul_le_mul_left _ hcut
      _ = d*(23*a)*(2*d*r) := by ring
      _ ≤ d*(23*a)*t^3 := Nat.mul_le_mul_left _ hholes
      _ = _ := by ring
  have h₃ := Nat.mul_le_mul_right (t^3) ha
  have h₄ : 1 ≤ t^3 := Nat.one_le_pow _ _ ht
  have h₅ := Nat.choose_le_pow t 3
  rw [show a*t^2*t = a*t^3 by ring] at h0
  have hnat : 200*(s*holes S F + 2*s*holes S' F') ≤ 117*(a*t^3) := by omega
  calc
    _ ≤ 200*((s:ℝ)*(holes S F:ℝ) + 2*s*(holes S' F':ℝ)) := by
      have hu := imbalance_le (tuples n t) c b (2^s) (2^(a*t^2)) S F
      have hv := imbalance_le (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F'
      gcongr
    _ ≤ _ := by exact_mod_cast hnat

/-- An initial interval with fixed budget, assuming the row count expressed
    as a covering property. See Lists.md for the combinatorial argument. -/
theorem quarter {n t a B r m : ℕ} (ht : 0 < t) (hn : 2*t^2 ≤ n)
    (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hcost : 4*(2+B*t+t.choose 3+m*r) ≤ a*t^3)
    {c : Col n} (hc : Cover t (2^B) r c) :
    ∃ b : Bool, ∀ (s : ℕ), s ≤ m → ∀ (S S' : Edge t) (F F' : Pattern t),
      Best (tuples n t) c b (2^s) (2^(a*t^2)) S F →
      Best (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F' →
      20*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^(a*t^2)) S F +
        2*s*imbalance (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F') ≤
          11*((a:ℝ)*t^3) := by
  obtain ⟨b,h⟩ := Prefix161.interval ht hn htB hB hc (a*t^2) m
  refine ⟨b,?_⟩
  intro s hs S S' F F' p p'
  have h0 := h s hs S S' F F' p p'
  rw [show a*t^2*t = a*t^3 by ring] at h0
  have hnat : 20*(s*holes S F + 2*s*holes S' F') ≤ 11*(a*t^3) := by omega
  calc
    _ ≤ 20*((s:ℝ)*(holes S F:ℝ) + 2*s*(holes S' F':ℝ)) := by
      have hu := imbalance_le (tuples n t) c b (2^s) (2^(a*t^2)) S F
      have hv := imbalance_le (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F'
      gcongr
    _ ≤ _ := by exact_mod_cast hnat

end Lists161

#print axioms Lists161.copy
#print axioms Lists161.rectangle
#print axioms Lists161.bound
#print axioms Lists161.quarter

