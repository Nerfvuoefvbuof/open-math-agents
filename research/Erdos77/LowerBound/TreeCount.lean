import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weighted counts of parent maps

A rooted tree on `s` labelled vertices with a fixed root gives a map from
the `s-1` non-root vertices to their parents. Vertices outside the image
are precisely the leaves. We bound the sum of the leaf weights over all
maps by sorting them according to the sizes of the fibres.
-/

namespace Erdos77Bounds

open Finset

variable {n s : ℕ}

/-- Number of vertices with no children in a parent map. -/
noncomputable def leafCount (f : Fin n → Fin s) : ℕ := by
  classical
  exact (univ.filter fun i => i ∉ Set.range f).card

private def profile (f : Fin n → Fin s) (i : Fin s) : Fin (n+1) :=
  ⟨Fintype.card {y // f y = i}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

private lemma profile_sum (f : Fin n → Fin s) :
    ∑ i, (profile f i).val = n := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, profile] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv f)

private lemma profile_zero (f : Fin n → Fin s) (i : Fin s) :
    (profile f i).val = 0 ↔ i ∉ Set.range f := by
  simp [profile, Fintype.card_eq_zero_iff, isEmpty_subtype, Set.mem_range]

/-- Ordering each fibre of a map with prescribed fibre sizes gives a
bijection onto the disjoint union of the ordered fibres. Its first
coordinate recovers the map, and the second recovers the orderings. -/
private lemma profile_card (w : Fin s → Fin (n+1)) :
    Fintype.card {f : Fin n → Fin s // profile f = w} *
      (∏ i, (w i).val.factorial) ≤ n.factorial := by
  classical
  let B := {f : Fin n → Fin s // profile f = w}
  let P := (i : Fin s) → Equiv.Perm (Fin (w i).val)
  let A := (i : Fin s) × Fin (w i).val
  by_cases hB : Nonempty B
  · let order (f : B) (i : Fin s) : {y // f.val y = i} ≃ Fin (w i).val :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin]
        exact congrArg Fin.val (congrFun f.property i))
    let rank (f : B) : Fin n ≃ A :=
      (Equiv.sigmaFiberEquiv f.val).symm.trans (Equiv.sigmaCongrRight (order f))
    let encode (p : B × P) : Fin n ≃ A :=
      (rank p.1).trans (Equiv.sigmaCongrRight p.2)
    have hinj : Function.Injective encode := by
      rintro ⟨f, π⟩ ⟨g, τ⟩ h
      have hfg : f = g := by
        apply Subtype.ext
        funext y
        exact congrArg (fun e : Fin n ≃ A => (e y).1) h
      subst g
      suffices π = τ by rw [this]
      funext i
      apply Equiv.ext
      intro j
      obtain ⟨y, hy⟩ := (rank f).surjective ⟨i, j⟩
      have he := congrArg (fun e : Fin n ≃ A => e y) h
      change Equiv.sigmaCongrRight π (rank f y) =
        Equiv.sigmaCongrRight τ (rank f y) at he
      rw [hy] at he
      exact eq_of_heq (Sigma.mk.inj he).2
    have hc := Fintype.card_le_of_injective encode hinj
    rw [Fintype.card_equiv (rank hB.some), Fintype.card_fin, Fintype.card_prod] at hc
    simpa only [P, B, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin] using hc
  · have h0 : Fintype.card B = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hB)
    rw [h0, zero_mul]
    exact Nat.zero_le _

private noncomputable def binTerm (ρ x : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then ρ else 1) * x ^ j / j.factorial

private lemma binTerm_nonneg {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ binTerm ρ x j := by
  unfold binTerm
  split <;> positivity

private lemma binTerm_sum {ρ x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∑ j : Fin (n+1), binTerm ρ x j.val) ≤ Real.exp x - 1 + ρ := by
  have h := Real.sum_le_exp_of_nonneg hx (n+1)
  rw [Fin.sum_univ_eq_sum_range (binTerm ρ x), sum_range_succ']
  rw [sum_range_succ'] at h
  simp [binTerm] at h ⊢
  linarith

private lemma binTerm_identity (ρ x : ℝ) (f : Fin n → Fin s) :
    ρ ^ leafCount f * x ^ n =
      (↑(∏ i, (profile f i).val.factorial) : ℝ) *
      ∏ i, binTerm ρ x (profile f i).val := by
  classical
  have hpos : (0 : ℝ) < ↑(∏ i, (profile f i).val.factorial) := by
    exact_mod_cast prod_pos (fun _ _ => Nat.factorial_pos _)
  unfold binTerm
  rw [prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, profile_sum,
    ← Nat.cast_prod, mul_div_cancel₀ _ hpos.ne']
  simp only [prod_ite, leafCount, profile_zero, prod_const, one_pow, mul_one]

/-- A finite exponential generating function estimate for arbitrary numbers
of children and potential parents. -/
theorem weighted_maps_le (n s : ℕ) {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    (∑ f : Fin n → Fin s, ρ ^ leafCount f) * x ^ n ≤
      (n.factorial : ℝ) * (Real.exp x - 1 + ρ) ^ s := by
  classical
  let t (j : Fin (n+1)) := binTerm ρ x j.val
  have h0 (j : Fin (n+1)) : 0 ≤ t j := binTerm_nonneg hρ hx _
  have hcount (w : Fin s → Fin (n+1)) :
      (∑ f : {f : Fin n → Fin s // profile f = w}, ρ ^ leafCount f.val * x ^ n) ≤
        (n.factorial : ℝ) * ∏ i, t (w i) := by
    calc
      _ = ∑ _ : {f : Fin n → Fin s // profile f = w},
          (↑(∏ i, (w i).val.factorial) : ℝ) * ∏ i, t (w i) := by
        refine sum_congr rfl fun f _ => ?_
        rw [binTerm_identity, f.property]
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun _ _ => h0 _))
        exact_mod_cast profile_card w
  calc
    _ = ∑ w : Fin s → Fin (n+1),
        ∑ f : {f : Fin n → Fin s // profile f = w}, ρ ^ leafCount f.val * x ^ n := by
      rw [sum_mul, Fintype.sum_fiberwise profile (fun f => ρ ^ leafCount f * x ^ n)]
    _ ≤ ∑ w : Fin s → Fin (n+1), (n.factorial : ℝ) * ∏ i, t (w i) :=
      sum_le_sum (fun w _ => hcount w)
    _ = (n.factorial : ℝ) * (∑ j, t j) ^ s := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin s) j => t j), prod_const,
        card_univ, Fintype.card_fin]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => h0 _)) (binTerm_sum hx n) _

/-- Leaf-weighted enumeration of parent maps with a specified root. -/
theorem weighted_parent_maps_le (hs : 1 ≤ s) {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) :
    (∑ f : Fin (s-1) → Fin s, ρ ^ leafCount f) ≤
      ((s-1).factorial : ℝ) * x * ((Real.exp x - 1 + ρ) / x) ^ s := by
  have h := weighted_maps_le (s-1) s hρ hx.le
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < x ^ s)]
  calc
    _ = (∑ f : Fin (s-1) → Fin s, ρ ^ leafCount f) * x ^ (s-1) * x := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_right h hx.le).trans_eq (by ring)

end Erdos77Bounds
