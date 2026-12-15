import Hit

/-!
# A random block in a finite product distribution

The mass on the data may be tilted by an additional conditioning event.
The two probabilistic assumptions are an upper bound on that change of
mass and the deletion bound for the original family. The factorization
over the block follows from swapping a coordinate with a fresh sample.
-/

open Real Finset Classical Function
namespace Erdos77Bounds.SupportedEvents
noncomputable section

variable {V I R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
  {t : ℕ} (A : SupportedEvents (V → R) V I R)

def productMass (w : V → R) : ℝ := ∏ v, A.weight v (w v)

omit [DecidableEq V] [DecidableEq R] in
private theorem productMass_nonneg (w : V → R) : 0 ≤ A.productMass w :=
  prod_nonneg fun v _ => A.weight_nonneg v _

private def swapDraw (u : V) : ((V → R) × R) ≃ ((V → R) × R) where
  toFun a := (Function.update a.1 u a.2, a.1 u)
  invFun a := (Function.update a.1 u a.2, a.1 u)
  left_inv := by intro a; simp
  right_inv := by intro a; simp

omit [DecidableEq R] in
private theorem swap_mass (u : V) (w : V → R) (d : R) :
    A.productMass (Function.update w u d) * A.weight u (w u) =
      A.productMass w * A.weight u d := by
  unfold productMass
  rw [← mul_prod_erase _ _ (mem_univ u),
    ← mul_prod_erase univ (fun v => A.weight v (w v)) (mem_univ u),
    Function.update_self]
  have he : (∏ v ∈ univ.erase u, A.weight v (Function.update w u d v)) =
      ∏ v ∈ univ.erase u, A.weight v (w v) := by
    apply prod_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [he]
  ring

omit [DecidableEq R] in
private theorem marginal (u : V) (F : (V → R) → ℝ) (g : R → ℝ)
    (hF : ∀ w d, F (Function.update w u d) = F w) :
    (∑ w, A.productMass w * (F w * g (w u))) =
      (∑ w, A.productMass w * F w) * ∑ d, A.weight u d * g d := by
  let f := fun a : (V → R) × R => A.productMass a.1 * A.weight u a.2 *
    (F a.1 * g (a.1 u))
  let f' := fun a : (V → R) × R => A.productMass a.1 * A.weight u a.2 * (F a.1 * g a.2)
  have hh : (∑ a, f a) = ∑ a, f' a := by
    apply Fintype.sum_equiv (swapDraw u)
    rintro ⟨w,d⟩
    change A.productMass w * A.weight u d * (F w * g (w u)) =
      A.productMass (Function.update w u d) * A.weight u (w u) *
        (F (Function.update w u d) * g (w u))
    rw [A.swap_mass, hF]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  calc
    _ = ∑ w, ∑ d, f (w,d) := by
      apply sum_congr rfl
      intro w _
      simp only [f, ← sum_mul, ← mul_sum, A.weight_total, mul_one]
    _ = ∑ w, ∑ d, f' (w,d) := hh
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold f'
      dsimp
      ring

omit [DecidableEq R] in
theorem outside_product (x : Fin t → V) (hx : Function.Injective x)
    (F : (V → R) → ℝ) (g : Fin t → R → ℝ)
    (hF : ∀ w i d, F (Function.update w (x i) d) = F w) (s : Finset (Fin t)) :
    (∑ w, A.productMass w * (F w * ∏ i ∈ s, g i (w (x i)))) =
      (∑ w, A.productMass w * F w) * ∏ i ∈ s, ∑ d, A.weight (x i) d * g i d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let F' := fun w : V → R => F w * ∏ j ∈ s, g j (w (x j))
    have hF' (w : V → R) (d : R) : F' (Function.update w (x i) d) = F' w := by
      unfold F'
      rw [hF]
      congr 1
      apply prod_congr rfl
      intro j hj
      have hne : x j ≠ x i := fun h => hi (hx h ▸ hj)
      rw [Function.update_of_ne hne]
    calc
      _ = ∑ w, A.productMass w * (F' w * g i (w (x i))) := by
        apply sum_congr rfl
        intro w _
        rw [prod_insert hi]
        unfold F'
        ring
      _ = (∑ w, A.productMass w * F' w) * ∑ d, A.weight (x i) d * g i d :=
        A.marginal (x i) F' (g i) hF'
      _ = _ := by
        unfold F'
        rw [ih, prod_insert hi]
        ring

def allClear (w : V → R) : Prop := ∀ e, ¬ A.forbidden e w

def outsideClear (x : Fin t → V) (w : V → R) : Prop :=
  ∀ e, (∀ i, x i ∉ A.support e) → ¬ A.forbidden e w

def clearMass (w : V → R) : ℝ := if A.allClear w then A.productMass w else 0

def productQ : ℝ := ∑ w, A.clearMass w

def outsideQ (x : Fin t → V) : ℝ :=
  ∑ w, if A.outsideClear x w then A.productMass w else 0

private def fiberIndicator (x : Fin t → V) (y : Signature t R) (w : V → R) : ℝ :=
  if A.outsideClear x w ∧ A.signature x w = y then 1 else 0

private def fiberWeight (x : Fin t → V) (y : Signature t R) : ℝ :=
  ∑ w, A.productMass w * A.fiberIndicator x y w

omit [DecidableEq R] in
private theorem fiberWeight_nonneg (x : Fin t → V) (y : Signature t R) :
    0 ≤ A.fiberWeight x y := by
  apply sum_nonneg
  intro w _
  apply mul_nonneg (A.productMass_nonneg w)
  unfold fiberIndicator
  split <;> norm_num

private theorem fiberWeight_total (x : Fin t → V) :
    (∑ y, A.fiberWeight x y) = A.outsideQ x := by
  unfold fiberWeight outsideQ
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hc : A.outsideClear x w
  · simp [fiberIndicator, hc, mul_ite]
  · simp [fiberIndicator, hc]

variable (hupdate : ∀ w u d, A.update w u d = Function.update w u d)
  (hlocal : ∀ e w w', (∀ v ∈ A.support e, w v = w' v) →
      (A.forbidden e w ↔ A.forbidden e w'))

include hupdate hlocal in
omit [Fintype V] [DecidableEq R] in
private theorem fiber_invariant (x : Fin t → V) (y : Signature t R)
    (w : V → R) (i : Fin t) (d : R) :
    A.fiberIndicator x y (Function.update w (x i) d) = A.fiberIndicator x y w := by
  have hout (v : V) (hv : v ∉ Set.range x) : Function.update w (x i) d v = w v :=
    Function.update_of_ne (fun h => hv ⟨i,h.symm⟩) _ _
  have he : A.signature x (Function.update w (x i) d) = A.signature x w := by
    apply A.signature_eq_of_outside (fun u : V → R => u) (fun _ r => r) _ hlocal x hout
    intro u v r z
    rw [hupdate]
    by_cases hz : z = v
    · subst z
      simp
    · simp [hz]
  have hc : A.outsideClear x (Function.update w (x i) d) ↔ A.outsideClear x w := by
    unfold outsideClear
    apply forall_congr'
    intro e
    apply forall_congr'
    intro h
    apply not_congr
    apply hlocal
    intro v hv
    apply hout
    rintro ⟨j,rfl⟩
    exact h j hv
  simp only [fiberIndicator, he, hc]

include hupdate in
omit [Fintype V] [DecidableEq R] in
private theorem clear_signature (x : Fin t → V) {w : V → R} (h : A.allClear w)
    (i : Fin t) : A.signature x w i (w (x i)) = false := by
  have hh : ¬ A.isolated x w i (w (x i)) := by
    rintro ⟨e,_,he,_⟩
    rw [hupdate, Function.update_eq_self] at he
    exact h e he
  simp [signature, hh]

include hupdate hlocal in
omit [DecidableEq R] in
theorem fiber_survival (x : Fin t → V) (hx : Function.Injective x) (y : Signature t R) :
    (∑ w with A.signature x w = y, A.clearMass w) ≤
      (∑ w, A.productMass w * A.fiberIndicator x y w) * A.freshSuccess x y := by
  let g := fun i d => if y i d then (0 : ℝ) else 1
  have hg (i : Fin t) (d : R) : 0 ≤ g i d := by unfold g; split <;> norm_num
  have hrow (i : Fin t) : (∑ d, A.weight (x i) d * g i d) = 1 - A.test x y i := by
    rw [test, ← A.weight_total (x i), ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h : y i d = true <;> simp [g, h]
  rw [sum_filter, A.freshSuccess_eq]
  calc
    _ ≤ ∑ w, A.productMass w * (A.fiberIndicator x y w * ∏ i, g i (w (x i))) := by
      apply sum_le_sum
      intro w _
      have hpos : 0 ≤ A.productMass w * (A.fiberIndicator x y w * ∏ i, g i (w (x i))) := by
        apply mul_nonneg (A.productMass_nonneg w)
        apply mul_nonneg _ (prod_nonneg (fun i _ => hg i _))
        unfold fiberIndicator
        split <;> norm_num
      by_cases he : A.signature x w = y
      · rw [if_pos he, clearMass]
        by_cases hc : A.allClear w
        · have hout : A.outsideClear x w := fun e _ => hc e
          have htest : (∏ i, g i (w (x i))) = 1 := by
            apply prod_eq_one
            intro i _
            have hfalse : y i (w (x i)) = false := he ▸ A.clear_signature hupdate x hc i
            simp [g, hfalse]
          simp [hc, fiberIndicator, hout, he, htest]
        · rw [if_neg hc]
          exact hpos
      · rw [if_neg he]
        exact hpos
    _ = _ := by
      rw [A.outside_product x hx _ g (A.fiber_invariant hupdate hlocal x y)]
      simp only [hrow]

include hupdate hlocal in
/-- The logarithmic block estimate for independent finite coordinates.
Here μ is a probability distribution dominated by exp D times the
conditional distribution given avoidance. The deletion bound only tests
supports disjoint from the sampled block. -/
theorem product_block_log (μ : (V → R) → ℝ) (draw : V → ℝ) (D z η : ℝ)
    (ht : 0 < t) (hQ : 0 < A.productQ)
    (hm : ∀ w, 0 ≤ μ w) (htotal : ∑ w, μ w = 1)
    (hd : ∀ u, 0 ≤ draw u) (hdraw : ∑ u, draw u = 1)
    (hη : 0 ≤ η) (hatom : ∀ u, draw u ≤ η)
    (hD : 0 ≤ D) (hz : 1 ≤ z)
    (hchange : ∀ w, μ w ≤ exp D / A.productQ * A.clearMass w)
    (hdelete : ∀ x : Fin t → V, Function.Injective x → A.outsideQ x ≤ z^t * A.productQ) :
    (∑ w, μ w * ∑ u, draw u * A.risk w u) ≤
      D / t + log z + (t : ℝ) * A.L * η + (t.choose 2 : ℝ) * η := by
  let outer := fun (x : Fin t → V) y => A.fiberWeight x y / A.productQ
  have ho (x : Fin t → V) (y : Signature t R) : 0 ≤ outer x y :=
    div_nonneg (A.fiberWeight_nonneg x y) hQ.le
  have hweight (x : Fin t → V) (hx : Function.Injective x) :
      (∑ y, outer x y) ≤ z^t := by
    simp only [outer, div_eq_mul_inv, ← sum_mul, A.fiberWeight_total]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hQ).mpr (hdelete x hx)
  have hsurv (x : Fin t → V) (hx : Function.Injective x) (y : Signature t R) :
      (∑ w with A.signature x w = y, μ w) ≤ exp D * outer x y * A.freshSuccess x y := by
    calc
      _ ≤ ∑ w with A.signature x w = y, exp D / A.productQ * A.clearMass w :=
        sum_le_sum (fun w _ => hchange w)
      _ ≤ exp D / A.productQ * (A.fiberWeight x y * A.freshSuccess x y) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (A.fiber_survival hupdate hlocal x hx y)
          (div_nonneg (exp_pos _).le hQ.le)
      _ = _ := by unfold outer; ring
  let B := A.toBlock μ draw D z η ht hm htotal hd hdraw hη hatom hD hz outer ho hweight hsurv
  exact block_resampling_log B

end
end Erdos77Bounds.SupportedEvents

#print axioms Erdos77Bounds.SupportedEvents.outside_product
#print axioms Erdos77Bounds.SupportedEvents.product_block_log
