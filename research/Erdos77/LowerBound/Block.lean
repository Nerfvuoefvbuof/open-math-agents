import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resampling a random block of coordinates

This is a finite expectation argument. The distribution μ represents the
data after conditioning on survival and on the additional restriction J.
The distribution π on coordinates supplies the independent block draws.
-/

open Real Finset Classical
namespace Erdos77Bounds
noncomputable section

variable {V Ω Ξ : Type*} {t : ℕ}

private def drawMass (π : V → ℝ) (x : Fin t → V) := ∏ i, π (x i)

private theorem draw_nonneg {π : V → ℝ} (h : ∀ u, 0 ≤ π u) (x : Fin t → V) :
    0 ≤ drawMass π x := prod_nonneg fun _ _ => h _

variable [Fintype V] {π : V → ℝ}

private theorem draw_total (hπ : ∑ u, π u = 1) :
    (∑ x : Fin t → V, drawMass π x) = 1 := by
  unfold drawMass
  rw [← Fintype.prod_sum (fun (_ : Fin t) (u : V) => π u)]
  simp [hπ]

private theorem draw_one (hπ : ∑ u, π u = 1) (i : Fin t) (f : V → ℝ) :
    (∑ x : Fin t → V, drawMass π x * f (x i)) = ∑ u, π u * f u := by
  let g := fun (l : Fin t) (u : V) => if l = i then f u else 1
  have hprod (x : Fin t → V) : (∏ l, g l (x l)) = f (x i) := by
    rw [← mul_prod_erase _ _ (mem_univ i), prod_eq_one]
    · simp [g]
    · intro l hl
      simp [g, (mem_erase.mp hl).1]
  calc
    _ = ∑ x : Fin t → V, ∏ l, (π (x l) * g l (x l)) := by
      simp only [drawMass, prod_mul_distrib, hprod]
    _ = ∏ l, ∑ u, π u * g l u := (Fintype.prod_sum (fun l u => π u * g l u)).symm
    _ = _ := by
      rw [← mul_prod_erase _ _ (mem_univ i), prod_eq_one]
      · simp [g]
      · intro l hl
        simp [g, (mem_erase.mp hl).1, hπ]

private theorem draw_factors (hπ : ∑ u, π u = 1) {i j : Fin t} (hij : i ≠ j)
    (f g : V → ℝ) :
    (∑ x : Fin t → V, drawMass π x * (f (x i) * g (x j))) =
      (∑ u, π u * f u) * ∑ v, π v * g v := by
  let F := fun (l : Fin t) (u : V) =>
    if l = i then f u else if l = j then g u else 1
  have hj : j ∈ (univ : Finset (Fin t)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hprod (x : Fin t → V) : (∏ l, F l (x l)) = f (x i) * g (x j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, prod_eq_one]
    · simp [F, hij.symm]
    · intro l hl
      simp [F, (mem_erase.mp hl).1, (mem_erase.mp (mem_erase.mp hl).2).1]
  calc
    _ = ∑ x : Fin t → V, ∏ l, (π (x l) * F l (x l)) := by
      simp only [drawMass, prod_mul_distrib, hprod]
    _ = ∏ l, ∑ u, π u * F l u := (Fintype.prod_sum (fun l u => π u * F l u)).symm
    _ = _ := by
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, prod_eq_one]
      · simp [F, hij.symm]
      · intro l hl
        simp [F, (mem_erase.mp hl).1, (mem_erase.mp (mem_erase.mp hl).2).1, hπ]

private theorem draw_pair (hπ : ∑ u, π u = 1) {i j : Fin t} (hij : i ≠ j)
    (f : V → V → ℝ) :
    (∑ x : Fin t → V, drawMass π x * f (x i) (x j)) =
      ∑ u, π u * ∑ v, π v * f u v := by
  calc
    _ = ∑ u, ∑ x : Fin t → V,
        drawMass π x * ((if x i = u then 1 else 0) * f u (x j)) := by
      rw [sum_comm]
      simp [ite_mul]
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [draw_factors hπ hij (fun v => if v = u then 1 else 0) (f u)]
      simp [mul_ite]

private def blockCharge (f : V → V → ℝ) (x : Fin t → V) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, f (x i) (x j)

private theorem draw_charge (hπ : ∑ u, π u = 1) (hp : ∀ u, 0 ≤ π u)
    {η L : ℝ} (hη : 0 ≤ η) (hatom : ∀ u, π u ≤ η)
    {f : V → V → ℝ} (hf : ∀ u v, 0 ≤ f u v) (hL : ∀ u, ∑ v, f u v ≤ L) :
    (∑ x : Fin t → V, drawMass π x * blockCharge f x) ≤
      (t : ℝ) * (((t-1 : ℕ) : ℝ) * (η * L)) := by
  have hpair (i j : Fin t) (hij : i ≠ j) :
      (∑ x : Fin t → V, drawMass π x * f (x i) (x j)) ≤ η * L := by
    rw [draw_pair hπ hij f]
    calc
      _ ≤ ∑ u, π u * (η * L) := by
        apply sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ (hp u)
        calc
          _ ≤ ∑ v, η * f u v := sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (hatom v) (hf u v)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hL u) hη
      _ = _ := by rw [← sum_mul, hπ, one_mul]
  simp only [blockCharge, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i : Fin t, ∑ _j ∈ univ.erase i, η * L := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum fun j hj => hpair i j (mem_erase.mp hj).1.symm
    _ = _ := by simp [card_erase_of_mem, nsmul_eq_mul]

omit [Fintype V] in
private theorem duplicate_charge {x : Fin t → V} (hx : ¬ Function.Injective x)
    {f : V → V → ℝ} (hf : ∀ u v, 0 ≤ f u v) (hdiag : ∀ u, (t : ℝ)/2 ≤ f u u) :
    (t : ℝ) ≤ blockCharge f x := by
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hx
  let F := fun i => ∑ j ∈ univ.erase i, f (x i) (x j)
  have hF (l : Fin t) : 0 ≤ F l := sum_nonneg fun _ _ => hf _ _
  have hf' (l r : Fin t) (hlr : l ≠ r) (heq : x l = x r) : (t : ℝ)/2 ≤ F l := by
    have h₁ : (t : ℝ)/2 ≤ f (x l) (x r) := by rw [heq]; exact hdiag _
    exact h₁.trans (single_le_sum (fun _ _ => hf _ _) (mem_erase.mpr ⟨hlr.symm, mem_univ r⟩))
  change (t : ℝ) ≤ ∑ l, F l
  rw [← sum_erase_add _ _ (mem_univ i)]
  have h₂ : F j ≤ ∑ l ∈ univ.erase i, F l :=
    single_le_sum (fun l _ => hF l) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
  linarith [hf' i j hij he, hf' j i hij.symm he.symm]

/-- The outside state records the original variables away from a sampled
block. The survivor inequality is the product estimate obtained by testing
the sampled coordinates separately at that fixed outside state. The row
hit w u counts the probability of selecting each possible coordinate in a
triggering support when redrawing u from data w. -/
structure BlockCertificate (Ω V Ξ : Type*) [Fintype Ω] [Fintype V] [Fintype Ξ]
    [DecidableEq Ξ] (t : ℕ) where
  mass : Ω → ℝ
  draw : V → ℝ
  risk : Ω → V → ℝ
  hit : Ω → V → V → ℝ
  outside : (Fin t → V) → Ω → Ξ
  outer : (Fin t → V) → Ξ → ℝ
  test : (Fin t → V) → Ξ → Fin t → ℝ
  D : ℝ
  z : ℝ
  η : ℝ
  L : ℝ
  length_pos : 0 < t
  mass_nonneg : ∀ w, 0 ≤ mass w
  mass_total : ∑ w, mass w = 1
  draw_nonneg : ∀ u, 0 ≤ draw u
  draw_total : ∑ u, draw u = 1
  eta_nonneg : 0 ≤ η
  atom : ∀ u, draw u ≤ η
  L_nonneg : 0 ≤ L
  risk_le : ∀ w u, risk w u ≤ 1
  hit_nonneg : ∀ w u v, 0 ≤ hit w u v
  hit_sum : ∀ w u, ∑ v, hit w u v ≤ L
  compare : ∀ x, Function.Injective x → ∀ w i,
    risk w (x i) ≤ test x (outside x w) i + ∑ j ∈ univ.erase i, hit w (x i) (x j)
  cost_nonneg : 0 ≤ D
  z_ge : 1 ≤ z
  outer_nonneg : ∀ x y, 0 ≤ outer x y
  outer_bound : ∀ x, Function.Injective x → ∑ y, outer x y ≤ z^t
  test_le : ∀ x y i, test x y i ≤ 1
  survivor : ∀ x, Function.Injective x → ∀ y,
    (∑ w with outside x w = y, mass w) ≤
      exp D * outer x y * ∏ i, (1 - test x y i)

variable [Fintype Ω] [Fintype Ξ] [DecidableEq Ξ]
  (A : BlockCertificate Ω V Ξ t)

private def blockSum (x : Fin t → V) (w : Ω) : ℝ :=
  ∑ i, A.test x (A.outside x w) i

private theorem block_exp_moment (x : Fin t → V) (hx : Function.Injective x) :
    (∑ w, A.mass w * exp (blockSum A x w)) ≤ exp A.D * A.z^t := by
  rw [← sum_fiberwise univ (A.outside x)]
  calc
    _ ≤ ∑ y, exp A.D * A.outer x y := by
      apply sum_le_sum
      intro y _
      let P : ℝ := ∑ i, A.test x y i
      have hp : (∏ i, (1 - A.test x y i)) ≤ exp (-P) := by
        unfold P
        rw [← sum_neg_distrib, Real.exp_sum]
        apply prod_le_prod
        · exact fun i _ => sub_nonneg.mpr (A.test_le x y i)
        · intro i _
          simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-A.test x y i)
      calc
        _ = (∑ w with A.outside x w = y, A.mass w) * exp P := by
          rw [sum_mul]
          apply sum_congr rfl
          intro w hw
          rw [blockSum, (mem_filter.mp hw).2]
        _ ≤ (exp A.D * A.outer x y * exp (-P)) * exp P :=
          mul_le_mul_of_nonneg_right ((A.survivor x hx y).trans
            (mul_le_mul_of_nonneg_left hp (mul_nonneg (exp_pos _).le (A.outer_nonneg x y))))
            (exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (A.outer_bound x hx) (exp_pos _).le

private theorem block_distinct_mean (x : Fin t → V) (hx : Function.Injective x) :
    (∑ w, A.mass w * blockSum A x w) ≤ A.D + t * log A.z := by
  let C := A.D + t * log A.z
  have hz := lt_of_lt_of_le zero_lt_one A.z_ge
  have hC : exp C = exp A.D * A.z^t := by
    rw [show C = A.D + t * log A.z from rfl, Real.exp_add, Real.exp_nat_mul, exp_log hz]
  have hb : (∑ w, A.mass w * (blockSum A x w - C + 1)) ≤ 1 := by
    calc
      _ ≤ ∑ w, A.mass w * exp (blockSum A x w - C) := by
        exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
          (A.mass_nonneg w)
      _ = (∑ w, A.mass w * exp (blockSum A x w)) / exp C := by
        simp only [Real.exp_sub, div_eq_mul_inv, sum_mul, mul_assoc]
      _ ≤ 1 := (div_le_one (exp_pos _)).mpr ((block_exp_moment A x hx).trans_eq hC.symm)
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    A.mass_total, one_mul] at hb
  change _ ≤ C
  linarith

private theorem block_distinct_tail (x : Fin t → V) (hx : Function.Injective x)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ w, A.mass w * blockSum A x w) ≤ a + t * (exp (A.D-a) * A.z^t) := by
  have hw (w : Ω) : blockSum A x w ≤ a + t * exp (blockSum A x w - a) := by
    rcases le_total (blockSum A x w) a with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have h1 : 1 ≤ exp (blockSum A x w - a) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)
    have h2 : blockSum A x w ≤ (t : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin t, (1 : ℝ) := sum_le_sum fun i _ => A.test_le x _ i
        _ = _ := by simp
    exact h2.trans ((le_mul_of_one_le_right (by positivity) h1).trans
      (le_add_of_nonneg_left ha))
  calc
    _ ≤ ∑ w, A.mass w * (a + t * exp (blockSum A x w - a)) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (A.mass_nonneg w)
    _ = a + (t : ℝ) * ((∑ w, A.mass w * exp (blockSum A x w)) / exp a) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, A.mass_total, one_mul]
      simp only [Real.exp_sub, div_eq_mul_inv, sum_mul, mul_sum]
      congr 1
      apply sum_congr rfl
      intro w _
      ring
    _ ≤ a + (t : ℝ) * (exp A.D * A.z^t / exp a) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (block_exp_moment A x hx) (exp_pos _).le)
        (by positivity)) _
    _ = _ := by rw [Real.exp_sub]; ring

private def jointCharge (w : Ω) (u v : V) : ℝ :=
  A.hit w u v + if u = v then (t : ℝ)/2 else 0

private def distinctSum (x : Fin t → V) (w : Ω) : ℝ :=
  if Function.Injective x then blockSum A x w else 0

private theorem charge_nonneg (w : Ω) (u v : V) : 0 ≤ jointCharge A w u v := by
  unfold jointCharge
  exact add_nonneg (A.hit_nonneg w u v) (by split <;> positivity)

private theorem charge_row (w : Ω) (u : V) :
    ∑ v, jointCharge A w u v ≤ A.L + (t : ℝ)/2 := by
  simp only [jointCharge, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  exact add_le_add_left (A.hit_sum w u) _

private theorem block_pointwise (x : Fin t → V) (w : Ω) :
    (∑ i, A.risk w (x i)) ≤ distinctSum A x w + blockCharge (jointCharge A w) x := by
  by_cases hx : Function.Injective x
  · rw [distinctSum, if_pos hx, blockSum, blockCharge, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply (A.compare x hx w i).trans
    exact add_le_add_right (sum_le_sum fun j _ =>
      le_add_of_nonneg_right (by split <;> positivity)) _
  · rw [distinctSum, if_neg hx, zero_add]
    have hdiag : ∀ u, (t : ℝ)/2 ≤ jointCharge A w u u := by
      intro u
      simp [jointCharge, A.hit_nonneg w u u]
    calc
      _ ≤ ∑ _i : Fin t, (1 : ℝ) := sum_le_sum fun i _ => A.risk_le w (x i)
      _ = (t : ℝ) := by simp
      _ ≤ _ := duplicate_charge hx (charge_nonneg A w) hdiag

private theorem block_conditional (w : Ω) :
    (t : ℝ) * (∑ u, A.draw u * A.risk w u) ≤
      (∑ x : Fin t → V, drawMass A.draw x * distinctSum A x w) +
      (t : ℝ) * (((t-1 : ℕ) : ℝ) * (A.η * (A.L + t/2))) := by
  calc
    _ = ∑ x : Fin t → V, drawMass A.draw x * (∑ i, A.risk w (x i)) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin t → V)))]
      simp [draw_one A.draw_total _ (A.risk w), ← mul_sum]
    _ ≤ ∑ x : Fin t → V, drawMass A.draw x *
        (distinctSum A x w + blockCharge (jointCharge A w) x) :=
      sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (block_pointwise A x w) (draw_nonneg A.draw_nonneg x)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      apply add_le_add_right
      simpa only [mul_add] using draw_charge (t := t) A.draw_total A.draw_nonneg A.eta_nonneg
        A.atom (charge_nonneg A w) (charge_row A w)

private theorem distinct_average {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, Function.Injective x → (∑ w, A.mass w * blockSum A x w) ≤ C) :
    (∑ w, A.mass w * ∑ x : Fin t → V, drawMass A.draw x * distinctSum A x w) ≤ C := by
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : Fin t → V, drawMass A.draw x * C := by
      apply sum_le_sum
      intro x _
      have hx : (∑ w, A.mass w * distinctSum A x w) ≤ C := by
        by_cases hi : Function.Injective x
        · simpa only [distinctSum, if_pos hi] using hbound x hi
        · simpa [distinctSum, hi] using hC
      calc
        _ = drawMass A.draw x * ∑ w, A.mass w * distinctSum A x w := by
          rw [mul_sum]
          exact sum_congr rfl fun w _ => mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hx (draw_nonneg A.draw_nonneg x)
    _ = _ := by rw [← sum_mul, draw_total A.draw_total, one_mul]

private theorem block_averaged {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, Function.Injective x → (∑ w, A.mass w * blockSum A x w) ≤ C) :
    (∑ w, A.mass w * ∑ u, A.draw u * A.risk w u) ≤
      C / t + (t : ℝ) * A.L * A.η + (t.choose 2 : ℝ) * A.η := by
  have ht : (0 : ℝ) < t := by exact_mod_cast A.length_pos
  have ht1 : ((t-1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have htwo : (2 : ℝ) * t.choose 2 = (t : ℝ) * ((t-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * t.choose 2 = t*(t-1) by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one t)])
  let B := (t : ℝ) * (((t-1 : ℕ) : ℝ) * (A.η * (A.L + t/2)))
  have hB : B ≤ (t : ℝ) * ((t : ℝ)*A.L*A.η + (t.choose 2 : ℝ)*A.η) := by
    unfold B
    apply mul_le_mul_of_nonneg_left _ ht.le
    have hle := mul_le_mul_of_nonneg_right ht1 (mul_nonneg A.L_nonneg A.eta_nonneg)
    linarith [congrArg (fun s : ℝ => s * A.η) htwo]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = ∑ w, A.mass w * ((t : ℝ) * (∑ u, A.draw u * A.risk w u)) := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => mul_left_comm _ _ _
    _ ≤ ∑ w, A.mass w * ((∑ x : Fin t → V, drawMass A.draw x * distinctSum A x w) + B) :=
      sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (block_conditional A w) (A.mass_nonneg w)
    _ ≤ C + B := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, A.mass_total, one_mul]
      exact add_le_add_left (distinct_average A hC hbound) _
    _ ≤ _ := by
      rw [add_assoc (C / (t : ℝ)), mul_add, mul_div_cancel₀ _ ht.ne']
      exact add_le_add_right hB _

/-- The finite random-block upper bound, with an arbitrary tail threshold a. -/
theorem block_resampling {a : ℝ} (ha : 0 ≤ a) :
    (∑ w, A.mass w * ∑ u, A.draw u * A.risk w u) ≤
      a / t + exp (A.D-a) * A.z^t + (t : ℝ) * A.L * A.η + (t.choose 2 : ℝ) * A.η := by
  have hz := lt_of_lt_of_le zero_lt_one A.z_ge
  have ht : (0 : ℝ) < t := by exact_mod_cast A.length_pos
  have h := block_averaged A (by positivity) (fun x hx => block_distinct_tail A x hx ha)
  rwa [add_div, mul_div_cancel_left₀ _ ht.ne'] at h

/-- The exponential moment gives the sharper log estimate without choosing a threshold. -/
theorem block_resampling_log :
    (∑ w, A.mass w * ∑ u, A.draw u * A.risk w u) ≤
      A.D / t + log A.z + (t : ℝ)*A.L*A.η + (t.choose 2 : ℝ)*A.η := by
  have ht : (0 : ℝ) < t := by exact_mod_cast A.length_pos
  have hC : 0 ≤ A.D + (t : ℝ) * log A.z :=
    add_nonneg A.cost_nonneg (mul_nonneg ht.le (log_nonneg A.z_ge))
  have h := block_averaged A hC (block_distinct_mean A)
  rwa [add_div, mul_div_cancel_left₀ _ ht.ne'] at h

end
end Erdos77Bounds

#print axioms Erdos77Bounds.block_resampling
#print axioms Erdos77Bounds.block_resampling_log
