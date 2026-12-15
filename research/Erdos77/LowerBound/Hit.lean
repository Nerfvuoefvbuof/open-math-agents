import Block

/-!
# Charging a single update to its chosen support

For each fresh draw triggering one or more forbidden events, choose one
event before the other block coordinates are inspected. The matrix below
counts the mass of fresh draws for which a coordinate lies in that chosen
support. This constructs the local comparison input for block resampling.
-/

namespace Erdos77Bounds
open Finset Real Classical
noncomputable section

/-- A family of events, an update with a finite fresh draw, and a uniform
upper bound for the cardinalities of the event supports. To work in a
subset of the variable set, keep only events supported in that subset. -/
structure SupportedEvents (Ω V I R : Type*) [Fintype R] where
  support : I → Finset V
  forbidden : I → Ω → Prop
  update : Ω → V → R → Ω
  weight : V → R → ℝ
  weight_nonneg : ∀ u d, 0 ≤ weight u d
  weight_total : ∀ u, ∑ d, weight u d = 1
  L : ℝ
  L_nonneg : 0 ≤ L
  support_bound : ∀ e, ((support e).card : ℝ) ≤ L

namespace SupportedEvents

variable {Ω V I R : Type*} [Fintype R] {t : ℕ} (A : SupportedEvents Ω V I R)

def triggers (w : Ω) (u : V) (d : R) : Prop :=
  ∃ e, u ∈ A.support e ∧ A.forbidden e (A.update w u d)

def isolated (x : Fin t → V) (w : Ω) (i : Fin t) (d : R) : Prop :=
  ∃ e, x i ∈ A.support e ∧ A.forbidden e (A.update w (x i) d) ∧
    ∀ j, j ≠ i → x j ∉ A.support e

/-- The single-coordinate failure probability. -/
def risk (w : Ω) (u : V) : ℝ :=
  ∑ d, if A.triggers w u d then A.weight u d else 0

/-- Restrict to events that avoid all the other sampled coordinates. -/
def restrictedRisk (x : Fin t → V) (w : Ω) (i : Fin t) : ℝ :=
  ∑ d, if A.isolated x w i d then A.weight (x i) d else 0

/-- This choice sees only the original data, the redrawn coordinate and
its fresh draw. It is independent of the other sampled coordinates. -/
def chosen (w : Ω) (u : V) (d : R) : Finset V :=
  if h : A.triggers w u d then A.support (Classical.choose h) else ∅

def hit (w : Ω) (u v : V) : ℝ :=
  ∑ d, if v ∈ A.chosen w u d then A.weight u d else 0

theorem chosen_card (w : Ω) (u : V) (d : R) : ((A.chosen w u d).card : ℝ) ≤ A.L := by
  unfold chosen
  split
  · exact A.support_bound _
  · simpa using A.L_nonneg

theorem risk_le (w : Ω) (u : V) : A.risk w u ≤ 1 := by
  rw [risk, ← A.weight_total u]
  apply sum_le_sum
  intro d _
  split
  · exact le_rfl
  · exact A.weight_nonneg u d

theorem hit_nonneg (w : Ω) (u v : V) : 0 ≤ A.hit w u v := by
  apply sum_nonneg
  intro d _
  split
  · exact A.weight_nonneg u d
  · exact le_rfl

theorem hit_sum [Fintype V] (w : Ω) (u : V) : ∑ v, A.hit w u v ≤ A.L := by
  unfold hit
  rw [sum_comm]
  calc
    _ ≤ ∑ d, A.L * A.weight u d := by
      apply sum_le_sum
      intro d _
      have hset : univ.filter (fun v => v ∈ A.chosen w u d) = A.chosen w u d := by
        ext v
        simp
      rw [← sum_filter, hset, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (A.chosen_card w u d) (A.weight_nonneg u d)
    _ = _ := by rw [← mul_sum, A.weight_total, mul_one]

private theorem compare_draw (x : Fin t → V) (w : Ω) (i : Fin t) (d : R) :
    (if A.triggers w (x i) d then A.weight (x i) d else 0) ≤
      (if A.isolated x w i d then A.weight (x i) d else 0) +
      ∑ j ∈ univ.erase i, if x j ∈ A.chosen w (x i) d then A.weight (x i) d else 0 := by
  have hd := A.weight_nonneg (x i) d
  have h1 : 0 ≤ (if A.isolated x w i d then A.weight (x i) d else 0) := by
    split <;> first | exact hd | exact le_rfl
  let f := fun j => if x j ∈ A.chosen w (x i) d then A.weight (x i) d else 0
  have hf : ∀ j, 0 ≤ f j := by
    intro j
    unfold f
    split <;> first | exact hd | exact le_rfl
  have h2 : 0 ≤ ∑ j ∈ univ.erase i, f j := sum_nonneg (fun j _ => hf j)
  by_cases h : A.triggers w (x i) d
  · rw [if_pos h]
    by_cases hh : ∃ j, j ≠ i ∧ x j ∈ A.chosen w (x i) d
    · obtain ⟨j,hji,hj⟩ := hh
      have h3 : f j ≤ ∑ l ∈ univ.erase i, f l :=
        single_le_sum (fun l _ => hf l) (mem_erase.mpr ⟨hji,mem_univ j⟩)
      have h4 : f j = A.weight (x i) d := if_pos hj
      rw [h4] at h3
      exact h3.trans (le_add_of_nonneg_left h1)
    · have htest : A.isolated x w i d := by
        refine ⟨Classical.choose h, (Classical.choose_spec h).1,
          (Classical.choose_spec h).2, ?_⟩
        intro j hji hj
        apply hh
        exact ⟨j,hji,by rw [chosen, dif_pos h]; exact hj⟩
      rw [if_pos htest]
      exact le_add_of_nonneg_right h2
  · rw [if_neg h]
    exact add_nonneg h1 h2

/-- The hit matrix accounts for every support lost when the other sampled
coordinates are removed. The comparison is valid even with repetitions. -/
theorem compare (x : Fin t → V) (w : Ω) (i : Fin t) :
    A.risk w (x i) ≤ A.restrictedRisk x w i +
      ∑ j ∈ univ.erase i, A.hit w (x i) (x j) := by
  unfold risk restrictedRisk hit
  rw [sum_comm (s := univ.erase i), ← sum_add_distrib]
  exact sum_le_sum fun d _ => A.compare_draw x w i d

/-- A finite encoding of all the outcomes of the isolated tests. -/
abbrev Signature (t : ℕ) (R : Type*) := Fin t → R → Bool

def signature (x : Fin t → V) (w : Ω) : Signature t R :=
  fun i d => decide (A.isolated x w i d)

def test (x : Fin t → V) (y : Signature t R) (i : Fin t) : ℝ :=
  ∑ d, if y i d then A.weight (x i) d else 0

theorem test_le (x : Fin t → V) (y : Signature t R) (i : Fin t) :
    A.test x y i ≤ 1 := by
  rw [test, ← A.weight_total (x i)]
  apply sum_le_sum
  intro d _
  split
  · exact le_rfl
  · exact A.weight_nonneg _ _

theorem test_signature (x : Fin t → V) (w : Ω) (i : Fin t) :
    A.test x (A.signature x w) i = A.restrictedRisk x w i := by
  simp [test, signature, restrictedRisk]

/-- For genuine coordinate updates and supported events the isolated tests
see only the variables outside the block. -/
theorem signature_eq_of_outside {α : Type*} (coords : Ω → V → α)
    (fresh : V → R → α)
    (hupdate : ∀ w u d v, coords (A.update w u d) v =
      if v = u then fresh u d else coords w v)
    (hlocal : ∀ e w w', (∀ v ∈ A.support e, coords w v = coords w' v) →
      (A.forbidden e w ↔ A.forbidden e w'))
    (x : Fin t → V) {w w' : Ω}
    (hout : ∀ v, v ∉ Set.range x → coords w v = coords w' v) :
    A.signature x w = A.signature x w' := by
  funext i d
  have he (e : I) (havoid : ∀ j, j ≠ i → x j ∉ A.support e) :
      A.forbidden e (A.update w (x i) d) ↔ A.forbidden e (A.update w' (x i) d) := by
    apply hlocal
    intro v hv
    rw [hupdate, hupdate]
    by_cases h : v = x i
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      apply hout
      rintro ⟨j,rfl⟩
      exact havoid j (fun hj => h (congrArg x hj)) hv
  have hi : A.isolated x w i d ↔ A.isolated x w' i d := by
    constructor
    · rintro ⟨e,h₁,h₂,h₃⟩
      exact ⟨e,h₁,(he e h₃).mp h₂,h₃⟩
    · rintro ⟨e,h₁,h₂,h₃⟩
      exact ⟨e,h₁,(he e h₃).mpr h₂,h₃⟩
  simp [signature, hi]

/-- The mass of independent fresh draws that pass all the individual
survival tests for the given outside signature. -/
def freshSuccess (x : Fin t → V) (y : Signature t R) : ℝ :=
  ∑ d : Fin t → R, if ∀ i, y i (d i) = false then
    ∏ i, A.weight (x i) (d i) else 0

theorem freshSuccess_eq (x : Fin t → V) (y : Signature t R) :
    A.freshSuccess x y = ∏ i, (1 - A.test x y i) := by
  let f := fun i d => if y i d then (0 : ℝ) else A.weight (x i) d
  have hrow (i : Fin t) : ∑ d, f i d = 1 - A.test x y i := by
    rw [test, ← A.weight_total (x i), ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h : y i d = true <;> simp [f, h]
  calc
    _ = ∑ d : Fin t → R, ∏ i, f i (d i) := by
      apply sum_congr rfl
      intro d _
      by_cases hd : ∀ i, y i (d i) = false
      · simp [hd, f]
      · rw [if_neg hd]
        obtain ⟨i,hi⟩ := not_forall.mp hd
        symm
        apply prod_eq_zero (mem_univ i)
        simp [f, Bool.eq_true_of_not_eq_false hi]
    _ = ∏ i, ∑ d, f i d := (Fintype.prod_sum f).symm
    _ = _ := prod_congr rfl fun i _ => hrow i

/-- Supply only the external probability estimates. The comparison,
support-hit charges and the fresh-draw product all follow from the
underlying update operation. -/
def toBlock [Fintype Ω] [Fintype V] [DecidableEq R]
    (μ : Ω → ℝ) (draw : V → ℝ) (D z η : ℝ) (ht : 0 < t)
    (hm : ∀ w, 0 ≤ μ w) (htotal : ∑ w, μ w = 1)
    (hd : ∀ u, 0 ≤ draw u) (hdraw : ∑ u, draw u = 1)
    (hη : 0 ≤ η) (hatom : ∀ u, draw u ≤ η)
    (hD : 0 ≤ D) (hz : 1 ≤ z)
    (outer : (Fin t → V) → Signature t R → ℝ)
    (houter : ∀ x y, 0 ≤ outer x y)
    (hweight : ∀ x, Function.Injective x → ∑ y, outer x y ≤ z^t)
    (hsurv : ∀ x, Function.Injective x → ∀ y,
      (∑ w with A.signature x w = y, μ w) ≤ exp D * outer x y * A.freshSuccess x y) :
    BlockCertificate Ω V (Signature t R) t where
  mass := μ
  draw := draw
  risk := A.risk
  hit := A.hit
  outside := A.signature
  outer := outer
  test := A.test
  D := D
  z := z
  η := η
  L := A.L
  length_pos := ht
  mass_nonneg := hm
  mass_total := htotal
  draw_nonneg := hd
  draw_total := hdraw
  eta_nonneg := hη
  atom := hatom
  L_nonneg := A.L_nonneg
  risk_le := A.risk_le
  hit_nonneg := A.hit_nonneg
  hit_sum := A.hit_sum
  compare := by
    intro x _ w i
    rw [A.test_signature]
    exact A.compare x w i
  cost_nonneg := hD
  z_ge := hz
  outer_nonneg := houter
  outer_bound := hweight
  test_le := A.test_le
  survivor := by
    intro x hx y
    rw [← A.freshSuccess_eq]
    exact hsurv x hx y

end SupportedEvents
end
end Erdos77Bounds

#print axioms Erdos77Bounds.SupportedEvents.hit_sum
#print axioms Erdos77Bounds.SupportedEvents.compare
#print axioms Erdos77Bounds.SupportedEvents.signature_eq_of_outside
#print axioms Erdos77Bounds.SupportedEvents.freshSuccess_eq
#print axioms Erdos77Bounds.SupportedEvents.toBlock
