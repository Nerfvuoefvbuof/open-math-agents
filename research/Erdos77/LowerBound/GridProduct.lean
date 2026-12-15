import DrawBits
import Ranks
import Events

/-!
# Independent grid coordinates for the colouring experiment

Each coordinate contains the initial colour, a Bernoulli free indicator,
and an independent uniform score. On samples with distinct scores the
ordering has exactly the permutation law, with the same colour and free
indicator marginals. The remaining probability is at most n²/M.
-/

namespace Erdos77Bounds
open Finset Classical Filter
open scoped Topology
noncomputable section

abbrev GridCoord (M : ℕ) := Bool × Bool × Fin M
abbrev Grid (V : Type*) (M : ℕ) := V → GridCoord M

variable {V : Type*} {M : ℕ} {p : ℝ}

def gridOf (c a : V → Bool) (s : V → Fin M) : Grid V M := fun x => (c x, a x, s x)

def gridColor (y : Grid V M) (x : V) := (y x).1
def gridFree (y : Grid V M) (x : V) := (y x).2.1
def gridScore (y : Grid V M) (x : V) := (y x).2.2
def gridNoTies (y : Grid V M) : Prop := Function.Injective (gridScore y)

def gridWeight (y : Grid V M) (x : V) : ℝ :=
  ((gridScore y x).val : ℝ) / (M + 1 : ℝ) + if gridFree y x then 0 else 2

def gridAtom (p : ℝ) (d : GridCoord M) : ℝ := ((if d.2.1 then p else 1-p)/2) / M

theorem gridAtom_nonneg (hp : 0 < p) (hp' : p < 1) (d : GridCoord M) :
    0 ≤ gridAtom p d := by
  unfold gridAtom
  apply div_nonneg _ (by positivity)
  split <;> linarith

theorem gridAtom_total (p : ℝ) (hm : 0 < M) : (∑ d : GridCoord M, gridAtom p d) = 1 := by
  have h : 0 < (M : ℝ) := by exact_mod_cast hm
  simp [Fintype.sum_prod_type, gridAtom]
  field_simp
  ring

private def gridEquiv : ((V → Bool) × (V → Bool) × (V → Fin M)) ≃ Grid V M where
  toFun a := gridOf a.1 a.2.1 a.2.2
  invFun y := (gridColor y, gridFree y, gridScore y)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V]

def gridMass (p : ℝ) (y : Grid V M) : ℝ := ∏ v, gridAtom p (y v)

theorem gridMass_nonneg (hp : 0 < p) (hp' : p < 1) (y : Grid V M) : 0 ≤ gridMass p y :=
  prod_nonneg fun _ _ => gridAtom_nonneg hp hp' _

variable [DecidableEq V]

def gridProb (p : ℝ) (G : Grid V M → Prop) : ℝ :=
  ∑ y, if G y then gridMass p y else 0

theorem gridMass_total (p : ℝ) (hm : 0 < M) : (∑ y : Grid V M, gridMass p y) = 1 := by
  unfold gridMass
  rw [← Fintype.prod_sum (fun (_ : V) (d : GridCoord M) => gridAtom p d)]
  simp [gridAtom_total p hm]

theorem gridMass_gridOf (p : ℝ) (c a : V → Bool) (s : V → Fin M) :
    gridMass p (gridOf c a s) =
      (∏ v, (if a v then p else 1-p)/2) / (Fintype.card (V → Fin M) : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  simp only [gridMass, gridAtom, gridOf]
  rw [prod_div_distrib, prod_const, card_univ]
  rfl

private theorem sum_injective (g : (V → Fin M) → ℝ) :
    (∑ s, if Function.Injective s then g s else 0) = ∑ s : V ↪ Fin M, g s := by
  rw [← sum_filter]
  refine sum_bij' (fun s hs => ⟨s,(mem_filter.mp hs).2⟩) (fun s _ => s) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun s _ => mem_filter.mpr ⟨mem_univ _, s.injective⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

private theorem gridSum_fixed (p : ℝ) (G : Grid V M → ℝ) (B : Draw V → ℝ)
    (c a : V → Bool) (h : ∀ s : V ↪ Fin M, G (gridOf c a s) = B (c,a,gridRanks s)) :
    (∑ s : V → Fin M, if Function.Injective s then
      gridMass p (gridOf c a s) * G (gridOf c a s) else 0) =
      (Fintype.card (V ↪ Fin M) : ℝ) / Fintype.card (V → Fin M) *
      ∑ π, drawMass p (c,a,π) * B (c,a,π) := by
  have hf : ((Fintype.card V).factorial : ℝ) ≠ 0 := by positivity
  have hsum : (∑ s : V ↪ Fin M, B (c,a,gridRanks s)) =
      (Fintype.card (V ↪ Fin M) : ℝ) / (Fintype.card V).factorial * ∑ π, B (c,a,π) := by
    rw [div_mul_eq_mul_div, eq_div_iff hf, mul_comm]
    simpa only [Fintype.card_perm] using gridRanks_uniform M (fun π => B (c,a,π))
  rw [sum_injective (fun s => gridMass p (gridOf c a s) * G (gridOf c a s))]
  change _ = _ * ∑ π, ((∏ v, (if a v then p else 1-p)/2) /
    ((Fintype.card V).factorial : ℝ)) * B (c,a,π)
  simp only [h, gridMass_gridOf, ← mul_sum, hsum]
  ring

/-- An arbitrary signed statistic agreeing with a permutation statistic
on the distinct samples has the stated unnormalized expectation there. -/
theorem gridSum_tiefree (p : ℝ) (G : Grid V M → ℝ) (B : Draw V → ℝ)
    (h : ∀ c a (s : V ↪ Fin M), G (gridOf c a s) = B (c,a,gridRanks s)) :
    (∑ y, if gridNoTies y then gridMass p y * G y else 0) =
      (Fintype.card (V ↪ Fin M) : ℝ) / Fintype.card (V → Fin M) *
      ∑ y, drawMass p y * B y := by
  rw [← (gridEquiv (V := V) (M := M)).sum_comp
    (fun y => if gridNoTies y then gridMass p y * G y else 0)]
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (gridSum_fixed p G B c a (h c a))
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Function.Injective s
  · rw [if_pos hs, if_pos (show gridNoTies (gridEquiv (c,a,s)) from hs)]
    rfl
  · rw [if_neg hs, if_neg (show ¬ gridNoTies (gridEquiv (c,a,s)) from hs)]

theorem gridProb_tiefree (p : ℝ) (G : Grid V M → Prop) (B : Draw V → Prop)
    (h : ∀ c a (s : V ↪ Fin M), G (gridOf c a s) ↔ B (c,a,gridRanks s)) :
    gridProb p (fun y => gridNoTies y ∧ G y) =
      (Fintype.card (V ↪ Fin M) : ℝ) / Fintype.card (V → Fin M) * eventMass p B := by
  have he := gridSum_tiefree p (fun y => if G y then 1 else 0)
    (fun y => if B y then 1 else 0) (fun c a s => by simp only [h])
  simp only [mul_ite, mul_one, mul_zero] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun y _ => ?_
  by_cases h : gridNoTies y <;> simp [h]

theorem gridProb_mono (hp : 0 < p) (hp' : p < 1) {G H : Grid V M → Prop}
    (h : ∀ y, G y → H y) : gridProb p G ≤ gridProb p H := by
  apply sum_le_sum
  intro y _
  by_cases hg : G y
  · rw [if_pos hg, if_pos (h y hg)]
  · rw [if_neg hg]
    split
    · exact gridMass_nonneg hp hp' y
    · exact le_rfl

theorem gridProb_compl (p : ℝ) (hm : 0 < M) (G : Grid V M → Prop) :
    gridProb p (fun y => ¬G y) = 1 - gridProb p G := by
  rw [eq_sub_iff_add_eq, ← gridMass_total (V := V) p hm]
  unfold gridProb
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by by_cases h : G y <;> simp [h]

private theorem draw_compl (p : ℝ) (B : Draw V → Prop) :
    eventMass p (fun y => ¬B y) = 1 - eventMass p B := by
  rw [eq_sub_iff_add_eq, ← drawMass_total (V := V) p]
  unfold eventMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by by_cases h : B y <;> simp [h]

private theorem draw_bounds (hp : 0 < p) (hp' : p < 1) (B : Draw V → Prop) :
    0 ≤ eventMass p B ∧ eventMass p B ≤ 1 := by
  have hpos (B : Draw V → Prop) : 0 ≤ eventMass p B := by
    apply sum_nonneg
    intro y _
    split
    · exact (drawMass_pos hp hp' y).le
    · exact le_rfl
  exact ⟨hpos B, sub_nonneg.mp ((draw_compl p B) ▸ hpos (fun y => ¬B y))⟩

private theorem gridProb_lower (hp : 0 < p) (hp' : p < 1) (hm : 0 < M)
    (hn : Fintype.card V ≤ M) (G : Grid V M → Prop) (B : Draw V → Prop)
    (h : ∀ c a (s : V ↪ Fin M), G (gridOf c a s) ↔ B (c,a,gridRanks s)) :
    eventMass p B - gridProb p G ≤ (Fintype.card V : ℝ)^2/M := by
  have hsub : gridProb p (fun y => gridNoTies y ∧ G y) ≤ gridProb p G :=
    gridProb_mono hp hp' (fun _ h => h.2)
  rw [gridProb_tiefree p G B h] at hsub
  obtain ⟨h₀,h₁⟩ := draw_bounds hp hp' B
  have hle := (mul_le_mul_of_nonneg_right (grid_tie_bound V M hm hn) h₀).trans
    (mul_le_of_le_one_right (by positivity) h₁)
  linarith

/-- Including all samples, with arbitrary conventions on ties, changes
the mass of every order-dependent event by at most n²/M. -/
theorem gridProb_error (hp : 0 < p) (hp' : p < 1) (hm : 0 < M)
    (hn : Fintype.card V ≤ M) (G : Grid V M → Prop) (B : Draw V → Prop)
    (h : ∀ c a (s : V ↪ Fin M), G (gridOf c a s) ↔ B (c,a,gridRanks s)) :
    |gridProb p G - eventMass p B| ≤ (Fintype.card V : ℝ)^2/M := by
  refine abs_sub_le_iff.mpr ⟨?_, gridProb_lower hp hp' hm hn G B h⟩
  have he := gridProb_lower hp hp' hm hn (fun y => ¬ G y) (fun y => ¬ B y)
    (fun c a s => not_congr (h c a s))
  rw [draw_compl, gridProb_compl p hm] at he
  linarith

theorem gridProb_tendsto (hp : 0 < p) (hp' : p < 1)
    (G : ∀ M, Grid V M → Prop) (B : Draw V → Prop)
    (h : ∀ M c a (s : V ↪ Fin M), G M (gridOf c a s) ↔ B (c,a,gridRanks s)) :
    Tendsto (fun M => gridProb p (G M)) atTop (𝓝 (eventMass p B)) := by
  have hzero : Tendsto (fun M : ℕ => (Fintype.card V : ℝ)^2 / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Fintype.card V),
    hzero.eventually (gt_mem_nhds hε)] with M hm hn he
  rw [Real.dist_eq]
  exact (gridProb_error hp hp' hm hn (G M) B (h M)).trans_lt he

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridMass_total
#print axioms Erdos77Bounds.gridProb_tiefree
#print axioms Erdos77Bounds.gridProb_error
#print axioms Erdos77Bounds.gridProb_tendsto
