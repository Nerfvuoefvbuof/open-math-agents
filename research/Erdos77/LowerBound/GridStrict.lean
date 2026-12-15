import GridCharge

/-!
# The tie-free part of the placement charge

With no score ties the grid distribution agrees exactly with a
uniform rank permutation after normalization. The tie-free part of
the charge therefore has the same limit as the whole grid charge.
-/

namespace Erdos77Bounds
open Finset Classical Filter
open scoped Topology
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  (I : Finset ι) (E : ι → Finset V) (h D H : ℕ) (S : Finset V) (v : V)
  (label : ι → ι → V) {p : ℝ} {s : ℕ}

def strictCharge (p : ℝ) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (M : ℕ) : ℝ :=
  ∑ y : Grid V M, if gridNoTies y ∧ gridPresented I E h D H S v f φ y then
    gridMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
      (1 : ℝ) / (gridSuccessfulLeaves I E S y (leafLabel label f φ a)).card
  else 0

theorem gridCharge_tiefree (p : ℝ) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (M : ℕ) :
    strictCharge I E h D H S v label p f φ M =
      (Fintype.card (V ↪ Fin M) : ℝ) / Fintype.card (V → Fin M) *
        ∑ y, if rawPresented I E h D H S v f φ y then
          drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
            (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
        else 0 := by
  let L := (parentLeaves f.1 (decodeParent f)).erase f.2.1
  let kG (y : Grid V M) (a : Fin (s+1)) :=
    (gridSuccessfulLeaves I E S y (leafLabel label f φ a)).card
  let kB (y : Draw V) (a : Fin (s+1)) :=
    (successfulLeaves I E S y (leafLabel label f φ a)).card
  have he := gridSum_tiefree (V := V) (M := M) p
    (fun y => if gridPresented I E h D H S v f φ y then ∏ a ∈ L, (1:ℝ)/kG y a else 0)
    (fun y => if rawPresented I E h D H S v f φ y then ∏ a ∈ L, (1:ℝ)/kB y a else 0)
    (fun c a u => by simp only [gridPresented_draw, kG, kB, gridSuccessfulLeaves_draw])
  simp only [mul_ite, mul_zero, L, kG, kB] at he
  refine Eq.trans ?_ he
  unfold strictCharge
  apply sum_congr rfl
  intro y _
  by_cases hy : gridNoTies y <;> simp [hy]

private theorem grid_tiefree_tendsto (V : Type*) [Fintype V] [DecidableEq V] :
    Tendsto (fun M : ℕ => (Fintype.card (V ↪ Fin M) : ℝ) / Fintype.card (V → Fin M))
      atTop (𝓝 1) := by
  have hzero : Tendsto (fun M : ℕ => (Fintype.card V : ℝ)^2 / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Fintype.card V),
    hzero.eventually (gt_mem_nhds hε)] with M hm hn he
  have hc : Fintype.card (V ↪ Fin M) ≤ Fintype.card (V → Fin M) :=
    Fintype.card_le_of_injective (fun f : V ↪ Fin M => (f : V → Fin M))
      (fun f g h => Function.Embedding.ext fun x => congrFun h x)
  have hpos : (0:ℝ) < Fintype.card (V → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    positivity
  have hle := (div_le_one hpos).mpr (Nat.cast_le.mpr hc)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  exact (grid_tie_bound V M hm hn).trans_lt he

/-- Tie-free scores suffice for the asymptotic grid calculation. -/
theorem gridCharge_strict_tendsto (p : ℝ) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) :
    Tendsto (strictCharge I E h D H S v label p f φ) atTop
      (𝓝 (∑ y, if rawPresented I E h D H S v f φ y then
        drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
          (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
      else 0)) := by
  let C := ∑ y, if rawPresented I E h D H S v f φ y then
    drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
      (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
    else 0
  have ht := (grid_tiefree_tendsto V).mul_const C
  rw [one_mul] at ht
  exact ht.congr (fun M => (gridCharge_tiefree I E h D H S v label p f φ M).symm)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridCharge_tiefree
#print axioms Erdos77Bounds.gridCharge_strict_tendsto
