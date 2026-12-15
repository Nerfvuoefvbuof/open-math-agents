import PriorityCharge
import GridSurvival

/-!
# Passing the priority-averaged bound to independent grid weights

Both the labelled trace and the numbers of successful leaf alternatives
depend only on the colours, the free indicators and the comparisons
between weights. Ties have probability at most |V|²/M on a grid of
size M. This bounds the error for any statistic valued in [0,1].
-/

namespace Erdos77Bounds
open Finset Classical Filter
open scoped Topology
noncomputable section

variable {V ι α : Type*} [DecidableEq V] {I : Finset ι} {E : ι → Finset V}
  {c : V → Bool} {w w' : V → ℝ} {i : ι} {b : Bool} {P : Finset V}

/-- Change the numerical scores while preserving the tests in a trace. -/
def EncodedTrace.orderTransfer (T : EncodedTrace α I E c w 1 i b P)
    (hf : ∀ x, w x ≤ 1 ↔ w' x ≤ 1)
    (hw : ∀ x z, w x ≤ w z ↔ w' x ≤ w' z) :
    EncodedTrace α I E c w' 1 i b P where
  root := T.root
  φ := T.φ
  par := T.par
  col := T.col
  depth := T.depth
  rootIdx := T.rootIdx
  rootCol := T.rootCol
  rootPar := T.rootPar
  decrease := T.decrease
  assigned := T.assigned
  cover := T.cover
  attach := by
    intro a ha
    obtain ⟨x,hx,hs,hc⟩ := T.attach a ha
    exact ⟨x,hx,⟨hs.valid,hs.mem,(hf x).mp hs.free,
      fun z hz hcz => (hw x z).mp (hs.least z hz hcz)⟩,hc⟩
  children := T.children
  disjoint := T.disjoint

omit [DecidableEq V] in
theorem LeafChoice.orderTransfer {x : V} (h : LeafChoice I E c w 1 i x)
    (hf : ∀ x, w x ≤ 1 ↔ w' x ≤ 1)
    (hw : ∀ x z, w x ≤ w z ↔ w' x ≤ w' z) :
    LeafChoice I E c w' 1 i x :=
  ⟨h.valid,h.mem,(hf x).mp h.free,h.mono,fun z hz => (hw x z).mp (h.least z hz)⟩

variable [Fintype V] {p : ℝ} {M s : ℕ}

private theorem gridSum_lower (hp : 0 < p) (hp1 : p < 1)
    (hm : 0 < M) (hn : Fintype.card V ≤ M)
    (G : Grid V M → ℝ) (B : Draw V → ℝ)
    (hG : ∀ y, 0 ≤ G y) (hB : ∀ y, 0 ≤ B y ∧ B y ≤ 1)
    (h : ∀ c a (u : V ↪ Fin M), G (gridOf c a u) = B (c,a,gridRanks u)) :
    (∑ y, drawMass p y * B y) - ∑ y, gridMass p y * G y ≤
      (Fintype.card V : ℝ)^2 / M := by
  have h₀ : 0 ≤ ∑ y, drawMass p y * B y :=
    sum_nonneg fun y _ => mul_nonneg (drawMass_pos hp hp1 y).le (hB y).1
  have h₁ : (∑ y, drawMass p y * B y) ≤ 1 := by
    exact (sum_le_sum fun y _ =>
      mul_le_of_le_one_right (drawMass_pos hp hp1 y).le (hB y).2).trans_eq (drawMass_total p)
  have hsub : (∑ y, if gridNoTies y then gridMass p y * G y else 0) ≤
      ∑ y, gridMass p y * G y := by
    apply sum_le_sum
    intro y _
    split
    · exact le_rfl
    exact mul_nonneg (gridMass_nonneg hp hp1 y) (hG y)
  rw [gridSum_tiefree p G B h] at hsub
  have hle := (mul_le_mul_of_nonneg_right (grid_tie_bound V M hm hn) h₀).trans
    (mul_le_of_le_one_right (by positivity) h₁)
  linarith

/-- Transfer a bounded real statistic from permutation ranks to the grid. -/
theorem gridSum_error (hp : 0 < p) (hp1 : p < 1)
    (hm : 0 < M) (hn : Fintype.card V ≤ M)
    (G : Grid V M → ℝ) (B : Draw V → ℝ)
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) (hB : ∀ y, 0 ≤ B y ∧ B y ≤ 1)
    (h : ∀ c a (u : V ↪ Fin M), G (gridOf c a u) = B (c,a,gridRanks u)) :
    |(∑ y, gridMass p y * G y) - ∑ y, drawMass p y * B y| ≤
      (Fintype.card V : ℝ)^2 / M := by
  refine abs_sub_le_iff.mpr ⟨?_, gridSum_lower hp hp1 hm hn G B (fun y => (hG y).1) hB h⟩
  have hh := gridSum_lower hp hp1 hm hn (fun y => 1-G y) (fun y => 1-B y)
    (fun y => sub_nonneg.mpr (hG y).2)
    (fun y => ⟨sub_nonneg.mpr (hB y).2, sub_le_self 1 (hB y).1⟩)
    (fun c a u => congrArg (fun z => 1-z) (h c a u))
  simp only [mul_sub, mul_one, sum_sub_distrib, drawMass_total, gridMass_total p hm] at hh
  linarith

variable (I : Finset ι) (E : ι → Finset V) (h D H : ℕ) (S : Finset V) (v : V)
  (label : ι → ι → V)

def gridPresented (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (y : Grid V M) : Prop :=
  gridSurvives I E h D H (S.erase v) y ∧
  ∃ i b P, ∃ T : EncodedTrace (Fin (s+1)) (allowedCliques I E S) E
      (gridColor y) (gridWeight y) 1 i b P,
    T.φ = φ ∧ T.root = f.1 ∧ T.par = decodeParent f ∧
    (s+1 < h → ∀ x ∈ E i, gridColor y x = b → 1 < gridWeight y x)

def gridSuccessfulLeaves (y : Grid V M) (x : V) : Finset ι :=
  (allowedCliques I E S).filter fun i =>
    LeafChoice (allowedCliques I E S) E (gridColor y) (gridWeight y) 1 i x

def gridCharge (p : ℝ) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (M : ℕ) : ℝ :=
  ∑ y : Grid V M, if gridPresented I E h D H S v f φ y then
    gridMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
      (1 : ℝ) / (gridSuccessfulLeaves I E S y (leafLabel label f φ a)).card
  else 0

omit [DecidableEq V] in
private theorem gridFree_draw_iff (c a : V → Bool) (u : V ↪ Fin M) (x : V) :
    gridWeight (gridOf c a u) x ≤ 1 ↔ drawWeight (c,a,gridRanks u) x ≤ 1 := by
  rw [gridWeight_free, drawWeight_free]
  rfl

theorem gridPresented_draw (f : Pointing (s+1)) (φ : Fin (s+1) → ι)
    (c a : V → Bool) (u : V ↪ Fin M) :
    gridPresented I E h D H S v f φ (gridOf c a u) ↔
      rawPresented I E h D H S v f φ (c,a,gridRanks u) := by
  have hf := gridFree_draw_iff c a u
  have hw := gridWeight_le_draw c a u
  unfold gridPresented rawPresented
  rw [gridSurvives_draw]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨j,b,P,T,hφ,hr,hpar,ht⟩
    refine ⟨j,b,P,T.orderTransfer hf hw,hφ,hr,hpar,fun hs x hx hc => ?_⟩
    exact lt_of_not_ge fun hle => (ht hs x hx hc).not_ge ((hf x).mpr hle)
  · rintro ⟨j,b,P,T,hφ,hr,hpar,ht⟩
    refine ⟨j,b,P,T.orderTransfer (fun x => (hf x).symm) (fun x z => (hw x z).symm),
      hφ,hr,hpar,fun hs x hx hc => ?_⟩
    exact lt_of_not_ge fun hle => (ht hs x hx hc).not_ge ((hf x).mp hle)

theorem gridSuccessfulLeaves_draw (c a : V → Bool) (u : V ↪ Fin M) (x : V) :
    gridSuccessfulLeaves I E S (gridOf c a u) x =
      successfulLeaves I E S (c,a,gridRanks u) x := by
  have hf := gridFree_draw_iff c a u
  have hw := gridWeight_le_draw c a u
  apply filter_congr
  intro j _
  exact ⟨fun h => h.orderTransfer hf hw,
    fun h => h.orderTransfer (fun x => (hf x).symm) (fun x z => (hw x z).symm)⟩

private theorem priority_product_bounds {β : Type*} (L : Finset β) (k : β → ℕ)
    (A : Prop) [Decidable A] :
    0 ≤ (if A then ∏ a ∈ L, (1 : ℝ) / k a else 0) ∧
      (if A then ∏ a ∈ L, (1 : ℝ) / k a else 0) ≤ 1 := by
  split
  · have hpos (a : β) (_ : a ∈ L) : 0 ≤ (1 : ℝ) / k a := by positivity
    refine ⟨prod_nonneg hpos, prod_le_one hpos fun a _ => ?_⟩
    by_cases he : k a = 0
    · simp [he]
    have hle : (1:ℝ) ≤ k a := by exact_mod_cast (show 1 ≤ k a by omega)
    exact div_le_self zero_le_one hle
  · exact ⟨le_rfl,zero_le_one⟩

theorem gridCharge_error (hp : 0 < p) (hp1 : p < 1) (hm : 0 < M)
    (hn : Fintype.card V ≤ M) (f : Pointing (s+1)) (φ : Fin (s+1) → ι) :
    |gridCharge I E h D H S v label p f φ M -
      ∑ y, if rawPresented I E h D H S v f φ y then
        drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
          (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
      else 0| ≤ (Fintype.card V : ℝ)^2 / M := by
  let L := (parentLeaves f.1 (decodeParent f)).erase f.2.1
  let kG (y : Grid V M) (a : Fin (s+1)) :=
    (gridSuccessfulLeaves I E S y (leafLabel label f φ a)).card
  let kB (y : Draw V) (a : Fin (s+1)) :=
    (successfulLeaves I E S y (leafLabel label f φ a)).card
  have he := gridSum_error hp hp1 hm hn
    (fun y => if gridPresented I E h D H S v f φ y then ∏ a ∈ L, (1:ℝ)/kG y a else 0)
    (fun y => if rawPresented I E h D H S v f φ y then ∏ a ∈ L, (1:ℝ)/kB y a else 0)
    (fun y => priority_product_bounds L (kG y) _)
    (fun y => priority_product_bounds L (kB y) _)
    (fun c a u => by simp only [gridPresented_draw, kG, kB, gridSuccessfulLeaves_draw])
  simpa only [gridCharge, L, kG, kB, mul_ite, mul_zero] using he

theorem gridCharge_tendsto (hp : 0 < p) (hp1 : p < 1)
    (f : Pointing (s+1)) (φ : Fin (s+1) → ι) :
    Tendsto (gridCharge I E h D H S v label p f φ) atTop
      (𝓝 (∑ y, if rawPresented I E h D H S v f φ y then
        drawMass p y * ∏ a ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
          (1 : ℝ) / (successfulLeaves I E S y (leafLabel label f φ a)).card
      else 0)) := by
  have hzero : Tendsto (fun M : ℕ => (Fintype.card V : ℝ)^2 / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Fintype.card V),
    hzero.eventually (gt_mem_nhds hε)] with M hm hn he
  rw [Real.dist_eq]
  exact (gridCharge_error I E h D H S v label hp hp1 hm hn f φ).trans_lt he

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridSum_error
#print axioms Erdos77Bounds.gridCharge_tendsto
