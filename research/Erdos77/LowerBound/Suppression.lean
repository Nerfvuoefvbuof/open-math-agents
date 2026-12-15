import StrictBound
import CostCancel

/-!
# From conditional suppression on the grid to a placement estimate
-/

namespace Erdos77Bounds
open Finset Classical Filter Real
open scoped Topology
noncomputable section

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] {s M : ℕ}
    {I : Finset ι} {E : ι → Finset V} {h D H m : ℕ} {S : Finset V} {v : V}
    {f : Pointing (s+1)} {φ : Fin (s+1) → ι} {u : Fin (s+1) → V}
    {c : Fin (s+1) → Bool} {p b : ℝ}

/-- Only tests with distinct labels and support disjoint from the
outside variables are needed. Stability is required only outside. -/
def suppressionEstimate (I : Finset ι) (E : ι → Finset V) (p : ℝ)
    (h D H m : ℕ) : Prop :=
  ∀ (S P : Finset V), P ⊆ S → P.Nonempty → P.card ≤ H*m →
  ∀ s : ℕ, s+1 ≤ H → ∀ L : Finset (Fin (s+1)), ∀ u : Fin (s+1) → V,
    Set.InjOn u L → (∀ x ∈ L, u x ∈ P) →
    ∀ᶠ M : ℕ in atTop,
      (∀ T ⊆ S \ P, stableOn (exp (2/(m:ℝ)^2)) (gridGuardedMass I E p h D H M) T) →
      ∀ y : Grid V M, suppressed I E p h D H m S P y L u (20/m)

theorem Geometry.grid_limit (label : ι → ι → V)
    (G : Geometry E f φ m (leafLabel label f φ) c)
    (hvp : v ∈ placedSupport E φ) (hP : placedSupport E φ ⊆ S)
    (hsize : (placedSupport E φ).card ≤ H*m) (hs : s+1 ≤ H)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 20 ≤ m)
    (hp : 0 < p) (hp1 : p < 1)
    (ih : ∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T)
    (ht : suppressionEstimate I E p h D H m) :
    jointMass I E p h D H S v label f φ ≤
      exp (1/10) * guardedMass I E p h D H (S \ placedSupport E φ) *
        (2 * nodeProduct I E p h m S f φ (leafLabel label f φ) (20/m)) := by
  let P := placedSupport E φ
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hz : scaleZ m < exp (2/(m:ℝ)^2) := by
    apply exp_lt_exp.mpr
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hs' (T) (hT : T ⊆ S \ P) :=
    ih T (Finset.ssubset_of_subset_of_ssubset hT (show S \ P ⊂ S from
      ⟨sdiff_subset,fun hn => (mem_sdiff.mp (hn (hP hvp))).2 hvp⟩))
  have hst := gridGuardedMass_stable I E h D H hp hp1 hz hs'
  have htest := ht S P hP ⟨v,hvp⟩ hsize s hs (freeLeaves f) (leafLabel label f φ)
    G.leaf_inj G.leaf_mem
  have hε : (20:ℝ)/m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hm)
  have hlim := gridCharge_strict_tendsto I E h D H S v label p f φ
  have hlim' := gridGuardedMass_tendsto I E h D H hp hp1 (S \ P)
  apply le_of_tendsto_of_tendsto hlim ((hlim'.const_mul (exp (1/10))).mul_const
    (2 * nodeProduct I E p h m S f φ (leafLabel label f φ) (20/m)))
  filter_upwards [hst,htest,eventually_gt_atTop 0] with M hstab hthin hM
  exact Geometry.strict_bound label G hvp he (by omega) hM hp hp1 hε (hthin hstab)

omit [DecidableEq ι] in
theorem geometry_or_zero (label : ι → ι → V)
    (he : ∀ i ∈ I, (E i).card = m)
    (hlab : ∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j) :
    (∃ c, Geometry E f φ m (leafLabel label f φ) c) ∨
      jointMass I E p h D H S v label f φ = 0 := by
  by_cases hyes : ∃ (M : ℕ) (y : Grid V M), gridPresented I E h D H S v f φ y
  · obtain ⟨_,_,hy⟩ := hyes
    exact Or.inl (geometry_of_grid hy he label hlab)
  right
  have heq (M : ℕ) : strictCharge I E h D H S v label p f φ M = 0 :=
    sum_eq_zero fun y _ => if_neg fun hy => hyes ⟨M,y,hy.2⟩
  exact tendsto_nhds_unique (gridCharge_strict_tendsto I E h D H S v label p f φ)
    (tendsto_const_nhds.congr fun M => (heq M).symm)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.Geometry.grid_limit
