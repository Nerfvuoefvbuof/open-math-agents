import GridEvents

/-!
# Single-coordinate risk for the actual guarded grid experiment

The block bound applies directly to resampling a coordinate under any
distribution dominated by a prescribed multiple of the survivor law.
For the analysis of multiple hits we also record the effect of two
dangerous cliques with a double intersection on a minimal failure.
-/

namespace Erdos77Bounds
open Finset Classical Function Real
noncomputable section

variable {V ι : Type*} [DecidableEq V] {M t : ℕ} {p z : ℝ}
    {I J : Finset ι} {E : ι → Finset V} {h D H : ℕ} {T : Finset V}
    {y : Grid V M}

theorem gridMinimal.pair (hb : gridMinimal I E h D H T y) {A B : Finset V}
    (hA : DangerFamily (allowedCliques I E T) E (gridColor y) (gridWeight y) 1 A)
    (hB : DangerFamily (allowedCliques I E T) E (gridColor y) (gridWeight y) 1 B)
    (hne : A ≠ B) (hN : 2 ≤ (A ∩ B).card) : T = A ∪ B := by
  obtain ⟨i,hi,a,rfl,hda⟩ := hA
  obtain ⟨j,hj,b,rfl,hdb⟩ := hB
  have hsub : E i ∪ E j ⊆ T := union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
  apply Subset.antisymm _ hsub
  by_contra hn
  have hs := hb.2 _ ⟨hsub,hn⟩
  have hi' : i ∈ allowedCliques I E (E i ∪ E j) :=
    mem_filter.mpr ⟨(mem_filter.mp hi).1,subset_union_left⟩
  have hj' : j ∈ allowedCliques I E (E i ∪ E j) :=
    mem_filter.mpr ⟨(mem_filter.mp hj).1,subset_union_right⟩
  have hle := hs.1.2.pair (E i) (E j) ⟨i,hi',a,rfl,hda⟩ ⟨j,hj',b,rfl,hdb⟩ hne
  omega

theorem gridMinimal.cluster_pair (hb : gridMinimal I E h D H T y)
    (hJ : DangerCluster I E (gridColor y) (gridWeight y) J) (hT : T = J.biUnion E)
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J)
    (hne : E i ≠ E j) (hN : 2 ≤ (E i ∩ E j).card) : T = E i ∪ E j := by
  have hd (k : ι) (hk : k ∈ J) :
      DangerFamily (allowedCliques I E T) E (gridColor y) (gridWeight y) 1 (E k) := by
    obtain ⟨b,hb⟩ := hJ.danger k hk
    refine ⟨k,mem_filter.mpr ⟨hJ.valid hk,?_⟩,b,rfl,hb⟩
    rw [hT]
    exact fun x hx => mem_biUnion.mpr ⟨k,hk,hx⟩
  exact hb.pair (hd i hi) (hd j hj) hne hN

def gridRisk (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H : ℕ) (U : Finset V)
    (y : Grid V M) (u : V) : ℝ :=
  ∑ d, if ¬gridSurvives I E h D H U (Function.update y u d) then gridAtom p d else 0

variable [Fintype V]

theorem gridRisk_block_log (I : Finset ι) (E : ι → Finset V) (h D H m : ℕ) (U : Finset V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < M) (h₂ : 2 ≤ H) (hH : 1 + D*(h-1) ≤ H)
    (he : ∀ i ∈ I, (E i).card ≤ m) (hz : 1 ≤ z)
    (hs : ∀ T ⊆ U, stableOn z (gridGuardedMass I E p h D H M) T)
    (μ : Grid V M → ℝ) (draw : V → ℝ) (C η : ℝ) (ht : 0 < t)
    (hμ : ∀ w, 0 ≤ μ w) (htotal : ∑ w, μ w = 1)
    (hd : ∀ u, 0 ≤ draw u) (hdraw : ∑ u, draw u = 1)
    (hη : 0 ≤ η) (hatom : ∀ u, draw u ≤ η) (hC : 0 ≤ C)
    (hchange : ∀ w, μ w ≤ exp C / gridGuardedMass I E p h D H M U *
      (if gridSurvives I E h D H U w then gridMass p w else 0)) :
    (∑ w, μ w * ∑ u, draw u * gridRisk I E p h D H U w u) ≤
      C / t + log z + (t : ℝ) * (↑(H*m) : ℝ) * η + (t.choose 2 : ℝ) * η := by
  let A := gridEvents I E h D H m U hp hp' hm
  have hQ : A.productQ = gridGuardedMass I E p h D H M U :=
    gridEvents_productQ I E h D H m U hp hp' hm h₂ hH he
  have hpos : 0 < A.productQ := hQ.symm ▸ (hs U Subset.rfl).1
  have hμ' (w : Grid V M) : μ w ≤ exp C / A.productQ * A.clearMass w := by
    rw [hQ, SupportedEvents.clearMass,
      gridEvents_allClear I E h D H m U hp hp' hm h₂ hH he]
    exact hchange w
  have hdel (x : Fin t → V) (_ : Function.Injective x) : A.outsideQ x ≤ z^t * A.productQ :=
    gridEvents_deletion I E h D H m U hp hp' hm h₂ hH he hz hs x
  have hb := A.product_block_log (fun _ _ _ => rfl)
    (gridEvents_local I E h D H m U hp hp' hm) μ draw C z η ht hpos
    hμ htotal hd hdraw hη hatom hC hz hμ' hdel
  refine le_trans ?_ hb
  refine sum_le_sum fun w _ => le_of_eq ?_
  by_cases hw : gridSurvives I E h D H U w
  · congr 1
    refine sum_congr rfl fun u _ => ?_
    congr 1
    unfold gridRisk SupportedEvents.risk
    apply sum_congr rfl
    intro d _
    rw [gridEvents_triggers I E h D H m U hp hp' hm h₂ hH he hw]
    split_ifs <;> rfl
  · have hmw := hchange w
    rw [if_neg hw, mul_zero] at hmw
    rw [le_antisymm hmw (hμ w), zero_mul, zero_mul]

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridMinimal.cluster_pair
#print axioms Erdos77Bounds.gridRisk_block_log
