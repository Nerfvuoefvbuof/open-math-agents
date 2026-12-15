import TraceCover
import LinearTrace
import Reduction

/-!
# The two local mass estimates

Here the auxiliary event is fixed. It excludes heavy dangerous cliques,
multiple intersections and short cycles. The remaining tree estimate is
for one labelled parent map with two pointed vertices. The priorities are
a uniform permutation on pairs of a graph variable and a potential clique.
-/

namespace Erdos77Bounds
open Finset Real Filter
noncomputable section
variable {V ι : Type*} [Fintype V] [DecidableEq V]
  (I : Finset ι) (E : ι → Finset V)
  (p : ℝ) (h D H : ℕ) (m b : ℝ)

def guardOn (S : Finset V) (y : Draw V) : Prop :=
  ¬ HeavyDanger (allowedCliques I E S) E y.1 (drawWeight y) 1 D ∧
    TraceSparse (DangerFamily (allowedCliques I E S) E y.1 (drawWeight y) 1) H

theorem guardOn_empty (he : ∀ i ∈ I, (E i).Nonempty) (y : Draw V) :
    guardOn I E D H ∅ y := by
  have hno (i : ι) (hi : i ∈ allowedCliques I E ∅) : False := by
    obtain ⟨hi',hsub⟩ := mem_filter.mp hi
    obtain ⟨v,hv⟩ := he i hi'
    exact notMem_empty v (hsub hv)
  have hd (F : Finset V)
      (hf : DangerFamily (allowedCliques I E ∅) E y.1 (drawWeight y) 1 F) : False := by
    obtain ⟨i, hi, _⟩ := hf
    exact hno i hi
  refine ⟨fun ⟨i,hi,_⟩ => hno i hi, ?_⟩
  exact ⟨fun A _ hA _ _ => (hd A hA).elim, fun d F _ _ _ hf =>
    (hd (F 0) (hf 0 (Nat.zero_le d))).elim⟩

def guardedMass := survivalMass I E h p (guardOn I E D H)

def rareEstimate : Prop :=
  ∀ S : Finset V, (∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T) →
    ∀ v ∈ S, (∑ y, exceptionalLoss I E h p (guardOn I E D H) S v y) ≤
      1/m^4 * guardedMass I E p h D H (S.erase v)

abbrev Priorities (V ι : Type*) := Equiv.Perm (V × ι)

variable [Fintype ι] [DecidableEq ι]

def pointedEstimate : Prop :=
  ∀ S : Finset V, (∀ T ⊂ S, stableOn (scaleZ m) (guardedMass I E p h D H) T) →
    ∀ v ∈ S, ∀ i ∈ range H, ∃ code : (Draw V × Priorities V ι) →
        Equiv.Perm (Fin (i+1)) → Pointing (i+1),
      ∀ f, labelledMass
        (withPriority (Priorities V ι) (traceLoss I E h p (guardOn I E D H) S v (i+1)))
        code f ≤ perPoint m b (g b) (i+1) f * guardedMass I E p h D H (S.erase v)

theorem local_of_pair (hp : 0 < p) (hp' : p < 1) (hH : 1 + D*(h-1) ≤ H)
    (he : rareEstimate I E p h D H m)
    (ht : pointedEstimate I E p h D H m b) :
    localEstimate m b (g b) H (guardedMass I E p h D H) := by
  intro S ih v hv
  rw [add_mul, sum_mul]
  have hl : lightOn I E (guardOn I E D H) D S := fun _ ha => ha.1
  refine (cover_loss I E h p _ hH hl v hp hp').trans ?_
  apply add_le_add (he S ih v hv)
  apply sum_le_sum
  intro i hi
  obtain ⟨code,hcode⟩ := ht S ih v hv i hi
  have hc := labelledMass_bound _ _ (by omega : 1 ≤ i+1) hcode
  rw [withPriority_sum] at hc
  exact hc

end

/-- Specialization to the clique experiment on n vertices. -/
theorem cliqueStep_of_pair {n k h D H : ℕ} {b p : ℝ}
    (hk : 2 ≤ k) (hp : 0 < p) (hp' : p < 1)
    (hh : 1 ≤ h) (hh' : h ≤ H) (hH : 1+D*(h-1) ≤ H) (hm : H ≤ k.choose 2)
    (he : rareEstimate ((univ : Finset (Fin n)).powersetCard k) pairsIn p h D H (k.choose 2))
    (ht : pointedEstimate ((univ : Finset (Fin n)).powersetCard k) pairsIn p h D H (k.choose 2) b) :
    cliqueStep n k b := by
  have hi : ∀ i ∈ (univ : Finset (Fin n)).powersetCard k, (pairsIn i).Nonempty := by
    intro i hi
    rw [← card_pos, pairsIn_card, (mem_powersetCard.mp hi).2, ← Nat.choose_two_right]
    exact Nat.choose_pos hk
  exact ⟨p, h, H, guardOn _ pairsIn D H, hp, hp', hh, hh', hm,
    guardOn_empty _ _ D H hi, local_of_pair _ _ _ _ _ _ _ _ hp hp' hH he ht⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.local_of_pair
#print axioms Erdos77Bounds.cliqueStep_of_pair
