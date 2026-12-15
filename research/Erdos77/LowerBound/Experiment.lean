import Recolour
import Avoidance
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The finite probability space and the surviving mass

The certificates see only the initial colours, the set of free variables
and the relative order within that set. We may sample a random permutation
independently of the free indicators. Ranks below 1 are free, ranks above
1 are fixed. Every strict order among the free coordinates is equiprobable.
-/

namespace Erdos77Bounds
open Finset

abbrev Draw (V : Type*) := (V → Bool) × (V → Bool) × Equiv.Perm V

variable {V ι : Type*} [Fintype V] [DecidableEq V]

noncomputable def drawWeight (y : Draw V) (v : V) : ℝ :=
  ((Fintype.equivFin V (y.2.2 v)).val : ℝ) / (Fintype.card V + 1 : ℝ) +
    if y.2.1 v then 0 else 2

noncomputable def drawMass (p : ℝ) (y : Draw V) : ℝ :=
  (∏ v : V, (if y.2.1 v then p else 1-p) / 2) / ((Fintype.card V).factorial : ℝ)

omit [DecidableEq V] in
theorem drawWeight_free (y : Draw V) (v : V) :
    drawWeight y v ≤ 1 ↔ y.2.1 v = true := by
  have hv : ((Fintype.equivFin V (y.2.2 v)).val : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.equivFin V (y.2.2 v)).isLt
  unfold drawWeight
  split
  · rename_i h
    simp only [h, iff_true, add_zero]
    exact (div_le_one (by positivity : 0 < (Fintype.card V : ℝ)+1)).mpr (by linarith)
  · rename_i h
    apply iff_of_false _ h
    have : 0 ≤ ((Fintype.equivFin V (y.2.2 v)).val : ℝ) / (Fintype.card V + 1 : ℝ) :=
      by positivity
    linarith

omit [DecidableEq V] in
theorem drawMass_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (y : Draw V) : 0 < drawMass p y := by
  apply div_pos _ (by positivity)
  apply prod_pos
  intro v _
  split <;> linarith

def allowedCliques (I : Finset ι) (E : ι → Finset V) (S : Finset V) :=
  I.filter (fun i => E i ⊆ S)

def survives (I : Finset ι) (E : ι → Finset V) (h : ℕ)
    (aux : Finset V → Draw V → Prop) (S : Finset V) (y : Draw V) : Prop :=
  aux S y ∧
    ¬ TerminalTrace (allowedCliques I E S) E y.1 (drawWeight y) 1 h ∧
    ¬ LargeTrace (allowedCliques I E S) E y.1 (drawWeight y) 1 h

noncomputable def survivalMass (I : Finset ι) (E : ι → Finset V) (h : ℕ)
    (p : ℝ) (aux : Finset V → Draw V → Prop) (S : Finset V) : ℝ := by
  classical
  exact ∑ y ∈ univ.filter (survives I E h aux S), drawMass p y

theorem survival_empty {I : Finset ι} {E : ι → Finset V} {h : ℕ}
    {p : ℝ} {aux : Finset V → Draw V → Prop} (hi : ∀ i ∈ I, (E i).Nonempty)
    (hp : 0 < p) (hp1 : p < 1) (haux : ∀ y, aux ∅ y) :
    0 < survivalMass I E h p aux ∅ := by
  classical
  let y : Draw V := (fun _ => false, fun _ => false, Equiv.refl _)
  have hempty (i : ι) (hx : i ∈ allowedCliques I E ∅) : False := by
    obtain ⟨hI, hsub⟩ := mem_filter.mp hx
    obtain ⟨v, hv⟩ := hi i hI
    exact notMem_empty v (hsub hv)
  have hs : survives I E h aux ∅ y :=
    ⟨haux y, fun ⟨i,hx,_⟩ => hempty i hx, fun ⟨i,hx,_⟩ => hempty i hx⟩
  apply sum_pos (fun v _ => drawMass_pos hp hp1 v)
  exact ⟨y, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

theorem survival_colouring {I : Finset ι} {E : ι → Finset V} {h : ℕ}
    {p : ℝ} {aux : Finset V → Draw V → Prop}
    (hs : 0 < survivalMass I E h p aux univ) :
    ∃ d : V → Bool, ∀ i ∈ I, ¬ ∃ b : Bool, ∀ x ∈ E i, d x = b := by
  classical
  unfold survivalMass at hs
  obtain ⟨y, hy, _⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  have ha := (mem_filter.mp hy).2
  unfold survives at ha
  have hh : allowedCliques I E univ = I := filter_true_of_mem (fun i _ => subset_univ _)
  rw [hh] at ha
  obtain ⟨d, hd⟩ := colour_of_no_traces ha.2.1 ha.2.2
  refine ⟨d, ?_⟩
  rintro i hi ⟨b, hb⟩
  obtain ⟨x, hx, hne⟩ := hd i hi b
  exact hne (hb x hx)

end Erdos77Bounds

#print axioms Erdos77Bounds.survival_colouring
#print axioms Erdos77Bounds.survival_empty
