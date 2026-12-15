import Pointed
import TraceSize

/-!
# Relative loss from deleting one coordinate

Separate the mass of exceptional configurations, then count the remaining
failures using bounded, complete traces with all child sizes below h.
The extra index Ψ can carry an independent uniform ordering of leaf choices.
-/

open Finset Classical
namespace Erdos77Bounds
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  (I : Finset ι) (E : ι → Finset V) (h : ℕ) (p : ℝ)
  (aux : Finset V → Draw V → Prop)

def traceAt (S : Finset V) (y : Draw V) (s : ℕ) : Prop :=
  ∃ i ∈ allowedCliques I E S, ∃ b : Bool, ∃ sizes : V → ℕ,
    (∀ x ∈ oppLabels E y.1 i b, sizes x < h ∧
      CanFlip (allowedCliques I E S) E y.1 (drawWeight y) 1 x (sizes x)) ∧
    1 + ∑ x ∈ oppLabels E y.1 i b, sizes x = s ∧
    (h ≤ s ∨ ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x)

def lightOn (D : ℕ) (S : Finset V) : Prop :=
  ∀ y, aux S y → ¬ HeavyDanger (allowedCliques I E S) E y.1 (drawWeight y) 1 D

theorem find_trace {D H : ℕ} (hH : 1 + D * (h-1) ≤ H) {S : Finset V}
    (hl : lightOn I E aux D S) (y : Draw V) (ha : aux S y)
    (hs : ¬ survives I E h aux S y) :
    ∃ i ∈ range H, traceAt I E h S y (i+1) := by
  by_cases hg : LargeTrace (allowedCliques I E S) E y.1 (drawWeight y) 1 h
  · obtain ⟨i,hi,b,sizes,hc,hle,hlim⟩ := hg.bounded (hl y ha)
    rw [add_comm] at hle hlim
    exact ⟨_, mem_range.mpr (hlim.trans hH), i, hi, b, sizes, hc, add_comm _ _, .inl hle⟩
  have ht : TerminalTrace (allowedCliques I E S) E y.1 (drawWeight y) 1 h :=
    Classical.by_contradiction (fun hn => hs ⟨ha,hn,hg⟩)
  obtain ⟨i, hi, b, hall, hterm⟩ := ht
  let sizes (x : V) := if hx : x ∈ oppLabels E y.1 i b then (hall x hx).choose else 0
  have hc : ∀ x ∈ oppLabels E y.1 i b, sizes x < h ∧
      CanFlip (allowedCliques I E S) E y.1 (drawWeight y) 1 x (sizes x) := by
    intro x hx
    simpa only [sizes, dif_pos hx] using (hall x hx).choose_spec
  have hlim := (trace_size_le (hl y ha) hi hc).trans hH
  rw [add_comm] at hlim
  exact ⟨_, mem_range.mpr hlim, i, hi, b, sizes, hc, add_comm _ _, .inr hterm⟩

def exceptionalLoss (S : Finset V) (v : V) (y : Draw V) :=
  if survives I E h aux (S.erase v) y ∧ ¬ aux S y then drawMass p y else 0

def traceLoss (S : Finset V) (v : V) (s : ℕ) (y : Draw V) :=
  if survives I E h aux (S.erase v) y ∧ aux S y ∧ traceAt I E h S y s
    then drawMass p y else 0

theorem cover_loss {D H : ℕ} (hH : 1 + D * (h-1) ≤ H) {S : Finset V}
    (hl : lightOn I E aux D S) (v : V) (hp : 0 < p) (hp1 : p < 1) :
    survivalMass I E h p aux (S.erase v) - survivalMass I E h p aux S ≤
      (∑ y, exceptionalLoss I E h p aux S v y) +
        ∑ i ∈ range H, ∑ y, traceLoss I E h p aux S v (i+1) y := by
  unfold survivalMass
  rw [sum_filter, sum_filter, ← sum_sub_distrib, sum_comm (s := range H), ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hm := (drawMass_pos hp hp1 y).le
  have hzero (i : ℕ) (_ : i ∈ range H) : 0 ≤ traceLoss I E h p aux S v (i+1) y := by
    unfold traceLoss
    split <;> simp [hm]
  have hex : 0 ≤ exceptionalLoss I E h p aux S v y := by
    unfold exceptionalLoss
    split <;> simp [hm]
  by_cases hold : survives I E h aux (S.erase v) y
  · rw [if_pos hold]
    by_cases hnew : survives I E h aux S y
    · rw [if_pos hnew, sub_self]
      exact add_nonneg hex (sum_nonneg hzero)
    rw [if_neg hnew, sub_zero]
    by_cases ha : aux S y
    · obtain ⟨i, hi, hw⟩ := find_trace I E h aux hH hl y ha hnew
      apply le_add_of_nonneg_of_le hex
      apply le_trans _ (single_le_sum hzero hi)
      rw [traceLoss, if_pos ⟨hold,ha,hw⟩]
    · rw [exceptionalLoss, if_pos ⟨hold,ha⟩]
      exact le_add_of_nonneg_right (sum_nonneg hzero)
  · rw [if_neg hold]
    apply le_trans _ (add_nonneg hex (sum_nonneg hzero))
    split <;> simp [hm]

variable (Ψ : Type*) [Fintype Ψ] [Nonempty Ψ]

def withPriority (f : Draw V → ℝ) (x : Draw V × Ψ) := f x.1 / Fintype.card Ψ

theorem withPriority_sum (f : Draw V → ℝ) : (∑ x, withPriority Ψ f x) = ∑ y, f y := by
  have ht : (0 : ℝ) < Fintype.card Ψ := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [withPriority, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end
end Erdos77Bounds

#print axioms Erdos77Bounds.cover_loss
