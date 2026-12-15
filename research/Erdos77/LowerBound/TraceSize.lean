import Recolour
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Restricting the sizes of recolouring certificates

A dangerous hyperedge has all its non-free variables of a common
initial colour. Excluding dangerous hyperedges with many free variables
bounds the number of children of each certificate node. This reduces
the terminal and large obstructions to a finite range of sizes.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*}

/-- The non-free variables have initial colour b. -/
def Dangerous (E : ι → Finset V) (c : V → Bool) (w : V → ℝ) (p : ℝ)
    (i : ι) (b : Bool) : Prop :=
  ∀ x ∈ E i, p < w x → c x = b

/-- A dangerous hyperedge with at least D free variables. -/
def HeavyDanger (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (D : ℕ) : Prop :=
  ∃ i ∈ I, ∃ b : Bool, Dangerous E c w p i b ∧
    D ≤ ((E i).filter fun x => w x ≤ p).card

/-- A terminal certificate with fewer than h occurrences in total. -/
def ShortTerminal (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (h : ℕ) : Prop :=
  ∃ i ∈ I, ∃ b : Bool, ∃ sizes : V → ℕ,
    (∀ y ∈ oppLabels E c i b, CanFlip I E c w p y (sizes y)) ∧
    1 + ∑ y ∈ oppLabels E c i b, sizes y < h ∧
    ∀ x ∈ E i, c x = b → p < w x

/-- A root with small children and between h and 1 + D(h-1) occurrences. -/
def BoundedLarge (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (h D : ℕ) : Prop :=
  ∃ i ∈ I, ∃ b : Bool, ∃ sizes : V → ℕ,
    (∀ y ∈ oppLabels E c i b, sizes y < h ∧ CanFlip I E c w p y (sizes y)) ∧
    h ≤ 1 + ∑ y ∈ oppLabels E c i b, sizes y ∧
    1 + ∑ y ∈ oppLabels E c i b, sizes y ≤ 1 + D * (h-1)

variable {I : Finset ι} {E : ι → Finset V} {c : V → Bool}
  {w : V → ℝ} {p : ℝ} {h D : ℕ} {i : ι} {b : Bool} {sizes : V → ℕ}

theorem dangerous_iff_opp_free :
    Dangerous E c w p i b ↔ ∀ y ∈ oppLabels E c i b, w y ≤ p := by
  constructor
  · intro hd y hy
    obtain ⟨hyE, hyc⟩ := mem_filter.mp hy
    exact le_of_not_gt fun hyw => hyc (hd y hyE hyw)
  · intro hf y hy hyw
    by_contra h
    exact hyw.not_ge (hf y (mem_filter.mpr ⟨hy, h⟩))

theorem dangerous_of_children
    (hc : ∀ y ∈ oppLabels E c i b, CanFlip I E c w p y (sizes y)) :
    Dangerous E c w p i b :=
  dangerous_iff_opp_free.mpr (fun y hy => (hc y hy).free)

theorem child_count_lt (hheavy : ¬ HeavyDanger I E c w p D) (hi : i ∈ I)
    (hd : Dangerous E c w p i b) : (oppLabels E c i b).card < D := by
  have hsub : oppLabels E c i b ⊆ (E i).filter fun x => w x ≤ p := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1, dangerous_iff_opp_free.mp hd y hy⟩
  exact lt_of_not_ge fun hge =>
    hheavy ⟨i, hi, b, hd, hge.trans (card_le_card hsub)⟩

/-- An occurrence count, allowing repetitions anywhere in the tree. -/
theorem trace_size_le (hheavy : ¬ HeavyDanger I E c w p D) (hi : i ∈ I)
    (hc : ∀ y ∈ oppLabels E c i b, sizes y < h ∧ CanFlip I E c w p y (sizes y)) :
    1 + ∑ y ∈ oppLabels E c i b, sizes y ≤ 1 + D * (h-1) := by
  have hd := dangerous_of_children (sizes := sizes) (fun y hy => (hc y hy).2)
  have hcnt := child_count_lt hheavy hi hd
  refine Nat.add_le_add_left ?_ 1
  calc
    _ ≤ ∑ _y ∈ oppLabels E c i b, (h-1) := by
      exact sum_le_sum fun y hy => Nat.le_sub_one_of_lt (hc y hy).1
    _ = (oppLabels E c i b).card * (h-1) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcnt.le

theorem LargeTrace.bounded (ht : LargeTrace I E c w p h)
    (hheavy : ¬ HeavyDanger I E c w p D) : BoundedLarge I E c w p h D := by
  obtain ⟨i, hi, b, sizes, hc, hs⟩ := ht
  exact ⟨i, hi, b, sizes, hc, hs, trace_size_le hheavy hi hc⟩

theorem TerminalTrace.short (ht : TerminalTrace I E c w p h)
    (hlarge : ¬ LargeTrace I E c w p h) : ShortTerminal I E c w p h := by
  classical
  obtain ⟨i, hi, b, hall, hterm⟩ := ht
  let sizes : V → ℕ := fun y =>
    if hy : y ∈ oppLabels E c i b then Classical.choose (hall y hy) else 0
  have hs : ∀ y ∈ oppLabels E c i b,
      sizes y < h ∧ CanFlip I E c w p y (sizes y) := by
    intro y hy
    simp only [sizes, dif_pos hy]
    exact Classical.choose_spec (hall y hy)
  refine ⟨i, hi, b, sizes, fun y hy => (hs y hy).2, ?_, hterm⟩
  exact lt_of_not_ge fun hge => hlarge ⟨i, hi, b, sizes, hs, hge⟩

/-- It suffices to exclude the heavy dangerous hyperedges and the two
bounded ranges of certificate sizes. -/
theorem colour_of_no_bounded_traces (hheavy : ¬ HeavyDanger I E c w p D)
    (hshort : ¬ ShortTerminal I E c w p h) (hbig : ¬ BoundedLarge I E c w p h D) :
    ∃ d : V → Bool, ∀ i ∈ I, ∀ b : Bool, ∃ x ∈ E i, d x ≠ b := by
  have hlarge : ¬ LargeTrace I E c w p h := fun ht => hbig (ht.bounded hheavy)
  exact colour_of_no_traces (fun ht => hshort (ht.short hlarge)) hlarge

end Erdos77Bounds

#print axioms Erdos77Bounds.trace_size_le
#print axioms Erdos77Bounds.colour_of_no_bounded_traces
