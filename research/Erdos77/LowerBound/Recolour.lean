import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push

/-!
# Recolouring by finite certificates

An indexed hyperedge E i represents the graph edges of a clique. Initial
colours are Boolean. A certificate for a flip records a root hyperedge and
one smaller certificate at each initially opposite variable. Its size is
the number of occurrences, with multiplicity. Thus the definition allows
different branches to use the same hyperedge.

We flip all variables having a small certificate. Avoiding a terminal
root and a large root with small children ensures this colouring works.
The argument allows ties between weights.
-/

namespace Erdos77Bounds

open Finset

variable {V ι : Type*}

/-- Variables of the hyperedge whose initial colour differs from b. -/
def oppLabels (E : ι → Finset V) (c : V → Bool) (i : ι) (b : Bool) : Finset V :=
  (E i).filter (fun x => c x ≠ b)

/-- A complete certificate for flipping x, with s occurrences. -/
inductive CanFlip (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) : V → ℕ → Prop where
  | step (i : ι) (b : Bool) (x : V) (sizes : V → ℕ)
      (hi : i ∈ I) (hx : x ∈ E i) (hc : c x = b) (hw : w x ≤ p)
      (hmin : ∀ y ∈ E i, c y = b → w x ≤ w y)
      (children : ∀ y ∈ oppLabels E c i b, CanFlip I E c w p y (sizes y)) :
      CanFlip I E c w p x (1 + ∑ y ∈ oppLabels E c i b, sizes y)

/-- Variables to be recoloured, using the strict cutoff h. -/
def SmallFlip (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (h : ℕ) (x : V) : Prop :=
  ∃ s < h, CanFlip I E c w p x s

/-- A root whose opposite variables have small certificates but which
has no free variable of its own initial colour. -/
def TerminalTrace (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (h : ℕ) : Prop :=
  ∃ i ∈ I, ∃ b : Bool, (∀ y ∈ oppLabels E c i b, SmallFlip I E c w p h y) ∧
    ∀ x ∈ E i, c x = b → p < w x

/-- A large root all of whose children have small certificates. There
is no minimum-weight condition at the root itself. -/
def LargeTrace (I : Finset ι) (E : ι → Finset V) (c : V → Bool)
    (w : V → ℝ) (p : ℝ) (h : ℕ) : Prop :=
  ∃ i ∈ I, ∃ b : Bool, ∃ sizes : V → ℕ,
    (∀ y ∈ oppLabels E c i b, sizes y < h ∧ CanFlip I E c w p y (sizes y)) ∧
    h ≤ 1 + ∑ y ∈ oppLabels E c i b, sizes y

variable {I : Finset ι} {E : ι → Finset V} {c : V → Bool}
  {w : V → ℝ} {p : ℝ} {h s : ℕ} {x : V}

theorem CanFlip.free (hf : CanFlip I E c w p x s) : w x ≤ p := by
  cases hf with
  | step _ _ _ _ _ _ _ hw _ _ => exact hw

theorem CanFlip.positive (hf : CanFlip I E c w p x s) : 0 < s := by
  cases hf with
  | step => exact Nat.add_pos_left Nat.one_pos _

theorem SmallFlip.free (hf : SmallFlip I E c w p h x) : w x ≤ p := by
  obtain ⟨_, _, hs⟩ := hf
  exact hs.free

/-- Closure alone suffices. If all opposite variables are flipped, one
variable initially agreeing with the prescribed colour is flipped too. -/
theorem colour_of_closure (forced : V → Prop)
    (hclosed : ∀ i ∈ I, ∀ b : Bool, (∀ y ∈ oppLabels E c i b, forced y) →
      ∃ x ∈ E i, c x = b ∧ forced x) :
    ∃ d : V → Bool, ∀ i ∈ I, ∀ b : Bool, ∃ x ∈ E i, d x ≠ b := by
  classical
  let d : V → Bool := fun y => if forced y then !(c y) else c y
  refine ⟨d, fun i hi b => ?_⟩
  by_contra! hmono
  have hall : ∀ y ∈ oppLabels E c i b, forced y := by
    intro y hy
    obtain ⟨hyE, hyc⟩ := mem_filter.mp hy
    by_contra hn
    exact hyc (by simpa [d, hn] using hmono y hyE)
  obtain ⟨y, hy, hyc, hyf⟩ := hclosed i hi b hall
  have he := hmono y hy
  cases b <;> simp [d, hyc, hyf] at he

/-- Excluding the two trace types makes the small certificates closed.
Pick a minimum-weight variable among the initially agreeing ones. -/
theorem smallFlip_closed (hterm : ¬ TerminalTrace I E c w p h)
    (hlarge : ¬ LargeTrace I E c w p h) (i : ι) (hi : i ∈ I) (b : Bool)
    (hall : ∀ y ∈ oppLabels E c i b, SmallFlip I E c w p h y) :
    ∃ x ∈ E i, c x = b ∧ SmallFlip I E c w p h x := by
  classical
  have hf : ∃ z ∈ E i, c z = b ∧ w z ≤ p := by
    by_contra! hn
    exact hterm ⟨i, hi, b, hall, hn⟩
  obtain ⟨z, hz, hzc, hzw⟩ := hf
  let same := (E i).filter (fun y => c y = b)
  have hz' : z ∈ same := mem_filter.mpr ⟨hz, hzc⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image same w ⟨z, hz'⟩
  obtain ⟨hxE, hxc⟩ := mem_filter.mp hx
  let sizes : V → ℕ := fun y =>
    if hy : y ∈ oppLabels E c i b then Classical.choose (hall y hy) else 0
  have hs : ∀ y ∈ oppLabels E c i b,
      sizes y < h ∧ CanFlip I E c w p y (sizes y) := by
    intro y hy
    simp only [sizes, dif_pos hy]
    exact Classical.choose_spec (hall y hy)
  have ht : 1 + ∑ y ∈ oppLabels E c i b, sizes y < h :=
    lt_of_not_ge fun hge => hlarge ⟨i, hi, b, sizes, hs, hge⟩
  refine ⟨x, hxE, hxc, _, ht, CanFlip.step i b x sizes hi hxE hxc
    ((hmin z hz').trans hzw) ?_ ?_⟩
  · exact fun y hy hcy => hmin y (mem_filter.mpr ⟨hy, hcy⟩)
  · exact fun y hy => (hs y hy).2

/-- Simultaneously flipping all variables with small certificates yields
a proper two-colouring of the indexed hypergraph. -/
theorem colour_of_no_traces (hterm : ¬ TerminalTrace I E c w p h)
    (hlarge : ¬ LargeTrace I E c w p h) :
    ∃ d : V → Bool, ∀ i ∈ I, ∀ b : Bool, ∃ x ∈ E i, d x ≠ b :=
  colour_of_closure (SmallFlip I E c w p h) (smallFlip_closed hterm hlarge)

end Erdos77Bounds

#print axioms Erdos77Bounds.colour_of_closure
#print axioms Erdos77Bounds.smallFlip_closed
#print axioms Erdos77Bounds.colour_of_no_traces
