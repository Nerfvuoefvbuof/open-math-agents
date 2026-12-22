/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Link neighborhoods and a finite VC dimension criterion
@Nerfvuoefvbuof with Codex

Partial result. The asymptotic parameter choice is in Traces.md.
-/
import Erdos161Traces
import Mathlib.Combinatorics.SetFamily.Shatter

open Finset Transfer161 Local161 Rows161 Trace161
open scoped Classical
namespace LinkVC161

variable {n d m r L B t a K D : ℕ}

/-- The restriction of a set family to S. -/
def traceFamily {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (S : Finset α) :=
  F.image fun U => S ∩ U

def count (l D : ℕ) := ∑ i ∈ range (D+1), l.choose i

/-- The bound depends on the number of anchors, not the order of the host. -/
lemma restrict_count {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {S : Finset α} {l : ℕ} (hd : F.vcDim ≤ D) (hs : S.card ≤ l) :
    (traceFamily F S).card ≤ count l D := by
  let G := traceFamily F S
  have incl : G.shatterer ⊆ (range (D+1)).biUnion (fun i => S.powersetCard i) := by
    intro W hW
    have hw : G.Shatters W := mem_shatterer.mp hW
    obtain ⟨V,hV,hWV⟩ := hw.exists_superset
    obtain ⟨U,_,rfl⟩ := mem_image.mp hV
    have hws : W ⊆ S := hWV.trans inter_subset_left
    have orig : F.Shatters W := by
      intro T hT
      obtain ⟨V,hV,he⟩ := hw hT
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hV
      rw [← inter_assoc, inter_eq_left.mpr hws] at he
      exact ⟨U,hu,he⟩
    exact mem_biUnion.mpr ⟨W.card,mem_range.mpr
      (Nat.lt_succ_of_le (orig.card_le_vcDim.trans hd)),mem_powersetCard.mpr ⟨hws,rfl⟩⟩
  refine (card_le_card_shatterer G).trans ((card_le_card incl).trans (card_biUnion_le.trans ?_))
  exact sum_le_sum fun i _ => by rw [card_powersetCard]; exact Nat.choose_le_choose i hs

/-- Red means true. Use false for non-triples to obtain ordinary open neighborhoods. -/
def neighborhoods (c : Col n) (z : Fin n) : Finset (Finset (Fin n)) :=
  univ.image fun y : Fin n => univ.filter fun w : Fin n => c {w,y,z} = true

lemma patterns {l : ℕ} (c : Col n) (hd : ∀ z, (neighborhoods c z).vcDim ≤ D) :
    Low c l (count l D) := by
  intro S hs z
  let G := traceFamily (neighborhoods c z) S
  let v := fun U : Finset (Fin n) => fun w : ↥S => decide (w.val ∈ U)
  refine le_trans (b := (G.image v).card) (card_le_card ?_)
    (card_image_le.trans (restrict_count (hd z) hs))
  intro p hp
  obtain ⟨y,_,rfl⟩ := mem_image.mp hp
  let U := univ.filter fun w : Fin n => c {w,y,z} = true
  have hu : U ∈ neighborhoods c z := mem_image.mpr ⟨y,mem_univ _,rfl⟩
  refine mem_image.mpr ⟨S ∩ U,mem_image.mpr ⟨U,hu,rfl⟩,?_⟩
  funext w
  simp [v,U,w.property]

theorem interval (c : Col n) (hd : 0 < d) (hm : 0 < m)
    (hr : r = 2^(4*d)) (hl : L = r^3*m)
    (hc : ∀ z, (neighborhoods c z).vcDim ≤ D) (ht : t ≤ d*m)
    (hv : cost r L (count (r*L) D) ^ r ≤ 2^B)
    (hp : 0 < t) (hn : 2*t^2 ≤ n) (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hbudget : 4*(2+B*t+t.choose 3+K*(t*(m-1)*t)) ≤ a*t^3) :
    ∃ b : Bool, ∀ (s : ℕ), s ≤ K → ∀ (S S' : Edge t) (F F' : Pattern t),
      Best (tuples n t) c b (2^s) (2^(a*t^2)) S F →
      Best (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F' →
      20*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^(a*t^2)) S F +
        2*s*imbalance (tuples n t) c b (2^(2*s)) (2^(a*t^2)) S' F') ≤
          11*((a:ℝ)*t^3) := by
  have hq : 0 < count (r*L) D := by
    unfold count
    rw [sum_range_succ']
    simp
  exact growing c hd hm hq hr hl (patterns c hc) ht hv hp hn htB hB hbudget

end LinkVC161

#print axioms LinkVC161.restrict_count
#print axioms LinkVC161.patterns
#print axioms LinkVC161.interval
