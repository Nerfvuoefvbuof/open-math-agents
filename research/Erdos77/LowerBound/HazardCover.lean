import Hazards
import GridPath
import PathCost

/-!
# Cover of the multiple-hit events

Any clique contained in the surviving region misses the distinguished
coordinate of the planting clique. If it hits the redrawn block twice
it must therefore be a distinct neighbour of the planting clique.
Otherwise a linear cluster gives a path and a nonlinear pair gives
an intersecting pair with at most one hit on each member.
-/

namespace Erdos77Bounds
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {M m H : ℕ}
  {I : Finset ι} {E : ι → Finset V} {i₀ : ι} {r₀ : V} {S P R : Finset V} {v w : Grid V M}

theorem multiple_cover (_hi₀ : i₀ ∈ I) (hr₀ : r₀ ∈ E i₀ ∩ P) (hR : R ⊆ E i₀)
    (hv : ∀ x, x ∉ R → v x = w x) (he : ∀ i ∈ I, (E i).card = m)
    (hf : ∃ T ⊆ S \ P, 2 ≤ (T ∩ R).card ∧
      (linearDanger I E H T v ∨ doubleDanger I E T v)) :
    (∃ i ∈ neighbours I E i₀, oneRisk E S P R i w) ∨
    (∃ x ∈ R, ∃ i ∈ fromVar I E x, ∃ j ∈ neighbours I E i, pairRisk E (S \ P) R i j w) ∨
    pathDanger I E R (S \ P) m H w := by
  obtain ⟨T,hT,h₂,hf⟩ := hf
  have single (i : ι) (hi : i ∈ I) (hs : E i ⊆ T) (hh : 2 ≤ (E i ∩ R).card)
      (hd : ∃ b, Dangerous E (gridColor v) (gridWeight v) 1 i b) :
      ∃ j ∈ neighbours I E i₀, oneRisk E S P R j w := by
    have hout (x : V) (hx : x ∈ E i) : x ∉ P := (mem_sdiff.mp (hT (hs hx))).2
    have hne : i ≠ i₀ := by
      rintro rfl
      exact hout r₀ (mem_inter.mp hr₀).1 (mem_inter.mp hr₀).2
    have hhit : 2 ≤ (E i₀ ∩ E i).card := by
      apply hh.trans
      apply card_le_card
      intro x hx
      obtain ⟨hi',hr⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hR hr,hi'⟩
    refine ⟨i,mem_filter.mpr ⟨hi,hne,hhit⟩,hs.trans (hT.trans sdiff_subset),?_,v,?_,?_⟩
    · apply card_le_one.mpr
      intro x hx
      exact (hout x (mem_inter.mp hx).1 (mem_inter.mp hx).2).elim
    · exact fun x hx => hv x fun hr => hx (mem_union_right _ hr)
    · intro j hj
      obtain rfl := mem_singleton.mp hj
      exact hd
  rcases hf with hl | hd
  · rcases hl.path_cover he h₂ with ⟨i,hi,hs,hh,hd⟩ | ⟨s,hs,J,hJ,hsub,hd⟩
    · exact .inl (single i hi hs hh hd)
    · exact .inr (.inr ⟨s,hs,J,hJ,sdiff_subset.trans (hsub.trans hT),v,hv,hd⟩)
  · obtain ⟨i,hi,j,hj,hne,hdi,hdj,hij,rfl⟩ := hd
    by_cases hi' : 2 ≤ (E i ∩ R).card
    · exact .inl (single i hi subset_union_left hi' hdi)
    by_cases hj' : 2 ≤ (E j ∩ R).card
    · exact .inl (single j hj subset_union_right hj' hdj)
    have hh : 0 < (E i ∩ R).card := by
      rw [union_inter_distrib_right] at h₂
      have := card_union_le (E i ∩ R) (E j ∩ R)
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hh
    obtain ⟨hx,hxr⟩ := mem_inter.mp hx
    refine .inr (.inl ⟨x,hxr,i,mem_filter.mpr ⟨hi,hx⟩,j,
      mem_filter.mpr ⟨hj,hne.symm,hij⟩,hT,by omega,by omega,v,hv,?_⟩)
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hdi
    obtain rfl := mem_singleton.mp hk
    exact hdj

end Erdos77Bounds

#print axioms Erdos77Bounds.multiple_cover
