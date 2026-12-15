import DrawBits
import Obligations

/-!
# Deleting local events from the guarded experiment

All certificates supported in T persist in a larger family U if the
colours and weights on T are unchanged. Consequently survival on U
implies survival on T. Taking T = U \ P lets us separate the event on
the bits in P, then apply the deletion inequality within U.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {V ι : Type*}

private theorem oppLabels_congr {E : ι → Finset V} {i : ι}
    {c c' : V → Bool} (hc : ∀ x ∈ E i, c x = c' x) (b : Bool) :
    oppLabels E c i b = oppLabels E c' i b := by
  apply filter_congr
  intro x hx
  rw [hc x hx]

/-- A flip certificate carries over with the same size whenever the new
family includes all old cliques, with the same colours and weights on them. -/
theorem CanFlip.transfer {I J : Finset ι} {E : ι → Finset V} {c c' : V → Bool}
    {w w' : V → ℝ} {p : ℝ} {x : V} {s : ℕ} (hf : CanFlip I E c w p x s)
    (hIJ : I ⊆ J) (hc : ∀ i ∈ I, ∀ x ∈ E i, c x = c' x)
    (hw : ∀ i ∈ I, ∀ x ∈ E i, w x = w' x) : CanFlip J E c' w' p x s := by
  induction hf with
  | step i b x sizes hi hx hcx hwx hmin _ ih =>
    have hl := oppLabels_congr (hc i hi) b
    rw [hl]
    refine CanFlip.step i b x sizes (hIJ hi) hx ((hc i hi x hx).symm.trans hcx)
      ((hw i hi x hx).symm.trans_le hwx) ?_ ?_
    · intro u hu hcu
      rw [← hw i hi x hx, ← hw i hi u hu]
      exact hmin u hu ((hc i hi u hu).trans hcu)
    · rw [← hl]
      exact ih

variable [Fintype V] [DecidableEq V]

/-- Both restriction of the active set and locality for a fixed draw of
the weights, including the full order within the free coordinates. -/
theorem guarded_restrict {I : Finset ι} {E : ι → Finset V} {h D H : ℕ}
    {T U : Finset V} {y y' : Draw V} (hTU : T ⊆ U)
    (hc : ∀ x ∈ T, y.1 x = y'.1 x) (hw : ∀ x ∈ T, drawWeight y x = drawWeight y' x)
    (hs : survives I E h (guardOn I E D H) U y) :
    survives I E h (guardOn I E D H) T y' := by
  have hi : allowedCliques I E T ⊆ allowedCliques I E U := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, he.trans hTU⟩
  have hcol (i : ι) (hi : i ∈ allowedCliques I E T) (x : V) (hx : x ∈ E i) :
      y'.1 x = y.1 x := (hc x ((mem_filter.mp hi).2 hx)).symm
  have hwt (i : ι) (hi : i ∈ allowedCliques I E T) (x : V) (hx : x ∈ E i) :
      drawWeight y' x = drawWeight y x := (hw x ((mem_filter.mp hi).2 hx)).symm
  have hd (i : ι) (hi : i ∈ allowedCliques I E T) (b : Bool)
      (hd : Dangerous E y'.1 (drawWeight y') 1 i b) :
      Dangerous E y.1 (drawWeight y) 1 i b := by
    intro x hx hwx
    rw [← hcol i hi x hx]
    exact hd x hx (hwx.trans_eq (hwt i hi x hx).symm)
  have hf (F : Finset V) (hF : DangerFamily (allowedCliques I E T) E y'.1 (drawWeight y') 1 F) :
      DangerFamily (allowedCliques I E U) E y.1 (drawWeight y) 1 F := by
    obtain ⟨i, h, b, hE, hD⟩ := hF
    exact ⟨i, hi h, b, hE, hd i h b hD⟩
  refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rintro ⟨i, hm, b, hD, hN⟩
    apply hs.1.1
    refine ⟨i, hi hm, b, hd i hm b hD, ?_⟩
    have he : (E i).filter (fun x => drawWeight y' x ≤ 1) =
        (E i).filter (fun x => drawWeight y x ≤ 1) := by
      apply filter_congr
      intro x hx
      rw [hwt i hm x hx]
    rwa [← he]
  · exact fun A B hA hB => hs.1.2.pair A B (hf A hA) (hf B hB)
  · exact fun d F u v hd hF => hs.1.2.cycle d F u v hd (fun j hj => hf _ (hF j hj))
  · rintro ⟨i, hm, b, hch, hterm⟩
    apply hs.2.1
    refine ⟨i, hi hm, b, ?_, ?_⟩
    · rw [← oppLabels_congr (hcol i hm) b]
      intro x hx
      obtain ⟨s, hs, hc⟩ := hch x hx
      exact ⟨s, hs, hc.transfer hi hcol hwt⟩
    · intro x hx hcx
      rw [← hwt i hm x hx]
      exact hterm x hx ((hcol i hm x hx).trans hcx)
  · rintro ⟨i, hm, b, sizes, hch, hlarge⟩
    apply hs.2.2
    refine ⟨i, hi hm, b, sizes, ?_⟩
    rw [← oppLabels_congr (hcol i hm) b]
    exact ⟨fun x hx => ⟨(hch x hx).1, (hch x hx).2.transfer hi hcol hwt⟩, hlarge⟩

theorem guarded_local {I : Finset ι} {E : ι → Finset V} {h D H : ℕ}
    {T : Finset V} {y y' : Draw V} (hperm : y.2.2 = y'.2.2)
    (hc : ∀ x ∈ T, y.1 x = y'.1 x) (hf : ∀ x ∈ T, y.2.1 x = y'.2.1 x) :
    survives I E h (guardOn I E D H) T y ↔ survives I E h (guardOn I E D H) T y' := by
  have hw (x : V) (hx : x ∈ T) : drawWeight y x = drawWeight y' x := by
    unfold drawWeight
    rw [hperm, hf x hx]
  exact ⟨guarded_restrict Subset.rfl hc hw, guarded_restrict Subset.rfl
    (fun x hx => (hc x hx).symm) (fun x hx => (hw x hx).symm)⟩

/-- Restrict the survivors to the coordinates outside P. The event B is
then independent of survival. Only the part of P inside S.erase v needs
deleting, and all the sets used for deletion are proper subsets of S. -/
theorem guarded_deletion (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H : ℕ)
    {S : Finset V} {v : V} {z : ℝ} (hp : 0 < p) (hp' : p < 1) (hz : 1 ≤ z)
    (hv : v ∈ S) (ih : ∀ T ⊂ S, stableOn z (guardedMass I E p h D H) T)
    (P : Finset V) (B : Draw V → Prop)
    (hB : ∀ y y' : Draw V, (∀ x ∈ P, y.1 x = y'.1 x) →
      (∀ x ∈ P, y.2.1 x = y'.2.1 x) → (B y ↔ B y')) :
    (∑ y, if survives I E h (guardOn I E D H) (S.erase v) y ∧ B y then drawMass p y else 0) ≤
      z ^ P.card * guardedMass I E p h D H (S.erase v) *
        (∑ y, if B y then drawMass p y else 0) := by
  let Q := guardedMass I E p h D H
  let U := S.erase v
  let A := survives I E h (guardOn I E D H) (U \ P)
  have hA (y y' : Draw V) (hperm : y.2.2 = y'.2.2)
      (hc : ∀ x, x ∉ P → y.1 x = y'.1 x) (hf : ∀ x, x ∉ P → y.2.1 x = y'.2.1 x) :
      A y ↔ A y' := guarded_local hperm (fun x hx => hc x (mem_sdiff.mp hx).2)
        (fun x hx => hf x (mem_sdiff.mp hx).2)
  have hQ : (∑ y, if A y then drawMass p y else 0) = Q (U \ P) := by
    unfold Q guardedMass survivalMass
    rw [sum_filter]
  have hs (R : Finset V) (hR : R ⊆ U) : stableOn z Q R :=
    ih _ (Finset.ssubset_of_subset_of_ssubset hR (erase_ssubset hv))
  have hb : Q (U \ P) ≤ z ^ P.card * Q U := by
    have heq : U \ (U ∩ P) = U \ P := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    have hd := deletion_many (zero_lt_one.trans_le hz) Q U hs
      (show U ∩ P ⊆ U from inter_subset_left)
    rw [heq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hz (card_le_card inter_subset_right)) (hs _ Subset.rfl).1.le)
  calc
    _ ≤ ∑ y, if A y ∧ B y then drawMass p y else 0 := by
      apply sum_le_sum
      intro y _
      split
      · rename_i h
        have ha : A y := guarded_restrict sdiff_subset
          (fun _ _ => rfl) (fun _ _ => rfl) h.1
        rw [if_pos ⟨ha, h.2⟩]
      · split
        · exact (drawMass_pos hp hp' y).le
        · exact le_rfl
    _ = Q (U \ P) * (∑ y, if B y then drawMass p y else 0) := by
      rw [drawMass_independent p P A B hA hB, hQ]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right hb
      apply sum_nonneg
      intro y _
      split
      · exact (drawMass_pos hp hp' y).le
      · exact le_rfl

end
end Erdos77Bounds

#print axioms Erdos77Bounds.guarded_restrict
#print axioms Erdos77Bounds.guarded_deletion
