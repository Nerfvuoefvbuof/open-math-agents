import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A degree criterion for two-colouring uniform hypergraphs

Count full colourings that satisfy all edges lying inside a given vertex set.
When the set grows by one vertex, at least a proportion β / 2 of the
colourings remain valid.
-/

namespace Erdos77Bounds

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Full colourings with no monochromatic edge contained in S. -/
noncomputable def properOn (I : Finset ι) (E : ι → Finset α) (S : Finset α) :
    Finset (α → Bool) := by
  classical
  exact univ.filter fun c => ∀ i ∈ I, E i ⊆ S → ¬ ∃ b : Bool, ∀ y ∈ E i, c y = b

private lemma proper_iff {I : Finset ι} {E : ι → Finset α} {S : Finset α} {c : α → Bool} :
    c ∈ properOn I E S ↔ ∀ i ∈ I, E i ⊆ S → ¬ ∃ b : Bool, ∀ y ∈ E i, c y = b := by
  classical
  simp [properOn]

/-- A newly monochromatic edge determines all its colours from one retained
vertex. Replacing the other colours by arbitrary bits therefore gives an
injection from pairs of a bad colouring and a bit string. -/
private lemma erase_count (I : Finset ι) (E : ι → Finset α) (S e : Finset α)
    (x w : α) (hx : x ∈ e) (hw : w ∈ e) (hwx : w ≠ x)
    (M : Finset (α → Bool))
    (hM : ∀ c ∈ M, c ∈ properOn I E (S.erase x) ∧ ∃ b : Bool, ∀ y ∈ e, c y = b) :
    M.card * 2 ^ (e.card - 1) ≤ (properOn I E (S \ e.erase w)).card := by
  classical
  let R := e.erase w
  let T := S \ R
  have hT : T ⊆ S.erase x := by
    intro y hy
    obtain ⟨hs, hr⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun eq => hr (eq.symm ▸ mem_erase.mpr ⟨hwx.symm,hx⟩), hs⟩
  let f : (α → Bool) × (↥R → Bool) → (α → Bool) :=
    fun z y => if hy : y ∈ R then z.2 ⟨y,hy⟩ else z.1 y
  have hcount : (M ×ˢ (univ : Finset (↥R → Bool))).card ≤ (properOn I E T).card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have hm := (hM z.1 (mem_product.mp hz).1).1
      apply proper_iff.mpr
      intro i hi hs mono
      obtain ⟨b,hb⟩ := mono
      apply proper_iff.mp hm i hi (hs.trans hT)
      refine ⟨b,fun y hy => ?_⟩
      have hn : y ∉ R := (mem_sdiff.mp (hs hy)).2
      simpa only [f, dif_neg hn] using hb y hy
    · intro z hz z' hz' heq
      have hout (y : α) (hy : y ∉ R) : z.1 y = z'.1 y := by
        simpa only [f, dif_neg hy] using congrFun heq y
      apply Prod.ext
      · obtain ⟨b,hb⟩ := (hM z.1 (mem_product.mp hz).1).2
        obtain ⟨b',hb'⟩ := (hM z'.1 (mem_product.mp hz').1).2
        have hc := hout w (notMem_erase _ _)
        rw [hb w hw,hb' w hw] at hc
        funext y
        by_cases hy : y ∈ R
        · have hym : y ∈ e := (mem_erase.mp hy).2
          exact (hb y hym).trans (hc.trans (hb' y hym).symm)
        · exact hout y hy
      · funext y
        simpa only [f,dif_pos y.property] using congrFun heq y.val
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hcount
  simpa only [R,T,card_erase_of_mem hw] using hcount

private lemma erasing_power {m : ℕ} (hm : 2 ≤ m) (β : ℝ) :
    (β / 2) ^ (m - 2) * 2 ^ (m - 1) = 2 * β ^ (m - 2) := by
  rw [show m - 1 = m - 2 + 1 by omega, pow_succ, div_pow]
  field_simp

private lemma step_count {β G P : ℝ} {m D : ℕ} (hb : 1 < β)
    (hD : (D : ℝ) ≤ (2 - β) * β ^ (m - 2)) (hp : 0 ≤ P)
    (hs : P ≤ G + (D : ℝ) * (P / (2 * β ^ (m - 2)))) :
    β / 2 * P ≤ G := by
  have hβ : 0 < β := by linarith
  have h := hs.trans (add_le_add_right (mul_le_mul_of_nonneg_right hD
    (show 0 ≤ P / (2 * β ^ (m - 2)) by positivity)) _)
  rw [show (2 - β) * β ^ (m - 2) * (P / (2 * β ^ (m - 2))) =
      (2 - β) * P / 2 by field_simp] at h
  linarith

/-- The proportion of full colourings satisfying all edges in S relative to
those satisfying all edges in T is at least (β / 2) ^ (|S| - |T|). -/
theorem hypergraph_count (I : Finset ι) (E : ι → Finset α)
    {m D : ℕ} {β : ℝ} (hm : 2 ≤ m)
    (he : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x : α, (I.filter fun i => x ∈ E i).card ≤ D)
    (hb : 1 < β) (hD : (D : ℝ) ≤ (2 - β) * β ^ (m - 2))
    (S : Finset α) : ∀ T ⊆ S,
      (β / 2) ^ (S.card - T.card) * (properOn I E T).card ≤ (properOn I E S).card := by
  classical
  have hβ : 0 < β := by linarith
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T hT
    by_cases eq : S = T
    · simp [eq]
    have hlt : T.card < S.card :=
      lt_of_not_ge fun h => eq (eq_of_subset_of_card_le hT h).symm
    obtain ⟨x,hx,hxt⟩ := exists_mem_notMem_of_card_lt_card hlt
    let A := S.erase x
    have ha : A ⊂ S := erase_ssubset hx
    have hta : T ⊆ A := by
      intro y hy
      exact mem_erase.mpr ⟨fun hyx => hxt (hyx ▸ hy),hT hy⟩
    let J := I.filter fun i => x ∈ E i ∧ E i ⊆ S
    let bad (i : ι) := (properOn I E A).filter fun c => ∃ b : Bool, ∀ y ∈ E i, c y = b
    have cover : properOn I E A ⊆ properOn I E S ∪ J.biUnion bad := by
      intro c hc
      by_cases hs : c ∈ properOn I E S
      · exact mem_union.mpr (.inl hs)
      rw [proper_iff] at hs
      push Not at hs
      obtain ⟨i,hi,hsub,b,hb⟩ := hs
      have hiX : x ∈ E i := by
        by_contra hn
        apply proper_iff.mp hc i hi _ ⟨b,hb⟩
        intro y hy
        exact mem_erase.mpr ⟨fun hyx => hn (hyx ▸ hy), hsub hy⟩
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,
        mem_filter.mpr ⟨hi,hiX,hsub⟩,mem_filter.mpr ⟨hc,b,hb⟩⟩))
    have bound (i : ι) (hi : i ∈ J) :
        ((bad i).card : ℝ) ≤ (properOn I E A).card / (2 * β ^ (m - 2)) := by
      obtain ⟨hiI,hiX,hs⟩ := mem_filter.mp hi
      have hem := he i hiI
      have hp : 0 < ((E i).erase x).card := by
        rw [card_erase_of_mem hiX,hem]
        omega
      obtain ⟨w,hw⟩ := card_pos.mp hp
      obtain ⟨hwx,hwe⟩ := mem_erase.mp hw
      have hbad := erase_count I E S (E i) x w hiX hwe hwx (bad i)
        (fun _ h => mem_filter.mp h)
      rw [hem] at hbad
      let W := S \ (E i).erase w
      have hwa : W ⊆ A := by
        intro y hy
        obtain ⟨hys,hyn⟩ := mem_sdiff.mp hy
        apply mem_erase.mpr
        refine ⟨?_,hys⟩
        rintro rfl
        exact hyn (mem_erase.mpr ⟨hwx.symm,hiX⟩)
      have hdif : A.card - W.card = m - 2 := by
        have hme := card_le_card hs
        have hsub : (E i).erase w ⊆ S := (erase_subset _ _).trans hs
        unfold A W
        rw [card_erase_of_mem hx, card_sdiff_of_subset hsub,card_erase_of_mem hwe,hem]
        omega
      have hh := ih A ha W hwa
      rw [hdif] at hh
      have hbad' : ((bad i).card : ℝ) * 2 ^ (m - 1) ≤ (properOn I E W).card := by
        exact_mod_cast hbad
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * β ^ (m - 2))).mpr
      refine le_trans ?_ hh
      rw [← erasing_power hm β, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hbad' (by positivity)
    have hJ : J.card ≤ D := by
      apply le_trans _ (hd x)
      exact card_le_card (fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)
    have hh : (β / 2) * (properOn I E A).card ≤ (properOn I E S).card := by
      apply step_count hb hD (by positivity)
      have hn := (card_le_card cover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_biUnion_le (s := J) (t := bad)) _))
      have hreal := (Nat.cast_le (α := ℝ)).mpr hn
      rw [Nat.cast_add,Nat.cast_sum] at hreal
      refine hreal.trans (add_le_add_right ?_ _)
      refine (sum_le_sum bound).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) (by positivity)
    have hdiff : S.card - T.card = A.card - T.card + 1 := by
      unfold A
      rw [card_erase_of_mem hx]
      omega
    rw [hdiff,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih A ha T hta) (by positivity)).trans hh

/-- A uniform hypergraph of sufficiently small maximum degree admits a
two-colouring with no monochromatic edge. The indexing may repeat edges. -/
theorem hypergraph_two_color (I : Finset ι) (E : ι → Finset α)
    {m D : ℕ} {β : ℝ} (hm : 2 ≤ m)
    (he : ∀ i ∈ I, (E i).card = m)
    (hd : ∀ x : α, (I.filter fun i => x ∈ E i).card ≤ D)
    (hb : 1 < β) (_hb' : β < 2) (hD : (D : ℝ) ≤ (2 - β) * β ^ (m - 2)) :
    ∃ c : α → Bool, ∀ i ∈ I, ¬ ∃ b : Bool, ∀ x ∈ E i, c x = b := by
  classical
  have h0 : 0 < (properOn I E ∅).card := by
    refine card_pos.mpr ⟨fun _ => false,proper_iff.mpr ?_⟩
    intro i hi hs
    have := card_le_card hs
    rw [card_empty,he i hi] at this
    omega
  have hc := hypergraph_count I E hm he hd hb hD univ ∅ (empty_subset _)
  have hv : 0 < β := by linarith
  have hp : (0 : ℝ) < (properOn I E univ).card := lt_of_lt_of_le (by positivity) hc
  obtain ⟨c, hc⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨c,fun i hi => proper_iff.mp hc i hi (subset_univ _)⟩

end Erdos77Bounds

#print axioms Erdos77Bounds.hypergraph_two_color
