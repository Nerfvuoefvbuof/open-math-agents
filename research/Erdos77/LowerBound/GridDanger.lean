import GridSurvival
import GridSplit

/-!
# Local probabilities under a tilted survivor law

Deleting the tested coordinates from the active set separates survival
from the local event. When a block R is redrawn, only the coordinates
outside R are charged. For each assignment of colours to a family of
cliques we retain one requested colour per coordinate of their union.
-/

namespace Erdos77Bounds
open Finset Real Classical
noncomputable section

variable {V ι α : Type*} [Fintype V] [DecidableEq V] {M : ℕ} {p z : ℝ}

def canPlantDanger (E : ι → Finset V) (J : Finset ι) (R : Finset V) (y : Grid V M) : Prop :=
  ∃ v : Grid V M, (∀ x, x ∉ R → v x = y x) ∧
    ∀ i ∈ J, ∃ b, Dangerous E (gridColor v) (gridWeight v) 1 i b

def canPlantMono (E : ι → Finset V) (J : Finset ι) (R : Finset V) (y : Grid V M) : Prop :=
  ∃ v : Grid V M, (∀ x, x ∉ R → v x = y x) ∧
    ∀ i ∈ J, ∃ b, ∀ x ∈ E i, gridColor v x = b

private def mask (q b : Bool) (d : GridCoord M) : Prop :=
  (q = true ∧ d.2.1 = true) ∨ d.1 = b

private def patternOn (q : Bool) (W : Finset V) (a : V → Bool) (y : Grid V M) : Prop :=
  ∀ x ∈ W, mask q (a x) (y x)

private theorem indicator_eq {A B : Prop} [Decidable A] [Decidable B]
    (h : A ↔ B) (x : ℝ) : (if A then x else 0) = (if B then x else 0) := by
  by_cases ha : A
  · exact (if_pos ha).trans (if_pos (h.mp ha)).symm
  · exact (if_neg ha).trans (if_neg (mt h.mpr ha)).symm

private theorem mask_sum (p : ℝ) (hm : 0 < M) (q b : Bool) :
    (∑ d : GridCoord M, gridAtom p d * if mask q b d then 1 else 0) =
      if q then (1+p)/2 else 1/2 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast hm
  cases q <;> cases b <;> simp [mask, gridAtom, Fintype.sum_prod_type] <;>
    field_simp <;> ring

private theorem pattern_prob (p : ℝ) (hm : 0 < M) (q : Bool) (W : Finset V) (a : V → Bool) :
    gridProb p (patternOn (M := M) q W a) =
      (if q then (1+p)/2 else 1/2)^W.card := by
  let f := fun (x : V) (d : GridCoord M) => if mask q (a x) d then (1 : ℝ) else 0
  calc
    _ = ∑ y : Grid V M, gridMass p y * ∏ x ∈ W, f x (y x) := by
      apply sum_congr rfl
      intro y _
      by_cases h : patternOn q W a y
      · have he : (∏ x ∈ W, f x (y x)) = 1 := prod_eq_one fun x hx => if_pos (h x hx)
        rw [if_pos h, he, mul_one]
      · rw [if_neg h]
        unfold patternOn at h
        push Not at h
        obtain ⟨x,hx,hx'⟩ := h
        rw [prod_eq_zero hx (show f x (y x) = 0 from if_neg hx'), mul_zero]
    _ = ∏ x ∈ W, ∑ y : Grid V M, gridMass p y * f x (y x) :=
      grid_blocks p hm W (fun x => {x}) (fun x y => f x (y x))
        (by intro x _ y _ hne; simpa using hne)
        (by intro x _ y y' hy; rw [hy x (mem_singleton_self x)])
    _ = _ := by
      rw [← prod_const]
      refine prod_congr rfl fun x _ => ?_
      rw [grid_one p hm x (f x)]
      exact mask_sum p hm q (a x)

omit [Fintype V] [DecidableEq V] in
private theorem pattern_local (q : Bool) (W : Finset V) (a : V → Bool)
    (y y' : Grid V M) (hy : ∀ x ∈ W, y x = y' x) :
    patternOn q W a y ↔ patternOn q W a y' := by
  unfold patternOn
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [hy x hx]

theorem grid_event_cover [Fintype α] (μ : Grid V M → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (A : Grid V M → Prop) (B : α → Grid V M → Prop) (L : ℝ)
    (hc : ∀ y, A y → ∃ i, B i y)
    (hb : ∀ i, (∑ y, if B i y then μ y else 0) ≤ L) :
    (∑ y, if A y then μ y else 0) ≤ (Fintype.card α : ℝ) * L := by
  calc
    _ ≤ ∑ i, ∑ y, if B i y then μ y else 0 := by
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      have hn (i : α) (_ : i ∈ univ) : 0 ≤ if B i y then μ y else 0 := by
        split <;> simp [hμ]
      split
      · rename_i ha
        obtain ⟨i,hi⟩ := hc y ha
        apply le_trans _ (single_le_sum hn (mem_univ i))
        rw [if_pos hi]
      · exact sum_nonneg hn
    _ ≤ ∑ _i : α, L := sum_le_sum fun i _ => hb i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

variable (I : Finset ι) (E : ι → Finset V) (h D H : ℕ) (U : Finset V)
  (hp : 0 < p) (hp' : p < 1) (hm : 0 < M) (hz : 1 ≤ z)
  (hs : ∀ T ⊆ U, stableOn z (gridGuardedMass I E p h D H M) T)
  (μ : Grid V M → ℝ) (C : ℝ)
  (hchange : ∀ y, μ y ≤ exp C / gridGuardedMass I E p h D H M U *
    (if gridSurvives I E h D H U y then gridMass p y else 0))

include hp hp' hm hz hs hchange

/-- Domination and stability suffice for a local bound on any support W.
No upper bound on its size or normalization of μ is needed. -/
theorem grid_local_bound (W : Finset V) (hW : W ⊆ U) (A : Grid V M → Prop)
    (ha : ∀ y y' : Grid V M, (∀ x ∈ W, y x = y' x) → (A y ↔ A y')) :
    (∑ y, if A y then μ y else 0) ≤ exp C * z^W.card * gridProb p A := by
  let Q := gridGuardedMass I E p h D H M
  let F := fun y : Grid V M => if A y then (1 : ℝ) else 0
  let G := fun y : Grid V M =>
    if gridSurvives I E h D H (U \ W) y then (1 : ℝ) else 0
  have hf (y y' : Grid V M) (hy : ∀ x ∈ W, y x = y' x) : F y = F y' := by
    simp only [F,ha y y' hy]
  have hg (y y' : Grid V M) (hy : ∀ x, x ∉ W → y x = y' x) : G y = G y' := by
    have he : gridSurvives I E h D H (U \ W) y ↔ gridSurvives I E h D H (U \ W) y' :=
      gridSurvives_local (fun x hx => hy x (mem_sdiff.mp hx).2)
    simp only [G,he]
  have hQ : 0 < Q U := (hs U Subset.rfl).1
  have hk : 0 ≤ exp C / Q U := by positivity
  have hF : (∑ y, gridMass p y * F y) = gridProb p A := by
    simp only [F, gridProb, mul_ite, mul_one, mul_zero]
  have hG : (∑ y, gridMass p y * G y) = Q (U \ W) := by
    simp only [G, Q, gridGuardedMass, gridProb, mul_ite, mul_one, mul_zero]
  have hA : 0 ≤ gridProb p A := by
    apply sum_nonneg
    intro y _
    split
    · exact gridMass_nonneg hp hp' y
    · exact le_rfl
  calc
    _ ≤ ∑ y, exp C / Q U * (gridMass p y * (F y * G y)) := by
      apply sum_le_sum
      intro y _
      by_cases ha' : A y
      · rw [if_pos ha']
        apply (hchange y).trans
        apply mul_le_mul_of_nonneg_left _ hk
        by_cases hsurv : gridSurvives I E h D H U y
        · have hsub : gridSurvives I E h D H (U \ W) y :=
            gridSurvives_restrict sdiff_subset (fun _ _ => rfl) hsurv
          simp [F, G, ha', hsurv, hsub]
        · rw [if_neg hsurv]
          apply mul_nonneg (gridMass_nonneg hp hp' y)
          simp only [F, if_pos ha', one_mul, G]
          split <;> norm_num
      · simp [F,ha']
    _ = exp C / Q U * (gridProb p A * Q (U \ W)) := by
      rw [← mul_sum, grid_independent p hm W F G hf hg, hF, hG]
    _ ≤ exp C / Q U * (gridProb p A * (z^W.card * Q U)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (deletion_many (zero_lt_one.trans_le hz) Q U hs hW) hA) hk
    _ = _ := by field_simp

private theorem grid_pattern_bound (W : Finset V) (hW : W ⊆ U) (q : Bool) (a : V → Bool) :
    (∑ y, if patternOn q W a y then μ y else 0) ≤
      exp C * z ^ W.card * (if q then (1+p)/2 else 1/2)^W.card := by
  have hi := grid_local_bound I E h D H U hp hp' hm hz hs μ C hchange W hW
    (patternOn q W a) (pattern_local q W a)
  rwa [pattern_prob p hm] at hi

theorem grid_fixed_bound (W : Finset V) (hW : W ⊆ U) (a : V → Bool) :
    (∑ y, if ∀ x ∈ W, gridColor y x = a x then μ y else 0) ≤
      exp C * z ^ W.card * (1/2 : ℝ)^W.card := by
  refine le_trans ?_ (grid_pattern_bound I E h D H U hp hp' hm hz hs μ C hchange W hW false a)
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  apply indicator_eq
  simp [patternOn, mask, gridColor]

theorem grid_color_or_free_bound (W : Finset V) (hW : W ⊆ U) (a : V → Bool) :
    (∑ y, if ∀ x ∈ W, gridFree y x = true ∨ gridColor y x = a x then μ y else 0) ≤
      exp C * z ^ W.card * ((1+p)/2)^W.card := by
  refine le_trans ?_ (grid_pattern_bound I E h D H U hp hp' hm hz hs μ C hchange W hW true a)
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  apply indicator_eq
  simp [patternOn, mask, gridColor, gridFree]

variable (hμ : ∀ y, 0 ≤ μ y) (J : Finset ι) (R : Finset V) (hW : J.biUnion E \ R ⊆ U)

include hμ hW

private theorem grid_prescription_cover (q : Bool) (A : Grid V M → Prop)
    (hcover : ∀ y, A y → ∀ i ∈ J, ∃ b, ∀ x ∈ E i, x ∉ R → mask q b (y x)) :
    let W := J.biUnion E \ R
    (∑ y, if A y then μ y else 0) ≤
      exp C * z ^ W.card * 2 ^ J.card * (if q then (1+p)/2 else 1/2)^W.card := by
  intro W
  have mem (x : V) (hx : x ∈ W) : ∃ i : J, x ∈ E i.val := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
    exact ⟨⟨i,hi⟩,hx⟩
  let a := fun (b : J → Bool) (x : V) =>
    if hx : x ∈ W then b (mem x hx).choose else false
  let B := fun (b : J → Bool) => patternOn (M := M) q W (a b)
  have hcov (y : Grid V M) (hy : A y) : ∃ b, B b y := by
    let b := fun i : J => (hcover y hy i i.property).choose
    refine ⟨b,?_⟩
    intro x hx
    dsimp only [a]
    rw [dif_pos hx]
    let i := (mem x hx).choose
    exact (hcover y hy i i.property).choose_spec x (mem x hx).choose_spec (mem_sdiff.mp hx).2
  have hh := grid_event_cover μ hμ A B _ hcov
    (fun b => grid_pattern_bound I E h D H U hp hp' hm hz hs μ C hchange W hW q (a b))
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat] at hh
  exact hh.trans_eq (by ring)

/-- An arbitrary change of the block R can only remove constraints on
coordinates inside R. All other coordinates pay the colour-or-free cost. -/
theorem grid_danger_bound :
    let W := J.biUnion E \ R
    (∑ y, if canPlantDanger E J R y then μ y else 0) ≤
      exp C * z ^ W.card * 2 ^ J.card * ((1+p)/2)^W.card := by
  apply grid_prescription_cover I E h D H U hp hp' hm hz hs μ C hchange hμ J R hW true
  rintro y ⟨v,hv,hd⟩ i hi
  obtain ⟨b,hb⟩ := hd i hi
  refine ⟨b,?_⟩
  intro x hx hr
  rw [← hv x hr]
  by_cases hfree : gridWeight v x ≤ 1
  · exact .inl ⟨rfl,(gridWeight_free v x).mp hfree⟩
  · exact .inr (hb x hx (not_le.mp hfree))

/-- If every clique must be monochromatic already in the initial colours,
there is no free-variable exception. -/
theorem grid_mono_bound :
    let W := J.biUnion E \ R
    (∑ y, if canPlantMono E J R y then μ y else 0) ≤
      exp C * z ^ W.card * 2 ^ J.card * (1/2 : ℝ)^W.card := by
  apply grid_prescription_cover I E h D H U hp hp' hm hz hs μ C hchange hμ J R hW false
  rintro y ⟨v,hv,hd⟩ i hi
  obtain ⟨b,hb⟩ := hd i hi
  refine ⟨b,?_⟩
  intro x hx hr
  rw [← hv x hr]
  exact .inr (hb x hx)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.grid_local_bound
#print axioms Erdos77Bounds.grid_fixed_bound
#print axioms Erdos77Bounds.grid_danger_bound
#print axioms Erdos77Bounds.grid_mono_bound
