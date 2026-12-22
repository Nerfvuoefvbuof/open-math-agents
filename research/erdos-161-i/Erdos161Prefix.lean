/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | Single-budget bounds from approximate monochromatic sets
@Nerfvuoefvbuof with Codex

Partial result. See Prefix.md for the hypothesis and written converse.
-/
import Erdos161Twins

open Finset Transfer161 Local161 Rows161 Match161 Twin161
open scoped Classical

namespace Prefix161
variable {n t B A s r m : ℕ} {c : Col n} {b : Bool} {S S' : Edge t} {F F' : Pattern t}

/-- Every host subset of order M contains an injection with at most r errors
    in some color. Both the color and the locations of the errors may vary. -/
def Cover (t M r : ℕ) (c : Col n) : Prop :=
  ∀ V : Finset (Fin n), V.card = M →
    ∃ (b : Bool) (f : Fin t ↪ Fin n),
      (((univ : Edge t).powersetCard 3).filter (fun e => ¬OK c b f e)).card ≤ r ∧
      ∀ i, f i ∈ V

/-- Extract one frequent labeled pattern using the incidence inequality. -/
lemma pattern (ht : t ≤ 2^B) (hn : 2^B ≤ n) (hc : Cover t (2^B) r c) :
    ∃ (b : Bool) (H : Pattern t), H ⊆ univ.powersetCard 3 ∧ holes univ H ≤ r ∧
      (tuples n t).card ≤ 2^(1+B*t+t.choose 3) * (keep (tuples n t) c b H).card := by
  let E := (univ : Edge t).powersetCard 3
  let P (b : Bool) (f : Fin t ↪ Fin n) := (E.filter (fun e => ¬OK c b f e)).card ≤ r
  obtain ⟨b,hb⟩ := Rows161.cover ht hn P hc
  let W := tuples n t
  let D := E.powerset.filter fun H => holes univ H ≤ r
  have hd : D.Nonempty := by
    exact ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by simp [holes,E]⟩⟩
  let X := fun H => keep W c b H
  obtain ⟨H,hH,hm⟩ := exists_max_image D (fun H => (X H).card) hd
  refine ⟨b,H,mem_powerset.mp (mem_filter.mp hH).1,(mem_filter.mp hH).2,?_⟩
  have hcD : D.card ≤ 2^(t.choose 3) := by
    refine (card_filter_le ..).trans ?_
    simp [E,card_powersetCard]
  have hu : (D.biUnion X).card ≤ 2^(t.choose 3) * (X H).card := calc
    _ ≤ ∑ K ∈ D, (X K).card := card_biUnion_le
    _ ≤ ∑ _K ∈ D, (X H).card := sum_le_sum hm
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hcD
  let _ : DecidablePred (P b) := fun _ => Classical.propDecidable _
  have hf : ((univ : Finset (Fin t ↪ Fin n)).filter (P b)).card ≤ (D.biUnion X).card := by
    refine card_le_card_of_injOn (fun f : Fin t ↪ Fin n => (f : Fin t → Fin n)) ?_
      Function.Embedding.coe_injective.injOn
    intro f h
    have hp : P b f := (mem_filter.mp h).2
    let K := E.filter (OK c b f)
    have hk : holes univ K ≤ r := by
      change (E \ E.filter (OK c b f)).card ≤ r
      rw [← filter_not]
      exact hp
    exact mem_biUnion.mpr ⟨K, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hk⟩,
      mem_filter.mpr ⟨mem_image.mpr ⟨f,mem_univ _,rfl⟩,fun _ he => (mem_filter.mp he).2⟩⟩
  rw [tuples_card, pow_add, pow_add, pow_one, pow_mul (2:ℕ) B t, Nat.mul_assoc _ (2^(t.choose 3))]
  exact hb.trans (Nat.mul_le_mul_left _ (hf.trans hu))

/-- Use a frequent comparison pattern at any smaller first scale. -/
lemma compare {W : Family n t} {H : Pattern t} {C : ℕ} (hw : 0 < W.card)
    (p : Best W c b (2^s) (2^A) S F) (hh : H ⊆ univ.powersetCard 3)
    (hc : W.card ≤ 2^C * (keep W c b H).card) :
    s * holes S F ≤ C + s * holes univ H := by
  have cmp := p.2 univ H hh
  rw [card_univ,Fintype.card_fin,← pow_mul (2:ℕ) s,← pow_mul (2:ℕ) s] at cmp
  have hpos : 0 < (keep W c b H).card := Nat.pos_of_mul_pos_left (hw.trans_le hc)
  have sz : S.card ≤ t := by simpa using card_le_univ S
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < (2^A)^t * (keep W c b H).card by positivity)
  refine cmp.trans ?_
  calc
    _ ≤ (2^A)^t * (2^C * (keep W c b H).card) * 2^(s * holes univ H) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) sz)
        ((card_filter_le ..).trans hc))
    _ = _ := by rw [pow_add]; ac_rfl

/-- The same color works on a whole interval of first scales. -/
theorem interval (ht : 0 < t) (hn : 2*t^2 ≤ n) (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hc : Cover t (2^B) r c) (A m : ℕ) :
    ∃ b : Bool, ∀ (s : ℕ), s ≤ m → ∀ (S S' : Edge t) (F F' : Pattern t),
    Best (tuples n t) c b (2^s) (2^A) S F →
    Best (tuples n t) c b (2^(2*s)) (2^A) S' F' →
    5*(s*holes S F + 2*s*holes S' F') ≤
      2*(A*t+1) + 3*(1+B*t+t.choose 3+m*r) := by
  obtain ⟨b,H,hh,hr,hp⟩ := pattern htB hB hc
  refine ⟨b,?_⟩
  intro s hs S S' F F' p p'
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simpa using htB.trans hB
  have hx := compare hw p hh hp
  have hz := Nat.mul_le_mul hs hr
  have hy := pay_two ht hn p p'
  rw [Nat.mul_assoc 5] at hy
  rw [Nat.mul_assoc 2]
  omega

def Good (n t A m : ℕ) (c : Col n) (b : Bool) : Prop :=
  ∀ (s : ℕ), s ≤ m → ∀ (S S' : Edge t) (F F' : Pattern t),
    Best (tuples n t) c b (2^s) (2^A) S F →
    Best (tuples n t) c b (2^(2*s)) (2^A) S' F' →
    100*((s:ℝ)*imbalance (tuples n t) c b (2^s) (2^A) S F +
      2*s*imbalance (tuples n t) c b (2^(2*s)) (2^A) S' F') ≤ 59*(A*t:ℝ)

/-- The budget is fixed before the coloring. A local approximate Ramsey
    guarantee suffices for a 0.59 bound at every first scale through m. -/
theorem fixed (ht : 0 < t) (hn : 2*t^2 ≤ n) (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hb : 40 + 60*(1+B*t+t.choose 3+m*r) ≤ 19*(A*t))
    (hc : Cover t (2^B) r c) : ∃ b : Bool, Good n t A m c b := by
  obtain ⟨b,h⟩ := interval ht hn htB hB hc A m
  refine ⟨b,?_⟩
  intro s hs S S' F F' p p'
  have h' := h s hs S S' F F' p p'
  have hnat : 100*(s*holes S F + 2*s*holes S' F') ≤ 59*(A*t) := by omega
  calc
    _ ≤ 100*((s:ℝ)*(holes S F:ℝ) + 2*s*(holes S' F':ℝ)) := by
      have h₁ := imbalance_le (tuples n t) c b (2^s) (2^A) S F
      have h₂ := imbalance_le (tuples n t) c b (2^(2*s)) (2^A) S' F'
      gcongr
    _ ≤ _ := by exact_mod_cast hnat


/-- In the absence of a fixed-budget saving, one induced host has high
    error in both colors on all of its t-sets. -/
theorem obstruction (ht : 0 < t) (hn : 2*t^2 ≤ n) (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hb : 40 + 60*(1+B*t+t.choose 3+m*r) ≤ 19*(A*t))
    (bad : ∀ b, ¬Good n t A m c b) :
    ∃ V : Finset (Fin n), V.card = 2^B ∧
      ∀ (b : Bool) (f : Fin t ↪ Fin n), (∀ i, f i ∈ V) →
        r < (((univ : Edge t).powersetCard 3).filter (fun e => ¬OK c b f e)).card := by
  have notCover : ¬Cover t (2^B) r c := by
    intro hc
    obtain ⟨b,h⟩ := fixed ht hn htB hB hb hc
    exact bad b h
  unfold Cover at notCover
  push Not at notCover
  obtain ⟨V,hV,h⟩ := notCover
  refine ⟨V,hV,?_⟩
  intro b f hf
  by_contra! hle
  obtain ⟨i,hi⟩ := h b f hle
  exact hi (hf i)

/-- One frequent pattern controls all shorter sums, for every budget. -/
theorem cumulative (htB : t ≤ 2^B) (hB : 2^B ≤ n)
    (hc : Cover t (2^B) r c) :
    ∃ b : Bool, ∀ R K : ℕ, 0 < R → ∀ (S : ℕ → Edge t) (F : ℕ → Pattern t),
      (∀ i, i ≤ K → Best (tuples n t) c b (2^(6*2^i)) R (S i) (F i)) →
      total c b R K S F ≤ 2*(1+(B:ℝ)*t+t.choose 3+(6*2^K)*(r:ℝ)) := by
  obtain ⟨b,H,hH,hholes,hcount⟩ := pattern htB hB hc
  have hw : 0 < (tuples n t).card := by
    rw [tuples_card]
    apply Fintype.card_pos_iff.mpr
    apply Function.Embedding.nonempty_of_card_le
    simpa using htB.trans hB
  refine ⟨b,?_⟩
  intro R K hR S F h
  have hz := telescope hR hw hH hcount S F h
  have hfix := hz.trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (Nat.mul_le_mul_left (6*2^K) hholes) _))
  calc
    _ ≤ ∑ i ∈ range (K+1), ((6:ℝ)*2^i) * (holes (S i) (F i) : ℝ) :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (imbalance_le ..) (by positivity)
    _ ≤ _ := by exact_mod_cast hfix

end Prefix161

#print axioms Prefix161.pattern
#print axioms Prefix161.compare
#print axioms Prefix161.interval
#print axioms Prefix161.fixed
#print axioms Prefix161.obstruction
#print axioms Prefix161.cumulative

