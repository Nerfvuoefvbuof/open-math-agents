import Cluster
import Cycles

/-!
# Covering the events that first appear at one edge

Every newly forbidden heavy clique, intersecting pair, or cycle must
meet the deleted variable. Only such rooted configurations are charged.
-/

open Finset Classical
namespace Erdos77Bounds
noncomputable section
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
  (I : Finset ι) (E : ι → Finset V) (m h D H : ℕ) (S : Finset V) (v : V)

def neighbours (i : ι) :=
  I.filter (fun j => j ≠ i ∧ 2 ≤ (E i ∩ E j).card)

def fromVar := I.filter fun i => v ∈ E i

def heavyAt (y : Draw V) : Prop :=
  ∃ i ∈ fromVar I E v, threatened E i y ∧ manyBits (E i) D y

def doubleAt (y : Draw V) : Prop :=
  ∃ i ∈ fromVar I E v, ∃ j ∈ neighbours I E i, threatened E i y ∧ threatened E j y

def cycleAt (y : Draw V) : Prop :=
  ∃ s ∈ Icc 3 H, ∃ J ∈ cycleFamily I E v m s, ∀ i ∈ J, threatened E i y

theorem rare_cases (he : ∀ i ∈ I, (E i).card = m)
    (y : Draw V) (hold : guardOn I E D H (S.erase v) y)
    (hbad : ¬ guardOn I E D H S y) :
    heavyAt I E D v y ∨ doubleAt I E v y ∨ cycleAt I E m H v y := by
  by_contra! hc
  apply hbad
  have hstay (i : ι) (hi : i ∈ allowedCliques I E S) (hv : v ∉ E i) :
      i ∈ allowedCliques I E (S.erase v) := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun x hx => mem_erase.mpr
      ⟨fun h => hv (h ▸ hx),hs hx⟩⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,hi,b,hd,hn⟩
    by_cases hv : v ∈ E i
    · apply hc.1
      refine ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,hv⟩,⟨b,hd⟩,?_⟩
      simpa only [manyBits, drawWeight_free] using hn
    · exact hold.1 ⟨i,hstay _ hi hv,b,hd,hn⟩
  · rintro F G ⟨i,hi,a,rfl,ha⟩ ⟨j,hj,b,rfl,hb⟩ hne
    by_contra! hcard
    have hne' : i ≠ j := fun h => hne (congrArg E h)
    have hi' := (mem_filter.mp hi).1
    have hj' := (mem_filter.mp hj).1
    by_cases hv : v ∈ E i
    · exact hc.2.1 ⟨i,mem_filter.mpr ⟨hi',hv⟩,j,
        mem_filter.mpr ⟨hj',hne'.symm,hcard⟩,⟨a,ha⟩,b,hb⟩
    by_cases hv' : v ∈ E j
    · rw [inter_comm] at hcard
      exact hc.2.1 ⟨j,mem_filter.mpr ⟨hj',hv'⟩,i,
        mem_filter.mpr ⟨hi',hne',hcard⟩,⟨b,hb⟩,a,ha⟩
    exact hcard.not_ge (hold.2.pair (E i) (E j)
      ⟨i,hstay _ hi hv,a,rfl,ha⟩ ⟨j,hstay _ hj hv',b,rfl,hb⟩ hne)
  · intro n F u z hn hall hcyc
    obtain ⟨J,hJ,_,hd⟩ := cycleFamily_cover he hold.2 hn hall hcyc
    exact hc.2.2 ⟨n+1,mem_Icc.mpr ⟨Nat.succ_le_succ hcyc.length,hn⟩,J,hJ,hd⟩

variable {p Q : ℝ} {L : Draw V → Prop}

omit [DecidableEq ι] in
theorem heavy_cost (hp : 0 < p) (hp1 : p < 1) (B : BitBounds L p Q m D)
    (he : ∀ i ∈ I, (E i).card = m)
    (hd : ((fromVar I E v).card : ℝ) / 2^m ≤ 1) :
    eventMass p (fun y => L y ∧ heavyAt I E D v y) ≤ 6/(m:ℝ)^60 * Q := by
  apply le_trans (event_cover hp hp1 (fromVar I E v)
    (fun i y => L y ∧ threatened E i y ∧ manyBits (E i) D y)
    (fun _ => 6 * Q * (1 / ((m:ℝ)^60 * 2^m))) ?_ (fun i hi =>
      B.heavy_one hp hp1 E i (he i (mem_filter.mp hi).1)))
  · rw [sum_const,nsmul_eq_mul]
    have hQ := B.pos
    calc
      _ = ((fromVar I E v).card : ℝ) / 2^m * (6/(m:ℝ)^60 * Q) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hd
  · rintro y ⟨hy,i,hi,ht⟩
    exact ⟨i,hi,hy,ht⟩

theorem double_cost (hp : 0 < p) (hp1 : p < 1) (B : BitBounds L p Q m D)
    (he : ∀ i ∈ I, (E i).card = m) (hm : 2 ≤ m) (heq : p = 10 * Real.log m / m) :
    eventMass p (fun y => L y ∧ doubleAt I E v y) ≤
      ∑ i ∈ fromVar I E v, ∑ j ∈ neighbours I E i,
        12 * (m:ℝ)^20 * Q * (2 ^ (E i ∩ E j).card / 2^(2*m)) := by
  apply event_cover hp hp1 _ (fun i y =>
    L y ∧ ∃ j ∈ neighbours I E i, threatened E i y ∧ threatened E j y)
  · rintro y ⟨hy,i,hi,hj⟩
    exact ⟨i,hi,hy,hj⟩
  intro i hi
  apply event_cover hp hp1 _ (fun j y => L y ∧ threatened E i y ∧ threatened E j y)
  · rintro y ⟨hy,j,hj,ht⟩
    exact ⟨j,hj,hy,ht⟩
  intro j hj
  exact B.pair hp hp1 hm heq E i j (he i (mem_filter.mp hi).1) (he j (mem_filter.mp hj).1)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.rare_cases
