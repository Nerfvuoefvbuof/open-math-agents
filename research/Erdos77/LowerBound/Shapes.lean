import Charge
import CanonicalLoss
import Encoding
import Mathlib.Data.Fin.SuccPred

/-!
# Pointing and labelling a canonical linear trace

The order-independent choice of a witness is made only once. Each of
its labellings yields an injectively indexed placement. The parent map
omits its root entry, so its domain has one fewer element.
-/

namespace Erdos77Bounds
open Finset Classical
noncomputable section

variable {s : ℕ}

def parentCode (r t : Fin (s+1)) (p : Fin (s+1) → Fin (s+1)) : Pointing (s+1) :=
  (r,t,fun i => p (r.succAbove i))

def decodeParent (f : Pointing (s+1)) (x : Fin (s+1)) : Fin (s+1) :=
  if h : x ≠ f.1 then f.2.2 (Fin.exists_succAbove_eq h).choose else f.1

theorem decode_code (r t : Fin (s+1)) (p : Fin (s+1) → Fin (s+1)) (hp : p r = r) :
    decodeParent (parentCode r t p) = p := by
  funext x
  change (if h : x ≠ r then p (r.succAbove (Fin.exists_succAbove_eq h).choose) else r) = p x
  by_cases h : x ≠ r
  · rw [dif_pos h,(Fin.exists_succAbove_eq h).choose_spec]
  · rw [dif_neg h,not_not.mp h,hp]

def connectedCode (f : Pointing (s+1)) : Prop :=
  ∀ B : Finset (Fin (s+1)), B.Nonempty → f.1 ∉ B → ∃ x ∈ B, decodeParent f x ∉ B

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] [Fintype ι]

def placements (I : Finset ι) (E : ι → Finset V) (v : V) (f : Pointing (s+1)) :=
  (univ : Finset (Fin (s+1) → ι)).filter
    (fun φ => (∀ x, φ x ∈ I) ∧ v ∈ E (φ f.2.1) ∧
      ∀ x, x ≠ f.1 → (E (φ x) ∩ E (φ (decodeParent f x))).Nonempty)

variable [Fintype V] (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)
    (S : Finset V) (v : V)

abbrev Observation (V ι : Type*) := Draw V × Priorities V ι

def presented (f : Pointing (s+1)) (φ : Fin (s+1) → ι) (o : Observation V ι) : Prop :=
  let y := o.1
  let J := canonicalFamily (allowedCliques I E S) E y.1 (drawWeight y) 1 (leafRank o.2)
  survives I E h (guardOn I E D H) (S.erase v) y ∧
  ∃ i b P, ∃ T : EncodedTrace (Fin (s+1)) J E y.1 (drawWeight y) 1 i b P,
    T.φ = φ ∧ T.root = f.1 ∧ T.par = decodeParent f ∧
    (s+1 < h → ∀ x ∈ E i, y.1 x = b → 1 < drawWeight y x)

def obsMass (p : ℝ) (o : Observation V ι) :=
  drawMass p o.1 / Fintype.card (Priorities V ι)

theorem encode_loss {m : ℕ} (hm : ∀ i ∈ I, 2 ≤ (E i).card) (p : ℝ)
    (o : Observation V ι) (hl : 0 < canonicalLoss I E p h D H m S v (s+1) o) :
    ∃ (c : Equiv.Perm (Fin (s+1)) → Pointing (s+1))
        (a : Equiv.Perm (Fin (s+1)) → (Fin (s+1) → ι)),
        Function.Injective a ∧ ∀ e, a e ∈ placements (allowedCliques I E S) E v (c e) ∧
          presented I E h D H S v (c e) (a e) o := by
  simp only [canonicalLoss] at hl
  split at hl
  case isFalse => exact (lt_irrefl _ hl).elim
  rename_i hok
  obtain ⟨hs,i,b,P,ht,_,hv,_,hterm⟩ := hok
  obtain ⟨T⟩ := ht.encode
  obtain ⟨t,htv⟩ := (T.cover v).mp hv
  have hinj := T.injective (fun j hj => hm j (mem_filter.mp (canonicalFamily_subset hj)).1)
  refine ⟨fun e => parentCode (e T.root) (e t) (T.relabel e).par,
    fun e => (T.relabel e).φ,?_,?_⟩
  · intro e e' hh
    have he : e.symm = e'.symm := Equiv.ext fun x => hinj (congrFun hh x)
    exact congrArg Equiv.symm he
  intro e
  let T' := T.relabel e
  have htv' : v ∈ E (T'.φ (e t)) := by
    change v ∈ E (T.φ (e.symm (e t)))
    rwa [Equiv.symm_apply_apply]
  have he := decode_code T'.root (e t) T'.par T'.rootPar
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_univ _,fun x => canonicalFamily_subset (T'.assigned x),htv',?_⟩
    intro x hx
    change (E (T'.φ x) ∩ E (T'.φ (decodeParent (parentCode T'.root (e t) T'.par) x))).Nonempty
    rw [he]
    obtain ⟨z,hz,_⟩ := T'.attach x hx
    rw [hz]
    exact singleton_nonempty _
  · exact ⟨hs,i,b,P,T',rfl,rfl,he.symm,hterm⟩

theorem canonical_charge {m : ℕ} (hm : ∀ i ∈ I, 2 ≤ (E i).card) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (s : ℕ) :
    ∃ code : Observation V ι → Equiv.Perm (Fin (s+1)) → Pointing (s+1), ∀ f,
      labelledMass (canonicalLoss I E p h D H m S v (s+1)) code f ≤
      ∑ φ ∈ placements (allowedCliques I E S) E v f,
        ∑ o, if presented I E h D H S v f φ o then obsMass p o else 0 := by
  apply labelled_transfer _ _ (presented I E h D H S v) _ _ _ (by omega)
    (encode_loss I E h D H S v hm p)
  · intro o
    have := drawMass_pos hp hp1 o.1
    simp only [canonicalLoss]
    split <;> positivity
  · intro o
    have := drawMass_pos hp hp1 o.1
    simp only [canonicalLoss,obsMass]
    split
    · exact le_rfl
    · positivity

end
end Erdos77Bounds

#print axioms Erdos77Bounds.canonical_charge
