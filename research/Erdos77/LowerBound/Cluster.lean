import Events

/-!
# Probability bounds for fixed supports

Retain survival off the added variable. For each fixed list of dangerous
cliques, choose a single requested colour for each edge of the union.
Other, possibly inconsistent, colour constraints can only decrease the mass.
-/
open Finset Real Classical
namespace Erdos77Bounds
noncomputable section

variable {V ι : Type*} [Fintype V] [DecidableEq V]
  {p Q : ℝ} {m D : ℕ} {L : Draw V → Prop}

/-- The two fixed-support estimates used in counting exceptional outcomes. -/
structure BitBounds (L : Draw V → Prop) (p Q : ℝ) (m D : ℕ) : Prop where
  pos : 0 ≤ Q
  basic : ∀ P : Finset V, P.card ≤ m*m → ∀ a : V → Bool,
    eventMass p (fun y => L y ∧ matchBits P a y) ≤
       3 * Q * ((1+p)/2)^P.card
  heavy : ∀ P : Finset V, P.card = m → ∀ a : V → Bool,
    eventMass p (fun y => L y ∧ matchBits P a y ∧ manyBits P D y) ≤
       3 * Q * (1 / ((m:ℝ)^60 * 2^m))

def threatened (E : ι → Finset V) (i : ι) (y : Draw V) : Prop :=
  ∃ b, Dangerous E y.1 (drawWeight y) 1 i b

omit [DecidableEq V] in
theorem requested_bit (E : ι → Finset V) (i : ι) (y : Draw V) (b : Bool)
    (hd : Dangerous E y.1 (drawWeight y) 1 i b) (x : V) (hx : x ∈ E i) :
    y.2.1 x = true ∨ y.1 x = b := by
  by_cases hf : drawWeight y x ≤ 1
  · exact .inl ((drawWeight_free y x).mp hf)
  · exact .inr (hd x hx (not_le.mp hf))

theorem BitBounds.heavy_one (B : BitBounds L p Q m D) (hp : 0 < p) (hp1 : p < 1)
    (E : ι → Finset V) (i : ι) (he : (E i).card = m) :
    eventMass p (fun y => L y ∧ threatened E i y ∧ manyBits (E i) D y) ≤
      6 * Q * (1 / ((m:ℝ)^60 * 2^m)) := by
  let A := fun (b : Bool) (y : Draw V) =>
    L y ∧ matchBits (E i) (fun _ => b) y ∧ manyBits (E i) D y
  apply le_trans (event_cover hp hp1 univ A
    (fun _ => 3 * Q * (1 / ((m:ℝ)^60 * 2^m))) ?_ (fun b _ => B.heavy _ he _))
  · rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring_nf
    exact le_rfl
  · rintro y ⟨hl,⟨b,hd⟩,hs⟩
    exact ⟨b, mem_univ _, hl, requested_bit E i y b hd, hs⟩

theorem BitBounds.pair (B : BitBounds L p Q m D) (hp : 0 < p) (hp1 : p < 1)
    (hm : 2 ≤ m) (heq : p = 10 * log m / m)
    (E : ι → Finset V) (i j : ι) (hi : (E i).card = m) (hj : (E j).card = m) :
    eventMass p (fun y => L y ∧ threatened E i y ∧ threatened E j y) ≤
      12 * (m:ℝ)^20 * Q * (2 ^ (E i ∩ E j).card / 2^(2*m)) := by
  let U := E i ∪ E j
  let A := fun (b : Bool × Bool) (y : Draw V) =>
    L y ∧ matchBits U (fun x => if x ∈ E i then b.1 else b.2) y
  have hu : U.card + (E i ∩ E j).card = 2*m := by
    unfold U
    rw [card_union_add_card_inter, hi, hj, two_mul]
  have hn : U.card ≤ 2*m := by omega
  have hcov (y : Draw V) (h : L y ∧ threatened E i y ∧ threatened E j y) :
      ∃ b ∈ (univ : Finset (Bool × Bool)), A b y := by
    obtain ⟨hl,⟨a,ha⟩,⟨b,hb⟩⟩ := h
    refine ⟨(a,b),mem_univ _,hl,?_⟩
    intro x hx
    dsimp only
    split
    · rename_i hx'
      exact requested_bit E i y a ha x hx'
    · rename_i hx'
      exact requested_bit E j y b hb x ((mem_union.mp hx).resolve_left hx')
  apply le_trans (event_cover hp hp1 univ A
    (fun _ => 3 * Q * ((1+p)/2)^U.card) hcov
    (fun _ _ => B.basic U (hn.trans (Nat.mul_le_mul_right m hm)) _))
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  have hQ := B.pos
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (q_size (by omega : 1 ≤ m) hn heq hp.le) (by positivity : 0 ≤ 3*Q)) (by positivity))
  rw [← hu, pow_add (2:ℝ)]
  have : (0:ℝ) < 2^(E i ∩ E j).card := by positivity
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem BitBounds.cluster (B : BitBounds L p Q m D) (hp : 0 < p) (hp1 : p < 1)
    (hm : 2 ≤ m) (heq : p = 10 * log m / m)
    (E : ι → Finset V) (J : Finset ι) {s : ℕ} (hj : J.card = s)
    (hs : s ≤ m) (hu : (J.biUnion E).card = s*(m-1)) :
    eventMass p (fun y => L y ∧ ∀ i ∈ J, threatened E i y) ≤
      3 * Q * (4 * (m:ℝ)^10 / 2^m)^s := by
  let U := J.biUnion E
  have hn : U.card ≤ s*m := hu.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have mem (x : V) (hx : x ∈ U) : ∃ i : J, x ∈ E i.val := by
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact ⟨⟨i,hi⟩,hx⟩
  let A := fun (b : J → Bool) (y : Draw V) =>
    L y ∧ matchBits U (fun x => if hx : x ∈ U then b (mem x hx).choose else false) y
  have hcov (y : Draw V) (h : L y ∧ ∀ i ∈ J, threatened E i y) :
      ∃ b ∈ (univ : Finset (J → Bool)), A b y := by
    let b (i : J) := (h.2 i i.property).choose
    refine ⟨b, mem_univ _, h.1, ?_⟩
    intro x hx
    simp only [dif_pos hx]
    let i := (mem x hx).choose
    exact requested_bit E i.val y (b i) (h.2 i i.property).choose_spec x (mem x hx).choose_spec
  apply le_trans (event_cover hp hp1 univ A
    (fun _ => 3 * Q * ((1+p)/2)^U.card) hcov
    (fun _ _ => B.basic U (hn.trans (Nat.mul_le_mul_right m hs)) _))
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hj,
    nsmul_eq_mul]
  have hQ := B.pos
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (q_size (by omega : 1 ≤ m) hn heq hp.le) (by positivity : 0 ≤ 3*Q)) (by positivity))
  have hpow : ((2:ℝ)^m)^s = 2^U.card * 2^s := by
    rw [← pow_mul, ← pow_add, show U.card + s = m*s by
      rw [show U.card = s*(m-1) from hu, ← Nat.mul_succ, show (m-1).succ = m by omega,
        Nat.mul_comm]]
  push_cast
  rw [div_pow, hpow, mul_pow, show (4:ℝ) = 2*2 by norm_num, mul_pow]
  apply le_of_eq
  field_simp

end
end Erdos77Bounds

#print axioms Erdos77Bounds.BitBounds.cluster
