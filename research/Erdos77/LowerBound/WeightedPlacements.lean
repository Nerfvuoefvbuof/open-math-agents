import Shapes
import Embed
import Leaf

/-!
# The leaf weight for a coded tree

The intensity of a leaf label uses its degree in the currently available
family. Multiplying by that degree compensates for a smaller intensity.
The distinguished vertex can cost one leaf factor, bounded here by two.
-/

namespace Erdos77Bounds

open Finset

variable {s m : ℕ} {b : ℝ}

theorem decodeParent_succAbove (f : Pointing (s+1)) (i : Fin s) :
    decodeParent f (f.1.succAbove i) = f.2.2 i := by
  have h := Fin.succAbove_ne f.1 i
  rw [decodeParent, dif_pos h,
    Fin.succAbove_right_inj.mp (Fin.exists_succAbove_eq h).choose_spec]

theorem parentLeaves_card (f : Pointing (s+1)) :
    (parentLeaves f.1 (decodeParent f)).card = leafCount f.2.2 := by
  classical
  unfold parentLeaves leafCount
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro h ⟨i, rfl⟩
    exact h _ (Fin.succAbove_ne f.1 i) (decodeParent_succAbove f i)
  · intro h y hy
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hy
    rw [decodeParent_succAbove]
    exact fun he => h ⟨i, he⟩

private lemma g_erase_le (hb' : b < 0.4) (l : ℕ) :
    g b ^ (l-1) ≤ 2 * g b ^ l := by
  cases l with
  | zero => norm_num
  | succ l =>
    rw [Nat.succ_sub_one, pow_succ]
    have h : 1 ≤ 2 * g b := by linarith [g_linear b]
    nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg (g_nonneg b) l)]

variable {V ι : Type*} [DecidableEq V]

/-- The leaf penalty at the actual degree through the attaching variable. -/
noncomputable def leafWeight (I : Finset ι) (E : ι → Finset V) (m : ℕ) (u : V) :=
  g (((I.filter fun i => u ∈ E i).card : ℝ) / (2:ℝ)^(m-1))

theorem leafWeight_degree (I : Finset ι) (E : ι → Finset V) (u : V)
    (hb : 0 < b) (hdeg : ((I.filter fun i => u ∈ E i).card : ℝ) ≤ b * (2:ℝ)^(m-1)) :
    ((I.filter fun i => u ∈ E i).card : ℝ) * leafWeight I E m u ≤
      b * (2:ℝ)^(m-1) * g b := by
  let c : ℝ := (I.filter fun i => u ∈ E i).card
  let q := (2:ℝ)^(m-1)
  have hq : 0 < q := by unfold q; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 < b*q := by positivity
  have ht := mul_g_le b (show 0 ≤ c / (b*q) by positivity) ((div_le_one hd).mpr hdeg)
  rw [show b * (c / (b*q)) = c / q by field_simp] at ht
  have hh := mul_le_mul_of_nonneg_left ht hd.le
  rw [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at hh
  exact hh

variable [Fintype ι] [DecidableEq ι]

/-- Bound the total charge of all placements of a fixed pointing. -/
theorem weighted_placements (I : Finset ι) (E : ι → Finset V) (v : V)
    (f : Pointing (s+1)) (label : ι → ι → V) (hp : connectedCode f)
    (hm : ∀ i ∈ I, (E i).card ≤ m)
    (hlab : ∀ i ∈ I, ∀ j ∈ I, (E i ∩ E j).Nonempty → label i j ∈ E i ∩ E j)
    (hb : 0 < b) (hb' : b < 0.4)
    (hdeg : ∀ u, ((I.filter fun i => u ∈ E i).card : ℝ) ≤ b * (2:ℝ)^(m-1)) :
    (∑ φ ∈ placements I E v f, ∏ x ∈ (parentLeaves f.1 (decodeParent f)).erase f.2.1,
      leafWeight I E m (label (φ x) (φ (decodeParent f x)))) ≤
        (b * (2:ℝ)^(m-1)) * (m * (b * (2:ℝ)^(m-1)))^s * (2 * (g b)^leafCount f.2.2) := by
  have h := weighted_embeddings I E v f.1 f.2.1 (decodeParent f) label (leafWeight I E m)
    hp hm hlab (by positivity : 0 ≤ b * (2:ℝ)^(m-1)) (g_nonneg b) (g_le_one hb.le)
    (fun _ => g_nonneg _) hdeg (fun u => leafWeight_degree I E u hb (hdeg u))
  rw [Fintype.card_fin, parentLeaves_card f] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (g_erase_le hb' (leafCount f.2.2)) (by positivity))
  conv_rhs at h' =>
    lhs
    rhs
    rhs
    rw [Nat.add_sub_cancel]
  apply le_trans _ h'
  apply le_of_eq
  refine sum_congr ?_ (fun _ _ => rfl)
  ext φ
  simp [placements]

end Erdos77Bounds

#print axioms Erdos77Bounds.weighted_placements
