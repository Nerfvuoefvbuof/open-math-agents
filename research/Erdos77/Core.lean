import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- DiagonalRamseyImpl.Question -/
namespace DiagonalRamseyImpl

/-- An eventual upper bound on the base in Erdős problem 77. -/
def EventualUpper (b : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → b ^ k < (n : ℝ) + 1 →
    ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S

end DiagonalRamseyImpl

/- DiagonalRamseyImpl.Graph -/
noncomputable section
namespace DiagonalRamseyImpl

open Finset
open scoped Classical

variable {ι : Type} {G : SimpleGraph ι} {X Y S : Finset ι} {v : ι} {k : ℕ}

/-- Exclude a clique on a specified vertex set. -/
def Avoid (G : SimpleGraph ι) (X : Finset ι) (k : ℕ) : Prop :=
  ∀ S ⊆ X, ¬ G.IsNClique k S

theorem Avoid.mono (h : Avoid G X k) (s : Y ⊆ X) : Avoid G Y k :=
  fun T ht ↦ h T (ht.trans s)

theorem Avoid.pos (h : Avoid G X k) : 0 < k :=
  Nat.pos_of_ne_zero fun he ↦ h ∅ (empty_subset _) (by simp [he])

/-- Neighbours of a pivot restricted to a set. -/
def nb (G : SimpleGraph ι) (X : Finset ι) (v : ι) : Finset ι :=
  X.filter (G.Adj v)

@[simp] theorem mem_nb {u : ι} : u ∈ nb G X v ↔ u ∈ X ∧ G.Adj v u := mem_filter

theorem nb_sub : nb G X v ⊆ X := filter_subset _ _

theorem Avoid.step (h : Avoid G X (k + 1)) (hv : v ∈ X) :
    Avoid G (nb G X v) k := by
  intro T ht hc
  exact h (insert v T) (insert_subset hv (ht.trans nb_sub))
    (hc.insert fun _ hi ↦ (mem_nb.mp (ht hi)).2)

theorem nb_union [DecidableEq ι] (G : SimpleGraph ι) (X Y : Finset ι) (v : ι) :
    nb G (X ∪ Y) v = nb G X v ∪ nb G Y v := by
  ext
  simp [or_and_right]

/-- Row partition, with the pivot kept separately. -/
theorem sum_nb (G : SimpleGraph ι) (hv : v ∈ X) (f : ι → ℝ) :
    ∑ i ∈ nb G X v, f i + ∑ i ∈ nb Gᶜ X v, f i + f v = ∑ i ∈ X, f i := by
  have eq : f v = ∑ i ∈ X, if v = i then f i else 0 := by simp [hv]
  conv_lhs => rhs; rw [eq]
  rw [nb, nb, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : v = i
  · subst i; simp
  · by_cases hi : G.Adj v i <;> simp [SimpleGraph.compl_adj, hi, h]

/-- Incidence matrix with a zero diagonal. -/
def link (G : SimpleGraph ι) (v i : ι) : ℝ := if G.Adj v i then 1 else 0

theorem link_symm (G : SimpleGraph ι) (i j : ι) : link G i j = link G j i := by
  unfold link
  rw [G.adj_comm]

theorem link_nonneg (G : SimpleGraph ι) (v i : ι) : 0 ≤ link G v i := by
  unfold link; split <;> simp

theorem link_le (G : SimpleGraph ι) (v i : ι) : link G v i ≤ 1 := by
  unfold link; split <;> simp

theorem sum_link (G : SimpleGraph ι) (X : Finset ι) (v : ι) :
    ∑ i ∈ X, link G v i = ((nb G X v).card : ℝ) := by
  rw [nb, ← sum_boole]
  rfl

/-- Twice the edge count. -/
def edges (G : SimpleGraph ι) (X : Finset ι) : ℝ := ∑ i ∈ X, ∑ j ∈ X, link G i j

theorem edges_eq (G : SimpleGraph ι) (X : Finset ι) :
    edges G X = ∑ i ∈ X, ((nb G X i).card : ℝ) := by simp only [edges, sum_link]

theorem edges_add (G : SimpleGraph ι) (X : Finset ι) :
    edges G X + edges Gᶜ X + X.card = (X.card : ℝ) ^ 2 := by
  rw [edges_eq, edges_eq]
  have h : ∑ i ∈ X, (((nb G X i).card : ℝ) + (nb Gᶜ X i).card + 1) =
      ∑ _ ∈ X, (X.card : ℝ) := by
    refine sum_congr rfl fun i hi ↦ ?_
    simpa using sum_nb G hi (fun _ ↦ (1 : ℝ))
  simpa [sum_add_distrib, sq] using h

/-- Red density at least `p` up to the diagonal. A missing blue edge includes
the case of a repeated vertex. -/
def Dense (G : SimpleGraph ι) (X : Finset ι) (p : ℝ) : Prop :=
  edges Gᶜ X ≤ (1 - p) * (X.card : ℝ) ^ 2

theorem blue_large {p : ℝ} (h : ¬ Dense G X p) :
    ∃ v ∈ X, (1 - p) * X.card < ((nb Gᶜ X v).card : ℝ) := by
  unfold Dense at h
  rw [edges_eq] at h
  apply exists_lt_of_sum_lt (f := fun _ ↦ (1 - p) * X.card)
  rw [sum_const, nsmul_eq_mul]
  linarith

variable [DecidableEq ι]

theorem edges_insert (G : SimpleGraph ι) (hv : v ∉ S) :
    edges G (insert v S) = edges G S + 2 * ∑ i ∈ S, link G v i := by
  simp only [edges, sum_insert hv, sum_add_distrib]
  have hh : ∑ i ∈ S, link G i v = ∑ i ∈ S, link G v i :=
    sum_congr rfl fun i _ ↦ link_symm G i v
  have hz : link G v v = 0 := by simp [link]
  rw [hh, hz]; ring

/-- If every dense subset has small mass, some active pivot has large blue mass.
The gap between `Q` and `1 - p` pays for omitting the vertices already selected. -/
theorem exists_pivot {μ : ι → ℝ} {Q η p : ℝ}
    (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    (hp : p < 1) (he : η < 1) (hg : Q ≤ (1 - η) * (1 - p))
    (hs : ∀ S ⊆ X, Dense G S p → ∑ i ∈ S, μ i ≤ η) :
    ∃ v ∈ X, 0 < μ v ∧ Q ≤ ∑ i ∈ nb Gᶜ X v, μ i := by
  let F := X.powerset.filter fun S ↦ Dense G S p ∧ ∀ i ∈ S, 0 < μ i
  have hF : (∅ : Finset ι) ∈ F := by
    apply mem_filter.mpr
    simp [Dense, edges]
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image card ⟨∅, hF⟩
  simp only [F, mem_filter, mem_powerset] at hS
  obtain ⟨sX, hd, ha⟩ := hS
  have hmass : 1 - η ≤ ∑ i ∈ X \ S, μ i := by
    linarith [sum_sdiff (f := μ) sX, hs S sX hd]
  have hout : ∀ v ∈ X \ S, 0 < μ v → (1 - p) * S.card < ∑ i ∈ S, link Gᶜ v i := by
    intro v hv hμ
    obtain ⟨hvx, hnS⟩ := mem_sdiff.mp hv
    by_contra! h
    have hi : Dense G (insert v S) p := by
      unfold Dense at hd ⊢
      rw [edges_insert _ hnS, card_insert_of_notMem hnS, Nat.cast_add, Nat.cast_one]
      linarith
    have hiF : insert v S ∈ F := by
      simp only [F, mem_filter, mem_powerset]
      refine ⟨insert_subset hvx sX, hi, fun i h ↦ ?_⟩
      rcases mem_insert.mp h with rfl | hm
      · exact hμ
      · exact ha i hm
    have := hmax _ hiF
    rw [card_insert_of_notMem hnS] at this
    omega
  by_contra! hbad
  have hslt : (∑ i ∈ X \ S, μ i) * ((1 - p) * S.card) <
      ∑ i ∈ X \ S, μ i * ∑ j ∈ S, link Gᶜ i j := by
    rw [sum_mul]
    apply sum_lt_sum
    · intro i hi
      rcases (hn i).eq_or_lt with hz | hz
      · simp [← hz]
      · exact (mul_lt_mul_of_pos_left (hout _ hi hz) hz).le
    · obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero
        (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr he) hmass))
      have hμ := (hn i).lt_of_ne (Ne.symm hne)
      exact ⟨i, hi, mul_lt_mul_of_pos_left (hout _ hi hμ) hμ⟩
  have hle : (∑ i ∈ X \ S, μ i * ∑ j ∈ S, link Gᶜ i j) ≤ (S.card : ℝ) * Q := by
    simp_rw [mul_sum]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj ↦ ?_
    calc
      _ ≤ ∑ i ∈ X, μ i * link Gᶜ i j :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ ↦
          mul_nonneg (hn i) (link_nonneg _ _ _)
      _ = ∑ i ∈ nb Gᶜ X j, μ i := by
        rw [nb, sum_filter]
        exact sum_congr rfl fun i _ ↦ by rw [link_symm]; simp [link]
      _ ≤ Q := (hbad j (sX hj) (ha _ hj)).le
  apply (not_lt_of_ge _ (hslt.trans_le hle))
  calc
    _ ≤ (S.card : ℝ) * ((1 - η) * (1 - p)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (1 - η) * ((1 - p) * S.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (mul_nonneg (by linarith) (by positivity))

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Powers -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

/-- Finite power mean inequality, including empty sets and zero masses. -/
theorem sum_powers {ι : Type} (S : Finset ι) {μ : ι → ℝ} (hn : ∀ i, 0 ≤ μ i)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∑ i ∈ S, μ i ^ s ≤ (S.card : ℝ) ^ (1 - s) * (∑ i ∈ S, μ i) ^ s := by
  have hh := Real.rpow_sum_le_const_mul_sum_rpow S (fun i ↦ μ i ^ s)
    ((one_le_inv₀ hs).mpr hs')
  simp only [abs_of_nonneg (Real.rpow_nonneg (hn _) s), Real.rpow_rpow_inv (hn _) hs.ne'] at hh
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ ↦
    Real.rpow_nonneg (hn i) s) s⁻¹) hh hs.le
  rwa [Real.rpow_inv_rpow (sum_nonneg fun i _ ↦ Real.rpow_nonneg (hn i) s) hs.ne',
    Real.mul_rpow (by positivity) (sum_nonneg fun i _ ↦ hn i), ← Real.rpow_mul (by positivity),
    sub_mul, inv_mul_cancel₀ hs.ne', one_mul] at h

/-- A tangent at a strictly positive point controls even a zero argument. -/
theorem power_tangent {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    x ^ (1 - d) ≤ exp (-d * log y) * (x + d * (y - x)) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x / y - 1 by linarith [div_nonneg hx hy.le])
    (sub_nonneg.mpr hd') (sub_le_self 1 hd)
  rw [show 1 + (x / y - 1) = x / y by ring, Real.div_rpow hx hy.le] at h
  have h' := (div_le_iff₀ (Real.rpow_pos_of_pos hy _)).mp h
  refine h'.trans_eq ?_
  rw [show (1 : ℝ) - d = 1 + -d by ring, Real.rpow_add hy, Real.rpow_one,
    Real.rpow_def_of_pos hy, mul_comm (log y)]
  field_simp
  ring

/-- Rescale the weights on a set by a factor near one. At an optimum the
contribution of that set is precisely its mass times the objective. -/
theorem marginal {s W A u : ℝ} (hs : 0 < s)
    (h : ∀ x : ℝ, 0 < x → A + (x ^ s - 1) * W ≤ A * (1 + (x - 1) * u) ^ s) :
    W = A * u := by
  let f : ℝ → ℝ := fun x ↦ A + (x ^ s - 1) * W - A * (1 + (x - 1) * u) ^ s
  have hmax : IsLocalMax f 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simpa [f] using sub_nonpos.mpr (h x hx)
  have ht := (((Real.hasDerivAt_rpow_const (x := 1) (p := s) (Or.inl one_ne_zero)).sub_const
    1).mul_const W).const_add A
  have hu := (((((hasDerivAt_id' (1 : ℝ)).sub_const 1).mul_const u).const_add 1).rpow_const
    (p := s) (Or.inl (by simp))).const_mul A
  have hz := hmax.hasDerivAt_eq_zero (ht.sub hu)
  simp only [Real.one_rpow, sub_self, zero_mul, add_zero, one_mul, mul_one] at hz
  exact mul_left_cancel₀ hs.ne' (show s * W = s * (A * u) by linarith)

/-- A strict derivative test with a one-sided conclusion. -/
theorem decreases {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  filter_upwards [self_mem_nhdsWithin, h.tendsto_slope_zero_right.eventually
    (gt_mem_nhds ha)] with t ht he
  change 0 < t at ht
  change t⁻¹ • (f (0 + t) - f 0) < (0 : ℝ) at he
  rw [smul_eq_mul, zero_add] at he
  exact sub_neg.mp (neg_of_mul_neg_right he (inv_pos.mpr ht).le)

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Kernels -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology

variable {ι : Type} {S : Finset ι}

/-- Positivity of the quadratic form on a finite set. -/
def Positive (S : Finset ι) (K : ι → ι → ℝ) : Prop :=
  ∀ f : ι → ℝ, 0 ≤ ∑ v ∈ S, ∑ i ∈ S, f v * f i * K v i

/-- A kernel that preserves positivity under entrywise multiplication. -/
structure Kernel (S : Finset ι) (K : ι → ι → ℝ) : Prop where
  schur : ∀ {A : ι → ι → ℝ}, Positive S A → Positive S (fun v i ↦ K v i * A v i)

theorem Kernel.positive {K : ι → ι → ℝ} (h : Kernel S K) : Positive S K := by
  have one : Positive S (fun _ _ ↦ 1) := by
    intro f
    simp_rw [mul_one, ← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  simpa only [mul_one] using h.schur one

theorem kernel_of_gram {κ : Type} (Y : Finset κ) {ν : κ → ℝ}
    (hn : ∀ y, 0 ≤ ν y) (e : ι → κ → ℝ) :
    Kernel S (fun v i ↦ ∑ y ∈ Y, ν y * e v y * e i y) := by
  constructor
  intro A h f
  simp_rw [sum_mul, mul_sum]
  conv_rhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro y _
  refine (mul_nonneg (hn y) (h (fun v ↦ f v * e v y))).trans_eq ?_
  simp_rw [mul_sum]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by ring

theorem Kernel.scale {K : ι → ι → ℝ} (h : Kernel S K) {c : ℝ} (hc : 0 ≤ c) :
    Kernel S (fun v i ↦ K v i * c) := by
  constructor
  intro A hA f
  refine (mul_nonneg (h.schur hA f) hc).trans_eq ?_
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem Kernel.add {K R : ι → ι → ℝ} (h : Kernel S K) (hr : Kernel S R) :
    Kernel S (fun v i ↦ K v i + R v i) := by
  constructor
  intro A hA f
  simpa only [add_mul, mul_add, sum_add_distrib] using add_nonneg (h.schur hA f) (hr.schur hA f)

theorem Kernel.pow {K : ι → ι → ℝ} (h : Kernel S K) (n : ℕ) :
    Kernel S (fun v i ↦ K v i ^ n) := by
  induction n with
  | zero =>
    constructor
    intro A hA
    simpa only [pow_zero, one_mul] using hA
  | succ n ih =>
    constructor
    intro A hA
    simpa only [pow_succ, mul_assoc] using ih.schur (h.schur hA)

/-- Coefficients of the polynomial used to compare one pair of moves. -/
structure Profile where
  z : ℚ
  C : ℚ
  A : ℚ
  B : ℚ
  w : ℚ
  A' : ℚ
  D : ℚ
  r : ℚ

namespace Profile

def factor (P : Profile) (s : ℝ) : ℝ := P.B * (1 + P.w * s) ^ 16 + P.D

def poly (P : Profile) (x y : ℝ) : ℝ := P.A * x + P.A' * y + P.factor (x + y) * (x * y)

/-- The other move reverses the order of the variables. Its partial tilt
and multiplier can be chosen independently. -/
def turn (P : Profile) (z r : ℚ) : Profile :=
  ⟨z, P.C, P.A', P.B, P.w, P.A, P.D, r⟩

theorem poly_swap (P : Profile) (z r : ℚ) (x y : ℝ) : P.poly x y = (P.turn z r).poly y x := by
  simp only [poly, factor, turn]
  rw [add_comm y x, mul_comm y x, add_comm ((P.A' : ℝ) * y)]

/-- Every monomial has nonnegative mean by Schur positivity. -/
theorem poly_mean (P : Profile) (ha : (0 : ℝ) ≤ P.A) (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w)
    (ha' : (0 : ℝ) ≤ P.A') (hd : (0 : ℝ) ≤ P.D)
    {R B : ι → ι → ℝ} (hR : Kernel S R) (hB : Kernel S B) (μ : ι → ℝ) :
    0 ≤ ∑ v ∈ S, μ v * ∑ i ∈ S, μ i * P.poly (R v i) (B v i) := by
  have one : Kernel S (fun _ _ ↦ 1) := by simpa only [pow_zero] using hR.pow 0
  have plus := hR.add hB
  have term := (((one.add (plus.scale hw)).pow 16).scale hb).add (one.scale hd)
  have hh := add_nonneg (((hR.scale ha).add (hB.scale ha')).positive μ) (term.schur (hR.schur hB.positive) μ)
  refine hh.trans_eq ?_
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ ?_
  simp only [poly, factor, one_mul, ← mul_add, mul_comm _ (P.w : ℝ), mul_comm _ (P.B : ℝ),
    mul_comm _ (P.A : ℝ), mul_comm _ (P.A' : ℝ), mul_assoc (μ v)]

end Profile

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Optimum -/
noncomputable section
namespace DiagonalRamseyImpl

open Finset Real

variable {ι : Type} {G : SimpleGraph ι} {X Y S : Finset ι}
  {d s h : ℝ} {μ ν : ι → ℝ}

/-- The entries are signed. We optimize with probabilities before taking powers. -/
def score (G : SimpleGraph ι) (d s h : ℝ) (μ ν : ι → ℝ) (X Y : Finset ι) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, μ i ^ s * ν j ^ h * (link G i j - d)

theorem score_swap : score G d s h μ ν X Y = score G d h s ν μ Y X := by
  unfold score
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by
    rw [link_symm G i j, mul_comm (μ i ^ s)]

theorem score_partition {v : ι} (hv : v ∈ X) :
    score G d s h μ ν (nb G X v) Y + score G d s h μ ν (nb Gᶜ X v) Y +
      score G d s h μ ν {v} Y = score G d s h μ ν X Y := by
  unfold score
  rw [sum_singleton]
  exact sum_nb _ hv _

/-- A probability vector on a finite set. Values off the set do not matter. -/
def simplex (X : Finset ι) : Set (ι → ℝ) :=
  Set.Icc (fun _ ↦ 0) (fun _ ↦ 1) ∩ {μ | ∑ i ∈ X, μ i = 1}

theorem simplex_nonempty (hX : X.Nonempty) : (simplex X).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := hX
  refine ⟨fun j ↦ if i = j then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro j; change (0 : ℝ) ≤ if i = j then 1 else 0; split <;> simp
  · intro j; change (if i = j then 1 else 0) ≤ (1 : ℝ); split <;> simp
  · change (∑ j ∈ X, if i = j then (1 : ℝ) else 0) = 1
    simp [hi]

theorem simplex_compact [Fintype ι] (X : Finset ι) : IsCompact (simplex X) := by
  unfold simplex
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum X
    (fun i _ ↦ continuous_apply i)) continuous_const)

/-- Normalization including zero total mass. -/
theorem normalize (hX : X.Nonempty) (hm : ∀ i, 0 ≤ μ i) :
    ∃ α ∈ simplex X, ∀ i ∈ X, μ i = (∑ j ∈ X, μ j) * α i := by
  classical
  rcases (sum_nonneg (s := X) fun i _ ↦ hm i).eq_or_lt with hz | hp
  · obtain ⟨α, ha⟩ := simplex_nonempty hX
    refine ⟨α, ha, fun i hi ↦ ?_⟩
    rw [← hz, zero_mul]
    exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ hm j).mp hz.symm i hi
  let α := fun i ↦ if i ∈ X then μ i / (∑ j ∈ X, μ j) else 0
  have he (i : ι) (hi : i ∈ X) : α i = μ i / (∑ j ∈ X, μ j) := by simp [α, hi]
  refine ⟨α, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    change 0 ≤ α i
    unfold α
    split
    · exact div_nonneg (hm i) hp.le
    · exact le_rfl
  · intro i
    change α i ≤ 1
    unfold α
    split
    · exact (div_le_one hp).mpr (single_le_sum (fun j _ ↦ hm j) (by assumption))
    · exact zero_le_one
  · change ∑ i ∈ X, α i = 1
    rw [sum_congr rfl he, ← sum_div, div_self hp.ne']
  · intro i hi
    rw [he i hi, mul_div_cancel₀ _ hp.ne']

/-- The maximum is recorded in homogeneous form for use with arbitrary test weights. -/
structure Optimum (G : SimpleGraph ι) (d s h : ℝ) (μ ν : ι → ℝ) (X Y : Finset ι) : Prop where
  row : μ ∈ simplex X
  col : ν ∈ simplex Y
  bound : ∀ α β : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
    score G d s h α β X Y ≤ score G d s h μ ν X Y * (∑ i ∈ X, α i) ^ s * (∑ j ∈ Y, β j) ^ h

theorem optimum_exists [Fintype ι] (G : SimpleGraph ι) (d : ℝ) (hs : 0 < s) (hh : 0 < h)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ μ ν, Optimum G d s h μ ν X Y := by
  have hc : Continuous (fun t : (ι → ℝ) × (ι → ℝ) ↦ score G d s h t.1 t.2 X Y) := by
    unfold score
    fun_prop (disch := first | positivity | exact Or.inr hs.le | exact Or.inr hh.le)
  obtain ⟨⟨μ, ν⟩, ⟨hμ, hν⟩, he⟩ := ((simplex_compact X).prod (simplex_compact Y)).exists_isMaxOn
    ((simplex_nonempty hX).prod (simplex_nonempty hY)) hc.continuousOn
  refine ⟨μ, ν, hμ, hν, fun α β ha hb ↦ ?_⟩
  obtain ⟨u, hu, eu⟩ := normalize hX ha
  obtain ⟨v, hv, ev⟩ := normalize hY hb
  have he' : score G d s h u v X Y ≤ score G d s h μ ν X Y := he (a := (u,v)) ⟨hu, hv⟩
  have hx := sum_nonneg (s := X) fun i _ ↦ ha i
  have hy := sum_nonneg (s := Y) fun j _ ↦ hb j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hx s)) (Real.rpow_nonneg hy h))
  unfold score
  simp only [sum_mul]
  refine le_of_eq (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_)
  rw [eu i hi, ev j hj, Real.mul_rpow hx (hu.1.1 i), Real.mul_rpow hy (hv.1.1 j)]
  ring

section Scaling

variable [DecidableEq ι]

/-- Multiply by `a` inside the test set and by `b` outside. -/
def scaleOn (μ : ι → ℝ) (S : Finset ι) (a b : ℝ) (i : ι) : ℝ :=
  (if i ∈ S then a else b) * μ i

theorem scaleOn_nn {a b : ℝ} (hn : ∀ i, 0 ≤ μ i) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) :
    0 ≤ scaleOn μ S a b i := mul_nonneg (by split <;> assumption) (hn i)

private theorem sum_scale (hS : S ⊆ X) (f : ι → ℝ) (a b : ℝ) :
    ∑ i ∈ X, (if i ∈ S then a else b) * f i =
      b * ∑ i ∈ X, f i + (a - b) * ∑ i ∈ S, f i := by
  have ht : ∑ i ∈ S, f i = ∑ i ∈ X, if i ∈ S then f i else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr hS]
  rw [ht, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by split <;> ring

theorem scaleOn_sum (hS : S ⊆ X) (a b : ℝ) :
    ∑ i ∈ X, scaleOn μ S a b i = b * ∑ i ∈ X, μ i + (a - b) * ∑ i ∈ S, μ i :=
  sum_scale hS μ a b

theorem scaleOn_score {a b : ℝ} (hS : S ⊆ X) (hn : ∀ i, 0 ≤ μ i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    score G d s h (scaleOn μ S a b) ν X Y =
      b ^ s * score G d s h μ ν X Y + (a ^ s - b ^ s) * score G d s h μ ν S Y := by
  unfold score
  rw [← sum_scale hS _ (a ^ s) (b ^ s)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [scaleOn, hi, Real.mul_rpow ha (hn i)]
    ring
  · simp [scaleOn, hi, Real.mul_rpow hb (hn i)]
    ring

end Scaling

namespace Optimum

variable (o : Optimum G d s h μ ν X Y)

include o

theorem row_nn (i : ι) : 0 ≤ μ i := o.row.1.1 i
theorem col_nn (i : ι) : 0 ≤ ν i := o.col.1.1 i
theorem rows : ∑ i ∈ X, μ i = 1 := o.row.2
theorem cols : ∑ i ∈ Y, ν i = 1 := o.col.2

theorem swap : Optimum G d h s ν μ Y X := by
  refine ⟨o.col, o.row, fun α β ha hb ↦ ?_⟩
  rw [score_swap, score_swap (μ := ν), mul_right_comm]
  exact o.bound _ _ hb ha

theorem row_score (hs : 0 < s) (hS : S ⊆ X) :
    score G d s h μ ν S Y = score G d s h μ ν X Y * (∑ i ∈ S, μ i) := by
  classical
  refine marginal hs fun x hx ↦ ?_
  have t := o.bound (scaleOn μ S x 1) ν (scaleOn_nn o.row_nn hx.le zero_le_one) o.col_nn
  rwa [scaleOn_score hS o.row_nn hx.le zero_le_one, Real.one_rpow, one_mul, scaleOn_sum hS,
    o.rows, one_mul, o.cols, Real.one_rpow, mul_one] at t

theorem col_score (hh : 0 < h) (hS : S ⊆ Y) :
    score G d s h μ ν X S = score G d s h μ ν X Y * (∑ i ∈ S, ν i) := by
  rw [score_swap, score_swap (X := X) (Y := Y)]
  exact o.swap.row_score hh hS

end Optimum

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Columns -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

theorem power_cancel {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s < 1)
    (h : u ≤ v ^ (1 - s) * u ^ s) : u ≤ v := by
  rcases hu.eq_or_lt with rfl | hu
  · exact hv
  apply (Real.rpow_le_rpow_iff hu.le hv (sub_pos.mpr hs)).mp
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu s)
  rwa [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]

/-- Column subset restriction at the optimum. -/
def Diffuse {ι : Type} (ν : ι → ℝ) (Y : Finset ι) (h t : ℝ) : Prop :=
  ∀ T ⊆ Y, (Y.card : ℝ) ^ t * (∑ i ∈ T, ν i) ≤
    (T.card : ℝ) ^ t * (∑ i ∈ T, ν i) ^ h

/-- Two auxiliary cutoffs for the comparison of column masses. -/
def Window (p d h t : ℝ) : Prop :=
  ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ ^ t = η ^ (1 - h) ∧
    p ^ h < d * (1 - η) * δ ^ (1 - h)

theorem eventually_window {p d j : ℝ} (hp : 0 < p) (hd : p < d) (hj : 1 < j) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Window p d (1 - e * j) (e * (j - 1)) := by
  have hd0 := hp.trans hd
  let η := (d - p) / (2 * d)
  let δ := η ^ (j / (j - 1))
  have hη : 0 < η := div_pos (sub_pos.mpr hd) (by positivity)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hη _
  have hx : p < d * (1 - η) := by
    unfold η
    field_simp
    linarith
  have cl : Continuous (fun e : ℝ ↦ p ^ (1 - e * j)) := by fun_prop (disch := exact hp.ne')
  have cr : Continuous (fun e : ℝ ↦ d * (1 - η) * δ ^ (1 - (1 - e * j))) := by
    fun_prop (disch := exact hδ.ne')
  have hh : ∀ᶠ e in 𝓝[>] (0 : ℝ), p ^ (1 - e * j) < d * (1 - η) * δ ^ (1 - (1 - e * j)) :=
    (cl.continuousWithinAt.eventually_lt cr.continuousWithinAt (by simpa using hx))
  filter_upwards [hh] with e he
  refine ⟨η, δ, hη, hδ, ?_, he⟩
  unfold δ
  rw [← Real.rpow_mul hη.le]
  congr 1
  have : 0 < j - 1 := by linarith
  field_simp
  ring

variable {ι : Type} {G : SimpleGraph ι} {X Y S V : Finset ι} {μ ν : ι → ℝ}
  {p d s h t η δ : ℝ}

theorem mass_mono (hn : ∀ i, 0 ≤ ν i) (hS : S ⊆ Y) :
    ∑ i ∈ S, ν i ≤ ∑ i ∈ Y, ν i :=
  sum_le_sum_of_subset_of_nonneg hS fun i _ _ ↦ hn i

private theorem Diffuse.small (hf : Diffuse ν Y h t) (hn : ∀ i, 0 ≤ ν i)
    (hY : Y.Nonempty) (hh : h < 1) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (he : δ ^ t = η ^ (1 - h))
    (hS : S ⊆ Y) (hc : (S.card : ℝ) ≤ δ * Y.card) :
    ∑ i ∈ S, ν i ≤ η := by
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hu := sum_nonneg (s := S) fun i _ ↦ hn i
  apply power_cancel hu hη.le hh
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy t)
  calc
    _ ≤ _ := hf S hS
    _ ≤ (δ * Y.card) ^ t * (∑ i ∈ S, ν i) ^ h :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hc ht.le)
        (Real.rpow_nonneg hu _)
    _ = _ := by rw [Real.mul_rpow hδ.le hy.le, he]; ring

private theorem light_power {x L : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hs : 0 < h) (hs' : h < 1) (hl : x * L ≤ 1) :
    x * L ^ (1 - h) ≤ x ^ h := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow hs.ne']
  have ht := Real.rpow_le_rpow (mul_nonneg hx.le hL) hl (sub_nonneg.mpr hs'.le)
  rw [Real.mul_rpow hx.le hL, Real.one_rpow] at ht
  calc
    _ = x ^ h * (x ^ (1 - h) * L ^ (1 - h)) := by
      rw [← mul_assoc, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) ht

private theorem Diffuse.lower (hf : Diffuse ν Y h t) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (hY : Y.Nonempty) (hh : 0 < h) (hh' : h < 1) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (he : δ ^ t = η ^ (1 - h)) :
    (1 - η) * (δ * Y.card) ^ (1 - h) ≤ ∑ i ∈ Y, ν i ^ h := by
  classical
  let L := δ * Y.card
  let T := Y.filter fun i ↦ 1 < ν i * L
  have hL : 0 ≤ L := by unfold L; positivity
  have hT : T ⊆ Y := filter_subset _ _
  have hc : (T.card : ℝ) ≤ L := by
    calc
      _ = ∑ _ ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ T, ν i * L := sum_le_sum fun i hi ↦ (mem_filter.mp hi).2.le
      _ = (∑ i ∈ T, ν i) * L := (sum_mul _ _ _).symm
      _ ≤ L := mul_le_of_le_one_left hL ((mass_mono hn hT).trans_eq hw)
  have hm := hf.small hn hY hh' ht hη hδ he hT hc
  have hm' : 1 - η ≤ ∑ i ∈ Y \ T, ν i := by
    linarith [sum_sdiff (f := ν) hT]
  calc
    _ ≤ (∑ i ∈ Y \ T, ν i) * L ^ (1 - h) :=
      mul_le_mul_of_nonneg_right hm' (Real.rpow_nonneg hL _)
    _ ≤ ∑ i ∈ Y \ T, ν i ^ h := by
      rw [sum_mul]
      refine sum_le_sum fun i hi ↦ light_power (hn i) hL hh hh' ?_
      exact le_of_not_gt fun hgt ↦ (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hgt⟩)
    _ ≤ _ := mass_mono (fun i ↦ Real.rpow_nonneg (hn i) h) sdiff_subset

theorem Diffuse.compare (hf : Diffuse ν Y h t) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (hY : Y.Nonempty) (hh : 0 < h) (hh' : h < 1) (ht : 0 < t)
    (hp : 0 < p) (hd : 0 < d) (win : Window p d h t) (hV : V ⊆ Y)
    (hred : d * ∑ i ∈ Y, ν i ^ h ≤ ∑ i ∈ V, ν i ^ h) :
    p ≤ ∑ i ∈ V, ν i := by
  obtain ⟨η, δ, hη, hδ, he, ht'⟩ := win
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hm := sum_nonneg (s := V) fun i _ ↦ hn i
  apply (Real.rpow_le_rpow_iff hp.le hm hh).mp
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy (1 - h))
  calc
    _ ≤ (Y.card : ℝ) ^ (1 - h) * (d * (1 - η) * δ ^ (1 - h)) :=
      mul_le_mul_of_nonneg_left ht'.le (by positivity)
    _ = d * ((1 - η) * (δ * Y.card) ^ (1 - h)) := by
      rw [Real.mul_rpow hδ.le hy.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.lower hn hw hY hh hh' ht hη hδ he) hd.le
    _ ≤ _ := hred
    _ ≤ _ := sum_powers V hn hh hh'.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hV)
        (sub_nonneg.mpr hh'.le)) (Real.rpow_nonneg hm _)

theorem Optimum.red_columns (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hpos : 0 < score G d s h μ ν X Y) {v : ι} (hv : v ∈ X) (hm : 0 < μ v) :
    d * ∑ i ∈ Y, ν i ^ h ≤ ∑ i ∈ nb G Y v, ν i ^ h := by
  classical
  have hrow := o.row_score hs (singleton_subset_iff.mpr hv)
  rw [sum_singleton] at hrow
  have ht : 0 < score G d s h μ ν {v} Y := hrow.symm ▸ mul_pos hpos hm
  have eq : score G d s h μ ν {v} Y =
      μ v ^ s * ((∑ i ∈ nb G Y v, ν i ^ h) - d * ∑ i ∈ Y, ν i ^ h) := by
    rw [score, sum_singleton, nb, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : G.Adj v i <;> simp [link, hi] <;> ring
  rw [eq] at ht
  exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right ht (Real.rpow_nonneg hm.le _)))

/-- The diagonal error in the row partition is bounded independently of the
sizes of the two sets, apart from the column power-sum factor. -/
theorem Optimum.singleton_le (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hh : 0 < h) (hh' : h < 1) (hd : 0 ≤ d) (hV : V ⊆ Y) (v : ι) :
    score G d s h μ ν {v} V ≤ (Y.card : ℝ) ^ (1 - h) := by
  have hμ := Real.rpow_le_rpow (o.row_nn v) (show μ v ≤ 1 from o.row.1.2 v) hs.le
  rw [Real.one_rpow] at hμ
  rw [score, sum_singleton]
  calc
    _ ≤ ∑ i ∈ V, ν i ^ h := by
      refine sum_le_sum fun i _ ↦ ?_
      have hn := Real.rpow_nonneg (o.col_nn i) h
      exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (o.row_nn v) s) hn)
        ((sub_le_self _ hd).trans (link_le _ _ _))).trans (mul_le_of_le_one_left hn hμ)
    _ ≤ ∑ i ∈ Y, ν i ^ h := mass_mono (fun i ↦ Real.rpow_nonneg (o.col_nn i) h) hV
    _ ≤ _ := by simpa [o.cols] using sum_powers Y o.col_nn hh hh'.le

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Tradeoff -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Filter Topology

/-- Multiplier on the red columns of total mass `m`. -/
def boost (m z : ℝ) := 1 - z + z / m

/-- Total mass of the changed column weights. -/
def tilt (m z h : ℝ) := m * boost m z ^ h⁻¹ + (1 - m) * (1 - z) ^ h⁻¹

/-- Relative entropy of the changed two-point distribution. -/
def charge (p z : ℝ) :=
  p * boost p z * log (boost p z) + (1 - p) * (1 - z) * log (1 - z)

theorem boost_pos {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z < 1) :
    0 < boost p z := add_pos_of_pos_of_nonneg (by linarith) (div_nonneg hz hp.le)

theorem boost_id {p : ℝ} (hp : 0 < p) (z : ℝ) :
    p * boost p z + (1 - p) * (1 - z) = 1 := by
  unfold boost
  field_simp
  ring

theorem tilt_ge {p z h : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hz : 0 ≤ z) (hz' : z < 1)
    (hh : 0 < h) (hh' : h ≤ 1) : 1 ≤ tilt p z h := by
  have t := (convexOn_rpow ((one_le_inv₀ hh).mpr hh')).2
    (Set.mem_Ici.mpr (boost_pos hp hz hz').le) (Set.mem_Ici.mpr (sub_nonneg.mpr hz'.le))
    hp.le (sub_nonneg.mpr hp') (by ring)
  simpa only [smul_eq_mul, boost_id hp, Real.one_rpow, tilt] using t

/-- Increasing the mass of the red columns decreases the cost of the tilt. -/
theorem tilt_le {p m z h : ℝ} (hp : 0 < p) (hm : p ≤ m) (hz : 0 ≤ z) (hz' : z < 1)
    (hh : 0 < h) (hh' : h ≤ 1) : tilt m z h ≤ tilt p z h := by
  have hm0 : 0 < m := hp.trans_le hm
  have hpm := (div_le_one hm0).mpr hm
  have t := (convexOn_rpow ((one_le_inv₀ hh).mpr hh')).2
    (Set.mem_Ici.mpr (boost_pos hp hz hz').le) (Set.mem_Ici.mpr (sub_nonneg.mpr hz'.le))
    (div_nonneg hp.le hm0.le) (sub_nonneg.mpr hpm) (by ring)
  have he : p / m * boost p z + (1 - p / m) * (1 - z) = boost m z := by
    unfold boost
    field_simp
    ring
  simp only [smul_eq_mul, he] at t
  unfold tilt
  refine add_le_add_left (mul_le_mul_of_nonneg_left t hm0.le) _ |>.trans_eq ?_
  field_simp
  ring

theorem tilt_deriv {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z < 1) (j : ℝ) :
    HasDerivAt (fun e ↦ tilt p z (1 - e * j)) (j * charge p z) 0 := by
  have dh := (((hasDerivAt_id' (0 : ℝ)).mul_const j).const_sub 1).fun_inv (by simp)
  have d := ((dh.const_rpow (boost_pos hp hz hz')).const_mul p).add
    ((dh.const_rpow (sub_pos.mpr hz')).const_mul (1 - p))
  convert d using 1 <;> try rfl
  simp only [charge, zero_mul, sub_zero, one_pow, div_one, inv_one, Real.rpow_one]
  ring

/-- First derivative of the sum of the two tangent bounds.
`y` is the point of tangency and `q` is the blue mass of the pivot. -/
def rate (p j w a b y z q : ℝ) :=
  z * ((1 - q) * (-a - j * log p - w * log (1 - y)) + w * (q - y)) +
  q * (-b + j * charge p z - w * log y) + w * (y - q)

/-- Checkable infinitesimal tradeoff at a cutoff `Q`. -/
def Feasible (p w a b Q : ℝ) : Prop :=
  ∃ y z : ℝ, 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧
    rate p 1 w a b y z Q < 0 ∧ rate p 1 w a b y z 1 < 0

private def major (p j w a b y z q e : ℝ) :=
  z * exp (e * (-a - j * log p - w * log (1 - y))) * (1 - q + e * w * (q - y)) +
  exp (e * (-b - w * log y)) * (q + e * w * (y - q)) * tilt p z (1 - e * j)

private theorem major_deriv {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hz' : z < 1)
    (j w a b y q : ℝ) :
    HasDerivAt (major p j w a b y z q) (rate p j w a b y z q) 0 := by
  have t := hasDerivAt_id' (0 : ℝ)
  have d₁ := (((t.mul_const (-a - j * log p - w * log (1 - y))).exp).const_mul z).mul
    (((t.mul_const w).mul_const (q - y)).const_add (1 - q))
  have d₂ := (((t.mul_const (-b - w * log y)).exp).mul
    (((t.mul_const w).mul_const (y - q)).const_add q)).mul (tilt_deriv hp hz hz' j)
  convert d₁.add d₂ using 1 <;> try rfl
  simp only [rate, Pi.mul_apply, zero_mul, add_zero, exp_zero, sub_zero, mul_one, one_mul]
  have he : tilt p z 1 = 1 := by simpa [tilt] using boost_id hp z
  rw [he]
  ring

private theorem major_zero {p : ℝ} (hp : 0 < p) (j w a b y z q : ℝ) :
    major p j w a b y z q 0 = z + (1 - z) * q := by
  have he : tilt p z 1 = 1 := by simpa [tilt] using boost_id hp z
  simp [major, he]
  ring

/-- The non-infinitesimal inequality for the graph argument. The same positive
gap `δ` works for every permitted pivot. -/
def Local (p j e w a b Q : ℝ) : Prop :=
  ∃ z δ : ℝ, 0 < z ∧ z < 1 ∧ 0 < δ ∧
    ∀ q m : ℝ, Q ≤ q → q ≤ 1 → p ≤ m → m ≤ 1 →
      z * exp (-e * a) * (1 - q) ^ (1 - e * w) * m ^ (1 - e * j) +
      m * exp (-e * b) * q ^ (1 - e * w) * tilt m z (1 - e * j) ^ (1 - e * j) + δ ≤
      m * (z + (1 - z) * q)

private theorem major_bounds {p j e w y z q m : ℝ} (a b : ℝ) (hp : 0 < p)
    (hy : 0 < y) (hy' : y < 1) (hz : 0 < z) (hz' : z < 1)
    (hw : 0 ≤ e * w) (hw' : e * w ≤ 1) (hj : 0 ≤ e * j) (hj' : e * j < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : p ≤ m) (hm' : m ≤ 1) :
    z * exp (-e * a) * (1 - q) ^ (1 - e * w) * m ^ (1 - e * j) +
      m * exp (-e * b) * q ^ (1 - e * w) * tilt m z (1 - e * j) ^ (1 - e * j) ≤
      m * major p j w a b y z q e := by
  have hm0 : 0 < m := hp.trans_le hm
  have h₁ := power_tangent (sub_nonneg.mpr hq') (sub_pos.mpr hy') hw hw'
  have h₂ := power_tangent hq hy hw hw'
  have h₃ : m ^ (1 - e * j) ≤ m * exp (-(e * j) * log p) := by
    rw [Real.rpow_def_of_pos hm0, show log m * (1 - e * j) = log m + -(e * j) * log m
      by ring, exp_add, exp_log hm0]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (log_le_log hp hm) (by linarith))) hm0.le
  have hh := sub_pos.mpr hj'
  have hh' := sub_le_self 1 hj
  have ht := tilt_ge hm0 hm' hz.le hz' hh hh'
  have h₄ := (Real.rpow_le_self_of_one_le ht hh').trans (tilt_le hp hm hz.le hz' hh hh')
  have hp₁ := (Real.rpow_nonneg (sub_nonneg.mpr hq') (1 - e * w)).trans h₁
  have hp₂ := (Real.rpow_nonneg hq (1 - e * w)).trans h₂
  have hp₃ := zero_le_one.trans ht
  unfold major
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ z * exp (-e * a) * (exp (-(e * w) * log (1 - y)) *
          (1 - q + e * w * (1 - y - (1 - q)))) * (m * exp (-(e * j) * log p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₃ (by positivity)
            (mul_nonneg (by positivity) hp₁)
      _ = _ := by
        rw [show e * (-a - j * log p - w * log (1 - y)) =
            -e * a + -(e * w) * log (1 - y) + -(e * j) * log p by ring, exp_add, exp_add]
        ring
  · calc
      _ ≤ m * exp (-e * b) * (exp (-(e * w) * log y) * (q + e * w * (y - q))) *
          tilt p z (1 - e * j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₄
            (Real.rpow_nonneg hp₃ _) (mul_nonneg (by positivity) hp₂)
      _ = _ := by
        rw [show e * (-b - w * log y) = -e * b + -(e * w) * log y by ring, exp_add]
        ring

private theorem major_gap {p j e w a b y z Q : ℝ} (hQ : Q < 1)
    (hl : major p j w a b y z Q e < z + (1 - z) * Q)
    (hr : major p j w a b y z 1 e < z + (1 - z) * 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, Q ≤ q → q ≤ 1 →
      major p j w a b y z q e + d ≤ z + (1 - z) * q := by
  let d := min (z + (1 - z) * Q - major p j w a b y z Q e)
    (z + (1 - z) * 1 - major p j w a b y z 1 e)
  refine ⟨d, lt_min (sub_pos.mpr hl) (sub_pos.mpr hr), fun q hq hq' ↦ ?_⟩
  have u : d ≤ z + (1 - z) * Q - major p j w a b y z Q e := min_le_left _ _
  have v : d ≤ z + (1 - z) * 1 - major p j w a b y z 1 e := min_le_right _ _
  have he : (1 - Q) * major p j w a b y z q e =
      (1 - q) * major p j w a b y z Q e + (q - Q) * major p j w a b y z 1 e := by
    unfold major
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hQ)
  linarith only [he, mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hq)]

private theorem to_local {p j w a b y z Q : ℝ} (hp : 0 < p) (hj : 0 < j) (hw : 0 < w)
    (hy : 0 < y) (hy' : y < 1) (hz : 0 < z) (hz' : z < 1)
    (hQ : 0 ≤ Q) (hQ' : Q < 1)
    (hl : rate p j w a b y z Q < 0) (hr : rate p j w a b y z 1 < 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Local p j e w a b Q := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hj)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)),
    decreases (major_deriv hp hz.le hz' _ _ _ _ _ _) hl,
    decreases (major_deriv hp hz.le hz' _ _ _ _ _ _) hr] with e he hj₀ hw₀ h₁ h₂
  change 0 < e at he
  rw [major_zero hp] at h₁ h₂
  obtain ⟨d, hd, ht⟩ := major_gap hQ' h₁ h₂
  refine ⟨z, p * d, hz, hz', mul_pos hp hd, fun q m hq hq' hm hm' ↦ ?_⟩
  have hh := major_bounds a b hp hy hy' hz hz' (mul_pos he hw).le
    ((lt_div_iff₀ hw).mp hw₀).le (mul_pos he hj).le ((lt_div_iff₀ hj).mp hj₀)
    (hQ.trans hq) hq' hm hm'
  exact (add_le_add hh (mul_le_mul_of_nonneg_right hm hd.le)).trans
    ((mul_add _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_left (ht q hq hq') (hp.le.trans hm)))

/-- Small slack in the pivot mass, followed by a sufficiently small power
parameter, turns the two strict tests into a uniform gain. -/
theorem Feasible.local_gain {p w a b Q : ℝ} (h : Feasible p w a b Q) (hp : 0 < p)
    (hw : 0 < w) (hQ : 0 ≤ Q) (hQ' : Q < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), Local (p - r) (1 + r) e w a b Q := by
  obtain ⟨y, z, hy, hy', hz, hz', h₁, h₂⟩ := h
  have hb : 0 < boost (p - 0) z := by simpa using boost_pos hp hz.le hz'
  have hp₀ : p - 0 ≠ 0 := by simpa using hp.ne'
  have ht (q : ℝ) (hq : rate p 1 w a b y z q < 0) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), rate (p - r) (1 + r) w a b y z q < 0 := by
    have hc : ContinuousAt (fun r ↦ rate (p - r) (1 + r) w a b y z q) 0 := by
      unfold rate charge boost
      unfold boost at hb
      fun_prop (disch := first | positivity | exact hp₀ | exact hb.ne')
    exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hq))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    ht Q h₁, ht 1 h₂] with r hr hr' hl hu
  change 0 < r at hr
  exact to_local (sub_pos.mpr hr') (by positivity) hw hy hy' hz hz' hQ hQ' hl hu

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Moves -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset

variable {ι : Type} {G : SimpleGraph ι} {X Y S V : Finset ι}
  {μ ν : ι → ℝ} {d s h t P L p j e w a b Q z : ℝ}

/-- Homogeneous estimate for the weighted signed incidence matrix. -/
def MatrixBound (G : SimpleGraph ι) (d s h : ℝ) (X Y : Finset ι) (L : ℝ) : Prop :=
  ∀ α β : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
    score G d s h α β X Y ≤ L * (∑ i ∈ X, α i) ^ s * (∑ j ∈ Y, β j) ^ h

theorem MatrixBound.mono (hL : MatrixBound G d s h X Y L) (hp : L ≤ P) :
    MatrixBound G d s h X Y P := by
  intro α β ha hb
  exact (hL α β ha hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (sum_nonneg fun i _ ↦ ha i) _))
    (Real.rpow_nonneg (sum_nonneg fun i _ ↦ hb i) _))

theorem failed_bound [Fintype ι] (hs : 0 < s) (hh : 0 < h) (hl : 0 ≤ L)
    (hf : ¬ MatrixBound G d s h X Y L) :
    X.Nonempty ∧ Y.Nonempty ∧ ∃ μ ν, Optimum G d s h μ ν X Y ∧ L < score G d s h μ ν X Y := by
  have hn : X.Nonempty ∧ Y.Nonempty := by
    by_contra! hbad
    apply hf
    intro α β ha hb
    have hu := mul_nonneg (mul_nonneg hl (Real.rpow_nonneg
      (sum_nonneg (s := X) fun i _ ↦ ha i) s)) (Real.rpow_nonneg
      (sum_nonneg (s := Y) fun i _ ↦ hb i) h)
    rcases X.eq_empty_or_nonempty with hx | hx
    · simpa [hx, score] using hu
    · have hy := hbad hx
      simpa [hy, score] using hu
  obtain ⟨μ, ν, ho⟩ := optimum_exists G d hs hh hn.1 hn.2
  refine ⟨hn.1, hn.2, μ, ν, ho, ?_⟩
  exact lt_of_not_ge fun he ↦ hf (MatrixBound.mono ho.bound he)

theorem Optimum.diffuse (o : Optimum G d s h μ ν X Y) (hh : 0 < h)
    (hl : 0 < L) (he : L * (Y.card : ℝ) ^ t ≤ score G d s h μ ν X Y)
    (hf : ∀ T ⊂ Y, MatrixBound G d s h X T (L * (T.card : ℝ) ^ t)) : Diffuse ν Y h t := by
  intro T ht
  rcases eq_or_ssubset_of_subset ht with rfl | hs
  · simp [o.cols]
  have hT := hf T hs μ ν o.row_nn o.col_nn
  rw [o.col_score hh ht, o.rows, Real.one_rpow, mul_one] at hT
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (sum_nonneg fun i _ ↦ o.col_nn i)).trans hT

theorem Optimum.blue_test (o : Optimum G d s h μ ν X Y) (hs : 0 < s) (hh : 0 < h)
    (hz : 0 < z) (hz' : z < 1) (hS : S ⊆ X) (hV : V ⊆ Y)
    {q m : ℝ} (eq : ∑ i ∈ S, μ i = q) (em : ∑ j ∈ V, ν j = m) (hm : 0 < m)
    (hB : MatrixBound G d s h S Y L) :
    m * (1 - z) * (score G d s h μ ν X Y * q) + z * score G d s h μ ν S V ≤
      m * (L * q ^ s * tilt m z h ^ h) := by
  classical
  have ha := boost_pos hm hz.le hz'
  have hb := sub_pos.mpr hz'
  have hn := Real.rpow_nonneg ha.le h⁻¹
  have hn' := Real.rpow_nonneg hb.le h⁻¹
  let β := scaleOn ν V (boost m z ^ h⁻¹) ((1 - z) ^ h⁻¹)
  have he : ∑ i ∈ Y, β i = tilt m z h := by
    unfold β tilt
    rw [scaleOn_sum hV, o.cols, em]
    ring
  have ht := hB μ β o.row_nn (scaleOn_nn o.col_nn hn hn')
  rw [eq, he, score_swap, scaleOn_score hV o.col_nn hn hn',
    Real.rpow_inv_rpow ha.le hh.ne', Real.rpow_inv_rpow hb.le hh.ne',
    score_swap (X := Y), score_swap (X := V), o.row_score hs hS, eq] at ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht hm.le)
  unfold boost
  field_simp
  ring

theorem Optimum.red_test (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hl : 0 ≤ L) {v : ι} (hv : v ∈ X) {q m : ℝ}
    (eq : ∑ i ∈ nb Gᶜ X v, μ i = q) (em : ∑ j ∈ V, ν j = m)
    (hR : MatrixBound G d s h (nb G X v) V L) :
    score G d s h μ ν (nb G X v) V ≤ L * (1 - q) ^ s * m ^ h := by
  have hn := sum_nonneg (s := nb G X v) fun i _ ↦ o.row_nn i
  have hq : (∑ i ∈ nb G X v, μ i) ≤ 1 - q := by
    linarith [sum_nb G hv μ, o.rows, o.row_nn v]
  have hm := sum_nonneg (s := V) fun i _ ↦ o.col_nn i
  rw [em] at hm
  have ht := hR μ ν o.row_nn o.col_nn
  rw [em] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hq hs.le) hl) (Real.rpow_nonneg hm _))

/-- If both smaller games obey their bounds, the optimum must be small.
The score of the pivot row accounts for the fact that a vertex is not its
own neighbour in either colour. -/
theorem Local.restrictions (hl : Local p j e w a b Q)
    (hp : 0 < p) (hd : 0 < d) (hs : 0 < 1 - e * w) (hh : 0 < 1 - e * j)
    (hh' : 1 - e * j < 1) (ht : 0 < t) (win : Window p d (1 - e * j) t) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type} (G : SimpleGraph ι) (X Y : Finset ι) (μ ν : ι → ℝ) (v : ι),
      let s := 1 - e * w
      let h := 1 - e * j
      let P := score G d s h μ ν X Y
      Optimum G d s h μ ν X Y → Y.Nonempty → 0 < P → Diffuse ν Y h t →
      v ∈ X → 0 < μ v → Q ≤ ∑ i ∈ nb Gᶜ X v, μ i →
      MatrixBound G d s h (nb G X v) (nb G Y v) (P * exp (-e * a)) →
      MatrixBound G d s h (nb Gᶜ X v) Y (P * exp (-e * b)) →
      P * δ ≤ (Y.card : ℝ) ^ (1 - h) := by
  obtain ⟨z, δ, hz, hz', hδ, gain⟩ := hl
  refine ⟨δ, hδ, ?_⟩
  intro ι G X Y μ ν v s h P o hY hP hf hv hμ hQ hR hB
  let V := nb G Y v
  let m := ∑ i ∈ V, ν i
  let q := ∑ i ∈ nb Gᶜ X v, μ i
  have hm : p ≤ m := hf.compare o.col_nn o.cols hY hh hh' ht hp hd win nb_sub
    (o.red_columns hs hP hv hμ)
  have hm' : m ≤ 1 := (mass_mono o.col_nn nb_sub).trans_eq o.cols
  have hq' : q ≤ 1 := (mass_mono o.row_nn nb_sub).trans_eq o.rows
  have blue := o.blue_test hs hh hz hz' nb_sub (show V ⊆ Y from nb_sub)
    (q := q) (m := m) rfl rfl (hp.trans_le hm) hB
  have red := o.red_test hs (mul_nonneg hP.le (exp_pos _).le) hv
    (q := q) (V := V) (m := m) rfl rfl hR
  have part := score_partition (G := G) (d := d) (s := s) (h := h) (μ := μ) (ν := ν) (Y := V) hv
  rw [o.col_score hh nb_sub] at part
  have err := o.singleton_le hs hh hh' hd.le (show V ⊆ Y from nb_sub) v
  have hg := mul_le_mul_of_nonneg_left (gain q m hQ hq' hm hm') hP.le
  have hsmall := mul_le_of_le_one_left
    (Real.rpow_nonneg (show 0 ≤ (Y.card : ℝ) by positivity) (1 - h)) hz'.le
  have hzerr := (mul_le_mul_of_nonneg_left err hz.le).trans hsmall
  linarith only [blue, mul_le_mul_of_nonneg_left red hz.le,
    congrArg (z * ·) part, hzerr, hg]

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Game -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset

variable {ι : Type} [DecidableEq ι] {G : SimpleGraph ι} {X Y S T : Finset ι}
  {k m l : ℕ} {a b c D p d j e w Q : ℝ}

/-- The current forbidden cliques. -/
structure Game (G : SimpleGraph ι) (X Y : Finset ι) (k m l : ℕ) : Prop where
  red : Avoid G (X ∪ Y) k
  blueX : Avoid Gᶜ X m
  blueY : Avoid Gᶜ Y l

theorem Game.restrict (h : Game G X Y k m l) (hS : S ⊆ X) (hT : T ⊆ Y) :
    Game G S T k m l :=
  ⟨h.red.mono (union_subset_union hS hT), h.blueX.mono hS, h.blueY.mono hT⟩

theorem Game.redMove (h : Game G X Y (k + 1) m l) {v : ι} (hv : v ∈ X) :
    Game G (nb G X v) (nb G Y v) k m l := by
  refine ⟨?_, h.blueX.mono nb_sub, h.blueY.mono nb_sub⟩
  rw [← nb_union]
  exact h.red.step (mem_union_left _ hv)

theorem Game.blueMove (h : Game G X Y k (m + 1) l) {v : ι} (hv : v ∈ X) :
    Game G (nb Gᶜ X v) Y k m l :=
  ⟨(h.restrict nb_sub Subset.rfl).red, h.blueX.step hv, h.blueY⟩

/-- An affine potential in the remaining clique orders. -/
def budget (a b c D : ℝ) (k m l : ℕ) : ℝ := a * k + b * m + c * l + D

/-- The factor on the right of the homogeneous estimate. -/
def allowance (e j a b c D : ℝ) (k m l : ℕ) (Y : Finset ι) : ℝ :=
  exp (e * budget a b c D k m l) * (Y.card : ℝ) ^ (e * (j - 1))

omit [DecidableEq ι] in
theorem allowance_pos (e j a b c D : ℝ) (k m l : ℕ) (hY : Y.Nonempty) :
    0 < allowance e j a b c D k m l Y := by
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  exact mul_pos (exp_pos _) (Real.rpow_pos_of_pos hy _)

/-- It suffices to find a suitable pivot whenever an optimum would violate
the proposed bound. -/
def Pivots (G : SimpleGraph ι) (d j e w a b c D Q : ℝ) : Prop :=
  ∀ (X Y : Finset ι) (k m l : ℕ) (μ ν : ι → ℝ), Game G X Y k m l →
    Optimum G d (1 - e * w) (1 - e * j) μ ν X Y →
    allowance e j a b c D k m l Y < score G d (1 - e * w) (1 - e * j) μ ν X Y →
    ∃ v ∈ X, 0 < μ v ∧ Q ≤ ∑ i ∈ nb Gᶜ X v, μ i

theorem zero_pivots (G : SimpleGraph ι) (d j e w a b c D : ℝ) :
    Pivots G d j e w a b c D 0 := by
  intro X Y k m l μ ν _ o _
  obtain ⟨v, hv, hμ⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne o.rows one_ne_zero)
  exact ⟨v, hv, (o.row_nn v).lt_of_ne (Ne.symm hμ), sum_nonneg fun i _ ↦ o.row_nn i⟩

omit [DecidableEq ι] in
private theorem after_red (ht : 0 < e * (j - 1)) (hT : T ⊆ Y) :
    allowance e j a b c D k m l T ≤
    allowance e j a b c D (k + 1) m l Y * exp (-e * a) := by
  unfold allowance
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  have he : e * budget a b c D (k + 1) m l + -e * a = e * budget a b c D k m l := by
    simp only [budget, Nat.cast_add, Nat.cast_one]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast card_le_card hT) ht.le) (exp_pos _).le

omit [DecidableEq ι] in
private theorem after_blue :
    allowance e j a b c D k m l Y =
    allowance e j a b c D k (m + 1) l Y * exp (-e * b) := by
  unfold allowance
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, ← exp_add]
  congr 2
  simp only [budget, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform two-set estimate at a single weight. The terminal comparison with
the column count is required for every state, even in the middle of a play. -/
theorem Local.run (hl : Local p j e w a b Q) (hp : 0 < p) (hd : 0 < d)
    (hs : 0 < 1 - e * w) (hh : 0 < 1 - e * j) (hh' : 1 - e * j < 1)
    (ht : 0 < e * (j - 1)) (win : Window p d (1 - e * j) (e * (j - 1))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (c D : ℝ),
        (∀ (X Y : Finset ι) (k m l : ℕ), Game G X Y k m l →
          (Y.card : ℝ) ^ (1 - (1 - e * j)) ≤ allowance e j a b c D k m l Y * δ) →
        Pivots G d j e w a b c D Q →
        ∀ (X Y : Finset ι) (k m l : ℕ), Game G X Y k m l →
          MatrixBound G d (1 - e * w) (1 - e * j) X Y (allowance e j a b c D k m l Y) := by
  obtain ⟨δ, hδ, step⟩ := hl.restrictions hp hd hs hh hh' ht win
  refine ⟨δ, hδ, ?_⟩
  intro ι _ _ G c D terminal pivot X Y k m l g
  generalize he : k + m + Y.card = N
  induction N using Nat.strong_induction_on generalizing k m X Y with
  | h N ih =>
    by_contra hf
    obtain ⟨_, hy, μ, ν, o, hfail⟩ := failed_bound hs hh
      (show 0 ≤ allowance e j a b c D k m l Y from
        mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by positivity) _)) hf
    have hpos := (allowance_pos _ _ _ _ _ _ _ _ _ hy).trans hfail
    have spread : Diffuse ν Y (1 - e * j) (e * (j - 1)) := by
      refine o.diffuse hh (exp_pos (e * budget a b c D k m l)) hfail.le ?_
      intro T hT
      have hcard := card_lt_card hT
      exact ih (k + m + T.card) (by omega) X T k m (g.restrict Subset.rfl hT.1) rfl
    obtain ⟨v, hv, hm, hQ⟩ := pivot X Y k m l μ ν g o hfail
    have small := step G X Y μ ν v o hy hpos spread hv hm hQ
    apply (not_lt_of_ge (terminal X Y k m l g))
    refine (mul_lt_mul_of_pos_right hfail hδ).trans_le (small ?_ ?_)
    · cases k with
      | zero => exact (Nat.not_lt_zero _ g.red.pos).elim
      | succ k =>
        have hc := card_le_card (nb_sub (G := G) (X := Y) (v := v))
        have red := ih (k + m + (nb G Y v).card) (by omega) _ _ _ _ (g.redMove hv) rfl
        exact red.mono ((after_red ht nb_sub).trans
          (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))
    · cases m with
      | zero => exact (Nat.not_lt_zero _ g.blueX.pos).elim
      | succ m =>
        have blue := ih (k + m + Y.card) (by omega) _ _ _ _ (g.blueMove hv) rfl
        exact blue.mono (after_blue.le.trans
          (mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le))

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Concentration -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset

variable {ι : Type} {G : SimpleGraph ι} {X Y S : Finset ι}
  {μ ν : ι → ℝ} {d s s₀ h L η : ℝ}

private theorem power_compare (hn : ∀ i, 0 ≤ μ i) (hs : 0 < s) (h₀ : s < s₀)
    (S : Finset ι) :
    (∑ i ∈ S, μ i ^ (s / s₀)) ^ s₀ ≤
      (S.card : ℝ) ^ (s₀ - s) * (∑ i ∈ S, μ i) ^ s := by
  have hp := hs.trans h₀
  have hs' := div_pos hs hp
  have hd := (div_le_one hp).mpr h₀.le
  have ht := sum_powers S hn hs' hd
  have hu := Real.rpow_le_rpow
    (sum_nonneg (s := S) fun i _ ↦ Real.rpow_nonneg (hn i) (s / s₀)) ht hp.le
  have hm := sum_nonneg (s := S) fun i _ ↦ hn i
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hm,
    sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'] at hu

/-- Control concentration on a set by using an estimate with a larger
row exponent on the same board. -/
theorem Optimum.small_mass (o : Optimum G d s h μ ν X Y) (hs : 0 < s)
    (hs' : s < 1) (h₀ : s < s₀) (hS : S ⊆ X) (hL : 0 ≤ L) (hη : 0 < η)
    (hp : 0 < score G d s h μ ν X Y) (old : MatrixBound G d s₀ h S Y L)
    (gap : L * (S.card : ℝ) ^ (s₀ - s) ≤ score G d s h μ ν X Y * η ^ (1 - s)) :
    ∑ i ∈ S, μ i ≤ η := by
  have hp₀ := hs.trans h₀
  have ht := old (fun i ↦ μ i ^ (s / s₀)) ν
    (fun i ↦ Real.rpow_nonneg (o.row_nn i) _) o.col_nn
  have he : score G d s₀ h (fun i ↦ μ i ^ (s / s₀)) ν S Y = score G d s h μ ν S Y := by
    unfold score
    simp only [← Real.rpow_mul (o.row_nn _), div_mul_cancel₀ _ hp₀.ne']
  rw [o.cols, Real.one_rpow, mul_one, he, o.row_score hs hS] at ht
  have hm := sum_nonneg (s := S) fun i _ ↦ o.row_nn i
  apply power_cancel hm hη.le hs'
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine ht.trans ((mul_le_mul_of_nonneg_left (power_compare o.row_nn hs h₀ S) hL).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right gap (Real.rpow_nonneg hm s)

/-- Compare the two affine costs. The arbitrary constant saving in the old
estimate pays for the desired mass cap `η`. -/
theorem allowance_compare {w w₀ e u v a b a₀ b₀ c j C : ℝ} {k m l : ℕ}
    (hw : w₀ < w) (he : 0 < e) (hη : 0 < η)
    (ha : a₀ + (w - w₀) * u ≤ a) (hb : b₀ + (w - w₀) * v ≤ b)
    (hc : (S.card : ℝ) ≤ exp (u * k + v * m + C)) :
    allowance e j a₀ b₀ c ((1 + w₀) * C - (L - w * log η)) k m l Y *
        (S.card : ℝ) ^ (1 - e * w₀ - (1 - e * w)) ≤
      allowance e j a b c ((1 + w) * C - L) k m l Y * η ^ (1 - (1 - e * w)) := by
  have ht : 0 < 1 - e * w₀ - (1 - e * w) := by nlinarith
  unfold allowance
  rw [mul_right_comm _ ((Y.card : ℝ) ^ _) _, mul_right_comm _ ((Y.card : ℝ) ^ _) (η ^ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc ht.le)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_mul, Real.rpow_def_of_pos hη, ← exp_add, ← exp_add, exp_le_exp]
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)) he.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)) he.le]

/-- At every state, either the current inequality holds, or there is a pivot
above the new cutoff. The blue and red moves may thus be interleaved freely. -/
theorem raised_pivots [DecidableEq ι] {w w₀ e u v a b a₀ b₀ c j C Q r : ℝ}
    (hw : w₀ < w) (he : 0 < e) (hs : 0 < 1 - e * w) (hw' : 0 < w)
    (hη : 0 < η) (hη' : η < 1) (hr : r < 1) (hQ : Q ≤ (1 - η) * (1 - r))
    (ha : a₀ + (w - w₀) * u ≤ a) (hb : b₀ + (w - w₀) * v ≤ b)
    (old : ∀ (X Y : Finset ι) (k m l : ℕ), Game G X Y k m l →
      MatrixBound G d (1 - e * w₀) (1 - e * j) X Y
        (allowance e j a₀ b₀ c ((1 + w₀) * C - (L - w * log η)) k m l Y))
    (internal : ∀ (S : Finset ι) (k m : ℕ), Avoid G S k → Avoid Gᶜ S m → Dense G S r →
      (S.card : ℝ) ≤ exp (u * k + v * m + C)) :
    Pivots G d j e w a b c ((1 + w) * C - L) Q := by
  intro X Y k m l μ ν g o hf
  apply exists_pivot o.row_nn o.rows hr hη' hQ
  intro S hS hd
  have hx := internal S k m (g.red.mono (hS.trans subset_union_left)) (g.blueX.mono hS) hd
  have ht := old S Y k m l (g.restrict hS Subset.rfl)
  have hl : ∀ a b c D : ℝ, 0 ≤ allowance e j a b c D k m l Y := fun _ _ _ _ ↦
    mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by positivity) _)
  refine o.small_mass hs (by nlinarith) (sub_lt_sub_left (mul_lt_mul_of_pos_left hw he) _)
    hS (hl _ _ _ _) hη ((hl _ _ _ _).trans_lt hf) ht ?_
  exact (allowance_compare hw he hη ha hb hx).trans
    (mul_le_mul_of_nonneg_right hf.le (Real.rpow_nonneg hη.le _))

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Weights -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

/-- An affine Ramsey bound on all subsets of a host. -/
def Plane {n : ℕ} (G : SimpleGraph (Fin n)) (C a b : ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (k l : ℕ), Avoid G S k → Avoid Gᶜ S l →
    (S.card : ℝ) ≤ exp (a * k + b * l + C)

/-- Use each candidate bound in both colour orientations. -/
def Fits {n : ℕ} (Γ : Set (ℝ × ℝ)) (G : SimpleGraph (Fin n)) (C : ℝ) : Prop :=
  ∀ x ∈ Γ, Plane G C x.1 x.2 ∧ Plane Gᶜ C x.1 x.2

/-- Bounds available as consequences of the candidate family. -/
def Supported (Γ : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ (C : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C → Plane G C a b

/-- A stronger estimate when the red density is high. -/
def Density (Γ : Set (ℝ × ℝ)) (p a b : ℝ) : Prop :=
  ∀ L : ℝ, ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
    ∀ (S : Finset (Fin n)) (k l : ℕ), Avoid G S k → Avoid Gᶜ S l → Dense G S p →
      (S.card : ℝ) ≤ exp (a * k + b * l + C - L)

/-- The weighted estimate. The order of the small parameters keeps the
column comparison valid simultaneously at every weight in a finite chain. -/
def Weighted (Γ : Set (ℝ × ℝ)) (p w a b c : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ L : ℝ,
    ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
      ∀ (X Y : Finset (Fin n)) (k m l : ℕ), Game G X Y k m l →
        MatrixBound G (p - r / 2) (1 - e * w) (1 - e * (1 + r)) X Y
          (allowance e (1 + r) a b c ((1 + w) * C - L) k m l Y)

variable {Γ : Set (ℝ × ℝ)} {p r e j w a b c a₀ b₀ w₀ Q u v : ℝ}

theorem Fits.swap {n : ℕ} {G : SimpleGraph (Fin n)} {C : ℝ} (h : Fits Γ G C) :
    Fits Γ Gᶜ C := by
  intro x hx
  simpa only [compl_compl] using And.intro (h x hx).2 (h x hx).1

theorem Supported.mono (h : Supported Γ a₀ b₀) (ha : a₀ ≤ a) (hb : b₀ ≤ b) :
    Supported Γ a b := by
  intro C n G hf S k l hk hl
  refine (h C G hf S k l hk hl).trans (exp_le_exp.mpr ?_)
  gcongr

private theorem terminal_bound (hw : 0 < w) (he : 0 < e) (ht : 0 < e * (j - 1))
    (hbase : Supported Γ a c) (hb : 0 ≤ b) (L δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
      ∀ (X Y : Finset (Fin n)) (k m l : ℕ), Game G X Y k m l →
      (Y.card : ℝ) ^ (1 - (1 - e * j)) ≤
        allowance e j a b c ((1 + w) * C - L) k m l Y * δ := by
  filter_upwards [eventually_ge_atTop ((e * L - log δ) / (e * w))] with C hC
  intro n G hf X Y k m l g
  have hc := (div_le_iff₀ (mul_pos he hw)).mp hC
  have hy := hbase C G hf Y k l (g.red.mono subset_union_right) g.blueY
  unfold allowance
  rw [show 1 - (1 - e * j) = e + e * (j - 1) by ring,
    Real.rpow_add_of_nonneg (by positivity) he.le ht.le, mul_right_comm _ _ δ]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  refine (Real.rpow_le_rpow (by positivity) hy he.le).trans ?_
  rw [← exp_mul, ← exp_log hδ, ← exp_add, exp_le_exp]
  unfold budget
  linarith only [hc, mul_nonneg (mul_nonneg he.le hb) (Nat.cast_nonneg (α := ℝ) m)]

private theorem weighted_of_pivots (hp : 0 < p) (hw : 0 < w) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (hQ' : Q < 1) (hbase : Supported Γ a c) (fe : Feasible p w a b Q)
    (pivot : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ L : ℝ,
      ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
        Pivots G (p - r / 2) (1 + r) e w a b c ((1 + w) * C - L) Q) :
    Weighted Γ p w a b c := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    fe.local_gain hp hw hQ hQ', pivot] with r hr hr' hloc hpiv
  change 0 < r at hr
  change r < p at hr'
  have hp' : 0 < p - r := by linarith
  have hd : p - r < p - r / 2 := by linarith
  have hj : 1 < 1 + r := by linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr (show 0 < 1 + r by linarith))),
    hloc, hpiv, eventually_window hp' hd hj] with e he hs hh hl hpi win
  change 0 < e at he
  have ht := mul_pos he (sub_pos.mpr hj)
  obtain ⟨δ, hδ, run⟩ := hl.run hp' (hp'.trans hd)
    (sub_pos.mpr ((lt_div_iff₀ hw).mp hs))
    (sub_pos.mpr ((lt_div_iff₀ (show 0 < 1 + r by linarith)).mp hh))
    (sub_lt_self _ (by positivity)) ht win
  intro L
  filter_upwards [terminal_bound hw he ht hbase hb L δ hδ, hpi L] with C hy hv
  intro n G hf
  exact run G c _ (hy G hf) (hv G hf)

/-- Initial weight. Every positive row is an eligible pivot. -/
theorem Weighted.start (hp : 0 < p) (hw : 0 < w) (hb : 0 ≤ b)
    (hbase : Supported Γ a c) (fe : Feasible p w a b 0) : Weighted Γ p w a b c := by
  apply weighted_of_pivots hp hw hb le_rfl zero_lt_one hbase fe
  exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦
    Eventually.of_forall fun _ _ _ _ ↦ zero_pivots _ _ _ _ _ _ _ _ _

/-- Raise the row weight using a dense-subgraph estimate. The tradeoff at
the new weight need only hold above `Q`. -/
theorem Weighted.raise (old : Weighted Γ p w₀ a₀ b₀ c) (inner : Density Γ r u v)
    (hp : 0 < p) (hw : 0 < w) (hw' : w₀ < w) (hb : 0 ≤ b)
    (hr : r < 1) (hQ : 0 ≤ Q) (hQ' : Q < 1) (hgap : Q < 1 - r)
    (hbase : Supported Γ a c) (fe : Feasible p w a b Q)
    (ha' : a₀ + (w - w₀) * u ≤ a) (hb' : b₀ + (w - w₀) * v ≤ b) :
    Weighted Γ p w a b c := by
  let η := (1 - r - Q) / (2 * (1 - r))
  have hr' := sub_pos.mpr hr
  have hη : 0 < η := div_pos (sub_pos.mpr hgap) (by positivity)
  have hη' : η < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hcut : Q ≤ (1 - η) * (1 - r) := by
    unfold η
    field_simp
    linarith
  apply weighted_of_pivots hp hw hb hQ hQ' hbase fe
  filter_upwards [old] with ρ hρ
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_div_pos.mpr hw)), hρ] with e he hs hprev
  change 0 < e at he
  intro L
  filter_upwards [inner 0, hprev (L - w * log η)] with C hd h₀
  intro n G hf
  apply raised_pivots hw' he (sub_pos.mpr ((lt_div_iff₀ hw).mp hs)) hw hη hη' hr
    hcut ha' hb' (h₀ G hf)
  simpa only [sub_zero] using hd G hf

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Projection -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

variable {Γ : Set (ℝ × ℝ)} {p r e w a b c u v : ℝ}

private theorem unit_lower {ι : Type} {G : SimpleGraph ι} {S : Finset ι}
    (hd : Dense G S p) (hr : 0 < r) (hc : 4 / r ≤ (S.card : ℝ)) (s h : ℝ) :
    r / 4 * (S.card : ℝ) ^ 2 ≤ score G (p - r / 2) s h (fun _ ↦ 1) (fun _ ↦ 1) S S := by
  have he : score G (p - r / 2) s h (fun _ ↦ 1) (fun _ ↦ 1) S S =
      edges G S - (S.card : ℝ) ^ 2 * (p - r / 2) := by
    simp [score, edges, sum_sub_distrib, sq, mul_assoc, mul_sub]
  rw [he]
  unfold Dense at hd
  linarith only [hd, edges_add G S,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hc) (Nat.cast_nonneg (α := ℝ) S.card)]

private theorem projection_arith {N L C : ℝ} {k l : ℕ} (hr : 0 < r) (he : 0 < e)
    (hw : 0 < w) (hN : 0 < N) (ha : a ≤ (1 + w) * u) (hb : b + c ≤ (1 + w) * v)
    (h : r / 4 * N ^ 2 ≤
      exp (e * budget a b c ((1 + w) * C - ((1 + w) * L - log (r / 4) / e)) k l l) *
        N ^ (e * (1 + r - 1)) * N ^ (1 - e * w) * N ^ (1 - e * (1 + r))) :
    N ≤ exp (u * k + v * l + C - L) := by
  have ht := log_le_log (show 0 < r / 4 * N ^ 2 by positivity) h
  simp only [log_mul (by positivity : r / 4 ≠ 0) (by positivity : N ^ 2 ≠ 0),
    log_pow, Nat.cast_ofNat] at ht
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_rpow hN, log_rpow hN, log_rpow hN] at ht
  unfold budget at ht
  apply (log_le_iff_le_exp hN).mp
  apply le_of_mul_le_mul_left _ (show 0 < e * (1 + w) by positivity)
  have heq : e * (log (r / 4) / e) = log (r / 4) := by field_simp
  linarith only [ht, heq,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)) he.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg l)) he.le]

theorem Weighted.project (h : Weighted Γ p w a b c) (hw : 0 < w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ (1 + w) * u) (hb : b + c ≤ (1 + w) * v) :
    Density Γ p u v := by
  obtain ⟨r, hr, h₁⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and h).exists
  obtain ⟨e, he, h₂⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and h₁).exists
  intro L
  filter_upwards [h₂ ((1 + w) * L - log (r / 4) / e),
    eventually_ge_atTop (log (4 / r) + L)] with C hC hlarge
  intro n G hf S k l hk hl hd
  have hr' : 0 < 4 / r := by positivity
  rcases le_total (S.card : ℝ) (4 / r) with hsmall | hc
  · refine hsmall.trans ((log_le_iff_le_exp hr').mp ?_)
    linarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg hv (Nat.cast_nonneg (α := ℝ) l)]
  have g : Game G S S k l l := ⟨by simpa using hk, hl, hl⟩
  have ht := hC G hf S S k l l g (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one)
  have hcard : (∑ _ ∈ S, (1 : ℝ)) = (S.card : ℝ) := by simp
  rw [hcard] at ht
  exact projection_arith hr he hw (hr'.trans_le hc) ha hb ((unit_lower hd hr hc _ _).trans ht)

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Closure -/
noncomputable section
namespace DiagonalRamseyImpl

open Real Finset Filter Topology

variable {Γ : Set (ℝ × ℝ)} {A B a b u v p θ : ℝ}

theorem supported_of_mem (hx : (a,b) ∈ Γ) : Supported Γ a b :=
  fun _ _ _ hf ↦ (hf (a,b) hx).1

theorem Supported.swap (h : Supported Γ a b) : Supported Γ b a := by
  intro C n G hf S k l hk hl
  have ht := h C Gᶜ hf.swap S l k hl (by simpa using hk)
  rwa [add_comm (a * l)] at ht

theorem mix_exp {N r t C L : ℝ} {k l : ℕ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ A)
    (hb : θ * v + (1 - θ) * b ≤ B)
    (h₁ : N ≤ exp (u * k + v * l + C - r)) (h₂ : N ≤ exp (a * k + b * l + C - t))
    (hL : L ≤ θ * r + (1 - θ) * t) : N ≤ exp (A * k + B * l + C - L) := by
  rcases le_or_gt N 0 with hn | hn
  · exact hn.trans (exp_pos _).le
  apply (log_le_iff_le_exp hn).mp
  have hp := sub_nonneg.mpr hθ'
  linarith only [mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hn).mpr h₁) hθ,
    mul_le_mul_of_nonneg_left ((log_le_iff_le_exp hn).mpr h₂) hp, hL,
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg l)]

theorem Supported.mix (h₁ : Supported Γ u v) (h₂ : Supported Γ a b)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ A)
    (hb : θ * v + (1 - θ) * b ≤ B) : Supported Γ A B := by
  intro C n G hf S k l hk hl
  simpa only [sub_zero] using mix_exp (C := C) (k := k) (l := l) (N := S.card)
    (L := 0) (r := 0) (t := 0) hθ hθ' ha hb
    (by simpa using h₁ C G hf S k l hk hl) (by simpa using h₂ C G hf S k l hk hl)
    (by simp)

/-- A fixed positive decrement is available for all large common constants. -/
def Improves (Γ : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    Fits Γ G C → Plane G (C - δ) a b

private theorem greedy {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {C δ : ℝ} {k l : ℕ} (h : Plane G C A B) (hp : exp (δ - B) ≤ 1 - p)
    (hk : Avoid G S k) (hl : Avoid Gᶜ S l) (hd : ¬ Dense G S p) :
    (S.card : ℝ) ≤ exp (A * k + B * l + (C - δ)) := by
  obtain ⟨i, hi, hbig⟩ := blue_large hd
  cases l with
  | zero => exact (Nat.not_lt_zero _ hl.pos).elim
  | succ l =>
    have hnb := h _ k l (hk.mono nb_sub) (hl.step hi)
    apply le_of_mul_le_mul_left _ (exp_pos (δ - B))
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans
      (hbig.le.trans (hnb.trans_eq ?_))
    rw [← exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- A positive share of the high-density estimate suffices. No restriction
on the ratio of the clique orders is needed. -/
theorem Density.mix (hd : Density Γ p u v) (hs : Supported Γ a b)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ A)
    (hb : θ * v + (1 - θ) * b ≤ B) : Density Γ p A B := by
  intro L
  filter_upwards [hd (L / θ)] with C hC
  intro n G hf S k l hk hl he
  exact mix_exp (t := 0) hθ.le hθ' ha hb (hC G hf S k l hk hl he)
    (by simpa using hs C G hf S k l hk hl) (by simp [mul_div_cancel₀ _ hθ.ne'])

/-- Away from the diagonal, a single blue choice may suffice when red
density is low. -/
theorem Density.improves (hd : Density Γ p A B) (hmem : (A,B) ∈ Γ)
    (hp : exp (-B) < 1 - p) : Improves Γ A B := by
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), exp (δ - B) < 1 - p :=
    ((continuous_id'.sub continuous_const).rexp.continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using hp))
  filter_upwards [ht] with δ hδ
  filter_upwards [hd δ] with C hC
  intro n G hf S k l hk hl
  by_cases he : Dense G S p
  · rw [← add_sub_assoc]
    exact hC G hf S k l hk hl he
  · exact greedy ((hf _ hmem).1) hδ.le hk hl he

/-- Hypotheses verified for the finite collection of candidate lines. -/
structure ClosedFamily (Γ : Set (ℝ × ℝ)) : Prop where
  finite : Γ.Finite
  nonneg : ∀ x ∈ Γ, 0 ≤ x.1 ∧ 0 ≤ x.2
  improve : ∀ x ∈ Γ, Improves Γ x.1 x.2

private theorem fits_large (h : ClosedFamily Γ) {n : ℕ} (G : SimpleGraph (Fin n)) {C : ℝ}
    (hc : (n : ℝ) ≤ exp C) : Fits Γ G C := by
  intro x hx
  obtain ⟨ha, hb⟩ := h.nonneg _ hx
  have ht (H : SimpleGraph (Fin n)) : Plane H C x.1 x.2 := by
    intro S k l _ _
    have hs : (S.card : ℝ) ≤ n := by exact_mod_cast (card_finset_fin_le S)
    refine hs.trans (hc.trans (exp_le_exp.mpr ?_))
    exact le_add_of_nonneg_left (by positivity)
  exact ⟨ht _, ht _⟩

theorem ClosedFamily.uniform (h : ClosedFamily Γ) :
    ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C := by
  have hi := (eventually_all_finite h.finite).mpr h.improve
  obtain ⟨δ, hδ, ht⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and hi).exists
  obtain ⟨C₀, h₀⟩ := eventually_atTop.mp ((eventually_all_finite h.finite).mpr ht)
  filter_upwards [eventually_ge_atTop C₀] with C hC
  intro n G
  have drop (m : ℕ) : Fits Γ G (C + m * δ) → Fits Γ G C := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hfit
      apply ih
      have hm : C₀ ≤ C + (↑(m+1 : ℕ) : ℝ) * δ :=
        hC.trans (le_add_of_nonneg_right (by positivity))
      have he : C + (↑(m+1 : ℕ) : ℝ) * δ - δ = C + m * δ := by push_cast; ring
      intro x hx
      rw [← he]
      exact ⟨h₀ _ hm x hx G hfit, h₀ _ hm x hx Gᶜ hfit.swap⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) - C) / δ)
  apply drop m
  apply fits_large h G
  have he := (div_lt_iff₀ hδ).mp hm
  linarith [Real.add_one_le_exp (C + m * δ)]

end DiagonalRamseyImpl
end

/- DiagonalRamseyImpl.Fixed -/
namespace DiagonalRamseyImpl.Cert

open Real

/-- All input coefficients have this common denominator. -/
def scale : ℕ := 100000000000

/-- Extra precision for intermediate powers. -/
def prec : ℕ := scale * 16 ^ 11

noncomputable def val (a : ℕ) : ℝ := a / (scale : ℝ)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
theorem prec_pos : 0 < (prec : ℝ) := by
  exact_mod_cast (show 0 < prec by decide +kernel)

theorem val_nn (x : ℕ) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg x) scale_pos.le
theorem val_pos {x : ℕ} (h : 0 < x) : 0 < val x :=
  div_pos (by exact_mod_cast h) scale_pos

theorem val_lt_one {x : ℕ} (h : x < scale) : val x < 1 :=
  (div_lt_one scale_pos).mpr (by exact_mod_cast h)

theorem val_le_one {x : ℕ} (h : x ≤ scale) : val x ≤ 1 :=
  (div_le_one scale_pos).mpr (by exact_mod_cast h)

theorem val_add (x y : ℕ) : val (x + y) = val x + val y := by
  simp [val, add_div]

theorem val_sub {x y : ℕ} (h : y ≤ x) : val (x - y) = val x - val y := by
  simp [val, Nat.cast_sub h, sub_div]

theorem val_scale : val scale = 1 := div_self scale_pos.ne'

theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

theorem val_lt {x y : ℕ} (h : x < y) : val x < val y :=
  div_lt_div_of_pos_right (by exact_mod_cast h) scale_pos

/-- Iterate a rounded power in fixed precision. -/
def power (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => (power x n) ^ 16 / prec ^ 15

private theorem round_le (x : ℕ) :
    ((↑(x ^ 16 / prec ^ 15 : ℕ) : ℝ) / prec) ≤ ((x : ℝ) / prec) ^ 16 := by
  have hp := prec_pos
  have h : (↑(x ^ 16 / prec ^ 15 : ℕ) : ℝ) * (prec : ℝ) ^ 15 ≤ (x : ℝ) ^ 16 := by
    exact_mod_cast Nat.div_mul_le_self (x ^ 16) (prec ^ 15)
  rw [div_pow, div_le_div_iff₀ hp (by positivity)]
  simpa only [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right h hp.le

theorem power_le {x : ℕ} {y : ℝ} (h : (x : ℝ) / prec ≤ 1 + y) (n : ℕ) :
    (power x n : ℝ) / prec ≤ exp ((16 : ℝ) ^ n * y) := by
  induction n with
  | zero =>
    simp only [power, pow_zero, one_mul]
    exact h.trans (by linarith [Real.add_one_le_exp y])
  | succ n ih =>
    rw [power]
    refine (round_le _).trans ((pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) prec_pos.le) ih 16).trans_eq ?_)
    rw [← Real.exp_nat_mul, pow_succ]
    push_cast
    congr 1
    ring

private theorem plus_le (x : ℕ) :
    (power (prec + x) 11 : ℝ) / prec ≤ exp (val x) := by
  have ht : (↑(prec + x) : ℝ) / prec ≤ 1 + (x : ℝ) / prec := by
    rw [Nat.cast_add, add_div, div_self prec_pos.ne']
  refine (power_le ht 11).trans_eq ?_
  unfold val prec
  push_cast
  have := scale_pos
  congr 1
  field_simp
  ring

private theorem minus_le {x : ℕ} (hx : x ≤ prec) :
    (power (prec - x) 11 : ℝ) / prec ≤ exp (-val x) := by
  have ht : (↑(prec - x) : ℝ) / prec ≤ 1 + -((x : ℝ) / prec) := by
    rw [Nat.cast_sub hx, sub_div, div_self prec_pos.ne', sub_eq_add_neg]
  refine (power_le ht 11).trans_eq ?_
  unfold val prec
  push_cast
  have := scale_pos
  congr 1
  field_simp
  ring

/-- Prove `n/d < exp (x/scale)`. -/
def plus (n d x : ℕ) : Bool := decide (n * prec < power (prec + x) 11 * d)

/-- Prove `n/d < exp (-x/scale)`. -/
def minus (n d x : ℕ) : Bool := decide (x ≤ prec ∧ n * prec < power (prec - x) 11 * d)

theorem plus_sound {n d x : ℕ} (h : plus n d x) (hd : 0 < d) :
    (n : ℝ) / d < exp (val x) := by
  apply lt_of_lt_of_le _ (plus_le x)
  apply (div_lt_div_iff₀ (by exact_mod_cast hd) prec_pos).mpr
  exact_mod_cast of_decide_eq_true h

theorem minus_sound {n d x : ℕ} (h : minus n d x) (hd : 0 < d) :
    (n : ℝ) / d < exp (-val x) := by
  obtain ⟨hx, hlt⟩ := of_decide_eq_true h
  apply lt_of_lt_of_le _ (minus_le hx)
  apply (div_lt_div_iff₀ (by exact_mod_cast hd) prec_pos).mpr
  exact_mod_cast hlt

theorem inv_log {n x : ℕ} (h : plus scale n x) (hn : 0 < n) :
    -log (val n) < val x := by
  rw [← log_inv, log_lt_iff_lt_exp (inv_pos.mpr (val_pos hn)), val, inv_div]
  exact plus_sound h hn

theorem log_complement {n x : ℕ} (h : minus (scale - n) scale x) (hn : n < scale) :
    log (1 - val n) < -val x := by
  have ht := minus_sound h (show 0 < scale by decide)
  rw [← val_scale, ← val_sub hn.le]
  exact (log_lt_iff_lt_exp (val_pos (Nat.sub_pos_of_lt hn))).mpr ht

theorem boost_log {p z x : ℕ}
    (h : plus (p * scale + (scale - p) * z) (p * scale) x)
    (hp : 0 < p) (hp' : p < scale) (hz : z < scale) :
    log (boost (val p) (val z)) < val x := by
  have hs : 0 < scale := by decide
  have ht := plus_sound h (Nat.mul_pos hp hs)
  apply (log_lt_iff_lt_exp (boost_pos (val_pos hp) (val_nn _) (val_lt_one hz))).mpr
  refine lt_of_eq_of_lt ?_ ht
  unfold boost val
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp'.le]
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have := scale_pos
  field_simp
  ring

theorem greedy_log {p b : ℕ} (h : plus scale (scale - p) b) (hp : p < scale) :
    exp (-val b) < 1 - val p := by
  have ht := inv_log h (Nat.sub_pos_of_lt hp)
  rw [val_sub hp.le, val_scale] at ht
  exact (lt_log_iff_exp_lt (sub_pos.mpr (val_lt_one hp))).mp (by linarith)

theorem diagonal_log {n d x : ℕ} (h : minus d n x) (hn : 0 < n) (hd : 0 < d) :
    val x < log ((n : ℝ) / d) := by
  have ht := minus_sound h hn
  have hpos : 0 < (d : ℝ) / n := by positivity
  have hl := (log_lt_iff_lt_exp hpos).mpr ht
  rw [← inv_div, log_inv] at hl
  linarith

end DiagonalRamseyImpl.Cert

/- DiagonalRamseyImpl.Enclosure -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


open DiagonalRamseyImpl.Cert

/-- The main move and three unrestricted perturbations. -/
def combine (z r : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  r * f x (z * y) + 1e-11 * (f x (-0.19 * y) + f (-0.19 * x) y) +
    1e-11 * f (-0.19 * x) (-0.19 * y)

def envelope (z r x y : ℝ) : ℝ :=
  0.99999 * (r * exp (x + z * y) + 1e-11 * exp (-0.19 * (x + y)))

private def mix (t a b : ℝ) := t * a + (1 - t) * b

private theorem mix_of_between {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t a b := by
  rcases (ha.trans hb).eq_or_lt with he | he
  · exact ⟨1, zero_le_one, le_rfl, by simp [mix, ha.antisymm (hb.trans he.ge)]⟩
  have h := sub_pos.mpr he
  refine ⟨(b - x) / (b - a), div_nonneg (sub_nonneg.mpr hb) h.le,
    (div_le_one h).mpr (by linarith), ?_⟩
  unfold mix
  field_simp
  ring

def expQ (t : ℚ) : ℚ :=
  power ⌊(prec : ℚ) + t * scale⌋.toNat 11 / (prec : ℚ)

private theorem expQ_le (t : ℚ) : (expQ t : ℝ) ≤ exp t := by
  let k := ⌊(prec : ℚ) + t * scale⌋
  have he : expQ t = (power k.toNat 11 : ℚ) / prec := rfl
  rw [he, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rcases le_total 0 k with hk | hk
  · have hh : (k.toNat : ℝ) ≤ (prec : ℝ) + (t : ℝ) * scale := by
      have hp : (k.toNat : ℚ) ≤ (prec : ℚ) + t * scale := by
        have hcast : (k.toNat : ℚ) = (k : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hk
        exact hcast.trans_le (Int.floor_le _)
      simpa using (Rat.cast_le (K := ℝ)).mpr hp
    have h : (k.toNat : ℝ) / prec ≤ 1 + (t : ℝ) / 16 ^ 11 := by
      apply (div_le_iff₀ prec_pos).mpr
      refine hh.trans_eq ?_
      unfold prec
      push_cast
      ring
    exact (power_le h 11).trans_eq (by congr 1; field_simp)
  have he0 : k.toNat = 0 := Int.toNat_eq_zero.mpr hk
  rw [he0, show power 0 11 = 0 by decide +kernel, Nat.cast_zero, zero_div]
  exact (exp_pos _).le

namespace Profile

private def slack (P : Profile) (c t y s k d : ℝ) : ℝ :=
  c * (1 - t + (1 + P.z) * s / 2) + y - P.C - (P.A + P.A') * s / 2 - k * s ^ 2 / 4 +
    (c * (1 - P.z) - (P.A - P.A')) * d / 2 + k * d ^ 2 / 4

private theorem between {P : Profile} {c t y a b r u s k d : ℝ}
    (hs : a ≤ s) (hs' : s ≤ b) (hk : r ≤ k) (hk' : k ≤ u) (hp : 0 ≤ k)
    (h₁ : 0 ≤ P.slack c t y a r d) (h₂ : 0 ≤ P.slack c t y a u d)
    (h₃ : 0 ≤ P.slack c t y b r d) (h₄ : 0 ≤ P.slack c t y b u d) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨v,hv,hv',he⟩ := mix_of_between hk hk'
  have step (x : ℝ) (h : 0 ≤ P.slack c t y x r d) (h' : 0 ≤ P.slack c t y x u d) :
      0 ≤ P.slack c t y x k d := by
    rw [he]
    refine (add_nonneg (mul_nonneg hv h) (mul_nonneg (sub_nonneg.mpr hv') h')).trans_eq ?_
    unfold slack mix
    ring
  obtain ⟨w,hw,hw',hs⟩ := mix_of_between hs hs'
  rw [hs]
  have hi := add_nonneg (mul_nonneg hw (step a h₁ h₂))
    (mul_nonneg (sub_nonneg.mpr hw') (step b h₃ h₄))
  refine hi.trans ?_
  unfold slack mix
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) hp)
    (sq_nonneg (a - b))]

def corner (P : Profile) (c t y s k : ℚ) : Bool :=
  let u := c * (1 - t + (1 + P.z) * s / 2) + y - P.C - (P.A + P.A') * s / 2 - k * s ^ 2 / 4
  decide (0 ≤ k ∧ 0 ≤ u ∧ (c * (1 - P.z) - (P.A - P.A')) ^ 2 ≤ 4 * k * u)

private theorem quadratic {u k b : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (he : b ^ 2 ≤ 4 * k * u) (d : ℝ) : 0 ≤ u + b * d / 2 + k * d ^ 2 / 4 := by
  rcases hk.eq_or_lt with h | h
  · have hb : b = 0 := by rw [← h] at he; nlinarith
    simpa [← h, hb] using hu
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * k by positivity)
  linarith only [he, sq_nonneg (k * d + b)]

private theorem corner_le {P : Profile} {c t y s k : ℚ} (h : P.corner c t y s k) (d : ℝ) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨hk,hu,he⟩ := of_decide_eq_true h
  have hh := (Rat.cast_le (K := ℝ)).mpr he
  have hp := (Rat.cast_le (K := ℝ)).mpr hu
  simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_div, Rat.cast_pow] at hh hp
  exact quadratic (Rat.cast_nonneg.mpr hk) hp hh d

def factorQ (P : Profile) (s : ℚ) : ℚ := P.B * (1 + P.w * s) ^ 16 + P.D

def low (P : Profile) (a : ℚ) : ℚ :=
  if 0 ≤ 1 + P.w * a then P.factorQ a else P.D

def high (P : Profile) (a b : ℚ) : ℚ := max (P.factorQ a) (P.factorQ b)

private lemma factor_cast (P : Profile) (s : ℚ) : (P.factorQ s : ℝ) = P.factor s := by
  simp [factorQ, factor]

private lemma factor_range {P : Profile} {a b : ℚ} {s : ℝ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D) (hs : a ≤ s) (hs' : s ≤ b) :
    (P.low a : ℝ) ≤ P.factor s ∧ P.factor s ≤ P.high a b ∧ 0 ≤ P.factor s := by
  have hd' : (P.D : ℝ) ≤ P.factor s := le_add_of_nonneg_left (mul_nonneg hb (Even.pow_nonneg (by decide : Even 16) _))
  have he (x : ℝ) : P.factor x = (P.B : ℝ) * |1 + P.w * x| ^ 16 + P.D := by
    rw [factor, (show Even (16 : ℕ) by decide).pow_abs]
  have hl := add_le_add_right (mul_le_mul_of_nonneg_left hs hw) (1 : ℝ)
  have hr := add_le_add_right (mul_le_mul_of_nonneg_left hs' hw) (1 : ℝ)
  refine ⟨?_, ?_, hd.trans hd'⟩
  · unfold low
    split
    · rename_i h
      rw [factor_cast, factor, factor]
      have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
      push_cast at h'
      exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h' hl _) hb) _
    exact hd'
  · rw [high, Rat.cast_max, factor_cast, factor_cast, he, he, he]
    rcases le_total 0 (1 + P.w * s) with h | h
    · apply le_max_of_le_right
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg h).le.trans (hr.trans (le_abs_self _))) _) hb
    · apply le_max_of_le_left
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonpos h).le.trans
          ((neg_le_neg hl).trans (neg_le_abs _))) _) hb

def slope (P : Profile) (m t : ℚ) := if m < -5 then 0 else 0.99999 * P.r * expQ t

def error (b : ℚ) := 0.99999 * 1e-11 * expQ (-0.19 * b)

def patch (P : Profile) (a b t : ℚ) : Bool :=
  let m := (a + b) / 2
  let test := P.corner (P.slope m t) t (error b)
  test a (P.low a) && test a (P.high a b) && test b (P.low a) && test b (P.high a b)

private theorem tangent {P : Profile} (hr : (1 : ℝ) ≤ P.r) (m t : ℚ) (x : ℝ) :
    (P.slope m t : ℝ) * (1 - t + x) ≤ 0.99999 * ((P.r : ℝ) * exp x) := by
  have hr' : (0 : ℝ) < P.r := lt_of_lt_of_le zero_lt_one hr
  unfold slope
  split
  · rw [Rat.cast_zero, zero_mul]
    positivity
  have hp : (0 : ℝ) ≤ expQ t := by unfold expQ; positivity
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofScientific, mul_assoc, ← mul_assoc 0.99999]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (expQ t : ℝ) * exp (x - t) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (x - t)]) hp
    _ ≤ exp t * exp (x - t) := mul_le_mul_of_nonneg_right (expQ_le _) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_sub_cancel]

private theorem error_le {b : ℚ} {s : ℝ} (h : s ≤ b) :
    (error b : ℝ) ≤ 0.99999 * 1e-11 * exp (-0.19 * s) := by
  simp only [error, Rat.cast_mul, Rat.cast_ofScientific]
  refine mul_le_mul_of_nonneg_left ((expQ_le _).trans ?_) (by norm_num)
  rw [exp_le_exp, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofScientific]
  linarith

private theorem patch_le {P : Profile} {x y : ℝ} {a b t : ℚ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D)
    (hr : (1 : ℝ) ≤ P.r) (h : P.patch a b t)
    (hx : a ≤ x + y) (hy : x + y ≤ b) :
    P.C + P.poly x y ≤ envelope P.z P.r x y := by
  simp only [patch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  obtain ⟨hk,hk',hp⟩ := factor_range hb hw hd hx hy
  have hu := between hx hy hk hk' hp (corner_le h₁ (x - y)) (corner_le h₂ _)
    (corner_le h₃ _) (corner_le h₄ _)
  let m := (a + b) / 2
  change 0 ≤ P.slack (P.slope m t) t (error b) (x + y) _ (x - y) at hu
  unfold poly envelope
  unfold slack at hu
  linarith only [hu, tangent hr m t (x + P.z * y), error_le hy]

/-- Endpoints and tangent parameters are supplied in units of 10⁻⁵. -/
def point (v : ℤ) : ℚ := v / 100000

def grid (P : Profile) (a : ℚ) : List (ℤ × ℤ) → Bool
  | [] => false
  | v :: vs =>
    P.patch a (point v.1) (point v.2) && (decide (2048 ≤ point v.1) || P.grid (point v.1) vs)

private lemma grid_le {P : Profile} {x y : ℝ} {a : ℚ} {vs : List (ℤ × ℤ)}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hd : (0 : ℝ) ≤ P.D)
    (hr : (1 : ℝ) ≤ P.r) (h : P.grid a vs)
    (hx : a ≤ x + y) (hy : x + y ≤ 2048) :
    P.C + P.poly x y ≤ envelope P.z P.r x y := by
  induction vs generalizing a with
  | nil => simp [grid] at h
  | cons v vs ih =>
    simp only [grid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, ht⟩ := h
    rcases le_total (x + y) (point v.1 : ℝ) with h | h
    · exact patch_le hb hw hd hr hp hx h
    rcases ht with ht | ht
    · exact patch_le hb hw hd hr hp hx (hy.trans (by exact_mod_cast ht))
    exact ih ht h

/-- Conditions for the compact comparison and elementary growth bounds. -/
structure Valid (P : Profile) : Prop where
  zlo : (0.2 : ℝ) ≤ P.z
  zhi : (P.z : ℝ) < 1
  clo : (0 : ℝ) ≤ P.C
  chi : (P.C : ℝ) ≤ 1
  alo : (0 : ℝ) ≤ P.A
  ahi : (P.A : ℝ) ≤ 1
  blo : (0 : ℝ) ≤ P.B
  bhi : (P.B : ℝ) ≤ 1
  alo' : (0 : ℝ) ≤ P.A'
  ahi' : (P.A' : ℝ) ≤ 1
  dlo : (0 : ℝ) ≤ P.D
  dhi : (P.D : ℝ) ≤ 1
  rlo : (1 : ℝ) ≤ P.r
  wlo : (0 : ℝ) ≤ P.w
  whi : (P.w : ℝ) ≤ 0.25
  compact : ∀ {x y : ℝ}, |x| ≤ 1024 → |y| ≤ 1024 →
    P.C + P.poly x y ≤ envelope P.z P.r x y

def check (P : Profile) (vs : List (ℤ × ℤ)) : Bool :=
  decide (0.2 ≤ P.z ∧ P.z < 1 ∧ 0 ≤ P.C ∧ P.C ≤ 1 ∧ 0 ≤ P.A ∧ P.A ≤ 1 ∧
    0 ≤ P.B ∧ P.B ≤ 1 ∧ 0 ≤ P.A' ∧ P.A' ≤ 1 ∧ 0 ≤ P.D ∧ P.D ≤ 1 ∧ 1 ≤ P.r ∧
    0 ≤ P.w ∧ P.w ≤ 0.25) && P.grid (-2048) vs

theorem check_sound {P : Profile} {vs : List (ℤ × ℤ)} (h : P.check vs) : P.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hz',hc,hc',ha,ha',hb,hb',hf,hf',hd,hd',hr,hw,hw'⟩,ht⟩ := h
  have hb₀ : (0 : ℝ) ≤ P.B := by exact_mod_cast hb
  have hw₀ : (0 : ℝ) ≤ P.w := by exact_mod_cast hw
  have hd₀ : (0 : ℝ) ≤ P.D := by exact_mod_cast hd
  have hr₀ : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb₀, ?_, ?_, ?_, hd₀, ?_, hr₀, hw₀, ?_, ?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr hz
  · exact_mod_cast hz'
  · exact_mod_cast hc
  · exact_mod_cast hc'
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb'
  · exact_mod_cast hf
  · exact_mod_cast hf'
  · exact_mod_cast hd'
  · simpa using (Rat.cast_le (K := ℝ)).mpr hw'
  · intro x y hx hy
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    obtain ⟨hd,hu⟩ := abs_le.mp hy
    apply grid_le hb₀ hw₀ hd₀ hr₀ ht
    · push_cast
      linarith
    · linarith

end Profile

/-- Each layer has its own partial tilt. The blue move is assigned
a relative weight when adding the two prices. -/
structure Plan where
  red : ℝ
  blue : ℝ
  weight : ℝ

/-- Both orientations admit the same polynomial comparison. -/
def Admissible (ω : Plan) (L : ℝ) : Prop :=
  ∃ (P : Profile) (z r : ℚ), P.Valid ∧ (P.turn z r).Valid ∧ (P.r : ℝ) = 1 ∧
    (P.z : ℝ) = ω.blue ∧ (z : ℝ) = ω.red ∧ (r : ℝ) = ω.weight ∧ L + 0.00002 ≤ P.C

theorem Admissible.bounds {ω : Plan} {L : ℝ} (h : Admissible ω L) :
    0 ≤ ω.red ∧ ω.red < 1 ∧ 0 ≤ ω.blue ∧ ω.blue < 1 ∧ 0 ≤ ω.weight ∧ L ≤ 1 := by
  obtain ⟨P,z,r,hP,hQ,_,hb,ha,hr,hl⟩ := h
  rw [← hb, ← ha, ← hr]
  exact ⟨le_trans (by norm_num) hQ.zlo, hQ.zhi, le_trans (by norm_num) hP.zlo,
    hP.zhi, le_trans zero_le_one hQ.rlo, by linarith [hP.chi]⟩

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Response -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


/-- Multiplicative change in a row's contribution after tilting one column measure. -/
def response (H : ℕ) (x : ℝ) : ℝ := max (1 + x / H) 0 ^ H

theorem response_nn (H : ℕ) (x : ℝ) : 0 ≤ response H x :=
  pow_nonneg (le_max_right ..) _

@[simp] theorem response_zero (H : ℕ) : response H 0 = 1 := by
  simp [response]

theorem response_mono (H : ℕ) : Monotone (response H) := by
  intro x y h
  unfold response
  gcongr

theorem response_tangent {H : ℕ} (h : 0 < (H : ℝ)) (x : ℝ) :
    1 + x ≤ response H x := by
  let t := max (1 + x / H) 0
  have ht : 0 ≤ t := le_max_right _ _
  have hn : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by exact_mod_cast h)
  calc
    _ = 1 + (H : ℝ) * ((1 + x / H) - 1) := by field_simp; ring
    _ ≤ 1 + (H : ℝ) * (t - 1) := by gcongr; exact le_max_left ..
    _ ≤ (1 + (t - 1)) ^ (H : ℝ) :=
      one_add_mul_self_le_rpow_one_add (by linarith) hn
    _ = _ := by rw [Real.rpow_natCast, add_sub_cancel]; rfl

theorem response_sq {H : ℕ} (h : 2 ≤ (H : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 2) ^ 2 ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  calc
    _ = (1 + ((H : ℝ) / 2) * (x / H)) ^ 2 := by field_simp
    _ ≤ ((1 + x / H) ^ ((H : ℝ) / 2)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (one_add_mul_self_le_rpow_one_add (by linarith [div_nonneg hx hp.le]) (by linarith)) _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 2 * ↑(2 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      simp only [response, max_eq_left (show 0 ≤ 1 + x / H by positivity)]

private lemma response_compact {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x : ℝ} (hx : |x| ≤ 1025) : 0.999999 * exp x ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  have hx' : 0 < (H : ℝ) + x := by linarith
  have hb : exp (x / (H + x)) ≤ 1 + x / H := by
    rw [← inv_inv (exp _), ← exp_neg]
    have hi : 0 < 1 + x / H := by rw [← div_self hp.ne', ← add_div]; positivity
    rw [inv_le_comm₀ (exp_pos _) hi]
    refine le_trans ?_ (add_one_le_exp _)
    rw [← div_self hp.ne', ← add_div, inv_div]
    exact le_of_eq (by field_simp; ring)
  calc
    _ ≤ exp (-0.000001) * exp x := by
      gcongr
      linarith only [add_one_le_exp (-0.000001)]
    _ ≤ exp ((H : ℝ) * (x / (H + x))) := by
      rw [← exp_add, exp_le_exp, ← mul_div_assoc, le_div_iff₀ hx']
      nlinarith
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (hb.trans (le_max_left ..)) _

private lemma response_large {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {m : ℝ} (hm : 1024 ≤ m) : 1e13 * m ^ 18 ≤ response H (0.18 * m) := by
  have hp : (0 : ℝ) < H := by linarith
  have hq : 0 < (H : ℝ) + 184.32 := by positivity
  let t := (0.18 * m - 184.32) / (H + 184.32)
  have ht : 0 ≤ t := div_nonneg (by linarith) hq.le
  have hr : m / 1024 ≤ (1 + t) ^ ((H : ℝ) / 18) := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) (by linarith))
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  have hc : 1e13 * (1024 : ℝ) ^ 18 ≤ response H 184.32 := by
    have hc := Cert.plus_sound (n := 10 ^ 74) (d := 1) (x := 18432000000000)
      (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hc
    refine le_trans ?_ (response_compact h (by norm_num))
    norm_num
    linarith
  have hm' : 0 ≤ m := by linarith
  calc
    _ = (1e13 * (1024 : ℝ) ^ 18) * (m / 1024) ^ 18 := by ring
    _ ≤ response H 184.32 * ((1 + t) ^ ((H : ℝ) / 18)) ^ 18 :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (response_nn ..)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 18 * ↑(18 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      unfold response
      rw [max_eq_left (by positivity), max_eq_left (by positivity), ← mul_pow]
      congr 1
      unfold t
      field_simp
      ring

private lemma poly_tail {P : Profile} (hp : P.Valid) {x y m : ℝ} (hm : 1024 ≤ m)
    (hx : |x| ≤ m) (hy : |y| ≤ m) :
    P.C + P.poly x y ≤ 5 * m ^ 18 := by
  have hc : 0 ≤ m := by linarith
  have hs : |x + y| ≤ 2 * m := by linarith only [hx, hy, abs_add_le x y]
  have hw : |1 + (P.w : ℝ) * (x + y)| ≤ m := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hp.wlo]
    linarith only [mul_le_mul hp.whi hs (abs_nonneg _) (by norm_num), hm]
  have hf : |P.factor (x + y)| ≤ 2 * m ^ 16 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hp.blo, abs_pow, abs_of_nonneg hp.dlo, two_mul]
    exact add_le_add ((mul_le_of_le_one_left (by positivity) hp.bhi).trans
      (pow_le_pow_left₀ (abs_nonneg _) hw _)) (hp.dhi.trans (one_le_pow₀ (by linarith)))
  have linear {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : |t| ≤ m) : a * t ≤ m :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) ha).trans
      (mul_le_of_le_one_left hc ha')
  have hk : P.factor (x + y) * (x * y) ≤ 2 * m ^ 18 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, show 2 * m ^ 18 = 2 * m ^ 16 * (m * m) by ring]
    exact mul_le_mul hf (mul_le_mul hx hy (abs_nonneg _) hc) (by positivity) (by positivity)
  have hpow : m ≤ m ^ 18 := le_self_pow₀ (by linarith) (by decide)
  unfold Profile.poly
  linarith only [hp.chi, hm, linear hp.alo hp.ahi hx, linear hp.alo' hp.ahi' hy, hk, hpow]

/-- Product of the responses from the two sets of columns. -/
def both (H : ℕ) (x y : ℝ) := response H x * response H y

theorem both_nn (H : ℕ) (x y : ℝ) : 0 ≤ both H x y :=
  mul_nonneg (response_nn ..) (response_nn ..)

private lemma both_large {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x y m : ℝ} (hm : 1024 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm' : 0.18 * m ≤ max x y) : 1e13 * m ^ 18 ≤ both H x y := by
  refine (response_large h hm).trans ?_
  rcases le_max_iff.mp hm' with hl | hr
  · have hs : 1 ≤ response H y := by simpa using response_mono H hy
    exact (response_mono H hl).trans (le_mul_of_one_le_right (response_nn ..) hs)
  have hs : 1 ≤ response H x := by simpa using response_mono H hx
  exact (response_mono H hr).trans (le_mul_of_one_le_left (response_nn ..) hs)

private lemma response_tail {P : Profile} (hp : P.Valid) {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x y t u : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|)
    (hm : 1024 ≤ max |x| |y|) :
    P.C + P.poly x y ≤ combine P.z P.r (both H) t u := by
  let m := max |x| |y|
  refine (poly_tail hp hm (le_max_left ..) (le_max_right ..)).trans ?_
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0.18 * |x| ≤ a)
      (hb' : 0.18 * |y| ≤ b) : 1e13 * m ^ 18 ≤ both H a b := by
    apply both_large h hm ha hb
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.18)]
    exact max_le_max ha' hb'
  have ht : 0.18 * |x| ≤ 0.19 * |t| := by
    linarith only [abs_abs_sub_abs_le_abs_sub t x, neg_le_abs (|t| - |x|), hx, abs_nonneg x]
  have hu : 0.18 * |y| ≤ 0.19 * |u| := by
    linarith only [abs_abs_sub_abs_le_abs_sub u y, neg_le_abs (|u| - |y|), hy, abs_nonneg y]
  unfold combine
  have h₀ := both_nn H t (P.z * u)
  have he := le_mul_of_one_le_left h₀ hp.rlo
  have h₁ := both_nn H t (-0.19 * u)
  have h₂ := both_nn H (-0.19 * t) u
  have h₃ := both_nn H (-0.19 * t) (-0.19 * u)
  rcases le_total 0 t with ht' | ht' <;> rcases le_total 0 u with hu' | hu'
  · rw [abs_of_nonneg ht'] at ht
    rw [abs_of_nonneg hu'] at hu
    have hzu := hu.trans (mul_le_mul_of_nonneg_right
      (show (0.19 : ℝ) ≤ P.z by linarith [hp.zlo]) hu')
    have z := step ht' (b := P.z * u) (by linarith [abs_nonneg y]) (by linarith) hzu
    linarith only [z, h₀, h₁, h₂, h₃, he]
  · rw [abs_of_nonneg ht'] at ht
    rw [abs_of_nonpos hu'] at hu
    have z := step ht' (b := -0.19 * u) (by linarith) (by linarith) (by linarith)
    linarith only [z, h₀, h₁, h₂, h₃, he]
  · rw [abs_of_nonpos ht'] at ht
    rw [abs_of_nonneg hu'] at hu
    have z := step (a := -0.19 * t) (by linarith) hu' (by linarith) (by linarith)
    linarith only [z, h₀, h₁, h₂, h₃, he]
  rw [abs_of_nonpos ht'] at ht
  rw [abs_of_nonpos hu'] at hu
  have z := step (a := -0.19 * t) (b := -0.19 * u) (by linarith) (by linarith)
    (by linarith) (by linarith)
  linarith only [z, h₀, h₁, h₂, h₃, he]

private lemma compact_near {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x t : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hu : |x| ≤ 1024) {a : ℝ} (ha : |a| ≤ 1) :
    0.999996 * exp (a * x) ≤ response H (a * t) := by
  have ht : |t| ≤ 1025 := by linarith only [hx, hu, abs_sub_abs_le_abs_sub t x]
  have he : |a * t| ≤ 1025 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ht
  have hg : |a * t - a * x| ≤ 0.000002 := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ?_
    linarith
  refine le_trans ?_ (response_compact h he)
  calc
    _ ≤ 0.999999 * (exp (-0.000002) * exp (a * x)) := by
      linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-0.000002)) (exp_pos (a * x)).le,
        exp_pos (a * x)]
    _ ≤ _ := by
      rw [← exp_add]
      gcongr
      linarith only [(abs_le.mp hg).1]

/-- Comparison on the whole plane. The polynomial uses the common
reference scales and the response uses the true scales in each row. -/
theorem response_bound {P : Profile} (hp : P.Valid) {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x y t u : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|) :
    P.C + P.poly x y ≤ combine P.z P.r (both H) t u := by
  rcases le_total 1024 (max |x| |y|) with hm | hm
  · exact response_tail hp h hx hy hm
  obtain ⟨hl, hr⟩ := max_le_iff.mp hm
  refine (hp.compact hl hr).trans ?_
  have hh {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      0.99999 * exp (a * x + b * y) ≤ both H (a * t) (b * u) := by
    rw [exp_add]
    refine le_trans ?_ (mul_le_mul (compact_near h hx hl ha) (compact_near h hy hr hb)
      (by positivity) (response_nn ..))
    linarith only [mul_nonneg (exp_pos (a * x)).le (exp_pos (b * y)).le]
  have hz : |(P.z : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hp.zlo], hp.zhi.le⟩
  have h₁ := hh (a := 1) (by norm_num) hz
  have h₂ := both_nn H t (-0.19 * u)
  have h₃ := both_nn H (-0.19 * t) u
  have h₄ := hh (a := -0.19) (b := -0.19) (by norm_num) (by norm_num)
  simp only [one_mul] at h₁
  unfold envelope combine
  rw [mul_add (-0.19 : ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp.rlo), h₂, h₃, h₄]

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Moments -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {ν : ι → ℝ} {Y : Finset ι} {a s : ℝ}

/-- The mass of a fraction `t` of the columns is at most `t ^ (2 * a)`. -/
def Spread (ν : ι → ℝ) (Y : Finset ι) (a : ℝ) : Prop :=
  ∀ T ⊆ Y, (Y.card : ℝ) ^ (2 * a) * ∑ i ∈ T, ν i ≤ (T.card : ℝ) ^ (2 * a)

private lemma Spread.tail (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {T : Finset ι} (hT : T ⊆ Y) (hz : ∀ i ∈ T, t ≤ ((Y.card : ℝ) * ν i) ^ a) :
    t ^ 2 * ∑ i ∈ T, ν i ≤ 1 := by
  have hy : 0 < (Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
  have hc : t ^ a⁻¹ * T.card ≤ (Y.card : ℝ) := by
    calc
      _ = ∑ _ ∈ T, t ^ a⁻¹ := by simp [mul_comm]
      _ ≤ ∑ i ∈ T, (Y.card : ℝ) * ν i := by
        refine sum_le_sum fun i hi ↦ ?_
        exact (Real.rpow_le_rpow ht.le (hz i hi) (inv_nonneg.mpr ha.le)).trans_eq
          (Real.rpow_rpow_inv (mul_nonneg hy.le (hn i)) ha.ne')
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right hy.le ((mass_mono hn hT).trans_eq hw)
  have hr := Real.rpow_le_rpow (by positivity) hc (show 0 ≤ 2 * a by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
    show a⁻¹ * (2 * a) = 2 by field_simp, Real.rpow_two] at hr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy (2 * a))
  rw [mul_one, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hf T hT) (sq_nonneg t)).trans hr

/-- Summing the tail at dyadic thresholds. -/
private lemma dyadic {L : ι → ℝ} (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1)
    (tail : ∀ t : ℝ, 0 < t → ∀ T ⊆ Y, (∀ i ∈ T, t ≤ L i) → t ^ 2 * ∑ i ∈ T, ν i ≤ 1) (k : ℕ) :
    ∑ i ∈ Y, ν i * min (L i) (2 ^ k) ≤ 3 - 2 / (2 ^ k : ℝ) := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, div_one, show (3 : ℝ) - 2 = 1 by norm_num]
    refine le_trans (b := ∑ i ∈ Y, ν i) ?_ hw.le
    exact sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hn i) (min_le_right ..)
  | succ k ih =>
    let t := (2 : ℝ) ^ k
    have ht : 0 < t := by unfold t; positivity
    let T := Y.filter fun i ↦ t ≤ L i
    have hs := tail t ht T (filter_subset _ _) fun i hi ↦ (mem_filter.mp hi).2
    have h' : (∑ i ∈ T, ν i) * t ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      linarith only [hs]
    calc
      _ ≤ (∑ i ∈ Y, ν i * min (L i) t) + (∑ i ∈ T, ν i) * t := by
        rw [pow_succ, sum_mul, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        change ν i * min (L i) (t * 2) ≤ _
        split
        next h =>
          rw [min_eq_right h]
          linarith only [mul_le_mul_of_nonneg_left (min_le_right (L i) (t * 2)) (hn i)]
        next h =>
          rw [min_eq_left (le_of_not_ge h), add_zero]
          exact mul_le_mul_of_nonneg_left (min_le_left ..) (hn i)
      _ ≤ (3 - 2 / t) + 1 / t := add_le_add ih h'
      _ = _ := by rw [pow_succ]; unfold t; ring

theorem Spread.moment (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) :
    ∑ i ∈ Y, ν i * ((Y.card : ℝ) * ν i) ^ a ≤ 3 := by
  have ht := dyadic hn hw (L := fun i ↦ ((Y.card : ℝ) * ν i) ^ a)
    (fun _ hp _ hT ↦ hf.tail hn hw ha hp hT) Y.card
  have hy : 1 ≤ (Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
  refine le_trans (le_of_eq ?_) (ht.trans (sub_le_self _ (by positivity)))
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : ν i ≤ 1 := (single_le_sum (f := ν) (fun j _ ↦ hn j) hi).trans_eq hw
  have h := (Real.rpow_le_rpow (mul_nonneg (by positivity) (hn i))
    (mul_le_of_le_one_right (show 0 ≤ (Y.card : ℝ) by positivity) hi') ha.le).trans
    (Real.rpow_le_self_of_one_le hy ha')
  rw [min_eq_left (h.trans (by exact_mod_cast (show Y.card < 2 ^ Y.card from Nat.lt_two_pow_self).le))]

theorem inv_moment (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) :
    ∑ i ∈ Y, ν i * ((Y.card : ℝ) * ν i) ^ (-a) ≤ 2 := by
  have hy : 0 < (Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ Y, ((Y.card : ℝ) * ν i + 1) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      generalize hu : (Y.card : ℝ) * ν i = x
      have hx : 0 ≤ x := hu ▸ mul_nonneg hy.le (hn i)
      rcases hx.eq_or_lt with rfl | hx
      · simp
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx, ← sub_eq_add_neg]
      rcases le_total 1 x with h | h
      · exact le_add_of_le_of_nonneg (Real.rpow_le_self_of_one_le h (by linarith)) zero_le_one
      exact le_add_of_nonneg_of_le hx.le (Real.rpow_le_one hx.le h (by linarith))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hw]; simp; ring

private lemma gap_sq {x : ℝ} (hx : 1 ≤ x) (hs : 0 < s) (ha : 2 * s ≤ a) :
    (x ^ s - 1) ^ 2 ≤ (2 * s / a) ^ 2 * x ^ a := by
  have ha' : 0 < a := by linarith
  have hv := one_le_rpow hx (show 0 ≤ a / 2 by positivity)
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x ^ (a / 2) - 1 by linarith)
    (show 0 ≤ 2 * s / a by positivity) ((div_le_one ha').mpr ha)
  have hn : 0 ≤ x := by linarith
  rw [show 1 + (x ^ (a / 2) - 1) = x ^ (a / 2) by ring, ← Real.rpow_mul hn,
    show a / 2 * (2 * s / a) = s by field_simp] at he
  have h : x ^ s - 1 ≤ 2 * s / a * x ^ (a / 2) := by
    linarith [show 0 < 2 * s / a by positivity]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (one_le_rpow hx hs.le)) h 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hn, show a / 2 * ↑(2 : ℕ) = a by push_cast; ring]

private lemma gap_pos {z : ℝ} (hz : 1 ≤ z) :
    2 * z⁻¹ + z ^ 2 - 3 ≤ 3 * (z - 1) ^ 2 ∧
    2 * z + z⁻¹ ^ 2 - 3 ≤ 3 * (z - 1) ^ 2 := by
  have hp : 0 < z := by linarith
  constructor
  · field_simp
    linarith only [mul_nonneg (sq_nonneg (z - 1)) (sub_nonneg.mpr hz)]
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (z - 1)) (sub_nonneg.mpr hz))
    (show 0 ≤ 3 * z + 1 by positivity)]

private lemma gap {x : ℝ} (hx : 0 < x) (hs : 0 < s) (ha : 2 * s ≤ a) :
    2 * x ^ (-s) + (x ^ s) ^ 2 - 3 ≤
      3 * (2 * s / a) ^ 2 * (x ^ a + x ^ (-a)) := by
  rcases le_total 1 x with h | h
  · rw [Real.rpow_neg hx.le]
    refine (gap_pos (one_le_rpow h hs.le)).1.trans ?_
    linarith only [gap_sq h hs ha, mul_nonneg (sq_nonneg (2 * s / a))
      (Real.rpow_nonneg hx.le (-a))]
  have hi := one_le_inv₀ hx |>.mpr h
  have hh := (gap_pos (one_le_rpow hi hs.le)).2
  have hh' := gap_sq hi hs ha
  rw [Real.inv_rpow hx.le, inv_inv] at hh
  simp only [Real.inv_rpow hx.le] at hh'
  rw [Real.rpow_neg hx.le, Real.rpow_neg hx.le]
  linarith only [hh, hh', mul_nonneg (sq_nonneg (2 * s / a)) (Real.rpow_nonneg hx.le a)]

private lemma Spread.balance (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hs' : 2 * s ≤ a) :
    2 * (∑ i ∈ Y, ν i * ((Y.card : ℝ) * ν i) ^ (-s)) +
      (∑ i ∈ Y, ν i * (((Y.card : ℝ) * ν i) ^ s) ^ 2) - 3 ≤ 15 * (2 * s / a) ^ 2 := by
  have h1 := hf.moment hn hw ha ha'
  have h2 := inv_moment hn hw ha ha'
  let x i := (Y.card : ℝ) * ν i
  have h : ∑ i ∈ Y, ν i * (2 * (x i) ^ (-s) + ((x i) ^ s) ^ 2 - 3) ≤
      ∑ i ∈ Y, ν i * (3 * (2 * s / a) ^ 2 * ((x i) ^ a + (x i) ^ (-a))) := by
    refine sum_le_sum fun i hi ↦ ?_
    rcases (hn i).eq_or_lt with hz | hp
    · simp [← hz]
    have hy : 0 < (Y.card : ℝ) := by
      exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨i, hi⟩)
    exact mul_le_mul_of_nonneg_left (gap (mul_pos hy hp) hs hs') hp.le
  simp only [x, mul_sub, mul_add, mul_left_comm (ν _) 2, mul_left_comm (ν _) (3 * _),
    sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hw, one_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (2 * s / a))]

/-- The factor taking the normalized powered weights back to the original ones. -/
def correct (ν : ι → ℝ) (Y : Finset ι) (h : ℝ) (i : ι) :=
  (∑ j ∈ Y, ν j ^ h) * ν i ^ (1 - h)

theorem correct_nn (hn : ∀ i, 0 ≤ ν i) (Y : Finset ι) (h : ℝ) (i : ι) :
    0 ≤ correct ν Y h i :=
  mul_nonneg (sum_nonneg fun j _ ↦ Real.rpow_nonneg (hn j) _) (Real.rpow_nonneg (hn i) _)

theorem correct_mul (hn : ∀ i, 0 ≤ ν i) (Y : Finset ι) {h : ℝ} (hh : 0 < h) (i : ι) :
    ν i ^ h * correct ν Y h i = (∑ j ∈ Y, ν j ^ h) * ν i := by
  rw [correct, mul_left_comm]
  congr 1
  rcases (hn i).eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hh.ne', zero_mul]
  rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]

private lemma correct_eq (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1)
    (hs : s < 1) (i : ι) :
    correct ν Y (1 - s) i =
      (∑ j ∈ Y, ν j * ((Y.card : ℝ) * ν j) ^ (-s)) * ((Y.card : ℝ) * ν i) ^ s := by
  have hy : 0 < (Y.card : ℝ) := by
    obtain ⟨j, hj, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact_mod_cast card_pos.mpr (show Y.Nonempty from ⟨j, hj⟩)
  rw [correct, sub_sub_cancel, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.mul_rpow hy.le (hn j), Real.mul_rpow hy.le (hn i), Real.rpow_neg hy.le]
  rcases (hn j).eq_or_lt with hz | hp
  · simp [← hz, Real.zero_rpow (sub_pos.mpr hs).ne']
  rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_neg hp.le]
  have h₁ := Real.rpow_pos_of_pos hy s
  have h₂ := Real.rpow_pos_of_pos hp s
  field_simp


theorem correct_mean (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1)
    {h : ℝ} (hh : 0 < h) : 1 ≤ ∑ i ∈ Y, ν i * correct ν Y h i := by
  let Z := ∑ i ∈ Y, ν i ^ h
  have hp : 0 < Z := by
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ Y, ν i) ≠ 0 by rw [hw]; norm_num)
    exact sum_pos' (fun j _ ↦ Real.rpow_nonneg (hn j) _) ⟨i, hi,
      Real.rpow_pos_of_pos ((hn i).lt_of_ne (Ne.symm hne)) _⟩
  apply le_of_mul_le_mul_left _ hp
  have h : ∑ i ∈ Y, (2 * (Z * ν i) - ν i ^ h) ≤ ∑ i ∈ Y, Z * (ν i * correct ν Y h i) := by
    refine sum_le_sum fun i _ ↦ ?_
    have he : ν i ^ h * correct ν Y h i = Z * ν i := correct_mul hn Y hh i
    have hs := mul_nonneg (Real.rpow_nonneg (hn i) h) (sq_nonneg (correct ν Y h i - 1))
    rw [← mul_assoc Z, ← he]
    linarith only [hs]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hw, mul_one] at h
  unfold Z at *
  linarith only [h]

private lemma Spread.correct_sq (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hs' : 2 * s ≤ a) :
    ∑ i ∈ Y, ν i * correct ν Y (1 - s) i ^ 2 ≤ exp (15 * (2 * s / a) ^ 2) := by
  let A := ∑ j ∈ Y, ν j * ((Y.card : ℝ) * ν j) ^ (-s)
  let B := ∑ j ∈ Y, ν j * (((Y.card : ℝ) * ν j) ^ s) ^ 2
  have hA : 0 ≤ A := sum_nonneg fun j _ ↦ mul_nonneg (hn j)
    (Real.rpow_nonneg (mul_nonneg (by positivity) (hn j)) _)
  have hB : 0 ≤ B := sum_nonneg fun j _ ↦ mul_nonneg (hn j) (sq_nonneg _)
  have ht (x : ℝ) : x ≤ exp (x - 1) := by linarith only [add_one_le_exp (x - 1)]
  have he : (∑ i ∈ Y, ν i * correct ν Y (1 - s) i ^ 2) = A ^ 2 * B := by
    unfold B
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [correct_eq hn hw (by linarith), mul_pow, mul_left_comm]
  rw [he]
  refine (mul_le_mul (pow_le_pow_left₀ hA (ht A) 2) (ht B) hB (by positivity)).trans ?_
  rw [sq, ← exp_add, ← exp_add, exp_le_exp]
  have hb : 2 * A + B - 3 ≤ 15 * (2 * s / a) ^ 2 := hf.balance hn hw ha ha' hs hs'
  linarith

/-- This test costs only a quadratic error before taking the large row power. -/
theorem Spread.correct_test (hf : Spread ν Y a) (hn : ∀ i, 0 ≤ ν i)
    (hw : ∑ i ∈ Y, ν i = 1) (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hs' : 2 * s ≤ a) :
    ∑ i ∈ Y, ν i * correct ν Y (1 - s) i ^ (1 - s)⁻¹ ≤
      exp (15 * (2 * s / a) ^ 2) := by
  let p := (1 - s)⁻¹ / 2
  have hh : 0 < 1 - s := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by unfold p; rw [inv_eq_one_div]; field_simp; linarith
  let E := exp (15 * (2 * s / a) ^ 2)
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hs2 := hf.correct_sq hn hw ha ha' hs hs'
  calc
    _ ≤ ∑ i ∈ Y, ν i * (1 + p * (correct ν Y (1 - s) i ^ 2 - 1)) := by
      refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hn i)
      let x := correct ν Y (1 - s) i
      have hx : 0 ≤ x := correct_nn hn _ _ _
      have hu := rpow_one_add_le_one_add_mul_self
        (show -1 ≤ x ^ 2 - 1 by linarith [sq_nonneg x]) hp hp'
      rw [show 1 + (x ^ 2 - 1) = x ^ 2 by ring, ← Real.rpow_natCast_mul hx,
        show ↑(2 : ℕ) * p = (1 - s)⁻¹ by unfold p; push_cast; ring] at hu
      exact hu
    _ ≤ _ := by
      simp only [mul_add, mul_one, mul_left_comm (ν _) p, mul_sub, sum_add_distrib, ← mul_sum,
        sum_sub_distrib, ← sum_mul, hw]
      change _ ≤ E
      change _ ≤ E at hs2
      linarith only [mul_le_mul_of_nonneg_left hs2 hp, mul_nonneg (sub_nonneg.mpr hp')
        (sub_nonneg.mpr he)]

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Layer -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology

variable {ι : Type} {h : ℝ} {μ : ι → ℝ} {X : Finset ι} {H : ℕ}

open scoped Classical

/-- A graph, threshold, column set and weights. The power is a parameter. -/
structure Layer (ι : Type) (h : ℝ) where
  G : SimpleGraph ι
  d : ℝ
  Y : Finset ι
  ν : ι → ℝ

namespace Layer

variable (A : Layer ι h)

def raw (i : ι) (f : ι → ℝ) :=
  ∑ j ∈ A.Y, A.ν j ^ h * (link A.G i j - A.d) * f j

def base (i : ι) := A.raw i 1

def part (H : ℕ) (i : ι) := max (A.base i) 0 ^ H

def ratio (i : ι) (f : ι → ℝ) := A.raw i f / A.base i

def gain (H : ℕ) (i : ι) (f : ι → ℝ) := max (A.ratio i f) 0 ^ H

def cost (f : ι → ℝ) := (∑ j ∈ A.Y, A.ν j * (f j) ^ h⁻¹) ^ h

theorem part_nn (H : ℕ) (i : ι) : 0 ≤ A.part H i := pow_nonneg (le_max_right ..) _

theorem cost_nn (hn : ∀ i, 0 ≤ A.ν i) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ A.cost f :=
  Real.rpow_nonneg (sum_nonneg fun j _ ↦ mul_nonneg (hn j) (Real.rpow_nonneg (hf j) _)) _

theorem cost_one (hw : ∑ j ∈ A.Y, A.ν j = 1) : A.cost 1 = 1 := by simp [cost, hw]

theorem ratio_one {i : ι} (hi : 0 < A.base i) : A.ratio i 1 = 1 :=
  div_self hi.ne'

theorem gain_one {i : ι} (hi : 0 < A.base i) (H : ℕ) : A.gain H i 1 = 1 := by
  simp [gain, A.ratio_one hi]

/-- At the joint maximum the single-column tests also hold for either colour. -/
structure Maximal (H : ℕ) (X : Finset ι) (μ : ι → ℝ) : Prop where
  pow_pos : 0 < H
  exponent : 0 < h
  nonneg : ∀ j, 0 ≤ A.ν j
  unit : ∑ j ∈ A.Y, A.ν j = 1
  row_nn : ∀ i, 0 ≤ μ i
  row_unit : ∑ i ∈ X, μ i = 1
  active : ∀ i ∈ X, 0 < μ i → 0 < A.base i
  free : ∀ f : ι → ℝ, (∀ j, 0 ≤ f j) →
    ∑ i ∈ X, μ i * A.gain H i f ≤ A.cost f ^ H

variable {A}

theorem Maximal.power (o : A.Maximal H X μ) (f : ι → ℝ) :
    (∑ i ∈ X, μ i * A.ratio i f) ≤ ∑ i ∈ X, μ i * max (A.ratio i f) 0 ∧
    (∑ i ∈ X, μ i * max (A.ratio i f) 0) ^ H ≤ ∑ i ∈ X, μ i * A.gain H i f := by
  refine ⟨sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left ..) (o.row_nn i), ?_⟩
  have hp : 1 ≤ (H : ℝ) := by exact_mod_cast o.pow_pos
  have hh := (convexOn_rpow hp).map_sum_le (p := fun i ↦ max (A.ratio i f) 0)
    (fun i _ ↦ o.row_nn i) o.row_unit (fun i _ ↦ Set.mem_Ici.mpr (le_max_right (A.ratio i f) 0))
  simpa only [gain, smul_eq_mul, Real.rpow_natCast] using hh

theorem Maximal.linear (o : A.Maximal H X μ) {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ X, μ i * A.ratio i f ≤ A.cost f := by
  obtain ⟨h₁, h₂⟩ := o.power f
  exact h₁.trans (le_of_pow_le_pow_left₀ o.pow_pos.ne' (A.cost_nn o.nonneg hf)
    (h₂.trans (o.free f hf)))

private lemma Maximal.column (o : A.Maximal H X μ) {j : ι} (hj : j ∈ A.Y) :
    ∑ i ∈ X, μ i * (A.ν j ^ h * (link A.G i j - A.d) / A.base i) = A.ν j := by
  suffices hh : ∑ i ∈ X, μ i * (A.ν j ^ h * (link A.G i j - A.d) / A.base i) =
      1 * A.ν j by simpa using hh
  refine marginal o.exponent fun x hx ↦ ?_
  let f (y : ι) := if y = j then x ^ h else 1
  have hf (y : ι) : 0 ≤ f y := by unfold f; split <;> positivity
  have he : A.cost f = (1 + (x - 1) * A.ν j) ^ h := by
    unfold cost
    congr 1
    calc
      _ = ∑ y ∈ A.Y, (A.ν y + if y = j then (x - 1) * A.ν y else 0) := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y = j <;> simp [f, hy, Real.rpow_rpow_inv hx.le o.exponent.ne']
        ring
      _ = _ := by simp [sum_add_distrib, o.unit, hj]
  have hr (i : ι) : A.raw i f = A.base i +
      (x ^ h - 1) * (A.ν j ^ h * (link A.G i j - A.d)) := by
    let u y := A.ν y ^ h * (link A.G i y - A.d)
    calc
      _ = ∑ y ∈ A.Y, (u y + if y = j then (x ^ h - 1) * u y else 0) := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y = j <;> simp [u, f, hy]
        ring
      _ = _ := by simp [sum_add_distrib, hj, base, raw, u]
  rw [one_mul, ← he]
  refine le_trans (le_of_eq ?_) (o.linear hf)
  nth_rw 1 [← o.row_unit]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  have ha := o.active i hi hp
  rw [ratio, hr]
  field_simp

/-- The expected relative change is exactly the column average, for every tilt. -/
theorem Maximal.marginal (o : A.Maximal H X μ) (f : ι → ℝ) :
    ∑ i ∈ X, μ i * A.ratio i f = ∑ j ∈ A.Y, A.ν j * f j := by
  simp only [ratio, raw, sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  conv_rhs => lhs; rw [← o.column hj]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Indicator used to delete columns. -/
def cut (T : Finset ι) (j : ι) : ℝ := if j ∈ T then 1 else 0

theorem cut_nn (T : Finset ι) (j : ι) : 0 ≤ cut T j := by unfold cut; split <;> norm_num

theorem cut_mean {T : Finset ι} (ht : T ⊆ A.Y) :
    ∑ j ∈ A.Y, A.ν j * cut T j = ∑ j ∈ T, A.ν j := by
  simp [cut, sum_ite_mem, inter_eq_right.mpr ht]

theorem cut_cost {T : Finset ι} (hh : 0 < h) (ht : T ⊆ A.Y) :
    A.cost (cut T) = (∑ j ∈ T, A.ν j) ^ h := by
  simp [cost, cut, ite_pow, Real.zero_rpow (inv_pos.mpr hh).ne', sum_ite_mem, inter_eq_right.mpr ht]

theorem Maximal.cut_lower (o : A.Maximal H X μ) {T : Finset ι} (ht : T ⊆ A.Y) :
    (∑ j ∈ T, A.ν j) ^ H ≤ ∑ i ∈ X, μ i * A.gain H i (cut T) := by
  obtain ⟨hl, hr⟩ := o.power (cut T)
  rw [o.marginal, cut_mean ht] at hl
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ ↦ o.nonneg i) hl H).trans hr

theorem Maximal.spread (o : A.Maximal H X μ) {a η : ℝ} (hh : h < 1)
    (he : 2 * a * (1 - h) * H = η)
    (hd : ∀ T ⊆ A.Y, (A.Y.card : ℝ) ^ η * (∑ i ∈ X, μ i * A.gain H i (cut T)) ≤
      (T.card : ℝ) ^ η * A.cost (cut T) ^ H) :
    Spread A.ν A.Y a := by
  intro T ht
  let m := ∑ j ∈ T, A.ν j
  have hm : 0 ≤ m := sum_nonneg fun j _ ↦ o.nonneg j
  have hc := (mul_le_mul_of_nonneg_left (o.cut_lower ht)
    (show 0 ≤ (A.Y.card : ℝ) ^ η by positivity)).trans (hd T ht)
  rw [cut_cost o.exponent ht] at hc
  have he' (n : ℕ) : (n : ℝ) ^ η = (((n : ℝ) ^ (2 * a)) ^ (1 - h)) ^ H := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity), he]
  rw [he', he', ← mul_pow, ← mul_pow] at hc
  have hr := le_of_pow_le_pow_left₀ o.pow_pos.ne'
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hm h)) hc
  have hs : ((A.Y.card : ℝ) ^ (2 * a)) ^ (1 - h) * m ≤
      ((T.card : ℝ) ^ (2 * a)) ^ (1 - h) * m ^ h := hr
  apply power_cancel (s := h) (mul_nonneg (Real.rpow_nonneg (by positivity) _) hm)
    (Real.rpow_nonneg (by positivity) _) hh
  have hy : 0 < (A.Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
      rw [o.unit]; norm_num)
    exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
  have hy' := Real.rpow_pos_of_pos hy (2 * a)
  have hu := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hy'.le h)
  rw [← mul_assoc, ← Real.rpow_add hy', add_sub_cancel, Real.rpow_one] at hu
  rw [Real.mul_rpow hy'.le hm]
  exact hu.trans_eq (by ring)

end Layer

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Average -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {X S : Finset ι} {μ : ι → ℝ} {H : ℕ}

open scoped Classical

/-- An edge uses the full tilt in its own colour. -/
def orient (G : SimpleGraph ι) (v i : ι) (f g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if G.Adj v i then f x y else g y x

/-- Only the move on a blue edge is multiplied by the relative weight. -/
def moveTerm (ω : Plan) (G : SimpleGraph ι) (v i : ι) (H : ℕ) :=
  orient G v i (fun x y ↦ both H x (ω.blue * y))
    (fun x y ↦ ω.weight * both H x (ω.red * y))

private lemma main_sum (ω : Plan) (G : SimpleGraph ι) (H : ℕ) {v : ι} (hv : v ∈ S)
    (t u : ι → ℝ) (μ : ι → ℝ) :
    ∑ i ∈ S, μ i * moveTerm ω G v i H (t i) (u i) =
      ∑ i ∈ nb G S v, μ i * both H (t i) (ω.blue * u i) +
      ω.weight * (∑ i ∈ nb Gᶜ S v, μ i * both H (u i) (ω.red * t i)) +
      ω.weight * (μ v * both H (u v) (ω.red * t v)) := by
  rw [← sum_nb G hv, mul_sum]
  congr 1
  · congr 1
    · exact sum_congr rfl fun i hi ↦ by simp [moveTerm, orient, (mem_nb.mp hi).2]
    · exact sum_congr rfl fun i hi ↦ by
        have ha := (mem_nb.mp hi).2
        rw [SimpleGraph.compl_adj] at ha
        simp [moveTerm, orient, ha.2, mul_left_comm]
  · simp [moveTerm, orient, mul_left_comm]

private lemma orient_combine (ω : Plan) (G : SimpleGraph ι) (v i : ι) (H : ℕ) (x y : ℝ) :
    orient G v i (combine ω.blue 1 (both H)) (combine ω.red ω.weight (both H)) x y =
      moveTerm ω G v i H x y +
        1e-11 * (both H x (-0.19 * y) + both H (-0.19 * x) y) +
        1e-11 * both H (-0.19 * x) (-0.19 * y) := by
  unfold moveTerm orient
  split <;> unfold combine both <;> ring

/-- All tests that occur at one pivot. They have been restricted to the same
large subset at both ends of each edge. -/
structure Tests (ω : Plan) (L : ℝ) (G : SimpleGraph ι) (H : ℕ) (S : Finset ι) (μ : ι → ℝ)
    (v : ι) (t u : ι → ℝ) : Prop where
  moves : ∑ i ∈ nb G S v, μ i * both H (t i) (ω.blue * u i) +
      ω.weight * (∑ i ∈ nb Gᶜ S v, μ i * both H (u i) (ω.red * t i)) ≤ L
  atom : ω.weight * (μ v * both H (u v) (ω.red * t v)) ≤ 0.00001
  first : ∑ i ∈ S, μ i * both H (t i) (-0.19 * u i) ≤ 100000
  second : ∑ i ∈ S, μ i * both H (-0.19 * t i) (u i) ≤ 100000
  last : ∑ i ∈ S, μ i * both H (-0.19 * t i) (-0.19 * u i) ≤ 100000

private theorem Tests.strict {ω : Plan} {L : ℝ} {G : SimpleGraph ι} {t u : ι → ℝ}
    (h : 1e36 ≤ (H : ℝ)) {v : ι} (hv : v ∈ S)
    (hn : ∀ i, 0 ≤ μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    (ht : Tests ω L G H S μ v t u) {x y : ι → ℝ}
    {P : Profile} {z r : ℚ} (hp : P.Valid) (hq : (P.turn z r).Valid) (h₁ : (P.r : ℝ) = 1)
    (hb : (P.z : ℝ) = ω.blue) (ha : (z : ℝ) = ω.red) (hr : (r : ℝ) = ω.weight) (hl : L + 0.00002 ≤ P.C)
    (hx : ∀ i ∈ S, |t i - x i| ≤ 1e-9 * |x i|) (hy : ∀ i ∈ S, |u i - y i| ≤ 1e-9 * |y i|) :
    ∑ i ∈ S, μ i * P.poly (x i) (y i) < 0 := by
  have he : (∑ i ∈ S, μ i) * (P.C : ℝ) + (∑ i ∈ S, μ i * P.poly (x i) (y i)) ≤
      ∑ i ∈ S, μ i * moveTerm ω G v i H (t i) (u i) +
      1e-11 * (∑ i ∈ S, μ i * both H (t i) (-0.19 * u i) +
        ∑ i ∈ S, μ i * both H (-0.19 * t i) (u i)) +
      1e-11 * ∑ i ∈ S, μ i * both H (-0.19 * t i) (-0.19 * u i) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    have hp : (P.C : ℝ) + P.poly (x i) (y i) ≤
        orient G v i (combine ω.blue 1 (both H)) (combine ω.red ω.weight (both H)) (t i) (u i) := by
      rw [← hb, ← ha, ← hr]
      unfold orient
      split
      · rw [← h₁]
        exact response_bound hp h (hx i hi) (hy i hi)
      rw [P.poly_swap z r]
      exact response_bound hq h (hy i hi) (hx i hi)
    rw [orient_combine] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (hn i)]
  rw [main_sum ω G H hv] at he
  linarith only [he, mul_le_mul_of_nonneg_right hs hp.clo, hl, hp.chi, ht.moves, ht.atom,
    ht.first, ht.second, ht.last]

/-- At least one row of two scaled Gram matrices must violate the tests. -/
theorem tests_impossible {ω : Plan} {L : ℝ} (hz : Admissible ω L)
    {G : SimpleGraph ι} {R B : ι → ι → ℝ} {r s : ι → ℝ}
    (h : 1e36 ≤ (H : ℝ)) (hR : Kernel S R) (hB : Kernel S B)
    (hn : ∀ i, 0 ≤ μ i) (hp : ∀ i ∈ S, 0 < μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ i ∈ S, |r i - a| ≤ 1e-9 * a) (hu : ∀ i ∈ S, |s i - b| ≤ 1e-9 * b)
    (ht : ∀ v ∈ S, Tests ω L G H S μ v (fun i ↦ R v i * r i) (fun i ↦ B v i * s i)) :
    False := by
  have hne : S.Nonempty := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ S, μ i) ≠ 0 by linarith)
    exact ⟨i, hi⟩
  obtain ⟨P,z,w,hP,hQ,h₁,hb₀,ha₀,hr₀,hl⟩ := hz
  have hc := P.poly_mean hP.alo hP.blo hP.wlo hP.alo' hP.dlo (hR.scale ha.le) (hB.scale hb.le) μ
  have he {t c : ℝ} (hc : 0 < c) (hd : |t - c| ≤ 1e-9 * c) (u : ℝ) :
      |u * t - u * c| ≤ 1e-9 * |u * c| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hc, mul_left_comm (1e-9 : ℝ)]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  apply not_lt_of_ge hc
  refine sum_neg ?_ hne
  intro v hv
  exact mul_neg_of_pos_of_neg (hp v hv) ((ht v hv).strict h hv hn hs hP hQ h₁ hb₀ ha₀ hr₀ hl
    (fun i hi ↦ he ha (hr i hi) _) (fun i hi ↦ he hb (hu i hi) _))

/-- Small excess over the tangent forces a small first absolute moment. -/
theorem center_small (h : 2 ≤ (H : ℝ)) (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {t : ι → ℝ} (ht : 0 ≤ ∑ i ∈ X, μ i * t i)
    (ht' : ∑ i ∈ X, μ i * response H (t i) ≤ 1 + 1e-36) :
    ∑ i ∈ X, μ i * |t i| ≤ 4e-18 := by
  have hp (x : ℝ) : |x| ≤ 2e-18 - x + 2e18 * (response H x - 1 - x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith only [response_sq h hx, sq_nonneg (x - 2e-18)]
    rw [abs_of_nonpos hx]
    linarith only [response_tangent (H := H) (by linarith) x]
  have hb : ∑ i ∈ X, μ i * |t i| ≤ (∑ i ∈ X, μ i) * 2e-18 - (∑ i ∈ X, μ i * t i) +
      2e18 * ((∑ i ∈ X, μ i * response H (t i)) - ∑ i ∈ X, μ i - ∑ i ∈ X, μ i * t i) := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (hp (t i)) (hn i)]
  linarith only [hb, hw, ht, ht']

/-- Keep only active rows where both column corrections are small. -/
theorem good_subset (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {t u : ι → ℝ} (ht : ∑ i ∈ X, μ i * |t i| ≤ 5e-18)
    (hu : ∑ i ∈ X, μ i * |u i| ≤ 5e-18) :
    ∃ S ⊆ X, 0.9999999999 ≤ ∑ i ∈ S, μ i ∧
      ∀ i ∈ S, 0 < μ i ∧ |t i| ≤ 0.000001 ∧ |u i| ≤ 0.000001 := by
  classical
  let S := X.filter fun i ↦ 0 < μ i ∧ |t i| ≤ 0.000001 ∧ |u i| ≤ 0.000001
  refine ⟨S, filter_subset _ _, ?_, fun _ hi ↦ (mem_filter.mp hi).2⟩
  have hh : (∑ i ∈ X, μ i) * 0.000001 ≤ (∑ i ∈ S, μ i) * 0.000001 +
      (∑ i ∈ X, μ i * |t i|) + ∑ i ∈ X, μ i * |u i| := by
    unfold S
    rw [sum_mul, sum_mul, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have h₁ := mul_nonneg (hn i) (abs_nonneg (t i))
    have h₂ := mul_nonneg (hn i) (abs_nonneg (u i))
    split
    · linarith only [h₁, h₂]
    next hm =>
      rcases (hn i).eq_or_lt with he | hp
      · simp [← he]
      by_cases ha : |t i| ≤ 0.000001
      · have hb : 0.000001 < |u i| := lt_of_not_ge fun hb ↦ hm ⟨hp, ha, hb⟩
        linarith only [h₁, mul_lt_mul_of_pos_left hb hp]
      linarith only [h₂, mul_lt_mul_of_pos_left (lt_of_not_ge ha) hp]
  linarith only [hh, ht, hu, hw]


end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Correlation -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology

namespace Layer

variable {ι : Type} {h : ℝ} {μ : ι → ℝ} {X : Finset ι} {H : ℕ}

variable (A : Layer ι h)

def total := ∑ j ∈ A.Y, A.ν j ^ h

/-- The probability of adjacency in the powered and ordinary measures. -/
def mass (i : ι) := (∑ j ∈ A.Y, A.ν j ^ h * link A.G i j) / A.total
def prob (i : ι) := ∑ j ∈ A.Y, A.ν j * link A.G i j

def factor (i : ι) := A.total * A.mass i / A.base i

def diff (H : ℕ) (i : ι) := H * (A.prob i - A.mass i) / A.mass i

def centered (i j : ι) := link A.G i j / A.mass i - 1

def tilt (v : ι) (u : ℝ) (j : ι) := 1 + u * A.centered v j

def gram (H : ℕ) (v i : ι) :=
  ∑ j ∈ A.Y, ((H : ℝ) * A.ν j ^ h / A.total) * A.centered v j * A.centered i j

def corr (H : ℕ) (v i : ι) := A.gram H v i * A.factor i

theorem kernel (hn : ∀ j, 0 ≤ A.ν j) (H : ℕ) (S : Finset ι) :
    Kernel S (A.gram H) := by
  have ht : 0 ≤ A.total := sum_nonneg fun j _ ↦ Real.rpow_nonneg (hn j) _
  exact kernel_of_gram A.Y (ν := fun j ↦ (H : ℝ) * A.ν j ^ h / A.total)
    (fun j ↦ div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hn j) h)) ht) A.centered

theorem total_pos (hn : ∀ j, 0 ≤ A.ν j) (hw : ∑ j ∈ A.Y, A.ν j = 1) : 0 < A.total := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
    rw [hw]; norm_num)
  exact sum_pos' (fun j _ ↦ Real.rpow_nonneg (hn j) _) ⟨i, hi,
    Real.rpow_pos_of_pos ((hn i).lt_of_ne (Ne.symm hne)) _⟩

theorem base_eq (ht : 0 < A.total) (i : ι) :
    A.base i = A.total * (A.mass i - A.d) := by
  rw [mass, mul_sub, mul_div_cancel₀ _ ht.ne']
  simp [base, raw, mul_sub, sum_sub_distrib, ← sum_mul, total]

theorem mass_gt (ht : 0 < A.total) {i : ι} (hi : 0 < A.base i) :
    A.d < A.mass i := by
  rw [A.base_eq ht i] at hi
  exact sub_pos.mp (pos_of_mul_pos_right hi ht.le)

theorem mass_le (hn : ∀ j, 0 ≤ A.ν j) (ht : 0 < A.total) (i : ι) :
    A.mass i ≤ 1 := by
  rw [mass, div_le_one ht]
  exact sum_le_sum fun j _ ↦ mul_le_of_le_one_right
    (Real.rpow_nonneg (hn j) _) (link_le ..)

theorem factor_ge (ht : 0 < A.total) (hd : 0 ≤ A.d) {i : ι} (hi : 0 < A.base i) :
    1 ≤ A.factor i := by
  rw [factor, le_div_iff₀ hi, one_mul, A.base_eq ht]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hd) ht.le

private lemma centered_zero {v : ι} (ht : 0 < A.total) (hv : 0 < A.mass v) :
    ∑ j ∈ A.Y, A.ν j ^ h * A.centered v j = 0 := by
  simp only [centered, mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div]
  rw [sub_eq_zero, div_eq_iff hv.ne']
  change _ = A.total * A.mass v
  rw [mass, mul_div_cancel₀ _ ht.ne']

theorem ratio_tilt (ht : 0 < A.total) (hH : 0 < (H : ℝ)) {v i : ι}
    (hv : 0 < A.mass v) (hi : 0 < A.mass i) (ha : 0 < A.base i) (u : ℝ) :
    A.ratio i (A.tilt v u) = 1 + u * A.corr H v i / H := by
  have h₀ := A.centered_zero ht hv
  have hr : (H : ℝ) * (A.raw i (A.tilt v u) - A.base i) =
      u * A.gram H v i * (A.total * A.mass i) := by
    have hc : u * A.gram H v i * (A.total * A.mass i) =
        u * A.gram H v i * (A.total * A.mass i) +
        ((H : ℝ) * u * (A.mass i - A.d)) * ∑ j ∈ A.Y, A.ν j ^ h * A.centered v j := by
      rw [h₀]; ring
    rw [hc]
    simp only [base, raw, tilt, gram, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib,
      Pi.one_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show A.centered i j = link A.G i j / A.mass i - 1 by rfl]
    field_simp
    ring
  rw [ratio, corr, factor]
  field_simp
  linarith only [hr]

theorem gain_tilt (ht : 0 < A.total) (hH : 0 < (H : ℝ)) {v i : ι}
    (hv : 0 < A.mass v) (hi : 0 < A.mass i) (ha : 0 < A.base i) (u : ℝ) :
    A.gain H i (A.tilt v u) = response H (u * A.corr H v i) := by
  rw [gain, A.ratio_tilt ht hH hv hi ha, response]

theorem ratio_correct (ht : 0 < A.total) (hn : ∀ j, 0 ≤ A.ν j) (hw : ∑ j ∈ A.Y, A.ν j = 1)
    (hh : 0 < h) (hH : 0 < (H : ℝ)) {i : ι} (hi : 0 < A.mass i) (ha : 0 < A.base i) :
    A.ratio i (correct A.ν A.Y h) = 1 + A.factor i * A.diff H i / H := by
  have he : A.raw i (correct A.ν A.Y h) = A.total * (A.prob i - A.d) := by
    calc
      _ = ∑ j ∈ A.Y, A.total * (A.ν j * link A.G i j - A.ν j * A.d) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_right_comm, correct_mul hn A.Y hh]
        unfold total; ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, hw, one_mul, prob]
  rw [ratio, he, factor, diff]
  field_simp
  linarith only [A.base_eq ht i]

variable {A}

theorem Maximal.total (o : A.Maximal H X μ) : 0 < A.total := A.total_pos o.nonneg o.unit

theorem Maximal.high (o : A.Maximal H X μ) (hd : 0 ≤ A.d)
    {i : ι} (hi : i ∈ X) (hp : 0 < μ i) : 0 < A.mass i :=
  hd.trans_lt (A.mass_gt o.total (o.active i hi hp))

theorem Maximal.mean (o : A.Maximal H X μ) {t f : ι → ℝ}
    (ht : ∀ i ∈ X, 0 < μ i → A.ratio i f = 1 + t i / H) :
    ∑ i ∈ X, μ i * t i = (H : ℝ) * (∑ j ∈ A.Y, A.ν j * f j - 1) := by
  have hh : 0 < (H : ℝ) := by exact_mod_cast o.pow_pos
  rw [← o.marginal, ← o.row_unit, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  rw [ht i hi hp]
  field_simp
  ring

theorem Maximal.center (o : A.Maximal H X μ) (hd : 0 ≤ A.d) (hh : 2 ≤ (H : ℝ))
    (hc : A.cost (correct A.ν A.Y h) ^ H ≤ 1 + 1e-36) :
    ∑ i ∈ X, μ i * |A.diff H i| ≤ 4e-18 := by
  let t (i : ι) := A.factor i * A.diff H i
  have hp : (0 : ℝ) < H := by linarith
  have he (i : ι) (hi : i ∈ X) (hu : 0 < μ i) :
      A.ratio i (correct A.ν A.Y h) = 1 + t i / H :=
    A.ratio_correct o.total o.nonneg o.unit o.exponent hp (o.high hd hi hu) (o.active i hi hu)
  have ht : 0 ≤ ∑ i ∈ X, μ i * t i := by
    rw [o.mean he]
    exact mul_nonneg hp.le (sub_nonneg.mpr (correct_mean o.nonneg o.unit o.exponent))
  have hr : ∑ i ∈ X, μ i * response H (t i) ≤ 1 + 1e-36 := by
    refine le_trans (le_of_eq ?_) ((o.free _ (correct_nn o.nonneg A.Y h)).trans hc)
    refine sum_congr rfl fun i hi ↦ ?_
    rcases (o.row_nn i).eq_or_lt with hz | hu
    · simp [← hz]
    rw [gain, he i hi hu, response]
  refine le_trans ?_ (center_small hh o.row_nn o.row_unit ht hr)
  refine sum_le_sum fun i hi ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hu
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [show t i = A.factor i * A.diff H i by rfl, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) ((A.factor_ge o.total hd (o.active i hi hu)).trans
    (le_abs_self _))

end Layer

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.TiltCosts -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


/-- Costs in the logarithm for a clique step and a partial tilt. -/
def full (p J : ℝ) := -J * log p + 0.000001
def partialCost (p J θ : ℝ) := J * charge p θ + 0.000002

/-- Conditions on the common finite row power. -/
structure Ready (H : ℕ) (h J a p θ : ℝ) : Prop where
  large : 1e36 ≤ (H : ℝ)
  index : 0 < a
  index' : a ≤ 1
  loss : 0 < 1 - h
  loss' : 2 * (1 - h) ≤ a
  match_pow : (1 - h) * H = J
  lower : 0.16 ≤ p
  upper : p ≤ 1
  positive : 0 ≤ θ
  lt_one : θ < 1
  partial_bound : DiagonalRamseyImpl.tilt p θ h ≤ exp ((J * charge p θ + 0.000001) / H)
  correct_bound : exp ((H : ℝ) * (15 * (2 * (1 - h) / a) ^ 2)) ≤ 1 + 1e-36

variable {ι : Type} {h p J a θ : ℝ} {μ : ι → ℝ} {X : Finset ι} {H : ℕ}

namespace Ready

variable (b : Ready H h J a p θ)

include b

theorem pos : 0 < (H : ℝ) := by linarith [b.large]
theorem hpos : 0 < h := by linarith [b.loss', b.index']
theorem hlt : h < 1 := by linarith [b.loss]
theorem ppos : 0 < p := by linarith [b.lower]

theorem corrected {ν : ι → ℝ} {Y : Finset ι} (hf : Spread ν Y a)
    (hn : ∀ i, 0 ≤ ν i) (hw : ∑ i ∈ Y, ν i = 1) :
    ((∑ i ∈ Y, ν i * correct ν Y h i ^ h⁻¹) ^ h) ^ H ≤ 1 + 1e-36 := by
  have hc := hf.correct_test hn hw b.index b.index' b.loss b.loss'
  rw [sub_sub_cancel] at hc
  have he := b.correct_bound
  rw [exp_nat_mul] at he
  refine le_trans (pow_le_pow_left₀ (by
    exact Real.rpow_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (hn i)
      (Real.rpow_nonneg (correct_nn hn Y _ i) _)) _) ?_ H) he
  refine (Real.rpow_le_rpow (sum_nonneg fun i _ ↦ mul_nonneg (hn i)
    (Real.rpow_nonneg (correct_nn hn Y _ i) _)) hc b.hpos.le).trans ?_
  exact Real.rpow_le_self_of_one_le (one_le_exp_iff.mpr (by positivity)) b.hlt.le

end Ready

namespace Layer

variable {A : Layer ι h} {v : ι}

/-- A pivot whose ordinary and powered column probabilities nearly agree. -/
structure Good (A : Layer ι h) (H : ℕ) (p : ℝ) (v : ι) : Prop where
  nonneg : ∀ j, 0 ≤ A.ν j
  unit : ∑ j ∈ A.Y, A.ν j = 1
  high : p ≤ A.mass v
  base : p ≤ A.d
  close : |A.diff H v| ≤ 0.000001

namespace Good

variable (g : A.Good H p v) (b : Ready H h J a p θ)

include g b

theorem mpos : 0 < A.mass v := b.ppos.trans_le g.high

theorem tbound : A.prob v ≤ (1 + 0.000001 / H) * A.mass v := by
  have hh := b.pos
  have h := (div_le_iff₀ (g.mpos b)).mp (abs_le.mp g.close).2
  field_simp
  linarith

theorem nonnegative {u : ℝ} (hl : -0.19 ≤ u) (hr : u ≤ 1) (j : ι) :
    0 ≤ A.tilt v u j := by
  have hm := g.mpos b
  have ha := b.lower.trans g.high
  have hx := div_nonneg (link_nonneg A.G v j) hm.le
  have hy : link A.G v j / A.mass v ≤ 25 / 4 :=
    (div_le_iff₀ hm).mpr (by linarith [link_le A.G v j])
  unfold tilt centered
  rcases le_total 0 u with hu | hu <;> nlinarith

theorem cap {u B : ℝ} (hu : |u| ≤ 1) (hf : ∀ i, 0 ≤ A.tilt v u i)
    (hb : 0 < B) (hB : ∀ i, A.tilt v u i ≤ B) :
    A.cost (A.tilt v u) ^ H ≤ exp (J * log B + 0.000001) := by
  have hh := b.hpos
  have hH := b.pos
  have hm := g.mpos b
  have he : ∑ i ∈ A.Y, A.ν i * A.tilt v u i = 1 + u * A.diff H v / H := by
    calc
      _ = ∑ i ∈ A.Y, (A.ν i + u * ((A.ν i * link A.G v i) / A.mass v - A.ν i)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        unfold tilt centered
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div, g.unit, diff, prob]
        field_simp
  have he' : ∑ i ∈ A.Y, A.ν i * A.tilt v u i ≤ exp (0.000001 / H) := by
    rw [he, add_comm]
    refine le_trans ?_ (add_one_le_exp _)
    have h : u * A.diff H v ≤ 0.000001 := (le_abs_self (u * A.diff H v)).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans g.close)
    gcongr
  have hl : 0 ≤ h⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hh).mpr b.hlt.le)
  have hc : ∑ i ∈ A.Y, A.ν i * (A.tilt v u i) ^ h⁻¹ ≤
      exp (0.000001 / H) * B ^ (h⁻¹ - 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hb.le _))
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := Real.rpow_le_rpow (hf i) (hB i) hl
    have hr : (A.tilt v u i) ^ h⁻¹ = A.tilt v u i * (A.tilt v u i) ^ (h⁻¹ - 1) := by
      nth_rw 1 [show h⁻¹ = 1 + (h⁻¹ - 1) by ring]
      rw [Real.rpow_add' (hf i) (by linarith [inv_pos.mpr hh]), Real.rpow_one]
    rw [hr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (mul_nonneg (g.nonneg i) (hf i))
  refine le_trans (pow_le_pow_left₀ (A.cost_nn g.nonneg hf) (Real.rpow_le_rpow
    (sum_nonneg fun i _ ↦ mul_nonneg (g.nonneg i) (Real.rpow_nonneg (hf i) _)) hc hh.le) H) ?_
  rw [Real.rpow_def_of_pos hb, ← exp_add, ← exp_mul, ← exp_nat_mul, exp_le_exp, ← b.match_pow]
  field_simp
  nlinarith [b.hlt]

theorem cost_full : A.cost (A.tilt v 1) ^ H ≤ exp (full p J) := by
  have hm := g.mpos b
  have hp := b.ppos
  have h : ∀ i, A.tilt v 1 i ≤ p⁻¹ := by
    intro i
    unfold tilt centered
    rw [one_mul, add_sub_cancel, ← one_div]
    exact div_le_div₀ zero_le_one (link_le ..) hp g.high
  have hh := g.cap b (u := 1) (by norm_num)
    (g.nonnegative b (by norm_num) le_rfl) (inv_pos.mpr hp) h
  rwa [Real.log_inv, mul_neg, ← neg_mul] at hh

theorem cost_negative : A.cost (A.tilt v (-0.19)) ^ H ≤ exp (J * log 1.19 + 0.000001) := by
  refine g.cap b (by norm_num) (g.nonnegative b le_rfl (by norm_num)) (by norm_num) ?_
  intro i
  unfold tilt centered
  linarith only [div_nonneg (link_nonneg A.G v i) (g.mpos b).le]

theorem cost_partial : A.cost (A.tilt v θ) ^ H ≤ exp (partialCost p J θ) := by
  have hm := g.mpos b
  have hh := b.hpos
  have hH := b.pos
  have hle := b.hlt.le
  let c := boost (A.mass v) θ ^ h⁻¹
  let d := (1 - θ : ℝ) ^ h⁻¹
  let t := 1 + 0.000001 / (H : ℝ)
  let Z := DiagonalRamseyImpl.tilt p θ h
  have hθ := b.positive
  have htθ := b.lt_one
  have hd : 0 ≤ d := Real.rpow_nonneg (by linarith) _
  have hcd : d ≤ c := Real.rpow_le_rpow (sub_nonneg.mpr htθ.le)
    (le_add_of_nonneg_right (by positivity)) (by positivity)
  have he : ∑ j ∈ A.Y, A.ν j * (A.tilt v θ j) ^ h⁻¹ =
      d + A.prob v * (c - d) := by
    calc
      _ = ∑ j ∈ A.Y, (A.ν j * d + A.ν j * link A.G v j * (c - d)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : A.G.Adj v j
        · have hz : A.tilt v θ j = boost (A.mass v) θ := by
            simp only [tilt, centered, link, hj, ↓reduceIte, boost]
            ring
          simp only [hz, c, link, hj, ↓reduceIte]; ring
        simp [tilt, centered, link, hj, d, sub_eq_add_neg]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, g.unit, one_mul, prob]
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hZ : 1 ≤ Z := tilt_ge b.ppos b.upper hθ htθ hh hle
  have hu : d + A.prob v * (c - d) ≤ t * Z := by
    have hc := mul_le_mul_of_nonneg_right (g.tbound b) (sub_nonneg.mpr hcd)
    have h₁ := tilt_le b.ppos g.high (z := θ) hθ htθ hh hle
    have h₂ : A.mass v * c + (1 - A.mass v) * d ≤ Z := h₁
    have h₃ : A.prob v * (c - d) ≤ t * A.mass v * (c - d) := hc
    linarith only [h₃, mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans ht),
      mul_le_mul_of_nonneg_right ht hd]
  have hb : A.cost (A.tilt v θ) ≤ t * Z := by
    unfold cost
    refine le_trans (Real.rpow_le_rpow (sum_nonneg fun j _ ↦ mul_nonneg (g.nonneg j)
      (Real.rpow_nonneg (g.nonnegative b (by linarith) htθ.le j) _))
      (he.trans_le hu) hh.le) ?_
    exact Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le ht hZ) hle
  have ht' : t ≤ exp (0.000001 / H) := by
    unfold t
    rw [add_comm]
    exact add_one_le_exp _
  have hx := hb.trans (mul_le_mul ht' b.partial_bound (zero_le_one.trans hZ) (exp_pos _).le)
  refine (pow_le_pow_left₀ (A.cost_nn g.nonneg (g.nonnegative b (by linarith) htθ.le))
    hx H).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  unfold partialCost
  field_simp
  ring

end Good
end Layer

/-- The order of quantifiers matters. The row power may depend on the
target slopes, but all subsequent estimates are uniform over graph sizes. -/
theorem eventually_ready (hj : 0 < J) (ha : 0 < a) (ha' : a ≤ 1) (hp : 0.16 ≤ p)
    (hp' : p ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ < 1) : ∀ᶠ H : ℕ in atTop, Ready H (1 - (H : ℝ)⁻¹ * J) J a p θ := by
  have hp0 : 0 < p := by linarith
  let L := J * charge p θ + 0.000001
  have he : HasDerivAt (fun e ↦ tilt p θ (1 - e * J) - exp (e * L))
      (J * charge p θ - L) 0 := by
    have hu := tilt_deriv hp0 hθ hθ' J
    have hv := (((hasDerivAt_id' (0 : ℝ)).mul_const L).exp)
    simpa only [zero_mul, exp_zero, one_mul, Pi.sub_def] using hu.sub hv
  have hl := decreases he (by unfold L; linarith)
  have hc : Continuous (fun e : ℝ ↦ exp (e * (15 * (2 * J / a) ^ 2))) := by fun_prop
  have hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), exp (e * (15 * (2 * J / a) ^ 2)) < 1 + 1e-36 :=
    hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * (e * J) < a :=
    (show Continuous (fun e : ℝ ↦ 2 * (e * J)) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using ha))
  have hh : Tendsto (fun H : ℕ ↦ (H : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually hl, hh.eventually hz, hh.eventually hs,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1e36)]
    with H ht hu hv hH
  have hpos : (0 : ℝ) < H := by linarith
  refine ⟨hH, ha, ha', by rw [sub_sub_cancel]; positivity,
    by rw [sub_sub_cancel]; exact hv.le, by rw [sub_sub_cancel]; field_simp, hp, hp', hθ, hθ', ?_, ?_⟩
  · have hid : tilt p θ 1 = 1 := by simpa [tilt] using boost_id hp0 θ
    simp only [zero_mul, sub_zero, hid, exp_zero, sub_self] at ht
    rw [div_eq_inv_mul]
    exact (sub_neg.mp ht).le
  rw [sub_sub_cancel, show (H : ℝ) * (15 * (2 * ((H : ℝ)⁻¹ * J) / a) ^ 2) =
    (H : ℝ)⁻¹ * (15 * (2 * J / a) ^ 2) by field_simp]
  exact hu.le


end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Joint -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {h h' D : ℝ} {H : ℕ} {X Y : Finset ι}
    {A : Layer ι h} {B : Layer ι h'}

namespace Layer

variable (A : Layer ι h)

def onSet (T : Finset ι) : Layer ι h := {A with Y := T}
def weight (w : ι → ℝ) : Layer ι h := {A with ν := w}
def norm (H : ℕ) (w : ι → ℝ) := ((∑ i ∈ A.Y, w i) ^ h) ^ H

theorem norm_nn (H : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ A.norm H w :=
  pow_nonneg (Real.rpow_nonneg (sum_nonneg fun i _ ↦ hw i) _) _

theorem hom (H : ℕ) (i : ι) {α w : ι → ℝ} (hn : ∀ j, 0 ≤ w j)
    (hu : α ∈ simplex A.Y) (he : ∀ j ∈ A.Y, w j = (∑ u ∈ A.Y, w u) * α j) :
    (A.weight w).part H i = (A.weight α).part H i * A.norm H w := by
  have hp := sum_nonneg (s := A.Y) fun j _ ↦ hn j
  have hc : (A.weight w).base i =
      (A.weight α).base i * (∑ u ∈ A.Y, w u) ^ h := by
    simp only [base, raw, weight, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [he j hj, Real.mul_rpow hp (hu.1.1 j)]
    ring
  simp only [part, hc, norm, ← mul_pow, max_mul_of_nonneg _ _ (Real.rpow_nonneg hp h), zero_mul]

theorem empty_part (hh : 0 < H) (hy : A.Y = ∅) (i : ι) : A.part H i = 0 := by
  simp [part, base, raw, hy, zero_pow hh.ne']

theorem base_pos (hh : 0 < H) {i : ι} (hp : 0 < A.part H i) : 0 < A.base i := by
  by_contra! h
  simp [part, max_eq_right h, zero_pow hh.ne'] at hp

end Layer

def value (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') :=
  ∑ i ∈ X, A.part H i * B.part H i

def rows (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (i : ι) :=
  A.part H i * B.part H i / value H X A B

theorem value_swap (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') :
    value H X A B = value H X B A :=
  sum_congr rfl fun _ _ ↦ mul_comm ..

theorem rows_swap (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') :
    rows H X A B = rows H X B A := by
  ext i
  rw [rows, rows, value_swap, mul_comm]

/-- The induction hypothesis at arbitrary nonnegative column weights. -/
def Joint (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (D : ℝ) : Prop :=
  ∀ α β : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) →
    value H X (A.weight α) (B.weight β) ≤ D * A.norm H α * B.norm H β

theorem Joint.swap (hj : Joint H X A B D) : Joint H X B A D := by
  intro α β ha hb
  rw [value_swap, mul_right_comm]
  exact hj β α hb ha

theorem Joint.mono {E : ℝ} (hj : Joint H X A B D) (he : D ≤ E) : Joint H X A B E := by
  intro α β ha hb
  exact (hj α β ha hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (A.norm_nn H ha)) (B.norm_nn H hb))

/-- A maximizing pair with a strictly positive score. -/
structure Winner (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') : Prop where
  power : 0 < H
  left : 0 < h
  right : 0 < h'
  unitA : A.ν ∈ simplex A.Y
  unitB : B.ν ∈ simplex B.Y
  pos : 0 < value H X A B
  max : Joint H X A B (value H X A B)

/-- A failure has nonempty column sets and can be witnessed by a maximum. -/
theorem failed_joint [Fintype ι] (hH : 0 < H) (ha : 0 < h) (hb : 0 < h')
    (hd : 0 ≤ D) (hf : ¬ Joint H X A B D) :
    A.Y.Nonempty ∧ B.Y.Nonempty ∧ ∃ α β, Winner H X (A.weight α) (B.weight β) ∧
      D < value H X (A.weight α) (B.weight β) := by
  have hn : ∀ u v : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      0 ≤ D * A.norm H u * B.norm H v :=
    fun _ _ hu hv ↦ mul_nonneg (mul_nonneg hd (A.norm_nn H hu)) (B.norm_nn H hv)
  have hy : A.Y.Nonempty := by
    by_contra! he
    apply hf
    intro u v hu hv
    refine le_trans (le_of_eq ?_) (hn u v hu hv)
    exact sum_eq_zero fun i _ ↦ by rw [(A.weight u).empty_part hH he, zero_mul]
  have hz : B.Y.Nonempty := by
    by_contra! he
    apply hf
    intro u v hu hv
    refine le_trans (le_of_eq ?_) (hn u v hu hv)
    exact sum_eq_zero fun i _ ↦ by rw [(B.weight v).empty_part hH he, mul_zero]
  have hc : Continuous (fun t : (ι → ℝ) × (ι → ℝ) ↦
      value H X (A.weight t.1) (B.weight t.2)) := by
    simp only [value, Layer.part, Layer.base, Layer.raw, Layer.weight, Pi.one_apply, mul_one]
    fun_prop (disch := first | positivity | exact Or.inr ha.le | exact Or.inr hb.le)
  obtain ⟨⟨α, β⟩, ⟨hα, hβ⟩, ht⟩ := ((simplex_compact A.Y).prod (simplex_compact B.Y)).exists_isMaxOn
    ((simplex_nonempty hy).prod (simplex_nonempty hz)) hc.continuousOn
  have hm : Joint H X A B (value H X (A.weight α) (B.weight β)) := by
    intro u v hu hv
    obtain ⟨f, h₁, e₁⟩ := normalize hy hu
    obtain ⟨g, h₂, e₂⟩ := normalize hz hv
    have he : value H X (A.weight f) (B.weight g) ≤ value H X (A.weight α) (B.weight β) :=
      ht (a := (f,g)) ⟨h₁, h₂⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (A.norm_nn H hu)) (B.norm_nn H hv))
    simp only [value, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [A.hom H i hu h₁ e₁, B.hom H i hv h₂ e₂]
    ring
  have hh : D < value H X (A.weight α) (B.weight β) :=
    lt_of_not_ge fun h ↦ hf (hm.mono h)
  exact ⟨hy, hz, α, β, ⟨hH, ha, hb, hα, hβ, hd.trans_lt hh, hm⟩, hh⟩

namespace Winner

variable (o : Winner H X A B)

include o

theorem swap : Winner H X B A := by
  have he := value_swap H X B A
  exact ⟨o.power, o.right, o.left, o.unitB, o.unitA, he.symm ▸ o.pos, he.symm ▸ o.max.swap⟩

theorem nn (i : ι) : 0 ≤ A.ν i := o.unitA.1.1 i
theorem unit : ∑ i ∈ A.Y, A.ν i = 1 := o.unitA.2
theorem row_nn (i : ι) : 0 ≤ rows H X A B i :=
  div_nonneg (mul_nonneg (A.part_nn ..) (B.part_nn ..)) o.pos.le

theorem row_unit : ∑ i ∈ X, rows H X A B i = 1 := by
  simp only [rows, ← sum_div]
  exact div_self o.pos.ne'

theorem active {i : ι} (hi : 0 < rows H X A B i) : 0 < A.base i := by
  have hh := (lt_div_iff₀ o.pos).mp hi
  rw [zero_mul] at hh
  exact A.base_pos o.power (pos_of_mul_pos_left hh (B.part_nn ..))

end Winner

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Perturb -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {h h' D : ℝ} {H : ℕ} {X Y S T U : Finset ι}
    {A : Layer ι h} {B : Layer ι h'} {f g : ι → ℝ}

namespace Layer

variable (A : Layer ι h)

/-- The new measure whose powered weights are multiplied by `f`. -/
def test (f : ι → ℝ) (i : ι) := A.ν i * f i ^ h⁻¹

def SupportedOn (T : Finset ι) (f : ι → ℝ) :=
  T ⊆ A.Y ∧ ∀ j ∈ A.Y, j ∉ T → f j = 0

theorem all (f : ι → ℝ) : A.SupportedOn A.Y f := ⟨Subset.rfl, fun _ hj h ↦ False.elim (h hj)⟩

theorem restrict (ht : T ⊆ A.Y) : A.SupportedOn T (cut T) :=
  ⟨ht, fun _ _ h ↦ by simp [cut, h]⟩

theorem restrict_nb (v : ι) : A.SupportedOn (nb A.G A.Y v) (A.tilt v 1) := by
  refine ⟨nb_sub, fun j hj h ↦ ?_⟩
  have hn : ¬ A.G.Adj v j := fun ha ↦ h (mem_nb.mpr ⟨hj, ha⟩)
  simp [tilt, centered, link, hn]

theorem test_nn (hn : ∀ i, 0 ≤ A.ν i) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    0 ≤ A.test f i := mul_nonneg (hn i) (Real.rpow_nonneg (hf i) _)

theorem test_norm (hh : 0 < h) (hs : A.SupportedOn T f) :
    (A.onSet T).norm H (A.test f) = A.cost f ^ H := by
  simp only [norm, onSet, cost, test]
  rw [sum_subset hs.1 (fun j hj h ↦ by
    rw [hs.2 j hj h, Real.zero_rpow (inv_pos.mpr hh).ne', mul_zero])]

theorem test_base (hh : 0 < h) (hn : ∀ i, 0 ≤ A.ν i) (hf : ∀ i, 0 ≤ f i)
    (hs : A.SupportedOn T f) (i : ι) :
    ((A.onSet T).weight (A.test f)).base i = A.raw i f := by
  simp only [base, raw, weight, onSet, Pi.one_apply, mul_one, test]
  rw [← sum_subset hs.1 (f := fun j ↦ A.ν j ^ h * (link A.G i j - A.d) * f j)
    (fun j hj h ↦ by rw [hs.2 j hj h, mul_zero])]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.mul_rpow (hn j) (Real.rpow_nonneg (hf j) _),
    Real.rpow_inv_rpow (hf j) hh.ne']
  ring

theorem test_part (hh : 0 < h) (hn : ∀ i, 0 ≤ A.ν i) (hf : ∀ i, 0 ≤ f i)
    (hs : A.SupportedOn T f) {i : ι} (hi : 0 < A.base i) :
    A.part H i * A.gain H i f = ((A.onSet T).weight (A.test f)).part H i := by
  rw [part, part, gain, A.test_base hh hn hf hs, max_eq_left hi.le, ← mul_pow,
    mul_max_of_nonneg _ _ hi.le, mul_zero, ratio, mul_div_cancel₀ _ hi.ne']

theorem part_bound (hd : 0 ≤ A.d) (hh : 0 < h) (hh' : h ≤ 1) (H : ℕ)
    (i : ι) {w : ι → ℝ} (hn : ∀ j, 0 ≤ w j) :
    (A.weight w).part H i ≤ (A.Y.card : ℝ) ^ ((1 - h) * H) * A.norm H w := by
  have hb : (A.weight w).base i ≤ ∑ j ∈ A.Y, w j ^ h := by
    simp only [base, raw, weight, Pi.one_apply, mul_one]
    exact sum_le_sum fun j _ ↦ mul_le_of_le_one_right (Real.rpow_nonneg (hn j) _)
      ((sub_le_self _ hd).trans (link_le ..))
  rw [Real.rpow_mul_natCast (by positivity), norm, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right ..) (max_le (hb.trans (sum_powers _ hn hh hh'))
    (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (sum_nonneg fun j _ ↦ hn j) _))) _

end Layer

theorem singleton_joint (ha : 0 ≤ A.d) (hb : 0 ≤ B.d) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 < h') (hk' : h' ≤ 1) (v : ι) :
    Joint H {v} A B ((A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H)) := by
  intro u w hu hw
  rw [value, sum_singleton]
  refine (mul_le_mul (A.part_bound ha hh hh' H v hu) (B.part_bound hb hk hk' H v hw)
    ((B.weight w).part_nn ..)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (A.norm_nn H hu))).trans_eq ?_
  ring

namespace Winner

variable (o : Winner H X A B)
include o

/-- A smaller score at a child state gives a bound for the product of
the original rows' gains. Inactive rows cost nothing on the left. -/
theorem perturb (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf' : A.SupportedOn T f) (hg' : B.SupportedOn U g)
    (hj : Joint H S (A.onSet T) (B.onSet U) (value H X A B * D)) :
    ∑ i ∈ S, rows H X A B i * (A.gain H i f * B.gain H i g) ≤
      D * A.cost f ^ H * B.cost g ^ H := by
  have hc := hj _ _ (A.test_nn o.nn hf) (B.test_nn o.swap.nn hg)
  rw [A.test_norm o.left hf', B.test_norm o.right hg'] at hc
  apply le_of_mul_le_mul_left _ o.pos
  rw [← mul_assoc, ← mul_assoc, mul_sum]
  refine le_trans ?_ hc
  refine sum_le_sum fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, mul_zero]
    exact mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..)
  have hp' : 0 < rows H X B A i := by rw [rows_swap]; exact hp
  rw [← A.test_part o.left o.nn hf hf' (o.active hp),
    ← B.test_part o.right o.swap.nn hg hg' (o.swap.active hp'), ← mul_assoc,
    rows, mul_div_cancel₀ _ o.pos.ne']
  exact le_of_eq (by ring)

theorem free (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ X, rows H X A B i * (A.gain H i f * B.gain H i g) ≤
      A.cost f ^ H * B.cost g ^ H := by
  have he := o.perturb (D := 1) hf hg (A.all f) (B.all g) (by rw [mul_one]; exact o.max)
  simpa only [one_mul] using he

theorem solo (hf : ∀ i, 0 ≤ f i)
    (hf' : A.SupportedOn T f)
    (hj : Joint H X (A.onSet T) B (value H X A B * D)) :
    ∑ i ∈ X, rows H X A B i * A.gain H i f ≤ D * A.cost f ^ H := by
  have he := o.perturb hf (g := 1) (fun _ ↦ zero_le_one) hf' (B.all 1) hj
  rw [B.cost_one o.swap.unit, one_pow, mul_one] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  rw [rows_swap] at hp
  rw [B.gain_one (o.swap.active hp), mul_one]

theorem maximal : A.Maximal H X (rows H X A B) := by
  refine ⟨o.power, o.left, o.nn, o.unit, o.row_nn, o.row_unit, fun _ _ hp ↦ o.active hp, ?_⟩
  intro f hf
  simpa only [one_mul] using o.solo (D := 1) hf (A.all f) (by rw [mul_one]; exact o.max)

end Winner

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Threshold -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {h h' D δ γ : ℝ} {H : ℕ} {X : Finset ι}
    {A : Layer ι h} {B : Layer ι h'}

/-- Raise the threshold without changing the column weights. -/
def Layer.shift (A : Layer ι h) (δ : ℝ) : Layer ι h := {A with d := A.d + δ}

/-- A uniform bound on the joint score, penalized by both threshold increments. -/
def Sweep (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (D : ℝ) : Prop :=
  ∀ δ γ : ℝ, 0 < δ → 0 < γ → δ ≤ 1 → γ ≤ 1 →
    Joint H X (A.shift δ) (B.shift γ) (D / (δ * γ) ^ H)

/-- Moving just one threshold, keeping its column weights fixed. -/
def Locked (H : ℕ) (X : Finset ι) (A : Layer ι h) (B : Layer ι h') (δ : ℝ) : Prop :=
  ∀ t : ℝ, -0.125 ≤ t → t ≤ 0.125 →
    (1 + t) ^ H * value H X (A.shift (t * δ)) B ≤ value H X A B

theorem Winner.below (o : Winner H X A B) : A.d < 1 := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ X, rows H X A B i) ≠ 0 by
    rw [o.row_unit]; norm_num)
  have he := o.active ((o.row_nn i).lt_of_ne (Ne.symm hi))
  exact (A.mass_gt o.maximal.total he).trans_le (A.mass_le o.nn o.maximal.total i)

/-- The interval of permitted changes is uniform since every threshold
starts at or above 0.16. -/
private theorem locked_of_max (hd : 0.16 ≤ A.d) (hδ : 0 < δ) (hγ : 0 < γ)
    (o : Winner H X (A.shift δ) B)
    (hm : ∀ a ∈ Set.Icc (0 : ℝ) 1, (a * γ) ^ H * value H X (A.shift a) B ≤
      (δ * γ) ^ H * value H X (A.shift δ) B) :
    Locked H X (A.shift δ) B δ := by
  intro t ht ht'
  have hu : A.d + δ < 1 := o.below
  have ha : (1 + t) * δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) hδ.le, by nlinarith⟩
  have he : (A.shift δ).shift (t * δ) = A.shift ((1 + t) * δ) := by
    simp only [Layer.shift, add_mul, one_mul, add_assoc]
  have hc := hm _ ha
  rw [mul_assoc, mul_pow, mul_comm ((1 + t) ^ H), mul_assoc] at hc
  rw [he]
  exact le_of_mul_le_mul_left hc (by positivity)

theorem failed_sweep [Fintype ι] (hH : 0 < H) (ha : 0 < h) (hb : 0 < h')
    (hd : 0 ≤ D) (hp : 0.16 ≤ A.d) (hq : 0.16 ≤ B.d)
    (hf : ¬ Sweep H X A B D) :
    A.Y.Nonempty ∧ B.Y.Nonempty ∧ ∃ (δ γ : ℝ) (α β : ι → ℝ),
      0 < δ ∧ 0 < γ ∧ δ ≤ 1 ∧ γ ≤ 1 ∧
      Winner H X ((A.shift δ).weight α) ((B.shift γ).weight β) ∧
      Locked H X ((A.shift δ).weight α) ((B.shift γ).weight β) δ ∧
      Locked H X ((B.shift γ).weight β) ((A.shift δ).weight α) γ ∧
      D / (δ * γ) ^ H < value H X ((A.shift δ).weight α) ((B.shift γ).weight β) := by
  unfold Sweep at hf
  push Not at hf
  obtain ⟨e, f, he, hf, he', hf', hbad⟩ := hf
  obtain ⟨hy, hz, u, v, w, h₀⟩ := failed_joint hH ha hb (div_nonneg hd (by positivity)) hbad
  let F (t : (ℝ × ℝ) × (ι → ℝ) × (ι → ℝ)) :=
    (t.1.1 * t.1.2) ^ H * value H X ((A.shift t.1.1).weight t.2.1) ((B.shift t.1.2).weight t.2.2)
  have hc : Continuous F := by
    simp only [F, value, Layer.part, Layer.base, Layer.raw, Layer.weight, Layer.shift,
      Pi.one_apply, mul_one]
    fun_prop (disch := first | positivity | exact Or.inr ha.le | exact Or.inr hb.le)
  have ht := (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hs := (ht.prod ht).prod ((simplex_compact A.Y).prod (simplex_compact B.Y))
  obtain ⟨⟨⟨δ, γ⟩, α, β⟩, ⟨⟨⟨hδ, hδ'⟩, hγ, hγ'⟩, hα, hβ⟩, hm⟩ :=
    hs.exists_isMaxOn ⟨((e, f), u, v), ⟨⟨he.le, he'⟩, hf.le, hf'⟩, w.unitA, w.unitB⟩ hc.continuousOn
  have h₁ : D < F ((e, f), u, v) := by
    unfold F
    dsimp
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp h₀
  let U := (A.shift δ).weight α
  let V := (B.shift γ).weight β
  have h₂ : D < (δ * γ) ^ H * value H X U V :=
    h₁.trans_le (hm (a := ((e, f), u, v)) ⟨⟨⟨he.le, he'⟩, hf.le, hf'⟩, w.unitA, w.unitB⟩)
  have hδ₀ : 0 < δ := hδ.lt_of_ne (by
    rintro rfl
    simp [zero_pow hH.ne'] at h₂
    exact hd.not_gt h₂)
  have hγ₀ : 0 < γ := hγ.lt_of_ne (by
    rintro rfl
    simp [zero_pow hH.ne'] at h₂
    exact hd.not_gt h₂)
  have hv : 0 < value H X U V := pos_of_mul_pos_right (hd.trans_lt h₂) (by positivity)
  have o : Winner H X U V := by
    refine ⟨hH, ha, hb, hα, hβ, hv, ?_⟩
    by_contra hb'
    obtain ⟨_, _, u', v', o', hx⟩ := failed_joint hH ha hb hv.le hb'
    apply hx.not_ge
    apply le_of_mul_le_mul_left _ (show 0 < (δ * γ) ^ H by positivity)
    exact hm (a := ((δ, γ), u', v')) ⟨⟨⟨hδ, hδ'⟩, hγ, hγ'⟩, o'.unitA, o'.unitB⟩
  refine ⟨hy, hz, δ, γ, α, β, hδ₀, hγ₀, hδ', hγ', o, ?_, ?_, ?_⟩
  · apply locked_of_max (A := A.weight α) hp hδ₀ hγ₀ o
    intro a ha'
    exact hm (a := ((a, γ), α, β)) ⟨⟨ha', hγ, hγ'⟩, hα, hβ⟩
  · apply locked_of_max (A := B.weight β) hq hγ₀ hδ₀ o.swap
    intro b hb'
    rw [value_swap, value_swap H X ((B.weight β).shift γ) U, mul_comm b δ, mul_comm γ δ]
    exact hm (a := ((δ, b), α, β)) ⟨⟨⟨hδ, hδ'⟩, hb'⟩, hα, hβ⟩
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact h₂


/-- Relative loss of the positive part when the increment is increased
by a unit fraction of its present value. -/
def Layer.sensitivity (A : Layer ι h) (δ : ℝ) (i : ι) := δ * A.total / A.base i

def change (H : ℕ) (t y : ℝ) := max ((1 + t) * (1 - t * y)) 0 ^ H

private lemma change_nn (H : ℕ) (t y : ℝ) : 0 ≤ change H t y :=
  pow_nonneg (le_max_right ..) _

private lemma Layer.change_id (A : Layer ι h) {t : ℝ} (ht : -0.125 ≤ t)
    {i : ι} (hi : 0 < A.base i) :
    A.part H i * change H t (A.sensitivity δ i) =
      (1 + t) ^ H * (A.shift (t * δ)).part H i := by
  have he : (A.shift (t * δ)).base i = A.base i - t * δ * A.total := by
    simp only [base, raw, shift, total, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by simp only [Pi.one_apply]; ring
  have h : 0 ≤ 1 + t := by linarith
  rw [part, part, change, sensitivity, he, max_eq_left hi.le, ← mul_pow, ← mul_pow,
    mul_max_of_nonneg _ _ hi.le, mul_max_of_nonneg _ _ h, mul_zero, mul_zero]
  congr 2
  field_simp

theorem Locked.test (o : Winner H X A B) (hl : Locked H X A B δ)
    {t : ℝ} (ht : -0.125 ≤ t) (ht' : t ≤ 0.125) :
    ∑ i ∈ X, rows H X A B i * change H t (A.sensitivity δ i) ≤ 1 := by
  apply le_of_mul_le_mul_left _ o.pos
  rw [mul_one]
  refine le_trans ?_ (hl t ht ht')
  rw [mul_sum]
  conv_rhs => rw [value, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with he | hi
  · rw [← he, zero_mul, mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..))
  rw [← mul_assoc, rows, mul_div_cancel₀ _ o.pos.ne', mul_right_comm,
    A.change_id ht (o.active hi), mul_assoc]


private theorem change_large {t y : ℝ} (h : 1e36 ≤ (H : ℝ))
    (ht : 1 + 1e-20 ≤ (1 + t) * (1 - t * y)) :
    1e16 ≤ change H t y := by
  calc
    _ ≤ 1 + (H : ℝ) * 1e-20 := by linarith
    _ ≤ (1 + 1e-20) ^ (H : ℝ) :=
      one_add_mul_self_le_rpow_one_add (by norm_num) (by linarith)
    _ ≤ _ := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) (ht.trans (le_max_left ..)) _

/-- A single error controls both the change of column measure and the
relative loss under a threshold shift. -/
def Layer.error (A : Layer ι h) (H : ℕ) (δ : ℝ) (i : ι) :=
  |A.diff H i| + 1e-19 * (change H 1e-10 (A.sensitivity δ i) +
    change H (-1e-10) (A.sensitivity δ i))

theorem Layer.error_nn (A : Layer ι h) (H : ℕ) (δ : ℝ) (i : ι) : 0 ≤ A.error H δ i :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (change_nn ..) (change_nn ..)))

theorem Locked.small (o : Winner H X A B) (hl : Locked H X A B δ)
    (hc : ∑ i ∈ X, rows H X A B i * |A.diff H i| ≤ 4e-18) :
    ∑ i ∈ X, rows H X A B i * |A.error H δ i| ≤ 5e-18 := by
  have hp := hl.test o (t := 1e-10) (by norm_num) (by norm_num)
  have hn := hl.test o (t := -1e-10) (by norm_num) (by norm_num)
  simp only [abs_of_nonneg (A.error_nn H δ _)]
  simp only [Layer.error, mul_add,
    mul_left_comm (rows H X A B _) (1e-19 : ℝ), sum_add_distrib, ← mul_sum]
  linarith only [hc, hp, hn]

/-- Row factor at unit sensitivity. -/
def Layer.reference (A : Layer ι h) (δ : ℝ) := 1 + A.d / δ

theorem Layer.reference_pos (hd : 0 ≤ A.d) (hδ : 0 < δ) : 0 < A.reference δ := by
  unfold reference
  positivity

theorem Layer.regular (A : Layer ι h) (h : 1e36 ≤ (H : ℝ))
    (ht : 0 < A.total) (hd : 0 ≤ A.d) (hδ : 0 < δ) {i : ι}
    (hi : 0 < A.base i) (he : |A.error H δ i| ≤ 0.000001) :
    |A.diff H i| ≤ 0.000001 ∧ |A.factor i - A.reference δ| ≤ 1e-9 * A.reference δ := by
  let y := A.sensitivity δ i
  have hp := change_nn H 1e-10 y
  have hn := change_nn H (-1e-10) y
  have hz : |A.diff H i| + 1e-19 * (change H 1e-10 y + change H (-1e-10) y) ≤ 0.000001 :=
    (le_abs_self _).trans he
  refine ⟨by linarith only [hz, hp, hn], ?_⟩
  have hc : |y - 1| ≤ 1e-9 := by
    rw [abs_le]
    constructor
    · by_contra! h'
      have hl := change_large (y := y) (t := 1e-10) h (by linarith)
      linarith only [hl, hn, hz, abs_nonneg (A.diff H i)]
    by_contra! h'
    have hl := change_large (y := y) (t := -1e-10) h (by linarith)
    linarith only [hl, hp, hz, abs_nonneg (A.diff H i)]
  have heq : A.factor i - A.reference δ = (y - 1) * (A.d / δ) := by
    unfold factor reference y sensitivity
    field_simp
    linarith only [congrArg (fun z ↦ z * δ) (A.base_eq ht i)]
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hd hδ.le)]
  exact mul_le_mul hc (le_add_of_nonneg_left zero_le_one) (by positivity) (by norm_num)


end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.TwinMoves -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


/-- Bounds for the costs of both clique moves together and the auxiliary tests. -/
structure Prices (ω : Plan) (L p q J K u v : ℝ) : Prop where
  valid : Admissible ω L
  moves : exp (-u + full p J + partialCost q K ω.blue) +
    ω.weight * exp (-v + full q K + partialCost p J ω.red) ≤ L
  first : exp (full p J + (K * log 1.19 + 0.000001)) ≤ 100000
  second : exp ((J * log 1.19 + 0.000001) + full q K) ≤ 100000
  last : exp ((J + K) * log 1.19 + 0.000002) ≤ 100000

variable {ι : Type} {θ φ L h h' D J K a b u z p q δ γ : ℝ} {H : ℕ} {X S T U : Finset ι}
    {A : Layer ι h} {B : Layer ι h'} {v : ι}

namespace Winner

variable (o : Winner H X A B)
include o

theorem measure (i : ι) (hi : 0 < rows H X A B i) (hd : 0 ≤ A.d) : 0 < A.mass i :=
  hd.trans_lt (A.mass_gt o.maximal.total (o.active hi))

/-- The responses at an arbitrary pair of nonnegative tilts. -/
theorem test {x y : ℝ} (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v)
    (hx : -0.19 ≤ x) (hx' : x ≤ 1) (hy : -0.19 ≤ y) (hy' : y ≤ 1)
    (hf : A.SupportedOn T (A.tilt v x)) (hg : B.SupportedOn U (B.tilt v y))
    (hj : Joint H S (A.onSet T) (B.onSet U) (value H X A B * D)) :
    ∑ i ∈ S, rows H X A B i * both H (x * A.corr H v i) (y * B.corr H v i) ≤
      D * A.cost (A.tilt v x) ^ H * B.cost (B.tilt v y) ^ H := by
  refine le_trans (le_of_eq ?_) (o.perturb (ga.nonnegative ha hx hx') (gb.nonnegative hb hy hy')
    hf hg hj)
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hi
  · simp [← hz]
  have hi' : 0 < rows H X B A i := by rw [rows_swap]; exact hi
  rw [A.gain_tilt o.maximal.total ha.pos (ga.mpos ha) (o.measure i hi (ha.ppos.le.trans ga.base)) (o.active hi),
    B.gain_tilt o.swap.maximal.total hb.pos (gb.mpos hb)
      (o.swap.measure i hi' (hb.ppos.le.trans gb.base)) (o.swap.active hi')]
  rfl

theorem unrestricted {x y r s : ℝ} (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v)
    (hx : -0.19 ≤ x) (hx' : x ≤ 1) (hy : -0.19 ≤ y) (hy' : y ≤ 1)
    (hr : A.cost (A.tilt v x) ^ H ≤ exp r) (hs : B.cost (B.tilt v y) ^ H ≤ exp s)
    (hS : S ⊆ X) :
    ∑ i ∈ S, rows H X A B i * both H (x * A.corr H v i) (y * B.corr H v i) ≤
      exp (r + s) := by
  have hc := o.test (S := X) (D := 1) ha hb ga gb hx hx' hy hy' (A.all _) (B.all _)
    (by rw [mul_one]; exact o.max)
  rw [one_mul] at hc
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (both_nn ..)) hS) (hc.trans ?_)
  rw [exp_add]
  exact mul_le_mul hr hs (pow_nonneg (B.cost_nn o.swap.nn (gb.nonnegative hb hy hy')) _) (exp_pos _).le

theorem main_test (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v) (hd : 0 ≤ D)
    (ht : A.SupportedOn T (A.tilt v 1))
    (hj : Joint H S (A.onSet T) B (value H X A B * (D * exp (-u)))) :
    ∑ i ∈ S, rows H X A B i * both H (A.corr H v i) (θ * B.corr H v i) ≤
      D * exp (-u + full p J + partialCost q K θ) := by
  have he := o.test ha hb ga gb (by norm_num) le_rfl (by linarith [hb.positive]) hb.lt_one.le
    ht (B.all (B.tilt v θ)) hj
  simp only [one_mul] at he
  refine he.trans ?_
  rw [exp_add, exp_add, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ga.cost_full ha) (mul_nonneg hd (exp_pos _).le))
    (gb.cost_partial hb)
    (pow_nonneg (B.cost_nn o.swap.nn (gb.nonnegative hb (by linarith [hb.positive]) hb.lt_one.le)) _)
    (by positivity)

theorem move (ha : Ready H h J a p φ) (hb : Ready H h' K b q θ)
    (ga : A.Good H p v) (gb : B.Good H q v) (hS : S ⊆ X)
    (hj : Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u))) :
    ∑ i ∈ nb A.G S v, rows H X A B i * both H (A.corr H v i) (θ * B.corr H v i) ≤
      exp (-u + full p J + partialCost q K θ) := by
  have he := o.main_test (S := nb A.G X v) (D := 1) (u := u) ha hb ga gb zero_le_one (A.restrict_nb v)
    (by rw [one_mul]; exact hj)
  rw [one_mul] at he
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (both_nn ..)) ?_) he
  intro i hi
  exact mem_nb.mpr ⟨hS (mem_nb.mp hi).1, (mem_nb.mp hi).2⟩

theorem defeats {ω : Plan} (ha : Ready H h J a p ω.red) (hb : Ready H h' K b q ω.blue)
    (hpa : p ≤ A.d) (hqb : q ≤ B.d) (hδ : 0 < δ) (hγ : 0 < γ)
    (la : Locked H X A B δ) (lb : Locked H X B A γ)
    (hp : Prices ω L p q J K u z) (hg : B.G = A.Gᶜ)
    (sa : Spread A.ν A.Y a) (sb : Spread B.ν B.Y b)
    (hatom : (A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H) ≤
      value H X A B * (0.00001 * exp (-z)))
    (ra : ∀ v ∈ X, Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u)))
    (rb : ∀ v ∈ X, Joint H (nb B.G X v) (B.onSet (nb B.G B.Y v)) A (value H X A B * exp (-z))) :
    False := by
  have hh : 2 ≤ (H : ℝ) := by linarith [ha.large]
  have hd := ha.ppos.le.trans hpa
  have he := hb.ppos.le.trans hqb
  have h₁ := la.small o (o.maximal.center hd hh (ha.corrected sa o.nn o.unit))
  have h₂ := lb.small o.swap (o.swap.maximal.center he hh (hb.corrected sb o.swap.nn o.swap.unit))
  rw [rows_swap H X B A] at h₂
  obtain ⟨S, hS, hm, hs⟩ := good_subset o.row_nn o.row_unit h₁ h₂
  have hvb (i : ι) (hi : i ∈ S) : 0 < rows H X B A i := by
    rw [rows_swap]; exact (hs i hi).1
  have hr (i : ι) (hi : i ∈ S) :=
    A.regular ha.large o.maximal.total hd hδ (o.active (hs i hi).1) (hs i hi).2.1
  have ht (i : ι) (hi : i ∈ S) :=
    B.regular hb.large o.swap.maximal.total he hγ (o.swap.active (hvb i hi)) (hs i hi).2.2
  refine tests_impossible (G := A.G) hp.valid ha.large (A.kernel o.nn H S) (B.kernel o.swap.nn H S)
    o.row_nn (fun i hi ↦ (hs i hi).1) hm (Layer.reference_pos hd hδ) (Layer.reference_pos he hγ)
    (fun i hi ↦ (hr i hi).2) (fun i hi ↦ (ht i hi).2) ?_
  intro v hv
  have ga : A.Good H p v :=
    ⟨o.nn, o.unit, hpa.trans (A.mass_gt o.maximal.total (o.active (hs v hv).1)).le, hpa, (hr v hv).1⟩
  have gb : B.Good H q v :=
    ⟨o.swap.nn, o.swap.unit, hqb.trans (B.mass_gt o.swap.maximal.total (o.swap.active (hvb v hv))).le,
      hqb, (ht v hv).1⟩
  have hw := hp.valid.bounds.2.2.2.2.1
  change Tests ω L A.G H S (rows H X A B) v (A.corr H v) (B.corr H v)
  constructor
  · have hred := o.move ha hb ga gb hS (ra v (hS hv))
    have hblue := o.swap.move hb ha gb ga hS (u := z)
      (by rw [value_swap H X B A]; exact rb v (hS hv))
    rw [rows_swap H X B A, hg] at hblue
    exact (add_le_add hred (mul_le_mul_of_nonneg_left hblue hw)).trans hp.moves
  · have hj := (singleton_joint (H := H) hd he
      ha.hpos ha.hlt.le hb.hpos hb.hlt.le v).mono hatom
    have hu := o.swap.main_test (S := {v}) (D := 0.00001) (u := z) hb ha gb ga
      (by norm_num) (B.all _) (by rw [value_swap H X B A]; exact hj.swap)
    rw [sum_singleton, rows_swap H X B A] at hu
    refine (mul_le_mul_of_nonneg_left hu hw).trans ?_
    rw [mul_left_comm]
    refine mul_le_of_le_one_right (by norm_num) ?_
    linarith only [hp.moves, hp.valid.bounds.2.2.2.2.2,
      exp_pos (-u + full p J + partialCost q K ω.blue)]
  · have he := o.unrestricted ha hb ga gb (by norm_num) le_rfl le_rfl (by norm_num)
      (ga.cost_full ha) (gb.cost_negative hb) hS
    simp only [one_mul] at he
    exact he.trans hp.first
  · have he := o.unrestricted ha hb ga gb le_rfl (by norm_num) (by norm_num) le_rfl
      (ga.cost_negative ha) (gb.cost_full hb) hS
    simp only [one_mul] at he
    exact he.trans hp.second
  · have he := o.unrestricted ha hb ga gb le_rfl (by norm_num) le_rfl (by norm_num)
      (ga.cost_negative ha) (gb.cost_negative hb) hS
    refine he.trans (le_trans (le_of_eq ?_) hp.last)
    congr 1
    ring

end Winner

/-- Deleting a proper subset of the columns is an induction step. -/
theorem Winner.spread (o : Winner H X A B) (ha : Ready H h J a p θ)
    {η : ℝ} (he : 2 * a * J = η)
    (cut : ∀ T ⊂ A.Y, Joint H X (A.onSet T) B
      (value H X A B * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η))) : Spread A.ν A.Y a := by
  refine o.maximal.spread ha.hlt (η := η)
    (by rw [mul_assoc, ha.match_pow, he]) ?_
  intro T ht
  have hc : Joint H X (A.onSet T) B (value H X A B * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η)) := by
    rcases eq_or_ssubset_of_subset ht with h | h
    · subst T
      have hy : 0 < (A.Y.card : ℝ) := by
        obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
          rw [o.unit]; norm_num)
        exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
      rw [div_self (Real.rpow_pos_of_pos hy η).ne', mul_one]
      exact o.max
    exact cut T h
  have hy : 0 < (A.Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
      rw [o.unit]; norm_num)
    exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
  have hc' := o.solo (Layer.cut_nn T) (A.restrict ht) hc
  refine (mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg (by positivity) η)).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy η).ne']


end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Descent -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {G : SimpleGraph ι} {X Y Z T U : Finset ι}
    {k m l n : ℕ} {u z L η ξ p q J K a b h h' : ℝ} {H : ℕ}

section
variable [DecidableEq ι]

/-- Two partially constructed cliques. The two sets of columns have
different targets in the colour opposite to their respective clique. -/
structure Arena (G : SimpleGraph ι) (X Y Z : Finset ι) (k m l n : ℕ) : Prop where
  red : Avoid G (X ∪ Y) k
  blue : Avoid Gᶜ (X ∪ Z) m
  onY : Avoid Gᶜ Y l
  onZ : Avoid G Z n

theorem Arena.shrink (g : Arena G X Y Z k m l n) (ht : T ⊆ Y) (hu : U ⊆ Z) :
    Arena G X T U k m l n :=
  ⟨g.red.mono (union_subset_union Subset.rfl ht), g.blue.mono (union_subset_union Subset.rfl hu),
    g.onY.mono ht, g.onZ.mono hu⟩

theorem Arena.left (g : Arena G X Y Z (k + 1) m l n) {v : ι} (hv : v ∈ X) :
    Arena G (nb G X v) (nb G Y v) Z k m l n := by
  refine ⟨?_, g.blue.mono (union_subset_union nb_sub Subset.rfl), g.onY.mono nb_sub, g.onZ⟩
  rw [← nb_union]
  exact g.red.step (mem_union_left _ hv)

theorem Arena.right (g : Arena G X Y Z k (m + 1) l n) {v : ι} (hv : v ∈ X) :
    Arena G (nb Gᶜ X v) Y (nb Gᶜ Z v) k m l n := by
  refine ⟨g.red.mono (union_subset_union nb_sub Subset.rfl), ?_, g.onY, g.onZ.mono nb_sub⟩
  rw [← nb_union]
  exact g.blue.step (mem_union_left _ hv)

end

/-- The only size losses are on the two column sets. -/
def cap (u z L η ξ : ℝ) (k m : ℕ) (Y Z : Finset ι) :=
  exp (u * k + z * m + L) * (Y.card : ℝ) ^ η * (Z.card : ℝ) ^ ξ

theorem cap_nn (u z L η ξ : ℝ) (k m : ℕ) (Y Z : Finset ι) : 0 ≤ cap u z L η ξ k m Y Z := by
  unfold cap
  positivity

private lemma cap_left (hη : 0 < η) (ht : T ⊆ Y) :
    cap u z L η ξ k m T Z ≤ cap u z L η ξ (k + 1) m Y Z * exp (-u) := by
  unfold cap
  rw [mul_right_comm _ ((Z.card : ℝ) ^ _) _, mul_right_comm _ ((Y.card : ℝ) ^ _) (exp _), ← exp_add,
    show u * ↑(k + 1) + z * m + L + -u = u * k + z * m + L by push_cast; ring]
  gcongr

private lemma cap_right (hξ : 0 < ξ) (hu : U ⊆ Z) :
    cap u z L η ξ k m Y U ≤ cap u z L η ξ k (m + 1) Y Z * exp (-z) := by
  unfold cap
  rw [mul_right_comm _ ((Z.card : ℝ) ^ _) _, mul_right_comm _ ((Y.card : ℝ) ^ _) (exp _), ← exp_add,
    show u * k + z * ↑(m + 1) + L + -z = u * k + z * m + L by push_cast; ring]
  gcongr

private lemma cap_first (hy : Y.Nonempty) (T : Finset ι) :
    cap u z L η ξ k m T Z =
      cap u z L η ξ k m Y Z * ((T.card : ℝ) ^ η / (Y.card : ℝ) ^ η) := by
  have hh : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hy
  have hp := Real.rpow_pos_of_pos hh η
  unfold cap
  field_simp

private lemma cap_second (hz : Z.Nonempty) (U : Finset ι) :
    cap u z L η ξ k m Y U =
      cap u z L η ξ k m Y Z * ((U.card : ℝ) ^ ξ / (Z.card : ℝ) ^ ξ) := by
  have hh : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr hz
  have hp := Real.rpow_pos_of_pos hh ξ
  unfold cap
  field_simp

/-- Zero is a placeholder for the weights quantified over in `Joint`. -/
def side (G : SimpleGraph ι) (p h : ℝ) (Y : Finset ι) : Layer ι h := ⟨G, p, Y, 0⟩

/-- A position must have positive orders and stay admissible under deletion
of columns and under either clique move. -/
structure Stable (G : SimpleGraph ι) (D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop) : Prop where
  pos : ∀ {X Y Z k m}, D X Y Z k m → 0 < k ∧ 0 < m
  shrink : ∀ {X Y Z k m T U}, D X Y Z k m → T ⊆ Y → U ⊆ Z → D X T U k m
  left : ∀ {X Y Z k m v}, D X Y Z (k + 1) m → v ∈ X → D (nb G X v) (nb G Y v) Z k m
  right : ∀ {X Y Z k m v}, D X Y Z k (m + 1) → v ∈ X → D (nb Gᶜ X v) Y (nb Gᶜ Z v) k m

theorem arena_stable [DecidableEq ι] (G : SimpleGraph ι) (l n : ℕ) :
    Stable G (fun X Y Z k m ↦ Arena G X Y Z k m l n) where
  pos g := ⟨g.red.pos, g.blue.pos⟩
  shrink := Arena.shrink
  left g h := g.left h
  right g h := g.right h

/-- All terminal and combinatorial information is supplied by the state
predicate. No lower bound on column sizes is required along the descent. -/
theorem descent {ω : Plan} {L₀ : ℝ} [Fintype ι] [DecidableEq ι] (ha : Ready H h J a p ω.red) (hb : Ready H h' K b q ω.blue)
    (hp : Prices ω L₀ p q J K u z) (he : 2 * a * J = η) (hf : 2 * b * K = ξ)
    (hη : 0 < η) (hξ : 0 < ξ)
    {D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop} (d : Stable G D)
    (terminal : ∀ (X Y Z : Finset ι) (k m : ℕ), D X Y Z k m →
      (Y.card : ℝ) ^ J * (Z.card : ℝ) ^ K ≤ cap u z L η ξ k m Y Z * (0.00001 * exp (-z)))
    (g : D X Y Z k m) :
    Sweep H X (side G p h Y) (side Gᶜ q h' Z) (cap u z L η ξ k m Y Z) := by
  generalize heq : k + m + Y.card + Z.card = N
  induction N using Nat.strong_induction_on generalizing k m X Y Z with
  | h N ih =>
    by_contra ht
    have hh : 0 < H := by exact_mod_cast ha.pos
    obtain ⟨hy, hz, δ, γ, α, β, hδ, hγ, hδ', hγ', o, la, lb, hfail⟩ :=
      failed_sweep hh ha.hpos hb.hpos (cap_nn ..) ha.lower hb.lower ht
    change Y.Nonempty at hy
    change Z.Nonempty at hz
    let A := ((side G p h Y).shift δ).weight α
    let B := ((side Gᶜ q h' Z).shift γ).weight β
    change Winner H X A B at o
    let W := (δ * γ) ^ H
    have hw : 0 < W := by unfold W; positivity
    have hw' : W ≤ 1 := pow_le_one₀ (by positivity)
      ((mul_le_mul_of_nonneg_right hδ' hγ.le).trans (by simpa using hγ'))
    change cap u z L η ξ k m Y Z / W < value H X A B at hfail
    have hfail' : cap u z L η ξ k m Y Z / W < value H X B A :=
      hfail.trans_eq (value_swap H X A B)
    have h₁ : Spread A.ν A.Y a := by
      apply o.spread ha he
      intro T hT
      change T ⊂ Y at hT
      have hcard := card_lt_card hT
      have hsmall := ih (k + m + T.card + Z.card) (by omega)
        (d.shrink g hT.1 Subset.rfl) rfl δ γ hδ hγ hδ' hγ'
      refine hsmall.mono ?_
      rw [cap_first hy, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail.le (by positivity)
    have h₂ : Spread B.ν B.Y b := by
      apply o.swap.spread hb hf
      intro U hU
      change U ⊂ Z at hU
      have hcard := card_lt_card hU
      have hsmall := ih (k + m + Y.card + U.card) (by omega)
        (d.shrink g Subset.rfl hU.1) rfl δ γ hδ hγ hδ' hγ'
      refine hsmall.swap.mono ?_
      rw [cap_second hz, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail'.le (by positivity)
    refine o.defeats ha hb (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_right hγ.le)
      hδ hγ la lb hp rfl h₁ h₂ ?_ ?_ ?_
    · rw [ha.match_pow, hb.match_pow]
      have hm := (le_div_self (cap_nn u z L η ξ k m Y Z) hw hw').trans hfail.le
      exact (terminal X Y Z k m g).trans (mul_le_mul_of_nonneg_right hm (by positivity))
    · intro v hv
      cases k with
      | zero => exact (Nat.not_lt_zero _ (d.pos g).1).elim
      | succ k =>
        have hc := card_le_card (nb_sub (G := G) (X := Y) (v := v))
        have hsmall := ih (k + m + (nb G Y v).card + Z.card) (by omega) (d.left g hv) rfl
        refine (hsmall δ γ hδ hγ hδ' hγ').mono ?_
        refine (div_le_div_of_nonneg_right (cap_left hη nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le
    · intro v hv
      cases m with
      | zero => exact (Nat.not_lt_zero _ (d.pos g).2).elim
      | succ m =>
        have hc := card_le_card (nb_sub (G := Gᶜ) (X := Z) (v := v))
        have hsmall := ih (k + m + Y.card + (nb Gᶜ Z v).card) (by omega) (d.right g hv) rfl
        refine (hsmall δ γ hδ hγ hδ' hγ').swap.mono ?_
        refine (div_le_div_of_nonneg_right (cap_right hξ nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos _).le

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Bands -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {Γ : Set (ℝ × ℝ)} {p q r t U V : ℝ} {ι : Type} {G : SimpleGraph ι}
    {X S : Finset ι} {k m : ℕ}

/-- A degree condition on a subset of the vertices of `S`. -/
def Degrees (G : SimpleGraph ι) (X S : Finset ι) (p : ℝ) : Prop :=
  ∀ i ∈ X, p * S.card ≤ ((nb G S i).card : ℝ)

theorem Degrees.mono (h : Degrees G X S p) {T : Finset ι} (ht : T ⊆ X) :
    Degrees G T S p := fun i hi ↦ h i (ht hi)

/-- A fixed saving `L` in the common additive constant when a positive fraction
of the vertices fall in a given degree range. -/
def Band (Γ : Set (ℝ × ℝ)) (p q U V : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∀ᶠ C : ℝ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Fits Γ G C →
    ∀ (X S : Finset (Fin n)) (k m : ℕ), Avoid G S k → Avoid Gᶜ S m → X ⊆ S →
      ε * S.card ≤ X.card → Degrees G X S p → Degrees Gᶜ X S q →
        (S.card : ℝ) ≤ exp (U * k + V * m + (C - L))

/-- An estimate on a degree interval can be mixed with any global line.
The saving can be arbitrarily large, so any positive share suffices. -/
theorem Band.mix {a b θ u v : ℝ} (hd : Band Γ p q u v) (hs : Supported Γ a b)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (ha : θ * u + (1 - θ) * a ≤ U)
    (hb : θ * v + (1 - θ) * b ≤ V) : Band Γ p q U V := by
  intro ε he L
  filter_upwards [hd ε he (L / θ)] with C hC
  intro n G hf X S k m hk hm hx hX h hp
  rw [← add_sub_assoc]
  have hc := hC G hf X S k m hk hm hx hX h hp
  rw [← add_sub_assoc] at hc
  exact mix_exp (t := 0) hθ.le hθ' ha hb hc
    (by simpa using hs C G hf S k m hk hm) (by simp [mul_div_cancel₀ _ hθ.ne'])

theorem degree_pair (G : SimpleGraph ι) {i : ι} (hi : i ∈ S) :
    ((nb G S i).card : ℝ) + (nb Gᶜ S i).card + 1 = S.card := by
  simpa using sum_nb G hi (fun _ ↦ (1 : ℝ))

private theorem split_degrees {ε : ℝ} (hs : X ⊆ S) (hx : ε * S.card ≤ X.card)
    (hN : 1 ≤ (1 - r - t) * (S.card : ℝ)) :
    (∃ T ⊆ X, ε / 2 * S.card ≤ T.card ∧ Degrees G T S r) ∨
    (∃ T ⊆ X, ε / 2 * S.card ≤ T.card ∧ Degrees Gᶜ T S t) := by
  classical
  let T := X.filter fun i ↦ r * S.card ≤ ((nb G S i).card : ℝ)
  have ht : T ⊆ X := filter_subset _ _
  rcases le_total (ε / 2 * S.card) T.card with h | h
  · exact Or.inl ⟨T, ht, h, fun i hi ↦ (mem_filter.mp hi).2⟩
  right
  refine ⟨X \ T, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht)]
    linarith
  intro i hi
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
  have ha : ((nb G S i).card : ℝ) < r * S.card :=
    lt_of_not_ge fun ha ↦ hn (mem_filter.mpr ⟨hi, ha⟩)
  linarith only [hN, ha, degree_pair G (hs hi)]

/-- Divide at an intermediate red degree. The strict overlap absorbs the diagonal. -/
theorem Band.join (ha : Band Γ r q U V) (hb : Band Γ p t U V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hrt : r + t < 1) : Band Γ p q U V := by
  intro ε he L
  have he' : 0 < ε / 2 := by positivity
  filter_upwards [ha _ he' L, hb _ he' L, eventually_ge_atTop (1 / (1 - r - t) + L)] with C h₁ h₂ hC
  intro n G hf X S k m hk hm hs hx hp hq
  rcases le_total (S.card : ℝ) (1 / (1 - r - t)) with h | h
  · refine (h.trans (le_sub_iff_add_le.mpr hC)).trans ?_
    have hn : 0 ≤ U * k + V * m := by positivity
    linarith only [hn, add_one_le_exp (U * k + V * m + (C - L))]
  have hn := (div_le_iff₀ (by linarith : 0 < 1 - r - t)).mp h
  rw [mul_comm] at hn
  rcases split_degrees (G := G) hs hx hn with ⟨T, ht, hc, hr⟩ | ⟨T, ht, hc, ht'⟩
  · exact h₁ G hf T S k m hk hm (ht.trans hs) hc hr (hq.mono ht)
  · exact h₂ G hf T S k m hk hm (ht.trans hs) hc (hp.mono ht) ht'


private theorem force_degree {C : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ht : exp (-V) < 1 - p) (hC : 1 / (1 - p - exp (-V)) ≤ C)
    (hN : exp (U * k + V * m + C) < (S.card : ℝ))
    (hstep : ∀ i ∈ S, ((nb Gᶜ S i).card : ℝ) ≤ exp (U * k + V * m + C - V)) :
    Degrees G S S p := by
  have hn : C < (S.card : ℝ) := by
    have hh := add_one_le_exp (U * k + V * m + C)
    have h : 0 ≤ U * k + V * m := by positivity
    linarith
  have hm := (div_le_iff₀ (sub_pos.mpr ht)).mp (hC.trans hn.le)
  intro i hi
  have hl := hstep i hi
  rw [sub_eq_add_neg, exp_add] at hl
  linarith only [hm, hl, mul_le_mul_of_nonneg_right hN.le (exp_pos (-V)).le, degree_pair G hi]

/-- Outside the middle range one neighbourhood step suffices. -/
theorem Band.improves (h : Band Γ p q U V) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hr : exp (-U) < 1 - q) (ht : exp (-V) < 1 - p) :
    Improves Γ U V := by
  filter_upwards with L
  filter_upwards [h 1 one_pos L, eventually_ge_atTop (1 / (1 - p - exp (-V)) + L),
    eventually_ge_atTop (1 / (1 - q - exp (-U)) + L)] with C hC hp hq
  intro n G hf S k m hk hm
  generalize he : k + m = N
  induction N using Nat.strong_induction_on generalizing k m S with
  | h N ih =>
    by_contra! hn
    have ha : Degrees G S S p := by
      refine force_degree hu hv ht (le_sub_iff_add_le.mpr hp) hn ?_
      intro i hi
      cases m with
      | zero => exact (Nat.not_lt_zero _ hm.pos).elim
      | succ m =>
        rw [show U * k + V * ↑(m + 1) + (C - L) - V = U * k + V * m + (C - L) by push_cast; ring]
        exact ih (k + m) (by omega) _ _ _ (hk.mono nb_sub) (hm.step hi) rfl
    have hb : Degrees Gᶜ S S q := by
      rw [add_comm (U * k)] at hn
      refine force_degree hv hu hr (le_sub_iff_add_le.mpr hq) hn ?_
      intro i hi
      cases k with
      | zero => exact (Nat.not_lt_zero _ hk.pos).elim
      | succ k =>
        rw [compl_compl, show V * m + U * ↑(k + 1) + (C - L) - U = U * k + V * m + (C - L) by push_cast; ring]
        exact ih (k + m) (by omega) _ _ _ (hk.step hi) (hm.mono nb_sub) rfl
    exact (hC G hf S S k m hk hm Subset.rfl (by simp) ha hb).not_gt hn

/-- A diagonal line of a closed family yields the desired bound after rounding. -/
theorem finish (h : ClosedFamily Γ) (hs : Supported Γ U U) (hu : 0 ≤ U)
    {B : ℝ} (hB : 0 < B) (hr : U + U < log B) : EventualUpper B := by
  obtain ⟨C, hC, hfit⟩ := ((eventually_ge_atTop (0 : ℝ)).and h.uniform).exists
  have hgap := sub_pos.mpr hr
  obtain ⟨K, hK⟩ := exists_nat_gt ((C + log 2) / (log B - (U + U)))
  refine ⟨K, ?_⟩
  intro k n hk hn G
  by_contra! he
  have h₁ : Avoid G univ k := fun S _ ↦ (he S).1
  have h₂ : Avoid Gᶜ univ k := fun S _ ↦ (he S).2
  have ht' : (n : ℝ) ≤ exp (U * k + U * k + C) := by simpa using hs C G (hfit G) _ _ _ h₁ h₂
  have hu' : 1 ≤ exp (U * k + U * k + C) := Real.one_le_exp_iff.mpr (by positivity)
  have hk' : (C + log 2) / (log B - (U + U)) < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
  have hpow : 2 * exp (U * k + U * k + C) ≤ B ^ k := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hB, exp_le_exp]
    linarith only [(div_lt_iff₀ hgap).mp hk']
  linarith


end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.TwinProjection -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ι : Type} {Γ : Set (ℝ × ℝ)} {X S : Finset ι} {G : SimpleGraph ι}
    {p q r t U V h h' J K τ σ η ξ u z c d C ε : ℝ} {H k m : ℕ}

private theorem lower {i : ι} (hi : i ∈ X) (hd : Degrees G X S r) (hr : p < r)
    (h : ℝ) (H : ℕ) :
    ((r - p) * S.card) ^ H ≤ ((side G p h S).weight 1).part H i := by
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le) (by positivity))
  apply le_max_of_le_left
  simp only [Layer.base, Layer.raw, Layer.weight, side, Pi.one_apply, Real.one_rpow, one_mul, mul_one,
    sum_sub_distrib, sum_link, sum_const, nsmul_eq_mul]
  linarith only [hd i hi]

private theorem band_lower {Y Z : Finset ι} {M : ℝ} (hx : ε * M ≤ X.card)
    (hd : Degrees G X Y r) (hd' : Degrees Gᶜ X Z t) (hr : p < r) (ht : q < t)
    {D : ℝ} (hj : Joint H X (side G p h Y) (side Gᶜ q h' Z) D) :
    ε * M * (((r - p) * Y.card) ^ H * ((t - q) * Z.card) ^ H) ≤
      D * ((Y.card : ℝ) ^ h) ^ H * ((Z.card : ℝ) ^ h') ^ H := by
  have ha := hj 1 1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  have heq : ∀ a b : ℝ, ∀ F : SimpleGraph ι, ∀ S : Finset ι,
      (side F a b S).norm H 1 = ((S.card : ℝ) ^ b) ^ H := by
    intro a b F S
    simp [Layer.norm, side]
  rw [heq, heq] at ha
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr ht
  refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) (le_trans ?_ ha)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul (lower hi hd hr h H) (lower hi hd' ht h' H) (by positivity) (Layer.part_nn ..)

private theorem projected {M Y Z L : ℝ} (hM : 0 < M) (hY : 0 < Y) (hZ : 0 < Z)
    (he : 0 < ε) (hr : p < r) (ht : q < t)
    (ha : (1 - h) * H = τ + η) (hb : (1 - h') * H = σ + ξ)
    (h₀ : ε * M * (((r - p) * Y) ^ H * ((t - q) * Z) ^ H) ≤
      exp L * Y ^ η * Z ^ ξ * (Y ^ h) ^ H * (Z ^ h') ^ H) :
    log M + τ * log Y + σ * log Z ≤ L - log ε - (H : ℝ) * (log (r - p) + log (t - q)) := by
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr ht
  have hlog := log_le_log (by positivity) h₀
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_pow, log_pow] at hlog
  simp only [Real.log_rpow hY, Real.log_rpow hZ] at hlog
  linarith only [hlog, congrArg (fun x ↦ x * log Y) ha, congrArg (fun x ↦ x * log Z) hb]

/-- Terminal bounds for all reachable column sets. The offsets may depend on
the starting position, but stay fixed throughout the descent. -/
def Terminal (D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop) (a c b d : ℝ) : Prop :=
  ∀ X Y Z k m, D X Y Z k m →
    (Y.card : ℝ) ≤ exp (a * k + c) ∧ (Z.card : ℝ) ≤ exp (b * m + d)

private theorem terminal {Y Z : Finset ι} {a b : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hx : (Y.card : ℝ) ≤ exp (a * k + c)) (hy : (Z.card : ℝ) ≤ exp (b * m + d)) :
    (Y.card : ℝ) ^ (τ + η) * (Z.card : ℝ) ^ (σ + ξ) ≤
      cap (τ * a) (σ * b) (τ * c + σ * d + σ * b - log 0.00001) η ξ k m Y Z *
      (0.00001 * exp (-(σ * b))) := by
  have h₁ := Real.rpow_le_rpow (by positivity) hx hτ.le
  have h₂ := Real.rpow_le_rpow (by positivity) hy hσ.le
  rw [Real.rpow_add_of_nonneg (by positivity) hτ.le hη.le,
    Real.rpow_add_of_nonneg (by positivity) hσ.le hξ.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  have he : exp (a * k + c) ^ τ * exp (b * m + d) ^ σ =
      exp (τ * a * k + σ * b * m + (τ * c + σ * d + σ * b - log 0.00001)) *
        (0.00001 * exp (-(σ * b))) := by
    nth_rw 2 [← Real.exp_log (by norm_num : (0 : ℝ) < 0.00001)]
    rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  unfold cap
  linarith only [congrArg (fun x ↦ x * (Y.card : ℝ) ^ η * (Z.card : ℝ) ^ ξ) he]

/-- The two columns may have different sizes and may differ from the row
set. The additive loss depends only on the numerical parameters. -/
theorem joint_log {ω : Plan} {a b L₀ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hp : 0.16 ≤ p) (hp' : p ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hr : p < r) (ht : q < t)
    (prices : Prices ω L₀ p q (τ + η) (σ + ξ) (τ * a) (σ * b)) (hε : 0 < ε) :
    ∃ L : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι}
      {D : Finset ι → Finset ι → Finset ι → ℕ → ℕ → Prop} {c d M : ℝ} {X Y Z : Finset ι} {k m : ℕ},
      Stable G D → Terminal D a c b d → D X Y Z k m → 0 < M → 0 < (Y.card : ℝ) → 0 < (Z.card : ℝ) →
      ε * M ≤ X.card → Degrees G X Y r → Degrees Gᶜ X Z t →
      log M + τ * log Y.card + σ * log Z.card ≤ τ * (a * k + c) + σ * (b * m + d) + L := by
  let α := η / (2 * (τ + η))
  let β := ξ / (2 * (σ + ξ))
  have ha₀ : 0 < α := by unfold α; positivity
  have hb₀ : 0 < β := by unfold β; positivity
  have ha₁ : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb₁ : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨hθ,hθ',hφ,hφ',_,_⟩ := prices.valid.bounds
  obtain ⟨H, e₁, e₂⟩ := ((eventually_ready (add_pos hτ hη) ha₀ ha₁ hp hp' hθ hθ').and
    (eventually_ready (add_pos hσ hξ) hb₀ hb₁ hq hq' hφ hφ')).exists
  have he : 2 * α * (τ + η) = η := by unfold α; field_simp
  have hf : 2 * β * (σ + ξ) = ξ := by unfold β; field_simp
  let δ := min ((r - p) / 2) 1
  let γ := min ((t - q) / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hγ : 0 < γ := lt_min (by linarith) zero_lt_one
  have hpr : p + δ < r := by linarith only [hr, show δ ≤ (r - p) / 2 from min_le_left ..]
  have hqt : q + γ < t := by linarith only [ht, show γ ≤ (t - q) / 2 from min_le_left ..]
  let W := (δ * γ) ^ H
  have hw : 0 < W := by unfold W; positivity
  refine ⟨σ * b - log 0.00001 - log (ε * W) -
    (H : ℝ) * (log (r - (p + δ)) + log (t - (q + γ))), ?_⟩
  intro ι _ _ G D c d M X Y Z k m hd hc g hM hY hZ hx h₁ h₂
  have hj := descent e₁ e₂ prices he hf hη hξ hd
    (fun X Y Z k m g ↦ terminal hτ hσ hη hξ (hc X Y Z k m g).1 (hc X Y Z k m g).2) g
  have hl := band_lower hx h₁ h₂ hpr hqt (hj δ γ hδ hγ (min_le_right ..) (min_le_right ..))
  unfold cap at hl
  have hh := mul_le_mul_of_nonneg_right hl hw.le
  conv_rhs at hh => rw [mul_right_comm _ _ W, mul_right_comm _ _ W, div_mul_cancel₀ _ hw.ne']
  have h' := projected hM hY hZ (mul_pos hε hw) hpr hqt e₁.match_pow e₂.match_pow
    (by convert hh using 1 <;> first | rfl | ring)
  linarith only [h']

/-- Application of the simultaneous descent, with independent column slopes. -/
theorem joint_band {ω : Plan} {L₀ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ)
    (hp : 0.16 ≤ p) (hp' : p ≤ 1) (hq : 0.16 ≤ q) (hq' : q ≤ 1)
    (hr : p < r) (ht : q < t)
    (ha : Supported Γ (u / τ) c) (hb : Supported Γ (z / σ) d)
    (prices : Prices ω L₀ p q (τ + η) (σ + ξ) u z)
    (hu : u + σ * d ≤ (1 + τ + σ) * U) (hz : z + τ * c ≤ (1 + τ + σ) * V) :
    Band Γ r t U V := by
  intro ε hε L
  have hu' := mul_div_cancel₀ u hτ.ne'
  have hz' := mul_div_cancel₀ z hσ.ne'
  obtain ⟨B,hB⟩ := joint_log (a := u / τ) (b := z / σ) hτ hσ hη hξ hp hp' hq hq' hr ht
    (by rwa [hu', hz']) hε
  filter_upwards [eventually_ge_atTop (B + (1 + τ + σ) * L)] with C hC
  intro n G hfit X S k m hk hm hs hx hd hd'
  rcases eq_or_ne S ∅ with h | h
  · rw [h, card_empty, Nat.cast_zero]; exact (exp_pos _).le
  have hN : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have g : Arena G X S S k m m k :=
    ⟨hk.mono (union_subset hs Subset.rfl), hm.mono (union_subset hs Subset.rfl), hm, hk⟩
  have ha' := ha C G hfit
  have hb' := hb C Gᶜ hfit.swap
  have hc : Terminal (fun X Y Z i j ↦ Arena G X Y Z i j m k) (u / τ) (c * m + C) (z / σ) (d * k + C) := by
    intro X Y Z i j f
    rw [← add_assoc, ← add_assoc]
    exact ⟨ha' Y i m (f.red.mono subset_union_right) f.onY,
      hb' Z j k (f.blue.mono subset_union_right) (by simpa using f.onZ)⟩
  have hl := hB (arena_stable G m k) hc g hN hN hN hx hd hd'
  apply (log_le_iff_le_exp hN).mp
  apply le_of_mul_le_mul_left _ (show 0 < 1 + τ + σ by positivity)
  linarith only [hl, hC, congrArg (fun x : ℝ ↦ x * k) hu', congrArg (fun x : ℝ ↦ x * m) hz',
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg m)]

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.Symmetry -/
noncomputable section
namespace DiagonalRamseyImpl.Twin

open Finset Real Filter Topology


variable {ω : Plan} {θ L p q r s x y a b J K u z U V τ σ η ξ c d : ℝ} {Γ : Set (ℝ × ℝ)}

private def minorant (θ p d : ℝ) :=
  (p + (1 - p) * θ) * (log d + 1) - p * d +
    (1 - p) * (1 - θ) * log (1 - θ)

private lemma minorant_le (ht : 0 ≤ θ) (ht' : θ < 1) (hp : 0 < p) {d : ℝ} (hd : 0 < d) :
    minorant θ p d ≤ charge p θ := by
  have hb := boost_pos hp ht ht'
  have he : p * boost p θ = p + (1 - p) * θ := by unfold boost; field_simp; ring
  have hl := log_le_sub_one_of_pos (div_pos hd hb)
  rw [log_div hd.ne' hb.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl (mul_pos hp hb).le
  rw [mul_sub, mul_sub, mul_assoc p (boost p θ) (d / _), mul_div_cancel₀ _ hb.ne'] at hh
  unfold minorant charge
  rw [← he]
  linarith only [hh]

theorem charge_convex (ht : 0 ≤ θ) (ht' : θ < 1) (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (hx : x = a * p + b * q) (hx' : 0 < x) :
    charge x θ ≤ a * charge p θ + b * charge q θ := by
  have hd := boost_pos hx' ht ht'
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (minorant_le ht ht' hp hd) ha)
    (mul_le_mul_of_nonneg_left (minorant_le ht ht' hq hd) hb))
  have he : x * boost x θ = x + (1 - x) * θ := by unfold boost; field_simp; ring
  have hc : charge x θ = minorant θ x (boost x θ) := by
    unfold charge minorant
    rw [he]; ring
  rw [hc]
  unfold minorant
  subst x
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

private theorem move_convex (ht : 0 ≤ θ) (ht' : θ < 1) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1)
    (hx : x = a * p + b * r) (hy : y = a * q + b * s)
    (hy' : 0 < y) (hj : 0 < J) (hk : 0 < K) (u : ℝ) :
    exp (-u + full x J + partialCost y K θ) ≤
      a * exp (-u + full p J + partialCost q K θ) + b * exp (-u + full r J + partialCost s K θ) := by
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hr) ha hb he
  simp only [smul_eq_mul, ← hx] at hl
  have hd := charge_convex ht ht' hq hs ha hb he hy hy'
  refine le_trans ?_ (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb he)
  rw [exp_le_exp]
  simp only [smul_eq_mul, full, partialCost]
  linarith only [mul_le_mul_of_nonneg_left hl hj.le, mul_le_mul_of_nonneg_left hd hk.le,
    congrArg (fun w ↦ w * (-u + 0.000003)) he]

private theorem full_le (hp : 0 < p) (hx : p ≤ x) (hj : 0 < J) : full x J ≤ full p J :=
  add_le_add_left (mul_le_mul_of_nonpos_left (log_le_log hp hx) (neg_nonpos.mpr hj.le)) _

/-- Two endpoint checks cover the entire segment. -/
theorem Prices.between (h₀ : Prices ω L p q J K u z) (h₁ : Prices ω L r s J K u z)
    (hp : 0 < p) (hs : 0 < s) (hpr : p < r) (hj : 0 < J) (hk : 0 < K)
    (heq : p + q = r + s) (hx : p ≤ x) (hy : s ≤ y) (hsum : x + y = p + q) :
    Prices ω L x y J K u z := by
  have hx' := hp.trans_le hx
  have hy' := hs.trans_le hy
  have hr := hp.trans hpr
  have hq : 0 < q := by linarith
  have hl := full_le hp hx hj
  have hh := full_le hs hy hk
  refine ⟨h₀.valid, ?_, (exp_le_exp.mpr (add_le_add_left hl _)).trans h₀.first,
    (exp_le_exp.mpr (add_le_add_right hh _)).trans h₁.second, h₀.last⟩
  let a := (r - x) / (r - p)
  let b := (x - p) / (r - p)
  have hden := sub_pos.mpr hpr
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
  have he : a + b = 1 := by unfold a b; field_simp; ring
  have hx₀ : x = a * p + b * r := by unfold a b; field_simp; ring
  have hy₀ : y = a * q + b * s := by
    linarith only [hsum, hx₀, congrArg (fun w ↦ w * (p + q)) he, congrArg (fun w ↦ b * w) heq]
  obtain ⟨hr₁,hr₂,ht,ht',hw,_⟩ := h₀.valid.bounds
  have hm := move_convex ht ht' hp hq hr hs ha hb he hx₀ hy₀ hy' hj hk u
  have hn := move_convex hr₁ hr₂ hq hp hs hr ha hb he hy₀ hx₀ hx' hk hj z
  linarith only [hm, mul_le_mul_of_nonneg_left hn hw, congrArg (fun w ↦ w * L) he, mul_le_mul_of_nonneg_left h₀.moves ha,
    mul_le_mul_of_nonneg_left h₁.moves hb]

/-- Sweep the range of red degrees from `p` to `r` in steps of size `e`. -/
theorem wide {e : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hη : 0 < η) (hξ : 0 < ξ) (he : 0 < e)
    (hp : 0.16 ≤ p) (hs : 0.16 ≤ s) (hpr : p < r)
    (heq : p + q = r + s) (hgap : p + q + 3 * e < 1)
    (h₀ : Prices ω L p q (τ + η) (σ + ξ) u z) (h₁ : Prices ω L r s (τ + η) (σ + ξ) u z)
    (ha : Supported Γ (u / τ) c) (hb : Supported Γ (z / σ) d)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hcost : u + σ * d ≤ (1 + τ + σ) * U) (hcost' : z + τ * c ≤ (1 + τ + σ) * V) :
    Band Γ (p + e) (s + e) U V := by
  have one : ∀ x y v w : ℝ, p ≤ x → s ≤ y → x + y = p + q → x < v → y < w →
      Band Γ v w U V := by
    intro x y v w hx hy hh hr ht
    exact joint_band hτ hσ hη hξ (hp.trans hx) (by linarith) (hs.trans hy) (by linarith)
      hr ht ha hb (h₀.between h₁ (by linarith) (by linarith) hpr (add_pos hτ hη)
        (add_pos hσ hξ) heq hx hy hh) hcost hcost'
  obtain ⟨m, hm⟩ := exists_nat_gt ((r - p) / e)
  suffices ∀ x : ℝ, p ≤ x → x ≤ r → r - x ≤ m * e → Band Γ (x + e) (s + e) U V from
    this p le_rfl hpr.le ((div_lt_iff₀ he).mp hm).le
  clear hm
  induction m with
  | zero =>
    intro x hx hx' h
    simp only [Nat.cast_zero, zero_mul] at h
    exact one r s _ _ hpr.le le_rfl heq.symm (by linarith) (by linarith)
  | succ m ih =>
    intro x hx hx' h
    rcases lt_or_ge (r - x) e with hl | hl
    · exact one r s _ _ hpr.le le_rfl heq.symm (by linarith) (by linarith)
    push_cast at h
    exact (ih (x + e) (by linarith) (by linarith) (by linarith)).join
      (one x (p + q - x) _ (p + q - x + e) hx (by linarith) (by ring)
        (by linarith) (by linarith)) hu hv (by linarith)

end DiagonalRamseyImpl.Twin
end

/- DiagonalRamseyImpl.FinalPrices -/
namespace DiagonalRamseyImpl.Cert

open Real Twin


/-- Small excess on each column power, in units of `1 / scale`. -/
def excess := 100000

theorem excess_val : val excess = 0.000001 := by norm_num [val, excess, scale]

private theorem budget {ω : Plan} {p q J K u v L : ℝ} (hz : Admissible ω L)
    (hp : 0.16 ≤ p) (hq : 0.16 ≤ q) (hj : 0 ≤ J) (hk : 0 ≤ K) (hj' : J ≤ 5.63) (hk' : K ≤ 5.63)
    (hm : exp (-u + full p J + partialCost q K ω.blue) +
      ω.weight * exp (-v + full q K + partialCost p J ω.red) ≤ L) :
    Prices ω L p q J K u v := by
  have h₁ : -log 0.16 < 1.84 := by
    have hh := inv_log (n := 16000000000) (x := 184000000000) (by decide +kernel) (by decide)
    norm_num [val, scale] at hh
    norm_num
    exact hh
  have h₂ : log 1.19 ≤ 0.19 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.19)]
  have he : exp 11.45 ≤ 100000 := by
    have hh := diagonal_log (n := 100000) (d := 1) (x := 1145000000000)
      (by decide +kernel) (by decide) (by decide)
    norm_num [val, scale] at hh
    exact ((lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100000)).mp (by norm_num; exact hh)).le
  have bound {x t : ℝ} (hx : 0.16 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 5.63) :
      full x t ≤ 5.63 * 1.84 + 0.000001 := by
    unfold full
    rw [neg_mul, ← mul_neg]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left
      ((neg_le_neg (log_le_log (by norm_num) hx)).trans h₁.le) ht).trans
      (mul_le_mul_of_nonneg_right ht' (by norm_num))) _
  have ha := mul_le_mul_of_nonneg_left h₂ hj
  have hb := mul_le_mul_of_nonneg_left h₂ hk
  refine ⟨hz, hm, le_trans (exp_le_exp.mpr ?_) he, le_trans (exp_le_exp.mpr ?_) he,
    le_trans (exp_le_exp.mpr ?_) he⟩
  · linarith only [bound hp hj hj', hb, hk']
  · linarith only [bound hq hk hk', ha, hj']
  · linarith only [ha, hb, hj', hk']

/-- Upper bounds for the two logarithms depending on a density. -/
structure Logs where
  inv : ℕ
  boost : ℕ

def Logs.check (p z : ℕ) (d : Logs) :=
  decide (16000000000 ≤ p ∧ p < scale) && plus scale p d.inv &&
    plus (p * scale + (scale - p) * z) (p * scale) d.boost

structure Logs.Valid (p z : ℕ) (d : Logs) : Prop where
  lower : 0.16 ≤ val p
  upper : p < scale
  full : -log (val p) ≤ val d.inv
  partialLog : log (DiagonalRamseyImpl.boost (val p) (val z)) ≤ val d.boost

theorem Logs.sound {p z : ℕ} {d : Logs} (h : d.check p z) (hz : z < scale) :
    d.Valid p z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hp'⟩,hi⟩,hb⟩ := h
  have hp₀ : 0 < p := by omega
  exact ⟨(by norm_num [val, scale] : (0.16 : ℝ) ≤ val 16000000000).trans (val_mono hp),
    hp', (inv_log hi hp₀).le, (boost_log hb hp₀ hp' hz).le⟩

/-- A price r with exp(-d) < r. -/
structure Price where
  r : ℕ
  d : ℕ

/-- Clear four factors of the scale in the exponent comparison. -/
def Price.check (j k a q z ld : ℕ) (x y : Logs) (t : Price) : Bool :=
  decide (0 < t.r ∧
    (j + excess) * x.inv * scale ^ 2 +
      (k + excess) * (q * scale + (scale - q) * z) * y.boost +
      (3 * excess + t.d) * scale ^ 3 ≤
    j * a * scale ^ 2 + (k + excess) * (scale - q) * (scale - z) * ld) &&
    plus scale t.r t.d

private lemma Price.algebra {j k a q z ld : ℕ} {x y : Logs} {t : Price}
    (h : t.check j k a q z ld x y) (hq : q < scale) (hz : z < scale) :
    val (j + excess) * val x.inv +
      val (k + excess) * (val q + (1 - val q) * val z) * val y.boost +
      (3 * val excess + val t.d) ≤
    val j * val a + val (k + excess) * (1 - val q) * (1 - val z) * val ld := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := (Nat.cast_le (α := ℝ)).mpr h.1.2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hq.le,
    Nat.cast_sub hz.le] at hh
  have := scale_pos
  unfold val
  push_cast
  field_simp
  linarith only [hh]

theorem Price.sound {p q j k a z ld w : ℕ} {x y : Logs} {t : Price}
    (h : t.check j k a q z ld x y) (hz : z < scale)
    (hd : minus (scale - z) scale ld) (hx : x.Valid p w) (hy : y.Valid q z) :
    exp (-(val j * val a) + full (val p) (val (j + excess)) +
      partialCost (val q) (val (k + excess)) (val z)) ≤ val t.r := by
  have hh := Price.algebra h hy.upper hz
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq : 0 < val q := by linarith [hy.lower]
  have hq' := sub_pos.mpr (val_lt_one hy.upper)
  have hz' := sub_pos.mpr (val_lt_one hz)
  have hz₀ := val_nn z
  have he : val q * boost (val q) (val z) = val q + (1 - val q) * val z := by
    unfold boost
    field_simp
    ring
  have hd' := log_complement hd hz
  have hj := val_nn (j + excess)
  have hk := val_nn (k + excess)
  apply le_of_lt
  rw [← lt_log_iff_exp_lt (val_pos h.1.1)]
  unfold full partialCost charge
  rw [he]
  rw [excess_val] at hh
  linarith only [hh, inv_log h.2 h.1.1,
    mul_le_mul_of_nonneg_left hx.full hj,
    mul_le_mul_of_nonneg_left hy.partialLog
      (show 0 ≤ val (k + excess) * (val q + (1 - val q) * val z) by positivity),
    mul_le_mul_of_nonneg_left hd'.le
      (show 0 ≤ val (k + excess) * (1 - val q) * (1 - val z) by positivity)]


/-- The two prices evaluated at one extreme of a degree interval. -/
structure Endpoint where
  x : Logs
  y : Logs
  red : Price
  blue : Price

/-- A pair of partial tilts, a relative multiplier for the blue move,
a price limit and two bounds on the logarithms of the complements. -/
structure Offer where
  red : ℕ
  blue : ℕ
  ratio : ℕ
  limit : ℕ
  lr : ℕ
  lb : ℕ
deriving DecidableEq

noncomputable def Offer.plan (t : Offer) : Plan := ⟨val t.red, val t.blue, val t.ratio⟩

structure Offer.Valid (t : Offer) : Prop where
  red : t.red < scale
  blue : t.blue < scale
  lr : minus (scale - t.red) scale t.lr
  lb : minus (scale - t.blue) scale t.lb
  price : Admissible t.plan (val t.limit)

def Endpoint.check (p q j k a b : ℕ) (t : Offer) (e : Endpoint) : Bool :=
  e.x.check p t.red && e.y.check q t.blue &&
    e.red.check j k a q t.blue t.lb e.x e.y &&
    e.blue.check k j b p t.red t.lr e.y e.x &&
    decide (scale * e.red.r + t.ratio * e.blue.r ≤ scale * t.limit)

theorem Endpoint.sound {p q j k a b : ℕ} {t : Offer} {e : Endpoint}
    (h : e.check p q j k a b t) (ht : t.Valid)
    (hj : val (j + excess) ≤ 5.63) (hk : val (k + excess) ≤ 5.63) :
    0.16 ≤ val p ∧ 0.16 ≤ val q ∧
    Prices t.plan (val t.limit) (val p) (val q) (val j + val excess) (val k + val excess)
      (val j * val a) (val k * val b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,hr⟩,hb⟩,hs⟩ := h
  have ha := Logs.sound hx ht.red
  have hc := Logs.sound hy ht.blue
  rw [← val_add, ← val_add]
  refine ⟨ha.lower, hc.lower, budget ht.price ha.lower hc.lower (val_nn _) (val_nn _) hj hk ?_⟩
  refine (add_le_add (Price.sound hr ht.blue ht.lb ha hc)
    (mul_le_mul_of_nonneg_left (Price.sound hb ht.red ht.lr hc ha) (val_nn _))).trans ?_
  have hi := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_add, Nat.cast_mul] at hi
  have := scale_pos
  unfold val
  field_simp
  linarith only [hi]

end DiagonalRamseyImpl.Cert

/- DiagonalRamseyImpl.Rates -/
namespace DiagonalRamseyImpl.Cert

open Real

/-- One weight, its two costs, the tangent and tilt parameters, and five
one-sided bounds for the logarithms in the rate. -/
structure Term where
  w : ℕ
  a : ℕ
  b : ℕ
  y : ℕ
  z : ℕ
  lp : ℕ
  ly : ℕ
  lc : ℕ
  lg : ℕ
  ld : ℕ

namespace Term

/-- Multiply through by the fourth power of the scale. Both sides are
nonnegative, so subtraction of a signed approximation is unnecessary. -/
def test (p q : ℕ) (t : Term) : Bool :=
  decide (t.z * (scale - q) * (scale * t.lp + t.w * t.lc) +
      q * (scale * t.w * t.ly + (p * scale + (scale - p) * t.z) * t.lg) +
      t.w * (scale - t.z) * t.y * scale <
    t.z * (scale - q) * scale * t.a +
      q * (scale ^ 2 * t.b + (scale - p) * (scale - t.z) * t.ld) +
      t.w * (scale - t.z) * q * scale)

def check (p Q : ℕ) (t : Term) : Bool :=
  decide (0 < p ∧ p < scale ∧ Q < scale ∧ 0 < t.w ∧ 0 < t.y ∧ t.y < scale ∧
    0 < t.z ∧ t.z < scale) &&
  plus scale p t.lp && plus scale t.y t.ly && plus scale (scale - t.y) t.lc &&
  plus (p * scale + (scale - p) * t.z) (p * scale) t.lg &&
  minus (scale - t.z) scale t.ld &&
  t.test p Q && t.test p scale

private theorem rate_neg {p q w a b y z lp ly lc lg ld : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hw : 0 < w)
    (hz : 0 < z) (hz' : z < 1)
    (hlp : -log p < lp) (hly : -log y < ly) (hlc : -log (1 - y) < lc)
    (hlg : log (boost p z) < lg) (hld : log (1 - z) < -ld)
    (ht : z * (1 - q) * (lp + w * lc) + q * (w * ly + (p + (1 - p) * z) * lg) +
        w * (1 - z) * y <
      z * (1 - q) * a + q * (b + (1 - p) * (1 - z) * ld) + w * (1 - z) * q) :
    rate p 1 w a b y z q < 0 := by
  have he : p * boost p z = p + (1 - p) * z := by
    unfold boost
    field_simp
    ring
  have hp₀ := sub_pos.mpr hp'
  have hz₀ := sub_pos.mpr hz'
  have hq₀ := sub_nonneg.mpr hq'
  unfold rate charge
  rw [he]
  linarith only [ht,
    mul_le_mul_of_nonneg_left hlp.le (show 0 ≤ z * (1 - q) by positivity),
    mul_le_mul_of_nonneg_left hlc.le (show 0 ≤ z * (1 - q) * w by positivity),
    mul_le_mul_of_nonneg_left hly.le (show 0 ≤ q * w by positivity),
    mul_le_mul_of_nonneg_left hlg.le (show 0 ≤ q * (p + (1 - p) * z) by positivity),
    mul_le_mul_of_nonneg_left hld.le (show 0 ≤ q * (1 - p) * (1 - z) by positivity)]

set_option maxHeartbeats 800000 in
private theorem test_sound {t : Term} {p q : ℕ} (ht : t.test p q)
    (hp : p < scale) (hq : q ≤ scale) (hz : t.z < scale) :
    val t.z * (1 - val q) * (val t.lp + val t.w * val t.lc) +
        val q * (val t.w * val t.ly + (val p + (1 - val p) * val t.z) * val t.lg) +
        val t.w * (1 - val t.z) * val t.y <
      val t.z * (1 - val q) * val t.a +
        val q * (val t.b + (1 - val p) * (1 - val t.z) * val t.ld) +
        val t.w * (1 - val t.z) * val q := by
  have hh := Nat.cast_lt (α := ℝ) |>.mpr (of_decide_eq_true ht)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.le,
    Nat.cast_sub hq, Nat.cast_sub hz.le] at hh
  have := scale_pos
  unfold val
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ (scale : ℝ) ^ 4 by positivity)
  field_simp
  linarith only [hh]

theorem sound {t : Term} {p Q : ℕ} (h : t.check p Q) :
    0 < val p ∧ val p < 1 ∧ val Q < 1 ∧ 0 < val t.w ∧
    Feasible (val p) (val t.w) (val t.a) (val t.b) (val Q) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hp', hQ, hw, hy, hy', hz, hz'⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩,
    h₅⟩, ht⟩, ht'⟩ := h
  have hl := inv_log h₃ (Nat.sub_pos_of_lt hy')
  rw [val_sub hy'.le, val_scale] at hl
  have aux (q : ℕ) (hq : q ≤ scale) (hh : t.test p q) :=
    rate_neg (val_pos hp) (val_lt_one hp') (val_nn _) (val_le_one hq)
      (val_pos hw) (val_pos hz) (val_lt_one hz') (inv_log h₁ hp) (inv_log h₂ hy)
      hl (boost_log h₄ hp hp' hz') (log_complement h₅ hz') (test_sound hh hp' hq hz')
  refine ⟨val_pos hp, val_lt_one hp', val_lt_one hQ, val_pos hw, val t.y, val t.z,
    val_pos hy, val_lt_one hy', val_pos hz, val_lt_one hz', aux Q hQ.le ht, ?_⟩
  simpa only [val_scale] using aux scale le_rfl ht'

end Term

end DiagonalRamseyImpl.Cert

/- DiagonalRamseyImpl.Checker -/
namespace DiagonalRamseyImpl.Cert

/-- Two coefficients of a proposed global estimate. -/
structure Line where
  a : ℕ
  b : ℕ

noncomputable def Line.real (x : Line) := (val x.a, val x.b)

noncomputable def family (xs : List Line) : Set (ℝ × ℝ) :=
  {x | x ∈ xs.map Line.real}

private theorem mem_family {xs : List Line} {x : Line} (h : x ∈ xs) :
    (val x.a, val x.b) ∈ family xs := List.mem_map.mpr ⟨x, h, rfl⟩

private theorem get_mem {α : Type} {xs : List α} {i : ℕ} (h : i < xs.length) (x : α) :
    xs.getD i x ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- The low bit reverses the order of the colours. -/
def ref (xs : List Line) (i : ℕ) : Line :=
  let x := xs.getD (i / 2) ⟨0,0⟩
  if i % 2 = 0 then x else ⟨x.b,x.a⟩

theorem ref_sound {xs : List Line} {i : ℕ} (h : i / 2 < xs.length) :
    Supported (family xs) (val (ref xs i).a) (val (ref xs i).b) := by
  have ht := supported_of_mem (mem_family (get_mem h ⟨0,0⟩))
  unfold ref
  split
  · exact ht
  · exact ht.swap

theorem mix_le {θ x y z : ℕ} (ht : θ ≤ scale)
    (h : θ * x + (scale - θ) * y ≤ scale * z) :
    val θ * val x + (1 - val θ) * val y ≤ val z := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

/-- Initial support, interpolating two lines from the family. -/
structure Anchor where
  i : ℕ
  j : ℕ
  θ : ℕ
  c : ℕ

def Anchor.check (xs : List Line) (a : ℕ) (s : Anchor) : Bool :=
  let x := ref xs s.i
  let y := ref xs s.j
  decide (s.i / 2 < xs.length ∧ s.j / 2 < xs.length ∧ s.θ ≤ scale ∧
    s.θ * x.a + (scale - s.θ) * y.a ≤ scale * a ∧
    s.θ * x.b + (scale - s.θ) * y.b ≤ scale * s.c)

theorem Anchor.sound {xs : List Line} {a : ℕ} {s : Anchor} (h : s.check xs a) :
    Supported (family xs) (val a) (val s.c) := by
  obtain ⟨hi, hj, ht, ha, hc⟩ := of_decide_eq_true h
  exact (ref_sound hi).mix (ref_sound hj) (val_nn _) (val_le_one ht) (mix_le ht ha) (mix_le ht hc)

/-- Coefficients and density threshold of a previously proved line. -/
structure Claim where
  p : ℕ
  u : ℕ
  v : ℕ

def Claim.Valid (xs : List Line) (x : Claim) : Prop :=
  Density (family xs) (val x.p) (val x.u) (val x.v)

/-- Increase the weight by citing a proved density estimate. -/
structure Jump where
  index : ℕ
  next : Term

def Jump.cut (r : ℕ) := scale - r - 1

def Jump.check (ds : List Claim) (p : ℕ) (t : Term) (j : Jump) : Bool :=
  let x := ds.getD j.index ⟨0,0,0⟩
  let f := j.next
  decide (j.index < ds.length ∧ x.p < scale ∧ t.w < f.w ∧
    scale * t.a + (f.w - t.w) * x.u ≤ scale * f.a ∧
    scale * t.b + (f.w - t.w) * x.v ≤ scale * f.b) &&
  f.check p (cut x.p)

private theorem add_le {x y u w w₀ : ℕ} (hw : w₀ < w)
    (h : scale * x + (w - w₀) * u ≤ scale * y) :
    val x + (val w - val w₀) * val u ≤ val y := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw.le] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

/-- Invariant propagated along a sequence of increases in weight. -/
structure Stage (xs : List Line) (p c : ℕ) (t : Term) : Prop where
  hw : 0 < val t.w
  base : Supported (family xs) (val t.a) (val c)
  bound : Weighted (family xs) (val p) (val t.w) (val t.a) (val t.b) (val c)

theorem Jump.sound {xs : List Line} {ds : List Claim} {p c : ℕ} {t : Term} {j : Jump}
    (hd : ∀ x ∈ ds, Claim.Valid xs x) (old : Stage xs p c t) (h : j.check ds p t) :
    Stage xs p c j.next := by
  obtain ⟨hi, ht⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hj, hr, hw, ha, hb⟩ := of_decide_eq_true hi
  obtain ⟨hp, _, hQ, hw', hfe⟩ := Term.sound ht
  let x := ds.getD j.index ⟨0,0,0⟩
  have hx : x.Valid xs := hd _ (get_mem hj _)
  have hc : val (cut x.p) < 1 - val x.p := by
    have hu : cut x.p < scale - x.p := Nat.sub_lt (Nat.sub_pos_of_lt hr) one_pos
    have hlt := val_lt hu
    rwa [val_sub hr.le, val_scale] at hlt
  have ha' := add_le hw ha
  have ht' := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (val_lt hw).le) (val_nn x.u))).trans ha'
  have hs := old.base.mono ht' le_rfl
  exact ⟨hw', hs, old.bound.raise hx hp hw' (val_lt hw) (val_nn _) (val_lt_one hr)
    (val_nn _) hQ hc hs hfe ha' (add_le hw hb)⟩

private theorem project_le {a w u : ℕ} (h : scale * a ≤ (scale + w) * u) :
    val a ≤ (1 + val w) * val u := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_mul, Nat.cast_add] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

def chain (ds : List Claim) (x : Claim) (c : ℕ) (t : Term) : List Jump → Bool
  | [] => decide (scale * t.a ≤ (scale + t.w) * x.u ∧
            scale * (t.b + c) ≤ (scale + t.w) * x.v)
  | j :: js => j.check ds x.p t && chain ds x c j.next js

theorem chain_sound {xs : List Line} {ds : List Claim} {x : Claim} {c : ℕ} {t : Term}
    {js : List Jump} (hd : ∀ d ∈ ds, Claim.Valid xs d) (old : Stage xs x.p c t)
    (h : chain ds x c t js) : x.Valid xs := by
  induction js generalizing t with
  | nil =>
    obtain ⟨ha, hb⟩ := of_decide_eq_true h
    exact old.bound.project old.hw (val_nn _) (val_nn _) (project_le ha)
      (by rw [← val_add]; exact project_le hb)
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ih (Jump.sound hd old hj) hjs

/-- A proof of one density estimate. -/
structure Row where
  out : Claim
  seed : Anchor
  first : Term
  jumps : List Jump

def Row.check (xs : List Line) (ds : List Claim) (r : Row) : Bool :=
  r.seed.check xs r.first.a && r.first.check r.out.p 0 &&
  chain ds r.out r.seed.c r.first r.jumps

theorem Row.sound {xs : List Line} {ds : List Claim} {r : Row}
    (hd : ∀ d ∈ ds, Claim.Valid xs d) (h : r.check xs ds) : r.out.Valid xs := by
  simp only [Row.check, Bool.and_eq_true] at h
  obtain ⟨⟨hs, ht⟩, hc⟩ := h
  obtain ⟨hp, _, _, hw, hf⟩ := Term.sound ht
  have base := Anchor.sound hs
  have hz : val 0 = 0 := by simp [val]
  rw [hz] at hf
  exact chain_sound hd ⟨hw, base, Weighted.start hp hw (val_nn _) base hf⟩ hc

/-- Rows in reverse dependency order. A reference can only see the tail. -/
def rows (xs : List Line) : List Row → Bool
  | [] => true
  | r :: rs => r.check xs (rs.map Row.out) && rows xs rs

theorem rows_sound {xs : List Line} {rs : List Row} (h : rows xs rs) :
    ∀ x ∈ rs.map Row.out, Claim.Valid xs x := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true _ _ |>.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Row.sound (ih ht) hr
    · exact ih ht x hx

/-- Local proof block with an explicitly designated conclusion. -/
structure Block where
  top : Row
  deps : List Row

def Block.check (xs : List Line) (b : Block) : Bool := rows xs (b.top :: b.deps)

theorem Block.sound {xs : List Line} {b : Block} (h : b.check xs) : b.top.out.Valid xs :=
  rows_sound h _ List.mem_cons_self

/-- A density bound interpolated with an existing line of the family. -/
structure Cover where
  i : ℕ
  θ : ℕ
  block : Block

def Cover.p (z : Cover) := z.block.top.out.p

def Cover.densityCheck (xs : List Line) (x : Line) (z : Cover) : Bool :=
  let d := z.block.top.out
  let y := ref xs z.i
  decide (z.i / 2 < xs.length ∧ 0 < z.θ ∧ z.θ ≤ scale ∧
    z.θ * d.u + (scale - z.θ) * y.a ≤ scale * x.a ∧
    z.θ * d.v + (scale - z.θ) * y.b ≤ scale * x.b) && z.block.check xs

theorem Cover.density {xs : List Line} {x : Line} {z : Cover} (h : z.densityCheck xs x) :
    Density (family xs) (val z.p) (val x.a) (val x.b) := by
  simp only [Cover.densityCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, ht, ht', ha, hb⟩, hc⟩ := h
  exact Density.mix (Block.sound hc) (ref_sound hi) (val_pos ht)
    (val_le_one ht') (mix_le ht' ha) (mix_le ht' hb)

/-- Use a single blue choice at lower red density. -/
def Cover.check (xs : List Line) (x : Line) (z : Cover) : Bool :=
  z.densityCheck xs x && decide (z.p < scale) && plus scale (scale - z.p) x.b

theorem Cover.sound {xs : List Line} {x : Line} {z : Cover} (hx : x ∈ xs)
    (h : z.check xs x) : Improves (family xs) (val x.a) (val x.b) := by
  simp only [Cover.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Cover.density h.1.1).improves (mem_family hx) (greedy_log h.2 h.1.2)

/-- Separate chunks can be checked independently and concatenated. -/
def covers (xs : List Line) : List Line → List Cover → Bool
  | [], [] => true
  | x :: ys, z :: zs => z.check xs x && covers xs ys zs
  | _, _ => false

def Covered (xs ys : List Line) : Prop :=
  ∀ x ∈ ys, x ∈ xs → Improves (family xs) (val x.a) (val x.b)

theorem covered_of_check {xs ys : List Line} {zs : List Cover} (h : covers xs ys zs) :
    Covered xs ys := by
  induction ys generalizing zs with
  | nil => simp [Covered]
  | cons y ys ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨hz, ht⟩ := Bool.and_eq_true _ _ |>.mp h
      intro x hx hm
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Cover.sound hm hz
      · exact ih ht x hx hm

theorem Covered.append {xs us vs : List Line} (hu : Covered xs us) (hv : Covered xs vs) :
    Covered xs (us ++ vs) := by
  intro x hx h
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx h
  · exact hv x hx h

theorem Covered.close {xs : List Line} (h : Covered xs xs) : ClosedFamily (family xs) := by
  refine ⟨List.finite_toSet _, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨val_nn _, val_nn _⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy hy

end DiagonalRamseyImpl.Cert

/- DiagonalRamseyImpl.Intervals -/
namespace DiagonalRamseyImpl.Cert

open Real Twin


/-- Each offer certifies a weighted sum of move prices. -/
def Verified (menu : List Offer) : Prop :=
  ∀ c ∈ menu, c.Valid

/-- The red and blue thresholds have this sum. -/
def total := 99999990000

/-- A slack smaller than a third of the gap between the sum and one. -/
def pad := 1000

lemma pad_pos : 0 < val pad := val_pos (by decide)

private lemma sum_small : val total + 3 * val pad < 1 := by norm_num [val, total, pad, scale]

private lemma pairSum {p : ℕ} (h : p ≤ total) : val p + val (total - p) = val total := by
  rw [← val_add, Nat.add_sub_of_le h]

lemma costs {j k a d u : ℕ} (h : j * a + k * d ≤ (scale + j + k) * u) :
    val j * val a + val k * val d ≤ (1 + val j + val k) * val u := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

/-- From a red threshold p on the left to r on the right, with blue thresholds
decreasing in the opposite direction. Two anchors pay for the terminal sets.
The third global reference i allows interpolation after projection. -/
structure Segment where
  r : ℕ
  offer : Offer
  j : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  red : Anchor
  blue : Anchor
  u : ℕ
  v : ℕ
  i : ℕ
  t : ℕ
  lo : Endpoint
  hi : Endpoint

namespace Segment

def check (xs : List Line) (menu : List Offer) (x : Line) (p : ℕ) (s : Segment) : Bool :=
  let y := ref xs s.i
  decide (s.offer ∈ menu ∧ p < s.r ∧ s.r ≤ total ∧
    0 < s.j ∧ 0 < s.k ∧ s.j + excess ≤ 563000000000 ∧ s.k + excess ≤ 563000000000 ∧
    s.j * s.a + s.k * s.blue.c ≤ (scale + s.j + s.k) * s.u ∧
    s.k * s.b + s.j * s.red.c ≤ (scale + s.k + s.j) * s.v ∧
    s.i / 2 < xs.length ∧ 0 < s.t ∧ s.t ≤ scale ∧
    s.t * s.u + (scale - s.t) * y.a ≤ scale * x.a ∧
    s.t * s.v + (scale - s.t) * y.b ≤ scale * x.b) &&
  s.red.check xs s.a && s.blue.check xs s.b &&
  s.lo.check p (total - p) s.j s.k s.a s.b s.offer &&
  s.hi.check s.r (total - s.r) s.j s.k s.a s.b s.offer

theorem sound {xs : List Line} {menu : List Offer} {x : Line} {p : ℕ} {s : Segment}
    (hv : Verified menu) (h : s.check xs menu x p) :
    s.r ≤ total ∧ Band (family xs) (val p + val pad) (val (total - s.r) + val pad)
      (val x.a) (val x.b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm,hpr,hr,hj,hk,hj',hk',hu,hv',hi,ht,ht',ha,hb⟩,
    hred⟩,hblue⟩,hlo⟩,hhi⟩ := h
  have cap {k : ℕ} (h : k ≤ 563000000000) : val k ≤ 5.63 :=
    (val_mono h).trans (by norm_num [val, scale])
  obtain ⟨hp,_,hl⟩ := Endpoint.sound hlo (hv _ hm) (cap hj') (cap hk')
  obtain ⟨_,hs,hh⟩ := Endpoint.sound hhi (hv _ hm) (cap hj') (cap hk')
  have hu₀ := costs hu
  have hv₀ := costs hv'
  rw [add_right_comm (1 : ℝ)] at hv₀
  refine ⟨hr, Band.mix (θ := val s.t) ?_ (ref_sound hi) (val_pos ht)
    (val_le_one ht') (mix_le ht' ha) (mix_le ht' hb)⟩
  have he := pairSum (hpr.le.trans hr)
  refine wide (val_pos hj) (val_pos hk) (val_pos (by decide : 0 < excess))
    (val_pos (by decide : 0 < excess)) pad_pos hp hs (val_lt hpr)
    (he.trans (pairSum hr).symm) (by rw [he]; exact sum_small) hl hh
    ?_ ?_ (val_nn _) (val_nn _) hu₀ hv₀
  · rw [mul_div_cancel_left₀ _ (val_pos hj).ne']
    exact Anchor.sound hred
  · rw [mul_div_cancel_left₀ _ (val_pos hk).ne']
    exact Anchor.sound hblue

end Segment


def intervals (xs : List Line) (menu : List Offer) (x : Line) (p r : ℕ) : List Segment → Bool
  | [] => false
  | s :: ss => s.check xs menu x p && (if ss.isEmpty then s.r == r else intervals xs menu x s.r r ss)

theorem intervals_sound {xs : List Line} {menu : List Offer} {x : Line} {p r : ℕ}
    {ss : List Segment} (hv : Verified menu) (h : intervals xs menu x p r ss) :
    Band (family xs) (val p + val pad) (val (total - r) + val pad) (val x.a) (val x.b) := by
  induction ss generalizing p with
  | nil => contradiction
  | cons s ss ih =>
    rw [intervals, Bool.and_eq_true] at h
    obtain ⟨hr,hs⟩ := Segment.sound hv h.1
    have ht := h.2
    split at ht
    · have he := eq_of_beq ht
      rwa [← he]
    exact (ih ht).join hs (val_nn _) (val_nn _)
      (by linarith only [pairSum hr, sum_small, pad_pos])

/-- Middle interval plus the two strict greedy tests for a global line. -/
structure SweepProof where
  p : ℕ
  r : ℕ
  steps : List Segment

def SweepProof.check (xs : List Line) (menu : List Offer) (x : Line) (w : SweepProof) : Bool :=
  let q := total - w.r
  decide (w.p + pad < scale ∧ q + pad < scale) &&
  plus scale (scale - (w.p + pad)) x.b && plus scale (scale - (q + pad)) x.a &&
  intervals xs menu x w.p w.r w.steps

theorem SweepProof.sound {xs : List Line} {menu : List Offer} {x : Line} {w : SweepProof}
    (hv : Verified menu) (h : w.check xs menu x) :
    Improves (family xs) (val x.a) (val x.b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,hq⟩,hb⟩,ha⟩,hi⟩ := h
  exact (intervals_sound hv hi).improves (val_nn _) (val_nn _)
    (by rw [← val_add]; exact greedy_log ha hq)
    (by rw [← val_add]; exact greedy_log hb hp)

def sweeps (xs : List Line) (menu : List Offer) : List Line → List SweepProof → Bool
  | [], [] => true
  | x :: ys, w :: ws => w.check xs menu x && sweeps xs menu ys ws
  | _, _ => false

theorem covered_of_sweeps {xs ys : List Line} {menu : List Offer} {ws : List SweepProof}
    (hv : Verified menu) (h : sweeps xs menu ys ws) : Covered xs ys := by
  induction ys generalizing ws with
  | nil => simp [Covered]
  | cons x ys ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨hw, ht⟩ := Bool.and_eq_true _ _ |>.mp h
      intro y hy hm
      rcases List.mem_cons.mp hy with rfl | hy
      · exact SweepProof.sound hv hw
      · exact ih ht y hy hm

end DiagonalRamseyImpl.Cert

/- DiagonalRamseyImpl.Grids -/
namespace DiagonalRamseyImpl.Cert

def balancedGrid : List (ℤ × ℤ) :=
  [(-45953242, 0), (-29766969, 0), (-24285659, 0), (-21367514, 0),
   (-19340911, 0), (-17605973, 0), (-15213342, 0), (-2060522, 0),
   (-1036604, 0), (-706857, 0), (-545324, 0), (-445637, -321940),
   (-378347, -270665), (-329613, -235543), (-292582, -209911), (-263449, -190358),
   (-239920, -174947), (-220525, -162495), (-204272, -152230), (-190469, -143634),
   (-178613, -136338), (-168331, -130077), (-159341, -124651), (-151423, -119911),
   (-144405, -115740), (-138147, -112045), (-132538, -108752), (-127486, -105802),
   (-122912, -103145), (-118754, -100741), (-114956, -98555), (-111471, -96558),
   (-108258, -94724), (-105281, -93033), (-102507, -91464), (-99906, -90000),
   (-97451, -88624), (-95114, -87323), (-92864, -86078), (-90671, -84874),
   (-88495, -83691), (-86283, -82505), (-83953, -81279), (-81351, -79949),
   (-78129, -78381), (-74101, -76432), (-71174, -74567), (-68694, -73119),
   (-66426, -71850), (-64261, -70666), (-62140, -69523), (-60025, -68395),
   (-57890, -67264), (-55717, -66120), (-53491, -64953), (-51201, -63756),
   (-48839, -62525), (-46395, -61255), (-43863, -59942), (-41238, -58583),
   (-38515, -57176), (-35690, -55719), (-32759, -54210), (-29721, -52648),
   (-26574, -51032), (-23317, -49363), (-19951, -47639), (-16476, -45863),
   (-12893, -44035), (-9206, -42155), (-5417, -40227), (-1530, -38252),
   (2450, -36234), (6516, -34174), (10662, -32077), (14882, -29947),
   (19168, -27787), (23510, -25603), (27901, -23398), (32332, -21177),
   (36792, -18945), (41273, -16708), (45764, -14470), (50255, -12235),
   (54736, -10011), (59198, -7800), (63631, -5608), (68026, -3439),
   (72374, -1297), (76667, 813), (80897, 2888), (85057, 4924),
   (89140, 6919), (93140, 8870), (97053, 10774), (100873, 12630),
   (104596, 14435), (108220, 16188), (111742, 17889), (115159, 19537),
   (118471, 21131), (121676, 22671), (124775, 24157), (127768, 25590),
   (130656, 26970), (133440, 28298), (136122, 29576), (138704, 30804),
   (141189, 31983), (143579, 33116), (145878, 34204), (148089, 35248),
   (150216, 36251), (152263, 37215), (154236, 38141), (156138, 39033),
   (157975, 39893), (159753, 40722), (161478, 41525), (163158, 42305),
   (164803, 43065), (166423, 43810), (168032, 44547), (169650, 45282),
   (171306, 46027), (173047, 46799), (174971, 47631), (177318, 48598),
   (180087, 49756), (182845, 51003), (185281, 52174), (187189, 53150),
   (188886, 53960), (190485, 54699), (192044, 55407), (193598, 56103),
   (195170, 56802), (196779, 57512), (198440, 58241), (200167, 58995),
   (201973, 59781), (203870, 60603), (205870, 61467), (207988, 62379),
   (210237, 63344), (212631, 64369), (215188, 65459), (217924, 66623),
   (220859, 67867), (224014, 69201), (227412, 70632), (231080, 72171),
   (235049, 73830), (239351, 75621), (244024, 77558), (249111, 79658),
   (254662, 81937), (260734, 84417), (267393, 87121), (274716, 90075),
   (282793, 93311), (291729, 96864), (301650, 100776), (312704, 105094),
   (325072, 109876), (338973, 115190), (354673, 121115), (372504, 127748),
   (392880, 135207), (416325, 143634), (443515, 153206), (475330, 164143),
   (512941, 176724), (557941, 191308), (612543, 208366), (679919, 228527),
   (764771, 252658), (874364, 281999), (1020483, 318391), (1223349, 364708),
   (1495979, 422875), (1822333, 489967), (2204915, 562734), (2645204, 640455),
   (3144109, 722447), (3702443, 808100), (4321191, 896890), (5001700, 988374),
   (5745771, 1082185), (6555675, 1178017), (7434189, 1275617), (8384581, 1374777),
   (9410589, 1475321), (10516445, 1577103), (11706850, 1679997), (12986996, 1783899),
   (14362565, 1888716), (15839755, 1994371), (17425279, 2100794), (19126415, 2207924),
   (20951047, 2315708), (22907627, 2424098), (25005269, 2533050), (27253791, 2642525),
   (29663795, 2752490), (32246580, 2862911), (35014335, 2973759), (37980114, 3085008),
   (41158006, 3196632), (44563062, 3308611), (48211394, 3420921), (52120341, 3533544),
   (56308557, 3646461), (60795908, 3759657), (65603820, 3873115), (70755235, 3986820),
   (76274700, 4100760), (82188600, 4214921), (88525177, 4329290), (95314788, 4443858),
   (102589829, 4558613), (110385216, 4673545), (118738262, 4788644), (127689016, 4903903),
   (137280280, 5019312), (147558140, 5134863), (158571907, 5250548), (170374468, 5366362),
   (183022415, 5482297), (196576650, 5598347), (204800000, 5689117)]

def redGrid : List (ℤ × ℤ) :=
  [(-45010016, 0), (-28360496, 0), (-22214836, 0), (-18306010, 0),
   (-3366258, 0), (-1396391, 0), (-907177, 0), (-688710, 0),
   (-566490, 0), (-493879, 0), (-430399, -274256), (-382642, -242861),
   (-345080, -218946), (-314520, -199989), (-288984, -184489), (-267174, -171496),
   (-248198, -160375), (-231419, -150685), (-216369, -142109), (-202693, -134411),
   (-190112, -127413), (-178405, -120971), (-167384, -114973), (-156889, -109322),
   (-146775, -103934), (-136903, -98734), (-127130, -93646), (-117295, -88591),
   (-107202, -83480), (-96580, -78194), (-85016, -72564), (-71798, -66315),
   (-55530, -58935), (-40420, -51149), (-29385, -44716), (-20574, -39866),
   (-13169, -35925), (-6740, -32578), (-1034, -29654), (4112, -27049),
   (8808, -24694), (13135, -22542), (17154, -20556), (20911, -18711),
   (24444, -16986), (27782, -15363), (30951, -13830), (33973, -12375),
   (36867, -10986), (39648, -9657), (42330, -8380), (44928, -7148),
   (47453, -5955), (49916, -4795), (52329, -3663), (54701, -2554),
   (57043, -1463), (59367, -385), (61682, 685), (64000, 1752),
   (66331, 2821), (68690, 3898), (71092, 4989), (73555, 6102),
   (76100, 7246), (78753, 8431), (81546, 9671), (84522, 10981),
   (87738, 12385), (91276, 13912), (95257, 15608), (99874, 17543),
   (105463, 19831), (112696, 22694), (123259, 26646), (137791, 32176),
   (155167, 39135), (176345, 47436), (200395, 57024), (225723, 67310),
   (253433, 78148), (284538, 89918), (320170, 102962), (361745, 117653),
   (411149, 134435), (471010, 153873), (545152, 176712), (639385, 203983),
   (763005, 237180), (931828, 278586), (1174778, 331940), (1476842, 395781),
   (1841292, 466216), (2270505, 542243), (2765476, 623024), (3326567, 707808),
   (3954141, 795963), (4648884, 886964), (5412007, 980384), (6245320, 1075878),
   (7151239, 1173166), (8132769, 1272019), (9193462, 1372249), (10337442, 1473701),
   (11569353, 1576246), (12894397, 1679777), (14318255, 1784200), (15847217, 1889436),
   (17488077, 1995417), (19248210, 2102082), (21135643, 2209379), (23158959, 2317261),
   (25327484, 2425686), (27651210, 2534617), (30140901, 2644021), (32808093, 2753865),
   (35665219, 2864122), (38725615, 2974768), (42003541, 3085777), (45514353, 3197129),
   (49274548, 3308803), (53301699, 3420782), (57614734, 3533046), (62233917, 3645581),
   (67181078, 3758372), (72479439, 3871404), (78153976, 3984665), (84231483, 4098142),
   (90740571, 4211822), (97712039, 4325696), (105178924, 4439754), (113176418, 4553986),
   (121742494, 4668382), (130917516, 4782935), (140745133, 4897636), (151271835, 5012478),
   (162547471, 5127452), (174625520, 5242553), (187563140, 5357773), (201421859, 5473106),
   (204800000, 5543363)]

def blueGrid : List (ℤ × ℤ) :=
  [(-45010016, 0), (-28360496, 0), (-22214836, 0), (-18306010, 0),
   (-3366258, 0), (-1396391, 0), (-907177, 0), (-688710, 0),
   (-566490, 0), (-493879, 0), (-432056, -318069), (-386337, -285020),
   (-351178, -260609), (-323354, -241884), (-300848, -227111), (-282325, -215200),
   (-266865, -205426), (-253810, -197291), (-242673, -190438), (-233090, -184604),
   (-224779, -179594), (-217519, -175255), (-211137, -171469), (-205491, -168144),
   (-200468, -165204), (-195973, -162590), (-191929, -160251), (-188270, -158146),
   (-184942, -156241), (-181898, -154507), (-179099, -152920), (-176511, -151460),
   (-174105, -150108), (-171855, -148850), (-169738, -147671), (-167735, -146561),
   (-165826, -145508), (-163995, -144503), (-162226, -143536), (-160504, -142600),
   (-158814, -141686), (-157140, -140786), (-155465, -139891), (-153771, -138991),
   (-152036, -138076), (-150233, -137134), (-148328, -136147), (-146273, -135095),
   (-143997, -133945), (-141390, -132651), (-138261, -131134), (-134230, -129244),
   (-128383, -126644), (-117718, -122317), (-104889, -116203), (-93142, -109861),
   (-81528, -103883), (-69694, -97932), (-57475, -91881), (-44788, -85672),
   (-31594, -79280), (-17884, -72702), (-3668, -65944), (11029, -59025),
   (26170, -51966), (41710, -44794), (57596, -37537), (73772, -30228),
   (90180, -22896), (106764, -15571), (123470, -8278), (140252, -1042),
   (157076, 6121), (173921, 13199), (190795, 20191), (207740, 27107),
   (224868, 33980), (242429, 40881), (261015, 47969), (282063, 55624),
   (299585, 62959), (314136, 68975), (325964, 73866), (332374, 77218),
   (336847, 79208), (340285, 80649), (343074, 81780), (345414, 82709),
   (347426, 83497), (349188, 84179), (350752, 84779), (352157, 85314),
   (353431, 85796), (354594, 86234), (355664, 86635), (356654, 87005),
   (357575, 87348), (358435, 87667), (359242, 87966), (360001, 88246),
   (360718, 88510), (361397, 88760), (362043, 88996), (362658, 89222),
   (363245, 89436), (363807, 89641), (364345, 89838), (364862, 90026),
   (365359, 90207), (365838, 90381), (366301, 90548), (366748, 90710),
   (367181, 90867), (367601, 91019), (368008, 91166), (368404, 91309),
   (368789, 91448), (369164, 91583), (369530, 91714), (369887, 91843),
   (370236, 91968), (370577, 92091), (370911, 92211), (371240, 92328),
   (371562, 92444), (371878, 92557), (372189, 92668), (372495, 92777),
   (372796, 92885), (373092, 92991), (373384, 93095), (373672, 93198),
   (373956, 93299), (374236, 93399), (374513, 93497), (374787, 93595),
   (375058, 93691), (375326, 93787), (375592, 93881), (375855, 93975),
   (376116, 94067), (376375, 94159), (376632, 94251), (376887, 94341),
   (377141, 94431), (377394, 94520), (377645, 94609), (377895, 94698),
   (378144, 94786), (378392, 94874), (378640, 94961), (378887, 95049),
   (379133, 95136), (379379, 95222), (379625, 95309), (379871, 95396),
   (380117, 95483), (380363, 95569), (380609, 95656), (380855, 95743),
   (381102, 95829), (381349, 95916), (381597, 96004), (381846, 96091),
   (382096, 96179), (382347, 96267), (382599, 96356), (382852, 96444),
   (383107, 96534), (383363, 96624), (383621, 96714), (383880, 96805),
   (384141, 96896), (384404, 96988), (384669, 97081), (384937, 97175),
   (385207, 97269), (385480, 97365), (385755, 97461), (386033, 97558),
   (386314, 97656), (386598, 97755), (386886, 97855), (387177, 97957),
   (387472, 98060), (387770, 98164), (388072, 98269), (388379, 98375),
   (388690, 98484), (389006, 98593), (389326, 98705), (389651, 98818),
   (389982, 98933), (390317, 99049), (390658, 99167), (391005, 99288),
   (391358, 99410), (391718, 99535), (392085, 99662), (392459, 99791),
   (392840, 99923), (393229, 100057), (393626, 100194), (394032, 100335),
   (394447, 100478), (394871, 100624), (395305, 100774), (395749, 100927),
   (396204, 101083), (396670, 101244), (397148, 101408), (397638, 101577),
   (398141, 101749), (398658, 101927), (399189, 102109), (399735, 102296),
   (400297, 102488), (400875, 102686), (401471, 102890), (402085, 103100),
   (402718, 103316), (403371, 103539), (404045, 103769), (404741, 104006),
   (405461, 104251), (406206, 104505), (406977, 104767), (407776, 105038),
   (408605, 105319), (409465, 105611), (410358, 105913), (411286, 106227),
   (412251, 106553), (413254, 106892), (414299, 107244), (415388, 107611),
   (416524, 107993), (417711, 108391), (418951, 108807), (420248, 109242),
   (421605, 109696), (423027, 110171), (424519, 110669), (426085, 111190),
   (427731, 111738), (429462, 112312), (431285, 112917), (433206, 113552),
   (435233, 114221), (437374, 114927), (439639, 115672), (442036, 116458),
   (444577, 117290), (447274, 118171), (450140, 119105), (453189, 120095),
   (456438, 121148), (459903, 122268), (463605, 123460), (467566, 124731),
   (471810, 126089), (476364, 127540), (481258, 129094), (486526, 130759),
   (492206, 132547), (498342, 134469), (504983, 136538), (512183, 138770),
   (520004, 141181), (528519, 143788), (537810, 146615), (547969, 149683),
   (559106, 153020), (571347, 156657), (584838, 160629), (599751, 164976),
   (616288, 169744), (634688, 174987), (655240, 180768), (678288, 187159),
   (704252, 194247), (733647, 202135), (767112, 210946), (805449, 220829),
   (849677, 231967), (901116, 244588), (961499, 258978), (1033151, 275504),
   (1119259, 294648), (1224303, 317049), (1354750, 343585), (1520193, 375481),
   (1735209, 414476), (2011080, 462006), (2329160, 516102), (2691952, 574404),
   (3101623, 636666), (3560096, 702618), (4069130, 771975), (4630479, 844454),
   (5245931, 919782), (5917461, 997701), (6647214, 1077975), (7437615, 1160387),
   (8291373, 1244744), (9211495, 1330874), (10201351, 1418622), (11264642, 1507855),
   (12405415, 1598451), (13628114, 1690303), (14937562, 1783317), (16338963, 1877405),
   (17837969, 1972492), (19440660, 2068507), (21153576, 2165389), (22983755, 2263080),
   (24938782, 2361529), (27026749, 2460689), (29256331, 2560516), (31636841, 2660970),
   (34178222, 2762014), (36891149, 2863614), (39787040, 2965740), (42878037, 3068360),
   (46177247, 3171448), (49698576, 3274979), (53456875, 3378929), (57468129, 3483274),
   (61749359, 3587996), (66318719, 3693073), (71195612, 3798488), (76400847, 3904222),
   (81956578, 4010261), (87886567, 4116588), (94216008, 4223190), (100972019, 4330052),
   (108183391, 4437160), (115881097, 4544504), (124097909, 4652071), (132869196, 4759849),
   (142232450, 4867830), (152227730, 4976002), (162898067, 5084355), (174289299, 5192883),
   (186450224, 5301576), (199433232, 5410426), (204800000, 5485684)]

end DiagonalRamseyImpl.Cert
