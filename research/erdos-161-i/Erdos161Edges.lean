/-
SPDX-License-Identifier: Apache-2.0
Erdős 161(i) | The graph of pairs carrying the remaining red triples
@Nerfvuoefvbuof with Codex
-/
import Erdos161Routing

namespace Edges161
open Nine161 Finset
open scoped Classical

/-- If H has no blue t-set, deletion on 2t vertices forces t red triples. -/
theorem alteration {t v e : ℕ} (hv : 2*t ≤ v+e) (ht : v < t) : t < e := by omega

theorem pattern : H 13 = 286 ∧ 4+4+5 = (13:ℕ) ∧
    4*4*5+2+4 = (86:ℕ) ∧ C 13 = 78 ∧
    2*4 = (8:ℕ) ∧ 4*8+4 = (36:ℕ) ∧ 40-36 = (4:ℕ) := by decide

/-- For m vertices and a lower bound p on the mean of x, the average
    of x^4 is at least p^4. This is the tangent-line calculation. -/
theorem moment {ι : Type*} (S : Finset ι) (x : ι → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (ha : S.card*p ≤ ∑ i ∈ S, x i) :
    S.card * p^4 ≤ ∑ i ∈ S, (x i)^4 := by
  have ht : ∀ i ∈ S, 4*p^3*x i - 3*p^4 ≤ x i^4 := by
    intro i _
    have h := mul_nonneg (sq_nonneg (x i-p))
      (add_nonneg (sq_nonneg (x i+p)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg p)))
    linarith only [h]
  have h := sum_le_sum ht
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*p^3 by positivity)]

/-- At least 2d mixed blue triples are needed. -/
theorem cross {x y z d : ℕ} (hx : x+d ≤ 286) (hy : y+d ≤ 286)
    (h : 572 ≤ x+y+z) : 2*d ≤ z := by omega

theorem remainder {d δ n r : ℝ} (hd : 0 < d)
    (h : d*(r-1) ≤ 78*δ*n) :
    (1-1014*δ/d)*n-13 ≤ n-13*r := by
  field_simp
  linarith only [h]

theorem constants :
    (1:ℚ)-1014/(14*86) = 95/602 ∧
    (41:ℚ)*(602/95)^2 < 1647 := by norm_num

/-- The potential 2te - D m(m-1) decreases at a degree deletion. -/
theorem peel {t e m d D : ℝ} (h : D*(m-1) < t*d) :
    2*t*(e-d)-D*(m-1)*(m-2) < 2*t*e-D*m*(m-1) := by
  linarith only [h]

/-- Retain a constant fraction while controlling the maximum degree. -/
theorem size {t e m n D E : ℝ} (het : 0 ≤ t*e) (hD : 0 ≤ D*m)
    (h : 2*t*e-D*m*(m-1) ≤ (E-D)*n*(n-1)) :
    (D-E)*n*(n-1) ≤ D*m^2 := by linarith

/-- Many vertices have a short label. -/
theorem short_labels {ι : Type*} (V : Finset ι) (L : ι → ℕ) (b : ℕ) :
    (b+1)*(V.card-(V.filter (fun x => L x ≤ b)).card) ≤ ∑ x ∈ V, L x := by
  let T := V.filter (fun x => L x ≤ b)
  have ht : T ⊆ V := filter_subset _ _
  have h : ∀ x ∈ V \ T, b+1 ≤ L x := by
    intro x hx
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hx
    have h' : ¬ L x ≤ b := fun h => hn (mem_filter.mpr ⟨hv,h⟩)
    omega
  have hl := sum_le_sum h
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset ht, mul_comm] at hl
  exact hl.trans (sum_le_sum_of_subset (sdiff_subset))

/-- Exchange an independent class subset A for its label I. -/
theorem exchange {ι : Type*} (S I A : Finset ι) (hI : I ⊆ S)
    (hd : Disjoint (S \ I) A) (hmax : ((S \ I) ∪ A).card ≤ S.card) :
    A.card ≤ I.card := by
  rw [card_union_of_disjoint hd, card_sdiff_of_subset hI] at hmax
  have hh := card_le_card hI
  omega

/-- The two graph Ramsey bounds cost M^((k-1)b) per label. -/
theorem labels {t M b k : ℕ} :
    t^b * (M^(k-1))^b = (t*M^(k-1))^b := (mul_pow _ _ _).symm

/-- A lower bound on the combined normalized counts survives after
    the triples assigned to low-load pairs are discarded. -/
theorem tradeoff {u v ε : ℝ} (h : ε ≤ u+v) (hv : v ≤ ε/2) :
    ε/2 ≤ u := by linarith

/-- The union of the edge sets of a maximal packing is a transversal.
    If every transversal costs at least a, there are at least a / C(k,2)
    members. Here 'remaining' means a clique survives the deleted edges. -/
theorem edge_packing {ι E : Type*} [DecidableEq E]
    (P : Finset ι) (edges : ι → Finset E) (remaining : Finset E → Prop)
    (a k : ℕ) (hc : ∀ i ∈ P, (edges i).card ≤ C k)
    (hmax : ¬ remaining (P.biUnion edges))
    (h : ∀ S : Finset E, S.card < a → remaining S) :
    a ≤ C k * P.card := by
  have ht : a ≤ (P.biUnion edges).card := le_of_not_gt (fun hlt =>
    hmax (h _ hlt))
  calc
    a ≤ (P.biUnion edges).card := ht
    _ ≤ ∑ i ∈ P, (edges i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ P, C k := sum_le_sum hc
    _ = C k * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Upper bound on the total charge sent to low-load graph edges. -/
theorem low_load {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (K t n r c : ℝ) (ht : 0 < t) (hr : 0 < r) (hn : 0 ≤ n)
    (hc : 0 ≤ c) (hs : 2*t*S.card ≤ K*n^2)
    (h : ∀ i ∈ S, w i ≤ c*n*t/r^2) :
    2*r^2*(∑ i ∈ S, w i) ≤ c*K*n^3 := by
  have h1 := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at h1
  calc
    _ ≤ 2*r^2*((S.card:ℝ)*(c*n*t/r^2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c*n*(2*t*S.card) := by field_simp
    _ ≤ c*n*(K*n^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = c*K*n^3 := by ring

end Edges161

#print axioms Edges161.alteration
#print axioms Edges161.pattern
#print axioms Edges161.moment
#print axioms Edges161.cross
#print axioms Edges161.remainder
#print axioms Edges161.constants
#print axioms Edges161.peel
#print axioms Edges161.size
#print axioms Edges161.short_labels
#print axioms Edges161.exchange
#print axioms Edges161.labels
#print axioms Edges161.tradeoff
#print axioms Edges161.edge_packing
#print axioms Edges161.low_load
