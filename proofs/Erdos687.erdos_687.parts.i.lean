import FormalConjectures.ErdosProblems.«687»

/-!
# A finite random-walk estimate for prime residue coverings

For x ≥ 3 the function F defined below satisfies |F(x) − Y(x)| ≤ 2.
In particular F is asymptotically equivalent to Y. The calculation uses x,
the primes up to x and residue counts of finite patterns.
It involves no optimization over coverings.

This is an analytic comparison. The computation grows very rapidly.
It leaves open the order of growth in familiar functions of x and
does not establish the conjectured almost-linear upper bound.

The proof interprets a local-product recursion as the total surviving
mass of a simple symmetric walk. At each integer coprime to the
primorial, the walker is killed with probability one half before
stepping. The walker can cross those sites. Two sine barriers give
bounds at every time t. An exponential-polynomial bound on the length
of a covered interval gives a sufficient observation time in advance.
-/

namespace PrimeWalk
open Finset Real
noncomputable section

/-- The local factor at p counts the residues missed by a finite pattern. -/
def factors (x : ℕ) (s : Finset ℕ) : ℝ :=
  ((∏ p ∈ x.primesLE, (p - (s.image (fun j => j % p)).card) : ℕ) : ℝ)

/-- A finite recursion on prime pattern counts. Each step averages the
two possible directions and subtracts half the contribution with one
additional marked point. This definition requires neither shifts over a
primorial period nor a search over coverings. -/
def response (x : ℕ) : ℕ → ℕ → Finset ℕ → ℝ
  | 0, _, s => factors x s
  | t+1, a, s =>
    (response x t a s + response x t (a+2) s) / 2 -
    (response x t a (insert (a+t+1) s) +
      response x t (a+2) (insert (a+t+1) s)) / 4

/-- The observation time is fixed in advance from the number of primes. -/
def horizon (x : ℕ) : ℕ := (2 ^ x.primeCounting + 3)^3 * (4*x + 4)

/-- Read off a length from the decay per step of the total surviving mass. -/
def estimate (x : ℕ) : ℝ :=
  π / arccos ((response x (horizon x) 0 ∅) ^ ((horizon x : ℝ)⁻¹)) - 2

end
end PrimeWalk

/-!
# An elementary bound for Erdős 687

One residue per prime gives a product of binomials in roots of unity.
Expanding the product yields at most `2 ^ x.primeCounting` geometric
sequences. An elementary recurrence bounds the initial run of zeros.
-/

namespace PrimeWalk

open Finset

/-- Eliminate one base at a time. This works even for repeated bases. -/
private theorem geometric_sum_vanishes {ι : Type*} (s : Finset ι) (r c : ι → ℂ)
    (h : ∀ n < s.card, ∑ i ∈ s, r i ^ (n + 1) * c i = 0) :
    ∀ n : ℕ, ∑ i ∈ s, r i ^ (n + 1) * c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    let d := fun i => (r i - r a) * c i
    have recEq (n : ℕ) :
        (∑ i ∈ insert a s, r i ^ (n + 1 + 1) * c i) -
            r a * (∑ i ∈ insert a s, r i ^ (n + 1) * c i) =
            ∑ i ∈ s, r i ^ (n + 1) * d i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha]
      have cancel : r a ^ (n + 1 + 1) * c a - r a * (r a ^ (n + 1) * c a) = 0 := by
        rw [pow_succ]
        ring
      rw [cancel, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      unfold d
      ring
    rw [Finset.card_insert_of_notMem ha] at h
    have hd : ∀ n < s.card, ∑ i ∈ s, r i ^ (n + 1) * d i = 0 := by
      intro n hn
      rw [← recEq n, h (n + 1) (by omega), h n (by omega), mul_zero, sub_zero]
    intro n
    induction n with
    | zero => exact h 0 (by omega)
    | succ n hn =>
      have hz := (recEq n).trans (ih d hd n)
      rw [hn, mul_zero, sub_zero] at hz
      exact hz

/-- An interval covered by one residue for each prime up to `x` has length
strictly less than `2 ^ x.primeCounting`. -/
theorem lt_two_pow_primeCounting_of_isCoveredByResidues {x y : ℕ}
    (h : Green46.IsCoveredByResidues x y) : y < 2 ^ x.primeCounting := by
  obtain ⟨a, ha⟩ := h
  by_contra! hy
  let z := fun p : ℕ => Complex.exp (2 * Real.pi * Complex.I / p)
  have hz (p : ℕ) (hp : p.Prime) (n : ℕ) :
      z p ^ n = z p ^ a p ↔ n ≡ a p [MOD p] := by
    have hprim : IsPrimitiveRoot (z p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    rw [(hprim.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq, ← hprim.eq_orderOf]
  let r := fun t : Finset ℕ => ∏ p ∈ t, z p
  let c := fun t : Finset ℕ => ∏ p ∈ x.primesLE \ t, -(z p ^ a p)
  have vanishes (n : ℕ) :
      (∑ t ∈ x.primesLE.powerset, r t ^ n * c t = 0) ↔
      ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p] := by
    have expand : (∏ p ∈ x.primesLE, (z p ^ n - z p ^ a p)) =
        ∑ t ∈ x.primesLE.powerset, r t ^ n * c t := by
      simp only [sub_eq_add_neg, Finset.prod_add, r, c, Finset.prod_pow]
    rw [← expand, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact ⟨p, hle, hprime, (hz p hprime n).mp (sub_eq_zero.mp he)⟩
    · rintro ⟨p, hle, hprime, hm⟩
      exact ⟨p, Nat.mem_primesLE.mpr ⟨hle, hprime⟩, sub_eq_zero.mpr ((hz p hprime n).mpr hm)⟩
  have init : ∀ n < x.primesLE.powerset.card,
      ∑ t ∈ x.primesLE.powerset, r t ^ (n + 1) * c t = 0 := by
    intro n hn
    rw [Finset.card_powerset, Nat.primesLE_card_eq_primeCounting] at hn
    exact (vanishes _).mpr (ha (n + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have impossible : Green46.IsCoveredByResidues x (primorial x) := by
    refine ⟨a, fun n hn => ?_⟩
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hzero := geometric_sum_vanishes _ r c init (n - 1)
    rw [Nat.sub_add_cancel hn1] at hzero
    exact (vanishes n).mp hzero
  exact (lt_irrefl _) (Erdos687.lt_primorial_of_isCoveredByResidues impossible)

theorem Y_lt_two_pow_primeCounting (x : ℕ) : Erdos687.Y x < 2 ^ x.primeCounting := by
  have bdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
    ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  apply lt_two_pow_primeCounting_of_isCoveredByResidues
  exact Nat.sSup_mem (s := {y : ℕ | Green46.IsCoveredByResidues x y})
    ⟨0, fun _ => 0, fun m hm => by simp at hm⟩ bdd

end PrimeWalk

namespace PrimeWalk

private theorem bounded_cover (x : ℕ) :
    BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} :=
  ⟨primorial x, fun _ h ↦ (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩

private theorem optimal_cover (x : ℕ) :
    Green46.IsCoveredByResidues x (Erdos687.Y x) := by
  have h0 : Green46.IsCoveredByResidues x 0 := by
    refine ⟨fun _ ↦ 0, fun i hi ↦ ?_⟩
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    omega
  exact Nat.sSup_mem ⟨0, h0⟩ (bounded_cover x)

theorem lt_period (x : ℕ) : Erdos687.Y x < primorial x :=
  Erdos687.lt_primorial_of_isCoveredByResidues (optimal_cover x)

theorem rough (x a : ℕ) :
    ∃ j : ℕ, j ≤ Erdos687.Y x ∧ (a+j).Coprime (primorial x) := by
  by_contra h
  have hcover : Green46.IsCoveredByResidues x (Erdos687.Y x + 1) := by
    let c := a * primorial x - a
    have hc : a + c = a * primorial x :=
      Nat.add_sub_of_le (Nat.le_mul_of_pos_right a (primorial_pos x))
    refine ⟨fun _ ↦ c + 1, fun m hm ↦ ?_⟩
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
    have hbad : ¬(a + (m-1)).Coprime (primorial x) :=
      fun hh ↦ h ⟨m-1, by omega, hh⟩
    obtain ⟨p, hp, hd, hx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    refine ⟨p, hp.dvd_primorial_iff.mp hx, hp, Nat.ModEq.add_left_cancel' a ?_⟩
    have hd' : p ∣ a + c := hc.symm ▸ dvd_mul_of_dvd_right hx a
    have he : a + (m-1) ≡ a + c [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hd').symm
    rw [show a + m = a + (m-1) + 1 by omega, ← Nat.add_assoc a c 1]
    exact he.add_right 1
  exact (Nat.not_succ_le_self _) (le_csSup (bounded_cover x) hcover)

theorem block (x b : ℕ) :
    ∃ a : ℕ, b ≤ a ∧ ∀ i : ℕ, 1 ≤ i → i ≤ Erdos687.Y x →
      ¬ (a+i).Coprime (primorial x) := by
  obtain ⟨f, hf⟩ := optimal_cover x
  let s := (Finset.range (x + 1)).filter Nat.Prime
  have hprime (p : ℕ) (hp : p ∈ s) : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hnz : ∀ p ∈ s, id p ≠ 0 := fun p hp ↦ (hprime p hp).ne_zero
  have hpair : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hne ↦ (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne
  let r := Nat.chineseRemainderOfFinset f id s hnz hpair
  have hr : (r : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hnz hpair
  let a := (b + 1) * primorial x - (r : ℕ)
  have hb : b + (r : ℕ) ≤ (b + 1) * primorial x := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right b (primorial_pos x)) hr.le
  have ha : a + (r : ℕ) = (b + 1) * primorial x := Nat.sub_add_cancel (by omega)
  refine ⟨a, by omega, fun i hi hiy ↦ ?_⟩
  obtain ⟨p, hpx, hp, hmod⟩ := hf i (Finset.mem_Icc.mpr ⟨hi, hiy⟩)
  have hps : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpx), hp⟩
  have hdiv := hp.dvd_primorial_iff.mpr hpx
  refine Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, ?_, hdiv⟩
  have he : i ≡ (r : ℕ) [MOD p] := hmod.trans (r.2 p hps).symm
  apply ((he.add_left a).dvd_iff (dvd_refl p)).mpr
  rw [ha]
  exact dvd_mul_of_dvd_right hdiv _

theorem linear (x : ℕ) : x - 1 ≤ Erdos687.Y x := by
  obtain ⟨j, hj, hc⟩ := rough x 2
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show 2 + j ≠ 1 by omega)
  have hpx : p ≤ x := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, hp.dvd_primorial_iff.mpr hpx⟩) hc

theorem bracket (x n : ℕ) (hn : Erdos687.Y x ≤ n) :
    ∃ i j : ℕ, i ≤ n ∧ i+j ≤ Erdos687.Y x + 1 ∧
      (n-i).Coprime (primorial x) ∧ (n+j).Coprime (primorial x) := by
  obtain ⟨k, hk, hcop⟩ := rough x (n - Erdos687.Y x)
  let P := fun m : ℕ ↦ m.Coprime (primorial x)
  let l := Nat.findGreatest P n
  have hleft : l ≤ n := Nat.findGreatest_le n
  have hl : P l := Nat.findGreatest_spec (P := P)
    (show n - Erdos687.Y x + k ≤ n by omega) hcop
  obtain ⟨r, hr, hright⟩ := rough x (l+1)
  have hbig : n < l+1+r := by
    by_contra! hsmall
    have := Nat.le_findGreatest (P := P) hsmall hright
    change l+1+r ≤ l at this
    omega
  refine ⟨n-l, l+1+r-n, by omega, by omega, ?_, ?_⟩
  · rw [Nat.sub_sub_self hleft]
    exact hl
  · rw [Nat.add_sub_of_le hbig.le]
    exact hright

end PrimeWalk

namespace PrimeWalk

open Real Finset
noncomputable section

def angle (d : ℕ) : ℝ := π / (d : ℝ)
def rate (d : ℕ) : ℝ := cos (angle d)
def wave (d i : ℕ) : ℝ := sin ((i : ℝ) * angle d)

lemma angle_pos {d : ℕ} (hd : 2 ≤ d) : 0 < angle d := by
  unfold angle
  positivity

lemma angle_le {d : ℕ} (hd : 2 ≤ d) : angle d ≤ π/2 := by
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast hd)

lemma rate_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ rate d := by
  have h := antitoneOn_cos (show angle d ∈ Set.Icc 0 π from
    ⟨(angle_pos hd).le, (angle_le hd).trans (by linarith [pi_pos])⟩)
    (show π/2 ∈ Set.Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩) (angle_le hd)
  simpa [rate] using h

lemma angle_mul {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) * angle d = π := by
  unfold angle
  field_simp

lemma sine_lower {d : ℕ} (hd : 2 ≤ d) : 1 ≤ (d : ℝ) * sin (angle d) := by
  have h := mul_le_sin (angle_pos hd).le (angle_le hd)
  calc
    _ ≤ (d : ℝ) * (2 / π * angle d) := by
      rw [mul_left_comm, angle_mul hd, div_mul_cancel₀ _ pi_pos.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma wave_ge {d i : ℕ} (hi : 1 ≤ i) (hi' : i < d) :
    sin (angle d) ≤ wave d i := by
  have hd : 2 ≤ d := by omega
  have ha := angle_pos hd
  have h1 : angle d ≤ (i : ℝ) * angle d :=
    le_mul_of_one_le_left ha.le (by exact_mod_cast hi)
  have h2 : angle d ≤ π - (i : ℝ) * angle d := by
    have hm := mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ d by exact_mod_cast hi') ha.le
    linarith [angle_mul hd]
  have hn : -(π/2) ≤ angle d := by linarith [pi_pos]
  unfold wave
  by_cases h : (i : ℝ) * angle d ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two hn h h1
  · rw [← Real.sin_pi_sub ((i : ℝ) * angle d)]
    exact sin_le_sin_of_le_of_le_pi_div_two hn (by linarith) h2

lemma wave_rec (d i : ℕ) :
    wave d i + wave d (i+2) = 2 * rate d * wave d (i+1) := by
  unfold wave rate
  push_cast
  rw [sin_add_sin, show ((i : ℝ) * angle d + (i + 2 : ℝ) * angle d) / 2 =
    (i+1 : ℝ) * angle d by ring, show ((i : ℝ) * angle d - (i + 2 : ℝ) * angle d) / 2 =
    -angle d by ring, cos_neg]
  ring

lemma wave_end {d : ℕ} (hd : 2 ≤ d) : wave d d = 0 := by
  rw [wave, angle_mul hd, sin_pi]

lemma wave_two (d : ℕ) : wave d 2 = 2 * rate d * sin (angle d) := by
  simpa [wave] using wave_rec d 0

end
end PrimeWalk

namespace PrimeWalk
open Real Finset
noncomputable section

/-- Survival through t tests from site a+t. A step goes left or right with equal
probability. At a site coprime to the primorial, a fair coin first decides
whether the walk stops. The offset keeps every index in the natural numbers. -/
def heat (x : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, a => (heat x t a + heat x t (a+2)) /
      (if (a+t+1).Coprime (primorial x) then 4 else 2)

/-- Total survival probability over a full period of starting sites. -/
def mass (x t : ℕ) : ℝ := ∑ a ∈ range (primorial x), heat x t a

lemma heat_nn (x t a : ℕ) : 0 ≤ heat x t a := by
  induction t generalizing a with
  | zero => simp [heat]
  | succ t ih =>
    rw [heat]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by split <;> norm_num)

lemma shift (x t a k : ℕ) : heat x t (a + primorial x * k) = heat x t a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [heat, heat, ih, show a + primorial x * k + 2 = a + 2 + primorial x * k by omega, ih,
      show a + primorial x * k + t + 1 = primorial x * k + (a+t+1) by omega]
    simp only [Nat.add_coprime_iff_right (dvd_mul_right (primorial x) k)]

lemma heat_le_mass (x t a : ℕ) : heat x t a ≤ mass x t := by
  have he := shift x t (a % primorial x) (a / primorial x)
  rw [Nat.mod_add_div] at he
  rw [he]
  exact single_le_sum (f := heat x t) (fun i _ => heat_nn x t i)
    (mem_range.mpr (Nat.mod_lt _ (primorial_pos _)))

/-- A walk confined to one interval with no killing gives a lower barrier. -/
lemma lower_wave (x b : ℕ) (hy : 1 ≤ Erdos687.Y x)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ Erdos687.Y x → ¬ (b+i).Coprime (primorial x))
    (t a i : ℕ) (he : a + t = b + i) (hi : i ≤ Erdos687.Y x + 1) :
    rate (Erdos687.Y x+1) ^ t * wave (Erdos687.Y x+1) i ≤ heat x t a := by
  induction t generalizing a i with
  | zero =>
    rw [heat, pow_zero, one_mul]
    exact sin_le_one _
  | succ t ih =>
    by_cases h0 : i = 0
    · subst i
      simpa [wave] using heat_nn x (t+1) a
    by_cases htop : i = Erdos687.Y x + 1
    · rw [htop, wave_end (by omega), mul_zero]
      exact heat_nn _ _ _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h₁ := ih a j (by omega) (by omega)
    have h₂ := ih (a+2) (j+2) (by omega) (by omega)
    have hnc : ¬ (a+t+1).Coprime (primorial x) := by
      rw [show a+t+1 = b+j.succ by omega]
      exact hb _ (by omega) (by omega)
    rw [heat, if_neg hnc, pow_succ]
    have hs := add_le_add h₁ h₂
    rw [← mul_add, wave_rec] at hs
    change _ * wave (Erdos687.Y x+1) (j+1) ≤ _
    linarith only [hs]

theorem mass_lower (x t : ℕ) (hy : 1 ≤ Erdos687.Y x) :
    rate (Erdos687.Y x+1) ^ t ≤ ((Erdos687.Y x+1 : ℕ) : ℝ) * mass x t := by
  obtain ⟨b, hb, h⟩ := block x t
  have hw := lower_wave x b hy h t (b+1-t) 1 (by omega) (by omega)
  have hw' := hw.trans (heat_le_mass _ _ _)
  rw [wave, Nat.cast_one, one_mul] at hw'
  calc
    _ = rate (Erdos687.Y x+1) ^ t * 1 := (mul_one _).symm
    _ ≤ rate (Erdos687.Y x+1) ^ t * (((Erdos687.Y x+1 : ℕ) : ℝ) * sin (angle (Erdos687.Y x+1))) :=
      mul_le_mul_of_nonneg_left (sine_lower (by omega)) (pow_nonneg (rate_nonneg (by omega)) _)
    _ = ((Erdos687.Y x+1 : ℕ) : ℝ) * (rate (Erdos687.Y x+1) ^ t * sin (angle (Erdos687.Y x+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw' (by positivity)

end
end PrimeWalk

namespace PrimeWalk
open Real Finset
noncomputable section

/-- Between two rough sites both sine waves, measured from one site or
the other, are upper barriers. At a rough site use the bound at distance
one on each side. The one-half survival factor pays for the two slopes. -/
lemma upper_wave (x t a i j : ℕ) (ha : Erdos687.Y x < a) (hi : i ≤ a+t)
    (hs : i+j ≤ Erdos687.Y x + 1) (hl : (a+t-i).Coprime (primorial x))
    (hr : (a+t+j).Coprime (primorial x)) :
    heat x t a * sin (angle (Erdos687.Y x+3)) ≤ rate (Erdos687.Y x+3)^t * wave (Erdos687.Y x+3) (i+1) ∧
    heat x t a * sin (angle (Erdos687.Y x+3)) ≤ rate (Erdos687.Y x+3)^t * wave (Erdos687.Y x+3) (j+1) := by
  let d := Erdos687.Y x + 3
  have hd : 2 ≤ d := by unfold d; omega
  induction t generalizing a i j with
  | zero =>
    rw [heat, one_mul, pow_zero, one_mul, one_mul]
    exact ⟨wave_ge (by omega) (by omega), wave_ge (by omega) (by omega)⟩
  | succ t ih =>
    by_cases hc : (a+t+1).Coprime (primorial x)
    · obtain ⟨u, hu, hcu⟩ := rough x (a+t-Erdos687.Y x)
      obtain ⟨v, hv, hcv⟩ := rough x (a+t+2)
      have h₁ := (ih a (Erdos687.Y x-u) 1 ha (by omega) (by omega)
        (by rw [show a+t-(Erdos687.Y x-u) = a+t-Erdos687.Y x+u by omega]; exact hcu) hc).2
      have h₂ := (ih (a+2) 1 v (by omega) (by omega) (by omega)
        (by rw [show a+2+t-1 = a+t+1 by omega]; exact hc)
        (by rw [show a+2+t+v = a+t+2+v by omega]; exact hcv)).1
      rw [wave_two] at h₁ h₂
      have hq : heat x (t+1) a * sin (angle d) ≤ rate d ^ (t+1) * sin (angle d) := by
        rw [heat, if_pos hc, pow_succ]
        unfold d
        linarith only [h₁,h₂]
      have hpow := pow_nonneg (rate_nonneg hd) (t+1)
      exact ⟨hq.trans (mul_le_mul_of_nonneg_left (wave_ge (by omega) (by unfold d; omega)) hpow),
        hq.trans (mul_le_mul_of_nonneg_left (wave_ge (by omega) (by unfold d; omega)) hpow)⟩
    · have hi' : i ≠ 0 := by
        rintro rfl
        exact hc hl
      have hj' : j ≠ 0 := by
        rintro rfl
        exact hc hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
      have h₁ := ih a k (l+2) ha (by omega) (by omega)
        (by rw [show a+t-k = a+t.succ-k.succ by omega]; exact hl)
        (by rw [show a+t+(l+2) = a+t.succ+l.succ by omega]; exact hr)
      have h₂ := ih (a+2) (k+2) l (by omega) (by omega) (by omega)
        (by rw [show a+2+t-(k+2) = a+t.succ-k.succ by omega]; exact hl)
        (by rw [show a+2+t+l = a+t.succ+l.succ by omega]; exact hr)
      rw [heat, if_neg hc, pow_succ]
      constructor
      · have hsum := add_le_add h₁.1 h₂.1
        rw [← mul_add, show k+2+1 = k+1+2 by omega, wave_rec] at hsum
        change _ ≤ _ * wave _ (k+1+1)
        linarith only [hsum]
      · have hsum := add_le_add h₂.2 h₁.2
        rw [← mul_add, show l+2+1 = l+1+2 by omega, wave_rec] at hsum
        change _ ≤ _ * wave _ (l+1+1)
        linarith only [hsum]

lemma point_upper (x t a : ℕ) :
    heat x t a ≤ ((Erdos687.Y x+3 : ℕ) : ℝ) * rate (Erdos687.Y x+3)^t := by
  let b := a + primorial x * 1
  have hb : Erdos687.Y x < b := by unfold b; rw [mul_one]; have := lt_period x; omega
  obtain ⟨i,j,hi,hs,hl,hr⟩ := bracket x (b+t) (by omega)
  have hu := (upper_wave x t b i j hb hi hs hl hr).1
  have he : heat x t b = heat x t a := shift _ _ _ _
  rw [he] at hu
  have h := hu.trans (mul_le_of_le_one_right (pow_nonneg (rate_nonneg (by omega)) _) (sin_le_one _))
  calc
    _ ≤ heat x t a * (((Erdos687.Y x+3 : ℕ) : ℝ) * sin (angle (Erdos687.Y x+3))) :=
      le_mul_of_one_le_right (heat_nn _ _ _) (sine_lower (by omega))
    _ = ((Erdos687.Y x+3 : ℕ) : ℝ) * (heat x t a * sin (angle (Erdos687.Y x+3))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem mass_upper (x t : ℕ) :
    mass x t ≤ (primorial x : ℝ) * ((Erdos687.Y x+3 : ℕ) : ℝ) * rate (Erdos687.Y x+3)^t := by
  unfold mass
  refine (sum_le_sum (s := range (primorial x)) (fun a _ => point_upper x t a)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

end
end PrimeWalk

namespace PrimeWalk

open Real

private theorem rate_step {d B : ℕ} (hd : 2 ≤ d) (hB : d+1 ≤ B) :
    1 / (B : ℝ)^3 ≤ rate (d+1) - rate d := by
  have hd' : 2 ≤ d+1 := by omega
  have dp : 0 < (d : ℝ) := by positivity
  have db : (d : ℝ) + 1 ≤ B := by exact_mod_cast hB
  have db' : (d : ℝ) ≤ B := by linarith
  have hm : angle (d+1) ≤ angle d := by
    apply div_le_div_of_nonneg_left pi_pos.le dp
    exact_mod_cast Nat.le_succ d
  have hsum : 1 / (d : ℝ) ≤ sin ((angle d + angle (d+1)) / 2) := by
    refine le_trans ?_ (mul_le_sin (by linarith [angle_pos hd, angle_pos hd'])
      (by linarith [angle_le hd]))
    calc
      _ = 2 / π * (angle d / 2) := by unfold angle; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [angle_pos hd']) (by positivity)
  have hdiff : 1 / ((d : ℝ) * (d+1)) ≤ sin ((angle d - angle (d+1)) / 2) := by
    refine le_trans (le_of_eq ?_) (mul_le_sin (by linarith)
      (by linarith [angle_le hd, angle_pos hd', pi_pos]))
    unfold angle
    push_cast
    field_simp
    ring
  have hden : (d : ℝ) * ((d : ℝ) * (d + 1)) ≤ (B : ℝ)^3 := by
    rw [pow_succ, sq, mul_assoc]
    exact mul_le_mul db' (mul_le_mul db' db (by positivity) (by positivity))
      (by positivity) (by positivity)
  calc
    _ ≤ 1 / ((d : ℝ) * ((d : ℝ) * (d + 1))) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    _ ≤ 2 * (1 / (d : ℝ)) * (1 / ((d : ℝ) * (d + 1))) := by
      rw [← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith [show 0 < 1 / (d : ℝ) by positivity])
        (by positivity)
    _ ≤ 2 * sin ((angle d + angle (d+1)) / 2) * sin ((angle d - angle (d+1)) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) hdiff
        (by positivity) (mul_nonneg (by norm_num) (le_trans (by positivity) hsum))
    _ = _ := by
      unfold rate
      rw [← neg_sub (cos (angle d)) (cos (angle (d+1))), Real.cos_sub_cos]
      ring

theorem amplify {d B : ℕ} (hd : 2 ≤ d) (hB : d + 1 ≤ B) (r : ℕ) :
    (2 : ℝ)^r * rate d ^ (B^3 * r) ≤ rate (d+1) ^ (B^3 * r) := by
  have bp : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  let q : ℝ := 1 / (B : ℝ)^3
  have hq : 0 ≤ q := by unfold q; positivity
  have htwo : 2 ≤ (1 + q)^(B^3) := by
    refine le_trans (le_of_eq ?_) (one_add_mul_le_pow (show -2 ≤ q by linarith) (B^3))
    unfold q
    push_cast
    field_simp
    ring
  have hr : (1+q) * rate d ≤ rate (d+1) := by
    have h := rate_step hd hB
    change q ≤ _ at h
    have hu : rate d ≤ 1 := cos_le_one _
    linarith [mul_le_mul_of_nonneg_left hu hq]
  have hnon := rate_nonneg hd
  calc
    _ ≤ ((1+q)^(B^3))^r * rate d ^ (B^3 * r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) htwo r)
        (pow_nonneg hnon _)
    _ = ((1+q) * rate d) ^ (B^3 * r) := by rw [← pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) hnon) hr _

end PrimeWalk

namespace PrimeWalk

open Finset

private theorem reverse_mod {x a p : ℕ} (ha : a < primorial x) (hp : p ∈ x.primesLE)
    (j : ℕ) : j ≡ primorial x - a [MOD p] ↔ p ∣ a+j := by
  obtain ⟨hpx, hp'⟩ := Nat.mem_primesLE.mp hp
  have hzero : a + (primorial x - a) ≡ 0 [MOD p] := by
    rw [Nat.add_sub_of_le ha.le]
    exact Nat.modEq_zero_iff_dvd.mpr (hp'.dvd_primorial_iff.mpr hpx)
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ (h.add_left a).trans hzero,
    fun h ↦ Nat.ModEq.add_left_cancel' a (h.trans hzero.symm)⟩

private theorem reverse_unique {x a b : ℕ} (ha : a < primorial x) (hb : b < primorial x)
    (hab : ∀ p ∈ x.primesLE, (primorial x - a) ≡ (primorial x - b) [MOD p]) :
    a = b := by
  have aux {u v : ℕ} (hu : u < primorial x) (hv : v < primorial x) (hle : u ≤ v)
      (h : ∀ p ∈ x.primesLE, (primorial x - u) ≡ (primorial x - v) [MOD p]) :
      u = v := by
    have hd : primorial x ∣ v-u := by
      rw [primorial_eq_prod_primesLE]
      refine prod_primes_dvd _ (fun _ hp ↦ (Nat.prime_of_mem_primesLE hp).prime) ?_
      intro p hp
      have hd' := (Nat.modEq_iff_dvd' (show primorial x - v ≤ primorial x - u by omega)).mp
        (h p hp).symm
      rwa [show primorial x - u - (primorial x - v) = v - u by omega] at hd'
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < v-u) hd
    omega
  rcases le_total a b with h|h
  · exact aux ha hb h hab
  · exact (aux hb ha h (fun p hp ↦ (hab p hp).symm)).symm

theorem local_factors (x : ℕ) (s : Finset ℕ) :
    ((range (primorial x)).filter (fun a => ∀ j ∈ s, (a+j).Coprime (primorial x))).card =
    ∏ p ∈ x.primesLE, (p - (s.image (fun j => j % p)).card) := by
  let allowed (p : ℕ) := range p \ s.image (fun j ↦ j % p)
  let repr : ℕ → (∀ p ∈ x.primesLE, ℕ) := fun a p _ ↦ (primorial x - a) % p
  have good {a : ℕ} (ha : a < primorial x) :
      (∀ j ∈ s, (a+j).Coprime (primorial x)) ↔
      repr a ∈ x.primesLE.pi (β := fun _ ↦ ℕ) allowed := by
    rw [mem_pi]
    constructor
    · intro h p hp
      obtain ⟨hpx, hp'⟩ := Nat.mem_primesLE.mp hp
      refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp'.pos), ?_⟩
      rintro hbad
      obtain ⟨j, hj, he⟩ := mem_image.mp hbad
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp', (reverse_mod ha hp j).mp he, hp'.dvd_primorial_iff.mpr hpx⟩) (h j hj)
    · intro h j hj
      by_contra hbad
      obtain ⟨p, hp, hd, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      have hp' := Nat.mem_primesLE.mpr ⟨hp.dvd_primorial_iff.mp hpP, hp⟩
      exact (mem_sdiff.mp (h p hp')).2
        (mem_image.mpr ⟨j, hj, (reverse_mod ha hp' j).mpr hd⟩)
  trans (x.primesLE.pi (β := fun _ ↦ ℕ) allowed).card
  · refine card_bij (fun a _ ↦ repr a) ?_ ?_ ?_
    · intro a ha
      exact (good (mem_range.mp (mem_filter.mp ha).1)).mp (mem_filter.mp ha).2
    · intro a ha b hb he
      refine reverse_unique (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp hb).1) fun p hp ↦ ?_
      exact congrArg (fun f : ∀ p ∈ x.primesLE, ℕ ↦ f p hp) he
    · intro f hf
      have hf' (p : ℕ) (hp : p ∈ x.primesLE) : f p hp < p :=
        mem_range.mp (mem_sdiff.mp (mem_pi.mp hf p hp)).1
      let t (p : ℕ) := if h : p ∈ x.primesLE then p - f p h else 0
      have hnz : ∀ p ∈ x.primesLE, id p ≠ 0 :=
        fun _ hp ↦ (Nat.prime_of_mem_primesLE hp).ne_zero
      have hpair : Set.Pairwise (x.primesLE : Set ℕ) (Function.onFun Nat.Coprime id) :=
        fun _ hp _ hq hne ↦ (Nat.coprime_primes
          (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne
      let a := Nat.chineseRemainderOfFinset t id x.primesLE hnz hpair
      have ha : (a : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ hnz hpair
      have he : repr a = f := by
        funext p hp
        have hcrt : (a : ℕ) ≡ p - f p hp [MOD p] := by
          simpa only [t, dif_pos hp, id_eq] using a.2 p hp
        have hd : p ∣ (a : ℕ) + f p hp := by
          apply ((hcrt.add_right (f p hp)).dvd_iff (dvd_refl p)).mpr
          rw [Nat.sub_add_cancel (hf' p hp).le]
        exact Nat.mod_eq_of_modEq ((reverse_mod ha hp _).mpr hd).symm (hf' p hp)
      exact ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, (good ha).mpr (he.symm ▸ hf)⟩, he⟩
  · rw [card_pi]
    refine prod_congr rfl fun p hp ↦ ?_
    have hsub : s.image (fun j ↦ j % p) ⊆ range p := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ (Nat.prime_of_mem_primesLE hp).pos)
    unfold allowed
    rw [card_sdiff_of_subset hsub, card_range]

end PrimeWalk

namespace PrimeWalk
open Finset
noncomputable section

def active (x : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range (primorial x)).filter (fun b => ∀ j ∈ s, (b+j).Coprime (primorial x))

lemma active_insert (x j : ℕ) (s : Finset ℕ) :
    active x (insert j s) =
      (active x s).filter (fun b => (b+j).Coprime (primorial x)) := by
  ext b
  simp [active, and_left_comm, and_comm]

theorem response_eq
    (x t a : ℕ) (s : Finset ℕ) :
    response x t a s = ∑ b ∈ active x s, heat x t (b+a) := by
  induction t generalizing a s with
  | zero => simp [response, factors, heat, active, local_factors]
  | succ t ih =>
    rw [response, ih, ih, ih, ih, active_insert, sum_filter, sum_filter,
      ← sum_add_distrib, ← sum_add_distrib, div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [heat, show b + a + t + 1 = b + (a+t+1) by omega, ← Nat.add_assoc b a 2]
    split <;> ring

theorem euler_mass
    (x t : ℕ) : response x t 0 ∅ = mass x t := by
  rw [response_eq]
  simp [active, mass]

end
end PrimeWalk

namespace PrimeWalk
open Real Finset Filter Asymptotics
noncomputable section

lemma prefactors (x : ℕ) :
    ((Erdos687.Y x+1 : ℕ) : ℝ) ≤ 2^(4*x+4) ∧
    (primorial x : ℝ) * ((Erdos687.Y x+3 : ℕ) : ℝ) ≤ 2^(4*x+4) := by
  have h := lt_period x
  have hp := primorial_le_four_pow x
  have hp' : 1 ≤ (4 : ℕ)^x := Nat.one_le_pow _ _ (by decide)
  have hu : primorial x ≤ 4^(x+1) := by rw [pow_succ]; omega
  have hv : Erdos687.Y x + 3 ≤ 4^(x+1) := by rw [pow_succ]; omega
  have he : (4 : ℕ)^(x+1) * 4^(x+1) = 2^(4*x+4) := by
    rw [← pow_add, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    congr 1
    omega
  have h2 : primorial x * (Erdos687.Y x+3) ≤ 2^(4*x+4) := he ▸ Nat.mul_le_mul hu hv
  have h1 : Erdos687.Y x+1 ≤ 2^(4*x+4) :=
    (show Erdos687.Y x + 1 ≤ primorial x from h).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans h2)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Uniform, finite-time bounds before inverting the decay rate. -/
theorem compare_mass (x : ℕ) (hx : 3 ≤ x) :
    rate (Erdos687.Y x) ^ horizon x ≤ mass x (horizon x) ∧
    mass x (horizon x) ≤ rate (Erdos687.Y x+4) ^ horizon x := by
  have hy : 2 ≤ Erdos687.Y x := by have := linear x; omega
  have hb := Y_lt_two_pow_primeCounting x
  have hm : 0 ≤ mass x (horizon x) := (heat_nn x _ 0).trans (heat_le_mass x _ 0)
  obtain ⟨hl, hu⟩ := prefactors x
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)^(4*x+4) by positivity)
    calc
      _ ≤ rate (Erdos687.Y x + 1) ^ horizon x :=
        amplify (B := 2 ^ x.primeCounting + 3) hy (by omega) _
      _ ≤ _ := (mass_lower x _ (by omega)).trans (mul_le_mul_of_nonneg_right hl hm)
  · calc
      _ ≤ _ := mass_upper x _
      _ ≤ (2 : ℝ)^(4*x+4) * rate (Erdos687.Y x+3) ^ horizon x :=
        mul_le_mul_of_nonneg_right hu (pow_nonneg (rate_nonneg (by omega)) _)
      _ ≤ _ := amplify (d := Erdos687.Y x+3) (B := 2 ^ x.primeCounting + 3) (by omega) (by omega) _

lemma inverse_rate {d : ℕ} (hd : 2 ≤ d) :
    arccos (rate d) = angle d := by
  exact Real.arccos_cos (angle_pos hd).le (by linarith [angle_le hd, pi_pos])

/-- The estimate is within two of the maximal covered length. -/
theorem accuracy (x : ℕ) (hx : 3 ≤ x) : |estimate x - (Erdos687.Y x : ℝ)| ≤ 2 := by
  have hy : 2 ≤ Erdos687.Y x := by have := linear x; omega
  have hy' : 2 ≤ Erdos687.Y x + 4 := by omega
  have ht : horizon x ≠ 0 := by unfold horizon; positivity
  obtain ⟨hl, hu⟩ := compare_mass x hx
  let a := arccos ((mass x (horizon x)) ^ ((horizon x : ℝ)⁻¹))
  have h₁ : a ≤ angle (Erdos687.Y x) := by
    rw [← inverse_rate hy]
    apply antitone_arccos
    have h := Real.rpow_le_rpow (pow_nonneg (rate_nonneg hy) _) hl
      (show 0 ≤ (horizon x : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (rate_nonneg hy) ht] at h
  have h₂ : angle (Erdos687.Y x+4) ≤ a := by
    rw [← inverse_rate hy']
    apply antitone_arccos
    have h := Real.rpow_le_rpow ((pow_nonneg (rate_nonneg hy) _).trans hl) hu
      (show 0 ≤ (horizon x : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (rate_nonneg hy') ht] at h
  have ha := (angle_pos hy').trans_le h₂
  have h₃ : (Erdos687.Y x : ℝ) ≤ π / a := by
    apply (le_div_iff₀ ha).mpr
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans_eq (angle_mul hy)
  have h₄ : π / a ≤ ((Erdos687.Y x + 4 : ℕ) : ℝ) := by
    apply (div_le_iff₀ ha).mpr
    exact (angle_mul hy').symm.trans_le (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  push_cast at h₄
  rw [estimate, euler_mass]
  change |π / a - 2 - (Erdos687.Y x : ℝ)| ≤ 2
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄]

theorem equiv : (fun x : ℕ => (Erdos687.Y x : ℝ)) ~[atTop] estimate := by
  apply IsEquivalent.symm
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [eventually_ge_atTop (⌈2/c⌉₊ + 3)] with x hx
  have hy : ⌈2/c⌉₊ ≤ Erdos687.Y x := by have := linear x; omega
  have hc' : 2 / c ≤ (Erdos687.Y x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hy)
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (accuracy x (by omega)).trans ((div_le_iff₀' hc).mp hc')

theorem comparison : (fun x : ℕ => (Erdos687.Y x : ℝ)) =Θ[atTop] estimate := equiv.isTheta

end
end PrimeWalk

noncomputable def OMA.answer : ℕ → ℝ := PrimeWalk.estimate

theorem OMA.solution : Erdos687.erdos_687.parts.i.answer = OMA.answer →
    type_of% @Erdos687.erdos_687.parts.i := by
  intro h
  rw [h]
  exact PrimeWalk.comparison
