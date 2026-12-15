import Extraction

/-!
# Separation of branches in a trace

In a family with small pair intersections and no short loose cycle, a
path whose consecutive labels differ has disjoint non-neighbours. Paths
starting at a common hyperedge and leaving by different labels can be
joined, so their endpoints are disjoint too.
-/

namespace Erdos77Bounds

open Finset

variable {V : Type*} [DecidableEq V]

/-- The pair and short-cycle exclusions for a family of hyperedges P. -/
structure TraceSparse (P : Finset V → Prop) (L : ℕ) : Prop where
  pair : ∀ A B, P A → P B → A ≠ B → (A ∩ B).card ≤ 1
  cycle : ∀ (d : ℕ) (F : ℕ → Finset V) (u : ℕ → V) (v : V),
    d + 1 ≤ L → (∀ j, j ≤ d → P (F j)) → ¬ LooseCycle d F u v

/-- A path with no immediate repetition of a connecting label. -/
structure TracePath (P : Finset V → Prop) (n : ℕ) (F : ℕ → Finset V) (u : ℕ → V) :
    Prop where
  valid : ∀ j, j ≤ n → P (F j)
  adj : ∀ j, j < n → F j ∩ F (j+1) = {u j}
  diff : ∀ j, j+1 < n → u j ≠ u (j+1)

/-- A nonempty path from R to T, leaving R by label x. -/
def TraceRoute (P : Finset V → Prop) (R T : Finset V) (x : V) (n : ℕ) : Prop :=
  ∃ (F : ℕ → Finset V) (u : ℕ → V),
    TracePath P n F u ∧ 0 < n ∧ F 0 = R ∧ F n = T ∧ u 0 = x

variable {P : Finset V → Prop} {L n m : ℕ} {F G : ℕ → Finset V} {u v : ℕ → V}
  {R T A B : Finset V} {x y : V}

theorem TracePath.disjoint_ends (h : TracePath P n F u) (hs : TraceSparse P L)
    (hlen : n+1 ≤ L) (hn : 1 < n) : Disjoint (F 0) (F n) := by
  by_contra hhit
  obtain ⟨a, d, z, had, hcyc⟩ := extract_loose_cycle F u h.adj h.diff
    (fun i j hi hj => hs.pair _ _ (h.valid i hi) (h.valid j hj))
    ⟨0, n, hn, le_rfl, not_disjoint_iff_nonempty_inter.mp hhit⟩
  exact hs.cycle d (fun i => F (a+i)) (fun i => u (a+i)) z
    (by omega) (fun j hj => h.valid (a+j) (by omega)) hcyc

theorem TraceRoute.direct (hr : P R) (ht : P T) (h : R ∩ T = {x}) :
    TraceRoute P R T x 1 := by
  let F : ℕ → Finset V := fun j => if j = 0 then R else T
  refine ⟨F, fun _ => x, ⟨?_, ?_, ?_⟩, by decide, rfl, rfl, rfl⟩
  · intro j _
    unfold F
    split <;> assumption
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact h
  · intro j hj
    omega

theorem TraceRoute.cons (h : TraceRoute P A T y n) (hr : P R)
    (ha : R ∩ A = {x}) (hne : x ≠ y) : TraceRoute P R T x (n+1) := by
  obtain ⟨F, u, hp, hn, rfl, rfl, rfl⟩ := h
  let G : ℕ → Finset V := fun j => Nat.casesOn j R F
  let v : ℕ → V := fun j => Nat.casesOn j x u
  refine ⟨G, v, ⟨?_, ?_, ?_⟩, Nat.succ_pos _, rfl, rfl, rfl⟩
  · intro j hj
    cases j with
    | zero => exact hr
    | succ j => exact hp.valid j (by omega)
  · intro j hj
    cases j with
    | zero => exact ha
    | succ j => exact hp.adj j (by omega)
  · intro j hj
    cases j with
    | zero => exact hne
    | succ j => exact hp.diff j (by omega)

theorem TraceRoute.disjoint_start (h : TraceRoute P R T x n)
    (hs : TraceSparse P L) (hlen : n+1 ≤ L) (hn : 1 < n) : Disjoint R T := by
  obtain ⟨F, u, hp, _, rfl, rfl, _⟩ := h
  exact hp.disjoint_ends hs hlen hn

/-- Reverse the first path and continue along the second, with the
common initial hyperedge occurring only once. -/
private theorem tracePath_join (hf : TracePath P n F u) (hg : TracePath P m G v)
    (h0 : F 0 = G 0) (hne : u 0 ≠ v 0) :
    TracePath P (n+m) (fun j => if j < n then F (n-j) else G (j-n))
      (fun j => if j < n then u (n-(j+1)) else v (j-n)) := by
  constructor
  · intro j hj
    split
    · exact hf.valid _ (by omega)
    · exact hg.valid _ (by omega)
  · intro j hj
    by_cases hjn : j < n
    · rw [if_pos hjn, if_pos hjn]
      have e : (if j+1 < n then F (n-(j+1)) else G (j+1-n)) = F (n-(j+1)) := by
        split
        · rfl
        · rw [show j+1-n = 0 by omega, show n-(j+1) = 0 by omega, h0]
      rw [e, inter_comm, show n-j = n-(j+1)+1 by omega]
      exact hf.adj _ (by omega)
    · rw [if_neg hjn, if_neg hjn, if_neg (by omega : ¬ j+1 < n),
        show j+1-n = j-n+1 by omega]
      exact hg.adj _ (by omega)
  · intro j hj
    by_cases hjn : j < n
    · rw [if_pos hjn]
      by_cases hsucc : j+1 < n
      · rw [if_pos hsucc, show n-(j+1) = n-(j+1+1)+1 by omega]
        exact (hf.diff _ (by omega)).symm
      · rw [if_neg hsucc, show j+1-n = 0 by omega, show n-(j+1) = 0 by omega]
        exact hne
    · rw [if_neg hjn, if_neg (by omega : ¬ j+1 < n), show j+1-n = j-n+1 by omega]
      exact hg.diff _ (by omega)

/-- The endpoints of distinct branches cannot meet. -/
theorem TraceRoute.separate (ha : TraceRoute P R A x n) (hb : TraceRoute P R B y m)
    (hne : x ≠ y) (hs : TraceSparse P L) (hlen : n+m+1 ≤ L) : Disjoint A B := by
  obtain ⟨F, u, hf, hn, hF, rfl, rfl⟩ := ha
  obtain ⟨G, v, hg, hm, hG, rfl, rfl⟩ := hb
  have hp := tracePath_join hf hg (hF.trans hG.symm) hne
  have h := hp.disjoint_ends hs hlen (by omega)
  simpa [hn, show ¬ n+m < n by omega] using h

end Erdos77Bounds

#print axioms Erdos77Bounds.TraceRoute.separate
