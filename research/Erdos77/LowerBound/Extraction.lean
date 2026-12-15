import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Function
import Mathlib.Order.Interval.Set.Defs

/-!
# Extracting a loose cycle from a trace path

The cliques along the path are indexed from 0 through n. The variable
shared by cliques i and i+1 has label u i. A non-adjacent intersection
yields a loose cycle by selecting a shortest intersecting subpath.
-/

namespace Erdos77Bounds

open Finset

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- A loose cycle of length n+1, with closing label v and all other
labels listed in path order. -/
structure LooseCycle (n : ℕ) (F : ℕ → Finset V) (u : ℕ → V) (v : V) : Prop where
  length : 2 ≤ n
  distinct : Set.InjOn F (Set.Iic n)
  consecutive : ∀ i, i < n → F i ∩ F (i+1) = {u i}
  closing : F 0 ∩ F n = {v}
  labels : Set.InjOn u (Set.Iio n)
  last_label : ∀ i, i < n → u i ≠ v
  no_chord : ∀ i j, i + 1 < j → j ≤ n → (i ≠ 0 ∨ j ≠ n) → Disjoint (F i) (F j)

/-- The shortest intersecting subpath is a loose cycle. We allow repeated
cliques in the original trace. Even in a triangle the closing label must
be different from the other two, since consecutive labels differ. -/
theorem loose_cycle_of_chordless_path (hn : 2 ≤ n) (F : ℕ → Finset V) (u : ℕ → V)
    (hadj : ∀ i, i < n → F i ∩ F (i+1) = {u i})
    (hne : ∀ i, i+1 < n → u i ≠ u (i+1))
    (hpair : ∀ i j, i ≤ n → j ≤ n → F i ≠ F j → (F i ∩ F j).card ≤ 1)
    (hend : (F 0 ∩ F n).Nonempty)
    (hfar : ∀ i j, i+1 < j → j ≤ n → (i ≠ 0 ∨ j ≠ n) → Disjoint (F i) (F j)) :
    ∃ v, LooseCycle n F u v := by
  have hu (i : ℕ) (hi : i < n) : u i ∈ F i ∧ u i ∈ F (i+1) :=
    mem_inter.mp ((eq_singleton_iff_unique_mem.mp (hadj i hi)).1)
  have unique (i : ℕ) (hi : i < n) (v : V) (hl : v ∈ F i) (hr : v ∈ F (i+1)) :
      v = u i :=
    (eq_singleton_iff_unique_mem.mp (hadj i hi)).2 v (mem_inter.mpr ⟨hl, hr⟩)
  have u_ne (i j : ℕ) (hij : i < j) (hj : j < n) : u i ≠ u j := by
    by_cases h : j = i+1
    · subst j
      exact hne i hj
    intro heq
    have hdis := hfar i j (by omega) hj.le (.inr hj.ne)
    exact disjoint_left.mp hdis (hu i (by omega)).1 (heq.symm ▸ (hu j hj).1)
  have last_ne (v : V) (h0 : v ∈ F 0) (hn' : v ∈ F n)
      (i : ℕ) (hi : i < n) : u i ≠ v := by
    intro heq
    have hleft : v ∈ F i := heq ▸ (hu i hi).1
    have hright : v ∈ F (i+1) := heq ▸ (hu i hi).2
    by_cases h : 1 < i
    · exact disjoint_left.mp (hfar 0 i h hi.le (.inr hi.ne)) h0 hleft
    by_cases h' : 2 < n
    · by_cases hi0 : i = 0
      · subst i
        exact disjoint_left.mp (hfar 1 n h' le_rfl (.inl (by decide))) hright hn'
      · exact disjoint_left.mp
          (hfar 0 (i+1) (by omega) (by omega) (.inr (by omega))) h0 hright
    have h1 : v ∈ F 1 := by
      rcases show i = 0 ∨ i = 1 by omega with hi0 | hi1
      · subst i
        exact hright
      · subst i
        exact hleft
    have h2 : v ∈ F 2 := (show n = 2 by omega) ▸ hn'
    exact hne 0 (by omega)
      ((unique 0 (by omega) v h0 h1).symm.trans (unique 1 (by omega) v h1 h2))
  obtain ⟨v, hv⟩ := hend
  obtain ⟨hv0, hvn⟩ := mem_inter.mp hv
  have end_ne : F 0 ≠ F n := by
    intro heq
    have h0 := (hu 0 (by omega)).1
    exact last_ne (u 0) h0 (heq ▸ h0) 0 (by omega) rfl
  have F_ne (i j : ℕ) (hij : i < j) (hj : j ≤ n) : F i ≠ F j := by
    have hi : i < n := by omega
    intro heq
    by_cases h : j = i + 1
    · subst j
      by_cases hi0 : i = 0
      · subst i
        exact last_ne v hv0 hvn 0 hi (unique 0 hi v hv0 (heq ▸ hv0)).symm
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have h' := (hu a (by omega)).2
        exact hne a hi (unique (a+1) hi (u a) h' (heq ▸ h'))
    by_cases he : i = 0 ∧ j = n
    · exact end_ne (by simpa only [he.1, he.2] using heq)
    have hdis := hfar i j (by omega) hj (by omega)
    have h' := (hu i hi).1
    exact disjoint_left.mp hdis h' (heq ▸ h')
  refine ⟨v, hn, ?_, hadj, ?_, ?_, last_ne v hv0 hvn, hfar⟩
  · intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (F_ne i j h hj e).elim
    · exact h
    · exact (F_ne j i h hi e.symm).elim
  · exact eq_singleton_iff_unique_mem.mpr ⟨hv, fun x hx =>
      card_le_one.mp (hpair 0 n (Nat.zero_le _) le_rfl end_ne) x hx v hv⟩
  · intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (u_ne i j h hj e).elim
    · exact h
    · exact (u_ne j i h hi e.symm).elim

/-- Any path of a trace with intersecting non-neighbours contains a
contiguous loose cycle. Its length is at most the path's vertex count. -/
theorem extract_loose_cycle (F : ℕ → Finset V) (u : ℕ → V)
    (hadj : ∀ i, i < n → F i ∩ F (i+1) = {u i})
    (hne : ∀ i, i+1 < n → u i ≠ u (i+1))
    (hpair : ∀ i j, i ≤ n → j ≤ n → F i ≠ F j → (F i ∩ F j).card ≤ 1)
    (hhit : ∃ i j, i+1 < j ∧ j ≤ n ∧ (F i ∩ F j).Nonempty) :
    ∃ a d v, a+d ≤ n ∧ LooseCycle d (fun i => F (a+i)) (fun i => u (a+i)) v := by
  classical
  let P (d : ℕ) := 2 ≤ d ∧ ∃ a, a+d ≤ n ∧ (F a ∩ F (a+d)).Nonempty
  have hP : ∃ d, P d := by
    obtain ⟨i, j, hij, hj, h⟩ := hhit
    exact ⟨j-i, by omega, i, by omega, by rwa [Nat.add_sub_of_le (by omega : i ≤ j)]⟩
  let d := Nat.find hP
  obtain ⟨hd, a, ha, hend⟩ : P d := Nat.find_spec hP
  have hcyc : ∃ v, LooseCycle d (fun i => F (a+i)) (fun i => u (a+i)) v := by
    refine loose_cycle_of_chordless_path hd _ _ ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simpa only [Nat.add_assoc] using hadj (a+i) (by omega)
    · intro i hi
      simpa only [Nat.add_assoc] using hne (a+i) (by omega)
    · intro i j hi hj
      exact hpair (a+i) (a+j) (by omega) (by omega)
    · exact hend
    · intro i j hij hj hne'
      by_contra h
      have h' : P (j-i) := by
        refine ⟨by omega, a+i, by omega, ?_⟩
        rw [show a+i+(j-i) = a+j by omega]
        exact not_disjoint_iff_nonempty_inter.mp h
      exact Nat.find_min hP (show j-i < d by omega) h'
  obtain ⟨v, hv⟩ := hcyc
  exact ⟨a, d, v, ha, hv⟩

end Erdos77Bounds
