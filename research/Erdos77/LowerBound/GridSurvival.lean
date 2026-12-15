import GridProduct

/-!
# Guarded survival on independent grids

The witnesses for failure use only the colours, the free indicators, and
pairwise weak comparisons of weights. Thus the same survival predicate
works when ties occur, and corresponds to the permutation experiment
whenever the scores are distinct.
-/

namespace Erdos77Bounds
open Finset Classical Filter
open scoped Topology
noncomputable section

variable {V ι : Type*} {M : ℕ} {p : ℝ}

private theorem rank_lt_one (u : Fin M) : (u.val : ℝ) / (M + 1 : ℝ) < 1 := by
  apply (div_lt_one (by positivity : 0 < (M : ℝ) + 1)).mpr
  exact (show (u.val : ℝ) < M from by exact_mod_cast u.isLt).trans (by linarith)

theorem gridWeight_free (y : Grid V M) (x : V) : gridWeight y x ≤ 1 ↔ gridFree y x = true := by
  unfold gridWeight
  split
  · rename_i h
    simp only [h, iff_true, add_zero]
    exact (rank_lt_one _).le
  · rename_i h
    apply iff_of_false _ h
    have : 0 ≤ ((gridScore y x).val : ℝ) / (M + 1 : ℝ) := by positivity
    linarith

private theorem rank_cmp (u v : Fin M) (a b : Bool) :
    ((u.val : ℝ) / (M+1 : ℝ) + (if a then 0 else 2) ≤
      (v.val : ℝ) / (M+1 : ℝ) + (if b then 0 else 2)) ↔
      (a = true ∧ b = false) ∨ (a = b ∧ u ≤ v) := by
  have hu := rank_lt_one u
  have hv := rank_lt_one v
  have h₀ : (0 : ℝ) ≤ (u.val : ℝ) / (M+1 : ℝ) := by positivity
  have h₁ : (0 : ℝ) ≤ (v.val : ℝ) / (M+1 : ℝ) := by positivity
  have hh : (u.val : ℝ) / (M+1 : ℝ) ≤ (v.val : ℝ) / (M+1 : ℝ) ↔ u ≤ v := by
    rw [div_le_div_iff_of_pos_right (by positivity : 0 < (M : ℝ) + 1), Nat.cast_le]
    rfl
  cases a <;> cases b <;> simp [hh] <;> linarith

theorem gridWeight_le_draw [Fintype V] (c a : V → Bool) (s : V ↪ Fin M) (x z : V) :
    gridWeight (gridOf c a s) x ≤ gridWeight (gridOf c a s) z ↔
      drawWeight (c,a,gridRanks s) x ≤ drawWeight (c,a,gridRanks s) z := by
  simp only [gridWeight, gridScore, gridFree, gridOf, drawWeight, rank_cmp, gridRanks_le]
  exact rank_cmp (s x) (s z) (a x) (a z)

variable [DecidableEq V]

/-- The guard and both trace restrictions evaluated at arbitrary weights. -/
def guardedData (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)
    (T : Finset V) (c : V → Bool) (w : V → ℝ) : Prop :=
  (¬ HeavyDanger (allowedCliques I E T) E c w 1 D ∧
    TraceSparse (DangerFamily (allowedCliques I E T) E c w 1) H) ∧
  ¬ TerminalTrace (allowedCliques I E T) E c w 1 h ∧
  ¬ LargeTrace (allowedCliques I E T) E c w 1 h

def gridSurvives (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)
    (T : Finset V) (y : Grid V M) : Prop :=
  guardedData I E h D H T (gridColor y) (gridWeight y)

omit [DecidableEq V] in
private theorem labels_congr {E : ι → Finset V} {i : ι}
    {c c' : V → Bool} (hc : ∀ x ∈ E i, c x = c' x) (b : Bool) :
    oppLabels E c i b = oppLabels E c' i b := by
  apply filter_congr
  intro x hx
  rw [hc x hx]

omit [DecidableEq V] in
theorem CanFlip.order_transfer {I J : Finset ι} {E : ι → Finset V} {c c' : V → Bool}
    {w w' : V → ℝ} {p : ℝ} {x : V} {s : ℕ} (hf : CanFlip I E c w p x s)
    (hIJ : I ⊆ J) (hc : ∀ i ∈ I, ∀ x ∈ E i, c x = c' x)
    (ha : ∀ i ∈ I, ∀ x ∈ E i, w x ≤ p ↔ w' x ≤ p)
    (hw : ∀ i ∈ I, ∀ x ∈ E i, ∀ u ∈ E i, w x ≤ w u ↔ w' x ≤ w' u) :
    CanFlip J E c' w' p x s := by
  induction hf with
  | step i b x sizes hi hx hcx hwx hmin _ ih =>
    have hl := labels_congr (hc i hi) b
    rw [hl]
    refine CanFlip.step i b x sizes (hIJ hi) hx ((hc i hi x hx).symm.trans hcx)
      ((ha i hi x hx).mp hwx) ?_ ?_
    · intro u hu hcu
      exact (hw i hi x hx u hu).mp (hmin u hu ((hc i hi u hu).trans hcu))
    · rw [← hl]
      exact ih

theorem guardedData_restrict {I : Finset ι} {E : ι → Finset V} {h D H : ℕ}
    {T U : Finset V} {c c' : V → Bool} {w w' : V → ℝ} (hTU : T ⊆ U)
    (hc : ∀ x ∈ T, c x = c' x) (ha : ∀ x ∈ T, w x ≤ 1 ↔ w' x ≤ 1)
    (hw : ∀ x ∈ T, ∀ z ∈ T, w x ≤ w z ↔ w' x ≤ w' z)
    (hs : guardedData I E h D H U c w) : guardedData I E h D H T c' w' := by
  have hi : allowedCliques I E T ⊆ allowedCliques I E U := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, he.trans hTU⟩
  have hcol (i : ι) (hi : i ∈ allowedCliques I E T) (x : V) (hx : x ∈ E i) :
      c' x = c x := (hc x ((mem_filter.mp hi).2 hx)).symm
  have hfree (i : ι) (hi : i ∈ allowedCliques I E T) (x : V) (hx : x ∈ E i) :
      w' x ≤ 1 ↔ w x ≤ 1 := (ha x ((mem_filter.mp hi).2 hx)).symm
  have hfixed (i : ι) (hi : i ∈ allowedCliques I E T) (x : V) (hx : x ∈ E i) :
      1 < w' x ↔ 1 < w x := by rw [← not_le, ← not_le, hfree i hi x hx]
  have hwt (i : ι) (hi : i ∈ allowedCliques I E T) (x : V) (hx : x ∈ E i)
      (z : V) (hz : z ∈ E i) : w' x ≤ w' z ↔ w x ≤ w z :=
    (hw x ((mem_filter.mp hi).2 hx) z ((mem_filter.mp hi).2 hz)).symm
  have hd (i : ι) (hi : i ∈ allowedCliques I E T) (b : Bool)
      (hd : Dangerous E c' w' 1 i b) : Dangerous E c w 1 i b := by
    intro x hx hwx
    rw [← hcol i hi x hx]
    exact hd x hx ((hfixed i hi x hx).mpr hwx)
  have hf (F : Finset V) (hF : DangerFamily (allowedCliques I E T) E c' w' 1 F) :
      DangerFamily (allowedCliques I E U) E c w 1 F := by
    obtain ⟨i, h, b, hE, hD⟩ := hF
    exact ⟨i, hi h, b, hE, hd i h b hD⟩
  refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rintro ⟨i, hm, b, hD, hN⟩
    apply hs.1.1
    refine ⟨i, hi hm, b, hd i hm b hD, ?_⟩
    have he : (E i).filter (fun x => w' x ≤ 1) =
        (E i).filter (fun x => w x ≤ 1) := filter_congr (hfree i hm)
    rwa [← he]
  · exact fun A B hA hB => hs.1.2.pair A B (hf A hA) (hf B hB)
  · exact fun d F u v hd hF => hs.1.2.cycle d F u v hd (fun j hj => hf _ (hF j hj))
  · rintro ⟨i, hm, b, hch, hterm⟩
    apply hs.2.1
    refine ⟨i, hi hm, b, ?_, ?_⟩
    · rw [← labels_congr (hcol i hm) b]
      intro x hx
      obtain ⟨s, hs, hc⟩ := hch x hx
      exact ⟨s, hs, hc.order_transfer hi hcol hfree hwt⟩
    · intro x hx hcx
      exact (hfixed i hm x hx).mp (hterm x hx ((hcol i hm x hx).trans hcx))
  · rintro ⟨i, hm, b, sizes, hch, hlarge⟩
    apply hs.2.2
    refine ⟨i, hi hm, b, sizes, ?_⟩
    rw [← labels_congr (hcol i hm) b]
    exact ⟨fun x hx => ⟨(hch x hx).1, (hch x hx).2.order_transfer hi hcol hfree hwt⟩, hlarge⟩

theorem gridSurvives_restrict {I : Finset ι} {E : ι → Finset V} {h D H : ℕ}
    {T U : Finset V} {y y' : Grid V M} (hTU : T ⊆ U)
    (hy : ∀ x ∈ T, y x = y' x) (hs : gridSurvives I E h D H U y) :
    gridSurvives I E h D H T y' := by
  have hw (x : V) (hx : x ∈ T) : gridWeight y x = gridWeight y' x := by
    simp only [gridWeight, gridScore, gridFree, hy x hx]
    rfl
  refine guardedData_restrict hTU ?_ ?_ ?_ hs
  · exact fun x hx => congrArg Prod.fst (hy x hx)
  · intro x hx
    rw [hw x hx]
  · intro x hx z hz
    rw [hw x hx, hw z hz]

theorem gridSurvives_local {I : Finset ι} {E : ι → Finset V} {h D H : ℕ}
    {T : Finset V} {y y' : Grid V M} (hy : ∀ x ∈ T, y x = y' x) :
    gridSurvives I E h D H T y ↔ gridSurvives I E h D H T y' :=
  ⟨gridSurvives_restrict Subset.rfl hy,
    gridSurvives_restrict Subset.rfl (fun x hx => (hy x hx).symm)⟩

variable [Fintype V] (I : Finset ι) (E : ι → Finset V) (h D H : ℕ)

theorem gridSurvives_draw (T : Finset V) (c a : V → Bool) (s : V ↪ Fin M) :
    gridSurvives I E h D H T (gridOf c a s) ↔
    survives I E h (guardOn I E D H) T (c,a,gridRanks s) := by
  have hf (x : V) : gridWeight (gridOf c a s) x ≤ 1 ↔
      drawWeight (c,a,gridRanks s) x ≤ 1 := by rw [gridWeight_free, drawWeight_free]; rfl
  exact ⟨fun hs => guardedData_restrict Subset.rfl (fun _ _ => rfl)
      (fun x _ => hf x) (fun x _ z _ => gridWeight_le_draw c a s x z) hs,
    fun hs => guardedData_restrict Subset.rfl (fun _ _ => rfl)
      (fun x _ => (hf x).symm) (fun x _ z _ => (gridWeight_le_draw c a s x z).symm) hs⟩

def gridGuardedMass (I : Finset ι) (E : ι → Finset V) (p : ℝ) (h D H M : ℕ) (T : Finset V) :=
  gridProb p (gridSurvives (M := M) I E h D H T)

theorem gridGuardedMass_error (hp : 0 < p) (hp' : p < 1)
    (hm : 0 < M) (hn : Fintype.card V ≤ M) (T : Finset V) :
    |gridGuardedMass I E p h D H M T - guardedMass I E p h D H T| ≤
      (Fintype.card V : ℝ)^2 / M := by
  unfold guardedMass survivalMass gridGuardedMass
  rw [sum_filter]
  exact gridProb_error hp hp' hm hn _ _ (gridSurvives_draw I E h D H T)

theorem gridGuardedMass_tendsto (hp : 0 < p) (hp' : p < 1) (T : Finset V) :
    Tendsto (fun M => gridGuardedMass I E p h D H M T) atTop
      (𝓝 (guardedMass I E p h D H T)) := by
  unfold guardedMass survivalMass gridGuardedMass
  rw [sum_filter]
  exact gridProb_tendsto hp hp' (fun M => gridSurvives (M := M) I E h D H T)
    (survives I E h (guardOn I E D H) T) (fun _ => gridSurvives_draw I E h D H T)

theorem gridGuardedMass_ratio (hp : 0 < p) (hp' : p < 1) (T : Finset V)
    (hQ : 0 < guardedMass I E p h D H T) :
    Tendsto (fun M => gridGuardedMass I E p h D H M T / guardedMass I E p h D H T)
      atTop (𝓝 1) := by
  simpa only [div_self hQ.ne'] using
    (gridGuardedMass_tendsto I E h D H hp hp' T).div_const (guardedMass I E p h D H T)

/-- A single sufficiently fine grid works simultaneously for all subsets.
The deletion constant may be increased by any strictly positive amount. -/
theorem gridGuardedMass_stable (hp : 0 < p) (hp' : p < 1) {U : Finset V}
    {z z' : ℝ} (hz : z < z') (hs : ∀ T ⊆ U, stableOn z (guardedMass I E p h D H) T) :
    ∀ᶠ M in atTop, ∀ T ⊆ U, stableOn z' (gridGuardedMass I E p h D H M) T := by
  have hlim := gridGuardedMass_tendsto I E h D H hp hp'
  apply eventually_all.mpr
  intro T
  apply eventually_all.mpr
  intro hT
  have hQ := (hs _ hT).1
  refine ((hlim T).eventually (lt_mem_nhds hQ)).and ?_
  apply eventually_all.mpr
  intro v
  apply eventually_all.mpr
  intro hv
  have hlt := ((hs _ hT).2 v hv).trans_lt (mul_lt_mul_of_pos_right hz hQ)
  exact ((hlim (T.erase v)).eventually_lt ((hlim T).const_mul z') hlt).mono
    (fun _ hh => hh.le)

end
end Erdos77Bounds

#print axioms Erdos77Bounds.gridSurvives_draw
#print axioms Erdos77Bounds.gridSurvives_restrict
#print axioms Erdos77Bounds.gridGuardedMass_error
#print axioms Erdos77Bounds.gridGuardedMass_ratio
#print axioms Erdos77Bounds.gridGuardedMass_stable
