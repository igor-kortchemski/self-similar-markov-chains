/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Clock
public import SelfSimilarMarkovChains.Bridges.LevyLaw
public import SelfSimilarMarkovChains.Proofs.Lemma4_5
public import BGW.Probability.TimeChange.AbsorptionMeanConvergence
public import Mathlib.Probability.Independence.ZeroOne

/-!
# The lifetime dichotomy for a Lévy process

The exponential integral `∫_0^∞ e^{γ ξ_s} ds` of a Lévy process is almost surely infinite unless
the process drifts to `-∞`. Finiteness has probability zero or one, because it depends only on the
increments after any fixed time. If the integral is almost surely finite, its tails tend to zero;
stopping at the first exceedance of a level on a finite grid, and using independence at each time
of the grid, shows that the process is eventually below every level.

A negative Laplace exponent at some `r > 0` gives the mean of the integral of order `r`, hence
drift to `-∞`, and then finiteness of the integral of every positive order.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

/-! ## Deterministic paths -/

/-- The lifetime is the clock at time `T` plus the exponential integral after `T`. -/
theorem lifetime_eq_clock_add_tail (γ : ℝ) (x : ℝ≥0 → ℝ) (T : ℝ≥0) :
    lifetime γ x = clock γ x T +
      ∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (γ * x s.toNNReal)) := by
  have hd : Disjoint (Ioc (0 : ℝ) T) (Ioi (T : ℝ)) :=
    Set.disjoint_left.mpr fun _ h h' => not_lt_of_ge h.2 h'
  rw [lifetime, clock, ← lintegral_union measurableSet_Ioi hd, Ioc_union_Ioi_eq_Ioi T.coe_nonneg]

/-- The exponential integral after `T` is the lifetime of the shifted path, rescaled. -/
theorem lintegral_tail_eq_mul_lifetime (γ : ℝ) (x : ℝ≥0 → ℝ) (T : ℝ≥0) :
    (∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (γ * x s.toNNReal))) =
      ENNReal.ofReal (Real.exp (γ * x T)) * lifetime γ (fun u => x (T + u) - x T) := by
  rw [lifetime, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self _ (T : ℝ)]
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · have hT : (T : ℝ) + s ∈ Ioi (T : ℝ) := lt_add_of_pos_right _ hs
    rw [indicator_of_mem hT, indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      Real.toNNReal_add T.coe_nonneg hs.le, Real.toNNReal_coe]
    congr 2
    ring
  · have hT : (T : ℝ) + s ∉ Ioi (T : ℝ) := fun h => hs (pos_of_lt_add_right h)
    rw [indicator_of_notMem hT, indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]

/-- Finiteness of the lifetime of a càdlàg path depends only on its increments after `T`. -/
theorem lifetime_ne_top_iff_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) (T : ℝ≥0) :
    lifetime γ x ≠ ⊤ ↔ lifetime γ (fun u => x (T + u) - x T) ≠ ⊤ := by
  rw [lifetime_eq_clock_add_tail γ x T, lintegral_tail_eq_mul_lifetime]
  have h0 : ENNReal.ofReal (Real.exp (γ * x T)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  simp [ENNReal.add_eq_top, ENNReal.mul_eq_top, clock_ne_top hx, h0, ENNReal.ofReal_ne_top]

/-- The lifetime of a càdlàg path is positive. -/
theorem lifetime_pos {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) : 0 < lifetime γ x := by
  rw [lifetime_eq_exponentialClockLifetime hx]
  exact exponentialClockLifetime_pos (exponentialClockLocallyIntegrable_of_isCadlag hx)

/-- For a path tending to `-∞`, finiteness of the lifetime passes to larger orders. -/
theorem lifetime_ne_top_of_le {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hbot : Tendsto x atTop atBot) {q γ : ℝ} (hq : q ≤ γ) (h : lifetime q x ≠ ⊤) :
    lifetime γ x ≠ ⊤ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (tendsto_atBot.1 hbot 0)
  rw [lifetime_eq_clock_add_tail γ x T]
  refine ENNReal.add_ne_top.mpr ⟨clock_ne_top hx γ T, ne_top_of_le_ne_top h ?_⟩
  rw [lifetime_eq_clock_add_tail q x T]
  refine le_trans ?_ le_add_self
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_right hq (hT _ (NNReal.le_toNNReal_of_coe_le (le_of_lt hs)))

/-! ## The zero-one law -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : ℝ≥0 → Ω → ℝ} {Pi : Measure ℝ} {σ b γ : ℝ}

private theorem measurable_lifetime_dloc (γ : ℝ) :
    Measurable (fun q : DLoc => lifetime γ q.1) :=
  measurable_lifetime (Z := fun q : DLoc => q.1) (fun q => q.2)
    (fun u => DLoc.measurable_eval u) γ

/-- Lévy processes with the same characteristics have lifetimes with the same law. -/
theorem IsLevy.measure_lifetime_mem_eq [IsProbabilityMeasure μ] {η : ℝ≥0 → Ω → ℝ}
    (hξ : IsLevy σ b Pi ξ μ) (hη : IsLevy σ b Pi η μ) (hPi : IsLevyMeasure Pi) (γ : ℝ)
    {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    μ {ω | lifetime γ (fun t => ξ t ω) ∈ S} = μ {ω | lifetime γ (fun t => η t ω) ∈ S} := by
  have key := (hξ.localLaw (p := fun _ => PMF.pure 1) (a := fun _ => 0) hPi 0).trans
    (hη.localLaw (p := fun _ => PMF.pure 1) (a := fun _ => 0) hPi 0).symm
  have h : μ.map (levyPath hξ 0) = μ.map (levyPath hη 0) :=
    congrArg (fun P : ProbabilityMeasure DLoc => (P : Measure DLoc)) key
  have hA : MeasurableSet ((fun q : DLoc => lifetime γ q.1) ⁻¹' S) :=
    measurable_lifetime_dloc γ hS
  have h' := congrArg (fun m : Measure DLoc => m ((fun q : DLoc => lifetime γ q.1) ⁻¹' S)) h
  simp only [Measure.map_apply (measurable_levyPath _ _) hA] at h'
  have e {ζ : ℝ≥0 → Ω → ℝ} (hζ : IsLevy σ b Pi ζ μ) (ω : Ω) :
      (levyPath hζ 0 ω).1 = fun t => ζ t ω := funext fun t => add_zero _
  simpa only [preimage, mem_ofPred_eq, e] using h'

private theorem measurableSet_shift_lifetime (hξ : IsLevy σ b Pi ξ μ) (γ : ℝ) (T : ℝ≥0)
    {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    MeasurableSet[MeasurableSpace.comap (fun ω => DLoc.shift T (levyPath hξ 0 ω)) inferInstance]
      {ω | lifetime γ (fun u => ξ (T + u) ω - ξ T ω) ∈ S} := by
  refine ⟨_, measurable_lifetime_dloc γ hS, ?_⟩
  ext ω
  have e : (DLoc.shift T (levyPath hξ 0 ω)).1 = fun u => ξ (T + u) ω - ξ T ω := by
    funext u
    change (ξ (T + u) ω + 0) - (ξ T ω + 0) = _
    ring
  change lifetime γ (DLoc.shift T (levyPath hξ 0 ω)).1 ∈ S ↔ _
  rw [e]
  rfl

private theorem measurable_coordinate_past (hξ : IsLevy σ b Pi ξ μ) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pathFiltration ξ hξ.measurable t] (ξ s) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le hst le_rfl))

/-- Finiteness of the lifetime of a Lévy process has probability zero or one. -/
theorem IsLevy.lifetime_zero_one [IsProbabilityMeasure μ] (hξ : IsLevy σ b Pi ξ μ) (γ : ℝ) :
    (∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) = ⊤) ∨
      ∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) ≠ ⊤ := by
  let E : Set Ω := {ω | lifetime γ (fun t => ξ t ω) ∈ ({⊤}ᶜ : Set ℝ≥0∞)}
  have hS : MeasurableSet ({⊤}ᶜ : Set ℝ≥0∞) := (measurableSet_singleton _).compl
  let F := pathFiltration ξ hξ.measurable
  have hE₀ : MeasurableSet E := measurable_lifetime hξ.cadlag hξ.measurable γ hS
  have hE : MeasurableSet[⨆ T, F T] E := by
    have hm : Measurable[⨆ T, F T] (fun ω => lifetime γ (fun t => ξ t ω)) :=
      @measurable_lifetime Ω (⨆ T, F T) (fun ω t => ξ t ω) hξ.cadlag
        (fun u => (measurable_coordinate_past hξ le_rfl).mono (le_iSup (fun T => F T) u) le_rfl) γ
    exact hm hS
  have hshift (T : ℝ≥0) : MeasurableSet[MeasurableSpace.comap
      (fun ω => DLoc.shift T (levyPath hξ 0 ω)) inferInstance] E := by
    have he : E = {ω | lifetime γ (fun u => ξ (T + u) ω - ξ T ω) ∈ ({⊤}ᶜ : Set ℝ≥0∞)} := by
      ext ω
      exact lifetime_ne_top_iff_shift (hξ.cadlag ω) γ T
    rw [he]
    exact measurableSet_shift_lifetime hξ γ T hS
  have hind : Indep (⨆ T, F T) (MeasurableSpace.generateFrom {E}) μ := by
    refine indep_iSup_of_monotone (fun T => ?_) (fun T => F.le T) ?_ F.mono'
    · refine indep_of_indep_of_le_right (hξ.map_shift T).2 ?_
      exact MeasurableSpace.generateFrom_le fun t ht => (mem_singleton_iff.mp ht) ▸ hshift T
    · exact MeasurableSpace.generateFrom_le fun t ht => (mem_singleton_iff.mp ht) ▸ hE₀
  have hself : IndepSet E E μ := hind.indepSet_of_measurableSet hE
    (MeasurableSpace.measurableSet_generateFrom (mem_singleton E))
  rcases measure_eq_zero_or_one_of_indepSet_self hself with h | h
  · left
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
    exact not_not.mp hω
  · right
    exact (prob_compl_eq_zero_iff hE₀).mpr h

/-! ## Exceedances of a level -/

private theorem measure_grid_exceedance_mul_le [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) (hγ : 0 < γ) (T : ℝ≥0) (c : ℝ)
    (δ : ℝ≥0∞) (S : Finset ℝ≥0) (hST : ∀ v ∈ S, T ≤ v) :
    μ {ω | ∃ v ∈ S, c < ξ v ω} * μ {ω | δ < lifetime γ (fun t => ξ t ω)} ≤
      μ {ω | ENNReal.ofReal (Real.exp (γ * c)) * δ ≤
        ∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal ω))} := by
  classical
  let F (v : ℝ≥0) : Set Ω := {ω | c < ξ v ω ∧ ∀ w ∈ S, w < v → ξ w ω ≤ c}
  let G (v : ℝ≥0) : Set Ω := {ω | lifetime γ (fun u => ξ (v + u) ω - ξ v ω) ∈ Ioi δ}
  have hF (v : ℝ≥0) : MeasurableSet[pathFiltration ξ hξ.measurable v] (F v) := by
    have he : F v = ξ v ⁻¹' Ioi c ∩ ⋂ w ∈ S.filter (· < v), ξ w ⁻¹' Iic c := by
      ext ω
      simp [F]
    rw [he]
    refine MeasurableSet.inter (measurable_coordinate_past hξ le_rfl measurableSet_Ioi) ?_
    refine Finset.measurableSet_biInter _ fun w hw => ?_
    exact measurable_coordinate_past hξ (Finset.mem_filter.mp hw).2.le measurableSet_Iic
  have hF₀ (v : ℝ≥0) : MeasurableSet (F v) :=
    (pathFiltration ξ hξ.measurable).le v _ (hF v)
  have hG₀ (v : ℝ≥0) : MeasurableSet (G v) :=
    measurable_lifetime (hξ.map_shift v).1.cadlag (hξ.map_shift v).1.measurable γ
      measurableSet_Ioi
  have hFG (v : ℝ≥0) :
      μ (F v ∩ G v) = μ (F v) * μ {ω | δ < lifetime γ (fun t => ξ t ω)} := by
    rw [(Indep_iff _ _ μ).mp (hξ.map_shift v).2 _ _ (hF v)
      (measurableSet_shift_lifetime hξ γ v measurableSet_Ioi)]
    congr 1
    exact (hξ.map_shift v).1.measure_lifetime_mem_eq hξ hPi γ measurableSet_Ioi
  have hcover : {ω | ∃ v ∈ S, c < ξ v ω} ⊆ ⋃ v ∈ S, F v := by
    rintro ω ⟨v, hvS, hv⟩
    obtain ⟨m, hm, hmin⟩ := (S.filter fun w => c < ξ w ω).exists_min_image id
      ⟨v, Finset.mem_filter.mpr ⟨hvS, hv⟩⟩
    rw [Finset.mem_filter] at hm
    refine mem_iUnion₂.mpr ⟨m, hm.1, hm.2, fun w hwS hwm => ?_⟩
    by_contra! hw
    exact not_lt_of_ge (hmin w (Finset.mem_filter.mpr ⟨hwS, hw⟩)) hwm
  have hdisj : (S : Set ℝ≥0).PairwiseDisjoint fun v => F v ∩ G v := by
    intro v hv w hw hvw
    apply Set.disjoint_left.mpr
    rintro ω ⟨hωv, -⟩ ⟨hωw, -⟩
    rcases lt_or_gt_of_ne hvw with h | h
    · exact not_lt_of_ge (hωw.2 v hv h) hωv.1
    · exact not_lt_of_ge (hωv.2 w hw h) hωw.1
  calc
    _ ≤ (∑ v ∈ S, μ (F v)) * μ {ω | δ < lifetime γ (fun t => ξ t ω)} := by
      gcongr
      exact (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ = ∑ v ∈ S, μ (F v ∩ G v) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => (hFG v).symm
    _ = μ (⋃ v ∈ S, F v ∩ G v) :=
      (measure_biUnion_finset hdisj fun v _ => (hF₀ v).inter (hG₀ v)).symm
    _ ≤ _ := by
      apply measure_mono
      refine iUnion₂_subset fun v hv => ?_
      rintro ω ⟨hωF, hωG⟩
      have hle : (T : ℝ) ≤ v := hST v hv
      calc
        _ ≤ ENNReal.ofReal (Real.exp (γ * ξ v ω)) *
            lifetime γ (fun u => ξ (v + u) ω - ξ v ω) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (le_of_lt hωG)
          exact mul_le_mul_of_nonneg_left hωF.1.le hγ.le
        _ = ∫⁻ s in Ioi (v : ℝ), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal ω)) :=
          (lintegral_tail_eq_mul_lifetime γ (fun t => ξ t ω) v).symm
        _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi hle)

/-- If a Lévy process exceeds the level `c` after time `T`, then with a probability bounded below
its exponential integral after `T` is bounded below. -/
theorem IsLevy.measure_exceedance_mul_le [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) (hγ : 0 < γ) (T : ℝ≥0) (c : ℝ)
    (δ : ℝ≥0∞) :
    μ {ω | ∃ v, T ≤ v ∧ c < ξ v ω} * μ {ω | δ < lifetime γ (fun t => ξ t ω)} ≤
      μ {ω | ENNReal.ofReal (Real.exp (γ * c)) * δ ≤
        ∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal ω))} := by
  classical
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  let S (n : ℕ) : Finset ℝ≥0 := ((Finset.range n).image d).filter (T ≤ ·)
  let A (n : ℕ) : Set Ω := {ω | ∃ v ∈ S n, c < ξ v ω}
  have hA : Monotone A := by
    rintro m n hmn ω ⟨v, hv, hc⟩
    refine ⟨v, ?_, hc⟩
    exact Finset.filter_subset_filter _
      (Finset.image_subset_image (Finset.range_mono hmn)) hv
  have hcover : {ω | ∃ v, T ≤ v ∧ c < ξ v ω} ⊆ ⋃ n, A n := by
    rintro ω ⟨v, hTv, hv⟩
    have hev : ∀ᶠ w in 𝓝[>] v, c < ξ w ω :=
      ((hξ.cadlag ω).isRightContinuous v).tendsto.eventually (lt_mem_nhds hv)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hu)
    refine mem_iUnion.mpr ⟨n + 1, d n, ?_, hsub hn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.self_mem_range_succ n),
      hTv.trans hn.1.le⟩
  refine (mul_le_mul_left (measure_mono hcover) _).trans ?_
  rw [hA.measure_iUnion, ENNReal.iSup_mul]
  exact iSup_le fun n => measure_grid_exceedance_mul_le hξ hPi hγ T c δ (S n)
    fun v hv => (Finset.mem_filter.mp hv).2

private theorem tendsto_measure_tail [IsProbabilityMeasure μ] (hξ : IsLevy σ b Pi ξ μ)
    (hfin : ∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) ≠ ⊤) {c : ℝ≥0∞} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => μ {ω | c ≤
      ∫⁻ s in Ioi (((n : ℝ≥0) : ℝ)), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal ω))})
      atTop (𝓝 0) := by
  let R (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ∫⁻ s in Ioi (((n : ℝ≥0) : ℝ)), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal ω))
  have hR (n : ℕ) : Measurable (R n) := by
    have he : R n = fun ω => ENNReal.ofReal (Real.exp (γ * ξ (n : ℝ≥0) ω)) *
        lifetime γ (fun u => ξ ((n : ℝ≥0) + u) ω - ξ (n : ℝ≥0) ω) :=
      funext fun ω => lintegral_tail_eq_mul_lifetime γ (fun t => ξ t ω) n
    rw [he]
    exact ((hξ.measurable _).const_mul γ).exp.ennreal_ofReal.mul
      (measurable_lifetime (hξ.map_shift n).1.cadlag (hξ.map_shift n).1.measurable γ)
  have hanti : Antitone fun n => {ω | c ≤ R n ω} := by
    intro m n hmn ω hω
    refine le_trans hω (lintegral_mono_set (Ioi_subset_Ioi ?_))
    exact_mod_cast hmn
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_le measurable_const (hR n)).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hzero : μ (⋂ n, {ω | c ≤ R n ω}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hfin] with ω hω hmem
    have hx := hξ.cadlag ω
    have hle : lifetime γ (fun t => ξ t ω) + c ≤ lifetime γ (fun t => ξ t ω) := by
      conv_lhs => rw [lifetime_eq_iSup_clock hx, ENNReal.iSup_add]
      refine iSup_le fun u => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge u
      rw [lifetime_eq_clock_add_tail γ _ (n : ℝ≥0)]
      exact add_le_add (monotone_clock hx γ hn) (mem_iInter.mp hmem n)
    exact not_lt_of_ge hle (ENNReal.lt_add_right hω hc)
  rwa [hzero] at hlim

/-- A Lévy process whose exponential integral is almost surely finite drifts to `-∞`. -/
theorem IsLevy.driftsToBot_of_lifetime_ne_top [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) (hγ : 0 < γ)
    (hfin : ∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) ≠ ⊤) : DriftsToBot ξ μ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, μ {ω | (k : ℝ≥0∞)⁻¹ < lifetime γ (fun t => ξ t ω)} ≠ 0 := by
    by_contra! h
    have huniv : (⋃ k : ℕ, {ω | (k : ℝ≥0∞)⁻¹ < lifetime γ (fun t => ξ t ω)}) = univ :=
      eq_univ_of_forall fun ω => mem_iUnion.mpr
        (ENNReal.exists_inv_nat_lt (lifetime_pos (hξ.cadlag ω) γ).ne')
    have hnull := measure_iUnion_null h
    rw [huniv, measure_univ] at hnull
    exact one_ne_zero hnull
  have hnull (c : ℝ) : μ {ω | ∀ n : ℕ, ∃ v, (n : ℝ≥0) ≤ v ∧ c < ξ v ω} = 0 := by
    have hc : ENNReal.ofReal (Real.exp (γ * c)) * (k : ℝ≥0∞)⁻¹ ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k))
    have hle : μ {ω | ∀ n : ℕ, ∃ v, (n : ℝ≥0) ≤ v ∧ c < ξ v ω} *
        μ {ω | (k : ℝ≥0∞)⁻¹ < lifetime γ (fun t => ξ t ω)} ≤ 0 := by
      refine ge_of_tendsto' (tendsto_measure_tail hξ hfin hc) fun n => ?_
      refine le_trans ?_ (hξ.measure_exceedance_mul_le hPi hγ n c _)
      have hsub : {ω | ∀ n : ℕ, ∃ v, (n : ℝ≥0) ≤ v ∧ c < ξ v ω} ⊆
          {ω | ∃ v, (n : ℝ≥0) ≤ v ∧ c < ξ v ω} := fun ω hω => hω n
      exact mul_le_mul_left (measure_mono hsub) _
    exact (mul_eq_zero.mp (le_antisymm hle bot_le)).resolve_right hk
  have hall : ∀ᵐ ω ∂μ, ∀ j : ℕ, ¬ ∀ n : ℕ, ∃ v, (n : ℝ≥0) ≤ v ∧ -(j : ℝ) < ξ v ω :=
    ae_all_iff.mpr fun j => measure_eq_zero_iff_ae_notMem.mp (hnull (-(j : ℝ)))
  filter_upwards [hall] with ω hω
  refine tendsto_atBot.mpr fun c => ?_
  obtain ⟨j, hj⟩ := exists_nat_ge (-c)
  have hj' := hω j
  push Not at hj'
  obtain ⟨n, hn⟩ := hj'
  filter_upwards [eventually_ge_atTop (n : ℝ≥0)] with v hv
  exact (hn v hv).trans (by linarith)

/-- The exponential integral of a Lévy process that does not drift to `-∞` is almost surely
infinite. -/
theorem IsLevy.lifetime_top_of_not_driftsToBot [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) (hγ : 0 < γ)
    (hdrift : ¬ DriftsToBot ξ μ) : ∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) = ⊤ :=
  (hξ.lifetime_zero_one γ).resolve_right fun h =>
    hdrift (hξ.driftsToBot_of_lifetime_ne_top hPi hγ h)

/-! ## Negative Laplace exponent -/

private theorem lintegral_exp_marginal [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r q : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hq : 0 ≤ q) (hqr : q ≤ r) (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ t ω)) ∂μ) =
      ENNReal.ofReal (Real.exp ((t : ℝ) * laplaceExponent σ b Pi q)) := by
  obtain ⟨hi, hI⟩ := Lemma4_5.exp_marginal_moment hPi hξ hr htail t hq hqr
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _), hI]

private theorem lintegral_lifetime_of_le [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r q : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hneg : laplaceExponent σ b Pi q < 0) :
    (∫⁻ ω, lifetime q (fun t => ξ t ω) ∂μ) =
      ENNReal.ofReal (1 / |laplaceExponent σ b Pi q|) := by
  have e (ω : Ω) : (levyPath hξ 0 ω).1 = fun t => ξ t ω := funext fun t => add_zero _
  have h := lintegral_exponentialClockLifetime_eq (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω)
    (measurable_levyPath hξ 0) (γ := q) (Ψ := laplaceExponent σ b Pi q)
    (fun s => by
      simp only [e]
      exact lintegral_exp_marginal hξ hPi hr htail hq hqr s) hneg
  simp only [e] at h
  simp only [lifetime_eq_exponentialClockLifetime (hξ.cadlag _)]
  refine h.trans ?_
  rw [abs_of_neg hneg, one_div, inv_neg]

/-- The mean of the exponential integral of order `r`, when the Laplace exponent at `r` is
negative. -/
theorem IsLevy.lintegral_lifetime [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hneg : laplaceExponent σ b Pi r < 0) :
    (∫⁻ ω, lifetime r (fun t => ξ t ω) ∂μ) =
      ENNReal.ofReal (1 / |laplaceExponent σ b Pi r|) :=
  lintegral_lifetime_of_le hξ hPi hr htail hr.le le_rfl hneg

private theorem ae_lifetime_ne_top_of_le [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r q : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hq : 0 ≤ q) (hqr : q ≤ r) (hneg : laplaceExponent σ b Pi q < 0) :
    ∀ᵐ ω ∂μ, lifetime q (fun t => ξ t ω) ≠ ⊤ := by
  have hfin := lintegral_lifetime_of_le hξ hPi hr htail hq hqr hneg
  filter_upwards [ae_lt_top (measurable_lifetime hξ.cadlag hξ.measurable q)
    (hfin.trans_ne ENNReal.ofReal_ne_top)] with ω hω
  exact hω.ne

/-- A Lévy process with a negative Laplace exponent at some positive argument drifts to `-∞`. -/
theorem IsLevy.driftsToBot_of_laplaceExponent_neg [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hneg : laplaceExponent σ b Pi r < 0) : DriftsToBot ξ μ :=
  hξ.driftsToBot_of_lifetime_ne_top hPi hr
    (ae_lifetime_ne_top_of_le hξ hPi hr htail hr.le le_rfl hneg)

/-- If a Lévy process drifts to `-∞` and has an exponential upper tail, its exponential integral
of every positive order is almost surely finite. -/
theorem IsLevy.lifetime_ne_top_of_driftsToBot [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hdrift : DriftsToBot ξ μ) (hγ : 0 < γ) :
    ∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) ≠ ⊤ := by
  obtain ⟨q, hq, hqlt, hneg⟩ := FosterEstimates.exists_negative_exponent μ ξ hξ.measurable
    (laplaceExponent σ b Pi) (lt_min hr hγ) hdrift fun q hq hqle t =>
      lintegral_exp_marginal hξ hPi hr htail hq.le (hqle.trans (min_le_left _ _)) t
  filter_upwards [hdrift, ae_lifetime_ne_top_of_le hξ hPi hr htail hq.le
    (hqlt.le.trans (min_le_left _ _)) hneg] with ω hbot hfin
  exact lifetime_ne_top_of_le (hξ.cadlag ω) hbot (hqlt.le.trans (min_le_right _ _)) hfin

/-- If the Laplace exponent is negative at some positive argument, the exponential integral of
every positive order is almost surely finite. -/
theorem IsLevy.lifetime_ne_top [IsProbabilityMeasure μ]
    (hξ : IsLevy σ b Pi ξ μ) (hPi : IsLevyMeasure Pi) {r : ℝ} (hr : 0 < r)
    (htail : ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (r * y)) ∂Pi < ⊤)
    (hneg : laplaceExponent σ b Pi r < 0) (hγ : 0 < γ) :
    ∀ᵐ ω ∂μ, lifetime γ (fun t => ξ t ω) ≠ ⊤ :=
  hξ.lifetime_ne_top_of_driftsToBot hPi hr htail
    (hξ.driftsToBot_of_laplaceExponent_neg hPi hr htail hneg) hγ

end SelfSimilarMarkovChains
