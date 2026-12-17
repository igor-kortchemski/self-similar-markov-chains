/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-! # Identification of the exponential clock and the Lamperti transform -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SelfSimilarMarkovChains

open BGW.Probability.TimeChange
open BGW.Skorokhod

private theorem clock_eq_ofReal_exponentialClock_aux
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) (u : ℝ≥0) :
    clock γ x u = ENNReal.ofReal (exponentialClock γ x u) := by
  rw [clock, exponentialClock]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact ((exponentialClockLocallyIntegrable_of_isCadlag hx).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact Eventually.of_forall fun s => (Real.exp_pos (γ * x s.toNNReal)).le

/-- The project's clock is the extended nonnegative real exponential clock. -/
theorem clock_eq_ofReal_exponentialClock
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) (u : ℝ≥0) :
    clock γ x u = ENNReal.ofReal (exponentialClock γ x u) :=
  clock_eq_ofReal_exponentialClock_aux hx γ u

/-- The project's lifetime agrees with the library's exponential-clock lifetime. -/
theorem lifetime_eq_exponentialClockLifetime
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) :
    lifetime γ x = exponentialClockLifetime γ x := by
  exact (exponentialClockLifetime_eq_lintegral
    (exponentialClockLocallyIntegrable_of_isCadlag hx)).symm

/-- The clock is finite at every finite raw time. -/
theorem clock_ne_top {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) (u : ℝ≥0) :
    clock γ x u ≠ ⊤ := by
  rw [clock_eq_ofReal_exponentialClock hx]
  exact ENNReal.ofReal_ne_top

/-- The clock is monotone in raw time. -/
theorem monotone_clock {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) :
    Monotone (clock γ x) := by
  intro u v huv
  rw [clock_eq_ofReal_exponentialClock hx, clock_eq_ofReal_exponentialClock hx]
  exact ENNReal.ofReal_mono
    (monotone_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag hx) huv)

/-- The clock is continuous in raw time. -/
theorem continuous_clock {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) :
    Continuous (clock γ x) := by
  apply Continuous.congr (ENNReal.continuous_ofReal.comp
    (continuous_exponentialClock (γ := γ) (ξ := x)
      (exponentialClockLocallyIntegrable_of_isCadlag hx)))
  intro u
  exact (clock_eq_ofReal_exponentialClock hx γ u).symm

/-- The lifetime is the supremum of all finite raw-time clock readings. -/
theorem lifetime_eq_iSup_clock {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) :
    lifetime γ x = ⨆ u, clock γ x u := by
  rw [lifetime_eq_exponentialClockLifetime hx, exponentialClockLifetime]
  exact iSup_congr fun u => (clock_eq_ofReal_exponentialClock hx γ u).symm

private theorem coe_sInf_clock {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < lifetime γ x) :
    ((sInf {u | (t : ℝ≥0∞) < clock γ x u} : ℝ≥0) : ℝ≥0∞) =
      exponentialClockInverse γ x t := by
  have hs : {u | (t : ℝ≥0∞) < clock γ x u}.Nonempty := by
    rw [lifetime_eq_iSup_clock hx, lt_iSup_iff] at ht
    obtain ⟨u, hu⟩ := ht
    exact ⟨u, hu⟩
  have hset : {u : ℝ≥0 | (t : ℝ≥0∞) < clock γ x u} =
      {u : ℝ≥0 | (t : ℝ) < exponentialClock γ x u} := by
    ext u
    change (t : ℝ≥0∞) < clock γ x u ↔ (t : ℝ) < exponentialClock γ x u
    rw [clock_eq_ofReal_exponentialClock hx]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2
  rw [exponentialClockInverse, ← hset]
  exact WithTop.coe_sInf' hs (OrderBot.bddBelow _)

/-- The project's Lamperti transform agrees with the absorbed exponential time change. -/
theorem lamperti_eq_absorbedExponentialTimeChange
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) (t : ℝ≥0) :
    lamperti γ x t = absorbedExponentialTimeChange γ x t := by
  classical
  rw [lamperti, absorbedExponentialTimeChange, lifetime_eq_exponentialClockLifetime hx,
    ENNReal.ofReal_coe_nnreal]
  split_ifs with ht
  · congr 2
    have ht' : (t : ℝ≥0∞) < lifetime γ x := by
      rwa [lifetime_eq_exponentialClockLifetime hx]
    have h := congrArg ENNReal.toNNReal (coe_sInf_clock hx γ ht')
    simpa using h
  · rfl

private noncomputable def cadlagPath {Ω : Type*} (Z : Ω → ℝ≥0 → ℝ)
    (hZ : ∀ ω, IsCadlag (Z ω)) : Ω → DLoc := fun ω => ⟨Z ω, hZ ω⟩

private theorem measurable_dLoc_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) :
    Measurable (cadlagPath Z hZ) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (cadlagPath Z hZ)
    (⨆ u : ℝ≥0, MeasurableSpace.comap (DLoc.eval u) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro u
  exact (hmeas u).comap_le

private theorem measurable_path_of_coordinates {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) :
    Measurable (fun p : Ω × ℝ≥0 => Z p.1 p.2) := by
  have hx := measurable_dLoc_of_eval hZ hmeas
  have hc : Measurable (fun p : Ω × ℝ≥0 => (cadlagPath Z hZ p.1, p.2)) :=
    (hx.comp measurable_fst).prodMk measurable_snd
  simpa only [cadlagPath, Function.comp_def] using DLoc.measurable_eval₂.comp hc

/-- The lifetime of a càdlàg family is measurable from its coordinate evaluations. -/
theorem measurable_lifetime {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) (γ : ℝ) :
    Measurable (fun ω => lifetime γ (Z ω)) := by
  simpa only [lifetime_eq_exponentialClockLifetime (hZ _) γ] using
    measurable_exponentialClockLifetime (measurable_path_of_coordinates hZ hmeas)
      (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (hZ ω))

/-- Every fixed-time value of the Lamperti transform is measurable from coordinates. -/
theorem measurable_lamperti {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℝ≥0 → ℝ} (hZ : ∀ ω, IsCadlag (Z ω))
    (hmeas : ∀ u, Measurable (fun ω => Z ω u)) (γ : ℝ) (t : ℝ≥0) :
    Measurable (fun ω => lamperti γ (Z ω) t) := by
  simpa only [lamperti_eq_absorbedExponentialTimeChange (hZ _) γ t] using
    measurable_absorbedExponentialTimeChange_apply (measurable_path_of_coordinates hZ hmeas)
      (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (hZ ω)) t

private theorem isCadlag_of_restricts {f : ℝ≥0 → ℝ}
    (h : ∀ H : ℝ≥0, IsCadlag (fun t : Set.Icc (0 : ℝ) (H : ℝ) =>
      f ⟨t.1, t.2.1⟩)) : IsCadlag f := by
  constructor
  · intro t
    let H : ℝ≥0 := t + 1
    let c : ℝ≥0 → Set.Icc (0 : ℝ) (H : ℝ) := fun s =>
      ⟨min (s : ℝ) H, ⟨le_min s.2 (by positivity), min_le_right _ _⟩⟩
    have htH : t < H := by simp [H]
    have hc : Continuous c := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.min continuous_const
    have hct : (c t : ℝ) = (t : ℝ) := by
      dsimp [c]
      rw [min_eq_left (by exact_mod_cast htH.le)]
    have hmap : Tendsto c (𝓝[>] t) (𝓝[>] c t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htH)] with s hts hsH
      change min (t : ℝ) (H : ℝ) < min (s : ℝ) (H : ℝ)
      have htH' : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH.le
      have hsH' : (s : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsH.le
      rw [min_eq_left htH', min_eq_left hsH']
      exact_mod_cast hts
    have hlim := ((h H).isRightContinuous (c t)).tendsto.comp hmap
    change Tendsto f (𝓝[>] t) (𝓝 (f t))
    rw [show f t = f ⟨(c t : ℝ), (c t).2.1⟩ from
      congrArg f (Subtype.ext hct).symm]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htH)] with s _ hsH
    simp only [Function.comp_def]
    congr 1
    apply Subtype.ext
    exact min_eq_left (by exact_mod_cast hsH.le)
  · intro t
    let H : ℝ≥0 := t + 1
    let c : ℝ≥0 → Set.Icc (0 : ℝ) (H : ℝ) := fun s =>
      ⟨min (s : ℝ) H, ⟨le_min s.2 (by positivity), min_le_right _ _⟩⟩
    have htH : t < H := by simp [H]
    have hc : Continuous c := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.min continuous_const
    have hct : (c t : ℝ) = (t : ℝ) := by
      dsimp [c]
      rw [min_eq_left (by exact_mod_cast htH.le)]
    have hmap : Tendsto c (𝓝[<] t) (𝓝[<] c t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hst
      change min (s : ℝ) (H : ℝ) < min (t : ℝ) (H : ℝ)
      have hsH : s < H := hst.trans htH
      have htH' : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH.le
      have hsH' : (s : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsH.le
      rw [min_eq_left hsH', min_eq_left htH']
      exact_mod_cast hst
    obtain ⟨l, hl⟩ := (h H).tendsto_nhdsLT (c t)
    refine ⟨l, ?_⟩
    have hlim := hl.comp hmap
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hst
    have hsH : s < H := hst.trans htH
    simp only [Function.comp_def]
    congr 1
    apply Subtype.ext
    exact min_eq_left (by exact_mod_cast hsH.le)

private theorem isCadlag_absorbed_of_infinite_lifetime {x : ℝ≥0 → ℝ}
    (hx : IsCadlag x) (γ : ℝ) (hlife : exponentialClockLifetime γ x = ⊤) :
    IsCadlag (fun t : ℝ≥0 => absorbedExponentialTimeChange γ x t) := by
  have hloc := exponentialClockLocallyIntegrable_of_isCadlag (γ := γ) hx
  have hfin (s : ℝ≥0) : exponentialClockInverse γ x (s : ℝ) ≠ ⊤ :=
    exponentialClockInverse_ne_top (by simp [hlife])
  have hstrict {r s : ℝ≥0} (hrs : r < s) :
      (exponentialClockInverse γ x (r : ℝ)).toNNReal <
        (exponentialClockInverse γ x (s : ℝ)).toNNReal := by
    apply lt_of_le_of_ne
      (ENNReal.toNNReal_mono (hfin s)
        (monotone_exponentialClockInverse γ x (by exact_mod_cast hrs.le)))
    intro heq
    have hstrict' := strictMonoOn_exponentialClockInverse hloc hlife r.2 s.2
      (by exact_mod_cast hrs)
    have heq' : exponentialClockInverse γ x (r : ℝ) =
        exponentialClockInverse γ x (s : ℝ) := by
      calc
        exponentialClockInverse γ x (r : ℝ) =
            ((exponentialClockInverse γ x (r : ℝ)).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal (hfin r)).symm
        _ = ((exponentialClockInverse γ x (s : ℝ)).toNNReal : ℝ≥0∞) := by
          exact_mod_cast heq
        _ = exponentialClockInverse γ x (s : ℝ) := ENNReal.coe_toNNReal (hfin s)
    exact (ne_of_lt hstrict') heq'
  have hcont (r : ℝ≥0) : ContinuousAt
      (fun s : ℝ≥0 => (exponentialClockInverse γ x (s : ℝ)).toNNReal) r := by
    apply (ENNReal.tendsto_toNNReal (hfin r)).comp
    exact (continuous_exponentialClockInverse hloc).continuousAt.comp
      continuousAt_subtype_val
  let y : ℝ≥0 → ℝ := fun t =>
    Real.exp (x (exponentialClockInverse γ x (t : ℝ)).toNNReal)
  have hy : IsCadlag y := by
    constructor
    · intro t
      have hinv : Tendsto (fun s : ℝ≥0 =>
          (exponentialClockInverse γ x (s : ℝ)).toNNReal) (𝓝[>] t)
          (𝓝[>] (exponentialClockInverse γ x (t : ℝ)).toNNReal) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨(hcont t).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hts
        exact hstrict hts
      exact (Real.continuous_exp.tendsto _).comp
        ((hx.isRightContinuous _).tendsto.comp hinv)
    · intro t
      obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT
        (exponentialClockInverse γ x (t : ℝ)).toNNReal
      refine ⟨Real.exp l, ?_⟩
      have hinv : Tendsto (fun s : ℝ≥0 =>
          (exponentialClockInverse γ x (s : ℝ)).toNNReal) (𝓝[<] t)
          (𝓝[<] (exponentialClockInverse γ x (t : ℝ)).toNNReal) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨(hcont t).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hst
        exact hstrict hst
      exact (Real.continuous_exp.tendsto l).comp (hl.comp hinv)
  have heq : (fun t : ℝ≥0 => absorbedExponentialTimeChange γ x t) = y := by
    funext t
    simp [absorbedExponentialTimeChange, hlife, y]
  rw [heq]
  exact hy

private theorem isCadlag_absorbed_of_decay {x : ℝ≥0 → ℝ}
    (hx : IsCadlag x) (γ : ℝ) (hdecay : Tendsto x atTop atBot) :
    IsCadlag (fun t : ℝ≥0 => absorbedExponentialTimeChange γ x t) := by
  apply isCadlag_of_restricts
  intro H
  exact AbsorbedConvergenceAux.isCadlag_absorbedExponentialTimeChange
    (⟨x, hx⟩ : DLoc) γ hdecay H

/-- Decay or infinite lifetime makes the Lamperti transform càdlàg. -/
theorem isCadlag_lamperti {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ)
    (h : Tendsto x atTop atBot ∨ lifetime γ x = ⊤) :
    IsCadlag (lamperti γ x) := by
  have heq : lamperti γ x = fun t : ℝ≥0 => absorbedExponentialTimeChange γ x t := by
    funext t
    exact lamperti_eq_absorbedExponentialTimeChange hx γ t
  rw [heq]
  rcases h with hdecay | hlife
  · exact isCadlag_absorbed_of_decay hx γ hdecay
  · apply isCadlag_absorbed_of_infinite_lifetime hx γ
    rwa [← lifetime_eq_exponentialClockLifetime hx]

end SelfSimilarMarkovChains
