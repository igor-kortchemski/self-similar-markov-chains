/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Proofs.BesselExistenceGaussian
public import BGW.ContinuumTrees.BrownianPathRegularityOscillation
public import BGW.Probability.TimeChange.ExponentialClock
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.NNRat.Encodable

/-!
# Existence of stopped Bessel laws from the Brownian exponential clock

The Lamperti path of a continuous drifted path agrees with the absorbed exponential time change
(`BesselExistence.lamperti_eq_absorbed`). Under the Wiener law (`BesselExistence.wiener`),
Brownian motion with negative drift has finite lifetime and tends to minus infinity
(`BesselExistence.ae_negativeDrift`), while at nonnegative drift the lifetime is infinite
(`BesselExistence.ae_nonnegDrift`). The time-changed paths give, for every index and positive
starting point, a stopped Bessel law (`exists_isStoppedBessel`) with the expected path properties
(`BesselExistence.path_properties`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open BGW.Probability.TimeChange
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

open BesselExistence

private lemma clock_eq_ofReal {γ : ℝ} {z : ℝ≥0 → ℝ}
    (hz : exponentialClockLocallyIntegrable γ z) (u : ℝ≥0) :
    clock γ z u = ENNReal.ofReal (exponentialClock γ z u) := by
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (hz.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le

/-- On locally integrable clock densities, the project’s Lamperti path agrees with
the absorbed exponential time change. -/
theorem BesselExistence.lamperti_eq_absorbed {γ : ℝ} {z : ℝ≥0 → ℝ}
    (hz : exponentialClockLocallyIntegrable γ z) (t : ℝ≥0) :
    lamperti γ z t = absorbedExponentialTimeChange γ z t := by
  unfold lamperti absorbedExponentialTimeChange
  rw [exponentialClockLifetime_eq_lintegral hz, ← lifetime, ENNReal.ofReal_coe_nnreal]
  split_ifs with ht
  · congr 2
    have hc : {u : ℝ≥0 | (t : ℝ≥0∞) < clock γ z u} =
        {u : ℝ≥0 | (t : ℝ) < exponentialClock γ z u} := by
      ext u
      rw [mem_ofPred_eq, mem_ofPred_eq, clock_eq_ofReal hz, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg
    rw [hc, exponentialClockInverse]
    have hn : {u : ℝ≥0 | (t : ℝ) < exponentialClock γ z u}.Nonempty := by
      have ht' : ENNReal.ofReal (t : ℝ) < exponentialClockLifetime γ z := by
        rwa [exponentialClockLifetime_eq_lintegral hz, ← lifetime, ENNReal.ofReal_coe_nnreal]
      rw [exponentialClockLifetime, lt_iSup_iff] at ht'
      obtain ⟨u, hu⟩ := ht'
      exact ⟨u, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg).mp hu⟩
    symm
    have hs : ((sInf {u : ℝ≥0 | (t : ℝ) < exponentialClock γ z u} : ℝ≥0) : ℝ≥0∞) =
        sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | (t : ℝ) < exponentialClock γ z u}) :=
      WithTop.coe_sInf' hn (OrderBot.bddBelow _)
    exact (congrArg ENNReal.toNNReal hs).symm.trans (ENNReal.toNNReal_coe _)
  · rfl

private noncomputable def brownianPath (w : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun t => brownian t w, continuous_brownian w⟩

private lemma measurable_brownianPath : Measurable brownianPath :=
  ContinuousMap.measurable_iff_eval.mpr measurable_brownian

/-- The Brownian law on continuous real-valued paths over nonnegative time. -/
noncomputable def BesselExistence.wiener : Measure C(ℝ≥0, ℝ) :=
  gaussianLimit.map brownianPath

instance : IsProbabilityMeasure BesselExistence.wiener :=
  (Measure.isProbabilityMeasure_map_iff measurable_brownianPath.aemeasurable).2 inferInstance

/-- The coordinate process under the Wiener law is a standard Brownian motion. -/
theorem BesselExistence.isBrownianReal_wiener :
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) BesselExistence.wiener where
  cont := ae_of_all _ fun w => w.continuous
  hasLaw I := by
    have hm : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      Measurable.of_eval fun t => measurable_coordinate t
    refine ⟨hm.aemeasurable, ?_⟩
    rw [wiener, Measure.map_map hm measurable_brownianPath]
    exact (isBrownianReal_brownian.hasLaw I).map_eq

private lemma continuous_absorbed {γ : ℝ} {z : ℝ≥0 → ℝ} (hz : Continuous z)
    (h : exponentialClockLifetime γ z = ⊤ ∨ Tendsto z atTop atBot) :
    Continuous (absorbedExponentialTimeChange γ z) := by
  let A := exponentialClockLifetime γ z
  let τ := exponentialClockInverse γ z
  have hloc := exponentialClockLocallyIntegrable_of_continuous (γ := γ) hz
  have hτ : Continuous τ := continuous_exponentialClockInverse hloc
  have htop (t : ℝ) (ht : A ≤ ENNReal.ofReal t) : τ t = ⊤ := by
    have ht0 : 0 ≤ t := by
      by_contra! hneg
      exact (not_le_of_gt (exponentialClockLifetime_pos hloc))
        (ht.trans_eq (ENNReal.ofReal_of_nonpos hneg.le))
    apply top_unique
    change ⊤ ≤ exponentialClockInverse γ z t
    rw [exponentialClockInverse]
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    exfalso
    have hu' : ENNReal.ofReal (exponentialClock γ z u) ≤ A :=
      le_iSup (fun u => ENNReal.ofReal (exponentialClock γ z u)) u
    exact (not_lt_of_ge (hu'.trans ht))
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).2 hu)
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : ENNReal.ofReal t < A
  · have hfin : τ t ≠ ⊤ := exponentialClockInverse_ne_top ht
    have he : ∀ᶠ s in 𝓝 t, ENNReal.ofReal s < A :=
      ENNReal.continuous_ofReal.continuousAt.tendsto (Iio_mem_nhds ht)
    have hc : Tendsto (fun s => Real.exp (z (τ s).toNNReal)) (𝓝 t)
        (𝓝 (Real.exp (z (τ t).toNNReal))) :=
      (Real.continuous_exp.comp hz).continuousAt.tendsto.comp
        ((ENNReal.tendsto_toNNReal hfin).comp (hτ.tendsto t))
    rw [ContinuousAt, absorbedExponentialTimeChange_eq_exp ht]
    exact hc.congr' (he.mono fun s hs => (absorbedExponentialTimeChange_eq_exp hs).symm)
  · have hb : Tendsto z atTop atBot := h.resolve_left fun heq =>
      ht (show ENNReal.ofReal t < exponentialClockLifetime γ z by
        rw [heq]; exact ENNReal.ofReal_lt_top)
    rw [ContinuousAt, absorbedExponentialTimeChange_eq_zero (le_of_not_gt ht)]
    apply Metric.tendsto_nhds.2
    intro ε hε
    have he : ∀ᶠ u in atTop, Real.exp (z u) < ε :=
      (Real.tendsto_exp_atBot.comp hb) (Iio_mem_nhds hε)
    obtain ⟨U, hU⟩ := eventually_atTop.1 he
    have hu : ∀ᶠ s in 𝓝 t, (U : ℝ≥0∞) < τ s :=
      hτ.tendsto t (Ioi_mem_nhds (by rw [htop t (le_of_not_gt ht)]; exact ENNReal.coe_lt_top))
    filter_upwards [hu] with s hs
    by_cases hs' : ENNReal.ofReal s < A
    · rw [absorbedExponentialTimeChange_eq_exp hs', dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      refine hU _ ?_
      exact ENNReal.coe_le_coe.mp (by
        rw [ENNReal.coe_toNNReal (exponentialClockInverse_ne_top hs')]
        exact hs.le)
    · simpa [absorbedExponentialTimeChange_eq_zero (le_of_not_gt hs')] using hε

private lemma lifetime_eq_clockSup {γ : ℝ} {z : ℝ≥0 → ℝ} (hz : Continuous z) :
    lifetime γ z = ⨆ u, ENNReal.ofReal (exponentialClock γ z u) :=
  (exponentialClockLifetime_eq_lintegral
    (exponentialClockLocallyIntegrable_of_continuous hz)).symm

/-- Brownian motion with negative drift tends to minus infinity and has finite lifetime. -/
theorem BesselExistence.ae_negativeDrift {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    {ν : ℝ} (hν : ν < 0) :
    ∀ᵐ w ∂W,
      Tendsto (fun u : ℝ≥0 => w u + ν * (u : ℝ)) atTop atBot ∧
        lifetime 2 (fun u => w u + ν * (u : ℝ)) < ⊤ := by
  filter_upwards [hW.tendsto_div_id_atTop] with w hw
  have hsmall : ∀ᶠ u : ℝ≥0 in atTop, w u / (u : ℝ) < -(ν / 2) :=
    hw (Iio_mem_nhds (by linarith))
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (hsmall.and (eventually_ge_atTop (1 : ℝ≥0)))
  have hb (u : ℝ≥0) (hu : U ≤ u) : w u + ν * (u : ℝ) ≤ ν / 2 * (u : ℝ) := by
    obtain ⟨h, hp⟩ := hU u hu
    have hpos : 0 < (u : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
    have h' := (div_lt_iff₀ hpos).1 h
    linarith
  have hcoe : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b.toNNReal).mono
      fun u hu => (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr hu)
  have hlim : Tendsto (fun u : ℝ≥0 => ν / 2 * (u : ℝ)) atTop atBot :=
    hcoe.const_mul_atTop_of_neg (by linarith)
  refine ⟨tendsto_atBot.2 fun b => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop U, tendsto_atBot.1 hlim b] with u hu hb'
    exact (hb u hu).trans hb'
  · let f : ℝ → ℝ := fun s => Real.exp (2 * (w s.toNNReal + ν * (s.toNNReal : ℝ)))
    have hf : Continuous f := Real.continuous_exp.comp
      (continuous_const.mul ((continuous_driftedPath ν w).comp continuous_real_toNNReal))
    have htail : IntegrableOn f (Ioi (U : ℝ)) := by
      apply (integrableOn_exp_mul_Ioi hν (U : ℝ)).mono' hf.aestronglyMeasurable
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      have hs0 : 0 ≤ s := U.coe_nonneg.trans (le_of_lt hs)
      have hx : U ≤ s.toNNReal := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal s hs0]
        exact le_of_lt hs
      have hh := hb s.toNNReal hx
      change |Real.exp (2 * (w s.toNNReal + ν * (s.toNNReal : ℝ)))| ≤ Real.exp (ν * s)
      rw [Real.coe_toNNReal s hs0] at hh
      rw [abs_of_pos (Real.exp_pos _), Real.coe_toNNReal s hs0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hhead : IntegrableOn f (Ioc 0 (U : ℝ)) :=
      (hf.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hall := hhead.union htail
    rw [Ioc_union_Ioi_eq_Ioi U.coe_nonneg] at hall
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      hf.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr hall)

private noncomputable def positiveWindow (w : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ s in (0 : ℝ)..1, min 1 (max 0 (w s.toNNReal))

private lemma measurable_positiveWindow : Measurable positiveWindow := by
  unfold positiveWindow
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply StronglyMeasurable.measurable
  have hm : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ => min 1 (max 0 (p.1 p.2.toNNReal))) := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 1))

private lemma ae_positiveWindow {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) :
    ∀ᵐ w ∂W, 0 < positiveWindow w := by
  have h := BGW.ContinuumTrees.BrownianAux.measure_immediate_nonneg
    (fun t (w : C(ℝ≥0, ℝ)) => -w t) hW.neg
    (fun t => (measurable_coordinate t).neg) (fun w => w.continuous.neg)
  have ha : ∀ᵐ w : C(ℝ≥0, ℝ) ∂W,
      ¬ ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) → 0 ≤ -w t :=
    ae_iff.mpr (by simpa only [not_not] using h)
  filter_upwards [ha] with w hw
  have hex : ∃ t : ℝ≥0, t ≤ 1 ∧ 0 < w t := by
    by_contra! hno
    refine hw ⟨0, fun t ht => neg_nonneg.mpr (hno t ?_)⟩
    simpa using ht
  obtain ⟨t, ht, hwt⟩ := hex
  have hc : Continuous (fun s : ℝ => min 1 (max 0 (w s.toNNReal))) := by fun_prop
  unfold positiveWindow
  have hlt : ∃ c ∈ Icc (0 : ℝ) 1, (0 : ℝ) < min 1 (max 0 (w c.toNNReal)) := by
    refine ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩, ?_⟩
    rw [Real.toNNReal_coe]
    exact lt_min zero_lt_one (lt_max_of_lt_right hwt)
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hc.continuousOn
      (fun s _ => le_min zero_le_one (le_max_left 0 (w s.toNNReal))) hlt

private noncomputable def scaledPath (c : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (Real.sqrt (c : ℝ))⁻¹ * w (c * t), by fun_prop⟩

private lemma measurable_scaledPath (c : ℝ≥0) : Measurable (scaledPath c) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.mul (measurable_coordinate (c * t))

private lemma brownian_coord_map_eq {W V : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    (hV : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) V) : W = V := by
  let E : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun w t => w t
  have hE : Measurable E := Measurable.of_eval measurable_coordinate
  have proj {M : Measure C(ℝ≥0, ℝ)}
      (hM : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) M) :
      IsProjectiveLimit (M.map E) BrownianReal.projectiveFamily := by
    intro I
    have hr : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
    rw [Measure.map_map hr hE]
    exact (hM.hasLaw I).map_eq
  have heq := (proj hW).unique (proj hV)
  ext s hs
  have hc : MeasurableSpace.comap E inferInstance =
      (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) := by
    apply le_antisymm hE.comap_le
    change borel C(ℝ≥0, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    have he : @Measurable C(ℝ≥0, ℝ) ℝ (MeasurableSpace.comap E inferInstance)
        inferInstance (fun w => w t) :=
      (measurable_pi_apply t).comp (Measurable.of_comap_le le_rfl)
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact he.comap_le
  obtain ⟨s', hs', rfl⟩ := (show MeasurableSet[MeasurableSpace.comap E inferInstance] s by
    rwa [hc])
  rw [← Measure.map_apply hE hs', ← Measure.map_apply hE hs', heq]

private lemma map_scaledPath {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) {c : ℝ≥0} (hc : c ≠ 0) :
    W.map (scaledPath c) = W := by
  apply brownian_coord_map_eq _ hW
  constructor
  · constructor
    intro I
    have hm : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      Measurable.of_eval fun t => measurable_coordinate t
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm (measurable_scaledPath c)]
    exact ((hW.smul hc).hasLaw I).map_eq
  · exact ae_of_all _ fun w => w.continuous

private lemma scaled_window_le_clock (w : C(ℝ≥0, ℝ)) {c : ℝ≥0} (hc : 0 < c) :
    (c : ℝ) * positiveWindow (scaledPath c w) ≤ exponentialClock 2 (fun t => w t) c := by
  let f : ℝ → ℝ := fun s => Real.exp (2 * w s.toNNReal)
  have hf : Continuous f := Real.continuous_exp.comp
    (continuous_const.mul (w.continuous.comp continuous_real_toNNReal))
  have he : exponentialClock 2 (fun t => w t) c = ∫ s in 0..(c : ℝ), f s := by
    rw [intervalIntegral.integral_of_le c.coe_nonneg]
    rfl
  rw [he, ← show (c : ℝ) * (∫ s in (0 : ℝ)..1, f ((c : ℝ) * s)) =
      (∫ s in 0..(c : ℝ), f s) by
        have h := intervalIntegral.smul_integral_comp_mul_left
          (a := 0) (b := 1) f (c : ℝ)
        simpa only [smul_eq_mul, mul_zero, mul_one] using h]
  apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    fun_prop
  · exact (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · intro s hs
    change min 1 (max 0 ((Real.sqrt (c : ℝ))⁻¹ * w (c * s.toNNReal))) ≤
      Real.exp (2 * w ((c : ℝ) * s).toNNReal)
    rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]
    by_cases h : 0 ≤ w (c * s.toNNReal)
    · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (by positivity))
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h))]
      exact (min_le_right _ _).trans (Real.exp_pos _).le

private lemma ae_infinite_lifetime_zero {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) :
    ∀ᵐ w ∂W, lifetime 2 (fun t => w t) = ⊤ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hk (k : ℕ) : W {w | lifetime 2 (fun t => w t) ≤ k} = 0 := by
    let S (n : ℕ) := {w | positiveWindow w ≤ (k : ℝ) / (n + 1)}
    have hm (n : ℕ) : MeasurableSet (S n) :=
      measurableSet_le measurable_positiveWindow measurable_const
    have hanti : Antitone S := by
      intro n m hnm w hw
      exact (show positiveWindow w ≤ (k : ℝ) / (m + 1) from hw).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by
          exact_mod_cast (Nat.add_le_add_right hnm 1)))
    have hzero : W (⋂ n, S n) = 0 := by
      apply measure_mono_null (t := {w | ¬ 0 < positiveWindow w}) _
        (ae_iff.mp (ae_positiveWindow hW))
      intro w hw hp
      obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / positiveWindow w)
      have hn' : (k : ℝ) / positiveWindow w < (n : ℝ) + 1 := hn.trans (by linarith)
      have hx : positiveWindow w ≤ (k : ℝ) / (n + 1) := mem_iInter.mp hw n
      have hh := (le_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hx
      have hh' := (div_lt_iff₀ hp).mp hn'
      linarith
    have hle (n : ℕ) : W {w | lifetime 2 (fun t => w t) ≤ k} ≤ W (S n) := by
      let c : ℝ≥0 := (n : ℝ≥0) + 1
      have hc : 0 < c := by dsimp [c]; positivity
      conv_rhs => rw [← map_scaledPath hW hc.ne',
        Measure.map_apply (measurable_scaledPath c) (hm n)]
      apply measure_mono
      intro w hw
      have hbound : ENNReal.ofReal (exponentialClock 2 (fun t => w t) c) ≤ k :=
        (le_iSup (fun u => ENNReal.ofReal (exponentialClock 2 (fun t => w t) u)) c).trans
          (by rw [← lifetime_eq_clockSup w.continuous]; exact hw)
      have hreal : exponentialClock 2 (fun t => w t) c ≤ (k : ℝ) := by
        rw [← ENNReal.ofReal_natCast] at hbound
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hbound
      change positiveWindow (scaledPath c w) ≤ (k : ℝ) / (n + 1)
      rw [le_div_iff₀ (by positivity), mul_comm, ← show (c : ℝ) = (n : ℝ) + 1 by simp [c]]
      exact (scaled_window_le_clock w hc).trans hreal
    apply le_antisymm _ zero_le
    calc
      _ ≤ ⨅ n, W (S n) := le_iInf hle
      _ = W (⋂ n, S n) := (hanti.measure_iInter (fun n => (hm n).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩).symm
      _ = 0 := hzero
  rw [ae_iff]
  apply measure_mono_null (t := ⋃ k : ℕ, {w | lifetime 2 (fun t => w t) ≤ k}) _
    (measure_iUnion_null hk)
  intro w hw
  obtain ⟨k, hk'⟩ := exists_nat_ge (lifetime 2 (fun t => w t)).toNNReal
  exact mem_iUnion.mpr ⟨k, by
    change lifetime 2 (fun t => w t) ≤ k
    simpa only [ENNReal.coe_toNNReal hw, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hk'⟩

/-- The Brownian exponential clock has infinite lifetime at every nonnegative drift. -/
theorem BesselExistence.ae_nonnegDrift {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᵐ w ∂W, lifetime 2 (fun u => w u + ν * (u : ℝ)) = ⊤ := by
  filter_upwards [ae_infinite_lifetime_zero hW] with w hw
  apply top_unique
  rw [← hw]
  apply lintegral_mono
  intro s
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ ν * (s.toNNReal : ℝ) := by positivity
  linarith

/-- A stopped Bessel law exists for every index and positive starting point. -/
theorem exists_isStoppedBessel (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ P : Measure C(ℝ≥0, ℝ), IsStoppedBessel ν x P := by
  classical
  let W := BesselExistence.wiener
  have hW := BesselExistence.isBrownianReal_wiener
  let F₀ (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :=
    x * absorbedExponentialTimeChange 2 (fun u => w u + ν * (u : ℝ))
      ((t / (x ^ 2).toNNReal : ℝ≥0) : ℝ)
  have hcont : ∀ᵐ w ∂W, Continuous (F₀ w) := by
    have hgood : ∀ᵐ w ∂W,
        exponentialClockLifetime 2 (fun u => w u + ν * (u : ℝ)) = ⊤ ∨
          Tendsto (fun u : ℝ≥0 => w u + ν * (u : ℝ)) atTop atBot := by
      by_cases hν : ν < 0
      · exact (BesselExistence.ae_negativeDrift hW hν).mono fun _ hw => Or.inr hw.1
      · filter_upwards [BesselExistence.ae_nonnegDrift hW (le_of_not_gt hν)] with w hw
        exact Or.inl (by
          rw [exponentialClockLifetime_eq_lintegral
            (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w))]
          exact hw)
    filter_upwards [hgood] with w hw
    exact continuous_const.mul ((continuous_absorbed (continuous_driftedPath ν w) hw).comp
      (continuous_subtype_val.comp (continuous_id.div continuous_const (fun _ =>
        (Real.toNNReal_pos.mpr (sq_pos_of_pos hx)).ne'))))
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hcont)
  have hC (w : C(ℝ≥0, ℝ)) (hw : w ∉ N) : Continuous (F₀ w) :=
    not_not.mp (mt (fun h => hN (show w ∈ {a | ¬ Continuous (F₀ a)} from h)) hw)
  let F (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
    if h : w ∉ N then ⟨F₀ w, hC w h⟩ else 0
  have hm : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have heq : (fun w => F w t) = Nᶜ.indicator (fun w => F₀ w t) := by
      funext w
      by_cases hw : w ∈ N <;> simp [F, hw]
    rw [heq]
    apply Measurable.indicator _ hNm.compl
    exact measurable_const.mul (measurable_absorbedExponentialTimeChange_apply
      (measurable_driftedPath ν)
      (fun w => exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)) _)
  refine ⟨W.map F, W, F, inferInstance, hW, hm, rfl, ?_⟩
  have he : ∀ᵐ w ∂W, w ∉ N := ae_iff.mpr (by simpa using hN0)
  filter_upwards [he] with w hw t
  rw [show F w = ⟨F₀ w, hC w hw⟩ by exact dite_eq_left hw]
  change F₀ w t = _
  dsimp only [F₀]
  rw [lamperti_eq_absorbed
    (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w))]

private lemma measurableSet_absorbed :
    MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0} := by
  have hclosed (q : ℝ≥0) : IsClosed {w : C(ℝ≥0, ℝ) |
      ∃ s ∈ Icc (0 : ℝ≥0) q, w s = 0} := by
    have hprod : IsClosed {p : C(ℝ≥0, ℝ) × Icc (0 : ℝ≥0) q |
        p.1 p.2 = 0} := isClosed_eq (by fun_prop) continuous_const
    have : CompactSpace (Icc (0 : ℝ≥0) q) := isCompact_iff_compactSpace.mp isCompact_Icc
    convert isClosedMap_fst_of_compactSpace _ hprod using 1
    ext w
    simp [Set.mem_image]
  have hrepr : {w : C(ℝ≥0, ℝ) | ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0} =
      ⋂ q : ℚ≥0, {w | (∃ s ∈ Icc (0 : ℝ≥0) (q : ℝ≥0), w s = 0) → w q = 0} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h q
      rintro ⟨s, hs, hzero⟩
      exact h s q hs.2 hzero
    · intro h s t hst hzero
      by_contra ht
      have hnear : {u | w u ≠ 0} ∈ 𝓝[Ioi t] t :=
        (w.continuous.tendsto t).mono_left nhdsWithin_le_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds ht)
      obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
      obtain ⟨q, hq, hqb⟩ := BGW.Probability.exists_nnrat_btwn hb
      exact (hsub ⟨hq, hqb⟩) (h q ⟨s, ⟨bot_le, hst.trans hq.le⟩, hzero⟩)
  rw [hrepr]
  refine MeasurableSet.iInter fun q => ?_
  have heq : {w : C(ℝ≥0, ℝ) | (∃ s ∈ Icc (0 : ℝ≥0) (q : ℝ≥0), w s = 0) → w q = 0} =
      {w | ∃ s ∈ Icc (0 : ℝ≥0) (q : ℝ≥0), w s = 0}ᶜ ∪ {w | w q = 0} := by
    ext w
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  rw [heq]
  exact (hclosed q).measurableSet.compl.union
    (measurableSet_eq_fun (measurable_coordinate q) measurable_const)

/-- A stopped Bessel law is a probability law, starts at its prescribed value, and is
nonnegative and absorbed at zero. -/
theorem BesselExistence.path_properties {ν x : ℝ} (hx : 0 < x)
    {P : Measure C(ℝ≥0, ℝ)} (h : IsStoppedBessel ν x P) :
    IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, w 0 = x) ∧ (∀ᵐ w ∂P, ∀ t, 0 ≤ w t) ∧
      (∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) := by
  obtain ⟨W, F, hWp, hW, hm, rfl, he⟩ := h
  have hc : ∀ᵐ w ∂W,
      ∀ t : ℝ≥0, F w t = x * absorbedExponentialTimeChange 2
        (fun u => w u + ν * (u : ℝ)) ((t / (x ^ 2).toNNReal : ℝ≥0) : ℝ) :=
    he.mono fun w hw t => (hw t).trans (congrArg (x * ·) (lamperti_eq_absorbed
      (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)) _))
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hWp, ?_, ?_, ?_⟩
  · rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_coordinate 0)
      measurable_const)]
    filter_upwards [hc, hW.eval_zero_ae_eq_zero] with w hw hw0
    rw [hw 0, zero_div, NNReal.coe_zero,
      absorbedExponentialTimeChange_of_nonpos
        (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)) le_rfl]
    simp [hw0]
  · have hs : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ t, 0 ≤ w t} :=
      by
        simpa only [ofPred_forall] using (isClosed_iInter fun t : ℝ≥0 =>
          isClosed_le continuous_const (continuous_eval_const t :
            Continuous (fun w : C(ℝ≥0, ℝ) => w t))).measurableSet
    rw [ae_map_iff hm.aemeasurable hs]
    filter_upwards [hc] with w hw t
    rw [hw t]
    apply mul_nonneg hx.le
    unfold absorbedExponentialTimeChange
    split_ifs
    · exact (Real.exp_pos _).le
    · rfl
  · rw [ae_map_iff hm.aemeasurable measurableSet_absorbed]
    filter_upwards [hc] with w hw s t hst hzero
    rw [hw s] at hzero
    rw [hw t]
    have hdead : exponentialClockLifetime 2 (fun u => w u + ν * (u : ℝ)) ≤
        ENNReal.ofReal ((s / (x ^ 2).toNNReal : ℝ≥0) : ℝ) := by
      apply le_of_not_gt
      intro hlive
      rw [absorbedExponentialTimeChange_eq_exp hlive] at hzero
      exact (mul_pos hx (Real.exp_pos _)).ne' hzero
    rw [absorbedExponentialTimeChange_eq_zero (hdead.trans (ENNReal.ofReal_le_ofReal
      (NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right hst zero_le)))), mul_zero]

end SelfSimilarMarkovChains
