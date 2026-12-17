/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import BGW.ContinuumTrees.BrownianD
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Martingale problem for Brownian motion with drift

We define the generator `BesselExistence.driftGenerator ν` of Brownian motion with drift `ν` and
the Gaussian transition averages `BesselExistence.gaussianDriftMean`. Smooth compactly supported
tests have continuous, compactly supported generator and satisfy the Dynkin identity under the
Gaussian transition laws (`BesselExistence.gaussian_drift_dynkin`). Consequently they solve the
martingale problem in the coordinate filtration of path space
(`BesselExistence.driftedBrownian_martingale`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace SelfSimilarMarkovChains

/-- The generator of standard Brownian motion with drift. -/
@[expose] noncomputable def BesselExistence.driftGenerator (ν : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv g) z / 2 + ν * deriv g z

/-- The Brownian generator maps smooth tests to continuous functions. -/
theorem BesselExistence.continuous_driftGenerator (ν : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) : Continuous (driftGenerator ν g) := by
  have h₁ := (contDiff_infty_iff_deriv.mp hg).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact (h₂.continuous.div_const 2).add (continuous_const.mul h₁.continuous)

/-- The Brownian generator preserves compact support. -/
theorem BesselExistence.hasCompactSupport_driftGenerator (ν : ℝ) {g : ℝ → ℝ}
    (hc : HasCompactSupport g) : HasCompactSupport (driftGenerator ν g) := by
  refine hc.mono' fun u hu => ?_
  by_contra hn
  have h := deriv_of_notMem_tsupport (f := deriv g) (fun h => hn (tsupport_deriv_subset h))
  exact hu (by simp [driftGenerator, h, deriv_of_notMem_tsupport hn])

private lemma stdGaussian_ibp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    (∫ y, y * g y ∂gaussianReal 0 1) = ∫ y, deriv g y ∂gaussianReal 0 1 := by
  let p := gaussianPDFReal 0 1
  have hp (y : ℝ) : HasDerivAt p (-y * p y) y := by
    have h := ((((hasDerivAt_id y).pow 2).neg.div_const 2).exp).const_mul
      (1 / Real.sqrt (2 * Real.pi))
    simp only [p, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    convert h using 1
    · funext v
      rw [one_div]
      rfl
    · change -y * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2)) =
        1 / Real.sqrt (2 * Real.pi) *
          (Real.exp (-(y ^ 2) / 2) * (-(2 * y ^ (2 - 1) * 1) / 2))
      norm_num
      ring
  have hcg : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have hpcont : Continuous p := continuous_iff_continuousAt.mpr fun y => (hp y).continuousAt
  have hi₁ : Integrable (p * deriv g) :=
    (hpcont.mul hcg).integrable_of_hasCompactSupport hc.deriv.mul_left
  have hi₂ : Integrable ((fun y => -y * p y) * g) := by
    apply Continuous.integrable_of_hasCompactSupport _ hc.mul_left
    exact continuous_neg.mul (continuous_iff_continuousAt.mpr fun y => (hp y).continuousAt)
      |>.mul hg.continuous
  have hi₃ : Integrable (p * g) :=
    (continuous_iff_continuousAt.mpr fun y => (hp y).continuousAt |>.mul
      hg.continuous.continuousAt).integrable_of_hasCompactSupport hc.mul_left
  have hb := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => hp y) (fun y _ => (hg.differentiable (by simp) y).hasDerivAt) hi₁ hi₂ hi₃
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ y, p y * (y * g y)) = ∫ y, p y * deriv g y
  rw [show (∫ y, p y * deriv g y) = -∫ y, (-y * p y) * g y from hb]
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- The transition average of a function for Brownian motion with drift. -/
@[expose] noncomputable def BesselExistence.gaussianDriftMean (ν : ℝ) (g : ℝ → ℝ) (z t : ℝ) : ℝ :=
  ∫ y, g (z + ν * t + Real.sqrt t * y) ∂gaussianReal 0 1

private lemma continuous_gaussianDriftMean {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (ν z : ℝ) :
    Continuous (BesselExistence.gaussianDriftMean ν g z) := by
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  rw [continuous_iff_continuousAt]
  intro t
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => hg.comp (by fun_prop) |>.aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun y => hC _)
    (integrable_const C)
    (ae_of_all _ fun y => (show Continuous (fun s => g (z + ν * s + Real.sqrt s * y)) by
      fun_prop).tendsto t)

private lemma hasDerivAt_gaussianDriftMean {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (ν z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (BesselExistence.gaussianDriftMean ν g z)
      (BesselExistence.gaussianDriftMean ν (BesselExistence.driftGenerator ν g) z t) t := by
  let μ := gaussianReal 0 1
  let a (s y : ℝ) := z + ν * s + Real.sqrt s * y
  let F (s y : ℝ) := g (a s y)
  let D (s y : ℝ) := deriv g (a s y) * (ν + (2 * Real.sqrt s)⁻¹ * y)
  have hc' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hc'' : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hc').2
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  obtain ⟨C, hC⟩ := hgc.deriv.exists_bound_of_continuous hc'.continuous
  obtain ⟨E, hE⟩ := hgc.deriv.deriv.exists_bound_of_continuous hc''.continuous
  have hC0 := (norm_nonneg _).trans (hC 0)
  let K := (2 * Real.sqrt (t / 2))⁻¹
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hi : Integrable (fun y : ℝ => y) μ := (memLp_id_gaussianReal 1).integrable (by simp)
  have ha (s : ℝ) : Continuous (a s) := by unfold a; fun_prop
  have hD (s : ℝ) : Continuous (D s) := (hc'.continuous.comp (ha s)).mul (by fun_prop)
  have hin : Integrable (F t) μ :=
    Integrable.of_bound (hg.continuous.comp (ha t)).aestronglyMeasurable B
      (ae_of_all _ fun y => hB _)
  have hdiff : ∀ s ∈ Ioi (t / 2), ∀ y, HasDerivAt (fun r => F r y) (D s y) s := by
    intro s hs y
    have hs0 : 0 < s := (half_pos ht).trans hs
    have h₁ := (hasDerivAt_id s).const_mul ν |>.const_add z
    have h₂ := (Real.hasDerivAt_sqrt hs0.ne').mul_const y
    have hr : HasDerivAt (fun r => a r y) (ν + (2 * Real.sqrt s)⁻¹ * y) s := by
      simpa only [a, Pi.add_def, id_eq, one_div, mul_one] using h₁.add h₂
    exact (hg.differentiable (by simp) (a s y)).hasDerivAt.comp s hr
  have hbound : ∀ᵐ y ∂μ, ∀ s ∈ Ioi (t / 2), ‖D s y‖ ≤ C * (‖ν‖ + K * ‖y‖) := by
    filter_upwards with y s hs
    have hs0 : 0 < s := (half_pos ht).trans hs
    have hKs : (2 * Real.sqrt s)⁻¹ ≤ K :=
      (inv_le_inv₀ (by positivity) (by positivity)).2
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt hs)) (by positivity))
    have hnorm : ‖ν + (2 * Real.sqrt s)⁻¹ * y‖ ≤ ‖ν‖ + K * ‖y‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.sqrt s)⁻¹)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hKs (norm_nonneg _)) _
    change ‖deriv g (a s y) * (ν + (2 * Real.sqrt s)⁻¹ * y)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC _) hnorm (norm_nonneg _) hC0
  have hbint : Integrable (fun y : ℝ => C * (‖ν‖ + K * ‖y‖)) μ :=
    ((integrable_const ‖ν‖).add (hi.norm.const_mul K)).const_mul C
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s => (hg.continuous.comp (ha s)).aestronglyMeasurable)
    hin (hD t).aestronglyMeasurable hbound hbint
    (ae_of_all _ fun y s hs => hdiff s hs y)).2
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (Real.sqrt t) hsqrt.ne').trans
    (Homeomorph.addLeft (z + ν * t))
  have hga : ContDiff ℝ ∞ (fun y => deriv g (a t y)) := by
    apply hc'.comp
    unfold a
    fun_prop
  have hsupp : HasCompactSupport (fun y => deriv g (a t y)) :=
    hgc.deriv.comp_homeomorph e
  have hderiv (y : ℝ) : deriv (fun v => deriv g (a t v)) y =
      deriv (deriv g) (a t y) * Real.sqrt t := by
    have hh := ((hc'.differentiable (by simp)) (a t y)).hasDerivAt.comp y
      (((hasDerivAt_id y).const_mul (Real.sqrt t)).const_add (z + ν * t))
    simpa only [Function.comp_def, mul_one] using hh.deriv
  have hstein := stdGaussian_ibp hga hsupp
  simp_rw [hderiv] at hstein
  have hj₁ : Integrable (fun y => deriv g (a t y)) μ :=
    Integrable.of_bound (hc'.continuous.comp (ha t)).aestronglyMeasurable C
      (ae_of_all _ fun y => hC _)
  have hj₂ : Integrable (fun y => deriv (deriv g) (a t y)) μ :=
    Integrable.of_bound (hc''.continuous.comp (ha t)).aestronglyMeasurable E
      (ae_of_all _ fun y => hE _)
  have hj₃ : Integrable (fun y => y * deriv g (a t y)) μ := by
    have hcont : Continuous (fun y => y * deriv g (a t y)) :=
      continuous_id.mul (hc'.continuous.comp (ha t))
    apply (hi.norm.const_mul C).mono' hcont.aestronglyMeasurable
    filter_upwards with y
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hder' : HasDerivAt (BesselExistence.gaussianDriftMean ν g z)
      (∫ y, D t y ∂μ) t := hder
  convert hder' using 1
  change (∫ y, deriv (deriv g) (a t y) / 2 + ν * deriv g (a t y) ∂μ) = ∫ y, D t y ∂μ
  dsimp only [D]
  simp_rw [show ∀ y, deriv g (a t y) * (ν + (2 * Real.sqrt t)⁻¹ * y) =
    ν * deriv g (a t y) + (2 * Real.sqrt t)⁻¹ * (y * deriv g (a t y)) by intro; ring]
  rw [integral_add (hj₂.div_const _) (hj₁.const_mul _),
    integral_add (hj₁.const_mul _) (hj₃.const_mul _), integral_div]
  simp_rw [integral_const_mul]
  change (∫ y, deriv (deriv g) (a t y) ∂gaussianReal 0 1) / 2 +
    ν * (∫ y, deriv g (a t y) ∂gaussianReal 0 1) = _
  rw [hstein, integral_mul_const]
  field_simp
  dsimp only [μ]
  ring

/-- The Gaussian transition averages of a compactly supported smooth test satisfy
the integral form of the backward equation for Brownian motion with drift. -/
theorem BesselExistence.gaussian_drift_dynkin (ν z : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {t : ℝ} (ht : 0 ≤ t) :
    gaussianDriftMean ν g z t - g z =
      ∫ s in (0 : ℝ)..t, gaussianDriftMean ν (driftGenerator ν g) z s := by
  have hgc := BesselExistence.continuous_driftGenerator ν hg
  have hgs := BesselExistence.hasCompactSupport_driftGenerator ν hc
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (continuous_gaussianDriftMean hg.continuous hc ν z).continuousOn
    (fun u hu => hasDerivAt_gaussianDriftMean hg hc ν z hu.1)
    ((continuous_gaussianDriftMean hgc hgs ν z).intervalIntegrable 0 t)
  simpa [gaussianDriftMean] using key.symm

open BesselExistence

/-- Adding a linear drift preserves continuity of each coordinate path. -/
theorem BesselExistence.continuous_driftedPath (ν : ℝ) (w : C(ℝ≥0, ℝ)) :
    Continuous (fun u : ℝ≥0 => w u + ν * (u : ℝ)) :=
  w.continuous.add (continuous_const.mul continuous_subtype_val)

/-- Evaluation with linear drift is jointly measurable in path and time. -/
theorem BesselExistence.measurable_driftedPath (ν : ℝ) :
    Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2 + ν * (p.2 : ℝ)) := by
  fun_prop

/-- The filtration generated by the nonnegative-time path coordinates. -/
abbrev BesselExistence.coordFiltration : Filtration ℝ≥0 (inferInstance :
    MeasurableSpace C(ℝ≥0, ℝ)) :=
  pathFiltration (fun t (w : C(ℝ≥0, ℝ)) => w t) measurable_coordinate

/-- Every earlier path coordinate is measurable in the coordinate filtration. -/
theorem BesselExistence.measurable_coord_before {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[coordFiltration t] (fun w : C(ℝ≥0, ℝ) => w s) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun u _ =>
    MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w u) inferInstance) s hst)

/-- The coordinate process is strongly adapted to its natural filtration. -/
theorem BesselExistence.adapted_coord : StronglyAdapted coordFiltration (fun t w => w t) :=
  fun t => (measurable_coord_before (le_refl t)).stronglyMeasurable

/-- The running time integral of a progressively measurable process is strongly adapted. -/
theorem BesselExistence.adapted_timeIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStronglyProgressive ℱ Y) :
    StronglyAdapted ℱ (fun t w => ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal w) := by
  intro t
  have heq : (fun w => ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal w) =
      fun w => ∫ s in Ioc (0 : ℝ) (t : ℝ), Y (min s.toNNReal t) w := by
    funext w
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change Y s.toNNReal w = Y (min s.toNNReal t) w
    rw [min_eq_left (NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal s hs.1.le]; exact hs.2))]
  change StronglyMeasurable[ℱ t] (fun w => ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal w)
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  have hm : Measurable (fun s : ℝ => (⟨min s.toNNReal t, min_le_right _ _⟩ : Iic t)) :=
    (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hf := (hY t).comp_measurable ((hm.comp measurable_snd).prodMk measurable_fst :
    Measurable (fun p : Ω × ℝ => ((⟨min p.2.toNNReal t, min_le_right _ _⟩ : Iic t), p.1)))
  exact hf.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))

private lemma gaussianReal_map_sqrt (t : ℝ≥0) :
    (gaussianReal 0 1).map (fun y => Real.sqrt (t : ℝ) * y) = gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  exact Real.sq_sqrt t.coe_nonneg

private lemma setIntegral_drifted_transition {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    (ν : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, ℝ)}
    (hA : MeasurableSet[coordFiltration s] A) :
    (∫ w in A, g (w t + ν * (t : ℝ)) ∂W) =
      ∫ w in A, BesselExistence.gaussianDriftMean ν g (w s + ν * (s : ℝ))
        ((t : ℝ) - (s : ℝ)) ∂W := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let past (w : C(ℝ≥0, ℝ)) (r : Iic s) := w r
  let incr (w : C(ℝ≥0, ℝ)) := w t - w s
  let d := t - s
  have hd : (d : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  have hp : Measurable past := Measurable.of_eval (fun r => measurable_coordinate r)
  have hi : Measurable incr := (measurable_coordinate t).sub (measurable_coordinate s)
  have hI : IndepFun past incr W := by
    have hc' := ((hW.indepFun_shift s).comp
      (measurable_pi_apply d) measurable_id).symm
    simpa [incr, past, Function.comp_def, d, add_comm s (t - s), tsub_add_cancel_of_le hst]
      using hc'
  have hlaw : W.map incr = gaussianReal 0 d := by
    have hn : nndist (t : ℝ) (s : ℝ) = d := by
      apply NNReal.coe_injective
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)), hd]
    rw [← hn]
    exact (hW.hasLaw_sub t s).map_eq
  have hEq : coordFiltration s = MeasurableSpace.comap past inferInstance :=
    Filtration.natural_eq_comap _ (fun t => (measurable_coordinate t).stronglyMeasurable) s
  rw [hEq] at hA
  obtain ⟨S, hS, rfl⟩ := hA
  let H (p : (Iic s → ℝ) × ℝ) :=
    S.indicator (fun v => g (v ⟨s, le_rfl⟩ + ν * (t : ℝ) + p.2)) p.1
  have hH : Measurable H := by
    change Measurable ((Prod.fst ⁻¹' S).indicator
      (fun p : (Iic s → ℝ) × ℝ => g (p.1 ⟨s, le_rfl⟩ + ν * (t : ℝ) + p.2)))
    exact (hg.measurable.comp (by fun_prop)).indicator (hS.preimage measurable_fst)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg
  have hnorm (p : (Iic s → ℝ) × ℝ) : ‖H p‖ ≤ M := by
    by_cases h : p.1 ∈ S
    · simpa only [H, indicator_of_mem h] using hM _
    · change ‖S.indicator _ p.1‖ ≤ _
      rw [indicator_of_notMem h, norm_zero]
      exact (norm_nonneg _).trans (hM 0)
  rw [← hd]
  have hprod := hI.map_prod_eq_prod_map_map hp.aemeasurable hi.aemeasurable
  calc
    _ = ∫ w, H (past w, incr w) ∂W := by
      rw [← integral_indicator (hp hS)]
      apply integral_congr_ae (ae_of_all _ fun w => ?_)
      change (past ⁻¹' S).indicator _ w = S.indicator _ (past w)
      by_cases hw : past w ∈ S
      · rw [indicator_of_mem (show w ∈ past ⁻¹' S from hw), indicator_of_mem hw]
        change g (w t + ν * (t : ℝ)) = g (w s + ν * (t : ℝ) + (w t - w s))
        congr 1
        ring
      · rw [indicator_of_notMem (show w ∉ past ⁻¹' S from hw), indicator_of_notMem hw]
    _ = ∫ p, H p ∂(W.map past).prod (gaussianReal 0 d) := by
      rw [← hlaw, ← hprod, integral_map (hp.prodMk hi).aemeasurable
        hH.stronglyMeasurable.aestronglyMeasurable]
    _ = ∫ v, S.indicator (fun v => BesselExistence.gaussianDriftMean ν g
          (v ⟨s, le_rfl⟩ + ν * (s : ℝ)) (d : ℝ)) v ∂W.map past := by
      have := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2
        (show IsProbabilityMeasure W from inferInstance)
      rw [integral_prod H (Integrable.of_bound hH.aestronglyMeasurable M (ae_of_all _ hnorm))]
      apply integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases hv : v ∈ S
      · simp only [H, indicator_of_mem hv, BesselExistence.gaussianDriftMean]
        rw [← gaussianReal_map_sqrt d, integral_map (by fun_prop) (by fun_prop)]
        apply integral_congr_ae (ae_of_all _ fun y => ?_)
        congr 1
        rw [hd]
        ring
      · simp [H, indicator_of_notMem hv]
    _ = _ := by
      rw [integral_map hp.aemeasurable, ← integral_indicator (hp hS)]
      · rfl
      · unfold BesselExistence.gaussianDriftMean
        apply Measurable.aestronglyMeasurable
        refine Measurable.indicator ?_ hS
        have hK : Measurable (fun p : (Iic s → ℝ) × ℝ =>
            g (p.1 ⟨s, le_rfl⟩ + ν * (s : ℝ) + ν * (d : ℝ) + Real.sqrt (d : ℝ) * p.2)) :=
          hg.measurable.comp (by fun_prop)
        exact hK.stronglyMeasurable.integral_prod_right'.measurable

private lemma integral_time_swap {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω}
    [IsFiniteMeasure W] {H : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry H))
    {C : ℝ} (hC : ∀ w u, ‖H w u‖ ≤ C) (A : Set Ω) {a b : ℝ} (hab : a ≤ b) :
    (∫ w in A, (∫ u in a..b, H w u) ∂W) = ∫ u in a..b, ∫ w in A, H w u ∂W := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  apply integral_integral_swap
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p => hC p.1 p.2)

private lemma continuous_gaussianDriftMean_pair {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (ν : ℝ) :
    Continuous (fun p : ℝ × ℝ => BesselExistence.gaussianDriftMean ν g p.1 p.2) := by
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun s => (hg.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun y => hC _
  · exact integrable_const C
  · exact ae_of_all _ fun y =>
      (show Continuous (fun p : ℝ × ℝ => g (p.1 + ν * p.2 + Real.sqrt p.2 * y)) by
        fun_prop).tendsto p

private lemma norm_gaussianDriftMean_le (ν : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (z t : ℝ) :
    ‖BesselExistence.gaussianDriftMean ν g z t‖ ≤ C := by
  have hm : Continuous (fun y => g (z + ν * t + Real.sqrt t * y)) :=
    hg.comp (by fun_prop)
  have hi := Integrable.of_bound (μ := gaussianReal 0 1) hm.aestronglyMeasurable C
    (ae_of_all _ fun _ => hC _)
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono hi.norm (integrable_const C) (fun _ => hC _)).trans_eq (by simp)

/-- Set integral identities characterize a strongly adapted integrable martingale. -/
theorem BesselExistence.isMartingale_of_setIntegral {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω}
    [IsFiniteMeasure W] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {M : ℝ≥0 → Ω → ℝ} (ha : StronglyAdapted ℱ M) (hi : ∀ t, Integrable (M t) W)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ w in A, M t w ∂W = ∫ w in A, M s w ∂W) :
    Martingale M ℱ W := by
  refine ⟨ha, fun s t hst => ?_⟩
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (ℱ.le s)
    (fun A _ _ => integrable_condExp.integrableOn) (fun A _ _ => (hi s).integrableOn) _
    stronglyMeasurable_condExp.aestronglyMeasurable (ha s).aestronglyMeasurable
  intro A hA _
  rw [setIntegral_condExp (ℱ.le s) (hi t) hA]
  exact h s t hst A hA

/-- Smooth compactly supported tests of drifted Brownian motion satisfy the martingale
problem for the drifted Brownian generator in the raw coordinate filtration. -/
theorem BesselExistence.driftedBrownian_martingale {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    (ν : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Martingale (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) =>
      g (w t + ν * (t : ℝ)) - g (w 0) -
        ∫ u in (0 : ℝ)..(t : ℝ), driftGenerator ν g (w u.toNNReal + ν * (u.toNNReal : ℝ)))
      (pathFiltration (fun t (w : C(ℝ≥0, ℝ)) => w t) measurable_coordinate) W := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let Z (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t + ν * (t : ℝ)
  let G := driftGenerator ν g
  let M (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :=
    g (Z t w) - g (w 0) - ∫ u in (0 : ℝ)..(t : ℝ), G (Z u.toNNReal w)
  change Martingale M coordFiltration W
  have hGc : Continuous G := continuous_driftGenerator ν hg
  have hGs : HasCompactSupport G := hasCompactSupport_driftGenerator ν hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨C, hC⟩ := hGs.exists_bound_of_continuous hGc
  have hz : StronglyAdapted coordFiltration Z := fun t =>
    (adapted_coord t).add stronglyMeasurable_const
  have hGa : StronglyAdapted coordFiltration (fun t w => G (Z t w)) := fun t =>
    hGc.comp_stronglyMeasurable (hz t)
  have hGprog := hGa.isStronglyProgressive_of_continuous
    (fun w => hGc.comp (continuous_driftedPath ν w))
  have hma : StronglyAdapted coordFiltration M := by
    intro t
    have hzero := (measurable_coord_before (show 0 ≤ t from zero_le)).stronglyMeasurable
    have hsub := (hg.continuous.comp_stronglyMeasurable (hz t)).sub
      (hg.continuous.comp_stronglyMeasurable hzero)
    exact hsub.sub (adapted_timeIntegral hGprog t)
  have hGi (w : C(ℝ≥0, ℝ)) (a b : ℝ) : IntervalIntegrable (fun u => G (Z u.toNNReal w))
      volume a b :=
    (hGc.comp ((continuous_driftedPath ν w).comp continuous_real_toNNReal)).intervalIntegrable a b
  have hMi (t : ℝ≥0) : Integrable (M t) W := by
    refine Integrable.of_bound ((hma t).mono (coordFiltration.le t)).aestronglyMeasurable
      (B + B + C * |(t : ℝ) - 0|) (ae_of_all _ fun w => ?_)
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => hC _)))
  apply isMartingale_of_setIntegral hma hMi
  intro s t hst A hA
  have hsle : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  let Δ := (t : ℝ) - s
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hsle
  have hdt : Δ + (s : ℝ) = t := sub_add_cancel _ _
  have hgz (r : ℝ≥0) : Integrable (fun w => g (Z r w)) (W.restrict A) :=
    Integrable.of_bound (hg.continuous.comp_stronglyMeasurable
      ((hz r).mono (coordFiltration.le r))).aestronglyMeasurable B (ae_of_all _ fun _ => hB _)
  let U (w : C(ℝ≥0, ℝ)) (u : ℝ) := gaussianDriftMean ν G (Z s w) u
  have hUm : Measurable (Function.uncurry U) :=
    (continuous_gaussianDriftMean_pair hGc hGs ν).measurable.comp
      ((((hz s).mono (coordFiltration.le s)).measurable.comp measurable_fst).prodMk measurable_snd)
  have hSwap := integral_time_swap (W := W) hUm (fun w u =>
    norm_gaussianDriftMean_le ν hGc hC (Z s w) u) A hΔ
  have hdiff : (∫ w in A, g (Z t w) - g (Z s w) ∂W) =
      ∫ w in A, (∫ u in (s : ℝ)..(t : ℝ), G (Z u.toNNReal w)) ∂W := by
    rw [integral_sub (hgz t) (hgz s), setIntegral_drifted_transition hW ν hg.continuous hc hst hA]
    have hmm : Measurable (fun w => gaussianDriftMean ν g (Z s w) Δ) :=
      (continuous_gaussianDriftMean_pair hg.continuous hc ν).measurable.comp
        (((hz s).mono (coordFiltration.le s)).measurable.prodMk measurable_const)
    have hmean : Integrable (fun w => gaussianDriftMean ν g (Z s w) Δ) (W.restrict A) :=
      Integrable.of_bound hmm.aestronglyMeasurable B (ae_of_all _ fun w =>
        norm_gaussianDriftMean_le ν hg.continuous hB (Z s w) Δ)
    rw [← integral_sub hmean (hgz s)]
    simp_rw [gaussian_drift_dynkin ν _ hg hc hΔ]
    change (∫ w in A, (∫ u in (0 : ℝ)..Δ, U w u) ∂W) = _
    rw [hSwap, integral_time_swap (W := W) (H := fun w u => G (Z u.toNNReal w)) (by
      exact hGc.measurable.comp ((measurable_driftedPath ν).comp
        (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))
      (fun w u => hC _) A hsle]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun u => ∫ w in A, G (Z u.toNNReal w) ∂W) (a := 0) (b := Δ) (s : ℝ)
    rw [zero_add, hdt] at hshift
    rw [← hshift]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hΔ]
    intro u hu
    have hus : (s : ℝ) ≤ u + (s : ℝ) := by linarith [hu.1]
    have hu0 : 0 ≤ u + (s : ℝ) := s.coe_nonneg.trans hus
    have hs' : s ≤ (u + (s : ℝ)).toNNReal := NNReal.coe_le_coe.mp (by simpa [hu0] using hus)
    change (∫ w in A, U w u ∂W) = ∫ w in A, G (Z (u + (s : ℝ)).toNNReal w) ∂W
    dsimp only [Z, U]
    rw [setIntegral_drifted_transition hW ν hGc hGs hs' hA, Real.coe_toNNReal _ hu0,
      add_sub_cancel_right]
  have htime : Integrable (fun w => ∫ u in (s : ℝ)..(t : ℝ), G (Z u.toNNReal w))
      (W.restrict A) := by
    have hm : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ => G (Z p.2.toNNReal p.1)) :=
      hGc.measurable.comp ((measurable_driftedPath ν).comp
        (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
    apply Integrable.of_bound _ (C * |(t : ℝ) - s|)
      (ae_of_all _ fun w => intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => hC _))
    simp only [intervalIntegral.integral_of_le hsle]
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply sub_eq_zero.mp
  rw [← integral_sub (hMi t).integrableOn (hMi s).integrableOn]
  simp_rw [show ∀ w, M t w - M s w =
      (g (Z t w) - g (Z s w)) - ∫ u in (s : ℝ)..(t : ℝ), G (Z u.toNNReal w) by
    intro w
    have had := intervalIntegral.integral_add_adjacent_intervals
      (hGi w 0 s) (hGi w s t)
    dsimp only [M]
    rw [← had]
    ring]
  have hdz : Integrable (fun w => g (Z t w) - g (Z s w)) (W.restrict A) :=
    (hgz t).sub (hgz s)
  rw [integral_sub hdz htime, hdiff, sub_self]

end SelfSimilarMarkovChains
