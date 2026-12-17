/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Proofs.BesselExistence
public import SelfSimilarMarkovChains.Proofs.BesselUniqueness
public import SelfSimilarMarkovChains.Bridges.Clock
public import Mathlib.Probability.Distributions.Gamma

/-!
# The lifetime of Brownian motion with negative drift is an inverse gamma variable

For Brownian motion with drift `-a`, `a > 0`, the exponential-clock lifetime with exponent two
has the law of `1 / (2 g)` where `g` is a gamma variable of shape `a`
(`map_lifetime_drifted_brownian`). The proof identifies the survival function through the
explicit backward Laplace formula of the stopped Bessel process
(`map_lifetime_drifted_brownian_of_backward_formula`), after showing that Brownian coordinate
laws agree (`eq_of_brownian_coordinates`). Consequences are the formulas for integrals and
moments of the rescaled lifetime, such as `lintegral_scaled_lifetime_drifted_brownian_rpow`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

private lemma lintegral_gamma_kernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (a - 1) * Real.exp (-(r * z)))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, ofReal_integral_eq_lintegral_ofReal]
  · have h := (Real.GammaIntegral_convergent ha).const_mul ((1 / r) ^ (a - 1))
    have hi := (integrableOn_Ioi_comp_mul_left_iff _ 0 hr).mpr
      (by simpa only [IntegrableOn, mul_zero] using h)
    refine hi.congr (ae_restrict_iff' measurableSet_Ioi |>.mpr (ae_of_all _ fun z hz => ?_))
    change (1 / r) ^ (a - 1) * (Real.exp (-(r * z)) * (r * z) ^ (a - 1)) = _
    rw [Real.mul_rpow hr.le (le_of_lt hz)]
    have he : (1 / r) ^ (a - 1) * r ^ (a - 1) = 1 := by
      rw [← Real.mul_rpow (by positivity) hr.le]
      simp [hr.ne']
    calc
      _ = ((1 / r) ^ (a - 1) * r ^ (a - 1)) *
          (z ^ (a - 1) * Real.exp (-(r * z))) := by ring
      _ = _ := by rw [he, one_mul]
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun z hz =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hz) _) (Real.exp_pos _).le)

private abbrev Paths := C(ℝ≥0, ℝ)

private noncomputable def driftLifetime (a : ℝ) (w : Paths) : ℝ≥0∞ :=
  lifetime 2 (fun u => w u + (-a) * (u : ℝ))

private lemma measurable_driftLifetime (a : ℝ) : Measurable (driftLifetime a) := by
  exact measurable_lifetime
    (fun w => (BesselExistence.continuous_driftedPath (-a) w).isCadlag)
    (fun t => (measurable_coordinate t).add_const ((-a) * (t : ℝ))) 2

/-- The Brownian coordinate laws on continuous path space agree. -/
theorem eq_of_brownian_coordinates {W V : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t w => w t) W)
    (hV : IsBrownianReal (fun t w => w t) V) : W = V := by
  let e (w : Paths) : ℝ≥0 → ℝ := w
  have he : Measurable e := Measurable.of_eval measurable_coordinate
  have hlim (M : Measure Paths) (hM : IsBrownianReal (fun t w => w t) M) :
      IsProjectiveLimit (M.map e) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict he]
    exact (hM.toIsPreBrownianReal.hasLaw I).map_eq
  have hmaps := (hlim W hW).unique (hlim V hV)
  have hc : (inferInstance : MeasurableSpace Paths) = MeasurableSpace.comap e inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  ext s hs
  have hs' : @MeasurableSet Paths (MeasurableSpace.comap e inferInstance) s := hc ▸ hs
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply he hS, hmaps, Measure.map_apply he hS]

private lemma ae_gamma_pos (a : ℝ) : ∀ᵐ g ∂gammaMeasure a 1, 0 < g := by
  rw [ae_iff]
  simp only [not_lt]
  change gammaMeasure a 1 (Iic 0) = 0
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume))]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- The real moments of a scaled reciprocal gamma variable, written as a nonnegative integral. -/
theorem lintegral_scaled_reciprocal_gamma_rpow {a q c : ℝ}
    (hq : 0 ≤ q) (hqa : q < a) (hc : 0 < c) :
    (∫⁻ g, ENNReal.ofReal (1 / (2 * c * g)) ^ q ∂gammaMeasure a 1) =
      ENNReal.ofReal ((1 / (2 * c)) ^ q * (Real.Gamma (a - q) / Real.Gamma a)) := by
  have ha := lt_of_le_of_lt hq hqa
  have hG := Real.Gamma_pos_of_pos ha
  let k := (1 / (2 * c)) ^ q / Real.Gamma a
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hm : Measurable (fun g : ℝ => ENNReal.ofReal (1 / (2 * c * g)) ^ q) := by
    exact ENNReal.continuous_rpow_const.measurable.comp (by fun_prop)
  have hzero : (gammaMeasure a 1).restrict (Ioi 0) = gammaMeasure a 1 :=
    Measure.restrict_eq_self_of_ae_mem (ae_gamma_pos a)
  have hd : Measurable (gammaPDF a 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  rw [← hzero, gammaMeasure, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ hd hm]
  calc
    _ = ∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal k *
          ENNReal.ofReal (g ^ ((a - q) - 1) * Real.exp (-(1 * g))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro g (hg : 0 < g)
      simp only [Pi.mul_apply]
      rw [gammaPDF_of_nonneg hg.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk]
      congr 1
      rw [show (1 : ℝ) / (2 * c * g) = (1 / (2 * c)) * g⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_eq_inv_rpow,
        show a - q - 1 = (a - 1) + (-q) by ring, Real.rpow_add hg]
      simp only [Real.one_rpow]
      dsimp [k]
      ring
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_gamma_kernel (sub_pos.mpr hqa) zero_lt_one]
      simp only [div_one, Real.one_rpow, one_mul]
      rw [← ENNReal.ofReal_mul hk]
      congr 1
      dsimp [k]
      ring

private noncomputable def backwardValueAtOne (a t l : ℝ) : ℝ :=
  (1 + 2 * l * t) ^ (-(a + 1)) * Real.exp (-(l / (1 + 2 * l * t)))

private lemma gamma_backward_substitution {a t : ℝ} (ht : 0 < t) :
    (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal
      (l ^ (a - 1) * backwardValueAtOne a t l)) =
    ∫⁻ z in Ioo 0 (1 / (2 * t)), ENNReal.ofReal (z ^ (a - 1) * Real.exp (-z)) := by
  let d (l : ℝ) := 1 + 2 * l * t
  let z (l : ℝ) := l / d l
  have hd (l : ℝ) (hl : 0 < l) : 0 < d l := by dsimp [d]; positivity
  have hz' (l : ℝ) (hl : 0 < l) : HasDerivWithinAt z ((d l)⁻¹ ^ 2) (Ioi 0) l := by
    have hD : HasDerivAt d (2 * t) l := by
      simpa [d, mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id l).const_mul (2 * t)).const_add 1
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_id l).div hD (hd l hl).ne' using 1
    · rfl
    · rw [inv_pow]
      dsimp [d]
      ring
  have himage : z '' Ioi 0 = Ioo 0 (1 / (2 * t)) := by
    ext x
    constructor
    · rintro ⟨l, (hl : 0 < l), rfl⟩
      refine ⟨div_pos hl (hd l hl), ?_⟩
      dsimp [z]
      rw [div_lt_div_iff₀ (hd l hl) (by positivity)]
      dsimp [d]
      linarith
    · rintro ⟨(hx : 0 < x), (hx' : x < 1 / (2 * t))⟩
      have hden : 0 < 1 - 2 * t * x := by
        have h := (lt_div_iff₀ (show 0 < 2 * t by positivity)).mp hx'
        linarith [mul_comm x (2 * t)]
      refine ⟨x / (1 - 2 * t * x), div_pos hx hden, ?_⟩
      have hl := hd _ (div_pos hx hden)
      dsimp [z]
      apply (div_eq_iff (ne_of_gt hl)).2
      dsimp [d]
      simp only [div_eq_mul_inv]
      linear_combination x * (mul_inv_cancel₀ hden.ne')
  have hinj : InjOn z (Ioi 0) := by
    intro l hl m hm h
    have h' := (div_eq_div_iff (hd l hl).ne' (hd m hm).ne').1 h
    dsimp [d] at h'
    linarith
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hz' hinj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l (hl : 0 < l)
  have hdl := hd l hl
  dsimp only
  rw [abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change l ^ (a - 1) * ((d l) ^ (-(a + 1)) * Real.exp (-z l)) =
    (d l)⁻¹ ^ 2 * (z l ^ (a - 1) * Real.exp (-z l))
  dsimp only [z]
  rw [Real.div_rpow hl.le hdl.le, inv_pow, ← Real.rpow_natCast,
    Nat.cast_ofNat, ← Real.rpow_neg hdl.le, div_eq_mul_inv, div_eq_mul_inv,
    ← Real.rpow_neg hdl.le]
  have hp : (d l) ^ (-(a + 1)) = (d l) ^ (-2 : ℝ) * (d l) ^ (-(a - 1)) := by
    rw [← Real.rpow_add hdl, show -(a + 1) = -2 + -(a - 1) by ring]
  rw [hp]
  ring

private noncomputable def laplaceKernel (a l y : ℝ) : ℝ :=
  (y ^ 2) ^ a * Real.exp (-l * y ^ 2)

private lemma integrable_laplaceKernel {a : ℝ} (ha : 0 < a) {P : Measure Paths}
    [IsFiniteMeasure P] (t : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    Integrable (fun w => laplaceKernel a l (w t)) P := by
  let f (z : ℝ) := z ^ a * Real.exp (-l * z)
  have hc : Continuous f := (Real.continuous_rpow_const ha.le).mul (by fun_prop)
  have hlim : Tendsto f atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a l hl
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    hc.continuousOn
  have hm : Measurable (fun w : Paths => laplaceKernel a l (w t)) := by
    unfold laplaceKernel
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (max C 1) (ae_of_all _ fun w => ?_)
  change ‖f (w t ^ 2)‖ ≤ max C 1
  by_cases hw : w t ^ 2 ≤ b
  · exact (hC _ ⟨sq_nonneg _, hw⟩).trans (le_max_left _ _)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
    exact (hb _ (le_of_not_ge hw)).le.trans (le_max_right _ _)

private lemma lintegral_weighted_laplaceKernel {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l ^ (a - 1) / Real.Gamma a) *
      ENNReal.ofReal (laplaceKernel a l y)) = if y = 0 then 0 else 1 := by
  by_cases hy : y = 0
  · subst y
    simp [laplaceKernel, Real.zero_rpow ha.ne']
  have hr : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hg := Real.Gamma_pos_of_pos ha
  rw [ite_eq_right hy]
  calc
    _ = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal ((y ^ 2) ^ a / Real.Gamma a) *
        ENNReal.ofReal (l ^ (a - 1) * Real.exp (-(y ^ 2 * l))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro l (hl : 0 < l)
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold laplaceKernel
      rw [show -l * y ^ 2 = -(y ^ 2 * l) by ring]
      ring
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_gamma_kernel ha hr,
        ← ENNReal.ofReal_mul (by positivity)]
      have hp : (y ^ 2) ^ a * (1 / (y ^ 2)) ^ a = 1 := by
        rw [← Real.mul_rpow hr.le (by positivity), mul_one_div, div_self hr.ne', Real.one_rpow]
      rw [show (y ^ 2) ^ a / Real.Gamma a * ((1 / y ^ 2) ^ a * Real.Gamma a) =
        ((y ^ 2) ^ a * (1 / y ^ 2) ^ a) * (Real.Gamma a / Real.Gamma a) by ring]
      rw [hp, div_self hg.ne', mul_one, ENNReal.ofReal_one]

private lemma bessel_survival_of_explicit_laplace {a : ℝ} (ha : 0 < a) {P : Measure Paths}
    [IsFiniteMeasure P] {t : ℝ≥0} (ht : 0 < t)
    (hpos : ∀ᵐ w ∂P, 0 ≤ w t)
    (hL : ∀ l > 0, (∫ w, laplaceKernel a l (w t) ∂P) = backwardValueAtOne a t l) :
    P {w | 0 < w t} = ∫⁻ z in Ioo 0 (1 / (2 * (t : ℝ))), gammaPDF a 1 z := by
  let k (l : ℝ) := ENNReal.ofReal (l ^ (a - 1) / Real.Gamma a)
  have hg := Real.Gamma_pos_of_pos ha
  have hmeas : MeasurableSet {w : Paths | 0 < w t} :=
    measurableSet_lt measurable_const (measurable_coordinate t)
  calc
    _ = ∫⁻ w, (∫⁻ l in Ioi (0 : ℝ), k l * ENNReal.ofReal (laplaceKernel a l (w t))) ∂P := by
      rw [← lintegral_indicator_one hmeas]
      apply lintegral_congr_ae
      filter_upwards [hpos] with w hw
      rw [lintegral_weighted_laplaceKernel ha]
      rcases eq_or_lt_of_le hw with hw | hw
      · simp [← hw]
      · simp [hw, hw.ne']
    _ = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ w, k l * ENNReal.ofReal (laplaceKernel a l (w t)) ∂P := by
      apply lintegral_lintegral_swap
      unfold k laplaceKernel
      exact Measurable.aemeasurable (by
        dsimp only [Function.uncurry_def]
        fun_prop)
    _ = ∫⁻ l in Ioi (0 : ℝ), k l * ENNReal.ofReal (backwardValueAtOne a t l) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro l (hl : 0 < l)
      dsimp only
      rw [lintegral_const_mul _ (by unfold laplaceKernel; fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_laplaceKernel ha t hl), hL l hl]
      exact ae_of_all _ fun w => by dsimp [laplaceKernel]; positivity
    _ = _ := by
      have hk : ∀ (s : Set ℝ), MeasurableSet s → ∀ (f : ℝ → ℝ), Measurable f →
          (∫⁻ l in s, ENNReal.ofReal (1 / Real.Gamma a) * ENNReal.ofReal (f l)) =
            ENNReal.ofReal (1 / Real.Gamma a) * ∫⁻ l in s, ENNReal.ofReal (f l) :=
        fun _ _ _ hf => lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hf)
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun l =>
        ENNReal.ofReal (1 / Real.Gamma a) *
          ENNReal.ofReal (l ^ (a - 1) * backwardValueAtOne a t l))]
      · rw [hk _ measurableSet_Ioi _ (by unfold backwardValueAtOne; fun_prop),
          gamma_backward_substitution (NNReal.coe_pos.mpr ht),
          ← hk _ measurableSet_Ioo _ (by fun_prop)]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro z hz
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity), gammaPDF_of_nonneg (le_of_lt hz.1)]
        simp [mul_assoc]
      · intro l (hl : 0 < l)
        dsimp only [k]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

private lemma integral_laplaceKernel_eq_backward {a : ℝ} (ha : 0 < a) {P : Measure Paths}
    (hP : SolvesBesselMartingaleProblem (-a) 1 P) (t : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    (∫ w, laplaceKernel a l (w t) ∂P) = besselBackwardLaplace (-a) l t 1 := by
  let := hP.prob
  have h := hP.setIntegral_backward_laplace (u := 0) (t := t) (A := univ)
    zero_lt_one bot_le MeasurableSet.univ hl
  simp only [Measure.restrict_univ, neg_neg, max_eq_left ha.le, NNReal.coe_zero,
    sub_zero] at h
  change (∫ w, laplaceKernel a l (w t) ∂P) = _ at h
  rw [h, integral_congr_ae (g := fun _ => besselBackwardLaplace (-a) l t 1)
    (hP.start.mono fun w hw => by rw [hw]), integral_const]
  simp

/-- The explicit weighted backward Laplace formula at initial state one implies the
inverse-gamma law of the Brownian exponential lifetime. -/
theorem map_lifetime_drifted_brownian_of_backward_formula {a : ℝ} (ha : 0 < a)
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W)
    (hformula : ∀ (t : ℝ≥0) (l : ℝ), 0 < t → 0 < l →
      besselBackwardLaplace (-a) l t 1 =
        (1 + 2 * l * (t : ℝ)) ^ (-(a + 1)) * Real.exp (-(l / (1 + 2 * l * (t : ℝ))))) :
    W.map (fun w => (lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal) =
      (gammaMeasure a 1).map (fun g => 1 / (2 * g)) := by
  obtain ⟨P, hP⟩ := exists_isStoppedBessel (-a) (x := 1) zero_lt_one
  have hS := hP.solves zero_lt_one
  let := hS.prob
  obtain ⟨V, F, hVprob, hV, hF, rfl, hFe⟩ := hP
  have hWV := eq_of_brownian_coordinates hW hV
  subst W
  let := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have hm : Measurable (fun w => (driftLifetime a w).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_driftLifetime a)
  have hg : Measurable (fun g : ℝ => 1 / (2 * g)) := by fun_prop
  have hfin : ∀ᵐ w ∂V, driftLifetime a w ≠ ⊤ :=
    (BesselExistence.ae_negativeDrift hV (neg_lt_zero.mpr ha)).mono fun _ hw => hw.2.ne
  have hsurv (t : ℝ≥0) :
      V.map (fun w => (driftLifetime a w).toReal) (Ioi (t : ℝ)) =
        (V.map F) {w | 0 < w t} := by
    rw [Measure.map_apply hm measurableSet_Ioi, Measure.map_apply hF
      (measurableSet_lt measurable_const (measurable_coordinate t))]
    apply measure_congr
    filter_upwards [hFe, hfin] with w hw hf
    change ((t : ℝ) < (driftLifetime a w).toReal) = (0 < F w t)
    rw [hw t]
    simp only [one_pow, Real.toNNReal_one, div_one, one_mul]
    rw [← ENNReal.coe_toReal, ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hf]
    unfold lamperti driftLifetime
    split_ifs with h
    · exact propext (iff_of_true h (Real.exp_pos _))
    · exact propext (iff_of_false h (lt_irrefl (0 : ℝ)))
  have hI : ∀ᵐ w ∂V, 0 < (driftLifetime a w).toReal := by
    have hz : (V.map F) {w | 0 < w 0} = 1 :=
      calc
        _ = (V.map F) univ := measure_congr (hS.start.mono fun _ hw => by simp [hw])
        _ = 1 := measure_univ
    have hh := (hsurv 0).trans hz
    rw [Measure.map_apply hm measurableSet_Ioi] at hh
    exact (mem_ae_iff_prob_eq_one (hm measurableSet_Ioi)).mpr hh
  change V.map (fun w => (driftLifetime a w).toReal) = _
  apply ext_of_generate_finite (range Ioi)
    ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi ℝ)) isPiSystem_Ioi
  · rintro _ ⟨t, rfl⟩
    rw [Measure.map_apply hg measurableSet_Ioi]
    by_cases ht : 0 < t
    · have htn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
      have htc := Real.coe_toNNReal t ht.le
      rw [← htc, hsurv, bessel_survival_of_explicit_laplace ha htn
        (hS.nonneg.mono fun w hw => hw t.toNNReal) (fun l hl =>
          (integral_laplaceKernel_eq_backward ha hS t.toNNReal hl).trans
            (hformula t.toNNReal l htn hl))]
      rw [← withDensity_apply _ measurableSet_Ioo, ← gammaMeasure]
      apply measure_congr
      filter_upwards [ae_gamma_pos a] with g hgp
      change ((0 < g ∧ g < 1 / (2 * (t.toNNReal : ℝ)))) =
        ((t.toNNReal : ℝ) < 1 / (2 * g))
      rw [and_iff_right hgp, htc, lt_div_iff₀ (by positivity : 0 < 2 * t),
        lt_div_iff₀ (by positivity : 0 < 2 * g), show g * (2 * t) = t * (2 * g) by ring]
    · rw [Measure.map_apply hm measurableSet_Ioi]
      -- Both pushforwards give probability one to every such ray.
      have hv : V ((fun w => (driftLifetime a w).toReal) ⁻¹' Ioi t) = 1 :=
        (mem_ae_iff_prob_eq_one (hm measurableSet_Ioi)).mp
          (hI.mono fun w hw => (le_of_not_gt ht).trans_lt hw)
      have hgam : gammaMeasure a 1 ((fun g => 1 / (2 * g)) ⁻¹' Ioi t) = 1 :=
        (mem_ae_iff_prob_eq_one (hg measurableSet_Ioi)).mp
          ((ae_gamma_pos a).mono fun g hgp => (le_of_not_gt ht).trans_lt (by positivity))
      exact hv.trans hgam.symm
  · rw [Measure.map_apply hm MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ]
    simp

/-- The inverse-gamma lifetime law gives the integral formula for scaled test functions. -/
theorem integral_scaled_lifetime_drifted_brownian_of_map {a c : ℝ}
    {W : Measure C(ℝ≥0, ℝ)}
    (hmap : W.map (fun w => (lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal) =
      (gammaMeasure a 1).map (fun g => 1 / (2 * g)))
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, f ((lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal / c) ∂W) =
      ∫ g, f (1 / (2 * c * g)) ∂gammaMeasure a 1 := by
  let L (w : Paths) := (driftLifetime a w).toReal
  let G (g : ℝ) : ℝ := 1 / (2 * g)
  have hL : Measurable L := ENNReal.measurable_toReal.comp (measurable_driftLifetime a)
  have hG : Measurable G := by unfold G; fun_prop
  have hf' : Measurable (fun x => f (x / c)) := hf.comp (by fun_prop)
  change W.map L = (gammaMeasure a 1).map G at hmap
  change (∫ w, f (L w / c) ∂W) = _
  rw [← integral_map hL.aemeasurable hf'.aestronglyMeasurable, hmap,
    integral_map hG.aemeasurable hf'.aestronglyMeasurable]
  congr 1
  funext g
  dsimp [G]
  rw [div_div, mul_right_comm (2 : ℝ)]

/-- The inverse-gamma lifetime law gives every scaled nonnegative moment below the shape. -/
theorem lintegral_scaled_lifetime_drifted_brownian_rpow_of_map {a q c : ℝ}
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W)
    (hmap : W.map (fun w => (lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal) =
      (gammaMeasure a 1).map (fun g => 1 / (2 * g)))
    (hq : 0 ≤ q) (hqa : q < a) (hc : 0 < c) :
    (∫⁻ w, (lifetime 2 (fun u => w u + (-a) * (u : ℝ)) / ENNReal.ofReal c) ^ q ∂W) =
      ENNReal.ofReal ((1 / (2 * c)) ^ q * (Real.Gamma (a - q) / Real.Gamma a)) := by
  let L (w : Paths) := (driftLifetime a w).toReal
  let G (g : ℝ) : ℝ := 1 / (2 * g)
  have hL : Measurable L := ENNReal.measurable_toReal.comp (measurable_driftLifetime a)
  have hG : Measurable G := by unfold G; fun_prop
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (x / c) ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (by fun_prop)
  change W.map L = (gammaMeasure a 1).map G at hmap
  calc
    _ = ∫⁻ w, ENNReal.ofReal (L w / c) ^ q ∂W := by
      apply lintegral_congr_ae
      filter_upwards [BesselExistence.ae_negativeDrift hW
        (neg_lt_zero.mpr (hq.trans_lt hqa))] with w hw
      change (driftLifetime a w / ENNReal.ofReal c) ^ q = _
      have hwt : driftLifetime a w ≠ ⊤ := hw.2.ne
      dsimp only [L]
      rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_toReal hwt]
    _ = ∫⁻ g, ENNReal.ofReal (1 / (2 * c * g)) ^ q ∂gammaMeasure a 1 := by
      rw [← lintegral_map hf hL, hmap, lintegral_map hf hG]
      congr 1
      funext g
      dsimp [G]
      rw [div_div, mul_right_comm (2 : ℝ)]
    _ = _ := lintegral_scaled_reciprocal_gamma_rpow hq hqa hc

/-- The inverse-gamma lifetime law gives the unscaled nonnegative moments below the shape. -/
theorem lintegral_lifetime_drifted_brownian_rpow_of_map {a q : ℝ}
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W)
    (hmap : W.map (fun w => (lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal) =
      (gammaMeasure a 1).map (fun g => 1 / (2 * g)))
    (hq : 0 ≤ q) (hqa : q < a) :
    (∫⁻ w, lifetime 2 (fun u => w u + (-a) * (u : ℝ)) ^ q ∂W) =
      ENNReal.ofReal (Real.Gamma (a - q) / (2 ^ q * Real.Gamma a)) := by
  have h := lintegral_scaled_lifetime_drifted_brownian_rpow_of_map hW hmap hq hqa zero_lt_one
  simp only [ENNReal.ofReal_one, div_one, mul_one] at h
  rw [h, Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  congr 1
  ring

/-- The lifetime with exponent two of Brownian motion with drift `-a` has the law of `1 / (2 g)`,
where `g` is a gamma variable with shape parameter `a`. -/
theorem map_lifetime_drifted_brownian {a : ℝ} (ha : 0 < a)
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W) :
    W.map (fun w => (lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal) =
      (gammaMeasure a 1).map (fun g => 1 / (2 * g)) :=
  map_lifetime_drifted_brownian_of_backward_formula ha hW
    fun t l _ _ => besselBackwardLaplace_neg_one ha.le l t

/-- Expectation of a measurable function of the rescaled lifetime. -/
theorem integral_scaled_lifetime_drifted_brownian {a : ℝ} (ha : 0 < a)
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W) (c : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, f ((lifetime 2 (fun u => w u + (-a) * (u : ℝ))).toReal / c) ∂W) =
      ∫ g, f (1 / (2 * c * g)) ∂gammaMeasure a 1 :=
  integral_scaled_lifetime_drifted_brownian_of_map (map_lifetime_drifted_brownian ha hW) hf

/-- Moments of order below `a` of the rescaled lifetime. -/
theorem lintegral_scaled_lifetime_drifted_brownian_rpow {a q c : ℝ}
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W)
    (hq : 0 ≤ q) (hqa : q < a) (hc : 0 < c) :
    (∫⁻ w, (lifetime 2 (fun u => w u + (-a) * (u : ℝ)) / ENNReal.ofReal c) ^ q ∂W) =
      ENNReal.ofReal ((1 / (2 * c)) ^ q * (Real.Gamma (a - q) / Real.Gamma a)) :=
  lintegral_scaled_lifetime_drifted_brownian_rpow_of_map hW
    (map_lifetime_drifted_brownian (hq.trans_lt hqa) hW) hq hqa hc

/-- Moments of order below `a` of the lifetime. -/
theorem lintegral_lifetime_drifted_brownian_rpow {a q : ℝ}
    {W : Measure C(ℝ≥0, ℝ)} (hW : IsBrownianReal (fun t w => w t) W)
    (hq : 0 ≤ q) (hqa : q < a) :
    (∫⁻ w, lifetime 2 (fun u => w u + (-a) * (u : ℝ)) ^ q ∂W) =
      ENNReal.ofReal (Real.Gamma (a - q) / (2 ^ q * Real.Gamma a)) :=
  lintegral_lifetime_drifted_brownian_rpow_of_map hW
    (map_lifetime_drifted_brownian (hq.trans_lt hqa) hW) hq hqa

end SelfSimilarMarkovChains
