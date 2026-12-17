/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import BGW.Probability.CompoundPoisson
public import BGW.Probability.SkorokhodRepresentationReal
public import BGW.Probability.TimeChange.AbsorptionTail
public import BGW.Probability.TimeChange.ChainFosterDriftAuxDecay
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Data.Finset.Sort

/-! # Exponential moments and the supremum of a Lévy process -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace SelfSimilarMarkovChains.Lemma4_5

open BGW.Probability

private theorem lintegral_mul_conv {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hmul : ∀ x y, f (x + y) = f x * f y)
    (μ ν : Measure ℝ) [SFinite ν] :
    (∫⁻ x, f x ∂(μ ∗ ν)) = (∫⁻ x, f x ∂μ) * (∫⁻ x, f x ∂ν) := by
  rw [Measure.lintegral_conv hf]
  simp_rw [hmul, lintegral_const_mul _ hf]
  rw [lintegral_mul_const _ hf]

private theorem convolution_transform {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} (hf : Continuous f) (hmul : ∀ x y, f (x + y) = f x * f y)
    {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable f (μ ∗ ν) ∧ (∫ x, f x ∂(μ ∗ ν)) = (∫ x, f x ∂μ) * ∫ x, f x ∂ν := by
  have hi : Integrable f (μ ∗ ν) := by
    refine ⟨hf.measurable.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ ∂(μ ∗ ν)) < ⊤
    rw [lintegral_mul_conv hf.measurable.enorm (fun x y => by rw [hmul, enorm_mul])]
    exact ENNReal.mul_lt_top hμ.2 hν.2
  refine ⟨hi, ?_⟩
  rw [integral_conv hi]
  simp_rw [hmul, integral_const_mul, integral_mul_const]

private theorem pow_transform {𝕝 : Type*} [RCLike 𝕝] {g : ℝ → 𝕝} (hg : Continuous g)
      (hg0 : g 0 = 1) (hgm : ∀ x y, g (x + y) = g x * g y)
      (J : FiniteMeasure ℝ) (hgJ : Integrable g (J : Measure ℝ)) (n : ℕ) :
      Integrable g (convPow (J : Measure ℝ) n) ∧
        (∫ x, g x ∂convPow (J : Measure ℝ) n) = (∫ x, g x ∂(J : Measure ℝ)) ^ n := by
  have finite (n : ℕ) : IsFiniteMeasure (convPow (J : Measure ℝ) n) := by
    induction n with
    | zero => rw [convPow_zero]; infer_instance
    | succ n ih => rw [convPow_succ]; infer_instance
  induction n with
  | zero =>
    rw [convPow_zero]
    refine ⟨integrable_dirac (by simp), ?_⟩
    simp [hg0]
  | succ n ih =>
    have := finite n
    rw [convPow_succ, pow_succ]
    exact ⟨(convolution_transform hg hgm ih.1 hgJ).1,
      (convolution_transform hg hgm ih.1 hgJ).2.trans (by rw [ih.2])⟩

private theorem compound_transform {f : ℝ → ℂ} (hf : Continuous f) (hzero : f 0 = 1)
    (hmul : ∀ x y, f (x + y) = f x * f y)
    (J : FiniteMeasure ℝ) (hJ : Integrable f (J : Measure ℝ)) :
    Integrable f (compoundPoisson J : Measure ℝ) ∧
      (∫ x, f x ∂(compoundPoisson J : Measure ℝ)) =
        Complex.exp (∫ x, (f x - 1) ∂(J : Measure ℝ)) := by
  let c (n : ℕ) : ℝ := Real.exp (-(J.mass : ℝ)) / n.factorial
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hnorm (n : ℕ) :
      (∫ x, ‖f x‖ ∂(ENNReal.ofReal (c n) • convPow (J : Measure ℝ) n)) =
        Real.exp (-(J.mass : ℝ)) * ((∫ x, ‖f x‖ ∂(J : Measure ℝ)) ^ n / n.factorial) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hc n), smul_eq_mul,
      (pow_transform (𝕝 := ℝ) (g := fun x => ‖f x‖) hf.norm (by simp [hzero])
        (fun x y => by rw [hmul, norm_mul]) J hJ.norm n).2]
    dsimp [c]
    ring
  have hi : Integrable f (compoundPoisson J : Measure ℝ) := by
    rw [coe_compoundPoisson_eq_sum_convPow]
    apply integrable_sum_measure
    · intro n
      exact (pow_transform hf hzero hmul J hJ n).1.smul_measure ENNReal.ofReal_ne_top
    · convert (NormedSpace.expSeries_div_hasSum_exp
        (∫ x, ‖f x‖ ∂(J : Measure ℝ))).summable.mul_left (Real.exp (-(J.mass : ℝ))) using 1
      funext n
      exact hnorm n
  refine ⟨hi, ?_⟩
  rw [coe_compoundPoisson_eq_sum_convPow] at hi ⊢
  rw [integral_sum_measure hi]
  have hterm (n : ℕ) :
      (∫ x, f x ∂(ENNReal.ofReal (c n) • convPow (J : Measure ℝ) n)) =
        (Real.exp (-(J.mass : ℝ)) : ℂ) *
          ((∫ x, f x ∂(J : Measure ℝ)) ^ n / n.factorial) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hc n),
      (pow_transform hf hzero hmul J hJ n).2, RCLike.real_smul_eq_coe_mul]
    dsimp [c]
    push_cast
    ring
  rw [tsum_congr hterm, tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
    integral_sub hJ (integrable_const 1), integral_const, RCLike.real_smul_eq_coe_mul, mul_one]
  rw [Complex.ofReal_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
  congr 1
  simp [measureReal_def, ← FiniteMeasure.ennreal_mass, add_comm, sub_eq_add_neg]

private def unitCut : Set ℝ := Icc (-1) 1

private noncomputable def compensation (x : ℝ) : ℝ := unitCut.indicator id x

private noncomputable def jumpTerm (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (z * x) - 1 - z * (compensation x : ℂ)

private theorem measurable_compensation : Measurable compensation :=
  measurable_id.indicator measurableSet_Icc

private theorem abs_compensation_le (x : ℝ) : |compensation x| ≤ 1 := by
  by_cases hx : x ∈ unitCut
  · simpa [compensation, indicator_of_mem hx, abs_le] using (show x ∈ Icc (-1 : ℝ) 1 from hx)
  · simp [compensation, indicator_of_notMem hx]

private theorem integrable_min_sq {Pi : Measure ℝ} (hPi : IsLevyMeasure Pi) :
    Integrable (fun x : ℝ => min 1 (x ^ 2)) Pi :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun _ => by positivity)).mp hPi.lintegral_lt_top.ne

private noncomputable def tailWeight (β : ℝ) : ℝ → ℝ :=
  (Ici 1).indicator (fun x => Real.exp (β * x))

private theorem integrable_tailWeight {Pi : Measure ℝ} {β : ℝ}
    (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤) :
    Integrable (tailWeight β) Pi := by
  apply (integrable_indicator_iff measurableSet_Ici).2
  exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun _ => Real.exp_nonneg _)).mp htail.ne

private theorem norm_jumpTerm_le {β M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M)
    (hpos : 0 ≤ z.re) (hβ : z.re ≤ β) (x : ℝ) :
    ‖jumpTerm z x‖ ≤ (2 + M ^ 2 * Real.exp M) * min 1 (x ^ 2) + tailWeight β x := by
  have hM := (norm_nonneg z).trans hz
  have hw : 0 ≤ tailWeight β x := indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  by_cases hx : x ∈ unitCut
  · have hab : |x| ≤ 1 := abs_le.mpr hx
    have hs : x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hab 2
    have hnorm : ‖z * (x : ℂ)‖ = ‖z‖ * |x| := by simp
    rw [jumpTerm, compensation, indicator_of_mem hx, min_eq_right hs]
    have hrem : ‖Complex.exp (z * x) - 1 - z * x‖ ≤
        ‖z * (x : ℂ)‖ ^ 2 * Real.exp ‖z * (x : ℂ)‖ := by
      simpa [Finset.sum_range_succ, sub_sub] using Complex.norm_exp_sub_sum_le_norm_mul_exp
        (z * (x : ℂ)) 2
    apply hrem.trans
    have hsmall : ‖z * (x : ℂ)‖ ≤ M := by
      rw [hnorm]
      simpa using mul_le_mul hz hab (abs_nonneg x) hM
    have hsq : ‖z * (x : ℂ)‖ ^ 2 ≤ M ^ 2 * x ^ 2 := by
      rw [hnorm, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) (sq_nonneg _)
    calc
      _ ≤ (M ^ 2 * x ^ 2) * Real.exp M :=
        mul_le_mul hsq (Real.exp_le_exp.mpr hsmall) (Real.exp_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg x]
  · have hab : 1 ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    have hs : 1 ≤ x ^ 2 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one hab 2
    rw [jumpTerm, compensation, indicator_of_notMem hx, Complex.ofReal_zero,
      mul_zero, sub_zero, min_eq_left hs, mul_one]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, norm_one]
    by_cases h : x ∈ Ici (1 : ℝ)
    · rw [tailWeight, indicator_of_mem h]
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ (zero_le_one.trans h))
      linarith [show 0 ≤ M ^ 2 * Real.exp M by positivity]
    · have hneg : x ≤ 0 := by
        by_contra! hn
        rw [abs_of_pos hn] at hab
        exact h hab
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hpos hneg)
      linarith [show 0 ≤ M ^ 2 * Real.exp M by positivity]

private theorem integrable_jumpTerm {Pi : Measure ℝ} {β : ℝ}
    (hPi : IsLevyMeasure Pi) (hW : Integrable (tailWeight β) Pi) {z : ℂ}
    (hz₀ : 0 ≤ z.re) (hzβ : z.re ≤ β) : Integrable (jumpTerm z) Pi :=
  (((integrable_min_sq hPi).const_mul (2 + ‖z‖ ^ 2 * Real.exp ‖z‖)).add hW).mono'
    (by
      apply Measurable.aestronglyMeasurable
      exact ((by fun_prop : Measurable (fun x : ℝ => Complex.exp (z * x) - 1))).sub
        ((Complex.continuous_ofReal.measurable.comp measurable_compensation).const_mul z))
    (ae_of_all _ (norm_jumpTerm_le le_rfl hz₀ hzβ))

private def cutoff (n : ℕ) : Set ℝ :=
  {x | ((n : ℝ) + 1)⁻¹ < min 1 (x ^ 2)}

private theorem measurableSet_cutoff (n : ℕ) : MeasurableSet (cutoff n) :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem finite_cutoff {Pi : Measure ℝ} (hPi : IsLevyMeasure Pi) (n : ℕ) :
    IsFiniteMeasure (Pi.restrict (cutoff n)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (integrable_min_sq hPi).measure_gt_lt_top (by positivity)⟩

private theorem eventually_mem_cutoff {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ n in atTop, x ∈ cutoff n := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  exact h.eventually (eventually_lt_nhds (lt_min zero_lt_one (sq_pos_of_ne_zero hx)))

private theorem tendsto_cutoff_integral {Pi : Measure ℝ} (hPi : IsLevyMeasure Pi)
    {f : ℝ → ℂ} (hf : Integrable f Pi) :
    Tendsto (fun n => ∫ x in cutoff n, f x ∂Pi) atTop (𝓝 (∫ x, f x ∂Pi)) := by
  simp_rw [← integral_indicator (measurableSet_cutoff _)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hf.indicator (measurableSet_cutoff n)).aestronglyMeasurable) hf.norm
    (fun n => ae_of_all _ fun x => ?_) ?_
  · by_cases hx : x ∈ cutoff n
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · have hzero : ∀ᵐ x ∂Pi, x ≠ 0 := by simpa [ae_iff] using hPi.zero
    filter_upwards [hzero] with x hx
    exact tendsto_const_nhds.congr' ((eventually_mem_cutoff hx).mono
      fun n hn => (indicator_of_mem hn _).symm)

private noncomputable def exponent (σ b : ℝ) (Pi : Measure ℝ) (z : ℂ) : ℂ :=
  (σ : ℂ) ^ 2 * z ^ 2 / 2 + b * z + ∫ x, jumpTerm z x ∂Pi

private theorem exponent_imaginary (σ b : ℝ) (Pi : Measure ℝ) (u : ℝ) :
    exponent σ b Pi (u * Complex.I) = charExponent σ b Pi u := by
  unfold exponent charExponent
  have he (x : ℝ) : jumpTerm (u * Complex.I) x =
      Complex.exp (Complex.I * u * x) - 1 -
        Complex.I * u * x * ((Icc (-1 : ℝ) 1).indicator 1 x : ℂ) := by
    by_cases hx : x ∈ unitCut
    · have hmem : x ∈ Icc (-1 : ℝ) 1 := hx
      rw [jumpTerm, compensation, indicator_of_mem hx, indicator_of_mem hmem]
      change Complex.exp ((u : ℂ) * Complex.I * x) - 1 - (u : ℂ) * Complex.I * x =
        Complex.exp (Complex.I * u * x) - 1 - Complex.I * u * x * (1 : ℝ)
      rw [mul_comm (u : ℂ) Complex.I, Complex.ofReal_one, mul_one]
    · have hnot : x ∉ Icc (-1 : ℝ) 1 := hx
      simp only [jumpTerm, compensation, indicator_of_notMem hx, indicator_of_notMem hnot,
        Complex.ofReal_zero, mul_zero, sub_zero]
      rw [mul_comm (u : ℂ) Complex.I]
  rw [show (fun x => jumpTerm (u * Complex.I) x) = _ from funext he]
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

private theorem exponent_real (σ b : ℝ) (Pi : Measure ℝ) (l : ℝ) :
    exponent σ b Pi l = (laplaceExponent σ b Pi l : ℂ) := by
  have he (x : ℝ) : jumpTerm l x =
      (↑(Real.exp (l * x) - 1 - l * x * (Icc (-1 : ℝ) 1).indicator 1 x) : ℂ) := by
    by_cases hx : x ∈ unitCut
    · have hmem : x ∈ Icc (-1 : ℝ) 1 := hx
      simp [jumpTerm, compensation, indicator_of_mem hx, indicator_of_mem hmem,
        Complex.ofReal_exp]
    · have hnot : x ∉ Icc (-1 : ℝ) 1 := hx
      simp [jumpTerm, compensation, indicator_of_notMem hx, indicator_of_notMem hnot,
        Complex.ofReal_exp]
  unfold exponent laplaceExponent
  rw [show (fun x => jumpTerm l x) = _ from funext he, integral_complex_ofReal]
  push_cast
  rfl

private noncomputable def approxLaw (σ b : ℝ) (Pi : Measure ℝ) (hPi : IsLevyMeasure Pi)
    (t : ℝ≥0) (n : ℕ) : ProbabilityMeasure ℝ :=
  have := finite_cutoff hPi n
  -- Subtract the compensation of the retained small jumps from the Gaussian mean.
  let R := Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • R, inferInstance⟩
  let G := gaussianReal (t * b - t * ∫ x, compensation x ∂R) (t * ⟨σ ^ 2, sq_nonneg σ⟩)
  ⟨G ∗ (compoundPoisson J : Measure ℝ), inferInstance⟩

private theorem integrable_exp_kernel {Pi : Measure ℝ} {β : ℝ}
    (hW : Integrable (tailWeight β) Pi) (z : ℂ) (hz₀ : 0 ≤ z.re) (hzβ : z.re ≤ β)
    (n : ℕ) [IsFiniteMeasure (Pi.restrict (cutoff n))] :
    Integrable (fun x : ℝ => Complex.exp (z * x)) (Pi.restrict (cutoff n)) := by
  refine ((integrable_const (Real.exp β)).add hW.integrableOn).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  change Real.exp (z.re * x) ≤ Real.exp β + tailWeight β x
  by_cases hx : x ∈ Ici (1 : ℝ)
  · rw [tailWeight, indicator_of_mem hx]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzβ (zero_le_one.trans hx))).trans
      (le_add_of_nonneg_left (Real.exp_nonneg _))
  · rw [tailWeight, indicator_of_notMem hx, add_zero]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (show x ≤ 1 from le_of_not_ge hx) hz₀).trans (by simpa)

private theorem approx_transform (σ b : ℝ) (Pi : Measure ℝ) (hPi : IsLevyMeasure Pi)
    {β : ℝ} (hW : Integrable (tailWeight β) Pi) (t : ℝ≥0) (n : ℕ)
    (z : ℂ) (hz₀ : 0 ≤ z.re) (hzβ : z.re ≤ β) :
    Integrable (fun x : ℝ => Complex.exp (z * x)) (approxLaw σ b Pi hPi t n : Measure ℝ) ∧
      (∫ x, Complex.exp (z * x) ∂(approxLaw σ b Pi hPi t n : Measure ℝ)) =
        Complex.exp ((t : ℝ) * exponent σ b (Pi.restrict (cutoff n)) z) := by
  have := finite_cutoff hPi n
  let R := Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • R, inferInstance⟩
  let m := (t : ℝ) * b - t * ∫ x, compensation x ∂R
  let v : ℝ≥0 := t * ⟨σ ^ 2, sq_nonneg σ⟩
  let f (x : ℝ) := Complex.exp (z * x)
  have hc : Continuous f := by unfold f; fun_prop
  have hm (x y : ℝ) : f (x + y) = f x * f y := by
    simp [f, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hR : Integrable f R := integrable_exp_kernel hW z hz₀ hzβ n
  have hJ : Integrable f (J : Measure ℝ) := by
    change Integrable f (t • R)
    rw [← Measure.coe_nnreal_smul]
    exact hR.smul_measure ENNReal.coe_ne_top
  have hG : Integrable f (gaussianReal m v) := by
    apply (integrable_exp_mul_gaussianReal z.re).mono' hc.measurable.aestronglyMeasurable
    exact ae_of_all _ fun x => by simp [f, Complex.norm_exp, Complex.mul_re]
  have hP := compound_transform hc (by simp [f]) hm J hJ
  have h := convolution_transform hc hm hG hP.1
  refine ⟨h.1, ?_⟩
  change (∫ x, f x ∂((gaussianReal m v) ∗ (compoundPoisson J : Measure ℝ))) = _
  rw [h.2, hP.2]
  change complexMGF id (gaussianReal m v) z * Complex.exp (∫ x, (f x - 1) ∂(t • R)) = _
  rw [complexMGF_id_gaussianReal, ← Measure.coe_nnreal_smul, integral_smul_measure,
    ENNReal.coe_toReal, ← Complex.exp_add]
  have hcomp : Integrable compensation R :=
    (integrable_const (1 : ℝ)).mono' measurable_compensation.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using abs_compensation_le x)
  have hi : (∫ x, jumpTerm z x ∂R) =
      (∫ x, f x - 1 ∂R) - z * (↑(∫ x, compensation x ∂R) : ℂ) := by
    have hF : Integrable (fun x => f x - 1) R := hR.sub (integrable_const 1)
    change (∫ x, f x - 1 - z * (compensation x : ℂ) ∂R) = _
    exact (integral_sub hF (hcomp.ofReal.const_mul z)).trans (by
      rw [integral_const_mul]
      exact congrArg (fun a : ℂ => (∫ x, f x - 1 ∂R) - z * a) integral_complex_ofReal)
  congr 1
  unfold exponent
  change _ = (t : ℝ) * ((σ : ℂ) ^ 2 * z ^ 2 / 2 + b * z + ∫ x, jumpTerm z x ∂R)
  rw [hi]
  have hv : (v : ℝ) = (t : ℝ) * σ ^ 2 := rfl
  simp only [Complex.real_smul, m, hv]
  push_cast
  ring

private theorem tendsto_approx_transform (σ b : ℝ) (Pi : Measure ℝ) (hPi : IsLevyMeasure Pi)
    {β : ℝ} (hW : Integrable (tailWeight β) Pi) (t : ℝ≥0)
    (z : ℂ) (hz₀ : 0 ≤ z.re) (hzβ : z.re ≤ β) :
    Tendsto (fun n => ∫ x, Complex.exp (z * x) ∂(approxLaw σ b Pi hPi t n : Measure ℝ))
      atTop (𝓝 (Complex.exp ((t : ℝ) * exponent σ b Pi z))) := by
  simp_rw [(approx_transform σ b Pi hPi hW t _ z hz₀ hzβ).2]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds.add (tendsto_cutoff_integral hPi
      (integrable_jumpTerm hPi hW hz₀ hzβ))).const_mul _)

private theorem fatou_of_integral_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {a : ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hF : ∀ n, Integrable (F n) μ) (hF₀ : ∀ n x, 0 ≤ F n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hInt : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 a)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ a := by
  have ha := ge_of_tendsto hInt (Eventually.of_forall fun n => integral_nonneg (hF₀ n))
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal a := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        exact hlim.mono fun x hx => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hF n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = _ := by
        simp_rw [← ofReal_integral_eq_lintegral_ofReal (hF _) (ae_of_all _ (hF₀ _))]
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hInt).liminf_eq
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ hf₀)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf₀),
    ENNReal.ofReal_le_ofReal_iff ha] at hlin
  exact ⟨hi, hlin⟩

private theorem exp_moment_weak_limit {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hPQ : Tendsto P atTop (𝓝 Q)) {l β a B : ℝ} (hl : 0 ≤ l) (hlt : l < β)
    (hP : ∀ n, Integrable (fun x => Real.exp (l * x)) (P n : Measure ℝ))
    (hPβ : ∀ n, Integrable (fun x => Real.exp (β * x)) (P n : Measure ℝ))
    (hPa : Tendsto (fun n => ∫ x, Real.exp (l * x) ∂(P n : Measure ℝ)) atTop (𝓝 a))
    (hPB : Tendsto (fun n => ∫ x, Real.exp (β * x) ∂(P n : Measure ℝ)) atTop (𝓝 B)) :
    Integrable (fun x => Real.exp (β * x)) (Q : Measure ℝ) ∧
      Integrable (fun x => Real.exp (l * x)) (Q : Measure ℝ) ∧
      (∫ x, Real.exp (l * x) ∂(Q : Measure ℝ)) = a := by
  open BGW.Probability.RealCoupling in
  obtain ⟨X, Y, hX, hY, hYmap, hconv⟩ := exists_measurable_coupling_of_tendsto hPQ
  let μ := BGW.Probability.RealCoupling.unitProbability
  have : IsProbabilityMeasure μ := inferInstance
  let f (r x : ℝ) := Real.exp (r * x)
  let F (r : ℝ) (n : ℕ) (u : ℝ) := f r (X n u)
  let G (r u : ℝ) := f r (Y u)
  have hF (r : ℝ) (hr : ∀ n, Integrable (f r) (P n : Measure ℝ)) (n : ℕ) :
      Integrable (F r n) μ := by
    have hi := hr n
    rw [← (hX n).2] at hi
    exact (integrable_map_measure (by dsimp [f]; fun_prop) (hX n).1.aemeasurable).mp hi
  have hFG (r : ℝ) : ∀ᵐ u ∂μ, Tendsto (fun n => F r n u) atTop (𝓝 (G r u)) :=
    hconv.mono fun _ hu => Real.continuous_exp.continuousAt.tendsto.comp (hu.const_mul r)
  have hFi (r : ℝ) {c : ℝ}
      (hr : Tendsto (fun n => ∫ x, f r x ∂(P n : Measure ℝ)) atTop (𝓝 c)) :
      Tendsto (fun n => ∫ u, F r n u ∂μ) atTop (𝓝 c) := by
    refine hr.congr fun n => ?_
    rw [← (hX n).2, integral_map (hX n).1.aemeasurable (by dsimp [f]; fun_prop)]
  have hGm (r : ℝ) : Measurable (G r) := (hY.const_mul r).exp
  have hG₀ (r u : ℝ) : 0 ≤ G r u := Real.exp_nonneg _
  have hF₀ (r : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ F r n u := Real.exp_nonneg _
  obtain ⟨hGiβ, hGiβle⟩ := fatou_of_integral_limit (hGm β) (hG₀ β)
    (hF β hPβ) (hF₀ β) (hFG β) (hFi β hPB)
  obtain ⟨hGil, hGille⟩ := fatou_of_integral_limit (hGm l) (hG₀ l)
    (hF l hP) (hF₀ l) (hFG l) (hFi l hPa)
  have hrev : a ≤ ∫ u, G l u ∂μ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (|B| + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hdec : Tendsto (fun x : ℝ => Real.exp ((l - β) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hlt)).mpr tendsto_id)
    obtain ⟨K, hK⟩ := (hdec.eventually (eventually_le_nhds hδ)).exists
    let C := f l K
    have hpoint (x : ℝ) : f l x ≤ C + δ * f β x := by
      by_cases hx : x ≤ K
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hl)).trans
          (le_add_of_nonneg_right (mul_nonneg hδ.le (Real.exp_nonneg _)))
      · have hkx : (l - β) * x ≤ (l - β) * K :=
          mul_le_mul_of_nonpos_left (le_of_not_ge hx) (sub_nonpos.mpr hlt.le)
        have hex : Real.exp ((l - β) * x) ≤ δ := (Real.exp_le_exp.mpr hkx).trans hK
        have hprod := mul_le_mul_of_nonneg_right hex (Real.exp_nonneg (β * x))
        rw [← Real.exp_add, show (l - β) * x + β * x = l * x by ring] at hprod
        exact hprod.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
    -- Fatou applied to the nonnegative difference gives the reverse inequality.
    let H (n : ℕ) (u : ℝ) := C + δ * F β n u - F l n u
    let L (u : ℝ) := C + δ * G β u - G l u
    have hH (n : ℕ) : Integrable (H n) μ :=
      ((integrable_const C).add ((hF β hPβ n).const_mul δ)).sub (hF l hP n)
    have hL : Measurable L := ((hGm β).const_mul δ).const_add C |>.sub (hGm l)
    have hHL : ∀ᵐ u ∂μ, Tendsto (fun n => H n u) atTop (𝓝 (L u)) := by
      filter_upwards [hFG β, hFG l] with u hu hv
      exact (tendsto_const_nhds.add (hu.const_mul δ)).sub hv
    have hIntegral {g k : ℝ → ℝ} (hg : Integrable g μ) (hk : Integrable k μ) :
        (∫ u, C + δ * g u - k u ∂μ) = C + δ * (∫ u, g u ∂μ) - ∫ u, k u ∂μ := by
      have hA : Integrable (fun u => C + δ * g u) μ :=
        (integrable_const C).add (hg.const_mul δ)
      calc
        _ = (∫ u, C + δ * g u ∂μ) - ∫ u, k u ∂μ := integral_sub hA hk
        _ = _ := by
          congr 1
          calc
            _ = (∫ _ : ℝ, C ∂μ) + ∫ u, δ * g u ∂μ :=
              integral_add (integrable_const C) (hg.const_mul δ)
            _ = _ := by rw [integral_const_mul]; simp
    have hLInt : (∫ u, L u ∂μ) = C + δ * (∫ u, G β u ∂μ) - ∫ u, G l u ∂μ :=
      hIntegral hGiβ hGil
    have hHInt (n : ℕ) :
        (∫ u, H n u ∂μ) = C + δ * (∫ u, F β n u ∂μ) - ∫ u, F l n u ∂μ :=
      hIntegral (hF β hPβ n) (hF l hP n)
    have hb := (fatou_of_integral_limit hL (fun u => sub_nonneg.mpr (hpoint (Y u))) hH
      (fun n u => sub_nonneg.mpr (hpoint (X n u))) hHL
      (((hFi β hPB).const_mul δ |>.const_add C).sub (hFi l hPa) |>.congr
        fun n => (hHInt n).symm)).2
    rw [hLInt] at hb
    have hterm : δ * (B - ∫ u, G β u ∂μ) ≤ ε := by
      have hh : B - (∫ u, G β u ∂μ) ≤ |B| + 1 :=
        by linarith [le_abs_self B, (show 0 ≤ ∫ u, G β u ∂μ from integral_nonneg (hG₀ β))]
      exact (mul_le_mul_of_nonneg_left hh hδ.le).trans_eq
        (div_mul_cancel₀ _ (by positivity : |B| + 1 ≠ 0))
    linarith
  have transport (r : ℝ) (hi : Integrable (G r) μ) :
      Integrable (f r) (Q : Measure ℝ) ∧
        (∫ x, f r x ∂(Q : Measure ℝ)) = ∫ u, G r u ∂μ := by
    rw [← hYmap]
    exact ⟨(integrable_map_measure (by dsimp [f]; fun_prop) hY.aemeasurable).2 hi,
      integral_map hY.aemeasurable (by dsimp [f]; fun_prop)⟩
  exact ⟨(transport β hGiβ).1, (transport l hGil).1,
    (transport l hGil).2.trans (le_antisymm hGille hrev)⟩

private theorem tendsto_exponent_at_right_endpoint {Pi : Measure ℝ} (hPi : IsLevyMeasure Pi)
    {β : ℝ} (hW : Integrable (tailWeight β) Pi) (σ b : ℝ) :
    Tendsto (fun l : ℝ => exponent σ b Pi l) (𝓝[Ico 0 β] β)
      (𝓝 (exponent σ b Pi β)) := by
  have hj : Tendsto (fun l : ℝ => ∫ x, jumpTerm l x ∂Pi) (𝓝[Ico 0 β] β)
      (𝓝 (∫ x, jumpTerm β x ∂Pi)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 + β ^ 2 * Real.exp β) * min 1 (x ^ 2) + tailWeight β x)
      ?_ ?_ (((integrable_min_sq hPi).const_mul _).add hW) ?_
    · filter_upwards [self_mem_nhdsWithin] with l (hl : l ∈ Ico 0 β)
      exact (integrable_jumpTerm hPi hW (by simpa using hl.1) (by simpa using hl.2.le)
        (z := (l : ℂ))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with l (hl : l ∈ Ico 0 β)
      exact ae_of_all _ fun x => norm_jumpTerm_le
        (z := (l : ℂ)) (by simpa [abs_of_nonneg hl.1] using hl.2.le)
        (by simpa using hl.1) (by simpa using hl.2.le) x
    · refine ae_of_all _ fun x => ?_
      have hc : Continuous (fun l : ℝ => jumpTerm l x) := by unfold jumpTerm; fun_prop
      exact hc.continuousAt.continuousWithinAt
  exact ((show Continuous (fun l : ℝ => (σ : ℂ) ^ 2 * (l : ℂ) ^ 2 / 2 + b * l)
    by fun_prop).continuousAt.continuousWithinAt).add hj

private theorem approx_moments (σ b : ℝ) (Pi : Measure ℝ) (hPi : IsLevyMeasure Pi)
    {β : ℝ} (hW : Integrable (tailWeight β) Pi) (t : ℝ≥0)
    {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) :
    (∀ n, Integrable (fun x => Real.exp (l * x)) (approxLaw σ b Pi hPi t n : Measure ℝ)) ∧
      Tendsto (fun n => ∫ x, Real.exp (l * x) ∂(approxLaw σ b Pi hPi t n : Measure ℝ))
        atTop (𝓝 (Real.exp ((t : ℝ) * laplaceExponent σ b Pi l))) := by
  have hm := tendsto_approx_transform σ b Pi hPi hW t (l : ℂ)
    (by simpa using hl) (by simpa using hlβ)
  have he (x : ℝ) : Complex.exp ((l : ℂ) * x) = ↑(Real.exp (l * x)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  refine ⟨fun n => ?_, ?_⟩
  · have hi := (approx_transform σ b Pi hPi hW t n (l : ℂ)
      (by simpa using hl) (by simpa using hlβ)).1.norm
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hi
  · simp_rw [he, integral_complex_ofReal] at hm
    rw [exponent_real, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hm
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hm

/-- A law with the Lévy characteristic function has the corresponding exponential moment
at every exponent in the closed interval. -/
theorem law_exp_moment {Pi : Measure ℝ} (hPi : IsLevyMeasure Pi) {σ b β : ℝ}
    (hβ : 0 < β) (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤)
    (t : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (hQ : ∀ u : ℝ, charFun (Q : Measure ℝ) u =
      Complex.exp ((t : ℝ) * charExponent σ b Pi u))
    {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) :
    Integrable (fun x => Real.exp (l * x)) (Q : Measure ℝ) ∧
      (∫ x, Real.exp (l * x) ∂(Q : Measure ℝ)) =
        Real.exp ((t : ℝ) * laplaceExponent σ b Pi l) := by
  have hW := integrable_tailWeight htail
  have hweak : Tendsto (approxLaw σ b Pi hPi t) atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    rw [hQ, ← exponent_imaginary]
    simpa only [← complexMGF_id_mul_I, complexMGF, id_eq] using
      tendsto_approx_transform σ b Pi hPi hW t (u * Complex.I)
        (by simp [Complex.mul_re]) (by simpa [Complex.mul_re] using hβ.le)
  have hB := approx_moments σ b Pi hPi hW t hβ.le le_rfl
  have hinterior (r : ℝ) (hr : 0 ≤ r) (hrβ : r < β) :=
    let h := approx_moments σ b Pi hPi hW t hr hrβ.le
    exp_moment_weak_limit hweak hr hrβ h.1 hB.1 h.2 hB.2
  rcases hlβ.lt_or_eq with hlt | heq
  · exact (hinterior l hl hlt).2
  · rw [heq]
    -- Fatou gives integrability at the endpoint, allowing passage from below.
    have hi := (hinterior 0 le_rfl hβ).1
    refine ⟨hi, ?_⟩
    have hlim : Tendsto (fun r : ℝ => ∫ x, Real.exp (r * x) ∂(Q : Measure ℝ))
        (𝓝[Ico 0 β] β) (𝓝 (∫ x, Real.exp (β * x) ∂(Q : Measure ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => 1 + Real.exp (β * x))
        (Eventually.of_forall fun _ => by fun_prop) ?_ ((integrable_const 1).add hi)
        (ae_of_all _ fun x => by
          have hc : Continuous (fun r : ℝ => Real.exp (r * x)) := by fun_prop
          exact hc.continuousAt.continuousWithinAt)
      filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Ico 0 β)
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      rcases le_total 0 x with hx | hx
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.2.le hx)).trans
          (le_add_of_nonneg_left zero_le_one)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1 hx)).trans
          (le_add_of_nonneg_right (Real.exp_nonneg _))
    have hψ := tendsto_exponent_at_right_endpoint hPi hW σ b
    simp_rw [exponent_real] at hψ
    have hre : Tendsto (laplaceExponent σ b Pi) (𝓝[Ico 0 β] β)
        (𝓝 (laplaceExponent σ b Pi β)) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hψ
    have hlim' := Real.continuous_exp.continuousAt.tendsto.comp (hre.const_mul (t : ℝ))
    have hne : (𝓝[Ico 0 β] β).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hβ]
      infer_instance
    exact tendsto_nhds_unique hlim (hlim'.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Ico 0 β)
      exact (hinterior r hr.1 hr.2).2.2.symm))

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {Pi : Measure ℝ} {σ b : ℝ} {ξ : ℝ≥0 → Ω → ℝ}

/-- The exponential moment of a Lévy increment is finite up to and including the
upper-tail exponent and depends only on the length of the increment. -/
theorem exp_increment_moment [IsProbabilityMeasure ν] (hPi : IsLevyMeasure Pi)
    (hξ : IsLevy σ b Pi ξ ν) {β : ℝ} (hβ : 0 < β)
    (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤)
    {s t : ℝ≥0} (hst : s ≤ t) {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) :
    Integrable (fun ω => Real.exp (l * (ξ t ω - ξ s ω))) ν ∧
      (∫ ω, Real.exp (l * (ξ t ω - ξ s ω)) ∂ν) =
        Real.exp (((t : ℝ) - s) * laplaceExponent σ b Pi l) := by
  have hm := (hξ.measurable t).sub (hξ.measurable s)
  let Q : ProbabilityMeasure ℝ := ⟨ν.map (fun ω => ξ t ω - ξ s ω),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩
  have h := law_exp_moment hPi hβ htail (t - s) Q
    (by
      intro u
      change charFun (ν.map (fun ω => ξ t ω - ξ s ω)) u = _
      rw [NNReal.coe_sub hst]
      exact hξ.charFun_increment s t hst u) hl hlβ
  rw [NNReal.coe_sub hst] at h
  exact ⟨(integrable_map_measure (by fun_prop) hm.aemeasurable).mp h.1,
    (integral_map hm.aemeasurable (by fun_prop)).symm.trans h.2⟩

/-- The exponential moment of a Lévy marginal is finite on the closed interval
and is given by the exponential of time times the Laplace exponent. -/
theorem exp_marginal_moment [IsProbabilityMeasure ν] (hPi : IsLevyMeasure Pi)
    (hξ : IsLevy σ b Pi ξ ν) {β : ℝ} (hβ : 0 < β)
    (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤)
    (t : ℝ≥0) {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) :
    Integrable (fun ω => Real.exp (l * ξ t ω)) ν ∧
      (∫ ω, Real.exp (l * ξ t ω) ∂ν) = Real.exp ((t : ℝ) * laplaceExponent σ b Pi l) := by
  simpa only [hξ.zero, sub_zero, NNReal.coe_zero] using
    exp_increment_moment hPi hξ hβ htail (s := 0) (t := t) bot_le hl hlβ

private theorem indep_increment_past [IsProbabilityMeasure ν]
    (hξ : IsLevy σ b Pi ξ ν) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => ξ t ω - ξ s ω) inferInstance)
      (pathFiltration ξ hξ.measurable s) ν := by
  classical
  let m (r : ℝ≥0) : MeasurableSpace Ω := MeasurableSpace.comap (ξ r) inferInstance
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => ξ t ω - ξ s ω) (inferInstance : MeasurableSpace ℝ)
  let M (S : Finset (Iic s)) := ⨆ r ∈ S, m r
  have hmΔ : mΔ () ≤ ‹MeasurableSpace Ω› := ((hξ.measurable t).sub (hξ.measurable s)).comap_le
  have hM : Monotone M := fun _ _ h => biSup_mono fun _ hr => h hr
  have hMle (S : Finset (Iic s)) : M S ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (hξ.measurable r).comap_le
  have hsup : (⨆ S, M S) = pathFiltration ξ hξ.measurable s := by
    change (⨆ S, M S) = ⨆ r ≤ s, m r
    apply le_antisymm
    · exact iSup_le fun S => iSup₂_le fun r _ => le_iSup_of_le r.1
        (le_iSup (fun _ : r.1 ≤ s => m r.1) r.2)
    · refine iSup₂_le fun r hr => ?_
      let p : Iic s := ⟨r, hr⟩
      have hsingle : m r ≤ M {p} :=
        le_iSup_of_le p (le_iSup (fun _ : p ∈ ({p} : Finset (Iic s)) => m r)
          (Finset.mem_singleton_self p))
      exact hsingle.trans (le_iSup M ({p} : Finset (Iic s)))
  change Indep (mΔ ()) (pathFiltration ξ hξ.measurable s) ν
  rw [← hsup]
  apply Indep.symm
  apply indep_iSup_of_monotone _ hMle hmΔ hM
  intro S
  let N := S.card
  let e (i : Fin N) : ℝ≥0 := (S.orderEmbOfFin rfl i).1
  have he : Monotone e := fun _ _ hij => (S.orderEmbOfFin rfl).monotone hij
  have hes (i : Fin N) : e i ≤ s := (S.orderEmbOfFin rfl i).2
  -- Include the sample times in order between time zero and the two increment endpoints.
  let τ : ℕ → ℝ≥0
    | 0 => 0
    | k + 1 => if h : k < N then e ⟨k, h⟩ else if k = N then s else t
  have hτ : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro k
    cases k with
    | zero => exact bot_le
    | succ k =>
      change (if h : k < N then e ⟨k, h⟩ else if k = N then s else t) ≤
        (if h : k + 1 < N then e ⟨k + 1, h⟩ else if k + 1 = N then s else t)
      split_ifs <;> first | exact he (Nat.le_succ _) | exact hes _ |
        exact (hes _).trans hst | exact hst | exact le_rfl | omega
  let d (k : ℕ) (ω : Ω) := ξ (τ (k + 1)) ω - ξ (τ k) ω
  let md (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (d k) inferInstance
  let m₁ (_ : Unit) : MeasurableSpace Ω := ⨆ k ∈ Iio (N + 1), md k
  have hmd (k : ℕ) : md k ≤ ‹MeasurableSpace Ω› :=
    ((hξ.measurable _).sub (hξ.measurable _)).comap_le
  have hind := indep_iSup_of_disjoint hmd (hξ.indep.nat hτ).iIndep
    (S := Iio (N + 1)) (T := {N + 1}) (by simp [Set.disjoint_singleton_right])
  have hlast : md (N + 1) = mΔ () := by
    have hs : τ (N + 1) = s := by simp [τ]
    have ht : τ (N + 1 + 1) = t := by simp [τ]
    simp only [md, d, hs, ht, mΔ]
  have hright : mΔ () ≤ ⨆ k ∈ ({N + 1} : Set ℕ), md k :=
    hlast ▸ le_iSup_of_le (N + 1)
      (le_iSup (fun _ : N + 1 ∈ ({N + 1} : Set ℕ) => md (N + 1)) (mem_singleton _))
  have htel (k : ℕ) (hk : k ≤ N + 1) : @Measurable Ω ℝ (m₁ ()) _ (ξ (τ k)) := by
    induction k with
    | zero =>
      have hz : ξ (τ 0) = fun _ => 0 := funext hξ.zero
      rw [hz]
      exact measurable_const
    | succ k ih =>
      have hdk : @Measurable Ω ℝ (m₁ ()) _ (d k) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le k (le_iSup_of_le
          (show k ∈ Iio (N + 1) from Nat.lt_of_succ_le hk) le_rfl))
      have hsum : ξ (τ (k + 1)) = fun ω => d k ω + ξ (τ k) ω := by
        funext ω
        exact (sub_add_cancel _ _).symm
      rw [hsum]
      exact hdk.add (ih (Nat.le_of_succ_le hk))
  have hleft : M S ≤ m₁ () := by
    refine iSup₂_le fun r hr => ?_
    have hr' : r ∈ range (S.orderEmbOfFin (show S.card = N from rfl)) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, hi⟩ := hr'
    have htime : τ ((i : ℕ) + 1) = r := by
      simp only [τ, dite_eq_left i.isLt, e]
      exact congrArg Subtype.val hi
    have hh := htel ((i : ℕ) + 1) (by omega)
    rw [htime] at hh
    exact hh.comap_le
  exact indep_of_indep_of_le hind hleft hright

private theorem current_measurable (hξ : IsLevy σ b Pi ξ ν) (s : ℝ≥0) :
    @Measurable Ω ℝ (pathFiltration ξ hξ.measurable s) _ (ξ s) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le
    (le_rfl : s ≤ s) le_rfl))

private theorem condExp_exp (hPi : IsLevyMeasure Pi) [IsProbabilityMeasure ν]
    (hξ : IsLevy σ b Pi ξ ν) {β : ℝ} (hβ : 0 < β)
    (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤)
    {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) {s t : ℝ≥0} (hst : s ≤ t) :
    ν[fun ω => Real.exp (l * ξ t ω) | pathFiltration ξ hξ.measurable s] =ᵐ[ν]
      fun ω => Real.exp (l * ξ s ω) *
        Real.exp (((t : ℝ) - s) * laplaceExponent σ b Pi l) := by
  let F := pathFiltration ξ hξ.measurable
  let f (ω : Ω) := Real.exp (l * ξ s ω)
  let g (ω : Ω) := Real.exp (l * (ξ t ω - ξ s ω))
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => ξ t ω - ξ s ω) (inferInstance : MeasurableSpace ℝ)
  have hf : StronglyMeasurable[F s] f :=
    ((current_measurable hξ s).const_mul l).exp.stronglyMeasurable
  have hg : StronglyMeasurable[mΔ ()] g :=
    ((comap_measurable (fun ω => ξ t ω - ξ s ω)).const_mul l).exp.stronglyMeasurable
  have hprod : f * g = fun ω => Real.exp (l * ξ t ω) := by
    funext ω
    change Real.exp (l * ξ s ω) * Real.exp (l * (ξ t ω - ξ s ω)) = _
    rw [← Real.exp_add]
    congr 1
    ring
  have hI := exp_increment_moment hPi hξ hβ htail hst hl hlβ
  have hfg : Integrable (f * g) ν := hprod ▸ (exp_marginal_moment hPi hξ hβ htail t hl hlβ).1
  have hcond := condExp_indep_eq ((hξ.measurable t).sub (hξ.measurable s)).comap_le
    (F.le s) hg (indep_increment_past hξ hst)
  rw [← hprod]
  refine (condExp_mul_of_stronglyMeasurable_left hf hfg hI.1).trans ?_
  filter_upwards [hcond] with ω hω
  change f ω * ν[g | F s] ω = _
  rw [hω]
  exact congrArg (f ω * ·) hI.2

/-- The exponentially compensated Lévy process is a martingale in its natural filtration. -/
theorem exp_compensated_martingale [IsProbabilityMeasure ν] (hPi : IsLevyMeasure Pi)
    (hξ : IsLevy σ b Pi ξ ν) {β : ℝ} (hβ : 0 < β)
    (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤)
    {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) :
    Martingale (fun t ω => Real.exp (l * ξ t ω - (t : ℝ) * laplaceExponent σ b Pi l))
      (pathFiltration ξ hξ.measurable) ν := by
  let ψ := laplaceExponent σ b Pi l
  refine ⟨fun t => ?_, ?_⟩
  · have hm := ((current_measurable hξ t).const_mul l).sub
      (measurable_const (a := (t : ℝ) * ψ))
    exact hm.exp.stronglyMeasurable
  · intro s t hst
    have he :
        (fun ω => Real.exp (l * ξ t ω - (t : ℝ) * ψ)) =
          Real.exp (-(t : ℝ) * ψ) • (fun ω => Real.exp (l * ξ t ω)) := by
      funext ω
      change Real.exp (l * ξ t ω - (t : ℝ) * ψ) = Real.exp (-(t : ℝ) * ψ) * _
      rw [← Real.exp_add]
      congr 1
      ring
    change ν[fun ω => Real.exp (l * ξ t ω - (t : ℝ) * ψ) |
      pathFiltration ξ hξ.measurable s] =ᵐ[ν] _
    rw [he]
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [condExp_exp hPi hξ hβ htail hl hlβ hst] with ω hω
    change Real.exp (-(t : ℝ) * ψ) *
      ν[fun w => Real.exp (l * ξ t w) | pathFiltration ξ hξ.measurable s] ω = _
    rw [hω, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [ψ]
    ring

private theorem exp_supermartingale [IsProbabilityMeasure ν] (hPi : IsLevyMeasure Pi)
    (hξ : IsLevy σ b Pi ξ ν) {β : ℝ} (hβ : 0 < β)
    (htail : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤)
    {l : ℝ} (hl : 0 ≤ l) (hlβ : l ≤ β) (hψ : laplaceExponent σ b Pi l ≤ 0) :
    Supermartingale (fun t ω => Real.exp (l * ξ t ω)) (pathFiltration ξ hξ.measurable) ν := by
  refine ⟨fun t => ((current_measurable hξ t).const_mul l).exp.stronglyMeasurable,
    ?_, fun t => (exp_marginal_moment hPi hξ hβ htail t hl hlβ).1⟩
  intro s t hst
  filter_upwards [condExp_exp hPi hξ hβ htail hl hlβ hst] with ω hω
  rw [hω]
  have hst' : (s : ℝ) ≤ t := hst
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst') hψ))

/-- A Lévy process drifting to minus infinity has a negative Laplace exponent at some
positive argument and satisfies the exponential bound on its overall supremum. -/
theorem lemma4_5_proof {Ω₀ : Type} [MeasurableSpace Ω₀] {ν₀ : Measure Ω₀}
    {ξ₀ : ℝ≥0 → Ω₀ → ℝ} : Lemma4_5 Pi b σ ν₀ ξ₀ := by
  let ν := ν₀
  let ξ := ξ₀
  intro hPi hν hξ hdecay β hβ htail
  constructor
  · obtain ⟨q, hq, hqβ, hψ⟩ :=
      BGW.Probability.TimeChange.FosterEstimates.exists_negative_exponent
        ν ξ hξ.measurable (laplaceExponent σ b Pi) hβ hdecay (by
          intro r hr hrβ t
          obtain ⟨hi, hI⟩ := exp_marginal_moment hPi hξ hβ htail t hr.le hrβ
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (ae_of_all _ fun _ => Real.exp_nonneg _), hI])
    exact ⟨q, hq, hqβ.le, hψ⟩
  · intro l hl hlβ hψ u _hu
    have h := BGW.Probability.TimeChange.measureReal_exists_lt_le_exp hl.le
      (exp_supermartingale hPi hξ hβ htail hl.le hlβ hψ.le)
      (ae_of_all _ hξ.zero) (ae_of_all _ fun ω => (hξ.cadlag ω).isRightContinuous) u
    have he : {ω | (u : EReal) < ⨆ s, (ξ s ω : EReal)} = {ω | ∃ t, u < ξ t ω} := by
      ext ω
      simp only [mem_ofPred_eq, lt_iSup_iff, EReal.coe_lt_coe_iff]
    rw [he]
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), neg_mul] using
      ENNReal.ofReal_le_ofReal h

end SelfSimilarMarkovChains.Lemma4_5
