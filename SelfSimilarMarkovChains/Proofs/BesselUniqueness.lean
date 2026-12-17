/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Proofs.BesselUniquenessLocalization
public import SelfSimilarMarkovChains.Proofs.BesselUniquenessMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Uniqueness of the law solving the stopped Bessel martingale problem

The weighted backward Laplace test `besselBackwardLaplace ν lam t y` is a space-time harmonic
function for the Bessel generator (`hasDerivAt_besselBackwardLaplace_generator`). Hence a
solution of the stopped Bessel martingale problem satisfies a conditional weighted Laplace
identity over every past event (`SolvesBesselMartingaleProblem.setIntegral_backward_laplace`).
These identities determine the finite-dimensional laws, so the solution from a positive initial
state is unique (`SolvesBesselMartingaleProblem.eq`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace SelfSimilarMarkovChains

private abbrev Paths := C(ℝ≥0, ℝ)
private abbrev coord (t : ℝ≥0) (w : Paths) : ℝ := w t
private abbrev history := pathFiltration coord measurable_coordinate

private noncomputable def indexPower (ν : ℝ) : ℝ := max (-ν) 0

private lemma indexPower_nonneg (ν : ℝ) : 0 ≤ indexPower ν := le_max_right _ _

private lemma indexPower_abs (ν : ℝ) : 2 * indexPower ν + ν = |ν| := by
  by_cases h : 0 ≤ ν
  · simp [indexPower, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · rw [indexPower, max_eq_left (by linarith), abs_of_neg (lt_of_not_ge h)]
    ring

private lemma indexPower_mul (ν : ℝ) : indexPower ν * (indexPower ν + ν) = 0 := by
  by_cases h : 0 ≤ ν
  · simp [indexPower, max_eq_right (neg_nonpos.mpr h)]
  · rw [indexPower, max_eq_left (by linarith)]
    ring

private noncomputable def laplaceTest (p k y : ℝ) : ℝ :=
  (y ^ 2) ^ p * Real.exp (-k * y ^ 2)

private lemma continuous_laplaceTest {p k : ℝ} (hp : 0 ≤ p) :
    Continuous (laplaceTest p k) :=
  ((Real.continuous_rpow_const hp).comp (continuous_id.pow 2)).mul (by fun_prop)

private lemma contDiffOn_laplaceTest (p k : ℝ) :
    ContDiffOn ℝ ∞ (laplaceTest p k) (Ioi 0) := by
  intro y hy
  have hsq : ContDiffAt ℝ ∞ (fun z : ℝ => z ^ 2) y := contDiffAt_id.pow 2
  have hp := hsq.rpow_const_of_ne (p := p) (pow_ne_zero _ (ne_of_gt hy))
  exact (hp.mul (show ContDiffAt ℝ ∞ (fun z : ℝ => Real.exp (-k * z^2)) y by
    fun_prop)).contDiffWithinAt

private lemma hasDerivAt_laplaceTest {y : ℝ} (hy : 0 < y) (p k : ℝ) :
    HasDerivAt (laplaceTest p k) ((2 * p / y - 2 * k * y) * laplaceTest p k y) y := by
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hpow := hsq.rpow_const (p := p) (Or.inl (pow_ne_zero _ hy.ne'))
  have hex := (hsq.const_mul (-k)).exp
  have hh : HasDerivAt (laplaceTest p k) _ y := hpow.mul hex
  convert hh using 1
  dsimp only [laplaceTest]
  rw [Real.rpow_sub_one (pow_ne_zero _ hy.ne')]
  field_simp
  ring

private lemma generator_laplaceTest {ν k y : ℝ} (hy : 0 < y) :
    besselGenerator ν (laplaceTest (indexPower ν) k) y =
      (-2 * k * (|ν| + 1) + 2 * k ^ 2 * y ^ 2) * laplaceTest (indexPower ν) k y := by
  let p := indexPower ν
  let f := laplaceTest p k
  let D (z : ℝ) := 2 * p / z - 2 * k * z
  have h₁ : HasDerivAt f (D y * f y) y := hasDerivAt_laplaceTest hy p k
  have hloc : deriv f =ᶠ[𝓝 y] fun z => D z * f z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact (hasDerivAt_laplaceTest hz p k).deriv
  have hD : HasDerivAt D (-(2 * p) / y ^ 2 - 2 * k) y := by
    have hh := ((hasDerivAt_inv hy.ne').const_mul (2 * p)).sub
      ((hasDerivAt_id y).const_mul (2 * k))
    convert hh using 1
    · ext z
      simp [D, div_eq_mul_inv]
    · ring
  have h₂ : deriv (deriv f) y =
      (-(2 * p) / y^2 - 2 * k) * f y + D y * (D y * f y) :=
    hloc.deriv_eq.trans (hD.mul h₁).deriv
  change besselGenerator ν f y = _
  rw [besselGenerator, ite_eq_left hy, h₁.deriv, h₂]
  have ha : 2 * p + ν = |ν| := indexPower_abs ν
  have hp : p * (p + ν) = 0 := indexPower_mul ν
  rw [← ha]
  have he :
      ((-(2 * p) / y^2 - 2 * k) * f y + D y * (D y * f y)) / 2 +
          (2 * ν + 1) / (2 * y) * (D y * f y) =
        (2 * (p * (p + ν)) / y^2 - 2 * k * (2 * p + ν + 1) + 2 * k^2 * y^2) * f y := by
    dsimp [D]
    field_simp
    ring
  rw [he, hp]
  simp only [mul_zero, zero_div, zero_sub]
  change _ = (-2 * k * (2 * p + ν + 1) + 2 * k ^ 2 * y ^ 2) * f y
  ring

/-- The weighted backward Laplace test for the Bessel generator. -/
noncomputable def besselBackwardLaplace (ν lam t y : ℝ) : ℝ :=
  let d := 1 + 2 * lam * t
  d ^ (-(|ν| + 1)) * laplaceTest (indexPower ν) (lam / d) y

/-- The backward Laplace test of negative index at the point one. -/
theorem besselBackwardLaplace_neg_one {a : ℝ} (ha : 0 ≤ a) (lam t : ℝ) :
    besselBackwardLaplace (-a) lam t 1 =
      (1 + 2 * lam * t) ^ (-(a + 1)) * Real.exp (-(lam / (1 + 2 * lam * t))) := by
  simp [besselBackwardLaplace, laplaceTest, abs_of_nonneg ha]

private lemma hasDerivAt_besselBackwardLaplace {ν lam t y : ℝ}
    (hd : 0 < 1 + 2 * lam * t) :
    HasDerivAt (fun s => besselBackwardLaplace ν lam s y)
      ((-2 * (lam / (1 + 2 * lam * t)) * (|ν| + 1) + 2 * (lam / (1 + 2 * lam * t))^2 * y^2) *
        besselBackwardLaplace ν lam t y) t := by
  let d (s : ℝ) := 1 + 2 * lam * s
  let a := -(abs ν + 1)
  have hd' : HasDerivAt d (2 * lam) t := by
    simpa [d] using ((hasDerivAt_id t).const_mul (2 * lam)).const_add 1
  have hp := hd'.rpow_const (p := a) (Or.inl hd.ne')
  have he := ((hasDerivAt_const t (-lam * y^2)).div hd' hd.ne').exp
  have hu := hp.mul (he.const_mul ((y^2 : ℝ) ^ indexPower ν))
  have hfun : (fun s => d s ^ a * (((y^2 : ℝ)^indexPower ν) * Real.exp ((-lam * y^2) / d s))) =
      fun s => besselBackwardLaplace ν lam s y := by
    funext s
    dsimp [besselBackwardLaplace, d, a, laplaceTest]
    ring_nf
  change HasDerivAt (fun s => d s ^ a * (((y^2 : ℝ)^indexPower ν) *
    Real.exp ((-lam * y^2) / d s))) _ t at hu
  rw [hfun] at hu
  convert hu using 1
  dsimp [besselBackwardLaplace, d, a, laplaceTest]
  rw [Real.rpow_sub_one hd.ne']
  have hex : -lam * y ^ 2 / (1 + 2 * lam * t) = -(lam / (1 + 2 * lam * t)) * y ^ 2 := by
    ring
  rw [hex]
  field_simp
  ring

/-- The weighted backward Laplace test solves the Bessel heat equation at positive states. -/
theorem hasDerivAt_besselBackwardLaplace_generator {ν lam t y : ℝ}
    (hd : 0 < 1 + 2 * lam * t) (hy : 0 < y) :
    HasDerivAt (fun s => besselBackwardLaplace ν lam s y)
      (besselGenerator ν (besselBackwardLaplace ν lam t) y) t := by
  let d := 1 + 2 * lam * t
  let k := lam / d
  let m := d ^ (-(abs ν + 1))
  let f := laplaceTest (indexPower ν) k
  have hc : besselBackwardLaplace ν lam t = fun z => m * f z := rfl
  have h₁ : deriv (fun z => m * f z) =ᶠ[𝓝 y] fun z => m * deriv f z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [deriv_const_mul _ (hasDerivAt_laplaceTest hz _ _).differentiableAt]
  have hdf : DifferentiableAt ℝ (deriv f) y := by
    have hh := contDiffOn_laplaceTest (indexPower ν) k
    have hh' : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) :=
      hh.deriv_of_isOpen isOpen_Ioi (by simp)
    exact (hh'.differentiableOn (by simp) y hy).differentiableAt (Ioi_mem_nhds hy)
  have h₂ : deriv (deriv (fun z => m * f z)) y = m * deriv (deriv f) y := by
    rw [h₁.deriv_eq, deriv_const_mul _ hdf]
  have hg : besselGenerator ν (besselBackwardLaplace ν lam t) y = m * besselGenerator ν f y := by
    rw [hc, besselGenerator, ite_eq_left hy, h₁.eq_of_nhds, h₂, besselGenerator, ite_eq_left hy]
    ring
  rw [hg, generator_laplaceTest hy]
  convert hasDerivAt_besselBackwardLaplace hd using 1
  change m * ((-2 * k * (|ν| + 1) + 2 * k ^ 2 * y ^ 2) * f y) =
    (-2 * k * (|ν| + 1) + 2 * k ^ 2 * y ^ 2) * (m * f y)
  ring

private abbrev evalReal (w : Paths) (t : ℝ) : ℝ := w t.toNNReal

private lemma continuous_evalReal : Continuous (fun p : ℝ × Paths => evalReal p.2 p.1) :=
  continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))

private lemma integrable_timePath {μ : Measure Paths} [IsFiniteMeasure μ]
    {a b C : ℝ} {F : ℝ → Paths → ℝ} (hF : Measurable (Function.uncurry F))
    (hB : ∀ᵐ w ∂μ, ∀ q ∈ uIoc a b, ‖F q w‖ ≤ C) :
    Integrable (Function.uncurry F) ((volume.restrict (uIoc a b)).prod μ) := by
  let η : Measure ℝ := volume.restrict (uIoc a b)
  let : IsFiniteMeasure η := ⟨by simp [η, Real.volume_uIoc]⟩
  apply Integrable.of_bound hF.aestronglyMeasurable C
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hF.norm measurable_const)).2
  change ∀ᵐ q ∂η, ∀ᵐ w ∂μ, ‖F q w‖ ≤ C
  have hm : MeasurableSet {z : ℝ × Paths | ‖F z.1 z.2‖ ≤ C} :=
    measurableSet_le hF.norm measurable_const
  apply (Measure.ae_ae_comm (μ := η) (ν := μ) hm).2
  filter_upwards [hB] with w hw
  exact ae_restrict_mem measurableSet_uIoc |>.mono fun q hq => hw q hq

private lemma setIntegral_test_increment {ν x : ℝ} {P : Measure Paths}
    (hP : SolvesBesselMartingaleProblem ν x P) (hx : 0 < x)
    {u : ℝ≥0} {s r : ℝ} (hus : (u : ℝ) ≤ s) (hsr : s ≤ r)
    {A : Set Paths} (hA : MeasurableSet[history u] A) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hc : Continuous f)
    (hG : Measurable (besselGenerator ν f)) {C D : ℝ}
    (hC : ∀ y ≥ 0, ‖f y‖ ≤ C) (hD : ∀ y ≥ 0, ‖besselGenerator ν f y‖ ≤ D) :
    (∫ w in A, f (evalReal w r) ∂P) - (∫ w in A, f (evalReal w s) ∂P) =
      ∫ a in s..r, ∫ w in A, besselGenerator ν f (evalReal w a) ∂P := by
  let := hP.prob
  let μ := P.restrict A
  let H (a : ℝ) (w : Paths) := besselGenerator ν f (evalReal w a)
  have h₀ : 0 ≤ s := u.coe_nonneg.trans hus
  have hr₀ : 0 ≤ r := h₀.trans hsr
  have hus' : u ≤ s.toNNReal :=
    NNReal.coe_le_coe.mp (hus.trans (Real.le_coe_toNNReal s))
  have hval := hP.setIntegral_bounded_besselTest hx (Real.toNNReal_mono hsr)
    (history.mono hus' _ hA) hf hc hG hC hD
  rw [Real.coe_toNNReal _ h₀, Real.coe_toNNReal _ hr₀] at hval
  have hI (a b : ℝ) : Integrable (Function.uncurry H) ((volume.restrict (uIoc a b)).prod μ) :=
    integrable_timePath (hG.comp continuous_evalReal.measurable)
      ((ae_restrict_of_ae hP.nonneg).mono fun w hw q _ => hD _ (hw _))
  have hJ (a b : ℝ) (hab : a ≤ b) : Integrable (fun w => ∫ q in a..b, H q w) μ := by
    have hh := (hI a b).swap.integral_prod_left
    simpa [intervalIntegral.integral_of_le hab, uIoc_of_le hab, Function.uncurry] using hh
  have hfI (q : ℝ≥0) : Integrable (fun w => f (w q)) μ :=
    Integrable.of_bound (hc.measurable.comp (measurable_coordinate q)).aestronglyMeasurable C
      ((ae_restrict_of_ae hP.nonneg).mono fun w hw => hC _ (hw q))
  have hap (a b : ℝ) : ∀ᵐ w ∂μ, IntervalIntegrable (H · w) volume a b := by
    have hh := (hI a b).swap.prod_right_ae
    simpa only [intervalIntegrable_iff, IntegrableOn, Function.uncurry, Function.comp_apply,
      Prod.swap_prod_mk] using hh
  have hJsub : (∫ w, (∫ a in (0 : ℝ)..r, H a w) ∂μ) -
      (∫ w, (∫ a in (0 : ℝ)..s, H a w) ∂μ) = ∫ w, (∫ a in s..r, H a w) ∂μ := by
    rw [← integral_sub (hJ 0 r hr₀) (hJ 0 s h₀)]
    apply integral_congr_ae
    filter_upwards [hap 0 s, hap s r] with w hw₁ hw₂
    rw [← intervalIntegral.integral_add_adjacent_intervals hw₁ hw₂, add_sub_cancel_left]
  change (∫ w, (f (evalReal w s) - f (w 0)) - (∫ a in (0 : ℝ)..s, H a w) ∂μ) =
    ∫ w, (f (evalReal w r) - f (w 0)) - (∫ a in (0 : ℝ)..r, H a w) ∂μ at hval
  have hexp (a : ℝ) (ha : 0 ≤ a) :
      (∫ w, (f (evalReal w a) - f (w 0)) - (∫ q in (0 : ℝ)..a, H q w) ∂μ) =
      (∫ w, f (evalReal w a) ∂μ) - (∫ w, f (w 0) ∂μ) -
        (∫ w, (∫ q in (0 : ℝ)..a, H q w) ∂μ) := by
    calc
      _ = (∫ w, f (evalReal w a) - f (w 0) ∂μ) -
          (∫ w, (∫ q in (0 : ℝ)..a, H q w) ∂μ) :=
        integral_sub ((hfI _).sub (hfI 0)) (hJ 0 a ha)
      _ = _ := by rw [integral_sub (hfI _) (hfI 0)]
  rw [hexp s h₀, hexp r hr₀] at hval
  change _ = ∫ a in s..r, ∫ w, H a w ∂μ
  rw [intervalIntegral_integral_swap (hI s r)]
  linarith

private lemma continuousOn_expectation {ι : Type*} [PseudoMetricSpace ι] {B : Set ι}
    {μ : Measure Paths} [IsFiniteMeasure μ] {V : ι → Paths → ℝ} {C : ℝ}
    (hV : ∀ s ∈ B, Measurable (V s))
    (hC : ∀ᵐ w ∂μ, ∀ s ∈ B, ‖V s w‖ ≤ C)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun s => V s w) B) :
    ContinuousOn (fun s => ∫ w, V s w ∂μ) B := by
  intro s hs
  have he : ∀ᶠ q in 𝓝[B] s, q ∈ B := self_mem_nhdsWithin
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (he.mono fun q hq => (hV q hq).aestronglyMeasurable)
    (he.mono fun q hq => hC.mono fun _ hw => hw q hq) (integrable_const C)
    (hc.mono fun _ hw => hw s hs)

private lemma backward_slope_tendsto_zero {L T s : ℝ} (hs : s ∈ Ioo L T)
    {J : ℝ × ℝ → ℝ} (hJ : ContinuousOn J (Icc L T ×ˢ Icc L T))
    (hzero : J (s, s) = 0) :
    Tendsto (fun r => (∫ a in s..r, J (a, r)) / (r - s)) (𝓝[>] s) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hss : (s, s) ∈ Icc L T ×ˢ Icc L T := ⟨⟨hs.1.le, hs.2.le⟩, ⟨hs.1.le, hs.2.le⟩⟩
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.continuousWithinAt_iff.mp (hJ _ hss) (ε / 2) (by positivity)
  have he : ∀ᶠ r in 𝓝[>] s, r ∈ Ioi s := self_mem_nhdsWithin
  filter_upwards [he, nhdsWithin_le_nhds (Iio_mem_nhds hs.2),
    nhdsWithin_le_nhds (Iio_mem_nhds (show s < s + δ by linarith))] with r hr hrt hrd
  have hsr : s < r := hr
  change r < s + δ at hrd
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := r) (C := ε / 2) (f := fun a => J (a, r)) (fun a ha => by
      rw [uIoc_of_le hsr.le] at ha
      have ha' : a ∈ Icc L T := ⟨hs.1.le.trans ha.1.le, ha.2.trans hrt.le⟩
      have hr' : r ∈ Icc L T := ⟨hs.1.le.trans hsr.le, hrt.le⟩
      have hd : dist (a, r) (s, s) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr ha.1.le)]; linarith [ha.2],
          by rw [abs_of_nonneg (sub_nonneg.mpr hsr.le)]; linarith⟩
      have hh := hsmall ⟨ha', hr'⟩ hd
      rw [hzero, dist_zero_right] at hh
      exact hh.le)
  rw [dist_zero_right, norm_div, Real.norm_eq_abs (r - s), abs_of_pos (sub_pos.mpr hsr),
    div_lt_iff₀ (sub_pos.mpr hsr)]
  rw [abs_of_nonneg (sub_nonneg.mpr hsr.le)] at hnorm
  exact hnorm.trans_lt (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hsr))

private lemma setIntegral_backward_eq {ν x : ℝ} {P : Measure Paths}
    (hP : SolvesBesselMartingaleProblem ν x P) (hx : 0 < x)
    {u t : ℝ≥0} (hut : u ≤ t) {A : Set Paths} (hA : MeasurableSet[history u] A)
    {V G : ℝ → ℝ → ℝ} (hV : Continuous (Function.uncurry V))
    (hG : Continuous (Function.uncurry G)) {C D : ℝ}
    (hC : ∀ s ∈ Icc (u : ℝ) (t : ℝ), ∀ y ≥ 0, ‖V s y‖ ≤ C)
    (hD : ∀ s ∈ Icc (u : ℝ) (t : ℝ), ∀ y ≥ 0, ‖G s y‖ ≤ D)
    (hVt : ∀ s ∈ Icc (u : ℝ) (t : ℝ), ∀ y, HasDerivAt (V · y) (-G s y) s)
    (hVs : ∀ s ∈ Icc (u : ℝ) (t : ℝ), ContDiffOn ℝ ∞ (V s) (Ioi 0))
    (hLG : ∀ s ∈ Icc (u : ℝ) (t : ℝ), Measurable (besselGenerator ν (V s)))
    (hLGb : ∀ s ∈ Icc (u : ℝ) (t : ℝ), ∀ y ≥ 0, ‖besselGenerator ν (V s) y‖ ≤ D)
    (hGen : ∀ᵐ w ∂P, ∀ s ∈ Icc (u : ℝ) (t : ℝ), ∀ a : ℝ,
      besselGenerator ν (V s) (evalReal w a) = G s (evalReal w a)) :
    (∫ w in A, V u (w u) ∂P) = ∫ w in A, V t (w t) ∂P := by
  let := hP.prob
  let μ := P.restrict A
  let B := Icc (u : ℝ) (t : ℝ)
  let F (s : ℝ) := ∫ w, V s (evalReal w s) ∂μ
  have hF : ContinuousOn F B := by
    apply continuousOn_expectation (C := C)
    · intro s _
      exact hV.measurable.comp (measurable_const.prodMk
        (measurable_coordinate s.toNNReal))
    · filter_upwards [ae_restrict_of_ae hP.nonneg] with w hw
      exact fun s hs => hC s hs _ (hw _)
    · exact ae_of_all _ fun w => (hV.comp (continuous_id.prodMk
        (w.continuous.comp continuous_real_toNNReal))).continuousOn
  have hF' (s : ℝ) (hs : s ∈ Ioo (u : ℝ) (t : ℝ)) :
      HasDerivWithinAt F 0 (Ioi s) s := by
    let J (p : ℝ × ℝ) := ∫ w, G s (evalReal w p.1) - G p.1 (evalReal w p.2) ∂μ
    have hsB : s ∈ B := ⟨hs.1.le, hs.2.le⟩
    have hJ : ContinuousOn J (B ×ˢ B) := by
      apply continuousOn_expectation (C := D + D)
      · intro p _
        exact (hG.measurable.comp (measurable_const.prodMk
          (measurable_coordinate p.1.toNNReal))).sub
          (hG.measurable.comp (measurable_const.prodMk
            (measurable_coordinate p.2.toNNReal)))
      · filter_upwards [ae_restrict_of_ae hP.nonneg] with w hw
        exact fun p hp => (norm_sub_le _ _).trans
          (add_le_add (hD s hsB _ (hw _)) (hD _ hp.1 _ (hw _)))
      · exact ae_of_all _ fun w => ((hG.comp (continuous_const.prodMk
          ((w.continuous.comp continuous_real_toNNReal).comp continuous_fst))).sub
          (hG.comp (continuous_fst.prodMk
            ((w.continuous.comp continuous_real_toNNReal).comp continuous_snd)))).continuousOn
    have hJzero : J (s, s) = 0 := by simp [J]
    have hdecomp (r : ℝ) (hsr : s < r) (hrt : r < (t : ℝ)) :
        F r - F s = ∫ a in s..r, J (a, r) := by
      have hrB : r ∈ B := ⟨hs.1.le.trans hsr.le, hrt.le⟩
      have hB (a : ℝ) (ha : a ∈ uIoc s r) : a ∈ B := by
        rw [uIoc_of_le hsr.le] at ha
        exact ⟨hs.1.le.trans ha.1.le, ha.2.trans hrt.le⟩
      have hGtime : Measurable (Function.uncurry (fun a w => G a (evalReal w r))) :=
        hG.measurable.comp (measurable_fst.prodMk
          ((measurable_coordinate r.toNNReal).comp measurable_snd))
      have hGspace : Measurable (Function.uncurry (fun a w => G s (evalReal w a))) :=
        hG.measurable.comp (measurable_const.prodMk continuous_evalReal.measurable)
      have hi₁ := integrable_timePath (μ := μ) (a := s) (b := r) hGtime
        ((ae_restrict_of_ae hP.nonneg).mono fun w hw a ha => hD a (hB a ha) _ (hw _))
      have hi₂ := integrable_timePath (μ := μ) (a := s) (b := r) hGspace
        ((ae_restrict_of_ae hP.nonneg).mono fun w hw _ _ => hD s hsB _ (hw _))
      have hI₁ : IntervalIntegrable (fun a => ∫ w, G a (evalReal w r) ∂μ) volume s r :=
        intervalIntegrable_iff.mpr hi₁.integral_prod_left
      have hI₂ : IntervalIntegrable (fun a => ∫ w, G s (evalReal w a) ∂μ) volume s r :=
        intervalIntegrable_iff.mpr hi₂.integral_prod_left
      have htest := setIntegral_test_increment hP hx hs.1.le hsr.le hA (hVs s hsB)
        (hV.comp (continuous_const.prodMk continuous_id)) (hLG s hsB) (hC s hsB) (hLGb s hsB)
      have hgen (a : ℝ) :
          (∫ w, besselGenerator ν (V s) (evalReal w a) ∂μ) =
            ∫ w, G s (evalReal w a) ∂μ :=
        integral_congr_ae ((ae_restrict_of_ae hGen).mono fun w hw => hw s hsB a)
      have htest' : (∫ w, V s (evalReal w r) ∂μ) - (∫ w, V s (evalReal w s) ∂μ) =
          ∫ a in s..r, ∫ w, G s (evalReal w a) ∂μ := by
        refine htest.trans ?_
        exact intervalIntegral.integral_congr fun a _ => hgen a
      have hft (w : Paths) :
          (∫ a in s..r, G a (evalReal w r)) =
            V s (evalReal w r) - V r (evalReal w r) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun a => V a (evalReal w r)) (f' := fun a => -G a (evalReal w r))
          (fun a ha => hVt a (by
            rw [uIcc_of_le hsr.le] at ha
            exact ⟨hs.1.le.trans ha.1, ha.2.trans hrt.le⟩) _)
          ((hG.comp (continuous_id.prodMk continuous_const)).neg.intervalIntegrable s r)
        rw [intervalIntegral.integral_neg] at h
        linarith
      have hVi (a b : ℝ) (ha : a ∈ B) :
          Integrable (fun w => V a (evalReal w b)) μ :=
        Integrable.of_bound (hV.measurable.comp (measurable_const.prodMk
          (measurable_coordinate b.toNNReal))).aestronglyMeasurable C
          ((ae_restrict_of_ae hP.nonneg).mono fun w hw => hC a ha _ (hw _))
      have htime := intervalIntegral_integral_swap hi₁
      simp_rw [hft] at htime
      rw [integral_sub (hVi s r hsB) (hVi r r hrB)] at htime
      have hJint : (∫ a in s..r, J (a, r)) =
          (∫ a in s..r, ∫ w, G s (evalReal w a) ∂μ) -
            (∫ a in s..r, ∫ w, G a (evalReal w r) ∂μ) := by
        rw [← intervalIntegral.integral_sub hI₂ hI₁]
        apply intervalIntegral.integral_congr
        intro a ha
        have ha' : a ∈ B := by
          rw [uIcc_of_le hsr.le] at ha
          exact ⟨hs.1.le.trans ha.1, ha.2.trans hrt.le⟩
        have hGi (c d : ℝ) (hc : c ∈ B) : Integrable (fun w => G c (evalReal w d)) μ :=
          Integrable.of_bound (hG.measurable.comp (measurable_const.prodMk
            (measurable_coordinate d.toNNReal))).aestronglyMeasurable D
            ((ae_restrict_of_ae hP.nonneg).mono fun w hw => hD c hc _ (hw _))
        exact integral_sub (hGi s a hsB) (hGi a r ha')
      rw [hJint, htime]
      change _ - _ = _
      dsimp only [F]
      linarith
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have he : ∀ᶠ r in 𝓝[>] s, r ∈ Ioi s := self_mem_nhdsWithin
    apply (backward_slope_tendsto_zero hs hJ hJzero).congr'
    filter_upwards [he, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
    rw [slope_def_field, hdecomp r hr hrt]
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (NNReal.coe_le_coe.mpr hut) hF hF' (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at h
  have he := sub_eq_zero.mp h.symm
  simpa only [F, evalReal, Real.toNNReal_coe] using he.symm

private lemma bounded_rpow_exp {p k : ℝ} (hp : 0 ≤ p) (hk : 0 < k) :
    ∃ B ≥ 0, ∀ z ≥ 0, z ^ p * Real.exp (-k * z) ≤ B := by
  let f (z : ℝ) := z ^ p * Real.exp (-k * z)
  have hc : Continuous f := (Real.continuous_rpow_const hp).mul (by fun_prop)
  have hlim : Tendsto f atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p k hk
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually_lt_const zero_lt_one)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, zero_le_one.trans (le_max_right _ _), fun z hz => ?_⟩
  by_cases hzb : z ≤ b
  · exact (le_abs_self (f z)).trans ((by simpa [Real.norm_eq_abs] using hC z ⟨hz, hzb⟩ :
      |f z| ≤ C).trans (le_max_left _ _))
  · exact (hb z (le_of_not_ge hzb)).le.trans (le_max_right _ _)

private lemma uniform_backward_bounds {ν lam L T : ℝ} (hlam : 0 < lam) (hLT : L ≤ T) :
    ∃ C D : ℝ, ∀ s ∈ Icc L T, ∀ y : ℝ,
      ‖besselBackwardLaplace ν lam (T - s) y‖ ≤ C ∧
      ‖(-2 * (lam / (1 + 2 * lam * (T - s))) * (|ν| + 1) +
        2 * (lam / (1 + 2 * lam * (T - s)))^2 * y^2) *
           besselBackwardLaplace ν lam (T - s) y‖ ≤ D := by
  let p := indexPower ν
  let d₀ := 1 + 2 * lam * (T - L)
  let k₀ := lam / d₀
  have hp := indexPower_nonneg ν
  have hk₀ : 0 < k₀ := by dsimp [k₀, d₀]; positivity
  obtain ⟨C, hC₀, hC⟩ := bounded_rpow_exp hp hk₀
  obtain ⟨D, hD₀, hD⟩ := bounded_rpow_exp (show 0 ≤ p + 1 by linarith) hk₀
  refine ⟨C, 2 * lam * (|ν| + 1) * C + 2 * lam^2 * D, fun s hs y => ?_⟩
  let d := 1 + 2 * lam * (T - s)
  let k := lam / d
  let m := d ^ (-(|ν| + 1))
  let V := besselBackwardLaplace ν lam (T - s) y
  have hd : 1 ≤ d := by dsimp [d]; nlinarith [hs.2]
  have hdp : 0 < d := zero_lt_one.trans_le hd
  have hdd₀ : d ≤ d₀ := by dsimp [d, d₀]; nlinarith [hs.1]
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hkk₀ : k₀ ≤ k := div_le_div_of_nonneg_left hlam.le hdp hdd₀
  have hklam : k ≤ lam := div_le_self hlam.le hd
  have hm : 0 ≤ m := Real.rpow_nonneg hdp.le _
  have hm₁ : m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (neg_nonpos.mpr (by positivity))
  have hV : 0 ≤ V := by dsimp [V, besselBackwardLaplace, laplaceTest]; positivity
  have hE : Real.exp (-k * y ^ 2) ≤ Real.exp (-k₀ * y ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hkk₀) (sq_nonneg y)])
  have hVm : V ≤ (y ^ 2) ^ p * Real.exp (-k₀ * y ^ 2) := calc
    _ ≤ 1 * ((y ^ 2) ^ p * Real.exp (-k * y ^ 2)) :=
      mul_le_mul_of_nonneg_right hm₁ (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hVC : V ≤ C := hVm.trans (hC (y ^ 2) (sq_nonneg y))
  have hVD : y ^ 2 * V ≤ D := by
    refine (mul_le_mul_of_nonneg_left hVm (sq_nonneg y)).trans ?_
    have he : y^2 * (y^2 : ℝ)^p = (y^2 : ℝ)^(p + 1) := by
      by_cases hy : y = 0
      · simp [hy, Real.zero_rpow (show p + 1 ≠ 0 by linarith)]
      · rw [Real.rpow_add (sq_pos_of_ne_zero hy), Real.rpow_one, mul_comm]
    rw [← mul_assoc, he]
    exact hD (y^2) (sq_nonneg y)
  refine ⟨?_, ?_⟩
  · change ‖V‖ ≤ C
    simpa [Real.norm_eq_abs, abs_of_nonneg hV] using hVC
  · change ‖(-2 * k * (|ν| + 1) + 2 * k^2 * y^2) * V‖ ≤ _
    rw [add_mul]
    apply (norm_add_le _ _).trans
    have hp₁ : 0 ≤ 2 * k * (|ν| + 1) * V := by positivity
    have hp₂ : 0 ≤ 2 * k^2 * y^2 * V := by positivity
    rw [show -2 * k * (|ν| + 1) * V = -(2 * k * (|ν| + 1) * V) by ring, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg hp₁, Real.norm_eq_abs, abs_of_nonneg hp₂]
    apply add_le_add
    · exact mul_le_mul (by gcongr) hVC hV (by positivity)
    · rw [mul_assoc]
      exact mul_le_mul (by gcongr) hVD (by positivity) (by positivity)

private noncomputable def backwardDenom (lam T s : ℝ) : ℝ :=
  max (1 / 2) (1 + 2 * lam * (T - s))

private noncomputable def backwardValue (ν lam T s y : ℝ) : ℝ :=
  let d := backwardDenom lam T s
  d ^ (-(|ν| + 1)) * laplaceTest (indexPower ν) (lam / d) y

private noncomputable def backwardRhs (ν lam T s y : ℝ) : ℝ :=
  let k := lam / backwardDenom lam T s
  (-2 * k * (|ν| + 1) + 2 * k ^ 2 * y ^ 2) * backwardValue ν lam T s y

private lemma continuous_backwardValue (ν lam T : ℝ) :
    Continuous (Function.uncurry (backwardValue ν lam T)) := by
  have hd : Continuous (fun q : ℝ × ℝ => backwardDenom lam T q.1) :=
    continuous_const.max (by fun_prop)
  have hdp (q : ℝ × ℝ) : 0 < backwardDenom lam T q.1 :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hk : Continuous (fun q : ℝ × ℝ => lam / backwardDenom lam T q.1) :=
    continuous_const.div hd (fun q => (hdp q).ne')
  have hp : Continuous (fun q : ℝ × ℝ => (q.2^2)^indexPower ν) :=
    (continuous_snd.pow 2).rpow_const (fun _ => Or.inr (indexPower_nonneg ν))
  exact (hd.rpow_const (fun q => Or.inl (hdp q).ne')).mul
    (hp.mul (Real.continuous_exp.comp (hk.neg.mul (continuous_snd.pow 2))))

private lemma continuous_backwardRhs (ν lam T : ℝ) :
    Continuous (Function.uncurry (backwardRhs ν lam T)) := by
  have hd : Continuous (fun q : ℝ × ℝ => backwardDenom lam T q.1) :=
    continuous_const.max (by fun_prop)
  have hk : Continuous (fun q : ℝ × ℝ => lam / backwardDenom lam T q.1) :=
    continuous_const.div hd (fun _ => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (le_max_left _ _)))
  exact (((continuous_const.mul hk).mul continuous_const).add
    ((continuous_const.mul (hk.pow 2)).mul (continuous_snd.pow 2))).mul
      (continuous_backwardValue ν lam T)

private lemma backwardDenom_eq {lam T s : ℝ} (hlam : 0 < lam) (hs : s ≤ T) :
    backwardDenom lam T s = 1 + 2 * lam * (T - s) := by
  apply max_eq_right
  nlinarith

/-- The conditional weighted Laplace identity for a solution of the stopped Bessel
martingale problem, integrated over a past event. -/
theorem SolvesBesselMartingaleProblem.setIntegral_backward_laplace
    {ν x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : SolvesBesselMartingaleProblem ν x P)
    (hx : 0 < x) {u t : ℝ≥0} (hut : u ≤ t) {A : Set C(ℝ≥0, ℝ)}
    (hA : MeasurableSet[pathFiltration (fun s (w : C(ℝ≥0, ℝ)) => w s) measurable_coordinate u] A)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ w in A, (w t ^ 2) ^ (max (-ν) 0) * Real.exp (-lam * w t ^ 2) ∂P) =
      ∫ w in A, besselBackwardLaplace ν lam ((t : ℝ) - u) (w u) ∂P := by
  let V := backwardValue ν lam (t : ℝ)
  let G := backwardRhs ν lam (t : ℝ)
  let B := Icc (u : ℝ) (t : ℝ)
  have hco := NNReal.coe_le_coe.mpr hut
  have hd (s : ℝ) (hs : s ∈ B) : 0 < 1 + 2 * lam * ((t : ℝ) - s) := by
    have hh := hs.2
    positivity
  have hV (s : ℝ) (hs : s ∈ B) :
      V s = besselBackwardLaplace ν lam ((t : ℝ) - s) := by
    funext y
    simp [V, backwardValue, backwardDenom_eq hlam hs.2, besselBackwardLaplace]
  have hG (s : ℝ) (hs : s ∈ B) (y : ℝ) :
      G s y = (-2 * (lam / (1 + 2 * lam * ((t : ℝ) - s))) * (|ν| + 1) +
        2 * (lam / (1 + 2 * lam * ((t : ℝ) - s)))^2 * y^2) * V s y := by
    simp [G, V, backwardRhs, backwardDenom_eq hlam hs.2]
  have hgen (s : ℝ) (hs : s ∈ B) (y : ℝ) (hy : 0 < y) :
      besselGenerator ν (V s) y = G s y := by
    rw [hV s hs, hG s hs, hV s hs]
    exact (hasDerivAt_besselBackwardLaplace_generator (hd s hs) hy).deriv.symm.trans
      (hasDerivAt_besselBackwardLaplace (hd s hs)).deriv
  have hL (s : ℝ) (hs : s ∈ B) :
      besselGenerator ν (V s) = fun y => if 0 < y then G s y else 0 := by
    funext y
    by_cases hy : 0 < y
    · rw [ite_eq_left hy, hgen s hs y hy]
    · simp [besselGenerator, hy]
  obtain ⟨C, D, hCD⟩ := uniform_backward_bounds (ν := ν) hlam hco
  have hh (s : ℝ) (hs : s ∈ B) (y : ℝ) :
      ‖V s y‖ ≤ C ∧ ‖G s y‖ ≤ D := by
    rw [hG s hs, hV s hs]
    exact hCD s hs y
  have haf : ∀ᵐ w ∂P, ∀ s ∈ B, ∀ a : ℝ,
      besselGenerator ν (V s) (evalReal w a) = G s (evalReal w a) := by
    by_cases hν : 0 ≤ ν
    · exact (hP.ae_pos_of_nonneg_index hν hx).mono fun w hw s hs a => hgen s hs _ (hw _)
    · filter_upwards [hP.nonneg] with w hw s hs a
      rcases (hw a.toNNReal).eq_or_lt with he | hp
      · rw [show evalReal w a = 0 from he.symm, hL s hs, hG s hs, hV s hs]
        have hn : indexPower ν ≠ 0 := by
          rw [indexPower, max_eq_left (by linarith)]
          exact ne_of_gt (by linarith)
        simp [besselBackwardLaplace, laplaceTest, Real.zero_rpow hn]
      · exact hgen s hs _ hp
  have hT (s : ℝ) (hs : s ∈ B) (y : ℝ) : HasDerivAt (V · y) (-G s y) s := by
    have hd' : 1 / 2 < 1 + 2 * lam * ((t : ℝ) - s) := by nlinarith [hs.2]
    have hloc : (fun r => besselBackwardLaplace ν lam ((t : ℝ) - r) y) =ᶠ[𝓝 s] (V · y) := by
      have hcont : Continuous fun r : ℝ => 1 + 2 * lam * ((t : ℝ) - r) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hd')] with r hr
      have hd'' : backwardDenom lam t r = 1 + 2 * lam * ((t : ℝ) - r) := max_eq_right hr.le
      simp [V, backwardValue, hd'', besselBackwardLaplace]
    have hder := (hasDerivAt_besselBackwardLaplace (ν := ν) (y := y) (hd s hs)).comp s
      ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s))
    have hh' : HasDerivAt (fun r => besselBackwardLaplace ν lam ((t : ℝ) - r) y) (-G s y) s := by
      rw [hG s hs, hV s hs]
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using hder
    exact hh'.congr_of_eventuallyEq hloc.symm
  have htest (s : ℝ) (hs : s ∈ B) : ContDiffOn ℝ ∞ (V s) (Ioi 0) := by
    rw [hV s hs]
    exact contDiffOn_const.mul (contDiffOn_laplaceTest _ _)
  have hme (s : ℝ) (hs : s ∈ B) : Measurable (besselGenerator ν (V s)) := by
    rw [hL s hs]
    exact (continuous_backwardRhs ν lam t |>.comp
      (continuous_const.prodMk continuous_id)).measurable.ite measurableSet_Ioi measurable_const
  have hgb (s : ℝ) (hs : s ∈ B) (y : ℝ) (_ : 0 ≤ y) :
      ‖besselGenerator ν (V s) y‖ ≤ D := by
    rw [hL s hs]
    change ‖if 0 < y then G s y else 0‖ ≤ D
    split_ifs
    · exact (hh s hs y).2
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hh s hs y).2
  have h := setIntegral_backward_eq hP hx hut hA (continuous_backwardValue ν lam t)
    (continuous_backwardRhs ν lam t) (fun s hs y _ => (hh s hs y).1)
    (fun s hs y _ => (hh s hs y).2) hT htest hme hgb haf
  have hu₁ : V u = besselBackwardLaplace ν lam ((t : ℝ) - u) := hV u ⟨le_rfl, hco⟩
  have ht₁ : V t = laplaceTest (indexPower ν) lam := by
    rw [hV t ⟨hco, le_rfl⟩]
    funext y
    simp [besselBackwardLaplace]
  change (∫ w in A, V u (w u) ∂P) = ∫ w in A, V t (w t) ∂P at h
  simpa only [hu₁, ht₁, laplaceTest, indexPower] using h.symm

/-- The stopped Bessel martingale problem has at most one law from each positive initial state. -/
theorem SolvesBesselMartingaleProblem.eq {ν x : ℝ} (hx : 0 < x)
    {P Q : Measure C(ℝ≥0, ℝ)} (hP : SolvesBesselMartingaleProblem ν x P)
    (hQ : SolvesBesselMartingaleProblem ν x Q) : P = Q := by
  let p := indexPower ν
  let g (z : ℝ) := (max z 0)^p * Real.exp (-(max z 0))
  have hp : 0 ≤ p := indexPower_nonneg ν
  have hg : Measurable g := (((Real.continuous_rpow_const hp).comp
    (continuous_id.max continuous_const)).mul (by fun_prop)).measurable
  have hg₀ (y : ℝ) : 0 ≤ g y := by dsimp [g]; positivity
  have hgpos (y : ℝ) (hy : 0 < y) : 0 < g y := by
    dsimp [g]
    rw [max_eq_left hy.le]
    positivity
  obtain ⟨C, _, hC⟩ := bounded_rpow_exp hp zero_lt_one
  have hgC (y : ℝ) : g y ≤ C := by simpa [g] using hC (max y 0) (le_max_right _ _)
  let K (u t : ℝ≥0) (q : ℝ) := besselBackwardLaplace ν (1 + q) ((t : ℝ) - u)
  have hK (u t : ℝ≥0) (q : ℝ) : Measurable (K u t q) :=
    (continuous_const.mul (continuous_laplaceTest hp)).measurable
  apply eq_of_weighted_laplace hP hQ hg hg₀ hgpos hgC K hK
  intro M hM u t hut A hA q hq
  have hSol : SolvesBesselMartingaleProblem ν x M := by
    rcases (show M = P ∨ M = Q by simpa using hM) with rfl | rfl
    · exact hP
    · exact hQ
  rw [← hSol.setIntegral_backward_laplace hx hut hA (show 0 < 1 + q by linarith)]
  apply integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp [g, p, indexPower]
  rw [max_eq_left (sq_nonneg (w t)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

end SelfSimilarMarkovChains
