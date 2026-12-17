/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Proofs.BesselExistence
public import SelfSimilarMarkovChains.Bridges.Clock
public import SelfSimilarMarkovChains.Convergence.Diagonal
public import SelfSimilarMarkovChains.Estimates.Lifetime

/-!
# Brownian motion with drift as a Lévy process, and its time change

`brownianLevy s ν` is Brownian motion sampled at the time scale `s ^ 2`, with linear drift. It is
a Lévy process with Gaussian coefficient `s`, drift `ν * s ^ 2` and zero Lévy measure
(`isLevy_brownianLevy`), it drifts to minus infinity exactly when `ν < 0`
(`driftsToBot_brownianLevy_iff`), and its lifetime and Lamperti transform are those of the
unscaled drifted path up to the time scaling (`lifetime_brownianLevy`, `lamperti_brownianLevy`).
This transfers convergence to the stopped Bessel realization
(`tendstoInLaw_lamperti_brownianLevy`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open BGW.Probability.TimeChange
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- Brownian motion sampled at a quadratic time scale, with linear drift. -/
noncomputable def brownianLevy (s ν : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  w ((s ^ 2).toNNReal * t) - w 0 + ν * s ^ 2 * t

/-- The zero measure satisfies `IsLevyMeasure`. -/
theorem isLevyMeasure_zero : IsLevyMeasure (0 : Measure ℝ) where
  zero := rfl
  neg_one := rfl
  one := rfl
  lintegral_lt_top := by simp

/-- The Laplace exponent with zero Lévy measure is quadratic plus linear. -/
theorem laplaceExponent_zero (σ b l : ℝ) :
    laplaceExponent σ b 0 l = σ ^ 2 * l ^ 2 / 2 + b * l := by
  simp [laplaceExponent]

private lemma continuous_brownianLevy (s ν : ℝ) (w : C(ℝ≥0, ℝ)) :
    Continuous (fun t => brownianLevy s ν t w) := by
  unfold brownianLevy
  fun_prop

private lemma brownianLevy_zero (s ν : ℝ) (w : C(ℝ≥0, ℝ)) :
    brownianLevy s ν 0 w = 0 := by
  simp [brownianLevy]

private lemma brownianLevy_sub (s ν : ℝ) (r t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    brownianLevy s ν t w - brownianLevy s ν r w =
      (w ((s ^ 2).toNNReal * t) - w ((s ^ 2).toNNReal * r)) +
        ν * s ^ 2 * ((t : ℝ) - r) := by
  simp only [brownianLevy]
  ring

private lemma nndist_scaled_time {s : ℝ} {r t : ℝ≥0} (hrt : r ≤ t) :
    nndist (((s ^ 2).toNNReal * t : ℝ≥0) : ℝ)
      (((s ^ 2).toNNReal * r : ℝ≥0) : ℝ) =
      (s ^ 2 * ((t : ℝ) - r)).toNNReal := by
  apply NNReal.coe_injective
  rw [Real.nndist_eq]
  change |(s ^ 2).toNNReal * (t : ℝ) - (s ^ 2).toNNReal * (r : ℝ)| = _
  rw [Real.coe_toNNReal _ (sq_nonneg s)]
  rw [show s ^ 2 * (t : ℝ) - s ^ 2 * (r : ℝ) =
    s ^ 2 * ((t : ℝ) - r) by ring]
  exact (abs_of_nonneg (mul_nonneg (sq_nonneg s)
    (sub_nonneg.2 (by exact_mod_cast hrt)))).trans
    (Real.coe_toNNReal _ (mul_nonneg (sq_nonneg s)
      (sub_nonneg.2 (by exact_mod_cast hrt)))).symm

/-- Time-changed Brownian motion with linear drift has the stated Lévy characteristics. -/
theorem isLevy_brownianLevy {s ν : ℝ} (_hs : 0 < s) {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) :
    IsLevy s (ν * s ^ 2) 0 (brownianLevy s ν) W where
  measurable t := by
    unfold brownianLevy
    fun_prop
  cadlag w := (continuous_brownianLevy s ν w).isCadlag
  zero := brownianLevy_zero s ν
  indep n t ht := by
    have htime : Monotone (fun i => (s ^ 2).toNNReal * t i) :=
      fun _ _ h => mul_le_mul_of_nonneg_left (ht h) bot_le
    have hindep := hW.hasIndepIncrements n (fun i => (s ^ 2).toNNReal * t i) htime
    have hscaled := hindep.comp
      (fun i x => x + ν * s ^ 2 * ((t i.succ : ℝ) - t i.castSucc))
      (fun _ => by fun_prop)
    refine hscaled.congr fun i => Filter.Eventually.of_forall fun w => ?_
    simpa only [Function.comp_apply, Pi.sub_apply] using
      (brownianLevy_sub s ν (t i.castSucc) (t i.succ) w).symm
  charFun_increment r t hrt l := by
    let c : ℝ≥0 := (s ^ 2).toNNReal
    let d : ℝ := ν * s ^ 2 * ((t : ℝ) - r)
    have hlaw : HasLaw
        (fun w : C(ℝ≥0, ℝ) => brownianLevy s ν t w - brownianLevy s ν r w)
        (gaussianReal (0 + d) (nndist ((c * t : ℝ≥0) : ℝ) ((c * r : ℝ≥0) : ℝ))) W := by
      have hbase := gaussianReal_add_const (hW.hasLaw_sub (c * t) (c * r)) d
      apply hbase.congr
      filter_upwards with w
      simpa only [d, c, zero_add, Pi.sub_apply] using brownianLevy_sub s ν r t w
    rw [hlaw.map_eq, charFun_gaussianReal, nndist_scaled_time hrt]
    simp only [charExponent, MeasureTheory.integral_zero_measure, add_zero]
    congr 1
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg s)
      (sub_nonneg.2 (by exact_mod_cast hrt)))]
    simp only [d]
    push_cast
    ring

private lemma exponentialClock_scaled {c : ℝ} (hc : 0 < c) (γ : ℝ)
    (z : ℝ≥0 → ℝ) (u : ℝ≥0) :
    exponentialClock γ (fun t => z (c.toNNReal * t)) u =
      exponentialClock γ z (c.toNNReal * u) / c := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun r : ℝ => Real.exp (γ * z r.toNNReal)) (a := 0) (b := (u : ℝ)) hc.ne'
  calc
    _ = ∫ r in (0 : ℝ)..(u : ℝ), Real.exp (γ * z (c.toNNReal * r.toNNReal)) :=
      (intervalIntegral.integral_of_le u.2).symm
    _ = c⁻¹ • ∫ r in (0 : ℝ)..(c * (u : ℝ)),
        Real.exp (γ * z r.toNNReal) := by
      simp_rw [← Real.toNNReal_mul hc.le]
      rw [h, mul_zero]
    _ = _ := by
      simp only [smul_eq_mul, div_eq_inv_mul, exponentialClock]
      congr 1
      simp only [NNReal.coe_mul, Real.coe_toNNReal c hc.le]
      exact intervalIntegral.integral_of_le (mul_nonneg hc.le u.2)

private lemma surjective_scaled_time {c : ℝ} (hc : 0 < c) :
    Function.Surjective (fun u : ℝ≥0 => c.toNNReal * u) := by
  intro v
  refine ⟨c.toNNReal⁻¹ * v, ?_⟩
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ (Real.toNNReal_pos.mpr hc).ne', one_mul]

private lemma exponentialClockLifetime_scaled {c : ℝ} (hc : 0 < c) (γ : ℝ)
    (z : ℝ≥0 → ℝ) :
    exponentialClockLifetime γ (fun t => z (c.toNNReal * t)) =
      exponentialClockLifetime γ z / ENNReal.ofReal c := by
  unfold exponentialClockLifetime
  calc
    _ = ⨆ u : ℝ≥0, ENNReal.ofReal (exponentialClock γ z (c.toNNReal * u)) /
        ENNReal.ofReal c := iSup_congr fun u => by
      rw [exponentialClock_scaled hc, ENNReal.ofReal_div_of_pos hc]
    _ = ⨆ v : ℝ≥0, ENNReal.ofReal (exponentialClock γ z v) / ENNReal.ofReal c :=
      Function.Surjective.iSup_comp (surjective_scaled_time hc)
        (fun v : ℝ≥0 => ENNReal.ofReal (exponentialClock γ z v) / ENNReal.ofReal c)
    _ = _ := (ENNReal.iSup_div _ _).symm

private lemma exponentialClockInverse_scaled {c : ℝ} (hc : 0 < c) (γ : ℝ)
    (z : ℝ≥0 → ℝ) (t : ℝ) :
    exponentialClockInverse γ (fun u => z (c.toNNReal * u)) t =
      (c.toNNReal : ℝ≥0∞)⁻¹ * exponentialClockInverse γ z (c * t) := by
  let A := (fun u : ℝ≥0 => (u : ℝ≥0∞)) ''
    {u | c * t < exponentialClock γ z u}
  have hc0 : (c.toNNReal : ℝ≥0∞) ≠ 0 :=
    (ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hc)).ne'
  have hctop : (c.toNNReal : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hmap : (c.toNNReal : ℝ≥0∞)⁻¹ * sInf A =
      sInf (((c.toNNReal : ℝ≥0∞)⁻¹ * ·) '' A) := by
    simp only [sInf_eq_iInf, iInf_image]
    rw [ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.mpr hctop)
      (ENNReal.inv_ne_top.mpr hc0)]
    apply iInf_congr
    intro a
    rw [ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.mpr hctop)
      (ENNReal.inv_ne_top.mpr hc0)]
  rw [exponentialClockInverse, exponentialClockInverse]
  change _ = (c.toNNReal : ℝ≥0∞)⁻¹ * sInf A
  refine (congrArg sInf ?_).trans hmap.symm
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(c.toNNReal * u : ℝ≥0∞), ⟨c.toNNReal * u, ?_, rfl⟩, ?_⟩
    · change t < exponentialClock γ (fun u => z (c.toNNReal * u)) u at hu
      rw [exponentialClock_scaled hc] at hu
      change c * t < exponentialClock γ z (c.toNNReal * u)
      rw [mul_comm c t]
      exact (lt_div_iff₀ hc).1 hu
    · change (c.toNNReal : ℝ≥0∞)⁻¹ *
        ((c.toNNReal : ℝ≥0∞) * (u : ℝ≥0∞)) = (u : ℝ≥0∞)
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := surjective_scaled_time hc v
    refine ⟨u, ?_, ?_⟩
    · change c * t < exponentialClock γ z (c.toNNReal * u) at hv
      change t < exponentialClock γ (fun u => z (c.toNNReal * u)) u
      rw [exponentialClock_scaled hc]
      apply (lt_div_iff₀ hc).2
      simpa [mul_comm] using hv
    · simp only [ENNReal.coe_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

private lemma absorbedExponentialTimeChange_scaled {c : ℝ} (hc : 0 < c) (γ : ℝ)
    (z : ℝ≥0 → ℝ) (t : ℝ) :
    absorbedExponentialTimeChange γ (fun u => z (c.toNNReal * u)) t =
      absorbedExponentialTimeChange γ z (c * t) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlive : ENNReal.ofReal t < exponentialClockLifetime γ
      (fun u => z (c.toNNReal * u)) ↔
      ENNReal.ofReal (c * t) < exponentialClockLifetime γ z := by
    rw [exponentialClockLifetime_scaled hc,
      ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hctop),
      ← ENNReal.ofReal_mul' hc.le, mul_comm t c]
  rw [absorbedExponentialTimeChange, absorbedExponentialTimeChange]
  simp only [hlive]
  split_ifs
  · congr 1
    rw [exponentialClockInverse_scaled hc]
    simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_coe]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.toNNReal_pos.mpr hc).ne', one_mul]
  · rfl

private lemma brownianLevy_eq_driftedPath {s ν : ℝ} {w : C(ℝ≥0, ℝ)}
    (hw : w 0 = 0) (t : ℝ≥0) :
    brownianLevy s ν t w = w ((s ^ 2).toNNReal * t) + ν * (((s ^ 2).toNNReal * t : ℝ≥0) : ℝ) := by
  rw [brownianLevy, hw, sub_zero]
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg s)]
  ring

private lemma brownianLevy_path_eq_driftedPath {s ν : ℝ} {w : C(ℝ≥0, ℝ)}
    (hw : w 0 = 0) :
    (fun t => brownianLevy s ν t w) =
      fun t => w ((s ^ 2).toNNReal * t) + ν * (((s ^ 2).toNNReal * t : ℝ≥0) : ℝ) :=
  funext fun _ => brownianLevy_eq_driftedPath hw _

/-- The lifetime identity holds pathwise when the Brownian path starts at zero. -/
theorem lifetime_brownianLevy_of_start_zero {s ν : ℝ} (hs : 0 < s)
    {w : C(ℝ≥0, ℝ)} (hw : w 0 = 0) :
    lifetime 2 (fun t => brownianLevy s ν t w) =
      lifetime 2 (fun u => w u + ν * u) / ENNReal.ofReal (s ^ 2) := by
  rw [lifetime_eq_exponentialClockLifetime (continuous_brownianLevy s ν w).isCadlag,
    lifetime_eq_exponentialClockLifetime
      (BesselExistence.continuous_driftedPath ν w).isCadlag,
    brownianLevy_path_eq_driftedPath hw]
  exact exponentialClockLifetime_scaled (sq_pos_of_pos hs) 2 (fun u => w u + ν * u)

/-- Almost every Brownian path satisfies the quadratic time-change lifetime identity. -/
theorem lifetime_brownianLevy {s ν : ℝ} (hs : 0 < s) {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) :
    ∀ᵐ w ∂W, lifetime 2 (fun t => brownianLevy s ν t w) =
      lifetime 2 (fun u => w u + ν * u) / ENNReal.ofReal (s ^ 2) := by
  filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
  exact lifetime_brownianLevy_of_start_zero hs hw

/-- The Lamperti transform commutes with the quadratic Brownian time change. -/
theorem lamperti_brownianLevy {s ν : ℝ} (hs : 0 < s) {w : C(ℝ≥0, ℝ)}
    (hw : w 0 = 0) (t : ℝ≥0) :
    lamperti 2 (fun u => brownianLevy s ν u w) t =
      lamperti 2 (fun u => w u + ν * u) ((s ^ 2).toNNReal * t) := by
  rw [lamperti_eq_absorbedExponentialTimeChange (continuous_brownianLevy s ν w).isCadlag,
    lamperti_eq_absorbedExponentialTimeChange
      (BesselExistence.continuous_driftedPath ν w).isCadlag,
    brownianLevy_path_eq_driftedPath hw]
  convert absorbedExponentialTimeChange_scaled (sq_pos_of_pos hs) 2
    (fun u => w u + ν * u) (t : ℝ) using 1
  simp [Real.coe_toNNReal _ (sq_nonneg s)]

private lemma bessel_scaled_time {s : ℝ} (hs : 0 < s) (t : ℝ≥0) :
    t / ((1 / s) ^ 2).toNNReal = (s ^ 2).toNNReal * t := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg (1 / s)),
    Real.coe_toNNReal _ (sq_nonneg s)]
  field_simp

/-- A Brownian realization yields the stopped Bessel law with the expected time-changed path. -/
theorem exists_isStoppedBessel_brownianLevy {s ν : ℝ} (hs : 0 < s) :
    ∃ (W : Measure C(ℝ≥0, ℝ)) (F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ))
      (B : Measure C(ℝ≥0, ℝ)),
      IsProbabilityMeasure W ∧ IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W ∧
      Measurable F ∧ B = W.map F ∧ IsStoppedBessel ν (1 / s) B ∧
      ∀ᵐ w ∂W, ∀ t : ℝ≥0,
        lamperti 2 (fun u => brownianLevy s ν u w) t = s * F w t := by
  obtain ⟨B, W, F, hprob, hW, hm, hB, hF⟩ := exists_isStoppedBessel ν (one_div_pos.mpr hs)
  refine ⟨W, F, B, hprob, hW, hm, hB, ⟨W, F, hprob, hW, hm, hB, hF⟩, ?_⟩
  filter_upwards [hF, hW.eval_zero_ae_eq_zero] with w hFw hw t
  rw [lamperti_brownianLevy hs hw, hFw, bessel_scaled_time hs]
  field_simp

/-- Convergence to a Brownian Lamperti transform transfers to the stopped Bessel realization. -/
theorem tendstoInLaw_lamperti_brownianLevy {s ν : ℝ} {W : Measure C(ℝ≥0, ℝ)}
    {F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)} {B : Measure C(ℝ≥0, ℝ)}
    (hFm : Measurable F) (hB : B = W.map F)
    (hpath : ∀ᵐ w ∂W, ∀ t : ℝ≥0,
      lamperti 2 (fun u => brownianLevy s ν u w) t = s * F w t)
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {Y : ∀ n, Ω n → ℝ≥0 → ℝ}
    (hlim : TendstoInLaw atTop μ Y W (fun w => lamperti 2 fun u => brownianLevy s ν u w)) :
    TendstoInLaw atTop μ Y B (fun w t => s * w t) := by
  have hscaled : TendstoInLaw atTop μ Y W (fun w t => s * F w t) := by
    apply (tendstoInLawJoint_congr_ae (E := Unit)
      (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
      (hpath.mono fun w hw => funext hw) Filter.EventuallyEq.rfl).1
    exact hlim
  have htest := hscaled.2.2.2.2
  refine ⟨hscaled.1, ⟨fun t => (measurable_const.mul (measurable_coordinate t)).aemeasurable,
    measurable_const.aemeasurable⟩, hscaled.2.2.1,
    ae_of_all _ fun w => (continuous_const.mul w.continuous).isCadlag, ?_⟩
  intro G hG hGb hGc
  have hmeas : Measurable (fun w : C(ℝ≥0, ℝ) => G ((fun t => s * w t), ())) :=
    hG.comp ((Measurable.of_eval fun t => measurable_const.mul (measurable_coordinate t)).prodMk
      measurable_const)
  convert htest G hG hGb hGc using 1
  rw [hB, integral_map hFm.aemeasurable hmeas.aestronglyMeasurable]

/-- The Brownian Lévy process drifts to minus infinity exactly for negative linear drift. -/
theorem driftsToBot_brownianLevy_iff {s ν : ℝ} (hs : 0 < s) {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) :
    DriftsToBot (brownianLevy s ν) W ↔ ν < 0 := by
  let _ : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hξ : IsLevy s (ν * s ^ 2) 0 (brownianLevy s ν) W := isLevy_brownianLevy hs hW
  constructor
  · intro hdrift
    by_contra! hν
    have hfin := hξ.lifetime_ne_top_of_driftsToBot isLevyMeasure_zero
      (r := 1) zero_lt_one (by simp) hdrift (γ := 2) zero_lt_two
    have htop : ∀ᵐ w ∂W, lifetime 2 (fun t => brownianLevy s ν t w) = ⊤ := by
      filter_upwards [lifetime_brownianLevy hs hW,
        BesselExistence.ae_nonnegDrift hW hν] with w heq htop
      rw [heq, htop]
      exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    obtain ⟨w, hfin, htop⟩ := (hfin.and htop).exists
    exact hfin htop
  · intro hν
    apply hξ.driftsToBot_of_laplaceExponent_neg isLevyMeasure_zero
      (r := -ν) (neg_pos.mpr hν) (by simp)
    rw [laplaceExponent_zero]
    have hνsq : 0 < ν ^ 2 := sq_pos_of_neg hν
    nlinarith [mul_pos (sq_pos_of_pos hs) hνsq]

end SelfSimilarMarkovChains
