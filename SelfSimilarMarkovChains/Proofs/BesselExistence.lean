/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Proofs.BesselExistenceClock
public import SelfSimilarMarkovChains.Proofs.BesselExistenceSampling
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stopped Bessel laws solve the martingale problem

Under the exponential change of variables, the generator of Brownian motion with drift becomes
the Bessel generator multiplied by the clock density (`BesselExistence.generator_exp`). For a
smooth test supported in the positive reals, the Bessel generator is continuous with compact
support (`BesselExistence.continuous_hasCompactSupport_generator`). Combining these with the
martingale problem for drifted Brownian motion and optional sampling, every stopped Bessel law
solves the stopped Bessel martingale problem in its coordinate filtration
(`IsStoppedBessel.solves`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open BGW.Probability.TimeChange
open scoped ENNReal NNReal ContDiff

namespace SelfSimilarMarkovChains

open BesselExistence

/-- Under the exponential change of variables, the drifted Brownian generator is the
Bessel generator multiplied by the clock density. -/
theorem BesselExistence.generator_exp {x : ℝ} (hx : 0 < x) (ν : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : ℝ) :
    driftGenerator ν (fun z => f (x * Real.exp z)) z =
      (x * Real.exp z) ^ 2 * besselGenerator ν f (x * Real.exp z) := by
  let y (a : ℝ) := x * Real.exp a
  have hd (a : ℝ) : HasDerivAt y (y a) a := (Real.hasDerivAt_exp a).const_mul x
  have hf' : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.mp hf).2).differentiable (by simp)
  have he (a : ℝ) : HasDerivAt (fun z => f (y z)) (deriv f (y a) * y a) a :=
    (hf.differentiable (by simp) (y a)).hasDerivAt.comp a (hd a)
  have he' : deriv (fun z => f (y z)) = fun z => deriv f (y z) * y z :=
    funext fun a => (he a).deriv
  have he'' := ((hf' (y z)).hasDerivAt.comp z (hd z)).mul (hd z)
  have hy : 0 < y z := mul_pos hx (Real.exp_pos _)
  change deriv (deriv (fun z => f (y z))) z / 2 + ν * deriv (fun z => f (y z)) z =
    y z ^ 2 * besselGenerator ν f (y z)
  rw [he', besselGenerator, ite_eq_left hy]
  have hder : deriv (fun z => deriv f (y z) * y z) z =
      deriv (deriv f) (y z) * y z * y z + deriv f (y z) * y z := he''.deriv
  rw [hder]
  field_simp
  ring

/-- The extension of the Bessel generator by zero is continuous and compactly supported
for a smooth test supported on a compact subset of positive reals. -/
theorem BesselExistence.continuous_hasCompactSupport_generator (ν : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    Continuous (besselGenerator ν f) ∧ HasCompactSupport (besselGenerator ν f) := by
  have hz {u : ℝ} (hu : u ∉ tsupport f) : besselGenerator ν f u = 0 := by
    have h₁ := deriv_of_notMem_tsupport (𝕜 := ℝ) (f := deriv f)
      (fun h => hu ((tsupport_deriv_subset (f := f)) h))
    have h₂ := deriv_of_notMem_tsupport (𝕜 := ℝ) (f := f) hu
    simp [besselGenerator, h₁, h₂]
  refine ⟨continuous_iff_continuousAt.mpr fun y => ?_,
    hc.mono' (fun u hu => by by_contra hn; exact hu (hz hn))⟩
  by_cases hy : y ∈ tsupport f
  · have hp : 0 < y := hs hy
    have hder : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hdder : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hder).2
    apply ContinuousAt.congr
      ((hdder.continuous.div_const 2).continuousAt.add
        ((continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
          (show 2 * y ≠ 0 by positivity)).mul hder.continuous.continuousAt))
    filter_upwards [Ioi_mem_nhds hp] with u hu
    exact (ite_eq_left hu).symm
  · have hn : ∀ᶠ u in 𝓝 y, u ∉ tsupport f :=
      (isClosed_tsupport f).isOpen_compl.mem_nhds hy
    exact continuousAt_const.congr (hn.mono fun u hu => (hz hu).symm)

private noncomputable def besselClock (ν x : ℝ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) : ℝ≥0 :=
  ⟨x ^ 2 * exponentialClock 2 (fun r => w r + ν * (r : ℝ)) u,
    mul_nonneg (sq_nonneg _) (exponentialClock_nonneg _ _ _)⟩

private noncomputable def besselInverse (ν x : ℝ) (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  exponentialClockInverse 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2)

private noncomputable def cappedBesselInverse (ν x : ℝ) (N t : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ≥0 :=
  boundedExponentialClockInverse 2 (fun r => w r + ν * (r : ℝ)) N ((t : ℝ) / x ^ 2)

private lemma besselClock_cappedBesselInverse (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (w : C(ℝ≥0, ℝ)) (N t : ℝ≥0) :
    besselClock ν x w (cappedBesselInverse ν x N t w) = min t (besselClock ν x w N) := by
  apply NNReal.coe_injective
  change x ^ 2 * exponentialClock 2 (fun r => w r + ν * (r : ℝ))
    (cappedBesselInverse ν x N t w) = min (t : ℝ) (x ^ 2 * _)
  rw [cappedBesselInverse, exponentialClock_boundedExponentialClockInverse
    (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)) _
      (by positivity), mul_min_of_nonneg _ _ (sq_nonneg _), mul_comm (x ^ 2),
    div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')]

private lemma besselInverse_isStoppingTime (ν x : ℝ) (t : ℝ≥0) :
    IsStoppingTime coordFiltration (fun w => (besselInverse ν x t w : WithTop ℝ≥0)) := by
  have ha : StronglyAdapted coordFiltration (fun u (w : C(ℝ≥0, ℝ)) =>
      Real.exp (2 * (w u + ν * (u : ℝ)))) := by
    intro u
    exact Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul ((adapted_coord u).add stronglyMeasurable_const))
  have hp := ha.isStronglyProgressive_of_continuous fun w =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_driftedPath ν w))
  intro u
  have heq : {w | (besselInverse ν x t w : WithTop ℝ≥0) ≤ u} =
      {w | (t : ℝ) / x ^ 2 ≤ exponentialClock 2 (fun r => w r + ν * (r : ℝ)) u} := by
    ext w
    exact exponentialClockInverse_le_coe_iff
      (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)) _ _
  change MeasurableSet[coordFiltration u] {w | (besselInverse ν x t w : WithTop ℝ≥0) ≤ u}
  rw [heq]
  have h := (adapted_timeIntegral hp u).measurable
  simp only [intervalIntegral.integral_of_le u.coe_nonneg] at h
  exact measurableSet_le measurable_const h

private lemma coe_cappedBesselInverse (ν x : ℝ) (N t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    (cappedBesselInverse ν x N t w : ℝ≥0∞) = min (besselInverse ν x t w) N :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

private lemma cappedBesselInverse_isStoppingTime (ν x : ℝ) (N t : ℝ≥0) :
    IsStoppingTime coordFiltration
      (fun w => (cappedBesselInverse ν x N t w : WithTop ℝ≥0)) := by
  have h := (besselInverse_isStoppingTime ν x t).min_const N
  convert h using 1
  funext w
  exact coe_cappedBesselInverse ν x N t w

private lemma clockBelowLifetime (ν : ℝ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    ENNReal.ofReal (exponentialClock 2 (fun r => w r + ν * (r : ℝ)) u) <
      exponentialClockLifetime 2 (fun r => w r + ν * (r : ℝ)) := by
  let z (r : ℝ≥0) := w r + ν * (r : ℝ)
  have hz := exponentialClockLocallyIntegrable_of_continuous (γ := 2)
    (continuous_driftedPath ν w)
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exponentialClock_nonneg 2 z u)).2
    (strictMono_exponentialClock hz (lt_add_of_pos_right _ one_pos))).trans_le ?_
  exact le_iSup (fun v => ENNReal.ofReal (exponentialClock 2 z v)) (u + 1)

private lemma path_at_besselClock (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (w v : C(ℝ≥0, ℝ)) (hv : ∀ t : ℝ≥0, v t = x *
      absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2))
    (u : ℝ≥0) :
    v (besselClock ν x w u) = x * Real.exp (w u + ν * (u : ℝ)) := by
  rw [hv]
  change x * absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ))
    (x ^ 2 * exponentialClock 2 (fun r => w r + ν * (r : ℝ)) u / x ^ 2) = _
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hx.ne'),
    absorbedExponentialTimeChange_eq_exp (clockBelowLifetime ν w u),
    exponentialClockInverse_clock
      (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)),
    ENNReal.toNNReal_coe]

private lemma compactSupport_exp {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    HasCompactSupport (fun z => f (x * Real.exp z)) := by
  let l (y : ℝ) := Real.log (y / x)
  have hl : ContinuousOn l (tsupport f) := by
    intro y hy
    have ht : ContinuousAt (fun v : ℝ => v / x) y :=
      (continuous_id.div_const x).continuousAt
    have hlog : ContinuousAt Real.log (y / x) :=
      Real.continuousAt_log (div_pos (hs hy) hx).ne'
    have hl' : ContinuousAt l y := ContinuousAt.comp (f := fun v : ℝ => v / x) (x := y) hlog ht
    exact hl'.continuousWithinAt
  refine HasCompactSupport.intro (hc.image_of_continuousOn hl) fun z h => ?_
  by_contra hn
  have hmem : x * Real.exp z ∈ tsupport f := subset_tsupport f hn
  apply h
  refine ⟨x * Real.exp z, hmem, ?_⟩
  dsimp only [l]
  rw [mul_div_cancel_left₀ _ hx.ne', Real.log_exp]

private lemma bessel_compensator_subst (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (w v : C(ℝ≥0, ℝ)) (hv : ∀ t : ℝ≥0, v t = x *
      absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hG : Continuous (besselGenerator ν f))
    (u : ℝ≥0) :
    (∫ r in (0 : ℝ)..(u : ℝ), BesselExistence.driftGenerator ν (fun z => f (x * Real.exp z))
      (w r.toNNReal + ν * (r.toNNReal : ℝ))) =
      ∫ s in (0 : ℝ)..(besselClock ν x w u : ℝ), besselGenerator ν f (v s.toNNReal) := by
  let z (r : ℝ) := w r.toNNReal + ν * (r.toNNReal : ℝ)
  let A (r : ℝ) := x ^ 2 * ∫ b in (0 : ℝ)..r, Real.exp (2 * z b)
  let L (s : ℝ) := besselGenerator ν f (v s.toNNReal)
  have hD : Continuous (fun r => Real.exp (2 * z r)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_driftedPath ν w).comp continuous_real_toNNReal))
  have hder (r : ℝ) : HasDerivAt A (x ^ 2 * Real.exp (2 * z r)) r :=
    (intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable _ _)
      hD.aestronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt).const_mul _
  have hA (r : ℝ≥0) : A r = (besselClock ν x w r : ℝ) := by
    unfold A
    rw [intervalIntegral.integral_of_le r.coe_nonneg]
    rfl
  have hz : A 0 = 0 := by simp [A]
  have hcL : Continuous L := hG.comp (v.continuous.comp continuous_real_toNNReal)
  conv_rhs => rw [← hA u, ← hz]
  rw [← intervalIntegral.integral_comp_mul_deriv (fun r _ => hder r)
    (continuous_const.mul hD).continuousOn hcL]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le u.coe_nonneg]
  intro r hr
  have hAr : A r = (besselClock ν x w r.toNNReal : ℝ) := by
    rw [← hA r.toNNReal, Real.coe_toNNReal _ hr.1]
  change driftGenerator ν (fun z => f (x * Real.exp z)) (z r) = L (A r) * _
  rw [BesselExistence.generator_exp hx ν hf, show L (A r) =
    besselGenerator ν f (x * Real.exp (z r)) by
      change besselGenerator ν f (v (A r).toNNReal) = _
      rw [hAr, Real.toNNReal_coe, path_at_besselClock ν hx w v hv]]
  have hex : Real.exp (2 * z r) = Real.exp (z r) * Real.exp (z r) := by
    rw [two_mul, Real.exp_add]
  rw [hex]
  ring

private noncomputable def besselTest (ν : ℝ) (f : ℝ → ℝ) (t : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ :=
  f (w t) - f (w 0) - ∫ u in (0 : ℝ)..(t : ℝ), besselGenerator ν f (w u.toNNReal)

private lemma continuous_besselTest {ν : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hG : Continuous (besselGenerator ν f)) :
    Continuous (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => besselTest ν f p.2 p.1) := by
  have hc : Continuous (fun p : (C(ℝ≥0, ℝ) × ℝ≥0) × ℝ =>
      besselGenerator ν f (p.1.1 p.2.toNNReal)) := hG.comp (by fun_prop)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0)
    (f := fun (p : C(ℝ≥0, ℝ) × ℝ≥0) (u : ℝ) =>
      besselGenerator ν f (p.1 u.toNNReal)) hc
    (continuous_subtype_val.comp (continuous_snd : Continuous
      (Prod.snd : C(ℝ≥0, ℝ) × ℝ≥0 → ℝ≥0)))
  exact ((hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))).sub hi

private lemma norm_besselTest_le {ν : ℝ} {f : ℝ → ℝ} {B C : ℝ}
    (hB : ∀ a, ‖f a‖ ≤ B) (hC : ∀ a, ‖besselGenerator ν f a‖ ≤ C)
    (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ‖besselTest ν f t w‖ ≤ B + B + C * (t : ℝ) := by
  unfold besselTest
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) ?_
  simpa only [sub_zero, abs_of_nonneg t.coe_nonneg] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (fun _ _ => hC _))

private lemma besselTest_constant_after {ν : ℝ} {f : ℝ → ℝ}
    (hG : Continuous (besselGenerator ν f)) {s t : ℝ≥0} (hst : s ≤ t)
    {w : C(ℝ≥0, ℝ)} (hw : ∀ r ≥ s, w r = 0) :
    besselTest ν f t w = besselTest ν f s w := by
  have hci : Continuous (fun u : ℝ => besselGenerator ν f (w u.toNNReal)) :=
    hG.comp (w.continuous.comp continuous_real_toNNReal)
  have hz : (∫ u in (s : ℝ)..(t : ℝ), besselGenerator ν f (w u.toNNReal)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (NNReal.coe_le_coe.mpr hst)]
    intro r hr
    change besselGenerator ν f (w r.toNNReal) = 0
    rw [hw _ (NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)]; exact hr.1))]
    simp [besselGenerator]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hci.intervalIntegrable 0 (s : ℝ)) (hci.intervalIntegrable (s : ℝ) (t : ℝ))
  rw [hz, add_zero] at hadd
  simp only [besselTest, hw t hst, hw s le_rfl, hadd]

private lemma besselInverse_le_iff (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (w : C(ℝ≥0, ℝ)) (s N : ℝ≥0) :
    besselInverse ν x s w ≤ (N : ℝ≥0∞) ↔ s ≤ besselClock ν x w N := by
  rw [besselInverse, exponentialClockInverse_le_coe_iff
    (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)),
    div_le_iff₀ (show 0 < x ^ 2 by positivity), ← NNReal.coe_le_coe]
  change ((s : ℝ) ≤ _ * x ^ 2) ↔ (s : ℝ) ≤ x ^ 2 * _
  rw [mul_comm (x ^ 2)]

private lemma monotone_besselClock (ν x : ℝ) (w : C(ℝ≥0, ℝ)) :
    Monotone (besselClock ν x w) := by
  intro a b hab
  exact NNReal.coe_le_coe.mp (mul_le_mul_of_nonneg_left
    (monotone_exponentialClock
      (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)) hab)
    (sq_nonneg _))

private lemma path_zero_of_lifetime_le (ν : ℝ) {x : ℝ} (w v : C(ℝ≥0, ℝ))
    (hv : ∀ t : ℝ≥0, v t = x *
      absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2))
    {s : ℝ≥0} (hs : exponentialClockLifetime 2 (fun r => w r + ν * (r : ℝ)) ≤
      ENNReal.ofReal ((s : ℝ) / x ^ 2)) {r : ℝ≥0} (hr : s ≤ r) : v r = 0 := by
  rw [hv, absorbedExponentialTimeChange_eq_zero (hs.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hr) (sq_nonneg x)))), mul_zero]

private lemma tendsto_cappedBesselTest (ν : ℝ) {x : ℝ} (hx : 0 < x) (w v : C(ℝ≥0, ℝ))
    (hv : ∀ t : ℝ≥0, v t = x *
      absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2))
    {f : ℝ → ℝ} (hf : Continuous f) (hG : Continuous (besselGenerator ν f)) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => besselTest ν f (min t (besselClock ν x w n)) v) atTop
      (𝓝 (besselTest ν f t v)) := by
  let q (n : ℕ) := min t (besselClock ν x w n)
  have hq : Monotone q := fun n m hnm => min_le_min_left t
    (monotone_besselClock ν x w (by exact_mod_cast hnm))
  have hb : BddAbove (range q) := ⟨t, fun _ ⟨_, hn⟩ => hn ▸ min_le_left _ _⟩
  let b := ⨆ n, q n
  have hbt : b ≤ t := ciSup_le fun n => min_le_left _ _
  have hbq (n : ℕ) : q n ≤ b := le_ciSup hb n
  have hc : Continuous (fun r => besselTest ν f r v) :=
    (continuous_besselTest hf hG).comp (continuous_const.prodMk continuous_id)
  have hlim := (hc.tendsto b).comp (tendsto_atTop_ciSup hq hb)
  by_cases he : b = t
  · simpa only [he, q, Function.comp_def] using hlim
  have hlt : b < t := hbt.lt_of_ne he
  have hbclock (u : ℝ≥0) : besselClock ν x w u ≤ b := by
    obtain ⟨n, hn⟩ := exists_nat_ge u
    apply (monotone_besselClock ν x w hn).trans
    have help := hbq n
    exact (min_le_iff.mp help).resolve_left hlt.not_ge
  have hblife : exponentialClockLifetime 2 (fun r => w r + ν * (r : ℝ)) ≤
      ENNReal.ofReal ((b : ℝ) / x ^ 2) := by
    apply iSup_le
    intro u
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (show 0 < x ^ 2 by positivity)).2
    rw [mul_comm]
    exact NNReal.coe_le_coe.mpr (hbclock u)
  have hconst := besselTest_constant_after hG hbt (fun _ => path_zero_of_lifetime_le ν w v hv
    hblife)
  exact hconst ▸ hlim

private lemma measurable_besselClock (ν x : ℝ) (N : ℝ≥0) :
    Measurable (fun w => besselClock ν x w N) :=
  (measurable_const.mul (measurable_exponentialClock_apply (γ := 2)
    (measurable_driftedPath ν) N)).subtype_mk

private lemma stopped_besselTest (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (w v : C(ℝ≥0, ℝ)) (hv : ∀ t : ℝ≥0, v t = x *
      absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hG : Continuous (besselGenerator ν f)) (N t : ℝ≥0) :
    let g (z : ℝ) := f (x * Real.exp z)
    let u := cappedBesselInverse ν x N t w
    g (w u + ν * (u : ℝ)) - g (w 0) -
        (∫ r in (0 : ℝ)..(u : ℝ), driftGenerator ν g (w r.toNNReal + ν * (r.toNNReal : ℝ))) =
      besselTest ν f (min t (besselClock ν x w N)) v := by
  dsimp only
  rw [← besselClock_cappedBesselInverse ν hx w N t, besselTest,
    path_at_besselClock ν hx w v hv, bessel_compensator_subst ν hx w v hv hf hG]
  have h0 := path_at_besselClock ν hx w v hv 0
  have hclock0 : besselClock ν x w 0 = 0 := by
    apply NNReal.coe_injective
    change x ^ 2 * exponentialClock 2 (fun r => w r + ν * (r : ℝ)) 0 = 0
    rw [exponentialClock_zero, mul_zero]
  rw [hclock0, NNReal.coe_zero, mul_zero, add_zero] at h0
  rw [h0]

private lemma measurable_cappedBesselPast (ν x : ℝ) (N s : ℝ≥0) :
    Measurable[(cappedBesselInverse_isStoppingTime ν x N s).measurableSpace]
      (fun (w : C(ℝ≥0, ℝ)) (r : Iic s) => x * Real.exp
        (w (cappedBesselInverse ν x N r w) + ν * (cappedBesselInverse ν x N r w : ℝ))) := by
  let : MeasurableSpace C(ℝ≥0, ℝ) :=
    (cappedBesselInverse_isStoppingTime ν x N s).measurableSpace
  apply Measurable.of_eval
  intro r
  let Z (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t + ν * (t : ℝ)
  have hz : StronglyAdapted coordFiltration Z := fun t =>
    (adapted_coord t).add stronglyMeasurable_const
  have hp := hz.isStronglyProgressive_of_continuous (continuous_driftedPath ν)
  have hStop := cappedBesselInverse_isStoppingTime ν x N r
  have hlo : (fun w => (cappedBesselInverse ν x N r w : WithTop ℝ≥0)) ≤
      (fun w => (cappedBesselInverse ν x N s w : WithTop ℝ≥0)) := fun w =>
    WithTop.coe_le_coe.mpr (monotone_boundedExponentialClockInverse _ _ _
      (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr r.prop) (sq_nonneg _)))
  have hval : stoppedValue Z (fun w => (cappedBesselInverse ν x N r w : WithTop ℝ≥0)) =
      fun w => Z (cappedBesselInverse ν x N r w) w := by
    funext w
    change Z ((cappedBesselInverse ν x N r w : WithTop ℝ≥0).untopA) w = _
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hm := (measurable_stoppedValue hp hStop).le
    (hStop.measurableSpace_mono (cappedBesselInverse_isStoppingTime ν x N s) hlo)
  rw [hval] at hm
  exact measurable_const.mul (Real.measurable_exp.comp hm)

/-- Every stopped Bessel law solves the martingale problem in its raw coordinate filtration. -/
theorem IsStoppedBessel.solves {ν x : ℝ} (hx : 0 < x) {P : Measure C(ℝ≥0, ℝ)}
    (h : IsStoppedBessel ν x P) : SolvesBesselMartingaleProblem ν x P := by
  obtain ⟨hP, hstart, hpos, habs⟩ := BesselExistence.path_properties hx h
  refine ⟨hP, hstart, hpos, habs, ?_⟩
  intro f hf hc hsupp
  obtain ⟨W, F, hWprob, hW, hF, rfl, hFe⟩ := h
  have hFV : ∀ᵐ w ∂W, ∀ t : ℝ≥0, F w t = x *
      absorbedExponentialTimeChange 2 (fun r => w r + ν * (r : ℝ)) ((t : ℝ) / x ^ 2) := by
    filter_upwards [hFe] with w hw t
    rw [hw t, lamperti_eq_absorbed
      (exponentialClockLocallyIntegrable_of_continuous (continuous_driftedPath ν w)),
      NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg _)]
  let L := besselGenerator ν f
  let T := besselTest ν f
  change Martingale T coordFiltration (W.map F)
  obtain ⟨hLc, hLs⟩ := BesselExistence.continuous_hasCompactSupport_generator ν hf hc hsupp
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C, hC⟩ := hLs.exists_bound_of_continuous hLc
  have hC0 := (norm_nonneg _).trans (hC 0)
  have hta : StronglyAdapted coordFiltration T := by
    have hLa : StronglyAdapted coordFiltration (fun t w => L (w t)) :=
      fun t => hLc.comp_stronglyMeasurable (adapted_coord t)
    have hLp := hLa.isStronglyProgressive_of_continuous fun w => hLc.comp w.continuous
    intro t
    have ha := hf.continuous.comp_stronglyMeasurable (adapted_coord t)
    have hb := hf.continuous.comp_stronglyMeasurable
      (measurable_coord_before (show 0 ≤ t from zero_le)).stronglyMeasurable
    exact (ha.sub hb).sub (adapted_timeIntegral hLp t)
  have hTc := continuous_besselTest hf.continuous hLc
  have htm (t : ℝ≥0) : Measurable (T t) := (hTc.comp
    (continuous_id.prodMk continuous_const)).measurable
  have hti (t : ℝ≥0) : Integrable (T t) (W.map F) :=
    Integrable.of_bound (htm t).aestronglyMeasurable (B + B + C * (t : ℝ))
      (ae_of_all _ (norm_besselTest_le hB hC t))
  apply isMartingale_of_setIntegral hta hti
  intro s t hst A hA
  have hmA : MeasurableSet A := coordFiltration.le s A hA
  let past (v : C(ℝ≥0, ℝ)) (r : Iic s) := v r
  have hpast : coordFiltration s = MeasurableSpace.comap past inferInstance :=
    Filtration.natural_eq_comap _ (fun t => (measurable_coordinate t).stronglyMeasurable) s
  rw [hpast] at hA
  obtain ⟨S, hS, hPre⟩ := hA
  let g (z : ℝ) := f (x * Real.exp z)
  have hExp : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.mul hExp)
  have hgc : HasCompactSupport g := compactSupport_exp hx hc hsupp
  let Z (r : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w r + ν * (r : ℝ)
  let G := driftGenerator ν g
  let M (r : ℝ≥0) (w : C(ℝ≥0, ℝ)) := g (Z r w) - g (w 0) -
    ∫ u in (0 : ℝ)..(r : ℝ), G (Z u.toNNReal w)
  have hM : Martingale M coordFiltration W := BesselExistence.driftedBrownian_martingale hW ν hg hgc
  have hGcont := BesselExistence.continuous_driftGenerator ν hg
  have hGcomp := BesselExistence.hasCompactSupport_driftGenerator ν hgc
  obtain ⟨D, hD⟩ := hGcomp.exists_bound_of_continuous hGcont
  have hD0 := (norm_nonneg _).trans (hD 0)
  have hMcont (w : C(ℝ≥0, ℝ)) : Continuous (fun r => M r w) := by
    have hcont := hGcont.comp ((continuous_driftedPath ν w).comp continuous_real_toNNReal)
    exact (((hg.continuous.comp (continuous_driftedPath ν w)).sub continuous_const).sub
      ((intervalIntegral.continuous_primitive
        (fun a b => hcont.intervalIntegrable a b) 0).comp continuous_subtype_val))
  have hMbound (N : ℝ≥0) (r : ℝ≥0) (hr : r ≤ N) (w : C(ℝ≥0, ℝ)) :
      ‖M r w‖ ≤ B + B + D * (N : ℝ) := by
    refine (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := D) (fun u _ => hD (Z u.toNNReal w))).trans ?_
    simpa only [sub_zero, abs_of_nonneg r.coe_nonneg] using
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) hD0
  let E (N : ℝ≥0) := {w | besselInverse ν x s w ≤ (N : ℝ≥0∞)}
  let Q (N : ℝ≥0) (w : C(ℝ≥0, ℝ)) (r : Iic s) :=
    x * Real.exp (Z (cappedBesselInverse ν x N r w) w)
  let J (N : ℝ≥0) := Q N ⁻¹' S ∩ E N
  let V (N : ℝ≥0) (w : C(ℝ≥0, ℝ)) := T (min t (besselClock ν x w N)) (F w) -
    T (min s (besselClock ν x w N)) (F w)
  have hJ (N : ℝ≥0) :
      MeasurableSet[(cappedBesselInverse_isStoppingTime ν x N s).measurableSpace] (J N) := by
    apply ((measurable_cappedBesselPast ν x N s) hS).inter
    have hτ := besselInverse_isStoppingTime ν x s
    rw [IsStoppingTime.measurableSet]
    refine ⟨(le_iSup (fun t => coordFiltration t) N) _ (hτ N), fun i => ?_⟩
    by_cases hi : N ≤ i
    · have hset : E N ∩ {w | (cappedBesselInverse ν x N s w : WithTop ℝ≥0) ≤ i} =
          E N := by
        ext w
        simp only [mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
        exact ⟨And.left, fun he => ⟨he, (boundedExponentialClockInverse_le _ _ _ _).trans hi⟩⟩
      rw [hset]
      exact coordFiltration.mono hi _ (hτ N)
    · have hset : E N ∩ {w | (cappedBesselInverse ν x N s w : WithTop ℝ≥0) ≤ i} =
          {w | (besselInverse ν x s w : WithTop ℝ≥0) ≤ i} := by
        ext w
        change besselInverse ν x s w ≤ (N : ℝ≥0∞) ∧
          (cappedBesselInverse ν x N s w : ℝ≥0∞) ≤ i ↔ besselInverse ν x s w ≤ (i : ℝ≥0∞)
        rw [coe_cappedBesselInverse, min_le_iff]
        simp only [ENNReal.coe_le_coe, hi, or_false]
        exact ⟨And.right, fun h => ⟨h.trans (ENNReal.coe_le_coe.mpr (le_of_not_ge hi)), h⟩⟩
      rw [hset]
      exact hτ i
  have hJm (N : ℝ≥0) : MeasurableSet (J N) :=
    (cappedBesselInverse_isStoppingTime ν x N s).measurableSpace_le _ (hJ N)
  have hVm (N : ℝ≥0) : Measurable (V N) := by
    exact (hTc.measurable.comp
      (hF.prodMk (measurable_const.min (measurable_besselClock ν x N)))).sub
        (hTc.measurable.comp
          (hF.prodMk (measurable_const.min (measurable_besselClock ν x N))))
  have hzN (N : ℝ≥0) : ∫ w, (J N).indicator (V N) w ∂W = 0 := by
    have hcap (r : ℝ≥0) :
        (fun w => M (cappedBesselInverse ν x N r w) w) =ᵐ[W]
          fun w => T (min r (besselClock ν x w N)) (F w) :=
      hFV.mono fun w hw => stopped_besselTest ν hx w (F w) hw hf hLc N r
    have hsample := BesselExistence.setIntegral_at_stoppingTimes hM hMcont (hMbound N)
      (cappedBesselInverse_isStoppingTime ν x N s) (cappedBesselInverse_isStoppingTime ν x N t)
      (fun w => monotone_boundedExponentialClockInverse _ _ _
        (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst) (sq_nonneg _)))
      (fun w => boundedExponentialClockInverse_le _ _ _ _) (hJ N)
    rw [setIntegral_congr_ae (hJm N) ((hcap t).mono fun _ h _ => h),
      setIntegral_congr_ae (hJm N) ((hcap s).mono fun _ h _ => h)] at hsample
    have hi (r : ℝ≥0) : Integrable (fun w => T (min r (besselClock ν x w N)) (F w)) W :=
      Integrable.of_bound (hTc.measurable.comp
        (hF.prodMk (measurable_const.min (measurable_besselClock ν x N)))).aestronglyMeasurable
        (B + B + C * (r : ℝ)) (ae_of_all _ fun w =>
          (norm_besselTest_le hB hC _ _).trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) hC0) _))
    rw [integral_indicator (hJm N)]
    change (∫ w in J N, T (min t (besselClock ν x w N)) (F w) -
      T (min s (besselClock ν x w N)) (F w) ∂W) = 0
    rw [integral_sub (hi t).integrableOn (hi s).integrableOn, hsample, sub_self]
  let Vlimit (w : C(ℝ≥0, ℝ)) := T t (F w) - T s (F w)
  have hlim : ∀ᵐ w ∂W, Tendsto (fun n : ℕ => (J n).indicator (V n) w) atTop
      (𝓝 ((F ⁻¹' A).indicator Vlimit w)) := by
    filter_upwards [hFV] with w hw
    by_cases hLive : ENNReal.ofReal ((s : ℝ) / x ^ 2) <
        exponentialClockLifetime 2 (fun r => w r + ν * (r : ℝ))
    · have hfin : besselInverse ν x s w ≠ ⊤ := exponentialClockInverse_ne_top hLive
      obtain ⟨n, hn⟩ := exists_nat_ge (besselInverse ν x s w).toNNReal
      have heN : ∀ᶠ n : ℕ in atTop, w ∈ E (n : ℝ≥0) := by
        filter_upwards [eventually_ge_atTop n] with k hk
        have hnk := hn.trans (show (n : ℝ≥0) ≤ (k : ℝ≥0) by exact_mod_cast hk)
        exact (ENNReal.coe_toNNReal hfin).symm.le.trans (ENNReal.coe_le_coe.mpr hnk)
      have hpN (N : ℝ≥0) (he : w ∈ E N) : Q N w = past (F w) := by
        have hc := (besselInverse_le_iff ν hx w s N).1 he
        funext r
        simp only [Q, past, Z]
        rw [← path_at_besselClock ν hx w (F w) hw,
          besselClock_cappedBesselInverse ν hx w N r]
        exact congrArg (F w) (min_eq_left (r.prop.trans hc))
      have hV := (tendsto_cappedBesselTest ν hx w (F w) hw hf.continuous hLc t).sub
        (tendsto_cappedBesselTest ν hx w (F w) hw hf.continuous hLc s)
      by_cases hwA : F w ∈ A
      · rw [indicator_of_mem (show w ∈ F ⁻¹' A from hwA)]
        apply hV.congr'
        filter_upwards [heN] with n he
        have hpS : F w ∈ past ⁻¹' S := hPre.symm ▸ hwA
        have hmem : w ∈ J n :=
          ⟨by change Q n w ∈ S; rw [hpN n he]; exact hpS, he⟩
        change V n w = _
        exact (indicator_of_mem hmem _).symm
      · rw [indicator_of_notMem (show w ∉ F ⁻¹' A from hwA)]
        apply tendsto_const_nhds.congr'
        filter_upwards [heN] with n he
        apply Eq.symm
        apply indicator_of_notMem
        intro hmem
        apply hwA
        rw [← hPre]
        change past (F w) ∈ S
        rw [← hpN n he]
        exact hmem.1
    · have hV0 : Vlimit w = 0 := sub_eq_zero.mpr (besselTest_constant_after hLc hst
        fun _ => path_zero_of_lifetime_le ν w (F w) hw (le_of_not_gt hLive))
      have hlim0 : (F ⁻¹' A).indicator Vlimit w = 0 := by
        by_cases ha : w ∈ F ⁻¹' A
        · rw [indicator_of_mem ha, hV0]
        · exact indicator_of_notMem ha _
      rw [hlim0]
      apply tendsto_const_nhds.congr
      intro n
      apply Eq.symm
      apply indicator_of_notMem
      intro hmem
      have he := (besselInverse_le_iff ν hx w s n).1 hmem.2
      have hle : (s : ℝ) / x ^ 2 ≤ exponentialClock 2 (fun r => w r + ν * (r : ℝ)) (n : ℝ≥0) :=
        (div_le_iff₀ (show 0 < x ^ 2 by positivity)).mpr (by
          rw [mul_comm]; exact NNReal.coe_le_coe.mpr he)
      exact hLive ((ENNReal.ofReal_le_ofReal hle).trans_lt (clockBelowLifetime ν w n))
  have hb (N : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ‖V N w‖ ≤
      (B + B + C * (t : ℝ)) + (B + B + C * (s : ℝ)) := by
    apply (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    all_goals exact (norm_besselTest_le hB hC _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) hC0) _)
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := W) (F := fun n : ℕ => (J n).indicator (V n)) (fun _ =>
      (B + B + C * (t : ℝ)) + (B + B + C * (s : ℝ)))
    (fun n => ((hVm n).indicator (hJm n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun w => by
      by_cases hw : w ∈ J n
      · rw [indicator_of_mem hw]; exact hb n w
      · rw [indicator_of_notMem hw, norm_zero]; exact (norm_nonneg _).trans (hb n w)) hlim
  have hzero : (∫ w, (F ⁻¹' A).indicator Vlimit w ∂W) = 0 :=
    tendsto_nhds_unique (hdom.congr fun (n : ℕ) => hzN n) tendsto_const_nhds
  have hvm : AEStronglyMeasurable (fun w => T t w - T s w) (W.map F) :=
    ((htm t).sub (htm s)).aestronglyMeasurable
  apply sub_eq_zero.mp
  rw [← integral_sub (hti t).integrableOn (hti s).integrableOn,
    setIntegral_map hmA hvm hF.aemeasurable,
    ← integral_indicator (hF hmA)]
  exact hzero

end SelfSimilarMarkovChains
