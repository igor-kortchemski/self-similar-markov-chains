/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.Moments
public import SelfSimilarMarkovChains.Proofs.Lemma4_5
public import BGW.Probability.TimeChange.ChainFosterDriftAuxSmooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Helpers for the proof of Lemma 4.9 -/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open BGW.Probability.TimeChange.FosterEstimates

namespace SelfSimilarMarkovChains.Lemma4_9

private theorem log_derivatives (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (α q r : ℝ) :
    let g := fun t : ℝ => α * t + q * h (t / r)
    deriv g = (fun t => α + (q / r) * deriv h (t / r)) ∧
      deriv (deriv g) = fun t => (q / r / r) * deriv (deriv h) (t / r) := by
  dsimp only
  have hh₁ := hh.differentiable (by norm_num)
  have hh₂ := ((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.differentiable (by norm_num)
  have hg : deriv (fun t : ℝ => α * t + q * h (t / r)) =
      fun t => α + (q / r) * deriv h (t / r) := by
    funext t
    have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) t := (hasDerivAt_id t).div_const r
    have ht := ((hh₁ (t / r)).hasDerivAt.comp t hdiv).const_mul q
    have hd := ((hasDerivAt_id t).const_mul α).add ht
    change HasDerivAt (fun y : ℝ => α * y + q * h (y / r))
      (α * 1 + q * (deriv h (t / r) * (1 / r))) t at hd
    rw [hd.deriv]
    ring
  refine ⟨hg, ?_⟩
  rw [hg]
  funext t
  have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) t := (hasDerivAt_id t).div_const r
  have hd := (((hh₂ (t / r)).hasDerivAt.comp t hdiv).const_mul (q / r)).const_add α
  change HasDerivAt (fun y : ℝ => α + (q / r) * deriv h (y / r))
    ((q / r) * (deriv (deriv h) (t / r) * (1 / r))) t at hd
  rw [hd.deriv]
  ring

private theorem tendsto_of_positive_deriv_limit {g : ℝ → ℝ} {α : ℝ}
    (hg : Differentiable ℝ g) (hα : 0 < α) (hd : Tendsto (deriv g) atTop (𝓝 α)) :
    Tendsto g atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hd.eventually (Ioi_mem_nhds (half_lt_self hα)))
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_ge_atTop T,
    eventually_ge_atTop ((B - g T) / (α / 2) + T)] with t ht htB
  have hinc := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv
    hg.continuous.continuousOn hg.differentiableOn
    (fun x hx => (hT x (interior_subset hx)).le) T le_rfl t ht ht
  have hlin := (div_le_iff₀ (half_pos hα)).mp (le_sub_iff_add_le.mpr htB)
  linarith

/-- Supporting lines to an unbounded sublinear function eventually have arbitrarily large
intercepts. -/
theorem supporting_intercept {F : ℝ → ℝ} (hF₀ : 0 ≤ F 0) (hF : Tendsto F atTop atTop)
    (hsub : Tendsto (fun x => F x / x) atTop (𝓝 0)) (B : ℝ) :
    ∀ᶠ x in atTop, ∀ s : ℝ, (∀ y, 0 ≤ y → F y - F x ≤ s * (y - x)) →
      B ≤ F x - s * x := by
  obtain ⟨y, hy, hFy⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hF.eventually_ge_atTop (B + 1))).exists
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hsub.eventually (Iio_mem_nhds (show 0 < 1 / y by positivity))] with x hx hsmall s hs
  have hzero := hs 0 le_rfl
  have hsx : s ≤ F x / x := (le_div_iff₀ hx).mpr (by linarith)
  have hsy := (lt_div_iff₀ (zero_lt_one.trans_le hy)).mp (hsx.trans_lt hsmall)
  linarith [hs y (zero_le_one.trans hy)]

/-- A smooth logarithmic scale admits eventual supporting lines in the power coordinate. -/
theorem original_support {a : ℕ → ℝ} {γ r d : ℝ}
    (ha : IsScale γ a) (hd : 0 < d) (hdr : d < r)
    (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h)
    (hh₁ : Tendsto (deriv h) atTop (𝓝 0)) (hh₂ : Tendsto (deriv (deriv h)) atTop (𝓝 0))
    (haeq : ∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ γ * Real.exp (h (Real.log n))) :
    ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, 0 ≤ s ∧
      (d / r) / 2 * a n ^ (d / γ) ≤ s * (n : ℝ) ^ r ∧
      ∀ k : ℕ, a k ^ (d / γ) - a n ^ (d / γ) ≤
        s * ((k : ℝ) ^ r - (n : ℝ) ^ r) := by
  let α := d / r
  let q := d / γ
  have hr := hd.trans hdr
  have hα : 0 < α := div_pos hd hr
  have hα₁ : α < 1 := (div_lt_one hr).2 hdr
  let g (t : ℝ) := α * t + q * h (t / r)
  have hg : ContDiff ℝ 2 g := (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (hh.comp (contDiff_id.div_const r)))
  obtain ⟨hg₁, hg₂⟩ := log_derivatives h hh α q r
  have hdiv : Tendsto (fun t : ℝ => t / r) atTop atTop := tendsto_id.atTop_div_const hr
  have h₁ : Tendsto (deriv g) atTop (𝓝 α) := by
    change deriv g = _ at hg₁
    rw [hg₁]
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds (x := α)).add ((hh₁.comp hdiv).const_mul (q / r))
  have h₂ : Tendsto (deriv (deriv g)) atTop (𝓝 0) := by
    change deriv (deriv g) = _ at hg₂
    rw [hg₂]
    simpa only [Function.comp_def, mul_zero] using (hh₂.comp hdiv).const_mul (q / r / r)
  obtain ⟨F, hF, _, hFeq, hsupport⟩ := exists_patched_log_scale g hg hα hα₁ h₁ h₂
  have hgD := hg.differentiable (by norm_num)
  have hFt : Tendsto F atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_of_positive_deriv_limit hgD hα h₁).comp Real.tendsto_log_atTop)).congr'
      (hFeq.mono fun _ hx => hx.symm)
  have hdiff : deriv (fun t : ℝ => t - g t) = fun t => 1 - deriv g t := by
    funext t
    exact ((hasDerivAt_id t).sub (hgD t).hasDerivAt).deriv
  have hdiff_t : Tendsto (fun t : ℝ => t - g t) atTop atTop := by
    apply tendsto_of_positive_deriv_limit (differentiable_id.sub hgD) (sub_pos.mpr hα₁)
    change Tendsto (deriv (fun t : ℝ => t - g t)) atTop (𝓝 (1 - α))
    rw [hdiff]
    exact tendsto_const_nhds.sub h₁
  have hsub : Tendsto (fun x => F x / x) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hdiff_t.comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [hFeq, eventually_gt_atTop (0 : ℝ)] with x heq hx
    change Real.exp (-(Real.log x - g (Real.log x))) = F x / x
    rw [heq, neg_sub, Real.exp_sub, Real.exp_log hx]
  let S (n : ℕ) : ℝ := (n : ℝ) ^ r
  have hS (n : ℕ) : 0 ≤ S n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hSt : Tendsto S atTop atTop := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hEq : ∀ᶠ n : ℕ in atTop, F (S n) = a n ^ q := by
    filter_upwards [hSt.eventually hFeq, eventually_ge_atTop 1] with n heq hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [heq, Real.rpow_def_of_pos (ha.pos n hn), haeq n hn,
      Real.log_mul (Real.rpow_pos_of_pos hn' γ).ne' (Real.exp_pos _).ne',
      Real.log_rpow hn' γ, Real.log_exp,
      show Real.log (S n) = r * Real.log n from Real.log_rpow hn' r]
    have hcancel : r * Real.log n / r = Real.log n := by field_simp
    unfold g
    rw [hcancel]
    congr 1
    dsimp [α, q]
    field_simp [hr.ne', ha.index_pos.ne']
  obtain ⟨L, hL⟩ := eventually_atTop.1 hEq
  let B := ∑ k ∈ Finset.range L, |a k ^ q|
  have hB (k : ℕ) (hk : k < L) : a k ^ q ≤ B :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (a j ^ q))
      (Finset.mem_range.mpr hk))
  filter_upwards [hEq, hSt.eventually hsupport,
    hSt.eventually (supporting_intercept (hF 0 le_rfl).le hFt hsub B)] with n hn htan hI
  obtain ⟨s, hs, hslo, hsupp⟩ := htan
  refine ⟨s, hs, hn ▸ hslo, fun k => ?_⟩
  by_cases hk : L ≤ k
  · rw [← hn, ← hL k hk]
    exact hsupp (S k) (hS k)
  · have hbound := (hB k (lt_of_not_ge hk)).trans (hI s hsupp)
    rw [← hn]
    linarith [mul_nonneg hs (hS k)]

private theorem row_drift {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {n : ℕ+}
    {r q α s c : ℝ} (ha : ∀ k : ℕ+, 0 < a k) (hm : HasMoment p n r)
    (hd : powerDrift p a n r ≤ -c) (hc : 0 < c) (hs : 0 ≤ s)
    (hslo : α / 2 * a n ^ q ≤ s * (n : ℝ) ^ r)
    (htan : ∀ k : ℕ+, a k ^ q - a n ^ q ≤ s * ((k : ℝ) ^ r - (n : ℝ) ^ r)) :
    Summable (fun k : ℕ+ => (a k ^ q - a n ^ q) * (p n k).toReal) ∧
      ∑' k : ℕ+, (a k ^ q - a n ^ q) * (p n k).toReal ≤
        -(c * (α / 2)) * a n ^ (q - 1) := by
  let μ := (p n).toMeasure
  let S (k : ℕ+) : ℝ := (k : ℝ) ^ r
  let f (k : ℕ+) : ℝ := a k ^ q
  have hmeas : Measurable (fun k : ℕ+ => (k : ℕ)) := measurable_of_countable _
  have hint := hasMoment_iff_integrable.mp hm
  rw [chainKernel_apply] at hint
  have hS : Integrable S μ :=
    (integrable_map_measure hint.aestronglyMeasurable hmeas.aemeasurable).mp hint
  rw [powerDrift_eq_row hm, chainKernel_apply,
    integral_map hmeas.aemeasurable hint.aestronglyMeasurable] at hd
  have hn : 0 < S n := Real.rpow_pos_of_pos (by positivity) r
  change a n * ((∫ k, S k ∂μ) / S n - 1) ≤ -c at hd
  have hdiv : (∫ k, S k ∂μ) / S n - 1 ≤ -c / a n :=
    (le_div_iff₀ (ha n)).mpr (by rwa [mul_comm])
  have hdr := mul_le_mul_of_nonneg_right hdiv hn.le
  rw [sub_mul, div_mul_cancel₀ _ hn.ne', one_mul, div_mul_eq_mul_div] at hdr
  have hsub : Integrable (fun k => S k - S n) μ := hS.sub (integrable_const _)
  have hline : Integrable (fun k => f n + s * (S k - S n)) μ :=
    (integrable_const _).add (hsub.const_mul s)
  have hf : Integrable f μ := hline.mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha k).le q)]
      have hk := htan k
      change f k - f n ≤ s * (S k - S n) at hk
      linarith)
  have hdiff : Integrable (fun k => f k - f n) μ := hf.sub (integrable_const _)
  constructor
  · have hi := hdiff
    dsimp only [μ] at hi
    rw [← Measure.sum_smul_dirac (p n).toMeasure] at hi
    apply Summable.of_norm
    change Summable (fun k : ℕ+ => ‖(f k - f n) * (p n k).toReal‖)
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      using hi.summable_of_dirac
  · have hI := integral_mono hdiff (hsub.const_mul s) htan
    rw [integral_const_mul] at hI
    change (∫ k, f k - f n ∂μ) ≤ s * ∫ k, S k - (fun _ : ℕ+ => S n) k ∂μ at hI
    rw [integral_sub hS (integrable_const (S n))] at hI
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hI
    have hgain := mul_le_mul_of_nonneg_left hdr hs
    have hbound : α / 2 * a n ^ (q - 1) ≤ s * S n / a n := by
      apply (le_div_iff₀ (ha n)).mpr
      rw [mul_assoc, Real.rpow_sub_one (ha n).ne', div_mul_cancel₀ _ (ha n).ne']
      exact hslo
    have hbnd := mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr hc.le)
    rw [show s * (-c * S n / a n) = -c * (s * S n / a n) by ring] at hgain
    have hsum : (∫ k, f k - f n ∂μ) = ∑' k, (f k - f n) * (p n k).toReal := by
      simpa only [smul_eq_mul, mul_comm] using
        PMF.integral_eq_tsum (p n) (fun k => f k - f n) hdiff
    change ∑' k, (f k - f n) * (p n k).toReal ≤ _
    rw [← hsum]
    linarith only [hI, hgain, hbnd]

/-- The given smooth scale has strictly negative eventual drift at a positive power. -/
theorem lemma4_9_proof {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {ξ : ℝ≥0 → Ω → ℝ} :
    Lemma4_9 p a Pi b σ γ ν ξ := by
  intro ha hPi hA1 hA2 hA3 hν hξ hdecay h hh hlim heq
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨β, hβ, htail⟩ := hA3
  have hexp := lintegral_exp_lt_top ha hPi hA1 htail hβ
  obtain ⟨r, hr, hrβ, hneg⟩ := exists_negative_exponent ν ξ hξ.measurable
    (laplaceExponent σ b Pi) hβ hdecay (by
      intro q hq hqβ t
      obtain ⟨hi, hI⟩ := Lemma4_5.exp_marginal_moment hPi hξ hβ hexp t hq.le hqβ
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => Real.exp_nonneg _), hI])
  let c := -laplaceExponent σ b Pi r / 2
  have hc : 0 < c := half_pos (neg_pos.mpr hneg)
  have hdrift : ∀ᶠ n in atTop, powerDrift p a n r ≤ -c :=
    ((tendsto_order.1 (tendsto_powerDrift ha hPi hA1 hA2 htail hr hrβ)).2 _ (by
      dsimp [c]
      linarith)).mono fun _ hn => hn.le
  have hm := (eventually_hasMoment ha htail hβ).mono
    fun _ hn => hasMoment_mono hn hrβ.le hr.le
  let d := min r γ / 2
  have hmin : 0 < min r γ := lt_min hr ha.index_pos
  have hd : 0 < d := half_pos hmin
  have hdr : d < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hh₁ : Tendsto (deriv h) atTop (𝓝 0) := by
    simpa only [iteratedDeriv_one] using hlim 1 le_rfl
  have hh₂ : Tendsto (deriv (deriv h)) atTop (𝓝 0) := by
    have he : iteratedDeriv 2 h = deriv (deriv h) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← he]
    exact hlim 2 (by omega)
  have hsup := tendsto_PNat_val_atTop_atTop.eventually
    (original_support ha hd hdr h (hh.of_le (by norm_num)) hh₁ hh₂ heq)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hm.and (hdrift.and hsup))
  refine ⟨d / γ, div_pos hd ha.index_pos, M, c * ((d / r) / 2), by positivity, ?_⟩
  intro n hn
  obtain ⟨hmn, hdn, s, hs, hslo, htan⟩ := hM n hn
  exact row_drift (fun k => ha.pos k k.pos) hmn hdn hc hs hslo (fun k => htan k)

end SelfSimilarMarkovChains.Lemma4_9
