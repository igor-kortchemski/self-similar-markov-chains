/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Applications.CoagulationRows
public import SelfSimilarMarkovChains.Applications.PowerEmbedding
public import SelfSimilarMarkovChains.Applications.EmbeddedCharacteristicsRows
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lévy characteristics of the power-embedded fragmentation-coagulation chain

We define the logarithmic jump measure of the coagulations (`coagulationPi`), its normalization
and drift, and their images under the power embedding of exponent `d`
(`embeddedCoagulationPi`, `embeddedCoagulationDrift`). We show that the embedded characteristics
define a Lévy measure (`isLevy_embedded`, `isLevyMeasure`), compute the characteristic and Laplace
exponents (`charExponent_embedded`, `laplaceExponent_embedded`, `laplaceExponent_coagulation`),
and establish assumptions A1 and A2 for the embedded chain (`a1`, `a2`), together with
accessibility of state one (`accessible_one`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- The unnormalized logarithmic jump measure of the coagulations. -/
@[expose] noncomputable def coagulationPi (Lam : Measure ℝ) : Measure ℝ :=
  (Lam.withDensity fun x => ENNReal.ofReal (x ^ 2)⁻¹).map fun x => Real.log (1 - x)

/-- The logarithmic jump measure divided by the total fragmentation rate. -/
@[expose] noncomputable def coagulationPiNormalized (Lam : Measure ℝ) (m : Measure ℕ+) :
    Measure ℝ :=
  (m univ)⁻¹ • coagulationPi Lam

/-- The drift of the untransformed chain with the closed unit cutoff. -/
@[expose] noncomputable def coagulationDrift (Lam : Measure ℝ) (m : Measure ℕ+) : ℝ :=
  ((∫ j : ℕ+, (j : ℝ) ∂m) + ∫ y in Icc (-1) 0, y ∂coagulationPi Lam) / m.real univ

/-- The normalized logarithmic jump measure after the power embedding. -/
@[expose] noncomputable def embeddedCoagulationPi (d : ℝ) (Lam : Measure ℝ) (m : Measure ℕ+) :
    Measure ℝ :=
  (coagulationPiNormalized Lam m).map fun y => d * y

/-- The drift after the power embedding with the closed unit cutoff. -/
@[expose] noncomputable def embeddedCoagulationDrift (d : ℝ) (Lam : Measure ℝ)
    (m : Measure ℕ+) : ℝ :=
  (d * (∫ j : ℕ+, (j : ℝ) ∂m) +
    ∫ y in Icc (-1 / d) 0, d * y ∂coagulationPi Lam) / m.real univ

namespace EmbeddedCharacteristics

variable {p : ℕ+ → PMF ℕ+} {Lam : Measure ℝ} {m : Measure ℕ+} {d : ℝ}

private lemma measurable_logJump : Measurable (fun x : ℝ => Real.log (1 - x)) :=
  Real.measurable_log.comp (by fun_prop)

private lemma measurable_jumpDensity : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)⁻¹) :=
  ((measurable_id.pow_const 2).inv).ennreal_ofReal

/-- A power greater than one can be chosen to avoid an atom at the negative cutoff. -/
theorem exists_power_no_cutoff_atom (h : FragmentationCoagulation p Lam m) :
    ∃ d : ℝ, 1 < d ∧ coagulationPiNormalized Lam m {-1 / d} = 0 := by
  have := h.finite_coagulation
  let g : ℝ → ℝ := fun x => -1 / Real.log (1 - x)
  have hg : Measurable g := measurable_const.div measurable_logJump
  have hc := Measure.countable_meas_level_set_pos (μ := Lam) hg
  have hne : ¬ Ioo (1 : ℝ) 2 ⊆ {t : ℝ | 0 < Lam {x | g x = t}} :=
    fun hsub => ((Cardinal.Real.Ioo_countable_iff).mp (hc.mono hsub)).not_gt (by norm_num)
  obtain ⟨d, hd, hnull⟩ := not_subset.mp hne
  have hnull' : Lam {x | g x = d} = 0 := by
    exact nonpos_iff_eq_zero.mp (le_of_not_gt hnull)
  refine ⟨d, hd.1, ?_⟩
  have hd0 : d ≠ 0 := by linarith [hd.1]
  rw [coagulationPiNormalized, Measure.smul_apply, coagulationPi,
    Measure.map_apply measurable_logJump (measurableSet_singleton _)]
  rw [withDensity_apply _ (measurable_logJump (measurableSet_singleton _))]
  have hn : Lam ((fun x : ℝ => Real.log (1 - x)) ⁻¹' {-1 / d}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hnull'
    have hx' : Real.log (1 - x) = -1 / d := hx
    change -1 / Real.log (1 - x) = d
    rw [hx']
    field_simp
  rw [Measure.restrict_eq_zero.mpr hn, lintegral_zero_measure, smul_zero]

private lemma coagulationRate_one_pos (h : FragmentationCoagulation p Lam m)
    (hLam : Lam ≠ 0) (n : ℕ+) : 0 < coagulationRate Lam n 1 := by
  have := h.finite_coagulation
  have hfun : (fun x : ℝ => ((n : ℕ).choose (1 - 1) : ℝ) *
      x ^ ((n : ℕ) - 1 - 1) * (1 - x) ^ (1 - 1)) =
      fun x => x ^ ((n : ℕ) - 1 - 1) := by
    funext x
    simp
  unfold coagulationRate
  rw [hfun]
  have hi : Integrable (fun x : ℝ => x ^ ((n : ℕ) - 1 - 1)) Lam := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [h.ae_mem] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
    exact pow_le_one₀ hx.1.le hx.2.le
  have hp : ∀ᵐ x ∂Lam, 0 < x ^ ((n : ℕ) - 1 - 1) :=
    h.ae_mem.mono fun _ hx => pow_pos hx.1 _
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le) hi).mpr
  rw [measure_congr (show Function.support (fun x : ℝ => x ^ ((n : ℕ) - 1 - 1)) =ᵐ[Lam]
      (univ : Set ℝ) from hp.mono fun x hx => by simp [hx.ne'])]
  exact pos_iff_ne_zero.mpr (fun hz => hLam (Measure.measure_univ_eq_zero.mp hz))

private lemma row_one_ne_zero (h : FragmentationCoagulation p Lam m)
    (hLam : Lam ≠ 0) {n : ℕ+} (hn : 1 < n) : p n 1 ≠ 0 := by
  have hp : 0 < (p n 1).toReal := by
    rw [h.down n 1 hn]
    exact div_pos (coagulationRate_one_pos h hLam n) (h.denominator_pos n)
  intro hz
  simp [hz] at hp

private lemma accessible_one_of_rows (p : ℕ+ → PMF ℕ+)
    (hp : ∀ n : ℕ+, 1 < n → p n 1 ≠ 0) : Accessible p 1 := by
  intro n
  by_cases hn : 1 < n
  · refine ⟨1, fun i => if i = 0 then n else 1, by simp, by simp, ?_⟩
    intro i hi
    have : i = 0 := Nat.lt_one_iff.mp hi
    simpa [this] using hp n hn
  · exact ⟨0, fun _ => n, rfl, le_of_not_gt hn, fun i hi => (Nat.not_lt_zero i hi).elim⟩

/-- State one is accessible in the coagulation chain and in its power embedding. -/
theorem accessible_one (h : FragmentationCoagulation p Lam m) (hLam : Lam ≠ 0)
    (hd : 1 < d) : Accessible p 1 ∧ Accessible (embeddedPMF d p) 1 := by
  refine ⟨accessible_one_of_rows p (fun _ => row_one_ne_zero h hLam),
    accessible_one_of_rows _ (fun N hN => ?_)⟩
  rw [← PMF.mem_support_iff, embeddedPMF, PMF.mem_support_map_iff]
  refine ⟨1, ?_, powerDestination_one hd N⟩
  rw [PMF.mem_support_iff]
  apply row_one_ne_zero h hLam
  have hj : (1 : ℕ+) ≤ powerIndex d N := (powerIndex d N).pos
  refine lt_of_le_of_ne hj (fun he => ?_)
  have hle := le_powerEmbed_powerIndex hd N
  rw [← he, powerEmbed_one hd] at hle
  exact hN.not_ge hle

private lemma logJump_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 - x) < 0 :=
  Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])

private lemma integral_coagulationPi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂coagulationPi Lam =
      ∫ x, (x ^ 2)⁻¹ • f (Real.log (1 - x)) ∂Lam := by
  rw [coagulationPi, integral_map measurable_logJump.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_jumpDensity (by simp)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (by positivity)]

private lemma integral_embeddedPi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂embeddedCoagulationPi d Lam m =
      (m.real univ)⁻¹ • ∫ y, f (d * y) ∂coagulationPi Lam := by
  rw [embeddedCoagulationPi, integral_map (by fun_prop) hf.aestronglyMeasurable,
    coagulationPiNormalized, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]

private lemma exists_linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E} (hf : HasDerivAt f a 0) (h0 : f 0 = 0)
    {B : ℝ} (hB : ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ ≤ C * x := by
  obtain ⟨c, hc⟩ := hf.isBigO_sub.bound
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨|c| + |B| / δ, by positivity, fun x hx => ?_⟩
  have hC : c ≤ |c| + |B| / δ := by linarith [le_abs_self c, div_nonneg (abs_nonneg B) hδ.le]
  by_cases h : x < δ
  · have H := hc (y := x) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx.1])
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hx.1.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC hx.1.le)
  · calc
      ‖f x‖ ≤ |B| := (hB x hx).trans (le_abs_self B)
      _ = |B| / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ |B| / δ * x := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)
      _ ≤ (|c| + |B| / δ) * x :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg c)) hx.1.le

private lemma integrable_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : FragmentationCoagulation p Lam m) {f : ℝ → E} (hf : StronglyMeasurable f)
    {a : E} (hderiv : HasDerivAt f a 0) (h0 : f 0 = 0)
    {B : ℝ} (hB : ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ ≤ B) :
    Integrable (fun x => (x ^ 2)⁻¹ • f x) Lam := by
  obtain ⟨C, hC, hbound⟩ := exists_linear_bound hderiv h0 hB
  refine (h.integrable_inv.const_mul C).mono' (by fun_prop) ?_
  filter_upwards [h.ae_mem] with x hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹)]
  calc
    (x ^ 2)⁻¹ * ‖f x‖ ≤ (x ^ 2)⁻¹ * (C * x) :=
      mul_le_mul_of_nonneg_left (hbound x hx) (by positivity)
    _ = C * x⁻¹ := by field_simp [hx.1.ne']

private lemma integrable_coagulationPi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : FragmentationCoagulation p Lam m) {f : ℝ → E} (hf : StronglyMeasurable f)
    {a : E} (hderiv : HasDerivAt f a 0) (h0 : f 0 = 0)
    {B : ℝ} (hB : ∀ y < 0, ‖f y‖ ≤ B) :
    Integrable f (coagulationPi Lam) := by
  rw [coagulationPi, integrable_map_measure hf.aestronglyMeasurable
    measurable_logJump.aemeasurable,
    integrable_withDensity_iff_integrable_smul' measurable_jumpDensity
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hdensity (x : ℝ) : (ENNReal.ofReal (x ^ 2)⁻¹).toReal = (x ^ 2)⁻¹ :=
    ENNReal.toReal_ofReal (by positivity)
  simp_rw [hdensity]
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log (show (1 : ℝ) - 0 ≠ 0 by norm_num)).comp 0
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0))
  apply integrable_weighted h (hf.comp_measurable measurable_logJump) (a := (-1 : ℝ) • a)
  · exact hderiv.scomp_of_eq (0 : ℝ) hlog (by simp)
  · simpa using h0
  · exact fun x hx => hB _ (logJump_neg hx)

private lemma ae_coagulationPi_neg (h : FragmentationCoagulation p Lam m) :
    ∀ᵐ y ∂coagulationPi Lam, y < 0 := by
  rw [coagulationPi, ae_map_iff measurable_logJump.aemeasurable measurableSet_Iio]
  exact h.ae_mem.mono (fun _ hx => logJump_neg hx) |>.filter_mono
    (withDensity_absolutelyContinuous Lam _).ae_le

private lemma ae_embeddedPi_neg (h : FragmentationCoagulation p Lam m) (hd : 0 < d) :
    ∀ᵐ y ∂embeddedCoagulationPi d Lam m, y < 0 := by
  rw [embeddedCoagulationPi, ae_map_iff (by fun_prop) measurableSet_Iio]
  exact (Measure.ae_smul_measure (ae_coagulationPi_neg h) (m univ)⁻¹).mono
    (fun _ hy => mul_neg_of_pos_of_neg hd hy)

private lemma embeddedPi_neg_one (hd : 0 < d)
    (hatom : coagulationPiNormalized Lam m {-1 / d} = 0) :
    embeddedCoagulationPi d Lam m {-1} = 0 := by
  rw [embeddedCoagulationPi, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  convert hatom using 2
  ext y
  simp only [mem_preimage, mem_singleton_iff]
  rw [eq_div_iff hd.ne', mul_comm]

/-- The embedded jump measure satisfies the standing Lévy-measure conditions. -/
theorem isLevyMeasure (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    (hatom : coagulationPiNormalized Lam m {-1 / d} = 0) :
    IsLevyMeasure (embeddedCoagulationPi d Lam m) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hn := ae_embeddedPi_neg h hd0
  have hnull (y : ℝ) (hy : 0 ≤ y) : embeddedCoagulationPi d Lam m {y} = 0 := by
    have ha : ∀ᵐ x ∂embeddedCoagulationPi d Lam m, x ∉ ({y} : Set ℝ) :=
      hn.mono fun x hx hxy => (not_lt_of_ge hy) ((mem_singleton_iff.mp hxy) ▸ hx)
    simpa using ae_iff.mp ha
  refine ⟨hnull _ le_rfl, embeddedPi_neg_one hd0 hatom, hnull _ zero_le_one, ?_⟩
  let f : ℝ → ℝ := fun y => min 1 (y ^ 2)
  have hf : Continuous f := continuous_const.min (continuous_id.pow 2)
  have hderiv : HasDerivAt f 0 0 := by
    have he : f =ᶠ[𝓝 0] fun y : ℝ => y ^ 2 := by
      have hc : ContinuousAt (fun y : ℝ => y ^ 2) 0 :=
        (continuous_id.pow 2).continuousAt
      have hh := hc.eventually_lt continuousAt_const (show (0 : ℝ) ^ 2 < 1 by norm_num)
      filter_upwards [hh] with y hy
      exact min_eq_right hy.le
    have hh : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
      have hh := (hasDerivAt_id (0 : ℝ)).pow 2
      change HasDerivAt (fun y : ℝ => y ^ 2) _ 0 at hh
      convert hh using 1
      norm_num [id]
    exact hh.congr_of_eventuallyEq he
  have hi : Integrable f (embeddedCoagulationPi d Lam m) := by
    rw [embeddedCoagulationPi, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (fun hm => by
      have := h.mass_pos
      simp [measureReal_def, hm] at this))
    have hm : HasDerivAt (fun y : ℝ => d * y) d 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul d
    have hh : HasDerivAt (fun y : ℝ => f (d * y)) 0 0 := by
      have hf' : HasDerivAt f 0 (d * 0) := by simpa only [mul_zero] using hderiv
      simpa [Function.comp_def] using hf'.comp 0 hm
    apply integrable_coagulationPi h
      (hf.comp (continuous_const.mul continuous_id)).stronglyMeasurable hh (by simp [f])
    intro y _
    change ‖min 1 ((d * y) ^ 2)‖ ≤ 1
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (Eventually.of_forall fun _ => le_min zero_le_one (sq_nonneg _))).mpr hi)

private noncomputable def clippedLinear (y : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator id y

private lemma clippedLinear_eq_id : clippedLinear =ᶠ[𝓝 0] id := by
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with y hy
  exact indicator_of_mem hy _

private lemma measurable_clippedLinear : Measurable clippedLinear :=
  measurable_id.indicator measurableSet_Icc

private lemma integrable_clippedLinear (h : FragmentationCoagulation p Lam m) :
    Integrable (fun y => clippedLinear (d * y)) (coagulationPi Lam) := by
  have hm : HasDerivAt (fun y : ℝ => d * y) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul d
  have ht : Tendsto (fun y : ℝ => d * y) (𝓝 0) (𝓝 0) := by
    simpa using hm.continuousAt.tendsto
  have he : (fun y => clippedLinear (d * y)) =ᶠ[𝓝 0] fun y => d * y :=
    ht.eventually clippedLinear_eq_id
  apply integrable_coagulationPi h (measurable_clippedLinear.comp (by fun_prop)).stronglyMeasurable
    (hm.congr_of_eventuallyEq he) (by simp [clippedLinear]) (B := 1)
  intro y _
  change ‖clippedLinear (d * y)‖ ≤ 1
  by_cases hh : d * y ∈ Icc (-1 : ℝ) 1
  · rw [clippedLinear, indicator_of_mem hh, id_eq, Real.norm_eq_abs]
    exact abs_le.mpr hh
  · simp [clippedLinear, indicator_of_notMem hh]

private lemma integral_clippedLinear (h : FragmentationCoagulation p Lam m) (hd : 0 < d) :
    (∫ y, clippedLinear (d * y) ∂coagulationPi Lam) =
      ∫ y in Icc (-1 / d) 0, d * y ∂coagulationPi Lam := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_coagulationPi_neg h] with y hy
  have hdy := mul_neg_of_pos_of_neg hd hy
  have hm : d * y ∈ Icc (-1 : ℝ) 1 ↔ y ∈ Icc (-1 / d) 0 := by
    simp only [mem_Icc, hdy.le.trans zero_le_one, hy.le, and_true]
    rw [div_le_iff₀ hd, mul_comm]
  by_cases hy' : y ∈ Icc (-1 / d) 0
  · rw [indicator_of_mem hy', clippedLinear, indicator_of_mem (hm.mpr hy'), id_eq]
  · rw [indicator_of_notMem hy', clippedLinear, indicator_of_notMem (hm.not.mpr hy')]

private lemma integrable_rescaled (h : FragmentationCoagulation p Lam m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : 0 < d)
    {f : ℝ → E} (hf : StronglyMeasurable f) {a : E} (hderiv : HasDerivAt f a 0)
    (h0 : f 0 = 0) {B : ℝ} (hB : ∀ y < 0, ‖f y‖ ≤ B) :
    Integrable (fun y => f (d * y)) (coagulationPi Lam) := by
  have hm : HasDerivAt (fun y : ℝ => d * y) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul d
  exact integrable_coagulationPi h (hf.comp_measurable (by fun_prop))
    (hderiv.scomp_of_eq (0 : ℝ) hm (by simp)) (by simpa using h0)
    (fun y hy => hB _ (mul_neg_of_pos_of_neg hd hy))

private lemma compensatedIntegral (h : FragmentationCoagulation p Lam m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hd : 0 < d)
    {f : ℝ → E} (hf : StronglyMeasurable f) {a : E} (hderiv : HasDerivAt f a 0)
    (h0 : f 0 = 0) {B : ℝ} (hB : ∀ y < 0, ‖f y‖ ≤ B) :
    embeddedCoagulationDrift d Lam m • a +
      (∫ y, f y - clippedLinear y • a ∂embeddedCoagulationPi d Lam m) =
    (m.real univ)⁻¹ • ((d * (∫ j : ℕ+, (j : ℝ) ∂m)) • a +
      ∫ y, f (d * y) ∂coagulationPi Lam) := by
  have hmeas : StronglyMeasurable (fun y => f y - clippedLinear y • a) :=
    hf.sub (measurable_clippedLinear.stronglyMeasurable.smul stronglyMeasurable_const)
  rw [integral_embeddedPi hmeas,
    integral_sub (integrable_rescaled h hd hf hderiv h0 hB)
      ((integrable_clippedLinear h (d := d)).smul_const a),
    integral_smul_const, integral_clippedLinear h hd, embeddedCoagulationDrift]
  simp only [div_eq_mul_inv, mul_comm _ (m.real univ)⁻¹, mul_smul, add_smul, smul_add, smul_sub]
  abel

private lemma embeddedPi_one : embeddedCoagulationPi 1 Lam m = coagulationPiNormalized Lam m := by
  rw [embeddedCoagulationPi]
  simp only [one_mul]
  change (coagulationPiNormalized Lam m).map id = _
  exact Measure.map_id

private lemma embeddedDrift_one : embeddedCoagulationDrift 1 Lam m = coagulationDrift Lam m := by
  simp [embeddedCoagulationDrift, coagulationDrift]

private lemma clippedLinear_eq_mul (y : ℝ) :
    clippedLinear y = y * (Icc (-1 : ℝ) 1).indicator 1 y := by
  by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [clippedLinear, hy]

private lemma charExponent_embedded_formula (h : FragmentationCoagulation p Lam m)
    (hd : 0 < d) (l : ℝ) :
    charExponent 0 (embeddedCoagulationDrift d Lam m) (embeddedCoagulationPi d Lam m) l =
      (m.real univ)⁻¹ • ((d * (∫ j : ℕ+, (j : ℝ) ∂m)) • (Complex.I * (l : ℂ)) +
      ∫ y, Complex.exp (Complex.I * (l : ℂ) * (d * y : ℝ)) - 1 ∂coagulationPi Lam) := by
  let f : ℝ → ℂ := fun y => Complex.exp (Complex.I * (l : ℂ) * (y : ℂ)) - 1
  have hc : Continuous f := by unfold f; fun_prop
  have hderiv : HasDerivAt f (Complex.I * (l : ℂ)) 0 := by
    have hh : HasDerivAt (fun z : ℂ => Complex.I * (l : ℂ) * z) (Complex.I * (l : ℂ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Complex.I * (l : ℂ))
    simpa [f] using (hh.cexp.sub_const 1).comp_ofReal (z := 0)
  have hB (y : ℝ) (_ : y < 0) : ‖f y‖ ≤ 2 := by
    have hh : ‖Complex.exp (Complex.I * (l : ℂ) * (y : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    exact (norm_sub_le _ _).trans (by rw [hh, norm_one]; norm_num)
  have hcomp := compensatedIntegral h hd hc.stronglyMeasurable hderiv (by simp [f]) hB
  have hcut (y : ℝ) : clippedLinear y • (Complex.I * (l : ℂ)) =
      Complex.I * l * y * (Icc (-1 : ℝ) 1).indicator 1 y := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · simp [clippedLinear, hy, Complex.real_smul]
      ring
    · simp [clippedLinear, hy]
  simp only [f, hcut] at hcomp
  simpa only [charExponent, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
    Complex.ofReal_zero, neg_zero, zero_add, Complex.real_smul, ← mul_assoc,
    mul_comm ((embeddedCoagulationDrift d Lam m : ℝ) : ℂ) Complex.I] using hcomp

/-- Scaling the jumps and adjusting the drift scales the characteristic argument by d. -/
theorem charExponent_embedded (h : FragmentationCoagulation p Lam m) (hd : 0 < d) (l : ℝ) :
    charExponent 0 (embeddedCoagulationDrift d Lam m) (embeddedCoagulationPi d Lam m) l =
      charExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) (d * l) := by
  rw [← embeddedPi_one, ← embeddedDrift_one, charExponent_embedded_formula h hd,
    charExponent_embedded_formula h one_pos]
  push_cast
  simp only [one_mul, Complex.real_smul]
  congr 2
  · rw [Complex.ofReal_mul]
    ring
  · congr 1
    funext y
    congr 2
    ring

/-- Multiplication of a Lévy process by d gives the embedded Lévy characteristics. -/
theorem isLevy_embedded (h : FragmentationCoagulation p Lam m) (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν) :
    IsLevy 0 (embeddedCoagulationDrift d Lam m) (embeddedCoagulationPi d Lam m)
      (fun t ω => d * ξ t ω) ν where
  measurable t := (hξ.measurable t).const_mul d
  cadlag ω := (hξ.cadlag ω).continuous_comp (continuous_const_mul d)
  zero ω := by rw [hξ.zero, mul_zero]
  indep := hξ.indep.smul d
  charFun_increment s t hst l := by
    simp only [← mul_sub]
    have hm : Measurable (fun ω => ξ t ω - ξ s ω) := (hξ.measurable t).sub (hξ.measurable s)
    rw [charFun_map_mul_comp hm.aemeasurable,
      hξ.charFun_increment s t hst, charExponent_embedded h hd]

private lemma laplaceExponent_embedded_formula (h : FragmentationCoagulation p Lam m)
    (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    laplaceExponent 0 (embeddedCoagulationDrift d Lam m) (embeddedCoagulationPi d Lam m) u =
      (d * (∫ j : ℕ+, (j : ℝ) ∂m) * u +
        ∫ y, Real.exp (u * (d * y)) - 1 ∂coagulationPi Lam) / m.real univ := by
  let f : ℝ → ℝ := fun y => Real.exp (u * y) - 1
  have hc : Continuous f := by unfold f; fun_prop
  have hderiv : HasDerivAt f u 0 := by
    simpa [f] using (((hasDerivAt_id (0 : ℝ)).const_mul u).exp.sub_const 1)
  have hB (y : ℝ) (hy : y < 0) : ‖f y‖ ≤ 1 := by
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu hy.le)
    change ‖Real.exp (u * y) - 1‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [Real.exp_pos (u * y)]
  have hcomp := compensatedIntegral h hd hc.stronglyMeasurable hderiv (by simp [f]) hB
  simp only [f, smul_eq_mul, clippedLinear_eq_mul] at hcomp
  simp_rw [mul_right_comm _ ((Icc (-1 : ℝ) 1).indicator 1 _) u, mul_comm _ u] at hcomp
  unfold laplaceExponent
  rw [show (0 : ℝ) ^ 2 * u ^ 2 / 2 = 0 by ring, zero_add, div_eq_inv_mul]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcomp

/-- The embedded Laplace exponent at u / d agrees with the original exponent at u. -/
theorem laplaceExponent_embedded (h : FragmentationCoagulation p Lam m) (hd : 0 < d)
    {u : ℝ} (hu : 0 ≤ u) :
    laplaceExponent 0 (embeddedCoagulationDrift d Lam m) (embeddedCoagulationPi d Lam m) (u / d) =
      laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) u := by
  rw [← embeddedPi_one, ← embeddedDrift_one,
    laplaceExponent_embedded_formula h hd (div_nonneg hu hd.le),
    laplaceExponent_embedded_formula h one_pos hu]
  simp only [one_mul]
  have hmul (y : ℝ) : u / d * (d * y) = u * y := by field_simp
  rw [show d * (∫ j : ℕ+, (j : ℝ) ∂m) * (u / d) =
      (∫ j : ℕ+, (j : ℝ) ∂m) * u by field_simp]
  simp only [hmul]

/-- The original Laplace exponent as an integral against the coagulation measure. -/
theorem laplaceExponent_coagulation (h : FragmentationCoagulation p Lam m)
    {u : ℝ} (hu : 0 ≤ u) :
    laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) u =
      (u * (∫ j : ℕ+, (j : ℝ) ∂m) +
        ∫ x, ((1 - x) ^ u - 1) * (x ^ 2)⁻¹ ∂Lam) / m.real univ := by
  rw [← embeddedPi_one, ← embeddedDrift_one, laplaceExponent_embedded_formula h one_pos hu]
  simp only [one_mul]
  rw [integral_coagulationPi (show StronglyMeasurable (fun y : ℝ => Real.exp (u * y) - 1) from
    Continuous.stronglyMeasurable (by fun_prop)), mul_comm u]
  congr 2
  apply integral_congr_ae
  filter_upwards [h.ae_mem] with x hx
  rw [smul_eq_mul, mul_comm, Real.rpow_def_of_pos (by linarith [hx.2] : 0 < 1 - x), mul_comm u]

/-- At positive exponents the coagulation inequality is equivalent to Laplace negativity. -/
theorem laplaceExponent_neg_iff (h : FragmentationCoagulation p Lam m)
    {q : ℝ} (hq : 0 < q) :
    laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) q < 0 ↔
      (∫ j : ℕ+, (j : ℝ) ∂m) <
        ∫ x, (1 - (1 - x) ^ q) / q * (x ^ 2)⁻¹ ∂Lam := by
  rw [laplaceExponent_coagulation h hq.le, div_lt_iff₀ h.mass_pos, zero_mul]
  have hid : (∫ x, (1 - (1 - x) ^ q) / q * (x ^ 2)⁻¹ ∂Lam) =
      -(∫ x, ((1 - x) ^ q - 1) * (x ^ 2)⁻¹ ∂Lam) / q := by
    rw [← integral_neg, ← integral_div]
    congr 1
    funext x
    ring
  rw [hid, lt_div_iff₀ hq]
  constructor <;> intro H <;> linarith

/-- At exponent one the coagulation integral is the integral of the inverse jump fraction. -/
theorem laplaceExponent_one_neg_iff (h : FragmentationCoagulation p Lam m) :
    laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) 1 < 0 ↔
      (∫ j : ℕ+, (j : ℝ) ∂m) < ∫ x, x⁻¹ ∂Lam := by
  rw [laplaceExponent_neg_iff h one_pos]
  have he : (∫ x, (1 - (1 - x) ^ (1 : ℝ)) / 1 * (x ^ 2)⁻¹ ∂Lam) =
      ∫ x, x⁻¹ ∂Lam := by
    apply integral_congr_ae
    filter_upwards [h.ae_mem] with x hx
    rw [Real.rpow_one]
    field_simp [hx.1.ne']
    ring
  rw [he]

private lemma integrable_exp_sub_one (h : FragmentationCoagulation p Lam m) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun y => Real.exp (u * y) - 1) (coagulationPi Lam) := by
  apply integrable_coagulationPi h (B := 1) (a := u) (by fun_prop)
  · simpa using (((hasDerivAt_id (0 : ℝ)).const_mul u).exp.sub_const 1)
  · simp
  · intro y hy
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu hy.le)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [Real.exp_pos (u * y)]

/-- The original Laplace exponent is continuous at each positive exponent. -/
theorem continuousAt_laplaceExponent (h : FragmentationCoagulation p Lam m)
    {q : ℝ} (hq : 0 < q) :
    ContinuousAt
      (laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m)) q := by
  have he : ∀ᶠ u in 𝓝 q, u ∈ Ioo (0 : ℝ) (q + 1) := Ioo_mem_nhds hq (by linarith)
  have ht : Tendsto (fun u : ℝ => ∫ y, Real.exp (u * y) - 1 ∂coagulationPi Lam) (𝓝 q)
      (𝓝 (∫ y, Real.exp (q * y) - 1 ∂coagulationPi Lam)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 1 - Real.exp ((q + 1) * y))
      (Eventually.of_forall fun _ => by fun_prop) ?_ ?_ ?_
    · filter_upwards [he] with u hu
      filter_upwards [ae_coagulationPi_neg h] with y hy
      have hle : Real.exp ((q + 1) * y) ≤ Real.exp (u * y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hu.2.le hy.le)
      have hle' : Real.exp (u * y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu.1.le hy.le)
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle')]
      linarith
    · refine (integrable_exp_sub_one h (show 0 ≤ q + 1 by linarith)).neg.congr ?_
      exact Eventually.of_forall fun y => (neg_sub _ _ : -(Real.exp ((q + 1) * y) - 1) = _)
    · exact Eventually.of_forall fun y => (by fun_prop :
        ContinuousAt (fun u : ℝ => Real.exp (u * y) - 1) q).tendsto
  have hc : ContinuousAt (fun u : ℝ => (∫ j : ℕ+, (j : ℝ) ∂m) * u) q := by fun_prop
  have hlim := (hc.tendsto.add ht).div_const (m.real univ)
  rw [← embeddedPi_one, ← embeddedDrift_one]
  change Tendsto _ _ (𝓝 (laplaceExponent 0 (embeddedCoagulationDrift 1 Lam m)
    (embeddedCoagulationPi 1 Lam m) q))
  rw [laplaceExponent_embedded_formula h one_pos hq.le]
  simp only [one_mul]
  refine hlim.congr' ?_
  filter_upwards [he] with u hu
  rw [laplaceExponent_embedded_formula h one_pos hu.1.le, one_mul]
  simp

/-- Strict Laplace negativity persists at an exponent strictly between q and β. -/
theorem exists_laplaceExponent_neg (h : FragmentationCoagulation p Lam m)
    {q β : ℝ} (hq : 0 < q) (hqβ : q < β)
    (hneg : laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) q < 0) :
    ∃ v ∈ Ioo q β,
      laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) v < 0 := by
  have he := (continuousAt_laplaceExponent h hq).eventually_lt continuousAt_const hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨v, hqv, hv⟩ := exists_between (lt_min hqβ (lt_add_of_pos_right q hε))
  refine ⟨v, ⟨hqv, hv.trans_le (min_le_left _ _)⟩, hball ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqv)]
  linarith [hv.trans_le (min_le_right β (q + ε))]

/-- Without coagulation the Lévy process cannot drift to minus infinity. -/
theorem not_driftsToBot_of_zero (h : FragmentationCoagulation p Lam m) (hLam : Lam = 0)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ξ : ℝ≥0 → Ω → ℝ}
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν) :
    ¬ DriftsToBot ξ ν := by
  let c := (∫ j : ℕ+, (j : ℝ) ∂m) / m.real univ
  have hc : 0 ≤ c := div_nonneg (integral_nonneg fun _ => by positivity) h.mass_pos.le
  have hPi : coagulationPi Lam = 0 := by simp [hLam, coagulationPi]
  have law (t : ℝ≥0) : ν.map (ξ t) = Measure.dirac ((t : ℝ) * c) := by
    have : IsFiniteMeasure (ν.map (ξ t)) := Measure.isFiniteMeasure_map ν _
    apply Measure.ext_of_charFun
    funext l
    have hmap : (fun ω => ξ t ω - ξ 0 ω) = ξ t := by
      funext ω
      rw [hξ.zero, sub_zero]
    have hchar := hξ.charFun_increment 0 t zero_le l
    rw [hmap] at hchar
    rw [hchar, charFun_dirac]
    simp only [charExponent, coagulationDrift, coagulationPiNormalized, hPi, smul_zero,
      Measure.restrict_zero, integral_zero_measure, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_div, Complex.ofReal_zero, neg_zero, zero_add, NNReal.coe_zero, sub_zero,
      Real.inner_apply, Complex.ofReal_mul]
    congr 1
    dsimp [c]
    ring
  have hae (n : ℕ) : ∀ᵐ ω ∂ν, ξ (n : ℝ≥0) ω = (n : ℝ) * c := by
    have hd : ∀ᵐ z ∂ν.map (ξ (n : ℝ≥0)), z = (n : ℝ) * c := by
      simp [law]
    exact ((ae_map_iff (hξ.measurable _).aemeasurable (measurableSet_singleton _)).mp hd)
  intro hbot
  have hex : ∀ᵐ ω ∂ν, False := by
    filter_upwards [hbot, ae_all_iff.mpr hae] with ω hω hωn
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hω.eventually (eventually_le_atBot (-1 : ℝ)))
    obtain ⟨n, hn⟩ := exists_nat_gt (T : ℝ)
    have hle := hT (b := (n : ℝ≥0)) (by exact_mod_cast hn.le)
    rw [hωn n] at hle
    linarith [mul_nonneg (Nat.cast_nonneg n) hc]
  exact (NeZero.ne ν) (by simpa using hex)

private lemma integral_jumpLaw_embedded {g : ℝ → ℝ} (hg : StronglyMeasurable g)
    {B : ℝ} (hB : ∀ y, |g y| ≤ B) (N : ℕ+) :
    ∫ y, g y ∂jumpLaw (embeddedPMF d p) N =
      ∑' k : ℕ+, g (Real.log ((powerDestination d N k : ℝ) / N)) *
        (p (powerIndex d N) k).toReal := by
  rw [jumpLaw, embeddedPMF, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable (by
      exact (measurable_of_countable _).aestronglyMeasurable)]
  have he (k : ℕ+) : Real.log ((powerDestination d N k : ℝ) / N) =
      Real.log (powerDestination d N k : ℝ) - Real.log (N : ℝ) :=
    Real.log_div (by positivity) (by positivity)
  simp_rw [← he]
  rw [PMF.integral_eq_tsum]
  · simp only [smul_eq_mul, mul_comm]
  · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)

private lemma tendsto_log_test (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    {g : ℝ → ℝ} {a B : ℝ} (hg : StronglyMeasurable g) (hderiv : HasDerivAt g a 0)
    (hzero : g 0 = 0) (hB : ∀ y, |g y| ≤ B)
    (hcont : ∀ᵐ x ∂Lam, ContinuousAt g (d * Real.log (1 - x))) :
    Tendsto (fun N : ℕ+ => powerScale d N * ∫ y, g y ∂jumpLaw (embeddedPMF d p) N) atTop
      (𝓝 ((d * (∫ j : ℕ+, (j : ℝ) ∂m) * a) / m.real univ +
        ∫ y, g y ∂embeddedCoagulationPi d Lam m)) := by
  have hderiv' : HasDerivAt (fun x => g (Real.log x)) a 1 := by
    have hh := hderiv.comp_of_eq (1 : ℝ)
      (Real.hasDerivAt_log one_ne_zero) Real.log_one.symm
    simpa [Function.comp_def] using hh
  have hcont' : ∀ᵐ x ∂Lam, ContinuousAt (fun t => g (Real.log t)) ((1 - x) ^ d) := by
    filter_upwards [h.ae_mem, hcont] with x hx hcx
    have hp : 0 < 1 - x := by linarith [hx.2]
    exact hcx.comp_of_eq (Real.continuousAt_log (Real.rpow_pos_of_pos hp d).ne')
      (Real.log_rpow hp d)
  have hl := tendsto_embedded_rows h hd hderiv' (by simp [hzero])
    (fun x _ => hB (Real.log x)) hcont'
  simp_rw [integral_jumpLaw_embedded hg hB]
  have hg' : StronglyMeasurable (fun y : ℝ => g (d * y)) :=
    hg.comp_measurable (by fun_prop)
  rw [integral_embeddedPi hg, integral_coagulationPi hg']
  have he : (∫ x, g (Real.log ((1 - x) ^ d)) * (x ^ 2)⁻¹ ∂Lam) =
      ∫ x, (x ^ 2)⁻¹ • g (d * Real.log (1 - x)) ∂Lam := by
    apply integral_congr_ae
    filter_upwards [h.ae_mem] with x hx
    rw [Real.log_rpow (by linarith [hx.2]), smul_eq_mul, mul_comm]
  rw [he] at hl
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_add] using hl

/-- The embedded chain satisfies the vague logarithmic jump convergence. -/
theorem a1 (h : FragmentationCoagulation p Lam m) (hd : 1 < d) :
    A1 (embeddedPMF d p) (powerScale d) (embeddedCoagulationPi d Lam m) := by
  intro f hf hfzero
  let g : ℝ → ℝ := fun y => f y
  have hg : Continuous g := hf.comp continuous_coe_real_ereal
  have he : g =ᶠ[𝓝 0] fun _ => 0 :=
    (continuous_coe_real_ereal.continuousAt (x := (0 : ℝ))).tendsto.eventually hfzero
  obtain ⟨B, hB⟩ := (isCompact_range hf.norm).bddAbove
  have hB' : ∀ y : ℝ, |g y| ≤ B := fun y => hB ⟨(y : EReal), by simp [g]⟩
  have hl := tendsto_log_test h hd hg.stronglyMeasurable
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
    (he.eq_of_nhds) hB' (Eventually.of_forall fun _ => hg.continuousAt)
  simpa [g] using hl

private lemma ae_log_jump_ne_cutoff (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    (hatom : coagulationPiNormalized Lam m {-1 / d} = 0) :
    ∀ᵐ x ∂Lam, d * Real.log (1 - x) ≠ -1 := by
  have ha := measure_eq_zero_iff_ae_notMem.mp (embeddedPi_neg_one (by linarith) hatom)
  have hs : (m univ)⁻¹ ≠ 0 := by
    have := h.finite_fragmentation
    exact ENNReal.inv_ne_zero.mpr (measure_ne_top m univ)
  rw [embeddedCoagulationPi, ae_map_iff (by fun_prop) (measurableSet_singleton _).compl,
    coagulationPiNormalized, Measure.ae_ennreal_smul_measure_iff hs, coagulationPi,
    ae_map_iff measurable_logJump.aemeasurable,
    ae_withDensity_iff measurable_jumpDensity] at ha
  · filter_upwards [ha, h.ae_mem] with x hx hx'
    simpa only [mem_singleton_iff] using hx ((ENNReal.ofReal_pos.mpr (by positivity [hx'.1])).ne')
  · exact (measurableSet_singleton _).compl.preimage (by fun_prop)

private noncomputable def clippedPower (i : ℕ) (y : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun z => z ^ i) y

private lemma clippedPower_continuousAt (i : ℕ) {y : ℝ} (hy : y < 0) (hcut : y ≠ -1) :
    ContinuousAt (clippedPower i) y := by
  rcases lt_or_gt_of_ne hcut with hl | hl
  · have hc : ContinuousAt (fun _ : ℝ => (0 : ℝ)) y := continuousAt_const
    apply hc.congr
    filter_upwards [gt_mem_nhds hl] with z hz
    exact (indicator_of_notMem (fun hz' : z ∈ Icc (-1 : ℝ) 1 => hz.not_ge hz'.1) _).symm
  · apply (continuous_id.pow i).continuousAt.congr
    filter_upwards [Icc_mem_nhds hl (hy.trans zero_lt_one)] with z hz
    exact (indicator_of_mem hz _).symm

private lemma tendsto_clippedPower (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    (hatom : coagulationPiNormalized Lam m {-1 / d} = 0)
    {i : ℕ} (hi : i ≠ 0) {a : ℝ} (hderiv : HasDerivAt (fun y : ℝ => y ^ i) a 0) :
    Tendsto (fun N : ℕ+ => powerScale d N * ∫ y in Icc (-1) 1, y ^ i
        ∂jumpLaw (embeddedPMF d p) N) atTop
      (𝓝 ((d * (∫ j : ℕ+, (j : ℝ) ∂m) * a) / m.real univ +
        ∫ y in Icc (-1) 1, y ^ i ∂embeddedCoagulationPi d Lam m)) := by
  simp_rw [← integral_indicator measurableSet_Icc]
  apply tendsto_log_test h hd (g := clippedPower i) (B := 1)
    (((measurable_id.pow_const i).indicator measurableSet_Icc).stronglyMeasurable) ?_
    (by simp [clippedPower, hi]) ?_ ?_
  · apply hderiv.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with y hy
    exact indicator_of_mem hy _
  · intro y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [clippedPower, indicator_of_mem hy, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hy)
    · simp [clippedPower, indicator_of_notMem hy]
  · filter_upwards [h.ae_mem, ae_log_jump_ne_cutoff h hd hatom] with x hx hc
    exact clippedPower_continuousAt i (mul_neg_of_pos_of_neg (by linarith) (logJump_neg hx)) hc

/-- The transformed drift and truncated second moment satisfy A2 at an atom-free cutoff. -/
theorem a2 (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    (hatom : coagulationPiNormalized Lam m {-1 / d} = 0) :
    A2 (embeddedPMF d p) (powerScale d) (embeddedCoagulationPi d Lam m)
      (embeddedCoagulationDrift d Lam m) 0 := by
  constructor
  · have hderiv : HasDerivAt (fun y : ℝ => y ^ (1 : ℕ)) 1 0 := by
      rw [show (fun y : ℝ => y ^ (1 : ℕ)) = id from funext pow_one]
      exact hasDerivAt_id 0
    have hlim := tendsto_clippedPower h hd hatom one_ne_zero hderiv
    have hi : ∫ y in Icc (-1) 1, y ∂embeddedCoagulationPi d Lam m =
        (∫ y in Icc (-1 / d) 0, d * y ∂coagulationPi Lam) / m.real univ := by
      rw [← integral_indicator measurableSet_Icc]
      change (∫ y, clippedLinear y ∂embeddedCoagulationPi d Lam m) = _
      rw [integral_embeddedPi measurable_clippedLinear.stronglyMeasurable,
        integral_clippedLinear h (by linarith), smul_eq_mul]
      simp only [div_eq_inv_mul]
    simpa only [pow_one, mul_one, hi, embeddedCoagulationDrift, add_div] using hlim
  · have hderiv : HasDerivAt (fun y : ℝ => y ^ (2 : ℕ)) 0 0 := by
      have hh := (hasDerivAt_id (0 : ℝ)).pow 2
      change HasDerivAt (fun y : ℝ => y ^ 2) _ 0 at hh
      convert hh using 1
      norm_num [id]
    simpa using tendsto_clippedPower h hd hatom (by decide : (2 : ℕ) ≠ 0) hderiv

end EmbeddedCharacteristics

end SelfSimilarMarkovChains
