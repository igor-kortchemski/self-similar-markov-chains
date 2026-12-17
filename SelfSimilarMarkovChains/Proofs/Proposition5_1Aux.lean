/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.ApplicationStatements
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Helpers for the proof of Proposition 5.1 -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Proposition5_1

@[expose] public section

/-- Auxiliary result for Proposition 5.1. -/
public lemma integrable_pmf_of_norm_le {n : ℕ+ → PMF ℕ+} (j : ℕ+) {f : ℕ+ → ℝ}
    (C : ℝ) (hf : Measurable f) (hC : ∀ k, n j k ≠ 0 → ‖f k‖ ≤ C) :
    Integrable f (n j).toMeasure := by
  refine ⟨hf.aestronglyMeasurable, .of_bounded (C := C) ?_⟩
  rw [ae_iff]
  apply measure_mono_null (show {k | ¬‖f k‖ ≤ C} ⊆ ((n j).support)ᶜ from fun k hk hkj ↦
    hk (hC k hkj))
  exact (PMF.toMeasure_apply_eq_zero_iff _ (n j).support_countable.measurableSet.compl).2
    disjoint_compl_right

/-- Auxiliary result for Proposition 5.1. -/
public lemma jumpLaw_integral_eq_tsum {n : ℕ+ → PMF ℕ+} (j : ℕ+) {f : ℝ → ℝ}
    (hf : Measurable f) (C : ℝ)
    (hC : ∀ k, n j k ≠ 0 → ‖f (Real.log k - Real.log j)‖ ≤ C) :
    ∫ x, f x ∂jumpLaw n j = ∑' k : ℕ+, f (Real.log k - Real.log j) * (n j k).toReal := by
  rw [jumpLaw, integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable]
  rw [PMF.integral_eq_tsum _ (fun k : ℕ+ => f (Real.log k - Real.log j))
    (integrable_pmf_of_norm_le j C
    (hf.comp (measurable_of_countable _)) hC)]
  congr 1
  ext k
  simp only [smul_eq_mul]
  ring

/-- Auxiliary result for Proposition 5.1. -/
public lemma integral_logImage {m : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂logImage m =
      ∫ x in Ioo 0 1, (1 - x)⁻¹ * f (Real.log x) ∂m := by
  rw [logImage, integral_map Real.measurable_log.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (sub_nonneg.2 hx.2.le))]
  rfl

/-- Auxiliary result for Proposition 5.1. -/
public lemma lintegral_logImage {m : Measure ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂logImage m =
      ∫⁻ x in Ioo 0 1, ENNReal.ofReal (1 - x)⁻¹ * f (Real.log x) ∂m := by
  rw [logImage, lintegral_map hf Real.measurable_log,
    lintegral_withDensity_eq_lintegral_mul₀' (g := fun x => f (Real.log x))
    (by fun_prop)
    (hf.comp Real.measurable_log).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with x
  rfl

/-- Auxiliary result for Proposition 5.1. -/
public lemma log_preimage_inter_Ioo_of_neg {r : ℝ} (hr : r < 0) :
    Real.log ⁻¹' {r} ∩ Ioo 0 1 = {Real.exp r} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_Ioo]
  constructor
  · rintro ⟨hxlog, hx0, _⟩
    rw [← hxlog, Real.exp_log hx0]
  · rintro rfl
    exact ⟨Real.log_exp r, Real.exp_pos r, Real.exp_lt_one_iff.2 hr⟩

/-- Auxiliary result for Proposition 5.1. -/
public lemma log_preimage_inter_Ioo_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Real.log ⁻¹' {r} ∩ Ioo 0 1 = ∅ := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_Ioo, mem_empty_iff_false,
    iff_false]
  rintro ⟨hxlog, hx0, hx1⟩
  have hexp : Real.exp r = x := by rw [← hxlog, Real.exp_log hx0]
  have hr1 : Real.exp r < 1 := hexp.symm ▸ hx1
  have : 1 ≤ Real.exp r := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 hr
  linarith

/-- Auxiliary result for Proposition 5.1. -/
public lemma logImage_singleton_of_neg {m : Measure ℝ} {r : ℝ} (hr : r < 0)
    (hm : m {Real.exp r} = 0) : logImage m {r} = 0 := by
  rw [logImage, Measure.map_apply Real.measurable_log (measurableSet_singleton r)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (Real.measurable_log (measurableSet_singleton r)),
    log_preimage_inter_Ioo_of_neg hr, hm]

/-- Auxiliary result for Proposition 5.1. -/
public lemma logImage_singleton_of_pos {m : Measure ℝ} {r : ℝ} (hr : 0 < r) :
    logImage m {r} = 0 := by
  rw [logImage, Measure.map_apply Real.measurable_log (measurableSet_singleton r)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (Real.measurable_log (measurableSet_singleton r)),
    log_preimage_inter_Ioo_of_nonneg hr.le, measure_empty]

/-- Auxiliary result for Proposition 5.1. -/
public lemma logImage_zero {m : Measure ℝ} : logImage m {0} = 0 := by
  rw [logImage, Measure.map_apply Real.measurable_log (measurableSet_singleton 0)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (Real.measurable_log (measurableSet_singleton 0)),
    log_preimage_inter_Ioo_of_nonneg le_rfl, measure_empty]

/-- Auxiliary result for Proposition 5.1. -/
public lemma integrable_logImage_of_bound {m : Measure ℝ} [IsFiniteMeasure m]
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x ∈ Ioo 0 1, ‖(1 - x)⁻¹ * f (Real.log x)‖ ≤ B) :
    Integrable f (logImage m) := by
  rw [logImage, integrable_map_measure hf.aestronglyMeasurable Real.measurable_log.aemeasurable]
  apply (integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)).2
  refine ⟨by fun_prop, .of_bounded (C := B) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [ENNReal.toReal_ofReal (inv_nonneg.2 (sub_nonneg.2 hx.2.le)), smul_eq_mul,
    Function.comp_apply] using hB x hx

/-- Auxiliary result for Proposition 5.1. -/
public lemma lintegral_logImage_lt_top_of_bound {m : Measure ℝ} [IsFiniteMeasure m]
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x ∈ Ioo 0 1, (1 - x)⁻¹ * f (Real.log x) ≤ B) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂logImage m < ⊤ := by
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (f y)) := hf.ennreal_ofReal
  rw [lintegral_logImage hmeas]
  calc
    _ ≤ ∫⁻ _ in Ioo 0 1, ENNReal.ofReal B ∂m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2 hx.2.le))]
      exact ENNReal.ofReal_le_ofReal (hB x hx)
    _ < ⊤ := setLIntegral_const_lt_top _ (by simp)

/-- Auxiliary result for Proposition 5.1. -/
public lemma inv_mul_abs_log_le_three {x : ℝ} (hx : x ∈ Ioo 0 (Real.exp (-1))) :
    (1 - x)⁻¹ * min 1 |Real.log x| ≤ 3 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2.trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hlog : Real.log x ≤ -1 := by
    calc
      Real.log x ≤ Real.log (Real.exp (-1)) := Real.log_le_log hx0 hx.2.le
      _ = -1 := Real.log_exp (-1)
  have habs : 1 ≤ |Real.log x| := by
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1.le)]
    linarith
  rw [min_eq_left habs, mul_one]
  have hx2 : x < Real.exp (-1) := hx.2
  have hden : (1 / 2 : ℝ) ≤ 1 - x := by
    have he : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
    linarith
  have hi : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < 1 - x)]
    linarith
  exact hi.trans (by norm_num)

/-- Auxiliary result for Proposition 5.1. -/
public lemma inv_mul_abs_log_le_three_of_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hxe : Real.exp (-1) ≤ x) : (1 - x)⁻¹ * |Real.log x| ≤ 3 := by
  have hlog := Real.one_sub_inv_le_log_of_pos hx0
  have habs : |Real.log x| = -Real.log x := abs_of_nonpos (Real.log_nonpos hx0.le hx1.le)
  have hid : x⁻¹ - 1 = (1 - x) * x⁻¹ := by field_simp
  have hnum : |Real.log x| ≤ (1 - x) * x⁻¹ := by rw [habs, ← hid]; linarith
  have hi : x⁻¹ ≤ Real.exp 1 := by
    calc
      x⁻¹ ≤ (Real.exp (-1))⁻¹ := inv_anti₀ (Real.exp_pos (-1)) hxe
      _ = Real.exp 1 := by rw [← Real.exp_neg]; norm_num
  calc
    (1 - x)⁻¹ * |Real.log x| = |Real.log x| / (1 - x) := by ring
    _ ≤ x⁻¹ := (div_le_iff₀ (sub_pos.2 hx1)).2 (by simpa [mul_comm] using hnum)
    _ ≤ Real.exp 1 := hi
    _ ≤ 3 := (Real.exp_one_lt_three).le

/-- Auxiliary result for Proposition 5.1. -/
public lemma logImage_min_abs_lt_top {m : Measure ℝ} [IsFiniteMeasure m] :
    ∫⁻ y, ENNReal.ofReal (min 1 |y|) ∂logImage m < ⊤ := by
  apply lintegral_logImage_lt_top_of_bound (by fun_prop) (B := 3)
  intro x hx
  by_cases hxe : x < Real.exp (-1)
  · exact inv_mul_abs_log_le_three ⟨hx.1, hxe⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_right 1 |Real.log x|)
      (inv_nonneg.2 (sub_nonneg.2 hx.2.le))).trans
      (inv_mul_abs_log_le_three_of_ge hx.1 hx.2 (le_of_not_gt hxe))

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def ramp (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuous_ramp {a b : ℝ} (_hab : a < b) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

/-- Auxiliary result for Proposition 5.1. -/
public lemma ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x := le_max_left _ _

/-- Auxiliary result for Proposition 5.1. -/
public lemma ramp_le_one (a b x : ℝ) : ramp a b x ≤ 1 := by
  exact max_le zero_le_one (min_le_left _ _)

/-- Auxiliary result for Proposition 5.1. -/
public lemma ramp_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  rw [ramp, max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx)
    (sub_nonneg.2 hab.le))

/-- Auxiliary result for Proposition 5.1. -/
public lemma ramp_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  rw [ramp, min_eq_left, max_eq_right zero_le_one]
  exact (one_le_div (sub_pos.2 hab)).2 (by simpa using sub_le_sub_right hx a)

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def cutoffError (c δ x : ℝ) : ℝ :=
  ramp (c - 2 * δ) (c - δ) x - ramp (c + δ) (c + 2 * δ) x

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuous_cutoffError {c δ : ℝ} (hδ : 0 < δ) :
    Continuous (cutoffError c δ) := by
  exact (continuous_ramp (by linarith)).sub (continuous_ramp (by linarith))

/-- Auxiliary result for Proposition 5.1. -/
public lemma cutoffError_nonneg {c δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ cutoffError c δ x := by
  unfold cutoffError
  by_cases hx : x ≤ c - δ
  · rw [ramp_eq_zero (by linarith) (by linarith : x ≤ c + δ)]
    simp [ramp_nonneg]
  by_cases hx' : c + δ ≤ x
  · have h1 : ramp (c - 2 * δ) (c - δ) x = 1 := ramp_eq_one (by linarith) (by linarith)
    have h2 : 0 ≤ ramp (c + δ) (c + 2 * δ) x := ramp_nonneg _ _ _
    have h3 : ramp (c + δ) (c + 2 * δ) x ≤ 1 := ramp_le_one _ _ _
    rw [h1]
    linarith
  · rw [ramp_eq_one (by linarith) (by linarith : c - δ ≤ x),
      ramp_eq_zero (by linarith) (by linarith : x ≤ c + δ)]
    norm_num

/-- Auxiliary result for Proposition 5.1. -/
public lemma cutoffError_le_one {c δ : ℝ} (_hδ : 0 < δ) (x : ℝ) :
    cutoffError c δ x ≤ 1 := by
  have h0 := ramp_nonneg (c + δ) (c + 2 * δ) x
  have h1 := ramp_le_one (c - 2 * δ) (c - δ) x
  unfold cutoffError
  linarith

/-- Auxiliary result for Proposition 5.1. -/
public lemma cutoffError_eq_one {c δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : x ∈ Icc (c - δ) (c + δ)) : cutoffError c δ x = 1 := by
  rw [cutoffError, ramp_eq_one (by linarith) (by linarith [hx.1] :
    c - δ ≤ x), ramp_eq_zero (by linarith) (by linarith [hx.2] : x ≤ c + δ)]
  norm_num

/-- Auxiliary result for Proposition 5.1. -/
public lemma cutoffError_eq_zero {c δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : x ∉ Icc (c - 2 * δ) (c + 2 * δ)) : cutoffError c δ x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · rw [cutoffError, ramp_eq_zero (by linarith) (by linarith : x ≤ c - 2 * δ),
      ramp_eq_zero (by linarith) (by linarith : x ≤ c + δ)]
    norm_num
  · rw [cutoffError, ramp_eq_one (by linarith) (by linarith : c - δ ≤ x),
      ramp_eq_one (by linarith) (by linarith : c + 2 * δ ≤ x)]
    norm_num

/-- Auxiliary result for Proposition 5.1. -/
public lemma abs_indicator_sub_ramp_le {c δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |(Ici c).indicator 1 x - ramp (c - δ) c x| ≤ cutoffError c δ x := by
  by_cases hx : c ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Ici c from hx) (1 : ℝ → ℝ), ramp_eq_one (by linarith) hx]
    simpa using cutoffError_nonneg hδ x
  · have hxc : x < c := lt_of_not_ge hx
    rw [Set.indicator_of_notMem (show x ∉ Ici c from hx) (1 : ℝ → ℝ)]
    by_cases hxδ : x ≤ c - δ
    · rw [ramp_eq_zero (by linarith) hxδ]
      simpa using cutoffError_nonneg hδ x
    · rw [zero_sub, abs_neg, abs_of_nonneg (ramp_nonneg _ _ _), cutoffError_eq_one hδ
        ⟨le_of_not_ge hxδ, by linarith⟩]
      exact ramp_le_one _ _ _

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def jumpTerm (p : ℕ+ → PMF ℕ+) (n : ℕ+) (g : ℝ → ℝ) (k : ℕ+) : ℝ :=
  (1 - (k : ℝ) / n) * g (k / n) * (p n k).toReal

/-- Auxiliary result for Proposition 5.1. -/
public lemma summable_jumpTerm {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, n < k → p n k = 0) (n : ℕ+) (g : ℝ → ℝ) :
    Summable (jumpTerm p n g) := by
  have hfin : (Set.Iic n).Finite := by
    have h := (Set.finite_Iic n.val).preimage (f := fun k : ℕ+ => k.val) PNat.coe_injective.injOn
    convert h using 1
    ext k
    simp
  apply summable_of_hasFiniteSupport (hfin.subset fun k hk ↦ by_contra fun hkn ↦ hk (by
    simp [jumpTerm, hp n k (lt_of_not_ge hkn)]))

/-- Auxiliary result for Proposition 5.1. -/
public lemma tendsto_jump_sum_indicator {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {m : Measure ℝ} [IsFiniteMeasure m] {g : ℝ → ℝ} {C : ℝ}
    (ha : ∀ n : ℕ+, 0 < a n) (hp : ∀ n k, n < k → p n k = 0)
    (hWeak : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+, jumpTerm p n f k) atTop (𝓝 (∫ x, f x ∂m)))
    (hg : Continuous g) (hC : 0 < C) (hgC : ∀ x, ‖g x‖ ≤ C)
    {c : ℝ} (hc : m {c} = 0) :
    Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+,
      jumpTerm p n ((Ici c).indicator g) k) atTop
      (𝓝 (∫ x, (Ici c).indicator g x ∂m)) := by
  have hInt (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
      Integrable f m := ⟨hf.aestronglyMeasurable, .of_bounded (ae_of_all m hB)⟩
  have hgm : Measurable g := hg.measurable
  have hr : ∀ δ : ℝ, 0 < δ → Continuous (ramp (c - δ) c) := fun _ hδ ↦
    continuous_ramp (by linarith)
  have habs : ∀ δ : ℝ, 0 < δ → ∀ x,
      |(Ici c).indicator g x - g x * ramp (c - δ) c x| ≤ C * cutoffError c δ x := by
    intro δ hδ x
    have hi := abs_indicator_sub_ramp_le (c := c) hδ x
    have hident : (Ici c).indicator g x - g x * ramp (c - δ) c x =
        g x * ((Ici c).indicator 1 x - ramp (c - δ) c x) := by
      by_cases hx : c ≤ x
      · simp only [Set.indicator_of_mem (show x ∈ Ici c from hx), Pi.one_apply]
        ring
      · simp only [Set.indicator_of_notMem (show x ∉ Ici c from hx)]
        ring
    rw [hident, abs_mul]
    calc
      |g x| * |(Ici c).indicator 1 x - ramp (c - δ) c x| ≤
          C * |(Ici c).indicator 1 x - ramp (c - δ) c x| :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hgC x) (abs_nonneg _)
      _ ≤ C * cutoffError c δ x := mul_le_mul_of_nonneg_left hi hC.le
  have hPoint : ∀ δ : ℝ, 0 < δ → ∀ x,
      |(Ici c).indicator g x - g x * ramp (c - δ) c x| ≤ C * cutoffError c δ x := habs
  have hnormA : ∀ δ : ℝ, 0 < δ → ∀ x, ‖g x * ramp (c - δ) c x‖ ≤ C := by
    intro δ hδ x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_right (by simpa using hgC x) (ramp_nonneg _ _ _)).trans
      (by nlinarith [ramp_le_one (c - δ) c x, (hgC x), abs_nonneg (g x)])
  have hnormE : ∀ δ : ℝ, 0 < δ → ∀ x, ‖C * cutoffError c δ x‖ ≤ C := by
    intro δ hδ x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC,
      abs_of_nonneg (cutoffError_nonneg hδ x)]
    exact (mul_le_mul_of_nonneg_left (cutoffError_le_one hδ x) hC.le).trans_eq (mul_one C)
  have hnormI : ∀ x, ‖(Ici c).indicator g x‖ ≤ C := by
    intro x
    by_cases hx : c ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ici c from hx)]
      exact hgC x
    · simp [Set.indicator_of_notMem (show x ∉ Ici c from hx), hC.le]
  have hLower : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+, jumpTerm p n
        (fun x => g x * ramp (c - δ) c x - C * cutoffError c δ x) k) atTop
        (𝓝 (∫ x, g x * ramp (c - δ) c x ∂m - ∫ x, C * cutoffError c δ x ∂m)) := by
    intro δ hδ
    convert hWeak (fun x => g x * ramp (c - δ) c x - C * cutoffError c δ x)
      ((hg.mul (hr δ hδ)).sub (continuous_const.mul (continuous_cutoffError hδ))) using 1
    exact congrArg 𝓝 (by simpa only [Pi.mul_apply, Pi.sub_apply] using
      (integral_sub (hInt _ ((hg.mul (hr δ hδ)).measurable) (hnormA δ hδ))
        (hInt _ (continuous_const.mul (continuous_cutoffError hδ)).measurable (hnormE δ hδ))).symm)
  have hUpper : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+, jumpTerm p n
        (fun x => g x * ramp (c - δ) c x + C * cutoffError c δ x) k) atTop
        (𝓝 (∫ x, g x * ramp (c - δ) c x ∂m + ∫ x, C * cutoffError c δ x ∂m)) := by
    intro δ hδ
    convert hWeak (fun x => g x * ramp (c - δ) c x + C * cutoffError c δ x)
      ((hg.mul (hr δ hδ)).add (continuous_const.mul (continuous_cutoffError hδ))) using 1
    exact congrArg 𝓝 (by simpa only [Pi.mul_apply, Pi.add_apply] using
      (integral_add (hInt _ ((hg.mul (hr δ hδ)).measurable) (hnormA δ hδ))
        (hInt _ (continuous_const.mul (continuous_cutoffError hδ)).measurable (hnormE δ hδ))).symm)
  have hIntA : ∀ δ : ℝ, 0 < δ → Integrable (fun x => g x * ramp (c - δ) c x) m :=
    fun δ hδ ↦ hInt _ ((hg.mul (hr δ hδ)).measurable) (hnormA δ hδ)
  have hIntE : ∀ δ : ℝ, 0 < δ → Integrable (fun x => C * cutoffError c δ x) m :=
    fun δ hδ ↦ hInt _ (continuous_const.mul (continuous_cutoffError hδ)).measurable (hnormE δ hδ)
  have hIntI : Integrable ((Ici c).indicator g) m :=
    hInt _ (hgm.indicator measurableSet_Ici) hnormI
  have hBetween : ∀ δ : ℝ, 0 < δ →
      ∫ x, g x * ramp (c - δ) c x - C * cutoffError c δ x ∂m ≤
        ∫ x, (Ici c).indicator g x ∂m ∧
      ∫ x, (Ici c).indicator g x ∂m ≤
        ∫ x, g x * ramp (c - δ) c x + C * cutoffError c δ x ∂m := by
    intro δ hδ
    constructor
    · have hle := integral_mono_ae ((hIntA δ hδ).sub (hIntE δ hδ)) hIntI
        (ae_of_all _ fun x ↦ by
          have hi := abs_le.1 (hPoint δ hδ x)
          simp only [Pi.sub_apply]
          linarith [hi.1])
      simpa only [Pi.sub_apply] using hle
    · have hle := integral_mono_ae hIntI ((hIntA δ hδ).add (hIntE δ hδ))
        (ae_of_all _ fun x ↦ by
          have hi := abs_le.1 (hPoint δ hδ x)
          simp only [Pi.add_apply]
          linarith [hi.2])
      simpa only [Pi.add_apply] using hle
  have hError : ∀ δ : ℝ, 0 < δ →
      ∫ x, C * cutoffError c δ x ∂m ≤ C * m.real (Icc (c - 2 * δ) (c + 2 * δ)) := by
    intro δ hδ
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      ∫ x, cutoffError c δ x ∂m ≤ ∫ x, (Icc (c - 2 * δ) (c + 2 * δ)).indicator 1 x ∂m := by
        apply integral_mono_ae (hInt _ (continuous_cutoffError hδ).measurable (B := 1) (fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (cutoffError_nonneg hδ x)]
            exact cutoffError_le_one hδ x))
          ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
        exact ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Icc (c - 2 * δ) (c + 2 * δ)
          · rw [Set.indicator_of_mem hx]
            exact cutoffError_le_one hδ x
          · rw [Set.indicator_of_notMem hx, cutoffError_eq_zero hδ hx]
      _ = m.real (Icc (c - 2 * δ) (c + 2 * δ)) := integral_indicator_one measurableSet_Icc
  have hMeasure : Tendsto (fun δ : ℝ => m.real (Icc (c - 2 * δ) (c + 2 * δ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [mul_zero] using hid.const_mul (2 : ℝ))
        (Filter.mem_of_superset self_mem_nhdsWithin fun _ hδ ↦ mul_pos zero_lt_two hδ)
    have ht := (ENNReal.tendsto_toReal (measure_ne_top m {c})).comp
      ((tendsto_measure_Icc_nhdsWithin_right' m c).comp hmul)
    simpa only [Function.comp_def, id_eq, measureReal_def, hc, ENNReal.toReal_zero] using ht
  apply Metric.tendsto_atTop.2
  intro ε hε
  have he : 0 < ε / 4 := by linarith
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, m.real (Icc (c - 2 * δ) (c + 2 * δ)) < ε / 4 / C :=
    hMeasure.eventually (gt_mem_nhds (div_pos he hC))
  obtain ⟨δ, hδsmall, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have herr : ∫ x, C * cutoffError c δ x ∂m < ε / 4 :=
    lt_of_le_of_lt (hError δ hδ) ((mul_lt_mul_of_pos_left hδsmall hC).trans_eq (by field_simp))
  have hlo := hLower δ hδ |>.eventually (Metric.ball_mem_nhds _ he)
  have hup := hUpper δ hδ |>.eventually (Metric.ball_mem_nhds _ he)
  rw [eventually_atTop] at hlo hup
  obtain ⟨N, hN⟩ := hlo
  obtain ⟨M, hM⟩ := hup
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnlo := hN n ((le_max_left N M).trans hn)
  have hnup := hM n ((le_max_right N M).trans hn)
  have hsum : ∀ f₁ f₂ : ℝ → ℝ, (∀ k, jumpTerm p n f₁ k ≤ jumpTerm p n f₂ k) →
      a n * ∑' k, jumpTerm p n f₁ k ≤ a n * ∑' k, jumpTerm p n f₂ k := by
    intro f₁ f₂ hf
    apply mul_le_mul_of_nonneg_left _ (ha n).le
    exact (summable_jumpTerm hp n f₁).tsum_le_tsum (fun k ↦ hf k) (summable_jumpTerm hp n f₂)
  have hlow : a n * ∑' k, jumpTerm p n
      (fun x => g x * ramp (c - δ) c x - C * cutoffError c δ x) k ≤
      a n * ∑' k, jumpTerm p n ((Ici c).indicator g) k := by
    apply hsum
    intro k
    have hi := abs_le.1 (hPoint δ hδ (k / n))
    have hk : jumpTerm p n (fun x => g x * ramp (c - δ) c x - C * cutoffError c δ x) k ≤
        jumpTerm p n ((Ici c).indicator g) k := by
      unfold jumpTerm
      by_cases hkn : k ≤ n
      · have hn : (0 : ℝ) < n := by positivity
        have hw : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.2 ((div_le_one hn).2 (by exact_mod_cast hkn))
        gcongr
        linarith [hi.1]
      · simp [hp n k (lt_of_not_ge hkn)]
    exact hk
  have hupp : a n * ∑' k, jumpTerm p n ((Ici c).indicator g) k ≤
      a n * ∑' k, jumpTerm p n
      (fun x => g x * ramp (c - δ) c x + C * cutoffError c δ x) k := by
    apply hsum
    intro k
    have hi := abs_le.1 (hPoint δ hδ (k / n))
    unfold jumpTerm
    by_cases hkn : k ≤ n
    · have hn : (0 : ℝ) < n := by positivity
      have hw : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.2 ((div_le_one hn).2 (by exact_mod_cast hkn))
      gcongr
      linarith [hi.2]
    · simp [hp n k (lt_of_not_ge hkn)]
  have hb := hBetween δ hδ
  rw [integral_sub (hIntA δ hδ) (hIntE δ hδ), integral_add (hIntA δ hδ) (hIntE δ hδ)] at hb
  rw [Real.dist_eq] at hnlo hnup ⊢
  have hnlo' := abs_lt.1 hnlo
  have hnup' := abs_lt.1 hnup
  rw [abs_lt]
  have hlowlim : ∫ x, (Ici c).indicator g x ∂m - ε <
      a n * ∑' k, jumpTerm p n
        (fun x => g x * ramp (c - δ) c x - C * cutoffError c δ x) k := by
    linarith [hb.2, hnlo'.1, herr]
  have hupplim : a n * ∑' k, jumpTerm p n
        (fun x => g x * ramp (c - δ) c x + C * cutoffError c δ x) k <
      ∫ x, (Ici c).indicator g x ∂m + ε := by
    linarith [hb.1, hnup'.2, herr]
  constructor <;> linarith

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def logRatio (x : ℝ) : ℝ := -dslope Real.log 1 x

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def logRatioSq (x : ℝ) : ℝ := -Real.log x * dslope Real.log 1 x

/-- Auxiliary result for Proposition 5.1. -/
public lemma logRatio_eq {x : ℝ} (hx : x ≠ 1) : logRatio x = Real.log x / (1 - x) := by
  rw [logRatio, dslope_of_ne _ hx, slope_def_field]
  simp only [Real.log_one, sub_zero]
  rw [show x - 1 = -(1 - x) by ring, div_neg, neg_neg]

/-- Auxiliary result for Proposition 5.1. -/
public lemma logRatioSq_eq {x : ℝ} (hx : x ≠ 1) :
    logRatioSq x = (Real.log x) ^ 2 / (1 - x) := by
  rw [logRatioSq, dslope_of_ne _ hx, slope_def_field]
  simp only [Real.log_one, sub_zero]
  rw [show x - 1 = -(1 - x) by ring, div_neg]
  ring

@[simp]
lemma logRatio_one : logRatio 1 = -1 := by
  simp [logRatio]

@[simp]
lemma logRatioSq_one : logRatioSq 1 = 0 := by simp [logRatioSq]

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuousOn_dslope_log : ContinuousOn (dslope Real.log 1) (Ioi 0) := by
  apply (continuousOn_dslope (Ioi_mem_nhds zero_lt_one)).2
  exact ⟨Real.continuousOn_log.mono fun x hx ↦ hx.ne',
    (Real.hasDerivAt_log one_ne_zero).differentiableAt⟩

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuousOn_logRatio : ContinuousOn logRatio (Ioi 0) :=
  continuousOn_dslope_log.neg

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuousOn_logRatioSq : ContinuousOn logRatioSq (Ioi 0) :=
  Real.continuousOn_log.mono (fun _ hx ↦ hx.ne') |>.neg |>.mul continuousOn_dslope_log

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def leftClip (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then g c * ramp 0 c x else g x

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuous_leftClip {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) : Continuous (leftClip c g) := by
  apply continuous_if_le continuous_id continuous_const
  · exact (continuous_const.mul (continuous_ramp hc)).continuousOn
  · exact hg.mono fun _ hx ↦ hc.trans_le hx
  · intro x hx
    simp only [id_eq] at hx
    rw [ramp_eq_one hc hx.ge, mul_one]
    exact congrArg g hx.symm

/-- Auxiliary result for Proposition 5.1. -/
public lemma leftClip_eq_right {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} {x : ℝ} (hx : c ≤ x) :
    leftClip c g x = g x := by
  by_cases h : x ≤ c
  · have heq : x = c := le_antisymm h hx
    subst x
    simp [leftClip, ramp_eq_one hc]
  · unfold leftClip
    split_ifs
    rfl

/-- Auxiliary result for Proposition 5.1. -/
public lemma leftClip_eq_left {c : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ c) :
    leftClip c g x = g c * ramp 0 c x := by
  unfold leftClip
  split_ifs; rfl

/-- Auxiliary result for Proposition 5.1. -/
public lemma abs_log_le_one {x : ℝ} (hx : x ∈ Icc (Real.exp (-1)) 1) :
    |Real.log x| ≤ 1 := by
  have h0 : 0 < x := (Real.exp_pos (-1)).trans_le hx.1
  have hneg : -1 ≤ Real.log x := by
    rw [← Real.log_exp (-1)]
    exact Real.log_le_log (Real.exp_pos (-1)) hx.1
  exact abs_le.2 ⟨hneg, (Real.log_nonpos h0.le hx.2).trans zero_le_one⟩

/-- Auxiliary result for Proposition 5.1. -/
public lemma norm_logRatio_le_three {x : ℝ} (hx : x ∈ Icc (Real.exp (-1)) 1) :
    ‖logRatio x‖ ≤ 3 := by
  have h0 : 0 < x := (Real.exp_pos (-1)).trans_le hx.1
  rcases eq_or_ne x 1 with rfl | hne
  · norm_num
  have h1 : x < 1 := lt_of_le_of_ne hx.2 hne
  rw [Real.norm_eq_abs, logRatio_eq hne, abs_div, abs_of_pos (sub_pos.2 h1)]
  calc
    |Real.log x| / (1 - x) = (1 - x)⁻¹ * |Real.log x| := by ring
    _ ≤ 3 := inv_mul_abs_log_le_three_of_ge h0 h1 hx.1

/-- Auxiliary result for Proposition 5.1. -/
public lemma logRatioSq_eq_mul {x : ℝ} : logRatioSq x = Real.log x * logRatio x := by
  rcases eq_or_ne x 1 with rfl | hne
  · simp
  · rw [logRatio_eq hne, logRatioSq_eq hne]
    ring

/-- Auxiliary result for Proposition 5.1. -/
public lemma norm_logRatioSq_le_three {x : ℝ} (hx : x ∈ Icc (Real.exp (-1)) 1) :
    ‖logRatioSq x‖ ≤ 3 := by
  rw [logRatioSq_eq_mul, norm_mul]
  have h1 := abs_log_le_one hx
  have h2 := norm_logRatio_le_three hx
  calc
    ‖Real.log x‖ * ‖logRatio x‖ ≤ 1 * 3 :=
      mul_le_mul (by simpa [Real.norm_eq_abs] using h1) h2 (norm_nonneg _) (by norm_num)
    _ = 3 := by norm_num

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def rightClip (g : ℝ → ℝ) (x : ℝ) : ℝ := if 1 ≤ x then g 1 else g x

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuousOn_rightClip {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) :
    ContinuousOn (rightClip g) (Ioi 0) := by
  unfold rightClip
  apply ContinuousOn.if
  · intro a ha
    have ha1 : a = 1 := by
      simpa only [frontier_Ici, mem_singleton_iff] using (show a ∈ frontier (Ici 1) from ha.2)
    subst a
    rfl
  · exact continuous_const.continuousOn
  · exact hg.mono inter_subset_left
/-- Auxiliary result for Proposition 5.1. -/
public lemma rightClip_eq_left {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 1) :
    rightClip g x = g x := by
  unfold rightClip
  split_ifs with h
  · exact congrArg g (le_antisymm h hx)
  · rfl

/-- Auxiliary result for Proposition 5.1. -/
public lemma rightClip_eq_right (g : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    rightClip g x = g 1 := by unfold rightClip; split_ifs; rfl

/-- Auxiliary definition for Proposition 5.1. -/
public noncomputable def bothClip (c : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  leftClip c (rightClip g)

/-- Auxiliary result for Proposition 5.1. -/
public lemma continuous_bothClip {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) : Continuous (bothClip c g) :=
  continuous_leftClip hc (continuousOn_rightClip hg)

/-- Auxiliary result for Proposition 5.1. -/
public lemma bothClip_eq_right {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc c 1) : bothClip c g x = g x := by
  rw [bothClip, leftClip_eq_right hc hx.1, rightClip_eq_left hx.2]

/-- Auxiliary result for Proposition 5.1. -/
public lemma norm_bothClip_le {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Icc c 1, ‖g x‖ ≤ C) (x : ℝ) : ‖bothClip c g x‖ ≤ C := by
  by_cases hxc : x ≤ c
  · rw [bothClip, leftClip_eq_left hxc, rightClip_eq_left hc1, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_right (by simpa using hg c ⟨le_rfl, hc1⟩)
      (ramp_nonneg _ _ _)).trans (by nlinarith [ramp_le_one 0 c x, hg c ⟨le_rfl, hc1⟩])
  · rw [bothClip, leftClip_eq_right hc (le_of_not_ge hxc)]
    by_cases hx1 : 1 ≤ x
    · rw [rightClip_eq_right _ hx1]
      exact hg 1 ⟨hc1, le_rfl⟩
    · rw [rightClip_eq_left (le_of_not_ge hx1)]
      exact hg x ⟨le_of_not_ge hxc, le_of_not_ge hx1⟩

/-- Auxiliary result for Proposition 5.1. -/
public lemma hasMoment_of_nonincreasing {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, n < k → p n k = 0) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ+) :
    HasMoment p n β := by
  unfold HasMoment
  calc
    ∑' k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ β) * p n k ≤
        ∑' k : ℕ+, ENNReal.ofReal ((n : ℝ) ^ β) * p n k := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : k ≤ n
      · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) hβ)) bot_le
      · simp [hp n k (lt_of_not_ge hk)]
    _ = ENNReal.ofReal ((n : ℝ) ^ β) := by rw [ENNReal.tsum_mul_left, (p n).tsum_coe, mul_one]
    _ < ⊤ := by simp

/-- Auxiliary result for Proposition 5.1. -/
public lemma jumpLaw_upward_eq_zero {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, n < k → p n k = 0) (n : ℕ+) (β : ℝ) :
    ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n = 0 := by
  rw [← lintegral_indicator measurableSet_Ici, jumpLaw,
    lintegral_map ((by fun_prop :
      Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (β * x)))).indicator
      measurableSet_Ici) (measurable_of_countable _), lintegral_countable']
  apply ENNReal.tsum_eq_zero.2
  intro k
  by_cases hk : k ≤ n
  · have hkn : (k : ℝ) / n ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hk)
    have hlog : Real.log k - Real.log n ≤ 0 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      exact Real.log_nonpos (by positivity) hkn
    rw [Set.indicator_of_notMem (by simp only [mem_Ici]; linarith), zero_mul]
  · have hz : (p n).toMeasure {k} = 0 := by
      rw [PMF.toMeasure_apply_singleton, hp n k (lt_of_not_ge hk)]
      simp
    simp [hz]

/-- Auxiliary result for Proposition 5.1. -/
public lemma upwardTailBound_of_nonincreasing {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    (hp : ∀ n k, n < k → p n k = 0) (β : ℝ) : UpwardTailBound p a β := by
  unfold UpwardTailBound
  simp only [jumpLaw_upward_eq_zero hp, mul_zero, limsup_const]
  exact ENNReal.zero_lt_top

/-- Auxiliary result for Proposition 5.1. -/
public lemma min_sq_le_min_abs (y : ℝ) : min 1 (y ^ 2) ≤ min 1 |y| := by
  by_cases h : |y| ≤ 1
  · have hs : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [min_eq_right h, min_eq_right hs]
    nlinarith [sq_abs y, abs_nonneg y]
  · have h' : 1 ≤ |y| := le_of_not_ge h
    have hs : 1 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [min_eq_left h', min_eq_left hs]

/-- Auxiliary result for Proposition 5.1. -/
public lemma logImage_min_sq_lt_top {m : Measure ℝ} [IsFiniteMeasure m] :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂logImage m < ⊤ := by
  apply lintegral_logImage_lt_top_of_bound (by fun_prop) (B := 3)
  intro x hx
  exact (mul_le_mul_of_nonneg_left (min_sq_le_min_abs (Real.log x))
    (inv_nonneg.2 (sub_nonneg.2 hx.2.le))).trans (by
      by_cases hxe : x < Real.exp (-1)
      · exact inv_mul_abs_log_le_three ⟨hx.1, hxe⟩
      · exact (mul_le_mul_of_nonneg_left (min_le_right 1 |Real.log x|)
          (inv_nonneg.2 (sub_nonneg.2 hx.2.le))).trans
          (inv_mul_abs_log_le_three_of_ge hx.1 hx.2 (le_of_not_gt hxe)))

/-- Auxiliary result for Proposition 5.1. -/
public lemma isLevyMeasure_logImage {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m {Real.exp (-1)} = 0) : IsLevyMeasure (logImage m) where
  zero := logImage_zero
  neg_one := logImage_singleton_of_neg (by norm_num) (by simpa using hm)
  one := logImage_singleton_of_pos zero_lt_one
  lintegral_lt_top := logImage_min_sq_lt_top

/-- Auxiliary result for Proposition 5.1. -/
public lemma jumpTerm_logPower {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, n < k → p n k = 0) (n k : ℕ+) {R : ℝ → ℝ} (q : ℕ)
    (hR : ∀ x ∈ Icc (Real.exp (-1)) 1, (1 - x) * R x = (Real.log x) ^ q) :
    jumpTerm p n ((Ici (Real.exp (-1))).indicator (bothClip (Real.exp (-1)) R)) k =
      (Icc (-1) 1).indicator (fun x => x ^ q) (Real.log k - Real.log n) * (p n k).toReal := by
  by_cases hk : k ≤ n
  · have hn : (0 : ℝ) < n := by positivity
    have hk0 : (0 : ℝ) < k := by positivity
    set x : ℝ := (k : ℝ) / n with hx
    have hx0 : 0 < x := div_pos hk0 hn
    have hx1 : x ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hk)
    have hlog : Real.log k - Real.log n = Real.log x := by
      rw [hx, Real.log_div hk0.ne' hn.ne']
    change (1 - x) * (Ici (Real.exp (-1))).indicator (bothClip (Real.exp (-1)) R) x *
      (p n k).toReal = (Icc (-1) 1).indicator (fun x => x ^ q) (Real.log k - Real.log n) *
        (p n k).toReal
    by_cases hcx : Real.exp (-1) ≤ x
    · have hxmem : x ∈ Icc (Real.exp (-1)) 1 := ⟨hcx, hx1⟩
      have hlog0 : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
      have hlog1 : -1 ≤ Real.log x := by
        rw [← Real.log_exp (-1)]
        exact Real.log_le_log (Real.exp_pos (-1)) hcx
      rw [Set.indicator_of_mem (show x ∈ Ici (Real.exp (-1)) from hcx),
        bothClip_eq_right (Real.exp_pos (-1)) hxmem,
        Set.indicator_of_mem (show Real.log k - Real.log n ∈ Icc (-1) 1 from
          ⟨by rw [hlog]; exact hlog1, by rw [hlog]; linarith⟩)]
      change (1 - x) * R x * (p n k).toReal = (Real.log k - Real.log n) ^ q *
        (p n k).toReal
      rw [hR x hxmem, hlog]
    · have hclt : x < Real.exp (-1) := lt_of_not_ge hcx
      have hlog1 : Real.log x < -1 := by
        rw [← Real.log_exp (-1)]
        exact Real.log_lt_log hx0 hclt
      rw [Set.indicator_of_notMem (show x ∉ Ici (Real.exp (-1)) from not_le_of_gt hclt),
        Set.indicator_of_notMem (fun hmem ↦ by
          have hmem' := hmem.1
          rw [hlog] at hmem'
          linarith)]
      ring
  · have hz : p n k = 0 := hp n k (lt_of_not_ge hk)
    unfold jumpTerm
    simp [hz]

/-- Auxiliary result for Proposition 5.1. -/
public lemma mul_logRatio {x : ℝ} (hx : x ∈ Icc (Real.exp (-1)) 1) :
    (1 - x) * logRatio x = Real.log x := by
  rcases eq_or_ne x 1 with rfl | hne
  · simp
  · rw [logRatio_eq hne]
    field_simp

/-- Auxiliary result for Proposition 5.1. -/
public lemma mul_logRatioSq {x : ℝ} (hx : x ∈ Icc (Real.exp (-1)) 1) :
    (1 - x) * logRatioSq x = (Real.log x) ^ 2 := by
  rcases eq_or_ne x 1 with rfl | hne
  · simp
  · rw [logRatioSq_eq hne]
    field_simp

/-- Auxiliary result for Proposition 5.1. -/
public lemma integral_cutoff_clip {m : Measure ℝ} [IsFiniteMeasure m] {R : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 0 ≤ C)
    (hR : ContinuousOn R (Ioi 0)) (hRnorm : ∀ x, ‖bothClip c R x‖ ≤ C)
    (hs : ∀ᵐ x ∂m, x ∈ Icc 0 1) :
    ∫ x, (Ici c).indicator (bothClip c R) x ∂m =
      ∫ x in Ico c 1, R x ∂m + R 1 * m.real {1} := by
  let G := (Ici c).indicator (bothClip c R)
  let F := fun x : ℝ => (Ico c 1).indicator R x + ({1} : Set ℝ).indicator (fun _ => R 1) x
  have hGnorm : ∀ x, ‖G x‖ ≤ C := by
    intro x
    by_cases hx : c ≤ x
    · change ‖(Ici c).indicator (bothClip c R) x‖ ≤ C
      rw [Set.indicator_of_mem (show x ∈ Ici c from hx)]
      exact hRnorm x
    · change ‖(Ici c).indicator (bothClip c R) x‖ ≤ C
      rw [Set.indicator_of_notMem (show x ∉ Ici c from hx), norm_zero]
      exact hC
  have hG : Integrable G m := ⟨(continuous_bothClip hc hR).measurable.indicator
    measurableSet_Ici |>.aestronglyMeasurable, .of_bounded (C := C) (ae_of_all _ hGnorm)⟩
  have hGF : G =ᵐ[m] F := by
    filter_upwards [hs] with x hx
    dsimp only [G, F]
    by_cases hx' : x ∈ Ico c 1
    · rw [Set.indicator_of_mem (show x ∈ Ici c from hx'.1),
        bothClip_eq_right hc ⟨hx'.1, hx'.2.le⟩]
      simp [hx', ne_of_lt hx'.2]
    · by_cases hx1 : x = 1
      · subst x
        rw [Set.indicator_of_mem (show (1 : ℝ) ∈ Ici c from hc1),
          bothClip_eq_right hc ⟨hc1, le_rfl⟩]
        simp [hx']
      · have hxc : x < c := by
          rcases lt_or_ge x c with h | h
          · exact h
          · exact False.elim (hx' ⟨h, lt_of_le_of_ne hx.2 hx1⟩)
        simp [not_le_of_gt hxc, hx', hx1]
  have hIco : Integrable ((Ico c 1).indicator R) m := by
    apply hG.indicator measurableSet_Ico |>.congr
    filter_upwards with x
    dsimp only [G]
    by_cases hx : x ∈ Ico c 1
    · rw [Set.indicator_of_mem (show x ∈ Ico c 1 from hx),
        Set.indicator_of_mem (show x ∈ Ici c from hx.1), bothClip_eq_right hc ⟨hx.1, hx.2.le⟩,
      Set.indicator_of_mem (show x ∈ Ico c 1 from hx)]
    · simp [hx]
  have hOne : Integrable (({1} : Set ℝ).indicator (fun _ => R 1)) m :=
    (integrable_const (R 1)).indicator (measurableSet_singleton 1)
  calc
    ∫ x, G x ∂m = ∫ x, F x ∂m := integral_congr_ae hGF
    _ = ∫ x in Ico c 1, R x ∂m + R 1 * m.real {1} := by
      dsimp only [F]
      rw [integral_add hIco hOne, integral_indicator measurableSet_Ico,
        integral_indicator (measurableSet_singleton 1), integral_singleton, smul_eq_mul]
      ring

/-- Auxiliary result for Proposition 5.1. -/
public lemma jumpLaw_first_eq_sum {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, n < k → p n k = 0) (n : ℕ+) :
    ∫ x in Icc (-1) 1, x ∂jumpLaw p n = ∑' k : ℕ+,
      jumpTerm p n ((Ici (Real.exp (-1))).indicator (bothClip (Real.exp (-1)) logRatio)) k := by
  rw [← integral_indicator measurableSet_Icc]
  rw [jumpLaw_integral_eq_tsum n
    (f := (Icc (-1) 1).indicator (fun x => x))
      (measurable_id.indicator measurableSet_Icc) 1 (fun k _ ↦ by
    by_cases h : Real.log k - Real.log n ∈ Icc (-1) 1
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs]
      exact abs_le.2 ⟨h.1, h.2.trans (by norm_num)⟩
    · rw [Set.indicator_of_notMem h, norm_zero]
      norm_num)]
  exact tsum_congr fun k ↦ by
    simpa only [pow_one] using (jumpTerm_logPower hp n k 1 (fun x hx ↦ by
      simpa using mul_logRatio hx)).symm

/-- Auxiliary result for Proposition 5.1. -/
public lemma jumpLaw_second_eq_sum {p : ℕ+ → PMF ℕ+}
    (hp : ∀ n k, n < k → p n k = 0) (n : ℕ+) :
    ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n = ∑' k : ℕ+,
      jumpTerm p n ((Ici (Real.exp (-1))).indicator (bothClip (Real.exp (-1)) logRatioSq)) k := by
  rw [← integral_indicator measurableSet_Icc]
  rw [jumpLaw_integral_eq_tsum n
    (f := (Icc (-1) 1).indicator (fun x => x ^ 2))
    ((measurable_id.pow_const 2).indicator measurableSet_Icc) 1 (fun k _ ↦ by
    by_cases h : Real.log k - Real.log n ∈ Icc (-1) 1
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨h.1, h.2.trans (by norm_num)⟩)
    · rw [Set.indicator_of_notMem h, norm_zero]
      norm_num)]
  exact tsum_congr fun k ↦ (jumpTerm_logPower hp n k 2 (fun _ hx ↦ mul_logRatioSq hx)).symm

/-- Auxiliary result for Proposition 5.1. -/
public lemma integral_logImage_logPower {m : Measure ℝ} {R : ℝ → ℝ}
    (q : ℕ) (hR : ∀ x ∈ Ico (Real.exp (-1)) 1, (Real.log x) ^ q / (1 - x) = R x) :
    ∫ x in Icc (-1) 1, x ^ q ∂logImage m = ∫ x in Ico (Real.exp (-1)) 1, R x ∂m := by
  rw [← integral_indicator measurableSet_Icc]
  rw [integral_logImage (f := (Icc (-1) 1).indicator (fun x => x ^ q))
    ((measurable_id.pow_const q).indicator measurableSet_Icc)]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  exact ae_of_all m fun x ↦ by
    by_cases hx : x ∈ Ioo 0 1
    · rw [Set.indicator_of_mem hx]
      by_cases hcx : Real.exp (-1) ≤ x
      · have hmem : x ∈ Ico (Real.exp (-1)) 1 := ⟨hcx, hx.2⟩
        have hl0 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
        have hl1 : -1 ≤ Real.log x := by
          rw [← Real.log_exp (-1)]
          exact Real.log_le_log (Real.exp_pos (-1)) hcx
        rw [Set.indicator_of_mem (show Real.log x ∈ Icc (-1) 1 from
          ⟨hl1, hl0.trans (by norm_num)⟩), Set.indicator_of_mem hmem]
        simpa only [div_eq_mul_inv, mul_comm] using hR x hmem
      · have hclt : x < Real.exp (-1) := lt_of_not_ge hcx
        have hl1 : Real.log x < -1 := by
          rw [← Real.log_exp (-1)]
          exact Real.log_lt_log hx.1 hclt
        rw [Set.indicator_of_notMem (by
          simp only [mem_Icc, not_and_or, not_le]
          exact Or.inl hl1), Set.indicator_of_notMem
          (show x ∉ Ico (Real.exp (-1)) 1 from fun hmem ↦ not_le_of_gt hclt hmem.1)]
        simp
    · rw [Set.indicator_of_notMem hx]
      have hx' : x ∉ Ico (Real.exp (-1)) 1 := by
        intro hmem
        exact hx ⟨(Real.exp_pos (-1)).trans_le hmem.1, hmem.2⟩
      rw [Set.indicator_of_notMem hx']

/-- Auxiliary result for Proposition 5.1. -/
public lemma a2_logImage {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {m : Measure ℝ}
    [IsFiniteMeasure m] (hscale : IsScale γ a) (_hm0 : m {0} = 0)
    (hmc : m {Real.exp (-1)} = 0) (hm : m (Icc 0 1)ᶜ = 0)
    (hp : ∀ n k, n < k → p n k = 0)
    (hWeak : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+, jumpTerm p n f k) atTop (𝓝 (∫ x, f x ∂m))) :
    A2 p a (logImage m) ((∫ x in Icc (-1) 1, x ∂logImage m) - m.real {1}) 0 := by
  have hs : ∀ᵐ x ∂m, x ∈ Icc 0 1 := by
    rw [ae_iff]
    exact hm
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hc1 : Real.exp (-1) ≤ 1 := (Real.exp_lt_one_iff.2 (by norm_num)).le
  have hg : Continuous (bothClip (Real.exp (-1)) logRatio) :=
    continuous_bothClip hc continuousOn_logRatio
  have hgSq : Continuous (bothClip (Real.exp (-1)) logRatioSq) :=
    continuous_bothClip hc continuousOn_logRatioSq
  have hnorm : ∀ x, ‖bothClip (Real.exp (-1)) logRatio x‖ ≤ 3 :=
    norm_bothClip_le hc hc1 (by norm_num) (fun x hx ↦ norm_logRatio_le_three hx)
  have hnormSq : ∀ x, ‖bothClip (Real.exp (-1)) logRatioSq x‖ ≤ 3 :=
    norm_bothClip_le hc hc1 (by norm_num) (fun x hx ↦ norm_logRatioSq_le_three hx)
  have hlim := tendsto_jump_sum_indicator (a := a) (m := m)
    (fun n ↦ hscale.pos n n.property) hp hWeak hg zero_lt_three hnorm hmc
  have hlimSq := tendsto_jump_sum_indicator (a := a) (m := m)
    (fun n ↦ hscale.pos n n.property) hp hWeak hgSq zero_lt_three hnormSq hmc
  have hdecomp := integral_cutoff_clip hc hc1 (by norm_num) continuousOn_logRatio hnorm hs
  have hdecompSq := integral_cutoff_clip hc hc1 (by norm_num) continuousOn_logRatioSq hnormSq hs
  have hpow : ∫ x in Icc (-1) 1, x ∂logImage m = ∫ x in Ico (Real.exp (-1)) 1,
      logRatio x ∂m := by
    simpa using integral_logImage_logPower (m := m) (R := logRatio) 1 (fun x hx ↦ by
      have hx1 : x ≠ 1 := ne_of_lt hx.2
      have hpos : 0 < x := hc.trans_le hx.1
      rw [logRatio_eq hx1, pow_one])
  have hpowSq : ∫ x in Icc (-1) 1, x ^ 2 ∂logImage m =
      ∫ x in Ico (Real.exp (-1)) 1, logRatioSq x ∂m :=
    integral_logImage_logPower 2 (fun x hx ↦ by
      rw [logRatioSq_eq (ne_of_lt hx.2)])
  constructor
  · have ht := hlim
    convert ht using 1
    · funext n
      rw [jumpLaw_first_eq_sum hp n]
    · rw [hdecomp, logRatio_one, hpow]
      congr 1; ring
  · convert hlimSq using 1
    · funext n
      rw [jumpLaw_second_eq_sum hp n]
    · rw [hdecompSq, logRatioSq_one, hpowSq]
      congr 1; ring

end

end SelfSimilarMarkovChains.Proposition5_1
