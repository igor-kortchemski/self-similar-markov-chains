/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.ApplicationStatements
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Proof of Lemma 5.3: large jumps of the scaled chain are negligible

If the rows of `p` have centered moments of order `P` of size `C * n ^ (P - 2 - δ)`, then
`n ^ 2` times the integral of `|exp x - 1| ^ q` over the jumps `|x| > 1` of the logarithmic jump
law tends to zero for `0 ≤ q ≤ P`. The key estimate bounds the scaled tail sums by the `P`-th
moment (`Lemma5_3.tendsto_scaled_tail_tsum`); the cases `q = 1` and `q = 2` give Lemma 5.3
under the zero-drift hypothesis (`lemma5_3_proof`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators
open SelfSimilarMarkovChains

namespace SelfSimilarMarkovChains.Lemma5_3

private lemma ratio_rpow_le {η x q P : ℝ} (hη : 0 < η) (hηx : η < x)
    (hqP : q ≤ P) : x ^ q ≤ η ^ (q - P) * x ^ P := by
  have hx : 0 < x := hη.trans hηx
  calc
    x ^ q = x ^ (q - P) * x ^ P := by rw [← Real.rpow_add hx]; ring_nf
    _ ≤ η ^ (q - P) * x ^ P :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hη hηx.le (sub_nonpos.mpr hqP))
        (Real.rpow_nonneg hx.le _)

private lemma scaled_ratio_rpow {n d P : ℝ} (hn : 0 < n) (hd : 0 ≤ d) :
    n ^ 2 * (d / n) ^ P = n ^ (2 - P) * d ^ P := by
  rw [Real.div_rpow hd hn.le, Real.rpow_sub hn]
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp

private lemma threshold_pos : 0 < 1 - Real.exp (-1 : ℝ) := by
  have h : Real.exp (-1 : ℝ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

private lemma threshold_le_exp_one : 1 - Real.exp (-1 : ℝ) ≤ Real.exp 1 - 1 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have he' : Real.exp (-1 : ℝ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  nlinarith [Real.exp_pos (-1 : ℝ)]

private lemma log_ratio_abs_lower {r : ℝ} (hr : 0 < r) (h : 1 < |Real.log r|) :
    1 - Real.exp (-1 : ℝ) < |r - 1| := by
  rcases le_total 0 (Real.log r) with hlog | hlog
  · rw [abs_of_nonneg hlog] at h
    have hr' : Real.exp 1 < r := by
      rw [← Real.exp_log hr]
      exact Real.exp_lt_exp.mpr h
    have hr1 : 1 < r := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    rw [abs_of_pos (sub_pos.mpr hr1)]
    exact lt_of_le_of_lt threshold_le_exp_one (sub_lt_sub_right hr' 1)
  · have hne : Real.log r ≠ 0 := by
      intro heq
      have hr1 : r = 1 := by
        calc
          r = Real.exp (Real.log r) := (Real.exp_log hr).symm
          _ = Real.exp 0 := congrArg Real.exp heq
          _ = 1 := Real.exp_zero
      rw [hr1, Real.log_one, abs_zero] at h
      norm_num at h
    have hlog' : Real.log r < -1 := by
      rw [abs_of_neg (hlog.lt_of_ne hne)] at h
      linarith
    have hr' : r < Real.exp (-1 : ℝ) := by
      rw [← Real.exp_log hr]
      exact Real.exp_lt_exp.mpr hlog'
    rw [abs_of_neg (sub_neg.mpr (hr'.trans (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num))))]
    simpa only [neg_sub] using sub_lt_sub_left hr' 1

private lemma real_tail_term_bound (n k : ℕ+) {η q P : ℝ} (hη : 0 < η) (hqP : q ≤ P)
    (h : η < |(k : ℝ) / n - 1|) :
    (n : ℝ) ^ 2 * |(k : ℝ) / n - 1| ^ q ≤
      η ^ (q - P) * (n : ℝ) ^ (2 - P) * |(k : ℝ) - n| ^ P := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hratio : |(k : ℝ) / n - 1| = |(k : ℝ) - n| / n := by
    rw [show (k : ℝ) / n - 1 = ((k : ℝ) - n) / n by field_simp,
      abs_div, abs_of_pos hn]
  calc
    (n : ℝ) ^ 2 * |(k : ℝ) / n - 1| ^ q ≤
        (n : ℝ) ^ 2 * (η ^ (q - P) * |(k : ℝ) / n - 1| ^ P) := by
      gcongr
      exact ratio_rpow_le hη h hqP
    _ = η ^ (q - P) * ((n : ℝ) ^ 2 * |(k : ℝ) / n - 1| ^ P) := by ring
    _ = η ^ (q - P) * (n : ℝ) ^ (2 - P) * |(k : ℝ) - n| ^ P := by
      rw [hratio, scaled_ratio_rpow hn (abs_nonneg _)]
      ring

private lemma tail_tsum_bound (p : ℕ+ → PMF ℕ+) {η δ C q P : ℝ} (hη : 0 < η)
    (hqP : q ≤ P)
    (hmoment : ∀ n : ℕ+,
      ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ))) (n : ℕ+) :
    ENNReal.ofReal ((n : ℝ) ^ 2) *
        (∑' k : ℕ+, if η < |(k : ℝ) / n - 1| then
          ENNReal.ofReal (|(k : ℝ) / n - 1| ^ q) * p n k else 0) ≤
      ENNReal.ofReal (η ^ (q - P) * C * (n : ℝ) ^ (-δ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hA : 0 ≤ η ^ (q - P) * (n : ℝ) ^ (2 - P) := by positivity
  calc
    ENNReal.ofReal ((n : ℝ) ^ 2) *
        (∑' k : ℕ+, if η < |(k : ℝ) / n - 1| then
          ENNReal.ofReal (|(k : ℝ) / n - 1| ^ q) * p n k else 0) =
      ∑' k : ℕ+, ENNReal.ofReal ((n : ℝ) ^ 2) *
        (if η < |(k : ℝ) / n - 1| then
          ENNReal.ofReal (|(k : ℝ) / n - 1| ^ q) * p n k else 0) :=
      ENNReal.tsum_mul_left.symm
    _ ≤ ∑' k : ℕ+, ENNReal.ofReal (η ^ (q - P) * (n : ℝ) ^ (2 - P)) *
        (ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases h : η < |(k : ℝ) / n - 1|
      · simp only [h, ite_true]
        calc
          ENNReal.ofReal ((n : ℝ) ^ 2) *
              (ENNReal.ofReal (|(k : ℝ) / n - 1| ^ q) * p n k) =
            ENNReal.ofReal ((n : ℝ) ^ 2 * |(k : ℝ) / n - 1| ^ q) * p n k := by
              rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
          _ ≤ ENNReal.ofReal (η ^ (q - P) * (n : ℝ) ^ (2 - P) *
              |(k : ℝ) - n| ^ P) * p n k := by
            exact mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (real_tail_term_bound n k hη hqP h)) (p n k)
          _ = ENNReal.ofReal (η ^ (q - P) * (n : ℝ) ^ (2 - P)) *
              (ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) := by
            rw [ENNReal.ofReal_mul hA]
            ring
      · simp [h]
    _ = ENNReal.ofReal (η ^ (q - P) * (n : ℝ) ^ (2 - P)) *
        ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (η ^ (q - P) * (n : ℝ) ^ (2 - P)) *
        ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ)) :=
      mul_le_mul_right (hmoment n) _
    _ = ENNReal.ofReal (η ^ (q - P) * C * (n : ℝ) ^ (-δ)) := by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      calc
        η ^ (q - P) * (n : ℝ) ^ (2 - P) * (C * (n : ℝ) ^ (P - 2 - δ)) =
            η ^ (q - P) * C *
              ((n : ℝ) ^ (2 - P) * (n : ℝ) ^ (P - 2 - δ)) := by ring
        _ = η ^ (q - P) * C * (n : ℝ) ^ (-δ) := by
          rw [← Real.rpow_add hn]
          ring_nf

/-- Scaled moments outside a fixed relative neighbourhood of one vanish. -/
lemma tendsto_scaled_tail_tsum (p : ℕ+ → PMF ℕ+) {η δ C q P : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) (_hC : 0 < C) (_hq : 0 ≤ q) (hqP : q ≤ P)
    (hmoment : ∀ n : ℕ+,
      ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ))) :
    Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
        (∑' k : ℕ+, if η < |(k : ℝ) / n - 1| then
          ENNReal.ofReal (|(k : ℝ) / n - 1| ^ q) * p n k else 0)) atTop (𝓝 0) := by
  have hntop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hr : Tendsto (fun n : ℕ+ => η ^ (q - P) * C * (n : ℝ) ^ (-δ))
      atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).comp hntop).const_mul (η ^ (q - P) * C)
    simpa only [mul_zero, Function.comp_apply] using h
  have henn : Tendsto (fun n : ℕ+ => ENNReal.ofReal (η ^ (q - P) * C *
      (n : ℝ) ^ (-δ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
    (fun _ => zero_le) (tail_tsum_bound p hη hqP hmoment)

private lemma lintegral_jumpLaw_eq_tsum {p : ℕ+ → PMF ℕ+} {n : ℕ+}
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x | 1 < |x|}, f x ∂jumpLaw p n =
      ∑' k : ℕ+, if 1 < |Real.log k - Real.log n| then
        f (Real.log k - Real.log n) * p n k else 0 := by
  have hS : MeasurableSet {x : ℝ | 1 < |x|} :=
    measurableSet_lt measurable_const (by fun_prop : Measurable fun x : ℝ => |x|)
  rw [← lintegral_indicator hS f, jumpLaw,
    lintegral_map (hf.indicator hS) (measurable_of_countable _), lintegral_countable']
  apply tsum_congr
  intro k
  by_cases h : 1 < |Real.log (k : ℝ) - Real.log (n : ℝ)| <;>
    simp [Set.indicator, h, PMF.toMeasure_apply_singleton]

private lemma tendsto_large_jump_rpow (p : ℕ+ → PMF ℕ+) {δ C q P : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hq : 0 ≤ q) (hqP : q ≤ P)
    (hmoment : ∀ n : ℕ+,
      ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ))) :
    Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in {x | 1 < |x|}, ENNReal.ofReal (|Real.exp x - 1| ^ q)
        ∂jumpLaw p n) atTop (𝓝 0) := by
  have hη := threshold_pos
  have hu := tendsto_scaled_tail_tsum p hη hδ hC hq hqP hmoment
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => zero_le)
  intro n
  dsimp only
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (|Real.exp x - 1| ^ q)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((Real.continuous_rpow_const hq).comp
        ((Real.continuous_exp.sub continuous_const).abs)).measurable)
  rw [lintegral_jumpLaw_eq_tsum hf]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hlog : 1 < |Real.log (k : ℝ) - Real.log (n : ℝ)|
  · have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hL : Real.log (k : ℝ) - Real.log (n : ℝ) = Real.log ((k : ℝ) / n) :=
      (Real.log_div hk.ne' hn.ne').symm
    have hratio : (0 : ℝ) < (k : ℝ) / n := div_pos hk hn
    have htail : 1 - Real.exp (-1 : ℝ) < |(k : ℝ) / n - 1| := by
      apply log_ratio_abs_lower hratio
      rwa [← hL]
    rw [hL] at hlog
    simp only [hL, Real.exp_log hratio, hlog, htail, ite_true, le_refl]
  · simp [hlog]

end SelfSimilarMarkovChains.Lemma5_3

namespace SelfSimilarMarkovChains

/-- Proof of Lemma 5.3. -/
theorem lemma5_3_proof {p : ℕ+ → PMF ℕ+} : Lemma5_3 p := by
  intro c s P hzd
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := hzd.moment
  constructor
  · have h := Lemma5_3.tendsto_large_jump_rpow p (q := 1) (P := P)
      hδ hC zero_le_one (by linarith [hzd.order]) hmoment
    simpa only [Real.rpow_one] using h
  · have h := Lemma5_3.tendsto_large_jump_rpow p (q := 2) (P := P)
      hδ hC (by norm_num) (by linarith [hzd.order]) hmoment
    simpa only [Real.rpow_two, sq_abs] using h

end SelfSimilarMarkovChains
