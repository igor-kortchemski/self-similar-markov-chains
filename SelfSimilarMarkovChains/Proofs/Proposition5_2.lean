/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Results.Lemma5_3
public import SelfSimilarMarkovChains.Results.Lemma5_4
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Helpers for the proof of Proposition 5.2 -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators

namespace SelfSimilarMarkovChains.Proposition5_2

private lemma exp_log_sub (n k : ℕ+) :
    Real.exp (Real.log k - Real.log n) - 1 = ((k : ℝ) - n) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
  rw [Real.exp_sub, Real.exp_log hk, Real.exp_log hn]
  field_simp

private lemma moment_ne_top {p : ℕ+ → PMF ℕ+} {P C δ : ℝ} (n : ℕ+)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ))) :
    ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm

private lemma summable_first_moment (q : PMF ℕ+) (n P : ℝ) (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * q k ≠ ⊤) :
    Summable (fun k : ℕ+ => ((k : ℝ) - n) * (q k).toReal) := by
  have h₂ := summable_second_moment q n P hP hm
  have hq : Summable (fun k : ℕ+ => (q k).toReal) := by
    apply ENNReal.summable_toReal
    simp
  have habs : Summable (fun k : ℕ+ => |(k : ℝ) - n| * (q k).toReal) := by
    apply (hq.add h₂).of_nonneg_of_le
    · intro k
      positivity
    · intro k
      have hd : |(k : ℝ) - n| ≤ 1 + ((k : ℝ) - n) ^ 2 := by
        rcases le_total |(k : ℝ) - n| 1 with hk | hk
        · nlinarith [sq_nonneg ((k : ℝ) - n)]
        · rw [← sq_abs]
          nlinarith [abs_nonneg ((k : ℝ) - n)]
      simpa [add_mul] using
        mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (q k).toReal)
  apply Summable.of_norm
  convert habs using 1
  ext k
  simp only [norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (q k).toReal)]

private lemma integrable_pmf_of_summable {q : PMF ℕ+} {f : ℕ+ → ℝ}
    (h : Summable (fun k => ‖f k‖ * (q k).toReal)) : Integrable f q.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have heq : ∀ k : ℕ+, ‖f k‖ₑ * q.toMeasure {k} =
      ENNReal.ofReal (‖f k‖ * (q k).toReal) := by
    intro k
    rw [q.toMeasure_apply_singleton k (measurableSet_singleton k)]
    calc
      ‖f k‖ₑ * q k = ENNReal.ofReal ‖f k‖ * ENNReal.ofReal (q k).toReal := by
        rw [ENNReal.ofReal_toReal (q.apply_ne_top k), ofReal_norm]
      _ = ENNReal.ofReal (‖f k‖ * (q k).toReal) :=
        (ENNReal.ofReal_mul (norm_nonneg _)).symm
  simp_rw [heq]
  exact h.tsum_ofReal_lt_top

private lemma integrable_jumpLaw_of_summable (p : ℕ+ → PMF ℕ+) (n : ℕ+) (f : ℝ → ℝ)
    (hf : Measurable f)
    (h : Summable (fun k : ℕ+ => ‖f (Real.log k - Real.log n)‖ * (p n k).toReal)) :
    Integrable f (jumpLaw p n) := by
  have hi : Integrable (fun k : ℕ+ => f (Real.log k - Real.log n)) (p n).toMeasure :=
    integrable_pmf_of_summable h
  rw [jumpLaw, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
  exact hi

private lemma integral_jumpLaw_eq_tsum (p : ℕ+ → PMF ℕ+) (n : ℕ+) (f : ℝ → ℝ)
    (hf : Measurable f) (hi : Integrable f (jumpLaw p n)) :
    ∫ x, f x ∂jumpLaw p n =
      ∑' k : ℕ+, f (Real.log k - Real.log n) * (p n k).toReal := by
  have hcomp : Integrable (fun k : ℕ+ => f (Real.log k - Real.log n)) (p n).toMeasure := by
    have hmap := (integrable_map_measure hf.aestronglyMeasurable
      (f := fun k : ℕ+ => Real.log k - Real.log n) (μ := (p n).toMeasure)
      (g := f) (by fun_prop)).1 (by simpa only [jumpLaw] using hi)
    simpa only [Function.comp_def] using hmap
  rw [jumpLaw, integral_map (by fun_prop) hf.aestronglyMeasurable,
    PMF.integral_eq_tsum _ _ hcomp]
  apply tsum_congr
  intro k
  rw [smul_eq_mul, mul_comm]

private lemma integrable_indicator_jumpLaw (p : ℕ+ → PMF ℕ+) (n : ℕ+) (f : ℝ → ℝ)
    (hf : Measurable f) (s : Set ℝ) (hs : MeasurableSet s) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) : Integrable (s.indicator f) (jumpLaw p n) := by
  let _ : IsProbabilityMeasure (jumpLaw p n) := by
    unfold jumpLaw
    infer_instance
  refine Integrable.of_bound (hf.indicator hs).aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · simpa [Set.indicator_of_mem hx] using hC x hx
  · simp [Set.indicator_of_notMem hx, hC₀]

private lemma setIntegral_jumpLaw_eq_tsum (p : ℕ+ → PMF ℕ+) (n : ℕ+) (f : ℝ → ℝ)
    (hf : Measurable f) (s : Set ℝ) (hs : MeasurableSet s) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ∫ x in s, f x ∂jumpLaw p n =
      ∑' k : ℕ+, s.indicator f (Real.log k - Real.log n) * (p n k).toReal := by
  rw [← integral_indicator hs]
  rw [integral_jumpLaw_eq_tsum p n _ (hf.indicator hs)
    (integrable_indicator_jumpLaw p n f hf s hs hC₀ hC)]

private lemma tendsto_scaled_setIntegral_of_lintegral (p : ℕ+ → PMF ℕ+) (s : Set ℝ)
    (f : ℝ → ℝ)
    (h : Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in s, ENNReal.ofReal |f x| ∂jumpLaw p n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x in s, f x ∂jumpLaw p n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
  · intro n
    positivity
  · intro n
    calc
      ‖(n : ℝ) ^ 2 * ∫ x in s, f x ∂jumpLaw p n‖ =
          (n : ℝ) ^ 2 * ‖∫ x in s, f x ∂jumpLaw p n‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
      _ ≤ (n : ℝ) ^ 2 * (∫⁻ x in s, ENNReal.ofReal |f x| ∂jumpLaw p n).toReal := by
        gcongr
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_lintegral_norm (μ := (jumpLaw p n).restrict s) f)
      _ = (ENNReal.ofReal ((n : ℝ) ^ 2) *
          ∫⁻ x in s, ENNReal.ofReal |f x| ∂jumpLaw p n).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg (n : ℝ))]


private lemma integrable_exp_sub_one (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ} (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    Integrable (fun x : ℝ => Real.exp x - 1) (jumpLaw p n) := by
  apply integrable_jumpLaw_of_summable p n _ (by fun_prop)
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h := (summable_first_moment (p n) n P hP hm).abs.div_const (n : ℝ)
  convert h using 1
  ext k
  simp only [exp_log_sub, Real.norm_eq_abs, abs_div, abs_of_pos hn, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p n k).toReal)]
  ring

private lemma integrable_exp_sub_one_sq (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    Integrable (fun x : ℝ => (Real.exp x - 1) ^ 2) (jumpLaw p n) := by
  apply integrable_jumpLaw_of_summable p n _ (by fun_prop)
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h := (summable_second_moment (p n) n P hP hm).abs.div_const ((n : ℝ) ^ 2)
  convert h using 1
  ext k
  simp only [exp_log_sub, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p n k).toReal), div_pow,
    abs_of_nonneg (sq_nonneg (n : ℝ))]
  ring

private lemma scaled_integral_exp_sub_one (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    (n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ∂jumpLaw p n =
      (n : ℝ) * ∑' k : ℕ+, ((k : ℝ) - n) * (p n k).toReal := by
  rw [integral_jumpLaw_eq_tsum p n _ (by fun_prop) (integrable_exp_sub_one p n hP hm)]
  simp_rw [exp_log_sub]
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have ht : (∑' k : ℕ+, (((k : ℝ) - n) / n) * (p n k).toReal) =
      (∑' k : ℕ+, ((k : ℝ) - n) * (p n k).toReal) / n := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    ring
  rw [ht]
  field_simp

private lemma scaled_integral_exp_sub_one_sq (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    (n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ^ 2 ∂jumpLaw p n =
      ∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal := by
  rw [integral_jumpLaw_eq_tsum p n _ (by fun_prop) (integrable_exp_sub_one_sq p n hP hm)]
  simp_rw [exp_log_sub, div_pow]
  have hn : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have ht : (∑' k : ℕ+, (((k : ℝ) - n) ^ 2 / n ^ 2) * (p n k).toReal) =
      (∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal) / n ^ 2 := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    ring
  rw [ht]
  field_simp

private lemma tendsto_full_exp_sub_one {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ∂jumpLaw p n)
      atTop (𝓝 c) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  have heq : ∀ n : ℕ+, (n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ∂jumpLaw p n =
      (n : ℝ) * ∑' k : ℕ+, ((k : ℝ) - n) * (p n k).toReal := by
    intro n
    exact scaled_integral_exp_sub_one p n h.order (moment_ne_top n (hm n))
  simp_rw [heq]
  exact h.mean

private lemma tendsto_full_exp_sub_one_sq {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ^ 2 ∂jumpLaw p n)
      atTop (𝓝 (s ^ 2)) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  have heq : ∀ n : ℕ+, (n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ^ 2 ∂jumpLaw p n =
      ∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal := by
    intro n
    exact scaled_integral_exp_sub_one_sq p n h.order (moment_ne_top n (hm n))
  simp_rw [heq]
  exact h.variance

private lemma outside_one_eq_compl : {x : ℝ | 1 < |x|} = (Icc (-1) 1)ᶜ := by
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, mem_Icc, ← abs_le, not_le]

private lemma full_exp_sub_one_decomposition (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    ∫ x, (Real.exp x - 1) ∂jumpLaw p n =
      (∫ x in Icc (-1) 1, (Real.exp x - 1) ∂jumpLaw p n) +
        ∫ x in {x : ℝ | 1 < |x|}, (Real.exp x - 1) ∂jumpLaw p n := by
  rw [outside_one_eq_compl]
  exact (integral_add_compl measurableSet_Icc (integrable_exp_sub_one p n hP hm)).symm

private lemma full_exp_sub_one_sq_decomposition (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    ∫ x, (Real.exp x - 1) ^ 2 ∂jumpLaw p n =
      (∫ x in Icc (-1) 1, (Real.exp x - 1) ^ 2 ∂jumpLaw p n) +
        ∫ x in {x : ℝ | 1 < |x|}, (Real.exp x - 1) ^ 2 ∂jumpLaw p n := by
  rw [outside_one_eq_compl]
  exact (integral_add_compl measurableSet_Icc (integrable_exp_sub_one_sq p n hP hm)).symm

private lemma tendsto_truncated_exp_sub_one {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in Icc (-1) 1, (Real.exp x - 1) ∂jumpLaw p n) atTop (𝓝 c) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  have htail : Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in {x : ℝ | 1 < |x|}, (Real.exp x - 1) ∂jumpLaw p n) atTop (𝓝 0) :=
    tendsto_scaled_setIntegral_of_lintegral p _ _ ((lemma5_3 c s P h).1)
  have heq : ∀ n : ℕ+, (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, (Real.exp x - 1) ∂jumpLaw p n =
      ((n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ∂jumpLaw p n) -
        (n : ℝ) ^ 2 * ∫ x in {x : ℝ | 1 < |x|}, (Real.exp x - 1) ∂jumpLaw p n := by
    intro n
    rw [full_exp_sub_one_decomposition p n h.order (moment_ne_top n (hm n))]
    ring
  simp_rw [heq]
  simpa using (tendsto_full_exp_sub_one h).sub htail

private lemma tendsto_truncated_exp_sub_one_sq {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in Icc (-1) 1, (Real.exp x - 1) ^ 2 ∂jumpLaw p n) atTop (𝓝 (s ^ 2)) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  have htail : Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in {x : ℝ | 1 < |x|}, (Real.exp x - 1) ^ 2 ∂jumpLaw p n) atTop (𝓝 0) :=
    tendsto_scaled_setIntegral_of_lintegral p _ _ (by
      simpa only [abs_sq] using (lemma5_3 c s P h).2)
  have heq : ∀ n : ℕ+,
      (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, (Real.exp x - 1) ^ 2 ∂jumpLaw p n =
      ((n : ℝ) ^ 2 * ∫ x, (Real.exp x - 1) ^ 2 ∂jumpLaw p n) -
        (n : ℝ) ^ 2 * ∫ x in {x : ℝ | 1 < |x|}, (Real.exp x - 1) ^ 2 ∂jumpLaw p n := by
    intro n
    rw [full_exp_sub_one_sq_decomposition p n h.order (moment_ne_top n (hm n))]
    ring
  simp_rw [heq]
  simpa using (tendsto_full_exp_sub_one_sq h).sub htail


private lemma relative_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → ε ≤ |Real.log r| → η < |r - 1| := by
  have he : 1 < Real.exp ε := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hε
  have heneg : Real.exp (-ε) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos hε)
  refine ⟨min ((Real.exp ε - 1) / 2) ((1 - Real.exp (-ε)) / 2), by positivity, ?_⟩
  intro r hr h
  have hexp : Real.exp (Real.log r) = r := Real.exp_log hr
  rcases le_total 0 (Real.log r) with hx | hx
  · have hxε : ε ≤ Real.log r := by simpa [abs_of_nonneg hx] using h
    have hre : Real.exp ε ≤ r := by
      rw [← hexp]
      exact Real.exp_le_exp.mpr hxε
    have hr1 : 1 ≤ r := he.le.trans hre
    rw [abs_of_nonneg (sub_nonneg.mpr hr1)]
    exact (min_le_left _ _).trans_lt
      ((half_lt_self (sub_pos.mpr he)).trans_le (sub_le_sub_right hre 1))
  · have hxε : Real.log r ≤ -ε := by
      rw [abs_of_nonpos hx] at h
      linarith
    have hre : r ≤ Real.exp (-ε) := by
      rw [← hexp]
      exact Real.exp_le_exp.mpr hxε
    have hr1 : r ≤ 1 := hre.trans heneg.le
    rw [abs_of_nonpos (sub_nonpos.mpr hr1), neg_sub]
    exact (min_le_right _ _).trans_lt
      ((half_lt_self (sub_pos.mpr heneg)).trans_le (sub_le_sub_left hre 1))

private lemma log_ratio_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ n k : ℕ+, ε ≤ |Real.log k - Real.log n| →
      η < |(k : ℝ) / n - 1| := by
  obtain ⟨η, hη, h⟩ := relative_threshold hε
  refine ⟨η, hη, fun n k hk => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast k.pos
  apply h ((k : ℝ) / n) (div_pos hkpos hn)
  rwa [Real.log_div hkpos.ne' hn.ne']

private lemma tendsto_scaled_log_tail (p : ℕ+ → PMF ℕ+) {ε δ C P : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) (hP : 2 < P)
    (hmoment : ∀ n : ℕ+,
      ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ))) :
    Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      jumpLaw p n {x : ℝ | ε ≤ |x|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hηlog⟩ := log_ratio_threshold hε
  have hbase := Lemma5_3.tendsto_scaled_tail_tsum p (q := 0) (P := P)
    hη hδ hC (by norm_num) (by linarith) hmoment
  simp only [Real.rpow_zero] at hbase
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase
  · intro n
    exact zero_le
  · intro n
    dsimp only
    have hS : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
    rw [← setLIntegral_one {x : ℝ | ε ≤ |x|},
      jumpLaw_integral p n (fun _ => 1) measurable_const _ hS]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : ε ≤ |Real.log k - Real.log n|
    · have ht := hηlog n k hk
      simp [Set.indicator, hk, ht]
    · simp [Set.indicator, hk]


private lemma limsup_const_mul_ne_top {α : Type*} {l : Filter α} {u : α → ℝ≥0∞}
    {a : ℝ≥0∞} (ha : a ≠ ⊤) : limsup (fun x => a * u x) l = a * limsup u l := by
  by_cases ha₀ : a = 0
  · simp_rw [ha₀, zero_mul, ← ENNReal.bot_eq_zero]
    exact limsup_const_bot
  let iso := (ENNReal.mul_right_strictMono ha₀ ha).orderIsoOfSurjective _ fun x =>
    ⟨a⁻¹ * x, ENNReal.mul_inv_cancel_left ha₀ ha⟩
  exact iso.limsup_apply.symm

private lemma tendsto_scaled_integral_of_cubic_bound {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) (e : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ x ∈ Icc (-1) 1, |e x| ≤ K * |x| ^ 3) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, e x ∂jumpLaw p n)
      atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := h.moment
  let E : ℕ+ → ℝ≥0∞ := fun n => ENNReal.ofReal ((n : ℝ) ^ 2) *
    ∫⁻ x in Icc (-1) 1, ENNReal.ofReal |e x| ∂jumpLaw p n
  let small : ℝ → ℕ+ → ℝ≥0∞ := fun ε n => ENNReal.ofReal ((n : ℝ) ^ 2) *
    ∫⁻ x in {x : ℝ | |x| < ε}, ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n
  let mass : ℝ → ℕ+ → ℝ≥0∞ := fun ε n => ENNReal.ofReal ((n : ℝ) ^ 2) *
    jumpLaw p n {x : ℝ | ε ≤ |x|}
  have hsmall : Tendsto (fun ε => limsup (small ε) atTop) (𝓝[>] 0) (𝓝 0) := by
    exact lemma5_4 c s P h
  have hmass : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Tendsto (mass ε) atTop (𝓝 0) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact tendsto_scaled_log_tail p hε hδ hC h.order hmoment
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      limsup E atTop ≤ ENNReal.ofReal K * limsup (small ε) atTop := by
    filter_upwards [hmass] with ε hmassε
    have hpoint : ∀ n : ℕ+, E n ≤
        (ENNReal.ofReal K * small ε n) + ENNReal.ofReal K * mass ε n := by
      intro n
      let A := Icc (-1 : ℝ) 1 ∩ {x : ℝ | |x| < ε}
      let B := Icc (-1 : ℝ) 1 ∩ {x : ℝ | |x| < ε}ᶜ
      have hU : Icc (-1 : ℝ) 1 = A ∪ B := by
        dsimp [A, B]
        exact (inter_union_compl _ _).symm
      have hA : (∫⁻ x in A, ENNReal.ofReal |e x| ∂jumpLaw p n) ≤
          ENNReal.ofReal K * ∫⁻ x in {x : ℝ | |x| < ε},
            ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n := by
        calc
          (∫⁻ x in A, ENNReal.ofReal |e x| ∂jumpLaw p n) ≤
              ∫⁻ x in A, ENNReal.ofReal K * ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n := by
            have hAmeas : MeasurableSet A := measurableSet_Icc.inter
              (measurableSet_lt (by fun_prop) measurable_const)
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem hAmeas] with x hx
            rw [← ENNReal.ofReal_mul hK]
            exact ENNReal.ofReal_le_ofReal (he x hx.1)
          _ ≤ ∫⁻ x in {x : ℝ | |x| < ε},
              ENNReal.ofReal K * ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n :=
            lintegral_mono_set inter_subset_right
          _ ≤ ENNReal.ofReal K * ∫⁻ x in {x : ℝ | |x| < ε},
              ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
      have hB : (∫⁻ x in B, ENNReal.ofReal |e x| ∂jumpLaw p n) ≤
          ENNReal.ofReal K * jumpLaw p n {x : ℝ | ε ≤ |x|} := by
        have hx : ∀ x ∈ B, |e x| ≤ K := by
          intro x hxB
          have hxIcc := hxB.1
          change -1 ≤ x ∧ x ≤ 1 at hxIcc
          have hxc : |x| ≤ 1 := abs_le.mpr hxIcc
          calc
            |e x| ≤ K * |x| ^ 3 := he x hxB.1
            _ ≤ K * 1 := by
              gcongr
              exact pow_le_one₀ (abs_nonneg x) hxc
            _ = K := mul_one K
        calc
          (∫⁻ x in B, ENNReal.ofReal |e x| ∂jumpLaw p n) ≤
              ∫⁻ _x in B, ENNReal.ofReal K ∂jumpLaw p n := by
            have hBmeas : MeasurableSet B := measurableSet_Icc.inter
              (measurableSet_lt (by fun_prop) measurable_const).compl
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem hBmeas] with x hxB
            exact ENNReal.ofReal_le_ofReal (hx x hxB)
          _ = ENNReal.ofReal K * jumpLaw p n B := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal K * jumpLaw p n {x : ℝ | ε ≤ |x|} := by
            gcongr
            intro x hxB
            have hx : x ∈ {x : ℝ | |x| < ε}ᶜ := hxB.2
            simpa only [mem_compl_iff, mem_ofPred_eq, not_lt] using hx
      calc
        E n = ENNReal.ofReal ((n : ℝ) ^ 2) *
            ∫⁻ x in A ∪ B, ENNReal.ofReal |e x| ∂jumpLaw p n := by rw [← hU]
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) *
            ((∫⁻ x in A, ENNReal.ofReal |e x| ∂jumpLaw p n) +
              ∫⁻ x in B, ENNReal.ofReal |e x| ∂jumpLaw p n) := by
          gcongr
          exact lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) *
            ((ENNReal.ofReal K * ∫⁻ x in {x : ℝ | |x| < ε},
                ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n) +
              ENNReal.ofReal K * jumpLaw p n {x : ℝ | ε ≤ |x|}) := by gcongr
        _ = (ENNReal.ofReal K * small ε n) + ENNReal.ofReal K * mass ε n := by
          dsimp [small, mass]
          ring
    have hmassK : Tendsto (fun n => ENNReal.ofReal K * mass ε n) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hmassε (Or.inr ENNReal.ofReal_ne_top))
    calc
      limsup E atTop ≤ limsup (fun n =>
          (ENNReal.ofReal K * small ε n) + ENNReal.ofReal K * mass ε n) atTop :=
        limsup_le_limsup (.of_forall hpoint)
      _ = limsup (fun n => ENNReal.ofReal K * small ε n) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero hmassK _
      _ = ENNReal.ofReal K * limsup (small ε) atTop :=
        limsup_const_mul_ne_top ENNReal.ofReal_ne_top
  have hv : Tendsto (fun ε => ENNReal.ofReal K * limsup (small ε) atTop)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hsmall (Or.inr ENNReal.ofReal_ne_top))
  have hzero : limsup E atTop ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hv hE
  have hEzero : Tendsto E atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hzero
  exact tendsto_scaled_setIntegral_of_lintegral p _ _ hEzero


private lemma exp_remainder_three_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ 3 * |x| ^ 3 := by
  calc
    |Real.exp x - 1 - x - x ^ 2 / 2| =
        |Real.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial| := by
      congr 1
      norm_num [Finset.sum_range_succ, Nat.factorial]
      ring
    _ ≤ |x| ^ 3 * (Nat.succ 3 / (Nat.factorial 3 * 3)) := Real.exp_bound hx (by norm_num)
    _ ≤ 3 * |x| ^ 3 := by
      norm_num [Nat.factorial]
      nlinarith [pow_nonneg (abs_nonneg x) 3]

private lemma exp_sq_remainder_bound {x : ℝ} (hx : |x| ≤ 1) :
    |(Real.exp x - 1) ^ 2 - x ^ 2| ≤ 3 * |x| ^ 3 := by
  have hyx := Real.abs_exp_sub_one_sub_id_le hx
  have hy := Real.abs_exp_sub_one_le hx
  have hsum : |Real.exp x - 1 + x| ≤ 3 * |x| := by
    calc
      |Real.exp x - 1 + x| ≤ |Real.exp x - 1| + |x| := abs_add_le _ _
      _ ≤ 2 * |x| + |x| := add_le_add hy le_rfl
      _ = 3 * |x| := by ring
  calc
    |(Real.exp x - 1) ^ 2 - x ^ 2| =
        |(Real.exp x - 1 - x) * (Real.exp x - 1 + x)| := by congr 1 ; ring
    _ = |Real.exp x - 1 - x| * |Real.exp x - 1 + x| := abs_mul _ _
    _ ≤ x ^ 2 * (3 * |x|) := by
      apply mul_le_mul hyx hsum (abs_nonneg _) (sq_nonneg _)
    _ = 3 * |x| ^ 3 := by rw [← sq_abs]; ring

private lemma integrableOn_jumpLaw_of_bound (p : ℕ+ → PMF ℕ+) (n : ℕ+) (f : ℝ → ℝ)
    (hf : Measurable f) (s : Set ℝ) (hs : MeasurableSet s) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) : IntegrableOn f s (jumpLaw p n) := by
  rw [← integrable_indicator_iff hs]
  exact integrable_indicator_jumpLaw p n f hf s hs hC₀ hC

private lemma integrableOn_id_jumpLaw (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    IntegrableOn (fun x : ℝ => x) (Icc (-1) 1) (jumpLaw p n) := by
  apply integrableOn_jumpLaw_of_bound p n _ (by fun_prop) _ measurableSet_Icc zero_le_one
  intro x hx
  change -1 ≤ x ∧ x ≤ 1 at hx
  simpa only [Real.norm_eq_abs] using abs_le.mpr hx

private lemma integrableOn_sq_jumpLaw (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    IntegrableOn (fun x : ℝ => x ^ 2) (Icc (-1) 1) (jumpLaw p n) := by
  apply integrableOn_jumpLaw_of_bound p n _ (by fun_prop) _ measurableSet_Icc zero_le_one
  intro x hx
  change -1 ≤ x ∧ x ≤ 1 at hx
  rw [Real.norm_eq_abs, abs_sq]
  nlinarith [sq_nonneg x]

private lemma tendsto_first_remainder {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in Icc (-1) 1, (Real.exp x - 1 - x - x ^ 2 / 2) ∂jumpLaw p n) atTop (𝓝 0) := by
  apply tendsto_scaled_integral_of_cubic_bound h _ (by norm_num : (0 : ℝ) ≤ 3)
  intro x hx
  change -1 ≤ x ∧ x ≤ 1 at hx
  exact exp_remainder_three_bound (abs_le.mpr hx)

private lemma tendsto_second_remainder {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in Icc (-1) 1, ((Real.exp x - 1) ^ 2 - x ^ 2) ∂jumpLaw p n) atTop (𝓝 0) := by
  apply tendsto_scaled_integral_of_cubic_bound h _ (by norm_num : (0 : ℝ) ≤ 3)
  intro x hx
  change -1 ≤ x ∧ x ≤ 1 at hx
  exact exp_sq_remainder_bound (abs_le.mpr hx)

private lemma first_remainder_integral (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    (∫ x in Icc (-1) 1, (Real.exp x - 1 - x - x ^ 2 / 2) ∂jumpLaw p n) =
      ((∫ x in Icc (-1) 1, (Real.exp x - 1 - x) ∂jumpLaw p n) -
        (1 / 2 : ℝ) * ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp x - 1 - x) (Icc (-1) 1) (jumpLaw p n) :=
    (integrable_exp_sub_one p n hP hm).restrict.sub (integrableOn_id_jumpLaw p n)
  have hpow := (integrableOn_sq_jumpLaw p n).const_mul (1 / 2 : ℝ)
  convert integral_sub hi hpow using 1
  · congr 1
    funext x
    ring
  · rw [integral_const_mul]

private lemma first_exp_sub_id_integral (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    (∫ x in Icc (-1) 1, (Real.exp x - 1 - x) ∂jumpLaw p n) =
      ((∫ x in Icc (-1) 1, (Real.exp x - 1) ∂jumpLaw p n) -
        ∫ x in Icc (-1) 1, x ∂jumpLaw p n) := by
  exact integral_sub (integrable_exp_sub_one p n hP hm).restrict (integrableOn_id_jumpLaw p n)

private lemma second_remainder_integral (p : ℕ+ → PMF ℕ+) (n : ℕ+) {P : ℝ}
    (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≠ ⊤) :
    (∫ x in Icc (-1) 1, ((Real.exp x - 1) ^ 2 - x ^ 2) ∂jumpLaw p n) =
      ((∫ x in Icc (-1) 1, (Real.exp x - 1) ^ 2 ∂jumpLaw p n) -
        ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n) := by
  exact integral_sub (integrable_exp_sub_one_sq p n hP hm).restrict
    (integrableOn_sq_jumpLaw p n)

private lemma a2_zero_drift {p : ℕ+ → PMF ℕ+} {c s P : ℝ} (h : ZeroDrift p c s P) :
    A2 p square 0 ((2 * c - s ^ 2) / 2) s := by
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := h.moment
  have hV : Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n)
      atTop (𝓝 (s ^ 2)) := by
    have heq : ∀ n : ℕ+, (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n =
        ((n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, (Real.exp x - 1) ^ 2 ∂jumpLaw p n) -
          (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, ((Real.exp x - 1) ^ 2 - x ^ 2) ∂jumpLaw p n := by
      intro n
      rw [second_remainder_integral p n h.order (moment_ne_top n (hmoment n))]
      ring
    simp_rw [heq]
    simpa using (tendsto_truncated_exp_sub_one_sq h).sub (tendsto_second_remainder h)
  have hmix : Tendsto (fun n : ℕ+ =>
      ((n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ∂jumpLaw p n) +
        ((n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n) / 2) atTop (𝓝 c) := by
    have heq : ∀ n : ℕ+,
        ((n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ∂jumpLaw p n) +
          ((n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n) / 2 =
        ((n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, (Real.exp x - 1) ∂jumpLaw p n) -
          (n : ℝ) ^ 2 *
            ∫ x in Icc (-1) 1, (Real.exp x - 1 - x - x ^ 2 / 2) ∂jumpLaw p n := by
      intro n
      rw [first_remainder_integral p n h.order (moment_ne_top n (hmoment n)),
        first_exp_sub_id_integral p n h.order (moment_ne_top n (hmoment n))]
      ring
    simp_rw [heq]
    simpa using (tendsto_truncated_exp_sub_one h).sub (tendsto_first_remainder h)
  have hU : Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x in Icc (-1) 1, x ∂jumpLaw p n)
      atTop (𝓝 ((2 * c - s ^ 2) / 2)) := by
    convert hmix.sub (hV.div_const 2) using 1
    · ext n
      ring
    · ring_nf
  constructor
  · simpa only [square] using hU
  · simpa only [square, Measure.restrict_zero, integral_zero_measure, add_zero] using hV


private lemma tendsto_scaled_integral_of_tail_support {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) (g : ℝ → ℝ) {K ε : ℝ} (_hK : 0 ≤ K) (hε : 0 < ε)
    (hg : ∀ x, ‖g x‖ ≤ K) (hgzero : ∀ x, |x| < ε → g x = 0) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 * ∫ x, g x ∂jumpLaw p n) atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := h.moment
  have hm := tendsto_scaled_log_tail p hε hδ hC h.order hmoment
  have hmK : Tendsto (fun n : ℕ+ => ENNReal.ofReal K * (ENNReal.ofReal ((n : ℝ) ^ 2) *
      jumpLaw p n {x : ℝ | ε ≤ |x|})) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hm (Or.inr ENNReal.ofReal_ne_top))
  have hfinal : Tendsto (fun n : ℕ+ => (n : ℝ) ^ 2 *
      ∫ x in Set.univ, g x ∂jumpLaw p n) atTop (𝓝 0) := by
    apply tendsto_scaled_setIntegral_of_lintegral p univ g
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmK
    · intro n
      exact zero_le
    · intro n
      have hsupp : (fun x => ENNReal.ofReal |g x|).support ⊆ {x : ℝ | ε ≤ |x|} := by
        intro x hx
        by_contra hnot
        have hlt : |x| < ε := lt_of_not_ge hnot
        apply hx
        simp [hgzero x hlt]
      have hall : (∫⁻ x, ENNReal.ofReal |g x| ∂jumpLaw p n) =
          ∫⁻ x in {x : ℝ | ε ≤ |x|}, ENNReal.ofReal |g x| ∂jumpLaw p n :=
        (setLIntegral_eq_of_support_subset hsupp).symm
      calc
        ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ x in univ, ENNReal.ofReal |g x| ∂jumpLaw p n =
            ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ x, ENNReal.ofReal |g x| ∂jumpLaw p n := by
          rw [Measure.restrict_univ]
        _ = ENNReal.ofReal ((n : ℝ) ^ 2) *
            ∫⁻ x in {x : ℝ | ε ≤ |x|}, ENNReal.ofReal |g x| ∂jumpLaw p n := by rw [hall]
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) *
            ∫⁻ _x in {x : ℝ | ε ≤ |x|}, ENNReal.ofReal K ∂jumpLaw p n := by
          gcongr with x
          simpa only [Real.norm_eq_abs] using hg x
        _ = ENNReal.ofReal K * (ENNReal.ofReal ((n : ℝ) ^ 2) *
            jumpLaw p n {x : ℝ | ε ≤ |x|}) := by
          rw [setLIntegral_const]
          ring
  simpa only [setIntegral_univ] using hfinal
private lemma a1_zero_drift {p : ℕ+ → PMF ℕ+} {c s P : ℝ} (h : ZeroDrift p c s P) :
    A1 p square 0 := by
  intro f hf hfzero
  obtain ⟨K, hK, hKbound⟩ := (isCompact_range hf).isBounded.exists_pos_norm_le
  have hcoe : Tendsto (fun x : ℝ => (x : EReal)) (𝓝 0) (𝓝 0) :=
    continuous_coe_real_ereal.continuousAt
  have hzreal : ∀ᶠ x : ℝ in 𝓝 0, f (x : EReal) = 0 := by
    exact hcoe.eventually hfzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hzreal
  have hz : ∀ x : ℝ, |x| < ε → f (x : EReal) = 0 := by
    intro x hx
    apply hball
    simpa [Real.dist_eq] using hx
  have ht := tendsto_scaled_integral_of_tail_support h (fun x : ℝ => f (x : EReal))
    hK.le hε (fun x => hKbound _ ⟨x, rfl⟩) hz
  simpa only [square, integral_zero_measure] using ht

private lemma exp_mul_le_rpow_tail {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) :
    Real.exp (β * x) ≤ (4 : ℝ) ^ β * |Real.exp x - 1| ^ β := by
  have hexp : (2 : ℝ) ≤ Real.exp x :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hx)
  have habs : |Real.exp x - 1| = Real.exp x - 1 := abs_of_nonneg (by linarith)
  have hu : Real.exp x ≤ 4 * |Real.exp x - 1| := by
    rw [habs]
    nlinarith
  calc
    Real.exp (β * x) = (Real.exp x) ^ β := by
      rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
      congr 1
      ring
    _ ≤ (4 * |Real.exp x - 1|) ^ β :=
      Real.rpow_le_rpow (Real.exp_pos x).le hu hβ.le
    _ = (4 : ℝ) ^ β * |Real.exp x - 1| ^ β :=
      Real.mul_rpow (by norm_num) (abs_nonneg _)

private lemma upward_tail_zero_drift {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) {β : ℝ} (hβ : 0 < β) (hβP : β ≤ P) :
    UpwardTailBound p square β := by
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := h.moment
  have hone : (0 : ℝ) < 1 - Real.exp (-1 : ℝ) := by
    have he : Real.exp (-1 : ℝ) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hbase := Lemma5_3.tendsto_scaled_tail_tsum p (q := β) (P := P)
    hone hδ hC hβ.le hβP hmoment
  let tail : ℕ+ → ℝ≥0∞ := fun n => ∑' k : ℕ+,
    if 1 - Real.exp (-1 : ℝ) < |(k : ℝ) / n - 1| then
      ENNReal.ofReal (|(k : ℝ) / n - 1| ^ β) * p n k else 0
  have hpoint : ∀ n : ℕ+, ENNReal.ofReal ((n : ℝ) ^ 2) *
      (∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) ≤
        ENNReal.ofReal ((4 : ℝ) ^ β) * (ENNReal.ofReal ((n : ℝ) ^ 2) * tail n) := by
    intro n
    have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (β * x))) := by fun_prop
    have hη : ∀ k : ℕ+, Real.log k - Real.log n ∈ Ici (1 : ℝ) →
        1 - Real.exp (-1 : ℝ) < |(k : ℝ) / n - 1| := by
      intro k hk
      change 1 ≤ Real.log k - Real.log n at hk
      have he := Real.exp_le_exp.mpr hk
      have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
      have hkpos : (0 : ℝ) < k := by exact_mod_cast k.pos
      rw [Real.exp_sub, Real.exp_log hkpos, Real.exp_log hn] at he
      have heneg : Real.exp (-1 : ℝ) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      have hepos : Real.exp 1 ≤ (k : ℝ) / n := he
      have hlt : 1 < (k : ℝ) / n - 1 := by
        linarith [Real.exp_one_gt_two]
      calc
        1 - Real.exp (-1 : ℝ) < 1 := by
          linarith [Real.exp_pos (-1 : ℝ)]
        _ < (k : ℝ) / n - 1 := hlt
        _ = |(k : ℝ) / n - 1| := (abs_of_nonneg (by linarith)).symm
    calc
      ENNReal.ofReal ((n : ℝ) ^ 2) *
          (∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) =
          ENNReal.ofReal ((n : ℝ) ^ 2) * ∑' k : ℕ+,
            (Ici 1).indicator (fun x => ENNReal.ofReal (Real.exp (β * x)))
              (Real.log k - Real.log n) * p n k := by
        rw [jumpLaw_integral p n _ hf _ measurableSet_Ici]
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) * (ENNReal.ofReal ((4 : ℝ) ^ β) * tail n) := by
        gcongr
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro k
        by_cases hk : Real.log k - Real.log n ∈ Ici (1 : ℝ)
        · have ht := hη k hk
          rw [Set.indicator_of_mem hk]
          have hb := ENNReal.ofReal_le_ofReal (exp_mul_le_rpow_tail hβ hk)
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ) ^ β)] at hb
          simp only [ht, ite_true]
          calc
            ENNReal.ofReal (Real.exp (β * (Real.log k - Real.log n))) * p n k ≤
                (ENNReal.ofReal ((4 : ℝ) ^ β) *
                  ENNReal.ofReal (|Real.exp (Real.log k - Real.log n) - 1| ^ β)) * p n k :=
              by gcongr
            _ = ENNReal.ofReal ((4 : ℝ) ^ β) *
                (ENNReal.ofReal (|(k : ℝ) / n - 1| ^ β) * p n k) := by
              have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
              have hratio : ((k : ℝ) - n) / n = (k : ℝ) / n - 1 := by field_simp
              rw [exp_log_sub, hratio]
              ac_rfl
        · rw [Set.indicator_of_notMem hk]
          simp
      _ = ENNReal.ofReal ((4 : ℝ) ^ β) * (ENNReal.ofReal ((n : ℝ) ^ 2) * tail n) := by
        ring_nf
  have hlim : Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) atTop (𝓝 0) := by
    have hlimTail : Tendsto (fun n : ℕ+ => ENNReal.ofReal ((4 : ℝ) ^ β) *
        (ENNReal.ofReal ((n : ℝ) ^ 2) * tail n)) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hbase (Or.inr ENNReal.ofReal_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimTail
      (fun _ => zero_le) hpoint
  change limsup (fun n : ℕ+ => ENNReal.ofReal (square (n : ℕ)) *
    ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) atTop < ⊤
  simp only [square]
  rw [hlim.limsup_eq]
  exact ENNReal.zero_lt_top


private lemma exists_rpow_moment_bound (n : ℕ+) {β P : ℝ} (hβ : 0 < β) (hβP : β ≤ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ+, (k : ℝ) ^ β ≤
      M * (1 + |(k : ℝ) - n| ^ P) := by
  refine ⟨(2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P, by positivity, fun k => ?_⟩
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
  have hdP : 0 ≤ |(k : ℝ) - n| ^ P := Real.rpow_nonneg (abs_nonneg _) _
  have hM : 0 ≤ (2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P := by positivity
  rcases le_total |(k : ℝ) - n| n with hd | hd
  · have hk : (k : ℝ) ≤ 2 * n := by
      have hk' : (k : ℝ) - n ≤ |(k : ℝ) - n| := le_abs_self _
      linarith
    calc
      (k : ℝ) ^ β ≤ (2 * n) ^ β :=
        Real.rpow_le_rpow (by positivity) hk hβ.le
      _ ≤ (2 * n) ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hβP
      _ ≤ ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * (1 + |(k : ℝ) - n| ^ P) := by
        have h₁ : (2 * (n : ℝ)) ^ P ≤ (2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P :=
          le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _)
        calc
          (2 * (n : ℝ)) ^ P ≤ (2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P := h₁
          _ ≤ ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) +
              ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * |(k : ℝ) - n| ^ P := by
            nlinarith [mul_nonneg hM hdP]
          _ = ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * (1 + |(k : ℝ) - n| ^ P) := by ring
  · have hk : (k : ℝ) ≤ 2 * |(k : ℝ) - n| := by
      have hk' : (k : ℝ) - n ≤ |(k : ℝ) - n| := le_abs_self _
      linarith
    have hd₁ : 1 ≤ |(k : ℝ) - n| := hn.trans hd
    calc
      (k : ℝ) ^ β ≤ (2 * |(k : ℝ) - n|) ^ β :=
        Real.rpow_le_rpow (by positivity) hk hβ.le
      _ ≤ (2 * |(k : ℝ) - n|) ^ P :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hβP
      _ = (2 : ℝ) ^ P * |(k : ℝ) - n| ^ P :=
        Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * (1 + |(k : ℝ) - n| ^ P) := by
        have h₂ : (2 : ℝ) ^ P ≤ (2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P :=
          le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
        have hmul := mul_le_mul_of_nonneg_right h₂ hdP
        calc
          (2 : ℝ) ^ P * |(k : ℝ) - n| ^ P ≤
              ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * |(k : ℝ) - n| ^ P := hmul
          _ ≤ ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) +
              ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * |(k : ℝ) - n| ^ P := by
            nlinarith
          _ = ((2 * (n : ℝ)) ^ P + (2 : ℝ) ^ P) * (1 + |(k : ℝ) - n| ^ P) := by ring

private lemma has_moment_zero_drift {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) {β : ℝ} (hβ : 0 < β) (hβP : β ≤ P) (n : ℕ+) :
    HasMoment p n β := by
  obtain ⟨δ, C, hδ, hC, hmoment⟩ := h.moment
  obtain ⟨M, hM, hbound⟩ := exists_rpow_moment_bound n hβ hβP
  change (∑' k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ β) * p n k) < ⊤
  have hterm : ∀ k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ β) * p n k ≤
      ENNReal.ofReal M * (p n k + ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) := by
    intro k
    calc
      ENNReal.ofReal ((k : ℝ) ^ β) * p n k ≤
          ENNReal.ofReal (M * (1 + |(k : ℝ) - n| ^ P)) * p n k := by
        gcongr
        exact hbound k
      _ = ENNReal.ofReal M * (p n k + ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) := by
        rw [ENNReal.ofReal_mul hM,
          ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_one]
        ring
  have hmfin : (∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) < ⊤ :=
    lt_top_iff_ne_top.mpr (moment_ne_top n (hmoment n))
  calc
    (∑' k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ β) * p n k) ≤
        ∑' k : ℕ+, ENNReal.ofReal M *
          (p n k + ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal M * (1 + ∑' k : ℕ+,
        ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      simp
    _ < ⊤ := ENNReal.mul_lt_top (by finiteness) (by
      exact ENNReal.add_lt_top.mpr ⟨by simp, hmfin⟩)

private lemma a5_zero_drift {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (h : ZeroDrift p c s P) {β₀ : ℝ} (hβ₂ : 2 < β₀)
    (hβr : β₀ < 1 + (-2 * c / s ^ 2)) (hβP : β₀ ≤ P) :
    A5 p square 0 ((2 * c - s ^ 2) / 2) s 2 β₀ := by
  have hβ : 0 < β₀ := by linarith
  have hlaplace : laplaceExponent s ((2 * c - s ^ 2) / 2) 0 β₀ =
      (s ^ 2 * β₀ / 2) * (β₀ - 1 - (-2 * c / s ^ 2)) := by
    simp only [laplaceExponent, integral_zero_measure, add_zero]
    field_simp [h.variance_pos.ne']
    ring_nf
  refine {
    index_lt := hβ₂
    tail := upward_tail_zero_drift h hβ hβP
    laplace_neg := ?_
    moment := has_moment_zero_drift h hβ hβP }
  rw [hlaplace]
  have hfactor : β₀ - 1 - (-2 * c / s ^ 2) = β₀ - (1 + (-2 * c / s ^ 2)) := by ring
  rw [hfactor]
  have hs₂ : 0 < s ^ 2 := sq_pos_of_pos h.variance_pos
  have hscale : 0 < s ^ 2 * β₀ / 2 := div_pos (mul_pos hs₂ hβ) (by norm_num)
  exact mul_neg_of_pos_of_neg hscale (sub_neg.mpr hβr)

end SelfSimilarMarkovChains.Proposition5_2

namespace SelfSimilarMarkovChains

/-- Proof of Proposition 5.2. -/
theorem proposition5_2_proof {p : ℕ+ → PMF ℕ+} : Proposition5_2 p := by
  intro c s P h
  dsimp only
  refine ⟨Proposition5_2.a1_zero_drift h, Proposition5_2.a2_zero_drift h, ?_, ?_⟩
  · intro β hβ hβP
    exact Proposition5_2.upward_tail_zero_drift h hβ hβP
  · intro _hr β₀ hβ₂ hβr hβP
    exact Proposition5_2.a5_zero_drift h hβ₂ hβr hβP

end SelfSimilarMarkovChains
