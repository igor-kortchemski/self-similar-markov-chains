/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.ApplicationStatements
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Helpers for the proof of Lemma 5.4 -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- A restricted `lintegral` over a jump law as a weighted sum. -/
lemma jumpLaw_integral (p : ℕ+ → PMF ℕ+) (n : ℕ+) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (s : Set ℝ) (hs : MeasurableSet s) :
    ∫⁻ x in s, f x ∂jumpLaw p n =
      ∑' k : ℕ+, s.indicator f (Real.log k - Real.log n) * p n k := by
  rw [jumpLaw, ← lintegral_indicator hs, lintegral_map' (hf.indicator hs).aemeasurable
    (by fun_prop), lintegral_countable']
  congr 1 with k
  rw [(p n).toMeasure_apply_singleton k (measurableSet_singleton k)]

private lemma abs_exp_bound {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ 3 * |Real.exp x - 1| := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    linarith [Real.add_one_le_exp x]
  · have hxneg : -1 ≤ x := neg_le_of_abs_le hx
    have he : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.mpr hxneg
    have hp : 0 < Real.exp x := Real.exp_pos x
    have he0 : 1 / 3 ≤ Real.exp x := by
      linarith [Real.exp_neg_one_gt_d9]
    have hnx : 0 ≤ -x := neg_nonneg.mpr hx0
    have hsub : -x ≤ Real.exp (-x) - 1 := by linarith [Real.add_one_le_exp (-x)]
    have hprod : (-x) * (1 / 3) ≤ (Real.exp (-x) - 1) * Real.exp x :=
      mul_le_mul hsub he0 (by norm_num) (by linarith)
    have hident : (Real.exp (-x) - 1) * Real.exp x = 1 - Real.exp x := by
      rw [sub_mul, ← Real.exp_add]
      simp
    rw [abs_of_nonpos hx0, abs_of_nonpos (by
      have : Real.exp x ≤ Real.exp 0 := Real.exp_le_exp.mpr hx0
      simpa using this)]
    nlinarith

/-- The second moment is summable when a moment of order greater than two is finite. -/
lemma summable_second_moment (q : PMF ℕ+) (n P : ℝ) (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * q k ≠ ⊤) :
    Summable (fun k : ℕ+ => ((k : ℝ) - n) ^ 2 * (q k).toReal) := by
  have hPm : Summable (fun k : ℕ+ => |(k : ℝ) - n| ^ P * (q k).toReal) := by
    have h := ENNReal.summable_toReal hm
    apply h.congr
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hq : Summable (fun k : ℕ+ => (q k).toReal) := by
    apply ENNReal.summable_toReal
    simp
  apply (hq.add hPm).of_nonneg_of_le
  · intro k
    positivity
  · intro k
    have hd : ((k : ℝ) - n) ^ 2 ≤ 1 + |(k : ℝ) - n| ^ P := by
      rcases le_total |(k : ℝ) - n| 1 with hk | hk
      · have hs : ((k : ℝ) - n) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((k : ℝ) - n)]
        have hr : 0 ≤ |(k : ℝ) - n| ^ P := Real.rpow_nonneg (abs_nonneg _) _
        linarith
      · have hs : ((k : ℝ) - n) ^ 2 = |(k : ℝ) - n| ^ (2 : ℝ) := by
          norm_num [Real.rpow_natCast, sq_abs]
        rw [hs]
        exact (Real.rpow_le_rpow_of_exponent_le hk hP.le).trans
          (le_add_of_nonneg_left zero_le_one)
    simpa [add_mul] using
      mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (q k).toReal)

private lemma cube_bound {x ε : ℝ} (hε : 0 ≤ ε) (hx : |x| < ε) (hε1 : ε ≤ 1) :
    |x| ^ 3 ≤ 9 * ε * (Real.exp x - 1) ^ 2 := by
  have hx1 : |x| ≤ 1 := hx.le.trans hε1
  have h := abs_exp_bound hx1
  have hs : |x| ^ 2 ≤ 9 * (Real.exp x - 1) ^ 2 := by
    calc
      |x| ^ 2 ≤ (3 * |Real.exp x - 1|) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h
      _ = 9 * (Real.exp x - 1) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  calc
    |x| ^ 3 = |x| * |x| ^ 2 := by ring
    _ ≤ ε * (9 * (Real.exp x - 1) ^ 2) :=
      mul_le_mul hx.le hs (sq_nonneg _) hε
    _ = 9 * ε * (Real.exp x - 1) ^ 2 := by ring

private lemma scaled_cube_bound (n : ℕ+) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (k : ℕ+) (hx : |Real.log k - Real.log n| < ε) :
    (n : ℝ) ^ 2 * |Real.log k - Real.log n| ^ 3 ≤
      9 * ε * ((k : ℝ) - n) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hexp : Real.exp (Real.log k - Real.log n) - 1 = ((k : ℝ) - n) / n := by
    rw [Real.exp_sub, Real.exp_log hk, Real.exp_log hn]
    field_simp
  have hcube := cube_bound hε hx hε1
  rw [hexp, div_pow] at hcube
  have hmul := mul_le_mul_of_nonneg_left hcube (sq_nonneg (n : ℝ))
  convert hmul using 1
  field_simp

private lemma third_moment_le (p : ℕ+ → PMF ℕ+) (n : ℕ+) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal ((n : ℝ) ^ 2) *
        ∫⁻ x in {x | |x| < ε}, ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n ≤
      ENNReal.ofReal (9 * ε) *
        ∑' k : ℕ+, ENNReal.ofReal (((k : ℝ) - n) ^ 2) * p n k := by
  rw [jumpLaw_integral p n (fun x => ENNReal.ofReal (|x| ^ 3)) (by fun_prop)
    {x | |x| < ε} (by measurability)]
  simp only [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hx : |Real.log k - Real.log n| < ε
  · rw [Set.indicator_of_mem (s := {x : ℝ | |x| < ε}) hx]
    have hr := scaled_cube_bound n ε hε hε1 k hx
    calc
      ENNReal.ofReal ((n : ℝ) ^ 2) *
          (ENNReal.ofReal (|Real.log k - Real.log n| ^ 3) * p n k) =
          ENNReal.ofReal ((n : ℝ) ^ 2 * |Real.log k - Real.log n| ^ 3) * p n k := by
            rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      _ ≤ ENNReal.ofReal (9 * ε * ((k : ℝ) - n) ^ 2) * p n k :=
        by gcongr
      _ = ENNReal.ofReal (9 * ε) *
          (ENNReal.ofReal (((k : ℝ) - n) ^ 2) * p n k) := by
            rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  · simp [Set.indicator_of_notMem, hx]

/-- The extended-nonnegative and real forms of the second moment agree. -/
lemma second_moment_eq (q : PMF ℕ+) (n P : ℝ) (hP : 2 < P)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * q k ≠ ⊤) :
    ∑' k : ℕ+, ENNReal.ofReal (((k : ℝ) - n) ^ 2) * q k =
      ENNReal.ofReal (∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (q k).toReal) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (summable_second_moment q n P hP hm)]
  congr 1 with k
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (q.apply_ne_top k)]

/-- The second moment tends to the asymptotic variance. -/
lemma variance_tendsto {p : ℕ+ → PMF ℕ+} {c s P : ℝ} (h : ZeroDrift p c s P) :
    Tendsto (fun n : ℕ+ => ∑' k : ℕ+, ENNReal.ofReal (((k : ℝ) - n) ^ 2) * p n k)
      atTop (𝓝 (ENNReal.ofReal (s ^ 2))) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  have heq : ∀ n : ℕ+,
      ∑' k : ℕ+, ENNReal.ofReal (((k : ℝ) - n) ^ 2) * p n k =
        ENNReal.ofReal (∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal) := by
    intro n
    apply second_moment_eq (p n) n P h.order
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm n)
  convert ENNReal.continuous_ofReal.continuousAt.tendsto.comp h.variance using 1
  exact funext heq

private lemma limsup_third_moment_le {p : ℕ+ → PMF ℕ+} {c s P : ℝ} (h : ZeroDrift p c s P)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    limsup (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in {x | |x| < ε}, ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n) atTop ≤
        ENNReal.ofReal (9 * ε * s ^ 2) := by
  calc
    limsup (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
        ∫⁻ x in {x | |x| < ε}, ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n) atTop ≤
      limsup (fun n : ℕ+ => ENNReal.ofReal (9 * ε) *
        ∑' k : ℕ+, ENNReal.ofReal (((k : ℝ) - n) ^ 2) * p n k) atTop :=
          limsup_le_limsup (.of_forall fun n => third_moment_le p n hε hε1)
    _ = ENNReal.ofReal (9 * ε) * ENNReal.ofReal (s ^ 2) :=
      (ENNReal.Tendsto.const_mul (variance_tendsto h)
        (Or.inr ENNReal.ofReal_ne_top)).limsup_eq
    _ = ENNReal.ofReal (9 * ε * s ^ 2) := by
      exact (ENNReal.ofReal_mul (by positivity : 0 ≤ 9 * ε)).symm

/-- Proof of Lemma 5.4. -/
theorem lemma5_4_proof {p : ℕ+ → PMF ℕ+} : Lemma5_4 p := by
  intro c s P h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℝ => (0 : ℝ≥0∞))
    (h := fun ε : ℝ => ENNReal.ofReal (9 * ε * s ^ 2)) tendsto_const_nhds
  · have hr : Tendsto (fun ε : ℝ => 9 * ε * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => 9 * ε * s ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal hr
  · exact .of_forall fun ε => bot_le
  · filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds, (eventually_mem_nhdsWithin (s := Ioi 0))] with ε hε hε0
    exact limsup_third_moment_le h hε0.le hε.le

end SelfSimilarMarkovChains
