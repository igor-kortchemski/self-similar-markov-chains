/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Data
public import SelfSimilarMarkovChains.Proofs.Lemma5_4
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The power drift of a chain with asymptotically zero drift

Under assumptions (43) and (44), `i ^ b - E_i[X_1 ^ b]` is equivalent to
`-(b c + b (b - 1) s ^ 2 / 2) i ^ (b - 2)` for every order `2 ≤ b ≤ P`, the order `P` of the moment
in (43) included.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.ZeroDriftMoments

/-! ## The quadratic Taylor expansion of a power -/

private noncomputable def taylorRemainder (b z : ℝ) : ℝ :=
  (1 + z) ^ b - 1 - b * z - b * (b - 1) / 2 * z ^ 2

private lemma hasDerivAt_one_add_rpow (b : ℝ) {y : ℝ} (hy : -1 < y) :
    HasDerivAt (fun y : ℝ => (1 + y) ^ b) (b * (1 + y) ^ (b - 1)) y := by
  have h := ((hasDerivAt_id y).const_add 1).rpow_const (p := b)
    (Or.inl (by simpa using (by linarith : 1 + y ≠ 0)))
  simpa using h

private lemma taylorRemainder_small {b η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z : ℝ, |z| ≤ ε → |taylorRemainder b z| ≤ η * z ^ 2 := by
  let g₁ (y : ℝ) := b * (1 + y) ^ (b - 1) - b - b * (b - 1) * y
  let g₂ (y : ℝ) := b * ((b - 1) * (1 + y) ^ (b - 1 - 1)) - b * (b - 1)
  have hc : ContinuousAt g₂ 0 := by
    have h1 : ContinuousAt (fun y : ℝ => (1 + y) ^ (b - 1 - 1)) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    exact ((h1.const_mul _).const_mul _).sub_const _
  have h0 : g₂ 0 = 0 := by simp [g₂]
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨min (ρ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro z hz
  have hz1 : |z| ≤ 1 / 2 := hz.trans (min_le_right _ _)
  have hzρ : |z| < ρ := (hz.trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  let S := Icc (-|z|) |z|
  have hSconv : Convex ℝ S := convex_Icc _ _
  have h0S : (0 : ℝ) ∈ S := ⟨by simp, by simp⟩
  have hzS : z ∈ S := ⟨neg_abs_le z, le_abs_self z⟩
  have hy1 : ∀ y ∈ S, -1 < y := fun y hy => by linarith [hy.1]
  have hd2 : ∀ y ∈ S, HasDerivWithinAt g₁ (g₂ y) S y := by
    intro y hy
    have h : HasDerivAt g₁ (b * ((b - 1) * (1 + y) ^ (b - 1 - 1)) - b * (b - 1) * 1) y :=
      (((hasDerivAt_one_add_rpow (b - 1) (hy1 y hy)).const_mul b).sub_const b).sub
        ((hasDerivAt_id y).const_mul (b * (b - 1)))
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have hb2 : ∀ y ∈ S, ‖g₂ y‖ ≤ η := by
    intro y hy
    have h := hball (x := y) (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hy).trans_lt hzρ)
    rw [h0, dist_zero_right] at h
    exact h.le
  have hg1 : ∀ y ∈ S, ‖g₁ y‖ ≤ η * |z| := by
    intro y hy
    have h := hSconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hb2 h0S hy
    have h1 : g₁ 0 = 0 := by simp [g₁]
    rw [h1, sub_zero, sub_zero, Real.norm_eq_abs y] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hη.le)
  have hd1 : ∀ y ∈ S, HasDerivWithinAt (taylorRemainder b) (g₁ y) S y := by
    intro y hy
    have h : HasDerivAt (taylorRemainder b) (b * (1 + y) ^ (b - 1) - b * 1 -
        b * (b - 1) / 2 * ((2 : ℕ) * y ^ (2 - 1))) y :=
      (((hasDerivAt_one_add_rpow b (hy1 y hy)).sub_const 1).sub
        ((hasDerivAt_id y).const_mul b)).sub ((hasDerivAt_pow 2 y).const_mul (b * (b - 1) / 2))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [g₁]
    norm_num
    ring
  have h := hSconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hg1 h0S hzS
  have h1 : taylorRemainder b 0 = 0 := by simp [taylorRemainder]
  rw [h1, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self,
    ← sq] at h
  exact h

private lemma taylorRemainder_le {b P η : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, -1 < z → |taylorRemainder b z| ≤ η * z ^ 2 + C * |z| ^ P := by
  obtain ⟨ε, hε, -, hsmall⟩ := taylorRemainder_small (b := b) hη
  have hb1 : 0 ≤ b * (b - 1) / 2 := by nlinarith
  let A := (1 + ε) ^ b + 1 + b * ε + b * (b - 1) / 2 * ε ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    have : 0 ≤ b * ε := by nlinarith
    positivity
  refine ⟨A / ε ^ P, by positivity, fun z hz => ?_⟩
  rcases le_total |z| ε with h | h
  · exact (hsmall z h).trans (le_add_of_nonneg_right (by positivity))
  · let t := |z| / ε
    have ht : 1 ≤ t := (one_le_div hε).mpr h
    have hzt : |z| = ε * t := by dsimp [t]; field_simp
    have htP : 1 ≤ t ^ P := Real.one_le_rpow ht (by linarith)
    have htb : t ^ b ≤ t ^ P := Real.rpow_le_rpow_of_exponent_le ht hbP
    have ht1 : t ≤ t ^ P := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht (by linarith : (1 : ℝ) ≤ P)
    have ht2 : t ^ 2 ≤ t ^ P := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht (by linarith : (2 : ℝ) ≤ P)
    have hpow : (1 + z) ^ b ≤ (1 + ε) ^ b * t ^ P := by
      calc
        (1 + z) ^ b ≤ ((1 + ε) * t) ^ b := by
          apply Real.rpow_le_rpow (by linarith) _ (by linarith)
          nlinarith [le_abs_self z]
        _ = (1 + ε) ^ b * t ^ b := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ _ := by gcongr
    have hlin : |b * z| ≤ b * ε * t ^ P := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ b), hzt, mul_assoc]
      gcongr
    have hquad : |b * (b - 1) / 2 * z ^ 2| ≤ b * (b - 1) / 2 * ε ^ 2 * t ^ P := by
      rw [abs_mul, abs_of_nonneg hb1, abs_of_nonneg (sq_nonneg z), ← sq_abs, hzt, mul_pow,
        mul_assoc]
      gcongr
    have hpow0 : 0 ≤ (1 + z) ^ b := Real.rpow_nonneg (by linarith) _
    have hmain : |taylorRemainder b z| ≤ A * t ^ P := by
      unfold taylorRemainder
      have e1 := abs_le.mp hlin
      have e2 := abs_le.mp hquad
      dsimp [A]
      rw [abs_le]
      constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
    calc
      |taylorRemainder b z| ≤ A * t ^ P := hmain
      _ = A / ε ^ P * |z| ^ P := by
        dsimp [t]
        rw [Real.div_rpow (abs_nonneg z) hε.le]
        ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-! ## The rows -/

variable {p : ℕ+ → PMF ℕ+} {c s P : ℝ}

private lemma hasSum_toReal_pmf (q : PMF ℕ+) : HasSum (fun k => (q k).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (f := q) (by simp)
  rwa [← ENNReal.tsum_toReal_eq (fun k => q.apply_ne_top k), q.tsum_coe, ENNReal.toReal_one] at h

private lemma summable_first (q : PMF ℕ+) (n : ℝ)
    (h₂ : Summable (fun k : ℕ+ => ((k : ℝ) - n) ^ 2 * (q k).toReal)) :
    Summable (fun k : ℕ+ => ((k : ℝ) - n) * (q k).toReal) := by
  apply Summable.of_norm_bounded ((hasSum_toReal_pmf q).summable.add h₂)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := q k))]
  have hd : |(k : ℝ) - n| ≤ 1 + ((k : ℝ) - n) ^ 2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|(k : ℝ) - n| - 1), abs_nonneg ((k : ℝ) - n)]
  simpa [add_mul] using mul_le_mul_of_nonneg_right hd (ENNReal.toReal_nonneg (a := q k))

private lemma moment_real {q : PMF ℕ+} {n B : ℝ} (hB : 0 ≤ B)
    (hm : ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * q k ≤ ENNReal.ofReal B) :
    Summable (fun k : ℕ+ => |(k : ℝ) - n| ^ P * (q k).toReal) ∧
      ∑' k : ℕ+, |(k : ℝ) - n| ^ P * (q k).toReal ≤ B := by
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
  have he (k : ℕ+) : (ENNReal.ofReal (|(k : ℝ) - n| ^ P) * q k).toReal =
      |(k : ℝ) - n| ^ P * (q k).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨(ENNReal.summable_toReal hne).congr he, ?_⟩
  simp_rw [← he]
  rw [← ENNReal.tsum_toReal_eq (fun k => ENNReal.ne_top_of_tsum_ne_top hne k)]
  exact ENNReal.toReal_le_of_le_ofReal hB hm

private lemma scaled_power_eq (b : ℝ) (n k : ℕ+) :
    (n : ℝ) ^ (2 - b) * (k : ℝ) ^ b = (n : ℝ) ^ 2 + b * n * ((k : ℝ) - n) +
      b * (b - 1) / 2 * ((k : ℝ) - n) ^ 2 +
        (n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
  have h1 : 1 + ((k : ℝ) - n) / n = k / n := by field_simp; ring
  have h2 : (n : ℝ) ^ (2 - b) * (k : ℝ) ^ b = (n : ℝ) ^ 2 * ((k : ℝ) / n) ^ b := by
    rw [Real.div_rpow hk.le hn.le, Real.rpow_sub hn]
    norm_num
    ring
  rw [h2, taylorRemainder, h1]
  field_simp
  ring

private lemma remainder_term_le {b η C : ℝ} {n : ℕ+} (hC : ∀ z : ℝ, -1 < z →
    |taylorRemainder b z| ≤ η * z ^ 2 + C * |z| ^ P) (k : ℕ+) :
    |(n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n)| ≤
      η * ((k : ℝ) - n) ^ 2 + C * (n : ℝ) ^ (2 - P) * |(k : ℝ) - n| ^ P := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hz : -1 < ((k : ℝ) - n) / n := by
    rw [lt_div_iff₀ hn]
    linarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
  calc
    (n : ℝ) ^ 2 * |taylorRemainder b (((k : ℝ) - n) / n)| ≤ (n : ℝ) ^ 2 *
        (η * (((k : ℝ) - n) / n) ^ 2 + C * |((k : ℝ) - n) / n| ^ P) := by
      gcongr
      exact hC _ hz
    _ = _ := by
      rw [abs_div, abs_of_pos hn, Real.div_rpow (abs_nonneg _) hn.le, Real.rpow_sub hn]
      norm_num
      field_simp

private lemma row_expansion (h : ZeroDrift p c s P) {b : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P) (n : ℕ+) :
    Summable (fun k : ℕ+ =>
        (n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n) * (p n k).toReal) ∧
      HasSum (fun k : ℕ+ => (n : ℝ) ^ (2 - b) * ((k : ℝ) ^ b * (p n k).toReal))
        ((n : ℝ) ^ 2 + b * ((n : ℝ) * ∑' k : ℕ+, ((k : ℝ) - n) * (p n k).toReal) +
          b * (b - 1) / 2 * (∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal) +
          ∑' k : ℕ+, (n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n) * (p n k).toReal) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  have hP := (moment_real (by positivity) (hm n)).1
  have h₂ := summable_second_moment (p n) n P h.order
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm n))
  have h₁ := summable_first (p n) n h₂
  obtain ⟨D, -, hD⟩ := taylorRemainder_le hb hbP zero_lt_one
  have hR : Summable (fun k : ℕ+ =>
      (n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n) * (p n k).toReal) := by
    apply Summable.of_norm_bounded ((h₂.mul_left 1).add (hP.mul_left (D * (n : ℝ) ^ (2 - P))))
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := p n k))]
    refine (mul_le_mul_of_nonneg_right (remainder_term_le hD k)
      (ENNReal.toReal_nonneg (a := p n k))).trans (le_of_eq ?_)
    ring
  refine ⟨hR, ?_⟩
  have hs := ((((hasSum_toReal_pmf (p n)).mul_left ((n : ℝ) ^ 2)).add
    ((h₁.hasSum.mul_left (n : ℝ)).mul_left b)).add
      (h₂.hasSum.mul_left (b * (b - 1) / 2))).add hR.hasSum
  rw [mul_one] at hs
  refine hs.congr_fun fun k => ?_
  rw [← mul_assoc, scaled_power_eq b n k]
  ring

private lemma tendsto_remainder (h : ZeroDrift p c s P) {b : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P) :
    Tendsto (fun n : ℕ+ => ∑' k : ℕ+,
      (n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n) * (p n k).toReal) atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, hC, hm⟩ := h.moment
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hη : 0 < ε / (2 * (s ^ 2 + 1)) := by positivity
  obtain ⟨D, hD0, hD⟩ := taylorRemainder_le hb hbP hη
  have hntop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ+ => D * C * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp hntop).const_mul (D * C)
  filter_upwards [h.variance.eventually (gt_mem_nhds (lt_add_one (s ^ 2))),
    hsmall.eventually (gt_mem_nhds (half_pos hε))] with n hvar hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hP := moment_real (by positivity) (hm n)
  have h₂ := summable_second_moment (p n) n P h.order
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm n))
  have hsum := ((h₂.hasSum.mul_left (ε / (2 * (s ^ 2 + 1)))).add
    (hP.1.hasSum.mul_left (D * (n : ℝ) ^ (2 - P))))
  rw [dist_zero_right]
  have hle := tsum_of_norm_bounded (f := fun k : ℕ+ =>
    (n : ℝ) ^ 2 * taylorRemainder b (((k : ℝ) - n) / n) * (p n k).toReal) hsum (fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := p n k))]
      refine (mul_le_mul_of_nonneg_right (remainder_term_le hD k)
        (ENNReal.toReal_nonneg (a := p n k))).trans (le_of_eq ?_)
      ring)
  have e1 : ε / (2 * (s ^ 2 + 1)) * ∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal ≤ ε / 2 := by
    calc
      _ ≤ ε / (2 * (s ^ 2 + 1)) * (s ^ 2 + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have e2 : D * (n : ℝ) ^ (2 - P) * ∑' k : ℕ+, |(k : ℝ) - n| ^ P * (p n k).toReal ≤
      D * C * (n : ℝ) ^ (-δ) := by
    calc
      _ ≤ D * (n : ℝ) ^ (2 - P) * (C * (n : ℝ) ^ (P - 2 - δ)) := by
        gcongr
        exact hP.2
      _ = D * C * ((n : ℝ) ^ (2 - P) * (n : ℝ) ^ (P - 2 - δ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hn0]
        congr 2
        ring
  linarith

/-- Assumptions (43) and (44) give finite moments of order `b` of every row, for `2 ≤ b ≤ P`. -/
theorem summable_row_power (h : ZeroDrift p c s P) {b : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P) (n : ℕ+) :
    Summable (fun k : ℕ+ => (k : ℝ) ^ b * (p n k).toReal) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  exact (summable_mul_left_iff (Real.rpow_pos_of_pos hn (2 - b)).ne').mp
    (row_expansion h hb hbP n).2.summable

/-- The sharp asymptotic of the power drift: `i ^ (2 - b) (i ^ b - E_i[X_1 ^ b])` converges to
`-(b c + b (b - 1) s ^ 2 / 2)` for every order `2 ≤ b ≤ P`. -/
theorem tendsto_row_power (h : ZeroDrift p c s P) {b : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ (2 - b) *
      ((n : ℝ) ^ b - ∑' k : ℕ+, (k : ℝ) ^ b * (p n k).toReal)) atTop
        (𝓝 (-(b * c + b * (b - 1) / 2 * s ^ 2))) := by
  have hlim := (((h.mean.const_mul b).add (h.variance.const_mul (b * (b - 1) / 2))).add
    (tendsto_remainder h hb hbP)).neg
  rw [add_zero] at hlim
  refine hlim.congr fun n => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hsum := (row_expansion h hb hbP n).2.tsum_eq
  rw [tsum_mul_left] at hsum
  have he : (n : ℝ) ^ (2 - b) * (n : ℝ) ^ b = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn]
    norm_num
  linear_combination hsum - he

/-- The moment of order `b` of a row of the chain kernel, as a nonnegative integral. -/
theorem lintegral_chainKernel_power (h : ZeroDrift p c s P) {b : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P)
    (n : ℕ+) : ∫⁻ z, ENNReal.ofReal ((z : ℝ) ^ b) ∂chainKernel p n =
      ENNReal.ofReal (∑' k : ℕ+, (k : ℝ) ^ b * (p n k).toReal) := by
  rw [chainKernel_apply, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_countable', ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_row_power h hb hbP n)]
  congr 1 with k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal ((p n).apply_ne_top k)]

/-- Far from the origin, the function `i ^ b` decreases in mean by at least `θ i ^ (b - 2)`, for
every `θ` below the limit of the normalized power drift. -/
theorem eventually_lintegral_power_add_le (h : ZeroDrift p c s P) {b : ℝ} (hb : 2 ≤ b)
    (hbP : b ≤ P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < -(b * c + b * (b - 1) / 2 * s ^ 2)) :
    ∀ᶠ n : ℕ+ in atTop, ∫⁻ z, ENNReal.ofReal ((z : ℝ) ^ b) ∂chainKernel p n +
      ENNReal.ofReal (θ * (n : ℝ) ^ (b - 2)) ≤ ENNReal.ofReal ((n : ℝ) ^ b) := by
  filter_upwards [(tendsto_row_power h hb hbP).eventually (lt_mem_nhds hθ)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
  rw [lintegral_chainKernel_power h hb hbP n,
    ← ENNReal.ofReal_add (tsum_nonneg fun k => by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : (n : ℝ) ^ (2 - b) * (n : ℝ) ^ (b - 2) = 1 := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hle : θ * (n : ℝ) ^ (b - 2) ≤
      (n : ℝ) ^ b - ∑' k : ℕ+, (k : ℝ) ^ b * (p n k).toReal := by
    calc
      θ * (n : ℝ) ^ (b - 2) ≤ (n : ℝ) ^ (2 - b) *
          ((n : ℝ) ^ b - ∑' k : ℕ+, (k : ℝ) ^ b * (p n k).toReal) * (n : ℝ) ^ (b - 2) := by
        gcongr
      _ = ((n : ℝ) ^ (2 - b) * (n : ℝ) ^ (b - 2)) *
          ((n : ℝ) ^ b - ∑' k : ℕ+, (k : ℝ) ^ b * (p n k).toReal) := by ring
      _ = _ := by rw [hpow, one_mul]
  linarith

end SelfSimilarMarkovChains.ZeroDriftMoments
