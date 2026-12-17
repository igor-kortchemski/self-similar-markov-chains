/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.Clock
public import SelfSimilarMarkovChains.Estimates.SmallFoster
public import BGW.Analysis.RegularVariation.Bridges

/-!
# The relative rate along a bounded logarithmic path

On a bounded range of logarithmic states the relative rate of the truncated scale is eventually
bounded below by the exponential of order `γ`, up to a small error. The exponential clock of a
bounded path is therefore at most the integral of the relative rate, up to a small error.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Analysis.RegularVariation
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains.Lemma4_8

variable {a : ℕ → ℝ} {γ : ℝ}

private theorem monotone_ratio_lower {v : ℕ → ℝ} (hv : EquivalentMonotoneScale a v)
    (hrv : RegularlyVaryingSeq γ v) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |y| ≤ R →
      (1 - δ) * Real.exp (γ * y) ≤ v ⌊(n : ℝ) * Real.exp y⌋₊ / v n := by
  let ℓ (x : ℝ) : ℝ := v ⌊x⌋₊ / x ^ γ
  have hℓ : SlowlyVarying ℓ := hrv.slowlyVarying_floor_div_rpow hv.2.2.1 hv.2.1
  have hnn (x : ℝ) (hx : 0 < x) : 0 ≤ ℓ x :=
    div_nonneg (hv.1 _) (Real.rpow_nonneg hx.le _)
  obtain ⟨X, hX⟩ := SlowVariation.slow_uniform_convergence (measurable_floor_ratio v γ) hnn hℓ
    (Real.exp_pos (-R)) (Real.exp_le_exp.mpr (by linarith : -R ≤ R)) hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X, eventually_ge_atTop 1]
    with n hn hn1 y hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy' := abs_le.mp hy
  have h := (abs_lt.mp (hX n hn (Real.exp y)
    ⟨Real.exp_le_exp.mpr hy'.1, Real.exp_le_exp.mpr hy'.2⟩)).1
  have hvn : 0 < v n := hv.2.1 n hn1
  have hnγ : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 _
  have heq : ℓ (Real.exp y * n) / ℓ n =
      v ⌊(n : ℝ) * Real.exp y⌋₊ / v n / Real.exp (γ * y) := by
    simp only [ℓ, Nat.floor_natCast]
    rw [Real.mul_rpow (Real.exp_pos y).le hn0.le, ← Real.exp_mul, mul_comm (Real.exp y),
      mul_comm y γ]
    have := Real.exp_pos (γ * y)
    field_simp
  change -δ < ℓ (Real.exp y * n) / ℓ n - 1 at h
  rw [heq] at h
  have h' : 1 - δ ≤ v ⌊(n : ℝ) * Real.exp y⌋₊ / v n / Real.exp (γ * y) := by linarith
  exact (le_div_iff₀ (Real.exp_pos _)).mp h'

/-- On a bounded range of logarithmic states, the relative rate of the truncated scale is
eventually at least the exponential of order `γ`, up to a given error. -/
theorem eventually_exp_le_truncatedRate (ha : IsScale γ a) (M : ℕ+) {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, |y| ≤ R →
      Real.exp (γ * y) ≤ truncatedScale a M ⌊(n : ℝ) * Real.exp y⌋₊ / truncatedScale a M n + ε := by
  obtain ⟨v, hv, hrv⟩ := exists_equivalent_monotone_scale ha
  let B := Real.exp (γ * R)
  have hB : 0 < B := Real.exp_pos _
  let δ := min (1 / 2) (ε / (3 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : 3 * δ * B ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 3 * B)).mp (min_le_right (1 / 2) (ε / (3 * B)))
    change δ * (3 * B) ≤ ε at h
    linarith
  -- The scale and its monotone equivalent are comparable at all the indices involved.
  have hratio := hv.2.2.2
  have hlow : ∀ᶠ j : ℕ in atTop, (1 - δ) * a j ≤ v j ∧ (1 - δ) * v j ≤ a j := by
    have h1 := hratio.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))
    have h2 := hratio.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))
    filter_upwards [h1, h2, eventually_ge_atTop 1] with j h1 h2 hj
    have haj := ha.pos j hj
    have h1' := (lt_div_iff₀ haj).mp h1
    have h2' := (div_lt_iff₀ haj).mp h2
    refine ⟨h1'.le, ?_⟩
    have : (1 - δ) * v j ≤ (1 - δ) * ((1 + δ) * a j) :=
      mul_le_mul_of_nonneg_left h2'.le (by linarith)
    nlinarith [mul_pos (mul_pos hδ hδ) haj]
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hlow
  have hfl : Tendsto (fun n : ℕ => ⌊(n : ℝ) * Real.exp (-R)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos _))
  filter_upwards [monotone_ratio_lower hv hrv hR hδ, hfl.eventually_ge_atTop (max J (M + 1)),
    eventually_ge_atTop (max J (M + 1))] with n hn hfln hnM y hy
  let j := ⌊(n : ℝ) * Real.exp y⌋₊
  have hjge : max J (M + 1) ≤ j := hfln.trans (Nat.floor_le_floor
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hy).1) (Nat.cast_nonneg n)))
  have hjM : ¬ j ≤ (M : ℕ) := by have := (le_max_right J ((M : ℕ) + 1)).trans hjge; omega
  have hnM' : ¬ n ≤ (M : ℕ) := by have := (le_max_right J ((M : ℕ) + 1)).trans hnM; omega
  have htj : truncatedScale a M j = a j := by simp [truncatedScale, hjM]
  have htn : truncatedScale a M n = a n := by simp [truncatedScale, hnM']
  have hja := (hJ j ((le_max_left _ _).trans hjge)).2
  have hna := (hJ n ((le_max_left _ _).trans hnM)).1
  have han : 0 < a n := ha.pos n (by omega)
  have hvn : 0 < v n := hv.2.1 n (by omega)
  have hEB : Real.exp (γ * y) ≤ B := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ha.index_pos.le)
  have hE : 0 < Real.exp (γ * y) := Real.exp_pos _
  change _ ≤ truncatedScale a M j / truncatedScale a M n + ε
  rw [htj, htn]
  have h1 : (1 - δ) * Real.exp (γ * y) * v n ≤ v j := (le_div_iff₀ hvn).mp (hn y hy)
  have h2 : (1 - δ) * ((1 - δ) * Real.exp (γ * y) * ((1 - δ) * a n)) ≤ a j := by
    refine le_trans ?_ hja
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by linarith)
    exact mul_le_mul_of_nonneg_left hna (mul_nonneg (by linarith) hE.le)
  have h3 : (1 - δ) ^ 3 * Real.exp (γ * y) ≤ a j / a n := by
    rw [le_div_iff₀ han]
    calc
      _ = (1 - δ) * ((1 - δ) * Real.exp (γ * y) * ((1 - δ) * a n)) := by ring
      _ ≤ _ := h2
  have h4 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith [sq_nonneg δ, mul_pos hδ hδ]
  have h5 : (1 - 3 * δ) * Real.exp (γ * y) ≤ a j / a n :=
    (mul_le_mul_of_nonneg_right h4 hE.le).trans h3
  have h6 : 3 * δ * Real.exp (γ * y) ≤ ε :=
    (mul_le_mul_of_nonneg_left hEB (by positivity)).trans hδε
  linarith

/-- The exponential clock of a bounded path is at most the integral of the relative rate, up to a
given error, for large indices. -/
theorem eventually_clock_le_lintegral_rate (ha : IsScale γ a) (M : ℕ+) (T : ℝ≥0) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ+ in atTop, ∀ x : DLoc, (∀ t ≤ T, |x.1 t| ≤ R) →
      ENNReal.ofReal (exponentialClock γ x.1 T) ≤
        (∫⁻ s in Ioi (0 : ℝ), relativeRate (truncatedScale a M) n (x.1 s.toNNReal : EReal)) +
          ENNReal.ofReal ε := by
  let η := ε / ((T : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hev : ∀ᶠ n : ℕ+ in atTop, ∀ y : ℝ, |y| ≤ R → Real.exp (γ * y) ≤
      truncatedScale a M ⌊(n : ℝ) * Real.exp y⌋₊ / truncatedScale a M n + η :=
    PNat.tendsto_comp_val_iff.mpr tendsto_id |>.eventually
      (eventually_exp_le_truncatedRate ha M hR hη)
  filter_upwards [hev] with n hn x hx
  rw [← clock_eq_ofReal_exponentialClock x.2, clock]
  calc
    _ ≤ ∫⁻ s in Ioc 0 (T : ℝ), (relativeRate (truncatedScale a M) n (x.1 s.toNNReal : EReal) +
        ENNReal.ofReal η) := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      refine (ENNReal.ofReal_le_ofReal (hn _ (hx _ hsT))).trans ?_
      exact ENNReal.ofReal_add_le
    _ = (∫⁻ s in Ioc 0 (T : ℝ), relativeRate (truncatedScale a M) n (x.1 s.toNNReal : EReal)) +
        ENNReal.ofReal (η * T) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul hη.le]
    _ ≤ _ := by
      refine add_le_add (lintegral_mono_set Ioc_subset_Ioi_self) (ENNReal.ofReal_le_ofReal ?_)
      have h : η * ((T : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

/-- Compact J₁ convergence gives a common bound on the paths. -/
theorem exists_bound_of_tendsto_restrict {x : ℕ → DLoc} {x₀ : DLoc} {T : ℝ≥0}
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop, ∀ t ≤ T, |(x n).1 t| ≤ R := by
  obtain ⟨σ, -, hσ⟩ := tendsto_iff_exists_timeChange.mp hx
  obtain ⟨B, hB⟩ := (isBounded_range (DLoc.restrict T x₀)).exists_norm_le
  refine ⟨|B| + 1, by positivity, ?_⟩
  filter_upwards [hσ.eventually_lt_const zero_lt_one] with n hn t ht
  let q : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.2, NNReal.coe_le_coe.mpr ht⟩
  let r := (σ n).symm q
  have hbd : BddAbove (range fun t =>
      dist (DLoc.restrict T (x n) (σ n t)) (DLoc.restrict T x₀ t)) := by
    simpa only [dist_comm] using
      bddAbove_range_dist (DLoc.restrict T x₀) (DLoc.restrict T (x n)) (σ n)
  have hpoint := le_ciSup hbd r
  have hsq : σ n r = q := (σ n).apply_symm_apply q
  rw [hsq] at hpoint
  have hd := hpoint.trans hn.le
  have hb := hB _ (mem_range_self r)
  rw [Real.norm_eq_abs] at hb
  rw [Real.dist_eq] at hd
  have hq : DLoc.restrict T (x n) q = (x n).1 t := rfl
  rw [hq] at hd
  have h1 := abs_sub_abs_le_abs_sub ((x n).1 t) (DLoc.restrict T x₀ r)
  linarith [le_abs_self B]

end SelfSimilarMarkovChains.Lemma4_8
