/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Proofs.Proposition5_1Aux

/-! # The proof of Proposition 5.1 -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open SelfSimilarMarkovChains.Proposition5_1

namespace SelfSimilarMarkovChains


private noncomputable def logEReal (x : ℝ) : EReal := if x = 0 then ⊥ else (Real.log x : EReal)

private lemma logEReal_of_ne {x : ℝ} (hx : x ≠ 0) : logEReal x = (Real.log x : EReal) := by
  simp [logEReal, hx]

private lemma continuousOn_logEReal : ContinuousOn logEReal (Ici 0) := by
  intro x hx
  by_cases hzero : x = 0
  · subst x
    have hpos : ContinuousWithinAt logEReal (Ioi 0) 0 := by
      rw [ContinuousWithinAt, show logEReal 0 = ⊥ by simp [logEReal]]
      apply (EReal.tendsto_coe_atBot.comp Real.tendsto_log_nhdsGT_zero).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [logEReal_of_ne hy.ne']
    have hset : (Ici 0 : Set ℝ) = insert 0 (Ioi 0) := by ext y; simp
    rw [hset]
    exact hpos.insert
  · have hev : ∀ᶠ y in 𝓝[Ici 0] x, logEReal y = (Real.log y : EReal) := by
      apply (eventually_ne_nhds hzero).filter_mono nhdsWithin_le_nhds |>.mono
      intro y hy
      exact logEReal_of_ne hy
    exact (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt_of_eq
      (Real.continuousAt_log hzero).continuousWithinAt rfl).congr_of_eventuallyEq
        hev (logEReal_of_ne hzero)

private noncomputable def logTransform (f : EReal → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then f ⊥ else f (logEReal x) / (1 - x)

private noncomputable def logBase (f : EReal → ℝ) (x : ℝ) : ℝ := f (logEReal x) / (1 - x)

private lemma continuousOn_logBase {f : EReal → ℝ} (hf : Continuous f)
    (hf0 : ∀ᶠ x in 𝓝 0, f x = 0) : ContinuousOn (logBase f) (Ici 0) := by
  intro x hx
  by_cases h1 : x = 1
  · subst x
    have hlog1 : logEReal 1 = 0 := by simp [logEReal]
    have hz : {z : EReal | f z = 0} ∈ 𝓝 (logEReal 1) := by rw [hlog1]; exact hf0
    have hev : ∀ᶠ y in 𝓝[Ici 0] 1, f (logEReal y) = 0 :=
      (continuousOn_logEReal 1 (by norm_num)).eventually hz
    refine (show ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici 0) 1 from
      continuousWithinAt_const).congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_) ?_
    · rw [logBase, hy, zero_div]
    · have hzero : f (0 : EReal) = 0 :=
        hf0.self_of_nhds
      simp [logBase, logEReal, hzero]
  · exact (hf.continuousAt.comp_continuousWithinAt (continuousOn_logEReal x hx)).div
      (continuousWithinAt_const.sub continuousWithinAt_id) (sub_ne_zero.2 (Ne.symm h1))

private lemma continuous_logTransform {f : EReal → ℝ} (hf : Continuous f)
    (hf0 : ∀ᶠ x in 𝓝 0, f x = 0) : Continuous (logTransform f) := by
  unfold logTransform
  apply continuous_if_le continuous_id continuous_const
  · exact continuous_const.continuousOn
  · exact continuousOn_logBase hf hf0
  · intro x hx
    simp only [id_eq] at hx
    subst x
    simp [logEReal]

private lemma logTransform_eq_base {f : EReal → ℝ} {x : ℝ} (hx : 0 < x) :
    logTransform f x = logBase f x := by simp [logTransform, not_le_of_gt hx, logBase]

private lemma logTransform_zero {f : EReal → ℝ} (hf0 : f 0 = 0) :
    logTransform f 1 = 0 := by simp [logTransform, logEReal, hf0]

private lemma jumpTerm_logTransform {p : ℕ+ → PMF ℕ+} {f : EReal → ℝ}
    (hf0 : f 0 = 0) (hp : ∀ n k, n < k → p n k = 0) (n k : ℕ+) :
    jumpTerm p n (logTransform f) k = f (Real.log k - Real.log n) * (p n k).toReal := by
  by_cases hk : k ≤ n
  · have hn : (0 : ℝ) < n := by positivity
    have hk0 : (0 : ℝ) < k := by positivity
    set x : ℝ := (k : ℝ) / n with hx
    have hx0 : 0 < x := div_pos hk0 hn
    have hx1 : x ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hk)
    have hlog : Real.log k - Real.log n = Real.log x := by rw [hx, Real.log_div hk0.ne' hn.ne']
    change (1 - x) * logTransform f x * (p n k).toReal = f (Real.log k - Real.log n) *
      (p n k).toReal
    rw [logTransform_eq_base hx0, logBase, logEReal_of_ne hx0.ne']
    rw [← EReal.coe_sub, hlog]
    rcases eq_or_ne x 1 with hx1' | hne
    · rw [hx1']
      simp [hf0]
    · field_simp
  · have hz : p n k = 0 := hp n k (lt_of_not_ge hk)
    unfold jumpTerm
    simp [hz]

private lemma integral_logImage_ereal {m : Measure ℝ} {f : EReal → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂logImage m = ∫ y in Ioo 0 1, (1 - y)⁻¹ * f (Real.log y) ∂m :=
  integral_logImage (f := fun x : ℝ => f x)
    (hf.measurable.comp continuous_coe_real_ereal.measurable)

private lemma a1_logImage {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {m : Measure ℝ} [IsFiniteMeasure m]
    (hm0 : m {0} = 0) (hm : m (Icc 0 1)ᶜ = 0) (hp : ∀ n k, n < k → p n k = 0)
    (hWeak : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+, jumpTerm p n f k) atTop (𝓝 (∫ x, f x ∂m))) :
    A1 p a (logImage m) := by
  intro f hf hf0
  have hfz : f (0 : EReal) = 0 := hf0.self_of_nhds
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
  have hmeas : Measurable (fun x : ℝ => f x) :=
    hf.measurable.comp continuous_coe_real_ereal.measurable
  have hs : ∀ᵐ x ∂m, x ∈ Icc 0 1 := by rw [ae_iff]; exact hm
  have hz : ∀ᵐ x ∂m, x ≠ 0 := by rw [ae_iff]; simpa using hm0
  have hlim := hWeak (logTransform f) (continuous_logTransform hf hf0)
  have hlimit : ∫ x, logTransform f x ∂m = ∫ x : ℝ, f x ∂logImage m := by
    rw [integral_logImage_ereal hf, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hs, hz] with x hx hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    by_cases hx1 : x = 1
    · rw [hx1, logTransform_zero hfz]
      simp
    · rw [logTransform_eq_base hxpos, logBase, logEReal_of_ne hx0,
        Set.indicator_of_mem (show x ∈ Ioo 0 1 from ⟨hxpos, lt_of_le_of_ne hx.2 hx1⟩)]
      ring
  convert hlim using 1
  · funext n
    rw [jumpLaw_integral_eq_tsum n hmeas C (fun k _ ↦ hC _ (Set.mem_univ _))]
    simpa only [EReal.coe_sub] using congrArg (fun z => a n * z)
      (tsum_congr fun k ↦ (jumpTerm_logTransform hfz hp n k).symm)
  · rw [hlimit]

private lemma integrable_of_bound_on_Icc {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : ∀ᵐ x ∂m, x ∈ Icc 0 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {B : ℝ} (hB : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ B) : Integrable f m := by
  let F := (Icc 0 1).indicator f
  have hmeas : AEStronglyMeasurable F m := by
    apply (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
    exact (hf.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc
  have hbound : ∀ x, ‖F x‖ ≤ B := by
    intro x
    by_cases hx : x ∈ Icc 0 1
    · simp only [F, Set.indicator_of_mem hx]
      exact hB x hx
    · simp only [F, Set.indicator_of_notMem hx, norm_zero]
      exact (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hF : Integrable F m := ⟨hmeas, .of_bounded (C := B) (ae_of_all m hbound)⟩
  apply hF.congr
  filter_upwards [hm] with x hx
  exact Set.indicator_of_mem hx f

private noncomputable def laplaceRatio (β : ℝ) (x : ℝ) : ℝ :=
  -dslope (fun y : ℝ => y ^ β) 1 x

private lemma continuousOn_laplaceRatio {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (laplaceRatio β) (Ici 0) := by
  intro x hx
  by_cases h1 : x = 1
  · subst x
    exact (continuousAt_dslope_same.2
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).differentiableAt).neg.continuousWithinAt
  · exact ((continuousAt_dslope_of_ne h1).2 (Real.continuousAt_rpow_const x β (by
      rcases eq_or_ne x 0 with rfl | h
      · exact Or.inr hβ.le
      · exact Or.inl h))).neg.continuousWithinAt

private lemma laplaceRatio_eq {β : ℝ} {x : ℝ} (hx : x ≠ 1) :
    laplaceRatio β x = (x ^ β - 1) / (1 - x) := by
  rw [laplaceRatio, dslope_of_ne _ hx, slope_def_field, Real.one_rpow]
  rw [show x - 1 = -(1 - x) by ring, div_neg, neg_neg]

private lemma laplaceRatio_one {β : ℝ} : laplaceRatio β 1 = -β := by
  rw [laplaceRatio, dslope_same, Real.deriv_rpow_const, Real.one_rpow, mul_one]

private lemma laplaceRatio_neg {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : x ∈ Icc 0 1) :
    laplaceRatio β x < 0 := by
  by_cases hx1 : x = 1
  · rw [hx1, laplaceRatio_one]
    exact neg_neg_of_pos hβ
  · rw [laplaceRatio_eq hx1]
    exact div_neg_of_neg_of_pos (sub_neg.2 (Real.rpow_lt_one hx.1 (lt_of_le_of_ne hx.2 hx1) hβ))
      (sub_pos.2 (lt_of_le_of_ne hx.2 hx1))

private noncomputable def laplaceIntegrand (β : ℝ) (x : ℝ) : ℝ :=
  Real.exp (β * x) - 1 - β * x * (Icc (-1) 1).indicator 1 x

private lemma measurable_laplaceIntegrand (β : ℝ) : Measurable (laplaceIntegrand β) :=
  ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub measurable_const).sub
    ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Icc))

private lemma laplace_neg_logImage {m : Measure ℝ} [IsFiniteMeasure m]
    (hmne : m ≠ 0) (hm0 : m {0} = 0) (_hmc : m {Real.exp (-1)} = 0)
    (hm : m (Icc 0 1)ᶜ = 0) {β : ℝ} (hβ : 0 < β) :
    laplaceExponent 0 ((∫ x in Icc (-1) 1, x ∂logImage m) - m.real {1})
      (logImage m) β < 0 := by
  have hs : ∀ᵐ x ∂m, x ∈ Icc 0 1 := by rw [ae_iff]; exact hm
  have hz : ∀ᵐ x ∂m, x ≠ 0 := by rw [ae_iff]; simpa using hm0
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  let G := (Ici (Real.exp (-1))).indicator (bothClip (Real.exp (-1)) logRatio)
  let H := fun x : ℝ => (1 - x)⁻¹ * laplaceIntegrand β (Real.log x)
  have hnorm : ∀ x, ‖bothClip (Real.exp (-1)) logRatio x‖ ≤ 3 :=
    norm_bothClip_le hc (Real.exp_lt_one_iff.2 (by norm_num)).le (by norm_num)
      (fun x hx ↦ norm_logRatio_le_three hx)
  have hb : (∫ x in Icc (-1) 1, x ∂logImage m) - m.real {1} = ∫ x, G x ∂m := by
    have hpow : ∫ x in Icc (-1) 1, x ∂logImage m =
        ∫ x in Ico (Real.exp (-1)) 1, logRatio x ∂m := by
      simpa using integral_logImage_logPower (m := m) (R := logRatio) 1 (fun x hx ↦ by
        rw [logRatio_eq (ne_of_lt hx.2), pow_one])
    have hdecomp := integral_cutoff_clip hc (Real.exp_lt_one_iff.2 (by norm_num)).le
      (by norm_num) continuousOn_logRatio hnorm hs
    rw [hpow, hdecomp, logRatio_one]
    ring
  have hI : ∫ x, laplaceIntegrand β x ∂logImage m = ∫ x, H x ∂m := by
    rw [integral_logImage (measurable_laplaceIntegrand β), ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hs, hz] with x hx hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    by_cases hx1 : x = 1
    · subst x
      simp [H, laplaceIntegrand]
    · rw [Set.indicator_of_mem (show x ∈ Ioo 0 1 from
        ⟨hxpos, lt_of_le_of_ne hx.2 hx1⟩)]
  have hpoint : ∀ x ∈ Icc 0 1, x ≠ 0 →
      β * G x + H x = laplaceRatio β x := by
    intro x hx hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    dsimp only [H]
    by_cases hx1 : x = 1
    · subst x
      rw [laplaceRatio_one]
      simp [G, laplaceIntegrand, bothClip, leftClip, rightClip, logRatio_one]
    · by_cases hcx : Real.exp (-1) ≤ x
      · have hmem : x ∈ Icc (Real.exp (-1)) 1 := ⟨hcx, hx.2⟩
        have hl0 : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx.2
        have hl1 : -1 ≤ Real.log x := by
          rw [← Real.log_exp (-1)]
          exact Real.log_le_log (Real.exp_pos (-1)) hcx
        dsimp only [G]
        rw [Set.indicator_of_mem (show x ∈ Ici (Real.exp (-1)) from hcx),
          bothClip_eq_right hc hmem, logRatio_eq hx1,
          laplaceIntegrand, laplaceRatio_eq hx1,
          Set.indicator_of_mem (show Real.log x ∈ Icc (-1) 1 from
            ⟨hl1, hl0.trans (by norm_num)⟩), Real.rpow_def_of_pos hxpos]
        simp only [Pi.one_apply, mul_one]
        rw [mul_comm (Real.log x) β]
        field_simp
        ring
      · have hclt : x < Real.exp (-1) := lt_of_not_ge hcx
        have hl1 : Real.log x < -1 := by
          rw [← Real.log_exp (-1)]
          exact Real.log_lt_log hxpos hclt
        dsimp only [G]
        rw [Set.indicator_of_notMem
          (show x ∉ Ici (Real.exp (-1)) from not_le_of_gt hclt), laplaceIntegrand,
          laplaceRatio_eq hx1, Set.indicator_of_notMem (by
            simp only [mem_Icc, not_and_or, not_le]
            exact Or.inl hl1), Real.rpow_def_of_pos hxpos]
        simp only [mul_zero]
        rw [mul_comm (Real.log x) β]
        field_simp
        ring
  have hcont : ContinuousOn (laplaceRatio β) (Ici 0) := continuousOn_laplaceRatio hβ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hRi : Integrable (laplaceRatio β) m := integrable_of_bound_on_Icc hs hcont hC
  have hHR : (fun x => β * G x + H x) =ᵐ[m] laplaceRatio β := by
    filter_upwards [hs, hz] with x hx hx0
    exact hpoint x hx hx0
  have hHi : Integrable (fun x => β * G x + H x) m := hRi.congr hHR.symm
  have hGi : Integrable G m := by
    dsimp only [G]
    exact (integrable_of_bound_on_Icc hs (continuous_bothClip hc continuousOn_logRatio).continuousOn
      (fun x _ ↦ hnorm x)).indicator measurableSet_Ici
  have hH : Integrable H m := by
    have hs := hHi.sub (hGi.const_mul β)
    apply hs.congr
    filter_upwards with x
    simp
  have hid : laplaceExponent 0 ((∫ x in Icc (-1) 1, x ∂logImage m) - m.real {1})
      (logImage m) β = ∫ x, laplaceRatio β x ∂m := by
    rw [laplaceExponent]
    change 0 ^ 2 * β ^ 2 / 2 +
      ((∫ x in Icc (-1) 1, x ∂logImage m) - m.real {1}) * β +
        ∫ x, laplaceIntegrand β x ∂logImage m = ∫ x, laplaceRatio β x ∂m
    rw [hb, hI]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      zero_add]
    rw [mul_comm (∫ x, G x ∂m) β, ← integral_const_mul,
      ← integral_add (hGi.const_mul β) hH, integral_congr_ae hHR]
  rw [hid]
  have hpos : 0 < ∫ x, -laplaceRatio β x ∂m := by
    apply (integral_pos_iff_support_of_nonneg_ae
      (hs.mono fun x hx ↦ neg_nonneg.2 (laplaceRatio_neg hβ hx).le) hRi.neg).2
    apply pos_iff_ne_zero.2
    intro hzero
    apply hmne
    apply Measure.measure_univ_eq_zero.1
    calc
      m Set.univ = (m.restrict (Function.support fun x => -laplaceRatio β x)) Set.univ := by
        exact congrArg (fun μ : Measure ℝ => μ Set.univ)
          (Measure.restrict_eq_self_of_ae_mem (by
            filter_upwards [hs] with x hx
            exact neg_ne_zero.2 (laplaceRatio_neg hβ hx).ne)).symm
      _ = m (Function.support fun x => -laplaceRatio β x) := Measure.restrict_apply_univ _
      _ = 0 := hzero
  rw [integral_neg] at hpos
  linarith


private lemma logImage_Ioi_zero {m : Measure ℝ} : logImage m (Ioi 0) = 0 := by
  rw [logImage, Measure.map_apply Real.measurable_log measurableSet_Ioi]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (Real.measurable_log measurableSet_Ioi)]
  have heq : Real.log ⁻¹' Ioi 0 ∩ Ioo 0 1 = ∅ := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
    rintro ⟨hxlog, hx0, hx1⟩
    have hxneg : Real.log x < 0 := Real.log_neg hx0 hx1
    linarith
  rw [heq, measure_empty]

private lemma integral_logImage_trunc_eq {m : Measure ℝ} :
    ∫ x in Icc (-1) 1, x ∂logImage m = ∫ x in Icc (-1) 0, x ∂logImage m := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  have hz : ∀ᵐ x ∂logImage m, x ∉ Ioi 0 := by
    rw [ae_iff]
    apply measure_mono_null ?_ logImage_Ioi_zero
    intro x hx
    exact not_not.mp hx
  filter_upwards [hz] with x hx
  change (Icc (-1) 1).indicator (fun y => y) x = (Icc (-1) 0).indicator (fun y => y) x
  by_cases hx0 : x ≤ 0
  · by_cases hx1 : -1 ≤ x
    · have hxle : x ≤ 1 := hx0.trans zero_le_one
      simp [Set.indicator, mem_Icc, hx0, hx1, hxle]
    · simp [Set.indicator, mem_Icc, hx0, hx1]
  · exact False.elim (hx (show x ∈ Ioi 0 from lt_of_not_ge hx0))

/-- The proof of Proposition 5.1. -/
public theorem proposition5_1_proof {p : ℕ+ → PMF ℕ+} : Proposition5_1 p := by
  intro a γ m _ hscale hmne hm hm0 hmc hp hWeak
  dsimp only
  have hpow : ∫ x in Icc (-1) 1, x ∂logImage m =
      ∫ x in Ico (Real.exp (-1)) 1, logRatio x ∂m := by
    simpa using integral_logImage_logPower (m := m) (R := logRatio) 1 (fun x hx ↦ by
      rw [logRatio_eq (ne_of_lt hx.2), pow_one])
  have hb : (∫ x in Icc (-1) 1, x ∂logImage m) - m.real {1} =
      ∫ x in Ico (Real.exp (-1)) 1, Real.log x / (1 - x) ∂m - m.real {1} := by
    rw [hpow]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact logRatio_eq (ne_of_lt hx.2)
  have ht := integral_logImage_trunc_eq (m := m)
  refine ⟨logImage_min_abs_lt_top, isLevyMeasure_logImage hmc, by simpa only [ht] using hb,
    a1_logImage hm0 hm hp hWeak, by simpa only [ht] using a2_logImage hscale hm0 hmc hm hp hWeak,
    fun β _ ↦ upwardTailBound_of_nonincreasing hp β, ?_⟩
  intro β₀ hβ₀
  exact {
    index_lt := hβ₀
    tail := upwardTailBound_of_nonincreasing hp β₀
    laplace_neg := by simpa only [ht] using
      laplace_neg_logImage hmne hm0 hmc hm (hscale.index_pos.trans hβ₀)
    moment := fun n ↦ hasMoment_of_nonincreasing hp (hscale.index_pos.trans hβ₀).le n }


end SelfSimilarMarkovChains
