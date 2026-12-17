/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Probability.TimeChange.ChainFosterDrift
public import BGW.Probability.TimeChange.ChainFosterDriftAuxCutoffs

/-!
# Integrability and convergence of normalized power drifts
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

namespace PowerDriftAux

open BGW.Probability.TimeChange


private noncomputable def erealExp (x : EReal) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else if x = ⊥ then 0 else ENNReal.ofReal (Real.exp x.toReal)

private lemma erealExp_real (x : ℝ) : erealExp (x : EReal) = ENNReal.ofReal (Real.exp x) := by
  simp [erealExp]

private lemma erealExp_zero : erealExp 0 = 1 := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) by simp, erealExp_real]
  simp

private lemma continuous_erealExp : Continuous erealExp := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases htop : x = ⊤
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    have h : Tendsto (fun y : EReal => ENNReal.ofReal (Real.exp y.toReal))
        (𝓝[≠] (⊤ : EReal)) (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_nhds_top.mpr
        (Real.tendsto_exp_atTop.comp EReal.tendsto_toReal_atTop)
    simpa [erealExp] using h.congr' (by
      have hb : ∀ᶠ y in 𝓝[≠] (⊤ : EReal), y ≠ ⊥ :=
        mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds_iff.mpr (by simp))
      filter_upwards [self_mem_nhdsWithin, hb] with y hy hbot
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp [erealExp, hy, hbot])
  by_cases hbot : x = ⊥
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    have h : Tendsto (fun y : EReal => ENNReal.ofReal (Real.exp y.toReal))
        (𝓝[≠] (⊥ : EReal)) (𝓝 0) := by
      change Tendsto ((fun y : ℝ => ENNReal.ofReal (Real.exp y)) ∘ EReal.toReal)
        (𝓝[≠] (⊥ : EReal)) (𝓝 0)
      simpa using (ENNReal.tendsto_ofReal Real.tendsto_exp_atBot).comp
        EReal.tendsto_toReal_atBot
    simpa [erealExp] using h.congr' (by
      have ht : ∀ᶠ y in 𝓝[≠] (⊥ : EReal), y ≠ ⊤ :=
        mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds_iff.mpr (by simp))
      filter_upwards [self_mem_nhdsWithin, ht] with y hy htop
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp [erealExp, hy, htop])
  have hx : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 x := by
    exact (Set.finite_singleton ⊤).insert ⊥ |>.isClosed.compl_mem_nhds (by simp [hbot, htop])
  have hreal : ContinuousAt EReal.toReal x := EReal.continuousOn_toReal.continuousAt hx
  have h := ENNReal.continuous_ofReal.continuousAt.comp'
    (Real.continuous_exp.continuousAt.comp' hreal)
  change ContinuousAt (fun y : EReal => ENNReal.ofReal (Real.exp y.toReal)) x at h
  rw [ContinuousAt, show erealExp x = ENNReal.ofReal (Real.exp x.toReal) by
    simp [erealExp, htop, hbot]]
  apply h.congr'
  filter_upwards [hx] with y hy
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
  simp [erealExp, hy.1, hy.2]


open BGW.Probability.TimeChange

private lemma eventually_vagueExtend_zero {f : C(VagueRatioState, ℝ)}
    (hf : HasCompactSupport f) : ∀ᶠ z in 𝓝 (1 : ℝ≥0∞), vagueRatioExtend f z = 0 := by
  let K : Set ℝ≥0∞ := Subtype.val '' tsupport f
  have hK : IsCompact K := hf.image continuous_subtype_val
  have h1 : (1 : ℝ≥0∞) ∉ K := by
    rintro ⟨y, -, hy⟩
    exact y.property hy
  have hn : Kᶜ ∈ 𝓝 (1 : ℝ≥0∞) := hK.isClosed.compl_mem_nhds h1
  filter_upwards [hn] with z hz
  by_cases hz1 : z = 1
  · simp [vagueRatioExtend, hz1]
  · simp only [vagueRatioExtend, hz1, ↓reduceDIte]
    by_contra hne
    exact hz ⟨⟨z, hz1⟩, subset_tsupport f hne, rfl⟩

private lemma continuous_vagueExtend (f : C(VagueRatioState, ℝ))
    (hf : HasCompactSupport f) : Continuous (vagueRatioExtend f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 1
  · subst z
    have h : ContinuousAt (fun _ : ℝ≥0∞ => (0 : ℝ)) 1 := continuousAt_const
    rw [ContinuousAt, show vagueRatioExtend f 1 = 0 by simp [vagueRatioExtend]]
    apply h.congr'
    filter_upwards [eventually_vagueExtend_zero hf] with y hy
    exact hy.symm
  have hcompl : ({1}ᶜ : Set ℝ≥0∞) ∈ 𝓝 z := compl_singleton_mem_nhds_iff.mpr hz
  have hOn : ContinuousOn (vagueRatioExtend f) {1}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply f.continuous.congr
    intro y
    change f ⟨y.val, y.property⟩ = vagueRatioExtend f y.val
    simp [vagueRatioExtend, y.property]
  exact hOn.continuousAt hcompl


private noncomputable def erealTest (f : C(VagueRatioState, ℝ)) (x : EReal) : ℝ :=
  vagueRatioExtend f (erealExp x)

private lemma continuous_erealTest (f : C(VagueRatioState, ℝ)) (hf : HasCompactSupport f) :
    Continuous (erealTest f) := (continuous_vagueExtend f hf).comp continuous_erealExp

private lemma erealTest_real (f : C(VagueRatioState, ℝ)) (x : ℝ) :
    erealTest f (x : EReal) = vagueRatioExtend f (vagueRatioExp x) := by
  simp [erealTest, erealExp_real, vagueRatioExp]

private lemma erealTest_zero_near (f : C(VagueRatioState, ℝ)) (hf : HasCompactSupport f) :
    ∀ᶠ x in 𝓝 (0 : EReal), erealTest f x = 0 := by
  have h := (continuous_erealExp.tendsto (0 : EReal)).eventually
    (show ∀ᶠ z in 𝓝 (erealExp (0 : EReal)), vagueRatioExtend f z = 0 by
      rw [erealExp_zero]
      exact eventually_vagueExtend_zero hf)
  exact h

private noncomputable def scale0 (a : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else a n

private noncomputable def jumpMeasure (p : ℕ+ → PMF ℕ+) (n : ℕ) : Measure ℝ :=
  if h : 0 < n then jumpLaw p ⟨n, h⟩ else 0

private lemma jumpMeasure_of_pos (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    jumpMeasure p n = jumpLaw p ⟨n, hn⟩ := by
  change (if h : 0 < n then jumpLaw p ⟨n, h⟩ else 0) = _
  simp only [hn, dite_true]

private lemma jumpMeasure_val (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    jumpMeasure p n.val = jumpLaw p n := by
  rcases n with ⟨n, hn⟩
  simp [jumpMeasure, hn]

private lemma ratio_convergence_of_a1 {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    (hA1 : A1 p a Pi) (f : C(VagueRatioState, ℝ)) (hf : HasCompactSupport f) :
    Tendsto (fun n : ℕ => scale0 a n * ∫ y : ℝ,
      vagueRatioExtend f (vagueRatioExp y) ∂jumpMeasure p n) atTop
      (𝓝 (∫ y : ℝ, vagueRatioExtend f (vagueRatioExp y) ∂Pi)) := by
  have h := hA1 (erealTest f) (continuous_erealTest f hf) (erealTest_zero_near f hf)
  have h' : Tendsto (fun n : ℕ+ => scale0 a n.val * ∫ y : ℝ,
      vagueRatioExtend f (vagueRatioExp y) ∂jumpMeasure p n.val) atTop
      (𝓝 (∫ y : ℝ, vagueRatioExtend f (vagueRatioExp y) ∂Pi)) := by
    simpa only [scale0, PNat.ne_zero, ↓reduceIte, jumpMeasure_val, erealTest_real] using h
  exact PNat.tendsto_comp_val_iff.mp h'


private noncomputable def powerKernel (p : ℕ+ → PMF ℕ+) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n =>
    if h : 0 < n then (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0

private lemma powerKernel_isMarkov (p : ℕ+ → PMF ℕ+) : IsMarkovKernel (powerKernel p) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure (if h : 0 < n then
      (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ)) else Measure.dirac 0)
    split_ifs with h
    · infer_instance
    · infer_instance

private lemma powerKernel_apply_of_pos (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    powerKernel p n = (p ⟨n, hn⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ)) := by
  change (if h : 0 < n then (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0) = _
  simp only [hn, dite_true]

private lemma powerKernel_apply_zero (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    powerKernel p n {0} = 0 := by
  change (if h : 0 < n then (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0) {0} = 0
  simp only [hn, dite_true]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)]
  have he : (fun k : ℕ+ => (k : ℕ)) ⁻¹' {0} = ∅ := by
    ext k
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact_mod_cast k.ne_zero
  rw [he]
  simp

private noncomputable def powerData (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (Pi : Measure ℝ)
    (b σ : ℝ) : LogJumpGeneratorData where
  P := powerKernel p
  a := scale0 a
  Pi := Pi
  b := b
  σ := ⟨|σ|, abs_nonneg σ⟩

private lemma logRatioJumpLaw_powerKernel (p : ℕ+ → PMF ℕ+) (n : ℕ) :
    logRatioJumpLaw (powerKernel p) n = jumpMeasure p n := by
  by_cases hn : n = 0
  · simp [logRatioJumpLaw, jumpMeasure, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp only [logRatioJumpLaw, hn, ↓reduceIte]
    rw [powerKernel_apply_of_pos p hp, jumpMeasure_of_pos p hp,
      Measure.map_map (by fun_prop) (measurable_of_countable _)]
    rfl

private lemma logRatioJumpLaw_powerData (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (Pi : Measure ℝ)
    (b σ : ℝ) (n : ℕ) :
    logRatioJumpLaw (powerData p a Pi b σ).P n = jumpMeasure p n := by
  by_cases hn : n = 0
  · simp [logRatioJumpLaw, jumpMeasure, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp only [logRatioJumpLaw, hn, ↓reduceIte]
    change (powerKernel p n).map (fun k : ℕ => Real.log k - Real.log n) = jumpMeasure p n
    rw [powerKernel_apply_of_pos p hp, jumpMeasure_of_pos p hp,
      Measure.map_map (by fun_prop) (measurable_of_countable _)]
    rfl

private lemma powerData_valid {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {γ b σ : ℝ}
    (hs : IsScale γ a) (hPi : IsLevyMeasure Pi) : (powerData p a Pi b σ).Valid := by
  refine ⟨powerKernel_isMarkov p, ?_, ?_, ?_, hPi.zero, hPi.neg_one, hPi.one, ?_⟩
  · intro n hn
    exact powerKernel_apply_zero p hn
  · intro n
    change 0 ≤ scale0 a n
    by_cases hn : n = 0
    · simp [scale0, hn]
    · simpa [scale0, hn] using (hs.pos n (Nat.one_le_iff_ne_zero.mpr hn)).le
  · change ∀ᶠ n in atTop, 0 < scale0 a n
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [scale0, Nat.ne_of_gt hn, hs.pos n hn]
  · apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))).mp
    exact hPi.lintegral_lt_top.ne


private lemma eventually_pnat_of_nat {q : ℕ → Prop} (h : ∀ᶠ n in atTop, q n) :
    ∀ᶠ n : ℕ+ in atTop, q n.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨⟨N + 1, Nat.succ_pos _⟩, fun n hn => hN n.val ?_⟩
  have hn' : N + 1 ≤ n.val := by exact_mod_cast hn
  omega

/-- A finite upward tail bound gives, for large `n`, integrability of the exponential on `[1, ∞)`
against the jump law and a uniform bound on its integral multiplied by the scale. -/
lemma eventual_tail_control {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ β : ℝ}
    (hs : IsScale γ a) (htail : UpwardTailBound p a β) :
    ∃ A : ℝ, ∀ᶠ n : ℕ+ in atTop,
      IntegrableOn (fun x : ℝ => Real.exp (β * x)) (Ici 1) (jumpLaw p n) ∧
      a n * ∫ x in Ici (1 : ℝ), Real.exp (β * x) ∂jumpLaw p n ≤ A := by
  rw [UpwardTailBound, limsup_eq] at htail
  obtain ⟨C, hC, hCtop⟩ := sInf_lt_iff.mp htail
  refine ⟨C.toReal, ?_⟩
  filter_upwards [hC] with n hn
  have ha : 0 < a n := hs.pos n n.pos
  have hprod : ENNReal.ofReal (a n) *
      (∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) < ⊤ :=
    hn.trans_lt hCtop
  have hL : (∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right hprod.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hi : IntegrableOn (fun x : ℝ => Real.exp (β * x)) (Ici 1) (jumpLaw p n) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x => Real.exp_nonneg (β * x))).mp
    exact hL.ne
  refine ⟨hi, ?_⟩
  have hreal := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top hCtop.ne hn) hCtop.ne).2 hn
  have hI : (∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n).toReal =
      ∫ x in Ici (1 : ℝ), Real.exp (β * x) ∂jumpLaw p n := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => Real.exp_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun x => Real.exp_nonneg _)]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, hI] using hreal

private lemma upwardTailBound_powerData {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {γ b σ β : ℝ}
    (hs : IsScale γ a) (htail : UpwardTailBound p a β) :
    BGW.Probability.TimeChange.UpwardTailBound (powerData p a Pi b σ) β := by
  obtain ⟨A, hA⟩ := eventual_tail_control hs htail
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  refine ⟨A, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N.val] with n hn
    have hnpos : 0 < n := N.pos.trans_le hn
    have hn' := hN ⟨n, hnpos⟩ (show N ≤ ⟨n, hnpos⟩ by exact_mod_cast hn)
    rw [logRatioJumpLaw_powerData, jumpMeasure_of_pos p hnpos]
    exact hn'.1
  · filter_upwards [eventually_ge_atTop N.val] with n hn
    have hnpos : 0 < n := N.pos.trans_le hn
    have hn' := hN ⟨n, hnpos⟩ (show N ≤ ⟨n, hnpos⟩ by exact_mod_cast hn)
    change scale0 a n * ∫ y in Ici (1 : ℝ), Real.exp (β * y)
      ∂logRatioJumpLaw (powerData p a Pi b σ).P n ≤ A
    rw [logRatioJumpLaw_powerData, jumpMeasure_of_pos p hnpos]
    simpa only [scale0, Nat.ne_of_gt hnpos, ↓reduceIte, PNat.mk_coe] using hn'.2


private lemma scaledJumpRatioVagueConvergence_powerData {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ : ℝ} (hA1 : A1 p a Pi) :
    scaledJumpRatioVagueConvergence (powerData p a Pi b σ) := by
  intro f hf
  have h := ratio_convergence_of_a1 hA1 f hf
  simpa only [powerData, logRatioJumpLaw_powerKernel] using h

private lemma scaledTruncatedLogJumpMomentsConverge_powerData {p : ℕ+ → PMF ℕ+}
    {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ : ℝ} (hA2 : A2 p a Pi b σ) :
    scaledTruncatedLogJumpMomentsConverge (powerData p a Pi b σ) := by
  constructor
  · have hp : Tendsto (fun n : ℕ+ => scale0 a n.val * ∫ y in Icc (-1 : ℝ) 1,
        y ∂jumpMeasure p n.val) atTop (𝓝 b) := by
      simpa only [scale0, PNat.ne_zero, ↓reduceIte, jumpMeasure_val] using hA2.1
    have h := (PNat.tendsto_comp_val_iff
      (f := fun n : ℕ => scale0 a n * ∫ y in Icc (-1 : ℝ) 1, y ∂jumpMeasure p n)).mp hp
    simpa only [powerData, logRatioJumpLaw_powerKernel] using h
  · have hp : Tendsto (fun n : ℕ+ => scale0 a n.val * ∫ y in Icc (-1 : ℝ) 1,
        y ^ 2 ∂jumpMeasure p n.val) atTop
        (𝓝 (σ ^ 2 + ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂Pi)) := by
      simpa only [scale0, PNat.ne_zero, ↓reduceIte, jumpMeasure_val] using hA2.2
    have h := (PNat.tendsto_comp_val_iff
      (f := fun n : ℕ => scale0 a n * ∫ y in Icc (-1 : ℝ) 1,
        y ^ 2 ∂jumpMeasure p n)).mp hp
    simp only [powerData, logRatioJumpLaw_powerKernel]
    change Tendsto (fun n : ℕ => scale0 a n * ∫ y in Icc (-1 : ℝ) 1,
      y ^ 2 ∂jumpMeasure p n) atTop (𝓝 ((|σ| : ℝ) ^ 2 +
        ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂Pi))
    simpa only [sq_abs] using h


private lemma integrableOn_exp_limiting {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {γ β : ℝ} (hs : IsScale γ a) (hPi : IsLevyMeasure Pi) (hA1 : A1 p a Pi)
    (htail : UpwardTailBound p a β) (hβ : 0 < β) :
    IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1) Pi := by
  have hI := integrable_levyLaplaceExponentIntegrand (powerData p a Pi 0 0)
    (powerData_valid hs hPi) (scaledJumpRatioVagueConvergence_powerData hA1) hβ
    (upwardTailBound_powerData hs htail)
  change Integrable (levyLaplaceExponentIntegrand β) Pi at hI
  have hw : Integrable (fun y : ℝ => min 1 (y ^ 2)) Pi := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))).mp
    exact hPi.lintegral_lt_top.ne
  have hfin : Pi (Ici (1 : ℝ)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hw.measure_ge_lt_top zero_lt_one).ne (measure_mono ?_)
    intro y (hy : 1 ≤ y)
    have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
    exact le_min le_rfl hy2
  have hi := hI.integrableOn.add (integrableOn_const (C := (1 : ℝ)) hfin)
  apply hi.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (1 : ℝ))),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hPi.one)] with y hy hy1
  have hy' : 1 < y := lt_of_le_of_ne hy (Ne.symm (show y ≠ 1 from hy1))
  simp [levyLaplaceExponentIntegrand, indicator_of_notMem
    (show y ∉ Icc (-1 : ℝ) 1 from fun hz => hy'.not_ge hz.2)]

private theorem lintegral_exp_lt_top_aux {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {γ β : ℝ} (hs : IsScale γ a) (hPi : IsLevyMeasure Pi) (hA1 : A1 p a Pi)
    (htail : UpwardTailBound p a β) (hβ : 0 < β) :
    ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤ :=
  (integrableOn_exp_limiting hs hPi hA1 htail hβ).lintegral_lt_top


private theorem eventually_hasMoment_aux {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {γ β : ℝ} (hs : IsScale γ a) (htail : UpwardTailBound p a β) (hβ : 0 < β) :
    ∀ᶠ n in atTop, HasMoment p n β := by
  have hzero : IsLevyMeasure (0 : Measure ℝ) := by
    refine ⟨by simp, by simp, by simp, by simp⟩
  have hvalid := powerData_valid (p := p) (b := 0) (σ := 0) (Pi := (0 : Measure ℝ)) hs hzero
  have hdata := compoundWholeLineDrift_integrable (powerData p a (0 : Measure ℝ) 0 0)
    hvalid hβ (upwardTailBound_powerData hs htail)
  have hμ : ∀ᶠ n : ℕ in atTop, Integrable (fun y : ℝ => Real.exp (β * y) - 1)
      (jumpMeasure p n) := by
    simpa only [powerData, logRatioJumpLaw_powerKernel] using hdata
  filter_upwards [eventually_pnat_of_nat hμ] with n hn
  rw [jumpMeasure_val] at hn
  let _ : IsFiniteMeasure (jumpLaw p n) := by
    unfold jumpLaw
    infer_instance
  have hExp : Integrable (fun y : ℝ => Real.exp (β * y)) (jumpLaw p n) := by
    apply (hn.add (integrable_const 1)).congr
    filter_upwards with y
    dsimp
    ring
  have hm : Integrable ((fun y : ℝ => Real.exp (β * y)) ∘
      (fun k : ℕ+ => Real.log k - Real.log n)) (p n).toMeasure := by
    apply (integrable_map_measure hExp.aestronglyMeasurable (by fun_prop)).mp
    simpa only [jumpLaw] using hExp
  have hkpow (k : ℕ+) : Real.exp (β * (Real.log k - Real.log n)) =
      (k : ℝ) ^ β / (n : ℝ) ^ β := by
    rw [mul_sub, Real.exp_sub,
      Real.rpow_def_of_pos (show 0 < (k : ℝ) by exact_mod_cast k.pos),
      Real.rpow_def_of_pos (show 0 < (n : ℝ) by exact_mod_cast n.pos)]
    congr 1 <;> ring_nf
  have hm' : Integrable (fun k : ℕ+ => (k : ℝ) ^ β / (n : ℝ) ^ β)
      (p n).toMeasure := by
    apply hm.congr
    filter_upwards with k
    exact hkpow k
  apply ChainBasic.hasMoment_iff_integrable.mpr
  apply (hm'.mul_const ((n : ℝ) ^ β)).congr
  filter_upwards with k
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast n.pos) β).ne'

private theorem hasMoment_mono_aux {p : ℕ+ → PMF ℕ+} {n : ℕ+} {β β' : ℝ}
    (h : HasMoment p n β) (hle : β' ≤ β) (_hβ' : 0 ≤ β') : HasMoment p n β' := by
  apply ChainBasic.hasMoment_iff_integrable.mpr
  apply (ChainBasic.hasMoment_iff_integrable.mp h).mono'
    (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with k
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) β')]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast k.property) hle


private lemma upwardTailBound_mono_aux (data : LogJumpGeneratorData) (hdata : data.Valid)
    {β' β : ℝ} (hle : β' ≤ β) (htail : BGW.Probability.TimeChange.UpwardTailBound data β) :
    BGW.Probability.TimeChange.UpwardTailBound data β' := by
  obtain ⟨C, hint, hbound⟩ := htail
  refine ⟨C, ?_, ?_⟩
  · filter_upwards [hint] with n hn
    apply hn.mono' (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (β' * y)) _)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hy))
  · filter_upwards [hint, hbound] with n hn hCn
    have hnew : IntegrableOn (fun y : ℝ => Real.exp (β' * y)) (Ici 1)
        (logRatioJumpLaw data.P n) := by
      apply hn.mono' (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (β' * y)) _)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hy))
    have hleint : (∫ y in Ici (1 : ℝ), Real.exp (β' * y) ∂logRatioJumpLaw data.P n) ≤
        ∫ y in Ici (1 : ℝ), Real.exp (β * y) ∂logRatioJumpLaw data.P n := by
      apply setIntegral_mono_on hnew hn measurableSet_Ici
      intro y hy
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hy))
    calc
      upwardExponentialTail data n β' ≤ upwardExponentialTail data n β :=
        mul_le_mul_of_nonneg_left hleint (hdata.2.2.1 n)
      _ ≤ C := hCn

private lemma compoundWholeLineDrift_tendsto_aux (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data)
    (hA2 : scaledTruncatedLogJumpMomentsConverge data) {β β₀ : ℝ}
    (hA3 : BGW.Probability.TimeChange.UpwardTailBound data β)
    (hβ₀ : 0 < β₀) (hinterior : β₀ < β) :
    Tendsto (fun n => compoundWholeLineDrift data n β₀) atTop
      (𝓝 (levyLaplaceExponent data β₀)) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let μ := logRatioJumpLaw data.P
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := by
    by_cases hn : n = 0
    · simpa [μ, logRatioJumpLaw, hn] using (inferInstance : IsFiniteMeasure (0 : Measure ℝ))
    · simp only [μ, logRatioJumpLaw, hn, ↓reduceIte]
      infer_instance
  let S := Icc (-1 : ℝ) 1
  let L := S.indicator (fun y => β₀ * y)
  let Q := S.indicator (fun y => (β₀ ^ 2 / 2) * y ^ 2)
  have hweights := hdata.2.2.2.2.2.2.2
  have hiQ (ρ : Measure ℝ) (h : IntegrableOn (fun y : ℝ => y ^ 2) S ρ) :
      Integrable Q ρ := (integrable_indicator_iff measurableSet_Icc).2 (h.const_mul _)
  have hL (n : ℕ) : Integrable L (μ n) := (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc)
  have hQ (n : ℕ) : Integrable Q (μ n) := hiQ _
    ((continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hQν := hiQ data.Pi (FosterEstimates.integrableOn_truncated_square hweights)
  have hLQ (y : ℝ) : FosterEstimates.expRemainder β₀ y + Q y =
      levyLaplaceExponentIntegrand β₀ y := by
    unfold FosterEstimates.expRemainder levyLaplaceExponentIntegrand
    by_cases hy : y ∈ S
    · simp only [Q, S, indicator_of_mem hy]
      ring
    · simp only [Q, S, indicator_of_notMem hy, add_zero]
  have hcomp (y : ℝ) : FosterEstimates.expRemainder β₀ y + Q y + L y =
      Real.exp (β₀ * y) - 1 := by
    rw [hLQ, levyLaplaceExponentIntegrand]
    exact sub_add_cancel _ _
  have hIν := integrable_levyLaplaceExponentIntegrand data hdata hA1 hβ₀
    (upwardTailBound_mono_aux data hdata hinterior.le hA3)
  have hiν : Integrable (FosterEstimates.expRemainder β₀) data.Pi := by
    refine (hIν.sub hQν).congr (ae_of_all _ fun y => ?_)
    rw [Pi.sub_apply, ← hLQ, add_sub_cancel_right]
  have hiμ : ∀ᶠ n in atTop, Integrable (FosterEstimates.expRemainder β₀) (μ n) := by
    filter_upwards [compoundWholeLineDrift_integrable data hdata hβ₀
      (upwardTailBound_mono_aux data hdata hinterior.le hA3)] with n hn
    refine ((hn.sub (hL n)).sub (hQ n)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply, ← hcomp y, add_sub_cancel_right]
  have htν : IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1) data.Pi := by
    have hfin : data.Pi (Ici (1 : ℝ)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hweights.measure_ge_lt_top zero_lt_one).ne (measure_mono ?_)
      intro y (hy : 1 ≤ y)
      have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
      exact le_min le_rfl hy2
    have hi := (integrable_levyLaplaceExponentIntegrand data hdata hA1 (hβ₀.trans hinterior)
      hA3).integrableOn.add (integrableOn_const (C := (1 : ℝ)) hfin)
    apply hi.congr
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (1 : ℝ))),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hdata.2.2.2.2.2.2.1)] with y hy hy'
    have hy₁ : 1 < y := lt_of_le_of_ne hy (Ne.symm (show y ≠ 1 from hy'))
    simp [levyLaplaceExponentIntegrand, indicator_of_notMem
      (show y ∉ Icc (-1 : ℝ) 1 from fun hz => hy₁.not_ge hz.2)]
  obtain ⟨A, htμ, hA⟩ := hA3
  have htest (f : C(VagueRatioState, ℝ)) (y : ℝ) :
      vagueRatioExtend f (vagueRatioExp y) =
        (if h : ENNReal.ofReal (Real.exp y) = 1 then 0 else f ⟨_, h⟩) := by
    by_cases hy : ENNReal.ofReal (Real.exp y) = 1 <;> simp [vagueRatioExtend, vagueRatioExp, hy]
  have hR := FosterEstimates.tendsto_expRemainder data.a hdata.2.2.1 μ data.Pi
    (by simpa only [scaledJumpRatioVagueConvergence, htest, μ] using hA1)
    hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.1 hweights hβ₀ hinterior hA2.2 hiν hiμ htν htμ hA
  have hIQ (ρ : Measure ℝ) : ∫ y, Q y ∂ρ =
      (β₀ ^ 2 / 2) * ∫ y in S, y ^ 2 ∂ρ := by
    change (∫ y, S.indicator (fun z => (β₀ ^ 2 / 2) * z ^ 2) y ∂ρ) = _
    rw [integral_indicator measurableSet_Icc, integral_const_mul]
  have hIL (ρ : Measure ℝ) : ∫ y, L y ∂ρ = β₀ * ∫ y in S, y ∂ρ := by
    change (∫ y, S.indicator (fun z => β₀ * z) y ∂ρ) = _
    rw [integral_indicator measurableSet_Icc, integral_const_mul]
  have hQlim := hA2.2.const_mul (β₀ ^ 2 / 2)
  have hLlim := hA2.1.const_mul β₀
  have hlim := (hR.add hQlim).add hLlim
  have hlimEq : (∫ y, FosterEstimates.expRemainder β₀ y ∂data.Pi) +
      (β₀ ^ 2 / 2) * ((data.σ : ℝ) ^ 2 + ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂data.Pi) +
      β₀ * data.b = levyLaplaceExponent data β₀ := by
    unfold levyLaplaceExponent
    have hc : (∫ y, FosterEstimates.expRemainder β₀ y ∂data.Pi) + (∫ y, Q y ∂data.Pi) =
        ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi := by
      rw [← integral_add hiν hQν]
      exact integral_congr_ae (ae_of_all _ hLQ)
    rw [hIQ] at hc
    dsimp [S] at hc
    linarith only [hc]
  rw [hlimEq] at hlim
  apply hlim.congr'
  filter_upwards [hiμ] with n hn
  change (data.a n * ∫ y, FosterEstimates.expRemainder β₀ y ∂μ n) +
      (β₀ ^ 2 / 2) * (data.a n * ∫ y in S, y ^ 2 ∂μ n) +
      β₀ * (data.a n * ∫ y in S, y ∂μ n) = _
  rw [mul_left_comm (β₀ ^ 2 / 2), mul_left_comm β₀, ← hIQ, ← hIL, ← mul_add, ← mul_add]
  unfold compoundWholeLineDrift
  congr 1
  rw [← integral_add hn (hQ n)]
  change (∫ y, (FosterEstimates.expRemainder β₀ + Q) y ∂μ n) + (∫ y, L y ∂μ n) = _
  rw [← integral_add (hn.add (hQ n)) (hL n)]
  exact integral_congr_ae (ae_of_all _ hcomp)


private lemma compoundWholeLineDrift_powerData_val {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ β : ℝ} (n : ℕ+) :
    compoundWholeLineDrift (powerData p a Pi b σ) n.val β = powerDrift p a n β := by
  change scale0 a n.val * ∫ y, (Real.exp (β * y) - 1)
    ∂logRatioJumpLaw (powerKernel p) n.val = a n * ∫ y, (Real.exp (β * y) - 1) ∂jumpLaw p n
  rw [logRatioJumpLaw_powerKernel, jumpMeasure_val]
  simp only [scale0, PNat.ne_zero, ↓reduceIte]

private lemma levyLaplaceExponent_powerData {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ β : ℝ} :
    levyLaplaceExponent (powerData p a Pi b σ) β = laplaceExponent σ b Pi β := by
  change (1 / 2 : ℝ) * |σ| ^ 2 * β ^ 2 + b * β +
    ∫ y, levyLaplaceExponentIntegrand β y ∂Pi =
      σ ^ 2 * β ^ 2 / 2 + b * β +
        ∫ y, (Real.exp (β * y) - 1 - β * y * (Icc (-1) 1).indicator 1 y) ∂Pi
  have hpoint (y : ℝ) : levyLaplaceExponentIntegrand β y =
      Real.exp (β * y) - 1 - β * y * (Icc (-1 : ℝ) 1).indicator 1 y := by
    unfold levyLaplaceExponentIntegrand
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [integral_congr_ae (ae_of_all _ hpoint), sq_abs]
  ring

private theorem tendsto_powerDrift_aux {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ β β₀ : ℝ} (hs : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) (htail : UpwardTailBound p a β)
    (hβ₀ : 0 < β₀) (hinterior : β₀ < β) :
    Tendsto (fun n => powerDrift p a n β₀) atTop (𝓝 (laplaceExponent σ b Pi β₀)) := by
  have hlim := compoundWholeLineDrift_tendsto_aux (powerData p a Pi b σ)
    (powerData_valid hs hPi) (scaledJumpRatioVagueConvergence_powerData hA1)
    (scaledTruncatedLogJumpMomentsConverge_powerData hA2)
    (upwardTailBound_powerData hs htail) hβ₀ hinterior
  have hp := (PNat.tendsto_comp_val_iff
    (f := fun n : ℕ => compoundWholeLineDrift (powerData p a Pi b σ) n β₀)).mpr hlim
  simpa only [compoundWholeLineDrift_powerData_val, levyLaplaceExponent_powerData] using hp


end PowerDriftAux

/-- The limiting Lévy measure has a finite exponential upper tail. -/
theorem lintegral_exp_lt_top {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {γ β : ℝ} (hs : IsScale γ a) (hPi : IsLevyMeasure Pi) (hA1 : A1 p a Pi)
    (htail : UpwardTailBound p a β) (hβ : 0 < β) :
    ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤ :=
  PowerDriftAux.lintegral_exp_lt_top_aux hs hPi hA1 htail hβ

/-- A uniform exponential tail gives power moments at every sufficiently large index. -/
theorem eventually_hasMoment {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ β : ℝ}
    (hs : IsScale γ a) (htail : UpwardTailBound p a β) (hβ : 0 < β) :
    ∀ᶠ n in atTop, HasMoment p n β :=
  PowerDriftAux.eventually_hasMoment_aux hs htail hβ

/-- Power moments are monotone in their nonnegative exponent. -/
theorem hasMoment_mono {p : ℕ+ → PMF ℕ+} {n : ℕ+} {β β' : ℝ}
    (h : HasMoment p n β) (hle : β' ≤ β) (_hβ' : 0 ≤ β') : HasMoment p n β' :=
  PowerDriftAux.hasMoment_mono_aux h hle _hβ'

/-- The normalized power drift converges to the Laplace exponent at an interior exponent. -/
theorem tendsto_powerDrift {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ β β₀ : ℝ} (hs : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) (htail : UpwardTailBound p a β)
    (hβ₀ : 0 < β₀) (hinterior : β₀ < β) :
    Tendsto (fun n => powerDrift p a n β₀) atTop (𝓝 (laplaceExponent σ b Pi β₀)) :=
  PowerDriftAux.tendsto_powerDrift_aux hs hPi hA1 hA2 htail hβ₀ hinterior

end SelfSimilarMarkovChains
