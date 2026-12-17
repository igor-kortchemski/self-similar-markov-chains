/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import BGW.Probability.TimeChange.ChainFosterDrift
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxLevy

/-!
# Discrete Markov-chain data for the logarithmic jump generator
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Analysis.RegularVariation
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
  {Pi : Measure ℝ} {b σ γ : ℝ}

/-- The transition kernel on `ℕ`, with the state zero made absorbing. -/
noncomputable def chainKernel (p : ℕ+ → PMF ℕ+) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n =>
    if h : 0 < n then (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0

/-- Every row of the chain kernel is a probability measure. -/
instance chainKernel_isMarkovKernel (p : ℕ+ → PMF ℕ+) :
    IsMarkovKernel (chainKernel p) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure (if h : 0 < n then
      (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ)) else Measure.dirac 0)
    split_ifs with h
    · infer_instance
    · infer_instance

/-- At a positive state, the chain kernel is the image of the given positive-integer law. -/
theorem chainKernel_apply (p : ℕ+ → PMF ℕ+) (j : ℕ+) :
    chainKernel p j = (p j).toMeasure.map (fun k : ℕ+ => (k : ℕ)) := by
  rcases j with ⟨j, hj⟩
  change (if h : 0 < j then (p ⟨j, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0) = _
  simp only [hj, dite_true]

/-- The chain kernel is the Dirac mass at zero when started at zero. -/
theorem chainKernel_zero (p : ℕ+ → PMF ℕ+) :
    chainKernel p 0 = Measure.dirac 0 := by
  change (if h : 0 < 0 then (p ⟨0, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0) = _
  simp

/-- No positive state has a transition to zero. -/
theorem chainKernel_no_zero (p : ℕ+ → PMF ℕ+) :
    ∀ j, 0 < j → chainKernel p j {0} = 0 := by
  intro j hj
  change (if h : 0 < j then (p ⟨j, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0) {0} = 0
  simp only [hj, dite_true]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)]
  have he : (fun k : ℕ+ => (k : ℕ)) ⁻¹' {0} = ∅ := by
    ext k
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact_mod_cast k.ne_zero
  rw [he]
  simp

/-- The mass at a positive singleton agrees with the original transition probability. -/
theorem chainKernel_singleton (p : ℕ+ → PMF ℕ+) (i j : ℕ+) :
    chainKernel p i {(j : ℕ)} = p i j := by
  rw [chainKernel_apply, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton (j : ℕ))]
  have he : (fun k : ℕ+ => (k : ℕ)) ⁻¹' {(j : ℕ)} = {j} := by
    ext k
    simp
  rw [he, PMF.toMeasure_apply_singleton]
  exact measurableSet_singleton j

/-- Logarithmic jump laws at positive indices agree with the source definition. -/
theorem logRatioJumpLaw_chainKernel (p : ℕ+ → PMF ℕ+) (j : ℕ+) :
    logRatioJumpLaw (chainKernel p) j = jumpLaw p j := by
  rcases j with ⟨j, hj⟩
  change (if j = 0 then 0 else (chainKernel p j).map
    (fun k : ℕ => Real.log k - Real.log j)) = jumpLaw p ⟨j, hj⟩
  simp only [Nat.ne_of_gt hj, ↓reduceIte]
  change ((if h : 0 < j then (p ⟨j, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0).map (fun k : ℕ => Real.log k - Real.log j)) = jumpLaw p ⟨j, hj⟩
  simp only [hj, dite_true]
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rfl

/-- A scale with its irrelevant value at zero replaced by zero. -/
def cleanScale (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else a j

/-- Package a transition kernel, scale, and Lévy triple as logarithmic jump data. -/
noncomputable def generatorData (p : ℕ+ → PMF ℕ+)
    (a : ℕ → ℝ) (Pi : Measure ℝ) (b σ : ℝ) : LogJumpGeneratorData :=
  { P := chainKernel p
    a := a
    Pi := Pi
    b := b
    σ := |σ|.toNNReal }

/-- A scale has the library's regular variation property. -/
theorem IsScale.regularlyVaryingSeq (h : IsScale γ a) :
    RegularlyVaryingSeq γ a :=
  h.regularlyVarying

/-- Replacing the value at zero by zero preserves the scale property. -/
theorem IsScale.cleanScale (h : IsScale γ a) :
    IsScale γ (SelfSimilarMarkovChains.cleanScale a) := by
  refine ⟨h.index_pos, ?_, ?_⟩
  · intro n hn
    simpa [SelfSimilarMarkovChains.cleanScale, Nat.ne_of_gt hn] using h.pos n hn
  · intro x hx
    apply (h.regularlyVarying x hx).congr'
    have ht : Tendsto (fun n : ℕ => ⌊x * n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hx)
    filter_upwards [eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with n hn hmn
    simp [SelfSimilarMarkovChains.cleanScale, Nat.ne_of_gt hn, Nat.ne_of_gt hmn]

/-- The hypotheses of `IsLevyMeasure` imply the library's integrability condition. -/
theorem validLevyData_generatorData (h : IsLevyMeasure Pi) :
    validLevyData (generatorData p a Pi b σ) := by
  refine ⟨h.zero, h.neg_one, h.one, ?_⟩
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))).mp
  exact h.lintegral_lt_top.ne

/-- Cleaning the scale gives valid logarithmic jump-generator data. -/
theorem valid_generatorData (ha : IsScale γ a) (hPi : IsLevyMeasure Pi) :
    (generatorData p (cleanScale a) Pi b σ).Valid := by
  refine ⟨chainKernel_isMarkovKernel p, chainKernel_no_zero p, ?_, ?_,
    validLevyData_generatorData hPi⟩
  · intro n
    change 0 ≤ cleanScale a n
    by_cases hn : n = 0
    · simp [cleanScale, hn]
    · simpa [cleanScale, hn] using (ha.pos n (Nat.one_le_iff_ne_zero.mpr hn)).le
  · change ∀ᶠ n in atTop, 0 < cleanScale a n
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [cleanScale, Nat.ne_of_gt hn, ha.pos n hn]

private noncomputable def dataErealExp (x : EReal) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else if x = ⊥ then 0 else ENNReal.ofReal (Real.exp x.toReal)

private lemma dataErealExp_real (x : ℝ) :
    dataErealExp (x : EReal) = ENNReal.ofReal (Real.exp x) := by
  simp [dataErealExp]

private lemma dataErealExp_zero : dataErealExp 0 = 1 := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) by simp, dataErealExp_real]
  simp

private lemma continuous_dataErealExp : Continuous dataErealExp := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases htop : x = ⊤
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    have h : Tendsto (fun y : EReal => ENNReal.ofReal (Real.exp y.toReal))
        (𝓝[≠] (⊤ : EReal)) (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_nhds_top.mpr
        (Real.tendsto_exp_atTop.comp EReal.tendsto_toReal_atTop)
    simpa [dataErealExp] using h.congr' (by
      have hb : ∀ᶠ y in 𝓝[≠] (⊤ : EReal), y ≠ ⊥ :=
        mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds_iff.mpr (by simp))
      filter_upwards [self_mem_nhdsWithin, hb] with y hy hbot
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp [dataErealExp, hy, hbot])
  by_cases hbot : x = ⊥
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    have h : Tendsto (fun y : EReal => ENNReal.ofReal (Real.exp y.toReal))
        (𝓝[≠] (⊥ : EReal)) (𝓝 0) := by
      change Tendsto ((fun y : ℝ => ENNReal.ofReal (Real.exp y)) ∘ EReal.toReal)
        (𝓝[≠] (⊥ : EReal)) (𝓝 0)
      simpa using (ENNReal.tendsto_ofReal Real.tendsto_exp_atBot).comp
        EReal.tendsto_toReal_atBot
    simpa [dataErealExp] using h.congr' (by
      have ht : ∀ᶠ y in 𝓝[≠] (⊥ : EReal), y ≠ ⊤ :=
        mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds_iff.mpr (by simp))
      filter_upwards [self_mem_nhdsWithin, ht] with y hy htop
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp [dataErealExp, hy, htop])
  have hx : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 x := by
    exact (Set.finite_singleton ⊤).insert ⊥ |>.isClosed.compl_mem_nhds (by simp [hbot, htop])
  have hreal : ContinuousAt EReal.toReal x := EReal.continuousOn_toReal.continuousAt hx
  have h := ENNReal.continuous_ofReal.continuousAt.comp'
    (Real.continuous_exp.continuousAt.comp' hreal)
  change ContinuousAt (fun y : EReal => ENNReal.ofReal (Real.exp y.toReal)) x at h
  rw [ContinuousAt, show dataErealExp x = ENNReal.ofReal (Real.exp x.toReal) by
    simp [dataErealExp, htop, hbot]]
  apply h.congr'
  filter_upwards [hx] with y hy
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
  simp [dataErealExp, hy.1, hy.2]

private lemma eventually_dataVagueExtend_zero {f : C(VagueRatioState, ℝ)}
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

private lemma continuous_dataVagueExtend (f : C(VagueRatioState, ℝ))
    (hf : HasCompactSupport f) : Continuous (vagueRatioExtend f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 1
  · subst z
    have h : ContinuousAt (fun _ : ℝ≥0∞ => (0 : ℝ)) 1 := continuousAt_const
    rw [ContinuousAt, show vagueRatioExtend f 1 = 0 by simp [vagueRatioExtend]]
    apply h.congr'
    filter_upwards [eventually_dataVagueExtend_zero hf] with y hy
    exact hy.symm
  have hcompl : ({1}ᶜ : Set ℝ≥0∞) ∈ 𝓝 z := compl_singleton_mem_nhds_iff.mpr hz
  have hOn : ContinuousOn (vagueRatioExtend f) {1}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply f.continuous.congr
    intro y
    change f ⟨y.val, y.property⟩ = vagueRatioExtend f y.val
    simp [vagueRatioExtend, y.property]
  exact hOn.continuousAt hcompl

private noncomputable def dataErealTest (f : C(VagueRatioState, ℝ)) (x : EReal) : ℝ :=
  vagueRatioExtend f (dataErealExp x)

private lemma continuous_dataErealTest (f : C(VagueRatioState, ℝ))
    (hf : HasCompactSupport f) : Continuous (dataErealTest f) :=
  (continuous_dataVagueExtend f hf).comp continuous_dataErealExp

private lemma dataErealTest_real (f : C(VagueRatioState, ℝ)) (x : ℝ) :
    dataErealTest f (x : EReal) = vagueRatioExtend f (vagueRatioExp x) := by
  simp [dataErealTest, dataErealExp_real, vagueRatioExp]

private lemma dataErealTest_zero_near (f : C(VagueRatioState, ℝ))
    (hf : HasCompactSupport f) : ∀ᶠ x in 𝓝 (0 : EReal), dataErealTest f x = 0 := by
  have h := (continuous_dataErealExp.tendsto (0 : EReal)).eventually
    (show ∀ᶠ z in 𝓝 (dataErealExp (0 : EReal)), vagueRatioExtend f z = 0 by
      rw [dataErealExp_zero]
      exact eventually_dataVagueExtend_zero hf)
  exact h

private noncomputable def dataJumpMeasure (p : ℕ+ → PMF ℕ+) (n : ℕ) : Measure ℝ :=
  if h : 0 < n then jumpLaw p ⟨n, h⟩ else 0

private lemma dataJumpMeasure_of_pos (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    dataJumpMeasure p n = jumpLaw p ⟨n, hn⟩ := by
  change (if h : 0 < n then jumpLaw p ⟨n, h⟩ else 0) = _
  simp only [hn, dite_true]

private lemma dataJumpMeasure_val (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    dataJumpMeasure p n.val = jumpLaw p n := by
  rcases n with ⟨n, hn⟩
  simp [dataJumpMeasure, hn]

private lemma logRatioJumpLaw_chainKernel_nat (p : ℕ+ → PMF ℕ+) (n : ℕ) :
    logRatioJumpLaw (chainKernel p) n = dataJumpMeasure p n := by
  by_cases hn : n = 0
  · simp [logRatioJumpLaw, dataJumpMeasure, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp only [logRatioJumpLaw, hn, ↓reduceIte]
    change (chainKernel p n).map (fun k : ℕ => Real.log k - Real.log n) =
      dataJumpMeasure p n
    change (if h : 0 < n then (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
      else Measure.dirac 0).map (fun k : ℕ => Real.log k - Real.log n) = dataJumpMeasure p n
    simp only [hp, dite_true]
    rw [dataJumpMeasure_of_pos p hp, Measure.map_map (by fun_prop)
      (measurable_of_countable _)]
    rfl

private lemma data_ratio_convergence_of_a1 (hA1 : A1 p a Pi)
    (f : C(VagueRatioState, ℝ)) (hf : HasCompactSupport f) :
    Tendsto (fun n : ℕ => cleanScale a n * ∫ y : ℝ,
      vagueRatioExtend f (vagueRatioExp y) ∂dataJumpMeasure p n) atTop
      (𝓝 (∫ y : ℝ, vagueRatioExtend f (vagueRatioExp y) ∂Pi)) := by
  have h := hA1 (dataErealTest f) (continuous_dataErealTest f hf)
    (dataErealTest_zero_near f hf)
  have h' : Tendsto (fun n : ℕ+ => cleanScale a n.val * ∫ y : ℝ,
      vagueRatioExtend f (vagueRatioExp y) ∂dataJumpMeasure p n.val) atTop
      (𝓝 (∫ y : ℝ, vagueRatioExtend f (vagueRatioExp y) ∂Pi)) := by
    simpa only [cleanScale, PNat.ne_zero, ↓reduceIte, dataJumpMeasure_val,
      dataErealTest_real] using h
  exact PNat.tendsto_comp_val_iff.mp h'

/-- Hypothesis A1 gives vague convergence for the packaged logarithmic jump data. -/
theorem A1.generatorData (h : A1 p a Pi) :
    scaledJumpRatioVagueConvergence
      (SelfSimilarMarkovChains.generatorData p (cleanScale a) Pi b σ) := by
  intro f hf
  have hlim := data_ratio_convergence_of_a1 h f hf
  change Tendsto (fun n : ℕ => cleanScale a n * ∫ y : ℝ,
    vagueRatioExtend f (vagueRatioExp y) ∂logRatioJumpLaw (chainKernel p) n) atTop
    (𝓝 (∫ y : ℝ, vagueRatioExtend f (vagueRatioExp y) ∂Pi))
  simpa only [logRatioJumpLaw_chainKernel_nat] using hlim

/-- Hypothesis A2 gives convergence of the packaged truncated logarithmic moments. -/
theorem A2.generatorData (h : A2 p a Pi b σ) :
    scaledTruncatedLogJumpMomentsConverge
      (SelfSimilarMarkovChains.generatorData p (cleanScale a) Pi b σ) := by
  constructor
  · have hp : Tendsto (fun n : ℕ+ => cleanScale a n.val * ∫ y in Icc (-1 : ℝ) 1,
        y ∂dataJumpMeasure p n.val) atTop (𝓝 b) := by
      simpa only [cleanScale, PNat.ne_zero, ↓reduceIte, dataJumpMeasure_val] using h.1
    have hlim := (PNat.tendsto_comp_val_iff
      (f := fun n : ℕ => cleanScale a n * ∫ y in Icc (-1 : ℝ) 1,
        y ∂dataJumpMeasure p n)).mp hp
    change Tendsto (fun n : ℕ => cleanScale a n * ∫ y in Icc (-1 : ℝ) 1,
      y ∂logRatioJumpLaw (chainKernel p) n) atTop (𝓝 b)
    simpa only [logRatioJumpLaw_chainKernel_nat] using hlim
  · have hp : Tendsto (fun n : ℕ+ => cleanScale a n.val * ∫ y in Icc (-1 : ℝ) 1,
        y ^ 2 ∂dataJumpMeasure p n.val) atTop
        (𝓝 (σ ^ 2 + ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂Pi)) := by
      simpa only [cleanScale, PNat.ne_zero, ↓reduceIte, dataJumpMeasure_val] using h.2
    have hlim := (PNat.tendsto_comp_val_iff
      (f := fun n : ℕ => cleanScale a n * ∫ y in Icc (-1 : ℝ) 1,
        y ^ 2 ∂dataJumpMeasure p n)).mp hp
    change Tendsto (fun n : ℕ => cleanScale a n * ∫ y in Icc (-1 : ℝ) 1,
      y ^ 2 ∂logRatioJumpLaw (chainKernel p) n) atTop
        (𝓝 (((|σ|.toNNReal : ℝ≥0) : ℝ) ^ 2 +
        ∫ y in Icc (-1 : ℝ) 1, y ^ 2 ∂Pi))
    simp only [logRatioJumpLaw_chainKernel_nat]
    simpa only [Real.coe_toNNReal _ (abs_nonneg σ), sq_abs] using hlim

private lemma data_tendsto_mul_of_equiv_scale {v : ℕ → ℝ} {q : ℕ+ → ℝ} {L : ℝ}
    (ha : IsScale γ a) (hv : Tendsto (fun n => v n / a n) atTop (𝓝 1))
    (hlim : Tendsto (fun n : ℕ+ => a n * q n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ+ => v n * q n) atTop (𝓝 L) := by
  have hr : Tendsto (fun n : ℕ+ => v n.val / a n.val) atTop (𝓝 1) :=
    PNat.tendsto_comp_val_iff.mpr hv
  have hprod := hr.mul hlim
  simp only [one_mul] at hprod
  apply hprod.congr'
  filter_upwards with n
  have han : a n ≠ 0 := (ha.pos n n.property).ne'
  field_simp

/-- A1 is preserved when the scale is replaced by an asymptotically equivalent one. -/
theorem A1.equiv_scale {v : ℕ → ℝ} (h : A1 p a Pi) (ha : IsScale γ a)
    (hv : Tendsto (fun n => v n / a n) atTop (𝓝 1)) : A1 p v Pi := by
  intro f hf hzero
  exact data_tendsto_mul_of_equiv_scale ha hv (h f hf hzero)

/-- A2 is preserved when the scale is replaced by an asymptotically equivalent one. -/
theorem A2.equiv_scale {v : ℕ → ℝ} (h : A2 p a Pi b σ) (ha : IsScale γ a)
    (hv : Tendsto (fun n => v n / a n) atTop (𝓝 1)) : A2 p v Pi b σ := by
  exact ⟨data_tendsto_mul_of_equiv_scale ha hv h.1,
    data_tendsto_mul_of_equiv_scale ha hv h.2⟩

/-- The characteristic exponent of the packaged data is `charExponent`. -/
theorem charExponent_generatorData (u : ℝ) :
    logJumpLevyExponent (generatorData p a Pi b σ) u = charExponent σ b Pi u := by
  simp only [logJumpLevyExponent, charExponent, generatorData,
    Real.coe_toNNReal _ (abs_nonneg σ)]
  congr 2
  · rw [show ((|σ| : ℝ) : ℂ) ^ 2 = ((σ ^ 2 : ℝ) : ℂ) by
      norm_cast
      exact sq_abs σ]
    push_cast
    ring
  funext y
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- The Laplace exponent of the packaged data is `laplaceExponent`. -/
theorem laplaceExponent_generatorData (u : ℝ) :
    levyLaplaceExponent (generatorData p a Pi b σ) u = laplaceExponent σ b Pi u := by
  simp only [levyLaplaceExponent, laplaceExponent, generatorData,
    levyLaplaceExponentIntegrand, Real.coe_toNNReal _ (abs_nonneg σ), sq_abs]
  congr 2
  · ring
  funext y
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

end SelfSimilarMarkovChains
