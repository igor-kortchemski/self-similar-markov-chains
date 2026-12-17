/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.ChainLaw
public import SelfSimilarMarkovChains.Bridges.Moments
public import SelfSimilarMarkovChains.Proofs.ChainBasic

/-! # Helpers for the proof of Lemma 4.2 -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains.Lemma4_2

private theorem laplaceExponent_neg_of_lt {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ γ β β₀ : ℝ} (hs : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA4 : A4 p a Pi b σ γ β₀) (hβ : 0 < β) (hββ₀ : β < β₀) :
    laplaceExponent σ b Pi β < 0 := by
  let data := generatorData p (cleanScale a) Pi b σ
  have hdata : data.Valid := valid_generatorData hs hPi
  have hA1' : scaledJumpRatioVagueConvergence data := hA1.generatorData
  have htail : BGW.Probability.TimeChange.UpwardTailBound data β₀ := hA4.tail.bgw hs
  have hβ₀ : 0 < β₀ := hs.index_pos.trans hA4.index_lt
  let t : ℝ := β / β₀
  have ht0 : 0 < t := div_pos hβ hβ₀
  have ht1 : t < 1 := (div_lt_one hβ₀).mpr hββ₀
  have htβ : t * β₀ = β := by
    dsimp [t]
    field_simp
  have hI₀ := integrable_levyLaplaceExponentIntegrand data hdata hA1' hβ₀ htail
  have hIβ := integrable_levyLaplaceExponentIntegrand data hdata hA1' hβ
    ((hA4.tail.mono hββ₀.le).bgw hs)
  have hpoint (y : ℝ) : levyLaplaceExponentIntegrand β y ≤
      t * levyLaplaceExponentIntegrand β₀ y := by
    have hexp : Real.exp (β * y) ≤ (1 - t) * Real.exp ((0 : ℝ) * y) +
        t * Real.exp (β₀ * y) := by
      rw [show β * y = (1 - t) * (0 : ℝ) * y + t * (β₀ * y) by
        rw [← htβ]
        ring]
      have hc : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := convexOn_exp
      have hx : (0 : ℝ) * y ∈ (Set.univ : Set ℝ) := mem_univ _
      have hy : β₀ * y ∈ (Set.univ : Set ℝ) := mem_univ _
      simpa only [smul_eq_mul, mul_assoc] using hc.2 hx hy
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    have hlin : Set.indicator (Icc (-1 : ℝ) 1) (fun z => β * z) y =
        t * Set.indicator (Icc (-1 : ℝ) 1) (fun z => β₀ * z) y := by
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hy]
        rw [← htβ]
        ring
      · simp [Set.indicator_of_notMem hy]
    rw [levyLaplaceExponentIntegrand, levyLaplaceExponentIntegrand, hlin]
    simp only [zero_mul, Real.exp_zero] at hexp
    linarith
  have hint : (∫ y, levyLaplaceExponentIntegrand β y ∂data.Pi) ≤
      t * ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi := by
    have hmul : Integrable (fun y => t * levyLaplaceExponentIntegrand β₀ y) data.Pi :=
      hI₀.const_mul t
    have hle := integral_mono hIβ hmul hpoint
    rwa [integral_const_mul] at hle
  have hpoly : (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β ^ 2 + data.b * β ≤
      t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀) := by
    rw [← htβ]
    have hA : 0 ≤ (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 := by positivity
    calc
      (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * (t * β₀) ^ 2 + data.b * (t * β₀) =
          t ^ 2 * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2) + t * (data.b * β₀) := by
        ring
      _ ≤ t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2) + t * (data.b * β₀) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith : t ^ 2 ≤ t) hA) le_rfl
      _ = t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀) := by ring
  have hle : levyLaplaceExponent data β ≤ t * levyLaplaceExponent data β₀ := by
    unfold levyLaplaceExponent
    calc
      (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β ^ 2 + data.b * β +
          ∫ y, levyLaplaceExponentIntegrand β y ∂data.Pi ≤
        t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀) +
          t * ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi := add_le_add hpoly hint
      _ = t * ((1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * β₀ ^ 2 + data.b * β₀ +
          ∫ y, levyLaplaceExponentIntegrand β₀ y ∂data.Pi) := by ring
  have hneg : levyLaplaceExponent data β < 0 :=
    hle.trans_lt (mul_neg_of_pos_of_neg ht0 (by
      simpa only [data, laplaceExponent_generatorData] using hA4.laplace_neg))
  simpa only [data, laplaceExponent_generatorData] using hneg

private lemma strict_entrance_eq_shift (K : ℕ) (x : ℕ → ℕ) :
    strictAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K x =
      1 + extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (fun n => x (1 + n)) := by
  classical
  have hpatch (n : ℕ) : Function.update x 0 (K + 1) (1 + n) = x (1 + n) :=
    Function.update_of_ne (by omega) _ _
  have hone : hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 1 x =
      hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0
        (Function.update x 0 (K + 1)) := by
    simp only [hittingAfter_def]
    have h (j : ℕ) : (1 ≤ j ∧ x j ∈ Iic K) ↔
        (0 ≤ j ∧ Function.update x 0 (K + 1) j ∈ Iic K) := by
      cases j with
      | zero => simp
      | succ j => simp
    simp only [h]
  have hshift := AbsorbedConvergenceAux.hittingAfter_shift_of_notMem
    (fun k (x : ℕ → ℕ) => x k) (Iic K) 1 (Function.update x 0 (K + 1)) (by
      intro l hl
      have : l = 0 := by omega
      subst l
      simp)
  let τ : ℕ∞ := hittingAfter (fun n (x : ℕ → ℕ) => x (1 + n)) (Iic K) 0
    (Function.update x 0 (K + 1))
  have hh : (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0
      (Function.update x 0 (K + 1)) : ℕ∞) = τ + ((1 : ℕ) : ℕ∞) := hshift
  rw [strictAbsorptionTime, hone]
  calc
    _ = ENat.toENNReal (τ + ((1 : ℕ) : ℕ∞)) := congrArg ENat.toENNReal hh
    _ = ENat.toENNReal τ + ENat.toENNReal ((1 : ℕ) : ℕ∞) :=
      ENat.toENNReal_add τ (1 : ℕ)
    _ = _ := by
      rw [ENat.toENNReal_coe, Nat.cast_one, add_comm]
      congr 1
      unfold τ extendedAbsorptionTime
      simp only [hittingAfter_def, hpatch]

private lemma measurable_strictAbsorptionTime (K : ℕ) :
    Measurable (strictAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K) := by
  rw [show strictAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K = fun x =>
      1 + extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (fun n => x (1 + n)) by
    funext x
    exact strict_entrance_eq_shift K x]
  exact measurable_const.add ((measurable_extendedAbsorptionTime _ measurable_pi_apply K).comp
    (Measurable.of_eval fun k => measurable_pi_apply (1 + k)))

private theorem lintegral_returnTime_eq_strict {p : ℕ+ → PMF ℕ+} {K n : ℕ+}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ+} (hX : IsChain p n X μ) :
    (∫⁻ ω, (returnTime X K ω : ℝ≥0∞) ∂μ) =
      ∫⁻ x, strictAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K x
        ∂canonicalChainMeasure (chainKernel p) n := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (chainKernel p) n :=
    ChainBasic.IsChain.map_nat_eq_canonical hX
  calc
    _ = ∫⁻ ω, strictAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (Y ω) ∂μ := by
      apply lintegral_congr
      intro ω
      exact congrArg ENat.toENNReal (ChainBasic.returnTime_eq_hittingAfter_nat X K ω)
    _ = ∫⁻ x, strictAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K x ∂μ.map Y :=
      (lintegral_map (measurable_strictAbsorptionTime K) hY).symm
    _ = _ := by rw [hlaw]

/-- Lemma 4.2: interior negative power drifts and finite return-time means. -/
theorem lemma4_2_proof {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ} : Lemma4_2 p a Pi b σ γ μ X ν ξ := by
  intro hset K haccess β₀ hA4 hmom
  let _ : ∀ n, IsProbabilityMeasure (μ n) := hset.prob
  have hβ₀ : 0 < β₀ := hset.scale.index_pos.trans hA4.index_lt
  have hfirst : ∀ β, 0 < β → β < β₀ →
      ∃ M, K ≤ M ∧ ∃ c, 0 < c ∧ ∀ n, M ≤ n → HasMoment p n β ∧ powerDrift p a n β ≤ -c := by
    intro β hβ hββ₀
    have hneg : laplaceExponent σ b Pi β < 0 :=
      laplaceExponent_neg_of_lt hset.scale hset.levyMeasure hset.a1 hA4 hβ hββ₀
    have hlim : Tendsto (fun n => powerDrift p a n β) atTop
        (𝓝 (laplaceExponent σ b Pi β)) :=
      tendsto_powerDrift hset.scale hset.levyMeasure hset.a1 hset.a2 hA4.tail hβ hββ₀
    let c := -laplaceExponent σ b Pi β / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hψc : laplaceExponent σ b Pi β < -c := by dsimp [c]; linarith
    have hdrift : ∀ᶠ n in atTop, powerDrift p a n β ≤ -c :=
      ((tendsto_order.1 hlim).2 (-c) hψc).mono fun _ hn => hn.le
    have hmom' : ∀ᶠ n in atTop, HasMoment p n β :=
      (eventually_hasMoment hset.scale hA4.tail hβ₀).mono
        fun _ hn => hasMoment_mono hn hββ₀.le hβ.le
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_ge_atTop K).and (hdrift.and hmom'))
    exact ⟨M, (hM M le_rfl).1, c, hc, fun n hn => ⟨(hM n hn).2.2, (hM n hn).2.1⟩⟩
  let data := generatorData p (cleanScale a) Pi b σ
  have hdata : data.Valid := valid_generatorData hset.scale hset.levyMeasure
  have hA4' : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ :=
    hA4.bgw hset.scale hset.levyMeasure hset.a1
  have hmom' : PowerMomentsAboveCutoff data K β₀ := momentsAboveCutoff_bgw hmom
  have hrv : BGW.Analysis.RegularVariation.RegularlyVaryingSeq γ data.a :=
    hset.scale.cleanScale.regularlyVaryingSeq
  have hpos : ∀ n, 1 ≤ n → 0 < data.a n := by
    intro n hn
    exact hset.scale.cleanScale.pos n hn
  let q := (γ + β₀) / 2
  have hγβ := hA4.index_lt
  let _ : IsMarkovKernel data.P := hdata.1
  have hγq : γ < q := by dsimp [q]; linarith
  have hqβ : q < β₀ := by dsimp [q]; linarith
  obtain ⟨a', hscale, hrv', M, hKM, hdrift⟩ := foster_modulated_drift data hdata
    hset.a1.generatorData hset.a2.generatorData hA4' hmom' hrv hpos hγq hqβ
  have hlow : LowStateAccessible data.P K := haccess.lowStateAccessible
  have hP0 : ∀ j, 0 < j → data.P j {0} = 0 := chainKernel_no_zero p
  refine ⟨hfirst, ?_, ?_⟩
  · intro n hn
    rw [lt_top_iff_ne_top]
    have hmean := absorptionTime_mean_ne_top_of_fosterDrift_of_lt data K.pos hKM hA4' hmom'
      hlow hrv hpos hset.scale.index_pos hγq hqβ hP0 hscale hrv' hdrift n
      (by exact_mod_cast hn)
    rw [lintegral_returnTime_eq_strict (hset.chain n)]
    apply ne_top_of_le_ne_top hmean
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_hittingAfter_zero_eq_one_of_lt_start data K n
      (by exact_mod_cast hn)] with x hx
    exact congrArg ENat.toENNReal hx.symm
  · intro hA5 n
    rw [lt_top_iff_ne_top]
    have hA5' : PositiveStateMoments data β₀ := hA5.positiveStateMoments
    have hmean := strictAbsorptionTime_mean_ne_top_of_fosterDrift data K.pos hKM hA4' hA5'
      hlow hrv hpos hset.scale.index_pos hγq hqβ hP0 hscale hrv' hdrift n n.pos
    rw [lintegral_returnTime_eq_strict (hset.chain n)]
    exact hmean

end SelfSimilarMarkovChains.Lemma4_2
