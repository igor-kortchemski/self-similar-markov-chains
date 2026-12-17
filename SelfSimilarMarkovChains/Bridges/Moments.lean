/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Data
public import SelfSimilarMarkovChains.Proofs.PowerDrift
public import BGW.Probability.TimeChange.ChainFosterDriftAuxPower

/-!
# Moments and drift conditions for logarithmic jump data
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

/-- The power-moment condition is integrability for the chain kernel. -/
theorem hasMoment_iff_integrable {p : ℕ+ → PMF ℕ+} {n : ℕ+} {β : ℝ} :
    HasMoment p n β ↔
      Integrable (fun k : ℕ => (k : ℝ) ^ β) (chainKernel p n) := by
  rw [ChainBasic.hasMoment_iff_integrable, chainKernel_apply]
  have hcomp : (fun k : ℕ+ => (k : ℝ) ^ β) =
      (fun k : ℕ => (k : ℝ) ^ β) ∘ (fun k : ℕ+ => (k : ℕ)) := by
    funext k
    norm_cast
  rw [hcomp]
  exact
    (integrable_map_measure (μ := (p n).toMeasure)
      (f := fun k : ℕ+ => (k : ℕ)) (g := fun k : ℕ => (k : ℝ) ^ β)
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).symm

private lemma logRatioJumpLaw_chainKernel_of_pos (p : ℕ+ → PMF ℕ+) {n : ℕ}
    (hn : 0 < n) : logRatioJumpLaw (chainKernel p) n = jumpLaw p ⟨n, hn⟩ := by
  exact logRatioJumpLaw_chainKernel p ⟨n, hn⟩

/-- The exponential tail bound gives the library's eventual real tail bound. -/
theorem UpwardTailBound.bgw {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ γ β : ℝ}
    (h : UpwardTailBound p a β) (ha : IsScale γ a) :
    BGW.Probability.TimeChange.UpwardTailBound
      (generatorData p (cleanScale a) Pi b σ) β := by
  obtain ⟨A, hA⟩ := PowerDriftAux.eventual_tail_control ha h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  refine ⟨A, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N.val] with n hn
    have hnpos : 0 < n := N.pos.trans_le hn
    have hn' := hN ⟨n, hnpos⟩ (show N ≤ ⟨n, hnpos⟩ by exact_mod_cast hn)
    change IntegrableOn (fun y : ℝ => Real.exp (β * y)) (Ici 1)
      (logRatioJumpLaw (chainKernel p) n)
    rw [logRatioJumpLaw_chainKernel_of_pos p hnpos]
    exact hn'.1
  · filter_upwards [eventually_ge_atTop N.val] with n hn
    have hnpos : 0 < n := N.pos.trans_le hn
    have hn' := hN ⟨n, hnpos⟩ (show N ≤ ⟨n, hnpos⟩ by exact_mod_cast hn)
    change cleanScale a n * ∫ y in Ici (1 : ℝ), Real.exp (β * y)
      ∂logRatioJumpLaw (chainKernel p) n ≤ A
    rw [logRatioJumpLaw_chainKernel_of_pos p hnpos]
    simpa only [cleanScale, Nat.ne_of_gt hnpos, ↓reduceIte, PNat.mk_coe] using hn'.2

/-- The exponential tail bound is monotone in the exponent. -/
theorem UpwardTailBound.mono {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {β β₀ : ℝ}
    (h : UpwardTailBound p a β₀) (hle : β ≤ β₀) :
    UpwardTailBound p a β := by
  refine lt_of_le_of_lt (limsup_le_limsup (.of_forall fun n => ?_)) h
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hle (zero_le_one.trans hx)

/-- The source power drift is the library's whole-line compound drift. -/
theorem powerDrift_eq_compoundWholeLineDrift {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ β : ℝ} (n : ℕ+) :
    powerDrift p a n β =
      compoundWholeLineDrift
        (generatorData p (cleanScale a) Pi b σ) n β := by
  simp only [powerDrift, compoundWholeLineDrift, generatorData, cleanScale,
    PNat.ne_zero, ↓reduceIte]
  rw [logRatioJumpLaw_chainKernel]

/-- A finite power moment identifies the source drift with the normalized row moment. -/
theorem powerDrift_eq_row {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {n : ℕ+} {β : ℝ}
    (hn : HasMoment p n β) :
    powerDrift p a n β =
      a n * ((∫ k : ℕ, (k : ℝ) ^ β ∂chainKernel p n) /
        (n : ℝ) ^ β - 1) := by
  rw [powerDrift, ← logRatioJumpLaw_chainKernel]
  rw [show logRatioJumpLaw (chainKernel p) n =
    (chainKernel p n).map (fun k : ℕ => Real.log k - Real.log n) by
      simp [logRatioJumpLaw, n.ne_zero]]
  rw [FosterEstimates.integral_log_drift_eq_rpow (chainKernel p) n.pos
    (chainKernel_no_zero p n n.pos) (hasMoment_iff_integrable.mp hn)]

/-- Finite moments strictly above a cutoff give the library's cutoff condition. -/
theorem momentsAboveCutoff_bgw {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ β₀ : ℝ} {K : ℕ+}
    (h : ∀ n, K < n → HasMoment p n β₀) :
    PowerMomentsAboveCutoff
      (generatorData p (cleanScale a) Pi b σ) K β₀ := by
  intro n hn
  have hnpos : 0 < n := K.pos.trans hn
  exact hasMoment_iff_integrable.mp
    (h ⟨n, hnpos⟩ (by exact_mod_cast hn))

/-- The source form of A4 gives the library's packaged A4 condition. -/
theorem A4.bgw {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ γ β₀ : ℝ}
    (ha : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (h1 : A1 p a Pi) (h : A4 p a Pi b σ γ β₀) :
    HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex
      (generatorData p (cleanScale a) Pi b σ) β₀ γ := by
  apply hasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex_of_tailBound_of_neg
    (generatorData p (cleanScale a) Pi b σ) (valid_generatorData ha hPi)
    h1.generatorData ha.index_pos h.index_lt (UpwardTailBound.bgw h.tail ha)
  simpa only [laplaceExponent_generatorData] using h.laplace_neg

/-- The moment part of A5 gives integrability at every positive state. -/
theorem A5.positiveStateMoments {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ γ β₀ : ℝ}
    (h : A5 p a Pi b σ γ β₀) :
    PositiveStateMoments
      (generatorData p (cleanScale a) Pi b σ) β₀ := by
  intro n hn
  exact hasMoment_iff_integrable.mp (h.moment ⟨n, hn⟩)

end SelfSimilarMarkovChains
