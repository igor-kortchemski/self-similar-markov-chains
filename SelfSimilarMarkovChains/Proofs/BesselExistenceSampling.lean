/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Optional sampling for continuous martingales

A continuous martingale that is bounded up to a fixed horizon satisfies the optional sampling
identity at two bounded stopping times `σ ≤ τ`, in the raw (non-augmented) filtration
(`BesselExistence.setIntegral_at_stoppingTimes`). It is obtained from the discrete optional
sampling theorem by approximating the stopping times with dyadic ceilings and passing to the
limit by dominated convergence.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace SelfSimilarMarkovChains

private noncomputable def dyadicCeiling (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  (((⌈(r : ℝ) * 2 ^ n⌉₊ : ℕ) : ℝ) / 2 ^ n).toNNReal

private lemma coe_dyadicCeiling (n : ℕ) (r : ℝ≥0) :
    (dyadicCeiling n r : ℝ) = ((⌈(r : ℝ) * 2 ^ n⌉₊ : ℕ) : ℝ) / 2 ^ n := by
  rw [dyadicCeiling, Real.coe_toNNReal _ (by positivity)]

private lemma le_dyadicCeiling (n : ℕ) (r : ℝ≥0) : r ≤ dyadicCeiling n r := by
  rw [← NNReal.coe_le_coe, coe_dyadicCeiling, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

private lemma monotone_dyadicCeiling (n : ℕ) : Monotone (dyadicCeiling n) := by
  intro r s hrs
  rw [← NNReal.coe_le_coe, coe_dyadicCeiling, coe_dyadicCeiling]
  gcongr

private lemma tendsto_dyadicCeiling (r : ℝ≥0) :
    Tendsto (fun n => dyadicCeiling n r) atTop (𝓝 r) := by
  apply NNReal.tendsto_coe.1
  simp_rw [coe_dyadicCeiling]
  exact (tendsto_nat_ceil_mul_div_atTop r.coe_nonneg).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))

private lemma dyadicCeiling_le (n : ℕ) (r s : ℝ≥0) :
    dyadicCeiling n r ≤ s ↔
      r ≤ ((((⌊(s : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n).toNNReal) := by
  rw [← NNReal.coe_le_coe, coe_dyadicCeiling, ← NNReal.coe_le_coe,
    Real.coe_toNNReal _ (by positivity), div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have hs : 0 ≤ (s : ℝ) * 2 ^ n := by positivity
  constructor
  · intro h
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((Nat.le_floor_iff hs).2 h :
      ⌈(r : ℝ) * 2 ^ n⌉₊ ≤ ⌊(s : ℝ) * 2 ^ n⌋₊))
  · intro h
    have hh : ⌈(r : ℝ) * 2 ^ n⌉₊ ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ := Nat.ceil_le.mpr h
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hs)

private lemma isStoppingTime_ceil {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0))) (n : ℕ) :
    IsStoppingTime ℱ (fun w => (dyadicCeiling n (τ w) : WithTop ℝ≥0)) := by
  intro s
  let r := ((((⌊(s : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n).toNNReal)
  have hrs : r ≤ s := (dyadicCeiling_le n r s).2 le_rfl |>.trans' (le_dyadicCeiling n r)
  have hset : {w | (dyadicCeiling n (τ w) : WithTop ℝ≥0) ≤ s} =
      {w | (τ w : WithTop ℝ≥0) ≤ r} := by
    ext w
    simp only [mem_ofPred_eq, WithTop.coe_le_coe]
    exact dyadicCeiling_le n (τ w) s
  rw [hset]
  exact ℱ.mono hrs _ (hτ r)

private lemma countable_range_ceil {Ω : Type*} (τ : Ω → ℝ≥0) (N : ℝ≥0) (n : ℕ) :
    (range (fun w => (min (dyadicCeiling n (τ w)) N : WithTop ℝ≥0))).Countable := by
  apply (countable_range (fun k : ℕ => (min (((k : ℝ) / 2 ^ n).toNNReal) N :
    WithTop ℝ≥0))).mono
  rintro _ ⟨w, rfl⟩
  exact ⟨⌈(τ w : ℝ) * 2 ^ n⌉₊, rfl⟩

/-- Bounded optional sampling in the raw filtration for a continuous martingale
bounded on the sampling horizon. -/
theorem BesselExistence.setIntegral_at_stoppingTimes {Ω : Type*} [MeasurableSpace Ω]
    {W : Measure Ω} [IsFiniteMeasure W]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ W) (hcont : ∀ w, Continuous (fun t => M t w))
    {N : ℝ≥0} {C : ℝ} (hb : ∀ r ≤ N, ∀ w, ‖M r w‖ ≤ C)
    {σ τ : Ω → ℝ≥0} (hs : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ≥0)))
    (ht : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ≥0)))
    (hle : σ ≤ τ) (hN : ∀ w, τ w ≤ N) {A : Set Ω} (hA : MeasurableSet[hs.measurableSpace] A) :
    (∫ w in A, M (τ w) w ∂W) = ∫ w in A, M (σ w) w ∂W := by
  let R (n : ℕ) (r : Ω → ℝ≥0) (w : Ω) := min (dyadicCeiling n (r w)) N
  have hStop (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun w => (r w : WithTop ℝ≥0))) (n : ℕ) :
      IsStoppingTime ℱ (fun w => (R n r w : WithTop ℝ≥0)) := by
    simpa only [R, WithTop.coe_min] using (isStoppingTime_ceil hr n).min_const N
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hcont
  have hval (r : Ω → ℝ≥0) :
      stoppedValue M (fun w => (r w : WithTop ℝ≥0)) = fun w => M (r w) w := by
    funext w
    change M ((r w : WithTop ℝ≥0).untopA) w = _
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hmeas (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun w => (r w : WithTop ℝ≥0))) :
      Measurable (fun w => M (r w) w) := by
    simpa only [hval] using
      (measurable_stoppedValue hprog hr).le hr.measurableSpace_le
  have hEq (n : ℕ) : (∫ w in A, M (R n τ w) w ∂W) = ∫ w in A, M (R n σ w) w ∂W := by
    have hs' := hStop σ hs n
    have ht' := hStop τ ht n
    have hle' : (fun w => (R n σ w : WithTop ℝ≥0)) ≤ (fun w => (R n τ w : WithTop ℝ≥0)) :=
      fun w => WithTop.coe_le_coe.mpr (min_le_min_right _ (monotone_dyadicCeiling n (hle w)))
    have hA' : MeasurableSet[hs'.measurableSpace] A :=
      (hs.measurableSpace_mono hs' fun w => WithTop.coe_le_coe.mpr
        (le_min (le_dyadicCeiling n _) ((hle w).trans (hN w)))) A hA
    have hti : Integrable (fun w => M (R n τ w) w) W :=
      Integrable.of_bound (hmeas _ ht').aestronglyMeasurable C
        (ae_of_all _ fun w => hb _ (min_le_right _ _) w)
    have hcond := hM.stoppedValue_ae_eq_condExp_of_le_of_countable_range ht' hs' hle'
      (fun w => WithTop.coe_le_coe.mpr (min_le_right _ _)) (countable_range_ceil τ N n)
      (countable_range_ceil σ N n)
    have heq : (fun w => M (R n σ w) w) =ᵐ[W]
        W[fun w => M (R n τ w) w | hs'.measurableSpace] := by
      simpa only [hval] using hcond
    rw [setIntegral_congr_ae (hs'.measurableSpace_le _ hA') (heq.mono fun _ hw _ => hw),
      setIntegral_condExp hs'.measurableSpace_le hti hA']
  have hlim (r : Ω → ℝ≥0) (hr : IsStoppingTime ℱ (fun w => (r w : WithTop ℝ≥0)))
      (hrN : ∀ w, r w ≤ N) :
      Tendsto (fun n => ∫ w in A, M (R n r w) w ∂W) atTop
        (𝓝 (∫ w in A, M (r w) w ∂W)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun n => (hmeas _ (hStop r hr n)).aestronglyMeasurable
    · exact integrable_const C
    · exact fun n => ae_of_all _ fun w => hb _ (min_le_right _ _) w
    · exact ae_of_all _ fun w => (hcont w).continuousAt.tendsto.comp (by
        simpa only [R, min_eq_left (hrN w)] using
          (tendsto_dyadicCeiling (r w)).min (tendsto_const_nhds (x := N)))
  exact tendsto_nhds_unique (hlim τ ht hN)
    ((hlim σ hs fun w => (hle w).trans (hN w)).congr fun n => (hEq n).symm)

end SelfSimilarMarkovChains
