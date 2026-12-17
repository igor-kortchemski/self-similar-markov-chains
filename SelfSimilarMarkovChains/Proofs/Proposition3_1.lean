/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.JumpLaw
public import SelfSimilarMarkovChains.Bridges.LevyLaw
public import SelfSimilarMarkovChains.Convergence.Diagonal

/-! # Helpers for the proof of Proposition 3.1 -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- The logarithmic jump processes converge in law to the translated Lévy process. -/
theorem proposition3_1_proof : Proposition3_1 p a Pi b σ γ ν ξ := by
  intro ha hPi hA1 hA2 hν hξ x Θ _ P _ L hL
  let _ : IsProbabilityMeasure ν := hν
  let d := generatorData p (cleanScale a) Pi b σ
  have hd : d.Valid := valid_generatorData ha hPi
  have h1 : scaledJumpRatioVagueConvergence d := hA1.generatorData
  have h2 : scaledTruncatedLogJumpMomentsConverge d := hA2.generatorData
  have hlocal (n : ℕ+) := (hL n).localLaw
    (jumpRates_eq_interpJumpMeasure ha n) hd h1 h2
  choose Y hY hYeq hYlaw using fun n => (hlocal n).2
  let Z := levyPath hξ x
  have hZ : Measurable Z := measurable_levyPath hξ x
  have hZlaw : ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') Z =
      levyLocalLaw d x := by
    exact hξ.localLaw hPi x
  have hbgw := tendstoOnFixedHorizonRestrictions_localProcessLaw_levyLocalLaw
    d hd h1 h2 x
  let H : ℕ → ℝ≥0 := fun k => k
  have hH : Tendsto H atTop atTop := tendsto_natCast_atTop_atTop
  have hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨P n, inferInstance⟩ : ProbabilityMeasure (Θ n))
        (fun ω => DLoc.restrict (H k) (Y n ω))) atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω)))) := by
    intro k
    have hT := hbgw (H k)
    have hT' : Tendsto (fun n : ℕ+ =>
        (localProcessLaw d hd h1 h2 n.val x).map (DLoc.restrict (H k))) atTop
        (𝓝 ((levyLocalLaw d x).map (DLoc.restrict (H k)))) :=
      PNat.tendsto_comp_val_iff.mpr hT
    have hs (n : ℕ+) :
        ProbabilityMeasure.map (⟨P n, inferInstance⟩ : ProbabilityMeasure (Θ n))
            (fun ω => DLoc.restrict (H k) (Y n ω)) =
          (localProcessLaw d hd h1 h2 n.val x).map (DLoc.restrict (H k)) := by
      rw [← hYlaw n]
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map (DLoc.measurable_restrict (H k)) (hY n)).symm
    have hz :
        ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
            (fun ω => DLoc.restrict (H k) (Z ω)) =
          (levyLocalLaw d x).map (DLoc.restrict (H k)) := by
      rw [← hZlaw]
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map (DLoc.measurable_restrict (H k)) hZ).symm
    exact hz ▸ hT'.congr (fun n => (hs n).symm)
  have hTN := tendstoInLaw_of_restrict Y Z hY hZ H hH hconv
  refine ⟨fun n => (hlocal n).1, ?_⟩
  apply (tendstoInLawJoint_congr_ae (E := Unit) (Y := fun n ω => (Y n ω).1)
    (Y' := fun n ω t => (L n t ω).toReal) (S := fun _ _ => ())
    (S' := fun _ _ => ()) (Z := fun ω => (Z ω).1)
    (Z' := fun ω t => ξ t ω + x) (R := fun _ => ()) (R' := fun _ => ()) ?_ ?_ ?_ ?_).mp hTN
  · intro n
    filter_upwards [hYeq n] with ω hω
    funext t
    exact hω t
  · intro n
    rfl
  · rfl
  · rfl

end SelfSimilarMarkovChains
