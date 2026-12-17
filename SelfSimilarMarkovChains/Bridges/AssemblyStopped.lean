/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Assembly
public import SelfSimilarMarkovChains.Bridges.ChainLaw

/-!
# Compact convergence of the stopped chain and of its absorption time

When the Lévy process drifts to `-∞` and the scale satisfies a Foster drift of small exponent, the
rescaled chain stopped on entering `{1, …, K}` converges on deterministic compact horizons, jointly
with its normalized return time, to the Lamperti transform and its lifetime. The statement is kept
on compact horizons because a changing transformation of the paths has to be applied there.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Analysis.RegularVariation BGW.Skorokhod
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+} {a v : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}

/-- Joint convergence, on horizons tending to infinity, of the stopped rescaled chain and of its
normalized return time. The limit path `Z` is a measurable càdlàg version of the Lamperti
transform. -/
theorem tendsto_compact_stopped (ha : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) (hv : EquivalentMonotoneScale a v)
    (hrv : RegularlyVaryingSeq γ v) {K : ℕ+} {M : ℕ} {q : ℝ} (hKM : (K : ℕ) ≤ M)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hfoster : FosterDrift (chainKernel p) v M q)
    (hacc : Accessible p K)
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℕ → Ω n → ℕ+} (hX : ∀ n, IsChain p n (X n) (μ n))
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ξ : ℝ≥0 → Ω' → ℝ} (hξ : IsLevy σ b Pi ξ ν) (hdrift : DriftsToBot ξ ν)
    (hfin : ∀ᵐ ω ∂ν, lifetime γ (fun t => ξ t ω) ≠ ⊤) :
    ∃ (H : ℕ → ℝ≥0) (Z : Ω' → DLoc), (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
      (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
      ∀ k, Tendsto
        (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
          (fun ω => (DLoc.restrict (H k) (rescaledPath v n (stoppedChain (X n) K) ω),
            (returnTime (X n) K ω : ℝ≥0∞).toReal / v n)))
        atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => (DLoc.restrict (H k) (Z ω), (lifetime γ fun t => ξ t ω).toReal)))) := by
  obtain ⟨Ω₁, _, ⟨C⟩⟩ := exists_assembly_coupling ha hPi hA1 hA2 hv hrv
  obtain ⟨x₀, hx₀, hx, hdecay⟩ := exists_decaying_levyPath hξ hdrift
  obtain ⟨H, hH, hHtop, hgood⟩ := exists_good_horizons hξ γ hx₀ hx
  have hxξ : ∀ᵐ ω ∂ν, (x₀ ω).1 = fun t => ξ t ω := by
    filter_upwards [hx] with ω hω
    rw [hω, levyPath_zero_val]
  refine ⟨H, fun ω => lampertiPath γ (x₀ ω) (Or.inl (hdecay ω)), hH, hHtop,
    measurable_lampertiPath hx₀ _, ?_, fun k => ?_⟩
  · filter_upwards [hxξ] with ω hω
    exact congrArg (lamperti γ) hω
  have hs := isScale_of_equivalentMonotoneScale ha hv hrv
  have hv' := equivalentMonotoneScale_cleanScale hv
  obtain ⟨c, hc, hint, hdr⟩ := fosterDrift_cleanScale hfoster
  have hlim := tendsto_lamperti_path_and_absorptionTime C hKM hs.cleanScale.regularlyVaryingSeq
    hv'.2.2.1 hs.cleanScale.pos ha.index_pos (H k).2 (half_pos ha.index_pos)
    (half_lt_self ha.index_pos) (p := q) (β := q / 2)
    ⟨hq₀, half_pos hq₀, Or.inr ⟨hq₁.le, half_lt_self hq₀⟩⟩ hc hv'.1 hint hdr
    (fun j hj _ => hacc.bounded_canonical j (Nat.one_le_iff_ne_zero.mpr (by omega)))
    (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') hx₀ hdecay
    (by
      filter_upwards [hxξ, hfin] with ω hω hω'
      rw [← lifetime_eq_exponentialClockLifetime (x₀ ω).2, hω]
      exact hω')
    (tendsto_restrict_logPath ha hPi hA1 hA2 hv hrv C hξ hx₀ hx M)
    (fun T => (hgood k T).1) (fun T => (hgood k T).2)
  have hlimit : ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
      (fun ω => (absorbedExpPath (x₀ ω) γ (hdecay ω) (H k),
        (exponentialClockLifetime γ (x₀ ω).1).toReal)) =
      ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (lampertiPath γ (x₀ ω) (Or.inl (hdecay ω))),
          (lifetime γ fun t => ξ t ω).toReal)) := by
    apply Subtype.ext
    apply Measure.map_congr
    filter_upwards [hxξ] with ω hω
    have hpath : absorbedExpPath (x₀ ω) γ (hdecay ω) (H k) =
        DLoc.restrict (H k) (lampertiPath γ (x₀ ω) (Or.inl (hdecay ω))) := by
      ext t
      exact (lamperti_eq_absorbedExponentialTimeChange (x₀ ω).2 γ ⟨t.1, t.2.1⟩).symm
    have hlife : exponentialClockLifetime γ (x₀ ω).1 = lifetime γ fun t => ξ t ω :=
      (lifetime_eq_exponentialClockLifetime (x₀ ω).2 γ).symm.trans (congrArg (lifetime γ) hω)
    exact Prod.ext hpath (congrArg ENNReal.toReal hlife)
  have hlim' := hlim.mono_right (le_of_eq (congrArg 𝓝 hlimit))
  refine (PNat.tendsto_comp_val_iff.mpr hlim').congr' ?_
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  have h := (hX n).map_floorPath_absorption (PNat.add_one_le_iff.mp hn) (C n) (H k)
  simp only [rescaledPath_cleanScale, cleanScale_pnat] at h ⊢
  exact h

end SelfSimilarMarkovChains
