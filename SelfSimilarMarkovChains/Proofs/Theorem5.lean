/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Applications.ZeroDriftLimit
public import SelfSimilarMarkovChains.Applications.ZeroDriftMoments
public import SelfSimilarMarkovChains.Estimates.BandOccupation
public import SelfSimilarMarkovChains.Proofs.Theorem1
public import SelfSimilarMarkovChains.Proofs.Theorem3_i
public import SelfSimilarMarkovChains.Proofs.Theorem4

/-! # Helpers for the proof of Theorem 5 -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Theorem5

variable {p : ℕ+ → PMF ℕ+} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}

/-- The moment conclusions of Theorem 5(iii). -/
theorem thirdPart {c s P : ℝ} (hZD : ZeroDrift p c s P) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hchain : ∀ n, IsChain p n (X n) (μ n)) : ZeroDriftLimit.ThirdPart p μ X c s P := by
  obtain ⟨W, _, _, _, hW, _⟩ :=
    exists_isStoppedBessel_brownianLevy (ν := -(1 + -2 * c / s ^ 2) / 2) hZD.variance_pos
  exact ZeroDriftMoments.part_iii hZD hprob hchain hW Theorem3_i.theorem3_i_proof
    fun _ hK _ => exists_band_occupation_bound hK

/-- Theorem 5, from Theorems 1 and 4 for the Brownian motion with drift of the application. -/
theorem theorem5_of
    (h1 : ∀ (c s : ℝ) (W : Measure C(ℝ≥0, ℝ)),
      Theorem1 p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
        (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)))
    (h4 : ∀ (c s : ℝ) (W : Measure C(ℝ≥0, ℝ)),
      Theorem4 p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
        (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2))) : Theorem5 p μ X :=
  ZeroDriftLimit.theorem5_of_parts
    (fun c s W => ⟨h1 c s W, Theorem3_i.theorem3_i_proof, h4 c s W⟩)
    fun _ _ _ => thirdPart

/-- Theorem 5: chains with asymptotically zero drift. -/
theorem theorem5_proof : Theorem5 p μ X :=
  theorem5_of (fun _ _ _ => Theorem1.theorem1_proof) fun _ _ _ => Theorem4.theorem4_proof

end SelfSimilarMarkovChains.Theorem5
