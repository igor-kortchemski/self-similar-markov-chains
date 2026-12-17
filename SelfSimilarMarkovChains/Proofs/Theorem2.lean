/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import SelfSimilarMarkovChains.Proofs.Theorem3_i

/-! # Helpers for the proof of Theorem 2 -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Theorem2

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Theorem 2: the path marginal of the joint convergence of Theorem 3(i). -/
theorem theorem2_proof : Theorem2 p a Pi b σ γ μ X ν ξ :=
  fun hset hA3 hdrift K hacc =>
    (Theorem3_i.theorem3_i_proof hset hA3 hdrift K hacc).2.2.fst

end SelfSimilarMarkovChains.Theorem2
