/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Proofs.Corollary4_4

/-! # Corollary 4.4 -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Corollary 4.4. -/
theorem corollary4_4 : Corollary4_4 p a Pi b σ γ μ X ν ξ := by
  exact Corollary4_4.corollary4_4_proof

end SelfSimilarMarkovChains
