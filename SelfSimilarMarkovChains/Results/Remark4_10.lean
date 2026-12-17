/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Proofs.Remark4_10

/-! # Remark 4.10 -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Remark 4.10. -/
theorem remark4_10 : Remark4_10 p a Pi b σ γ μ X ν ξ := by
  exact Remark4_10.remark4_10_proof

end SelfSimilarMarkovChains
