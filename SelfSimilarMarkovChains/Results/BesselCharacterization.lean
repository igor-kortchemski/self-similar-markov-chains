/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import SelfSimilarMarkovChains.Proofs.BesselCharacterization

/-! # The Bessel characterization -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- The Bessel characterization. -/
theorem besselCharacterization : BesselCharacterization := by
  exact besselCharacterization_proof

end SelfSimilarMarkovChains
