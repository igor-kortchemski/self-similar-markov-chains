/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Proofs.Lemma4_7

/-! # Lemma 4.7 -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- Lemma 4.7. -/
theorem lemma4_7 : Lemma4_7 := by
  exact lemma4_7_proof

end SelfSimilarMarkovChains
