/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import SelfSimilarMarkovChains.Proofs.BesselExistence
public import SelfSimilarMarkovChains.Proofs.BesselUniqueness

/-! # Helpers for the proof of the Bessel characterization -/

public section

namespace SelfSimilarMarkovChains

/-- The stopped Bessel law exists and is the unique solution of its martingale problem. -/
theorem besselCharacterization_proof : BesselCharacterization := by
  intro ν x hx
  obtain ⟨P₀, h₀⟩ := exists_isStoppedBessel ν hx
  have hs := h₀.solves hx
  exact ⟨⟨P₀, hs, fun Q hQ => hQ.eq hx hs⟩,
    fun P => ⟨fun h => h.solves hx, fun h => h.eq hx hs ▸ h₀⟩⟩

end SelfSimilarMarkovChains
