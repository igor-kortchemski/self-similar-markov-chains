/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import SelfSimilarMarkovChains.Proofs.PowerDrift
public import SelfSimilarMarkovChains.Proofs.Lemma4_5

/-! # Helpers for the proof of Lemma 4.1 -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SelfSimilarMarkovChains.Lemma4_1

/-- Lemma 4.1: a negative exponent, the normalized power-drift limit, stopped
supermartingales, and almost-sure recurrence of the accessible low-state set. -/
theorem lemma4_1_proof {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ} : Lemma4_1 p a Pi b σ γ μ X ν ξ := by
  intro hset hdecay β hβ htail K haccess
  let _ : ∀ n, IsProbabilityMeasure (μ n) := hset.prob
  have hexp : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤ :=
    lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1 htail hβ
  have hexp_half : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp ((β / 2) * x)) ∂Pi < ⊤ := by
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hexp
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    change 1 ≤ x at hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hx]
  obtain ⟨β₀, hβ₀, hβ₀le, hψ⟩ := SelfSimilarMarkovChains.Lemma4_5.lemma4_5_proof
    hset.levyMeasure hset.prob_limit hset.levy hdecay (β / 2) (half_pos hβ) hexp_half |>.1
  have hβ₀β : β₀ < β := hβ₀le.trans_lt (half_lt_self hβ)
  have hlim : Tendsto (fun n => powerDrift p a n β₀) atTop
      (𝓝 (laplaceExponent σ b Pi β₀)) :=
    tendsto_powerDrift hset.scale hset.levyMeasure hset.a1 hset.a2 htail hβ₀ hβ₀β
  have hevent : ∀ᶠ n in atTop, powerDrift p a n β₀ ≤ 0 ∧ HasMoment p n β₀ :=
    ((tendsto_order.1 hlim).2 0 hψ).mono (fun _ h => h.le) |>.and
      ((eventually_hasMoment hset.scale htail hβ).mono
      fun _ hn => hasMoment_mono hn hβ₀β.le hβ₀.le)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_ge_atTop K).and hevent)
  have hKM : K ≤ M := (hM M le_rfl).1
  refine ⟨⟨β₀, hβ₀, hβ₀β, hψ⟩, ?_, ?_⟩
  · intro l hl hlβ hψl
    refine ⟨tendsto_powerDrift hset.scale hset.levyMeasure hset.a1 hset.a2 htail hl hlβ, ?_⟩
    intro N hKN hN i hNi hX
    exact ChainBasic.supermartingale_stoppedPower (hset.chain i) hset.scale hl hNi
      (fun j hj => (hN j hj).1) (fun j hj => (hN j hj).2)
  · intro i
    apply ChainBasic.ae_returnTime_ne_top (hset.chain i) hset.scale hβ₀ hKM
      (fun j hj => (hM j hj.le).2.2) (fun j hj => (hM j hj.le).2.1)
    intro j hj
    have hj0 : 0 < j := K.pos.trans hj
    let ms : MeasurableSpace (Ω ⟨j, hj0⟩) :=
      (inferInstance : ∀ n, MeasurableSpace (Ω n)) ⟨j, hj0⟩
    let hprob : IsProbabilityMeasure (μ ⟨j, hj0⟩) := hset.prob _
    exact @ChainBasic.IsChain.exists_bounded_access (Ω ⟨j, hj0⟩) ms
      (μ ⟨j, hj0⟩) hprob p K ⟨j, hj0⟩ (X ⟨j, hj0⟩)
      (hset.chain ⟨j, hj0⟩) haccess

end SelfSimilarMarkovChains.Lemma4_1
