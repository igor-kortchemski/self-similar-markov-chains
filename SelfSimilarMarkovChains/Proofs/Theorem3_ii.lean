/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Estimates.Lifetime
public import SelfSimilarMarkovChains.Proofs.Lemma4_2
public import SelfSimilarMarkovChains.Proofs.Remark4_10

/-!
# Helpers for the proof of Theorem 3(ii)

The mean of the rescaled absorption time is the case `q = 1` of Remark 4.10, and the mean of the
lifetime is `1 / |Ψ(γ)|`, since `Ψ(γ) < 0` under (A4).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Theorem3_ii

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Under (A4) for `β₀`, with finite moments above an accessible cutoff, the Laplace exponent is
negative on `(0, β₀)`. -/
theorem laplaceExponent_neg_of_A4 (hset : Setting p a Pi b σ γ μ X ν ξ) {K : ℕ+}
    (hK : Accessible p K) {β₀ : ℝ} (hA4 : A4 p a Pi b σ γ β₀)
    (hmom : ∀ n, K < n → HasMoment p n β₀) {β : ℝ} (hβ : 0 < β) (hββ₀ : β < β₀) :
    laplaceExponent σ b Pi β < 0 := by
  obtain ⟨M, -, c, hc, hM⟩ :=
    (Lemma4_2.lemma4_2_proof hset K hK β₀ hA4 hmom).1 β hβ hββ₀
  have hlim := tendsto_powerDrift hset.scale hset.levyMeasure hset.a1 hset.a2 hA4.tail hβ hββ₀
  have hle : laplaceExponent σ b Pi β ≤ -c :=
    le_of_tendsto hlim ((eventually_ge_atTop M).mono fun n hn => (hM n hn).2)
  linarith

/-- Theorem 3(ii), from Remark 4.10 for the same data. -/
theorem theorem3_ii_of (hmoments : Remark4_10 p a Pi b σ γ μ X ν ξ) :
    Theorem3ii p a Pi b σ γ μ X ν ξ := by
  intro hset _ _ K hK β₀ hA4 hmom
  have := hset.prob_limit
  have hγ := hset.scale.index_pos
  have hlim := (hmoments hset K hK β₀ hA4 hmom 1 le_rfl ((one_lt_div hγ).mpr hA4.index_lt)).2
  have hmean := hset.levy.lintegral_lifetime hset.levyMeasure hγ
    (lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1
      (hA4.tail.mono hA4.index_lt.le) hγ)
    (laplaceExponent_neg_of_A4 hset hK hA4 hmom hγ hA4.index_lt)
  simp only [ENNReal.rpow_one, hmean] at hlim
  refine hlim.congr fun n => ?_
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (hset.scale.pos n n.pos)).ne')

/-- The mean of the normalized absorption time converges. -/
theorem theorem3_ii_proof : Theorem3ii p a Pi b σ γ μ X ν ξ :=
  theorem3_ii_of Remark4_10.remark4_10_proof

end SelfSimilarMarkovChains.Theorem3_ii
