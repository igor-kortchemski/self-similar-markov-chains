/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The auxiliary process `L_n` and Poisson processes

`L_n` (Section 3) is the pure jump Markov process on `ℝ` with generator (10). It may explode, and
then takes the value `⊤`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- `a_j Π*_j`, with the convention that it is `0` for `j = 0`. -/
noncomputable def scaledJumpLaw (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (j : ℕ) : Measure ℝ :=
  if h : 0 < j then ENNReal.ofReal (a j) • jumpLaw p ⟨j, h⟩ else 0

/-- The jump rates of `L_n` from `x`: the interpolation, with weights `1 - {n e^x}` and `{n e^x}`,
of `a_j Π*_j` at the two integers around `n e^x`. -/
noncomputable def jumpRates (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n : ℕ+) (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - Int.fract (n * Real.exp x)) • scaledJumpLaw p a ⌊n * Real.exp x⌋₊ +
    ENNReal.ofReal (Int.fract (n * Real.exp x)) • scaledJumpLaw p a (⌊n * Real.exp x⌋₊ + 1)

/-- The law of the state after a jump from `x`; a state of total rate `0` is absorbing. -/
noncomputable def nextLaw (q : ℝ → Measure ℝ) (x : ℝ) : Measure ℝ :=
  open Classical in
  if q x univ = 0 then Measure.dirac x else (q x univ)⁻¹ • (q x).map (x + ·)

/-- The `k`-th jump time, for exponential variables `E` and successive states `Z`. -/
noncomputable def jumpTime {Ω : Type*} (q : ℝ → Measure ℝ) (Z E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, ENNReal.ofReal (E i ω) / q (Z i ω) univ

/-- `L` is the pure jump Markov process with jump rates `q` started from `x`. It visits the states
`Z 0, Z 1, …` of a Markov chain, stays in `Z k` for an exponential time of parameter
`q (Z k) ℝ`, and is `⊤` after an explosion. The path is described for every `ω`, not only
almost surely. -/
structure IsJumpProcess {Ω : Type*} [MeasurableSpace Ω] (q : ℝ → Measure ℝ) (x : ℝ)
    (L : ℝ≥0 → Ω → EReal) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (L t)
  exists_states : ∃ Z E : ℕ → Ω → ℝ, (∀ k, Measurable (Z k)) ∧ (∀ k, Measurable (E k)) ∧
    (∀ᵐ ω ∂μ, Z 0 ω = x) ∧
    (∀ (k : ℕ) (A : Set (Iic k → ℝ)) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      μ ({ω | (fun i : Iic k => Z i ω) ∈ A} ∩ {ω | Z (k + 1) ω ∈ B}) =
        ∫⁻ ω in {ω | (fun i : Iic k => Z i ω) ∈ A}, nextLaw q (Z k ω) B ∂μ) ∧
    (∀ k, μ.map (E k) = expMeasure 1) ∧ iIndepFun E μ ∧
    IndepFun (fun ω k => Z k ω) (fun ω k => E k ω) μ ∧
    ∀ ω, ∀ t : ℝ≥0,
      (∀ k, jumpTime q Z E k ω ≤ t → (t : ℝ≥0∞) < jumpTime q Z E (k + 1) ω → L t ω = Z k ω) ∧
      ((∀ k, jumpTime q Z E k ω ≤ t) → L t ω = ⊤)

/-- `N` is a Poisson process of intensity `r`. -/
structure IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω] (r : ℝ) (N : ℝ≥0 → Ω → ℕ)
    (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (N t)
  zero : ∀ᵐ ω ∂μ, N 0 ω = 0
  path : ∀ᵐ ω ∂μ, Monotone (fun t => N t ω) ∧ IsCadlag fun t => (N t ω : ℝ)
  indep : HasIndepIncrements (fun t ω => (N t ω : ℝ)) μ
  law_increment : ∀ s t : ℝ≥0, s ≤ t →
    μ.map (fun ω => N t ω - N s ω) = poissonMeasure (r.toNNReal * (t - s))

/-- `a_{n exp(l)} / a_n` along a path `l` with values in `ln ℕ - ln n`. -/
noncomputable def relativeRate (a : ℕ → ℝ) (n : ℕ+) (l : EReal) : ℝ≥0∞ :=
  ENNReal.ofReal (a ⌊n * Real.exp l.toReal⌋₊ / a n)

/-- `τ_n(t) = inf {u ≥ 0 : ∫_0^u a_{n exp(L_n(s))} / a_n ds > t}`. -/
noncomputable def timeChange (a : ℕ → ℝ) (n : ℕ+) (l : ℝ≥0 → EReal) (t : ℝ≥0) : ℝ≥0 :=
  sInf {u | (t : ℝ≥0∞) < ∫⁻ s in Ioc 0 (u : ℝ), relativeRate a n (l s.toNNReal)}

/-- `a^{(M)}`: the sequence `a` with its terms of index at most `M` set to `0`. -/
def truncatedScale (a : ℕ → ℝ) (M : ℕ+) (j : ℕ) : ℝ := if j ≤ M then 0 else a j

/-- `α_n^{(M)} = inf {t ≥ 0 : n exp(L_n(t)) ≤ M}`, infinite if there is no such time. -/
noncomputable def entranceTime (n M : ℕ+) (l : ℝ≥0 → EReal) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : l t ≠ ⊤ ∧ n * Real.exp (l t).toReal ≤ M), (t : ℝ≥0∞)

end SelfSimilarMarkovChains
