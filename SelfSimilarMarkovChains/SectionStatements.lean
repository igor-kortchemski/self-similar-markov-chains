/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Auxiliary
public import SelfSimilarMarkovChains.MainStatements
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Statements of Sections 3 and 4

Each statement is a proposition; the theorems are in `Results`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- `a_n ∫ (e^{β x} - 1) Π*_n(dx)`, the normalized drift of the function `x^β`. -/
noncomputable def powerDrift (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n : ℕ+) (β : ℝ) : ℝ :=
  a n * ∫ x, (Real.exp (β * x) - 1) ∂jumpLaw p n

variable (p a Pi b σ γ ν ξ) in
/-- **Proposition 3.1**: `L_n` started from `x` converges in law to `ξ + x`. The
conclusion includes that `L_n` almost surely does not explode, which the paper's
proposition does not state. -/
def Proposition3_1 : Prop :=
  IsScale γ a → IsLevyMeasure Pi → A1 p a Pi → A2 p a Pi b σ → IsProbabilityMeasure ν →
    IsLevy σ b Pi ξ ν → ∀ (x : ℝ) (Θ : ℕ+ → Type) [∀ n, MeasurableSpace (Θ n)]
    (P : ∀ n, Measure (Θ n)) [∀ n, IsProbabilityMeasure (P n)] (L : ∀ n, ℝ≥0 → Θ n → EReal),
    (∀ n, IsJumpProcess (jumpRates p a n) x (L n) (P n)) →
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, L n t ω ≠ ⊤) ∧
        TendstoInLaw atTop P (fun n ω t => (L n t ω).toReal) ν fun ω t => ξ t ω + x

variable (p a γ) in
/-- **Lemma 3.2**: `X_n(𝒩_n(t)) / n` and `exp(L_n(τ_n(t)))` have the same finite-dimensional
laws. -/
def Lemma3_2 : Prop :=
  IsScale γ a → ∀ (n : ℕ+) (Θ Θ' : Type) [MeasurableSpace Θ] [MeasurableSpace Θ']
    (P : Measure Θ) (P' : Measure Θ') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Θ → ℕ+) (N : ℝ≥0 → Θ → ℕ) (L : ℝ≥0 → Θ' → EReal),
    IsChain p n X P → IsPoissonProcess (a n) N P →
    IndepFun (fun ω k => X k ω) (fun ω t => N t ω) P →
    IsJumpProcess (jumpRates p a n) 0 L P' →
      (∀ᵐ ω ∂P', ∀ t, L (timeChange a n (fun s => L s ω) t) ω ≠ ⊤) ∧
      ∀ I : Finset ℝ≥0,
        P.map (fun ω (t : I) => (X (N t ω) ω : ℝ) / n) =
          P'.map fun ω (t : I) => Real.exp (L (timeChange a n (fun s => L s ω) t) ω).toReal

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Lemma 4.1**, with the integral in (ii) and (iii) over `ℝ`. In (iii) the moment condition
says that the integral converges. -/
def Lemma4_1 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → DriftsToBot ξ ν → ∀ β, 0 < β → UpwardTailBound p a β →
    ∀ K, Accessible p K →
      (∃ β₀, 0 < β₀ ∧ β₀ < β ∧ laplaceExponent σ b Pi β₀ < 0) ∧
      (∀ β₀, 0 < β₀ → β₀ < β → laplaceExponent σ b Pi β₀ < 0 →
        Tendsto (fun n => powerDrift p a n β₀) atTop (𝓝 (laplaceExponent σ b Pi β₀)) ∧
        ∀ M, K ≤ M → (∀ n, M ≤ n → HasMoment p n β₀ ∧ powerDrift p a n β₀ ≤ 0) →
          ∀ i, M ≤ i → ∀ hX : ∀ k, Measurable (X i k),
            Supermartingale (fun k ω => (stoppedChain (X i) M k ω : ℝ) ^ β₀)
              (pathFiltration (X i) hX) (μ i)) ∧
      ∀ i, ∀ᵐ ω ∂μ i, returnTime (X i) K ω ≠ ⊤

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Lemma 4.2**, with (i) for the exponents `β < β₀`: it can fail at `β₀` itself, where (A4) only
bounds the upward tail. -/
def Lemma4_2 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → ∀ K, Accessible p K → ∀ β₀, A4 p a Pi b σ γ β₀ →
    (∀ n, K < n → HasMoment p n β₀) →
      (∀ β, 0 < β → β < β₀ →
        ∃ M, K ≤ M ∧ ∃ c, 0 < c ∧ ∀ n, M ≤ n → HasMoment p n β ∧ powerDrift p a n β ≤ -c) ∧
      (∀ n, K < n → ∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ∂μ n < ⊤) ∧
      (A5 p a Pi b σ γ β₀ → ∀ n, ∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ∂μ n < ⊤)

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Corollary 4.4**, for every exponent `β ≤ β₀` and every `M` and `c` as in Lemma 4.2(i). -/
def Corollary4_4 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → ∀ K, Accessible p K → ∀ β₀, A4 p a Pi b σ γ β₀ →
    (∀ n, K < n → HasMoment p n β₀) → ∀ β, 0 < β → β ≤ β₀ → ∀ M, K ≤ M → ∀ c, 0 < c →
    (∀ n, M ≤ n → HasMoment p n β ∧ powerDrift p a n β ≤ -c) →
    ∀ (n : ℕ+) (Θ : Type) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
      (L : ℝ≥0 → Θ → EReal) (hL : IsJumpProcess (jumpRates p a n) 0 L P),
      Supermartingale (fun (t : ℝ≥0) ω =>
          let u := (min (t : ℝ≥0∞) (entranceTime n M fun s => L s ω)).toNNReal
          Real.exp (β * (L u ω).toReal + c * u))
        (pathFiltration L hL.measurable) P

variable (Pi b σ ν ξ) in
/-- **Lemma 4.5**. -/
def Lemma4_5 : Prop :=
  IsLevyMeasure Pi → IsProbabilityMeasure ν → IsLevy σ b Pi ξ ν → DriftsToBot ξ ν →
    ∀ β, 0 < β → ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂Pi < ⊤ →
      (∃ β₀, 0 < β₀ ∧ β₀ ≤ β ∧ laplaceExponent σ b Pi β₀ < 0) ∧
      ∀ β₀, 0 < β₀ → β₀ ≤ β → laplaceExponent σ b Pi β₀ < 0 → ∀ u : ℝ, 0 ≤ u →
        ν {ω | (u : EReal) < ⨆ s, (ξ s ω : EReal)} ≤ ENNReal.ofReal (Real.exp (-β₀ * u))

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Lemma 4.6**, for every exponent `β₀` as in Lemma 4.1(i). -/
def Lemma4_6 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → DriftsToBot ξ ν → ∀ β, 0 < β → UpwardTailBound p a β →
    ∀ K, Accessible p K → ∀ β₀, 0 < β₀ → β₀ < β → laplaceExponent σ b Pi β₀ < 0 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in atTop, ∀ i : ℕ+, (i : ℝ) ≤ ε ^ 2 * n →
      μ i {ω | ∃ k, ε * n ≤ X i k ω ∧ ∀ j, 1 ≤ j → j ≤ k → K < X i j ω} ≤
        ENNReal.ofReal (2 * ε ^ β₀)

/-- **Lemma 4.7**, with the bound `ε` for a nonnegative `f` and `2 ε` in general. The conclusion is
a uniform bound, which dominates the Skorokhod distance; `f` is extended by `0` at `∞`. -/
def Lemma4_7 : Prop :=
  ∀ (ε : ℝ) (f : ℝ≥0 → ℝ) (s : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0), 0 < ε → IsCadlag f →
    Tendsto f atTop (𝓝 0) → Monotone s → (∀ t, ContinuousWithinAt s (Ici t) t) →
    (∀ t, T ≤ t → |f t| < ε) →
      let g : ℝ≥0 → ℝ := fun t => if s t = ⊤ then 0 else f (s t).toNNReal
      let h : ℝ≥0 → ℝ := fun t => f (min (s t) T).toNNReal
      IsCadlag g ∧ IsCadlag h ∧ (∀ t, |g t - h t| ≤ 2 * ε) ∧
        ((∀ t, 0 ≤ f t) → ∀ t, |g t - h t| ≤ ε)

variable (p a Pi b σ γ ν ξ) in
/-- **Lemma 4.8**: joint convergence of `L_n^{(M)}`, the process `L_n` absorbed on reaching
`{1, …, M}`, and of the integral `α_n^{(M)}` of its relative rate. Here `{1, …, M}` is accessible,
since the absorption time can be infinite otherwise; the conclusion includes that the integrals are
almost surely finite. -/
def Lemma4_8 : Prop :=
  IsScale γ a → IsLevyMeasure Pi → A1 p a Pi → A2 p a Pi b σ → A3 p a → IsProbabilityMeasure ν →
    IsLevy σ b Pi ξ ν → DriftsToBot ξ ν → ∀ M, Accessible p M →
    ∀ (Θ : ℕ+ → Type) [∀ n, MeasurableSpace (Θ n)] (P : ∀ n, Measure (Θ n))
      [∀ n, IsProbabilityMeasure (P n)] (L : ∀ n, ℝ≥0 → Θ n → EReal),
    (∀ n, IsJumpProcess (jumpRates p (truncatedScale a M) n) 0 (L n) (P n)) →
      let α : ∀ n, Θ n → ℝ≥0∞ := fun n ω =>
        ∫⁻ s in Ioi (0 : ℝ), relativeRate (truncatedScale a M) n (L n s.toNNReal ω)
      (∀ n, ∀ᵐ ω ∂P n, (∀ t, L n t ω ≠ ⊤) ∧ α n ω ≠ ⊤) ∧
      (∀ᵐ ω ∂ν, lifetime γ (fun t => ξ t ω) ≠ ⊤) ∧
      TendstoInLawJoint atTop P (fun n ω t => (L n t ω).toReal) (fun n ω => (α n ω).toReal) ν
        (fun ω t => ξ t ω) fun ω => (lifetime γ fun t => ξ t ω).toReal

variable (p a Pi b σ γ ν ξ) in
/-- **Lemma 4.9**, for a scale of the form (27). -/
def Lemma4_9 : Prop :=
  IsScale γ a → IsLevyMeasure Pi → A1 p a Pi → A2 p a Pi b σ → A3 p a → IsProbabilityMeasure ν →
    IsLevy σ b Pi ξ ν → DriftsToBot ξ ν →
    ∀ h : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
    (∀ k, 1 ≤ k → Tendsto (iteratedDeriv k h) atTop (𝓝 0)) →
    (∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ γ * Real.exp (h (Real.log n))) →
      ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ+, ∃ C, 0 < C ∧ ∀ n : ℕ+, M ≤ n →
        Summable (fun k : ℕ+ => (a k ^ β - a n ^ β) * (p n k).toReal) ∧
        ∑' k : ℕ+, (a k ^ β - a n ^ β) * (p n k).toReal ≤ -C * a n ^ (β - 1)

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Remark 4.10**: convergence of the moments of order `q < β₀ / γ` of the absorption time,
for every accessible `{1, …, K}`. The conclusion includes that the moments of the limit are
finite. -/
def Remark4_10 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → ∀ K, Accessible p K → ∀ β₀, A4 p a Pi b σ γ β₀ →
    (∀ n, K < n → HasMoment p n β₀) → ∀ q, 1 ≤ q → q < β₀ / γ →
      ∫⁻ ω, lifetime γ (fun t => ξ t ω) ^ q ∂ν < ⊤ ∧
      Tendsto (fun n : ℕ+ =>
          ∫⁻ ω, ((returnTime (X n) K ω : ℝ≥0∞) / ENNReal.ofReal (a n)) ^ q ∂μ n) atTop
        (𝓝 (∫⁻ ω, lifetime γ (fun t => ξ t ω) ^ q ∂ν))

end SelfSimilarMarkovChains
