/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements

/-!
# The other statements of Section 5

Each statement is a proposition; the theorems are in `Results`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+}

/-! ## Non-increasing chains -/

/-- `Π`: the image by `ln` of `m(dx) / (1 - x)` on `(0, 1)`. -/
noncomputable def logImage (m : Measure ℝ) : Measure ℝ :=
  ((m.restrict (Ioo 0 1)).withDensity fun x => ENNReal.ofReal (1 - x)⁻¹).map Real.log

/-- **Proposition 5.1**, with the mass of `1` counted negatively in `b`, and with no mass at
`1/e`, since `Π({-1}) = 0` is assumed throughout. -/
def Proposition5_1 (p : ℕ+ → PMF ℕ+) : Prop :=
  ∀ (a : ℕ → ℝ) (γ : ℝ) (m : Measure ℝ) [IsFiniteMeasure m], IsScale γ a → m ≠ 0 →
    m (Icc 0 1)ᶜ = 0 → m {0} = 0 → m {Real.exp (-1)} = 0 → (∀ n k, n < k → p n k = 0) →
    (∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ+ => a n * ∑' k : ℕ+, (1 - (k : ℝ) / n) * f (k / n) * (p n k).toReal)
        atTop (𝓝 (∫ x, f x ∂m))) →
    let Pi := logImage m
    let b := ∫ x in Icc (-1) 0, x ∂Pi - m.real {1}
    ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂Pi < ⊤ ∧ IsLevyMeasure Pi ∧
      b = ∫ x in Ico (Real.exp (-1)) 1, Real.log x / (1 - x) ∂m - m.real {1} ∧
      A1 p a Pi ∧ A2 p a Pi b 0 ∧ (∀ β, 0 < β → UpwardTailBound p a β) ∧
      ∀ β₀, γ < β₀ → A5 p a Pi b 0 γ β₀

/-- **Proposition 5.2**, with the exponents in (A3) and (A5) at most `P`. -/
def Proposition5_2 (p : ℕ+ → PMF ℕ+) : Prop :=
  ∀ c s P : ℝ, ZeroDrift p c s P →
    let r := -2 * c / s ^ 2
    let b := (2 * c - s ^ 2) / 2
    A1 p square 0 ∧ A2 p square 0 b s ∧ (∀ β, 0 < β → β ≤ P → UpwardTailBound p square β) ∧
      (1 < r → ∀ β₀, 2 < β₀ → β₀ < 1 + r → β₀ ≤ P → A5 p square 0 b s 2 β₀)

/-- **Lemma 5.3**. -/
def Lemma5_3 (p : ℕ+ → PMF ℕ+) : Prop :=
  ∀ c s P : ℝ, ZeroDrift p c s P →
    Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in {x | 1 < |x|}, ENNReal.ofReal |Real.exp x - 1| ∂jumpLaw p n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in {x | 1 < |x|}, ENNReal.ofReal ((Real.exp x - 1) ^ 2) ∂jumpLaw p n) atTop (𝓝 0)

/-- **Lemma 5.4**. -/
def Lemma5_4 (p : ℕ+ → PMF ℕ+) : Prop :=
  ∀ c s P : ℝ, ZeroDrift p c s P →
    Tendsto (fun ε : ℝ => limsup (fun n : ℕ+ => ENNReal.ofReal ((n : ℝ) ^ 2) *
      ∫⁻ x in {x | |x| < ε}, ENNReal.ofReal (|x| ^ 3) ∂jumpLaw p n) atTop) (𝓝[>] 0) (𝓝 0)

end SelfSimilarMarkovChains
