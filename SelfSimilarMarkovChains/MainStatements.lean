/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Cadlag

/-!
# The main statements

The definitions and the statements of Theorems 1 to 5, of Corollary 5.6 and of the characterization
of the stopped Bessel law, each as a proposition; the theorems are in `Results`. They are in one
module so that `Challenge.lean`, which restates them, elaborates to the same terms.

The chain has state space `ℕ+` and transition probabilities `p n k`; `a n` is the time scale, of
index `γ`. The Bessel process of real index `ν` (dimension `2(ν + 1)`, possibly zero or negative)
started from `x > 0` and stopped on reaching `0` is the Lamperti transform of Brownian motion with
drift `ν`; the companion theorem identifies its law with the unique solution of the martingale
problem for the Bessel generator.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- The positive integers form a discrete measurable space. -/
instance measurableSpacePNat : MeasurableSpace ℕ+ := ⊤

instance discreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ => trivial⟩

/-! ## The chain -/

/-- `X` is a homogeneous Markov chain with transition probabilities `p`, started from `n`. -/
structure IsChain {Ω : Type*} [MeasurableSpace Ω] (p : ℕ+ → PMF ℕ+) (n : ℕ+)
    (X : ℕ → Ω → ℕ+) (μ : Measure Ω) : Prop where
  measurable : ∀ k, Measurable (X k)
  start : ∀ᵐ ω ∂μ, X 0 ω = n
  step : ∀ (k : ℕ) (x : ℕ → ℕ+),
    μ {ω | ∀ i ≤ k + 1, X i ω = x i} = μ {ω | ∀ i ≤ k, X i ω = x i} * p (x k) (x (k + 1))

/-- `A^{(K)}`: the first time `k ≥ 1` at which the chain is in `{1, …, K}`; `⊤` if there is none. -/
noncomputable def returnTime {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (ω : Ω) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k ∧ X k ω ≤ K), (k : ℕ∞)

/-- `X^†`: the chain stopped at time `A^{(K)}`. -/
noncomputable def stoppedChain {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (k : ℕ) (ω : Ω) : ℕ+ :=
  X (min (k : ℕ∞) (returnTime X K ω)).toNat ω

/-- `{1, …, K}` is accessible from every starting point, in any number of steps, `0` included. -/
def Accessible (p : ℕ+ → PMF ℕ+) (K : ℕ+) : Prop :=
  ∀ n : ℕ+, ∃ (k : ℕ) (x : ℕ → ℕ+), x 0 = n ∧ x k ≤ K ∧ ∀ i < k, p (x i) (x (i + 1)) ≠ 0

/-- The rescaled path `t ↦ X(⌊a_n t⌋) / n`. -/
noncomputable def rescaled {Ω : Type*} (a : ℕ → ℝ) (n : ℕ+) (X : ℕ → Ω → ℕ+) (ω : Ω) :
    ℝ≥0 → ℝ :=
  fun t => (X ⌊a n * t⌋₊ ω : ℝ) / (n : ℝ)

/-! ## The assumptions -/

/-- `Π*_n`: the law of `ln(X_n(1) / n)`. -/
noncomputable def jumpLaw (p : ℕ+ → PMF ℕ+) (n : ℕ+) : Measure ℝ :=
  (p n).toMeasure.map fun k : ℕ+ => Real.log k - Real.log n

/-- `a` is a sequence of reals, positive from index `1` on and regularly varying with index
`γ > 0`. The value `a 0` plays no role. -/
structure IsScale (γ : ℝ) (a : ℕ → ℝ) : Prop where
  index_pos : 0 < γ
  pos : ∀ n, 1 ≤ n → 0 < a n
  regularlyVarying : ∀ x : ℝ, 0 < x →
    Tendsto (fun n : ℕ => a ⌊x * n⌋₊ / a n) atTop (𝓝 (x ^ γ))

/-- The standing assumptions on the Lévy measure `Π`: no mass at `0`, `-1` and `1`, and
`∫ (1 ∧ x²) Π(dx) < ∞`. -/
structure IsLevyMeasure (Pi : Measure ℝ) : Prop where
  zero : Pi {0} = 0
  neg_one : Pi {-1} = 0
  one : Pi {1} = 0
  lintegral_lt_top : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂Pi < ⊤

/-- **(A1)**: `a_n Π*_n → Π` vaguely on `[-∞, ∞] \ {0}`. The test functions are the continuous
functions on `[-∞, ∞]` that vanish near `0`. -/
def A1 (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (Pi : Measure ℝ) : Prop :=
  ∀ f : EReal → ℝ, Continuous f → (∀ᶠ x in 𝓝 0, f x = 0) →
    Tendsto (fun n : ℕ+ => a n * ∫ x : ℝ, f x ∂jumpLaw p n) atTop (𝓝 (∫ x : ℝ, f x ∂Pi))

/-- **(A2)**: convergence of the truncated first and second moments. -/
def A2 (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (Pi : Measure ℝ) (b σ : ℝ) : Prop :=
  Tendsto (fun n : ℕ+ => a n * ∫ x in Icc (-1) 1, x ∂jumpLaw p n) atTop (𝓝 b) ∧
  Tendsto (fun n : ℕ+ => a n * ∫ x in Icc (-1) 1, x ^ 2 ∂jumpLaw p n) atTop
    (𝓝 (σ ^ 2 + ∫ x in Icc (-1) 1, x ^ 2 ∂Pi))

/-- `limsup a_n ∫_1^∞ e^{β x} Π*_n(dx) < ∞`. -/
def UpwardTailBound (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (β : ℝ) : Prop :=
  limsup (fun n : ℕ+ => ENNReal.ofReal (a n) *
    ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β * x)) ∂jumpLaw p n) atTop < ⊤

/-- **(A3)**: the upward tail bound holds for some `β > 0`. -/
def A3 (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) : Prop := ∃ β : ℝ, 0 < β ∧ UpwardTailBound p a β

/-- The Laplace exponent `Ψ` of the Lévy process with characteristics `(σ, b, Π)`. It has this
meaning for `l ≥ 0` with `∫_1^∞ e^{l x} Π(dx) < ∞`, and is used only for such `l`. -/
noncomputable def laplaceExponent (σ b : ℝ) (Pi : Measure ℝ) (l : ℝ) : ℝ :=
  σ ^ 2 * l ^ 2 / 2 + b * l +
    ∫ x, (Real.exp (l * x) - 1 - l * x * (Icc (-1) 1).indicator 1 x) ∂Pi

/-- **(A4)** for the exponent `β₀`. With (A1), the tail bound makes `Ψ(β₀)` well defined. -/
structure A4 (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (Pi : Measure ℝ) (b σ γ β₀ : ℝ) : Prop where
  index_lt : γ < β₀
  tail : UpwardTailBound p a β₀
  laplace_neg : laplaceExponent σ b Pi β₀ < 0

/-- `∑_k k^β p_{n,k} < ∞`. -/
def HasMoment (p : ℕ+ → PMF ℕ+) (n : ℕ+) (β : ℝ) : Prop :=
  ∑' k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ β) * p n k < ⊤

/-- **(A5)** for the exponent `β₀`. -/
structure A5 (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (Pi : Measure ℝ) (b σ γ β₀ : ℝ) : Prop extends
    A4 p a Pi b σ γ β₀ where
  moment : ∀ n, HasMoment p n β₀

/-! ## The limit -/

/-- The characteristic exponent `Φ` of the Lévy process with characteristics `(σ, b, Π)`. -/
noncomputable def charExponent (σ b : ℝ) (Pi : Measure ℝ) (l : ℝ) : ℂ :=
  -(σ ^ 2 * l ^ 2 / 2 : ℝ) + Complex.I * b * l +
    ∫ x : ℝ, (Complex.exp (Complex.I * l * x) - 1 -
      Complex.I * l * x * (Icc (-1 : ℝ) 1).indicator 1 x) ∂Pi

/-- `ξ` is a Lévy process with characteristics `(σ, b, Π)`, started from `0`, with every path
càdlàg. -/
structure IsLevy {Ω : Type*} [MeasurableSpace Ω] (σ b : ℝ) (Pi : Measure ℝ)
    (ξ : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (ξ t)
  cadlag : ∀ ω, IsCadlag fun t => ξ t ω
  zero : ∀ ω, ξ 0 ω = 0
  indep : HasIndepIncrements ξ μ
  charFun_increment : ∀ s t : ℝ≥0, s ≤ t → ∀ l : ℝ,
    charFun (μ.map fun ω => ξ t ω - ξ s ω) l =
      Complex.exp (((t : ℝ) - s : ℝ) * charExponent σ b Pi l)

/-- `ξ` drifts to `-∞`. -/
def DriftsToBot {Ω : Type*} [MeasurableSpace Ω] (ξ : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun t => ξ t ω) atTop atBot

/-- `∫_0^u e^{γ x(s)} ds`. -/
noncomputable def clock (γ : ℝ) (x : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (u : ℝ), ENNReal.ofReal (Real.exp (γ * x s.toNNReal))

/-- `I_∞ = ∫_0^∞ e^{γ x(s)} ds`. -/
noncomputable def lifetime (γ : ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * x s.toNNReal))

/-- The Lamperti transform: `e^{x(τ(t))}` for `t < I_∞`, with
`τ(t) = inf {u ≥ 0 : ∫_0^u e^{γ x(s)} ds > t}`, and `0` for `t ≥ I_∞`. -/
noncomputable def lamperti (γ : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  open Classical in
  if (t : ℝ≥0∞) < lifetime γ x then Real.exp (x (sInf {u | (t : ℝ≥0∞) < clock γ x u})) else 0

/-! ## Convergence in law for the Skorokhod `J₁` topology on `D(ℝ₊, ℝ)` -/

/-- `J₁` convergence on `[0, ∞)`: there are increasing bijections `c n` of `[0, ∞)` with
`c n → id` uniformly and `f n ∘ c n → f` uniformly on every `[0, T]`. -/
def J1Tendsto (f : ℕ → ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ) : Prop :=
  ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
    ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T)

/-- `F` is continuous on `D(ℝ₊, ℝ) × E`, with `J₁` on the first factor. Below, `E` is `ℝ` or a
point, so this topology is metrizable and sequences suffice. -/
def J1Continuous {E : Type*} [TopologicalSpace E] (F : (ℝ≥0 → ℝ) × E → ℝ) : Prop :=
  ∀ (f : ℕ → ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ) (x : ℕ → E) (y : E), (∀ n, IsCadlag (f n)) → IsCadlag g →
    J1Tendsto f g → Tendsto x atTop (𝓝 y) → Tendsto (fun n => F (f n, x n)) atTop (𝓝 (F (g, y)))

/-- Joint convergence in law of random càdlàg paths `Y n`, for `J₁`, and random elements `S n`
of `E`: the coordinates are measurable up to null sets, the paths are almost surely càdlàg, and
`E[F(Y n, S n)] → E[F(Z, R)]` for every bounded continuous `F`. Asking `F` to be measurable
excludes nothing when `E` is `ℝ` or a point, the cases used below: the Borel sets of
`D(ℝ₊, ℝ) × E` are then generated by the evaluations and by the Borel sets of `E`, so `F` agrees on
càdlàg paths with a measurable function of all paths. -/
def TendstoInLawJoint {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {ι : Type*}
    (u : Filter ι) {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (Y : ∀ n, Ω n → ℝ≥0 → ℝ) (S : ∀ n, Ω n → E) {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') (Z : Ω' → ℝ≥0 → ℝ) (R : Ω' → E) : Prop :=
  (∀ n, (∀ t, AEMeasurable (fun ω => Y n ω t) (μ n)) ∧ AEMeasurable (S n) (μ n)) ∧
    ((∀ t, AEMeasurable (fun ω => Z ω t) ν) ∧ AEMeasurable R ν) ∧
    (∀ n, ∀ᵐ ω ∂μ n, IsCadlag (Y n ω)) ∧ (∀ᵐ ω ∂ν, IsCadlag (Z ω)) ∧
    ∀ F : (ℝ≥0 → ℝ) × E → ℝ, Measurable F → (∃ C, ∀ z, |F z| ≤ C) → J1Continuous F →
      Tendsto (fun n => ∫ ω, F (Y n ω, S n ω) ∂μ n) u (𝓝 (∫ ω, F (Z ω, R ω) ∂ν))

/-- Convergence in law of random paths in `D(ℝ₊, ℝ)` for the `J₁` topology. -/
def TendstoInLaw {ι : Type*} (u : Filter ι) {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → ℝ) {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') (Z : Ω' → ℝ≥0 → ℝ) : Prop :=
  TendstoInLawJoint u μ Y (fun _ _ => ()) ν Z fun _ => ()

section Main

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

variable (p a Pi b σ γ μ X ν ξ) in
/-- The common setting: a scale `a` of index `γ`, a Lévy measure `Π`, assumptions (A1) and (A2),
the chains `X n` started from `n`, and the Lévy process `ξ` with characteristics `(σ, b, Π)`. -/
structure Setting : Prop where
  scale : IsScale γ a
  levyMeasure : IsLevyMeasure Pi
  a1 : A1 p a Pi
  a2 : A2 p a Pi b σ
  prob : ∀ n, IsProbabilityMeasure (μ n)
  chain : ∀ n, IsChain p n (X n) (μ n)
  prob_limit : IsProbabilityMeasure ν
  levy : IsLevy σ b Pi ξ ν

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Theorem 1** (transient case). -/
def Theorem1 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → ¬ DriftsToBot ξ ν →
    TendstoInLaw atTop μ (fun n => rescaled a n (X n)) ν fun ω => lamperti γ fun t => ξ t ω

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Theorem 2**: the chain stopped on reaching `{1, …, K}`. -/
def Theorem2 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → A3 p a → DriftsToBot ξ ν → ∀ K, Accessible p K →
    TendstoInLaw atTop μ (fun n => rescaled a n (stoppedChain (X n) K)) ν
      fun ω => lamperti γ fun t => ξ t ω

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Theorem 3(i)**: joint convergence with the absorption time. The conclusion includes that both
times are almost surely finite, as the paper says elsewhere, so `toReal` loses nothing. -/
def Theorem3i : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → A3 p a → DriftsToBot ξ ν → ∀ K, Accessible p K →
    (∀ n, ∀ᵐ ω ∂μ n, returnTime (X n) K ω ≠ ⊤) ∧
    (∀ᵐ ω ∂ν, lifetime γ (fun t => ξ t ω) ≠ ⊤) ∧
    TendstoInLawJoint atTop μ (fun n => rescaled a n (stoppedChain (X n) K))
      (fun n ω => ((returnTime (X n) K ω : ℝ≥0∞).toReal / a n)) ν
      (fun ω => lamperti γ fun t => ξ t ω) (fun ω => (lifetime γ fun t => ξ t ω).toReal)

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Theorem 3(ii)**: convergence of the mean absorption time. -/
def Theorem3ii : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → A3 p a → DriftsToBot ξ ν → ∀ K, Accessible p K →
    ∀ β₀, A4 p a Pi b σ γ β₀ → (∀ n, K < n → HasMoment p n β₀) →
      Tendsto (fun n : ℕ+ => (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ∂μ n) / ENNReal.ofReal (a n))
        atTop (nhds (ENNReal.ofReal (1 / |laplaceExponent σ b Pi γ|)))

variable (p a Pi b σ γ μ X ν ξ) in
/-- **Theorem 4**: the chain that is not stopped. -/
def Theorem4 : Prop :=
  Setting p a Pi b σ γ μ X ν ξ → ∀ β₀, A5 p a Pi b σ γ β₀ →
    TendstoInLaw atTop μ (fun n => rescaled a n (X n)) ν fun ω => lamperti γ fun t => ξ t ω

end Main

/-! ## Bessel processes stopped at `0` -/

theorem pathFiltration_mono {T Ω β : Type*} [Preorder T] (mβ : MeasurableSpace β) (Y : T → Ω → β) :
    Monotone fun t => ⨆ s ≤ t, MeasurableSpace.comap (Y s) mβ :=
  fun _ _ h => biSup_mono fun _ hs => hs.trans h

theorem pathFiltration_le {T Ω β : Type*} [Preorder T] [mΩ : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] (Y : T → Ω → β) (hY : ∀ t, Measurable (Y t)) (t : T) :
    ⨆ s ≤ t, MeasurableSpace.comap (Y s) mβ ≤ mΩ :=
  iSup₂_le fun s _ => (hY s).comap_le

/-- The filtration generated by a family of measurable maps. -/
def pathFiltration {T Ω β : Type*} [Preorder T] [mΩ : MeasurableSpace Ω] [mβ : MeasurableSpace β]
    (Y : T → Ω → β) (hY : ∀ t, Measurable (Y t)) : Filtration T mΩ where
  seq t := ⨆ s ≤ t, MeasurableSpace.comap (Y s) mβ
  mono' := pathFiltration_mono mβ Y
  le' := pathFiltration_le Y hY

theorem measurable_coordinate (t : ℝ≥0) : Measurable fun w : C(ℝ≥0, ℝ) => w t :=
  (continuous_eval_const t).measurable

/-- `P` is the law of the Bessel process of index `ν` started from `x` and stopped at `0`: the law
of `t ↦ x · 𝓛(B_u + ν u)(t / x²)`, with `B` a Brownian motion and `𝓛` the Lamperti transform with
`γ = 2`. -/
def IsStoppedBessel (ν x : ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop :=
  ∃ (W : Measure C(ℝ≥0, ℝ)) (F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)),
    IsProbabilityMeasure W ∧ IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W ∧ Measurable F ∧
    P = W.map F ∧
    ∀ᵐ w ∂W, ∀ t : ℝ≥0,
      F w t = x * lamperti 2 (fun u => w u + ν * u) (t / (x ^ 2).toNNReal)

/-- The generator `f''(y)/2 + (2ν + 1)/(2y) f'(y)` of the Bessel process of index `ν` on
`(0, ∞)`, extended by `0`. -/
noncomputable def besselGenerator (ν : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then deriv (deriv f) y / 2 + (2 * ν + 1) / (2 * y) * deriv f y else 0

open scoped ContDiff in
/-- The martingale problem for the Bessel process of index `ν` started from `x` and stopped at
`0`: under `P` the path starts from `x`, is nonnegative, stays at `0` once there, and
`f(w_t) - f(w_0) - ∫_0^t L f(w_s) ds` is a martingale, for the filtration of the path, for every
smooth `f` with compact support in `(0, ∞)`. -/
structure SolvesBesselMartingaleProblem (ν x : ℝ) (P : Measure C(ℝ≥0, ℝ)) : Prop where
  prob : IsProbabilityMeasure P
  start : ∀ᵐ w ∂P, w 0 = x
  nonneg : ∀ᵐ w ∂P, ∀ t, 0 ≤ w t
  absorbed : ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0
  martingale : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioi 0 →
    Martingale (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) =>
        f (w t) - f (w 0) - ∫ s in (0 : ℝ)..t, besselGenerator ν f (w s.toNNReal))
      (pathFiltration (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) measurable_coordinate) P

/-- **Companion to Theorem 5**, not a statement of the paper: it justifies the definition
`IsStoppedBessel`. The stopped Bessel law exists, is unique, and is the only solution
of the martingale problem, for every real index and every starting point `x > 0`. -/
def BesselCharacterization : Prop :=
  ∀ ν x : ℝ, 0 < x → (∃! P, SolvesBesselMartingaleProblem ν x P) ∧
    ∀ P, IsStoppedBessel ν x P ↔ SolvesBesselMartingaleProblem ν x P

section Applications

variable {p : ℕ+ → PMF ℕ+}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+}

/-! ## Asymptotically zero drift -/

/-- Assumptions (43) and (44). Here `c` and `s > 0` are those of (44), and `P > 2` is the order `p`
of the moment in (43). -/
structure ZeroDrift (p : ℕ+ → PMF ℕ+) (c s P : ℝ) : Prop where
  variance_pos : 0 < s
  order : 2 < P
  moment : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ n : ℕ+,
    ∑' k : ℕ+, ENNReal.ofReal (|(k : ℝ) - n| ^ P) * p n k ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (P - 2 - δ))
  mean : Tendsto (fun n : ℕ+ => (n : ℝ) * ∑' k : ℕ+, ((k : ℝ) - n) * (p n k).toReal) atTop (𝓝 c)
  variance : Tendsto (fun n : ℕ+ => ∑' k : ℕ+, ((k : ℝ) - n) ^ 2 * (p n k).toReal) atTop
    (𝓝 (s ^ 2))

/-- `a_n = n²`. -/
def square (n : ℕ) : ℝ := (n : ℝ) ^ 2

variable (p μ X) in
/-- **Theorem 5**. With `r = -2c/s²` and `ν = -(1 + r)/2`, the limit is `s R`, with `R` the Bessel
process of index `ν` started from `1/s` and stopped at `0`. The three parts of the conclusion are
(i), (ii) and (iii).
* In (i) the limit never reaches `0` if `r ≤ -1`, and is absorbed there if `r > 1`.
* (ii) holds for every accessible `{1, …, K}`, and there is one; it includes that the absorption
  time is almost surely finite.
* In (iii) the orders satisfy `2q ≤ P`, which the paper does not ask: (43) bounds only the moments
  of order at most `P` of a jump, and the absorption time may have an infinite moment of order `q`
  otherwise. -/
def Theorem5 : Prop :=
  ∀ c s P : ℝ, ZeroDrift p c s P → (∀ n, IsProbabilityMeasure (μ n)) →
    (∀ n, IsChain p n (X n) (μ n)) →
    let r := -2 * c / s ^ 2
    let ν := -(1 + r) / 2
    ∃ B : Measure C(ℝ≥0, ℝ), IsStoppedBessel ν (1 / s) B ∧
      (r ≤ -1 ∨ 1 < r → TendstoInLaw atTop μ (fun n => rescaled square n (X n)) B
        fun w t => s * w t) ∧
      (-1 < r → (∃ K, Accessible p K) ∧ ∀ K, Accessible p K →
        TendstoInLaw atTop μ (fun n => rescaled square n (stoppedChain (X n) K)) B
          (fun w t => s * w t) ∧
        (∀ n, ∀ᵐ ω ∂μ n, returnTime (X n) K ω ≠ ⊤) ∧
        ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
          Tendsto (fun n : ℕ+ => ∫ ω, f ((returnTime (X n) K ω : ℝ≥0∞).toReal / n ^ 2) ∂μ n) atTop
            (𝓝 (∫ g, f (1 / (2 * s ^ 2 * g)) ∂gammaMeasure ((1 + r) / 2) 1))) ∧
      (1 < r → ∀ K, Accessible p K →
        (∀ q, 1 ≤ q → q < (1 + r) / 2 → 2 * q ≤ P →
          Tendsto (fun n : ℕ+ =>
              (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ q ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ (2 * q)))
            atTop (𝓝 (ENNReal.ofReal (1 / (2 * s ^ 2) ^ q *
              (Real.Gamma ((1 + r) / 2 - q) / Real.Gamma ((1 + r) / 2)))))) ∧
        Tendsto (fun n : ℕ+ =>
            (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (1 / (s ^ 2 * (r - 1))))))

/-! ## Fragmentation-coagulation -/

/-- `g_{n,k}`: the rate of the coagulations that take `n` particles to `k < n`. -/
noncomputable def coagulationRate (Lam : Measure ℝ) (n k : ℕ) : ℝ :=
  ∫ x, (n.choose (k - 1) : ℝ) * x ^ (n - k - 1) * (1 - x) ^ (k - 1) ∂Lam

/-- `p` gives the transitions of the jump chain of the number of particles. The measure `Lam`, the
paper's `Λ`, drives the coagulations, and each particle splits into `j + 1` at rate `m {j}`, where
`m` is the paper's `μ`. The paper divides by the mass of `m`, so `m ≠ 0`. One hypothesis is added:
`Lam` has no mass at `1`. Such a mass contributes coagulations of all the particles into one, at a
positive rate in the limit, and the process `ξ` does not see them. -/
structure FragmentationCoagulation (p : ℕ+ → PMF ℕ+) (Lam : Measure ℝ) (m : Measure ℕ+) :
    Prop where
  finite_coagulation : IsFiniteMeasure Lam
  support : Lam (Ioo 0 1)ᶜ = 0
  integrable_inv : Integrable (fun x => x⁻¹) Lam
  finite_fragmentation : IsFiniteMeasure m
  fragmentation_ne_zero : m ≠ 0
  integrable_size : Integrable (fun j : ℕ+ => (j : ℝ)) m
  up : ∀ n j : ℕ+, (p n (n + j)).toReal =
    n * m.real {j} / (∑ i ∈ Finset.Ico 1 (n : ℕ), coagulationRate Lam n i + n * m.real univ)
  down : ∀ n k : ℕ+, k < n → (p n k).toReal =
    coagulationRate Lam n k /
      (∑ i ∈ Finset.Ico 1 (n : ℕ), coagulationRate Lam n i + n * m.real univ)

variable (p μ X) in
/-- **Corollary 5.6**. The process `ξ` is the Lévy process with
`E[e^{q ξ(t)}] = exp(t/m(ℕ) (q ∫ j m(dj) + ∫ ((1-x)^q - 1) x⁻² Lam(dx)))`. An atom of `Lam` at
`1 - 1/e` is allowed: it gives a jump `-1` to `ξ`, which the paper's standing assumptions exclude.
The conclusion includes that the absorption times and the moments of the limit are finite. -/
def Corollary5_6 : Prop :=
  ∀ (Lam : Measure ℝ) (m : Measure ℕ+), FragmentationCoagulation p Lam m →
    (∀ n, IsProbabilityMeasure (μ n)) → (∀ n, IsChain p n (X n) (μ n)) →
    let mean := ∫ j : ℕ+, (j : ℝ) ∂m
    let Pi := (Lam.withDensity fun x => ENNReal.ofReal (x ^ 2)⁻¹).map fun x => Real.log (1 - x)
    let Pi' := (m univ)⁻¹ • Pi
    let b := (mean + ∫ y in Icc (-1) 0, y ∂Pi) / m.real univ
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
      (ξ : ℝ≥0 → Ω' → ℝ), IsLevy 0 b Pi' ξ ν →
      (¬ DriftsToBot ξ ν → TendstoInLaw atTop μ (fun n => rescaled (fun n => n) n (X n)) ν
        fun ω => lamperti 1 fun t => ξ t ω) ∧
      (DriftsToBot ξ ν → (∀ n, ∀ᵐ ω ∂μ n, returnTime (X n) 1 ω ≠ ⊤) ∧
        (∀ᵐ ω ∂ν, lifetime 1 (fun t => ξ t ω) ≠ ⊤) ∧
        TendstoInLawJoint atTop μ (fun n => rescaled (fun n => n) n (stoppedChain (X n) 1))
          (fun n ω => (returnTime (X n) 1 ω : ℝ≥0∞).toReal / n) ν
          (fun ω => lamperti 1 fun t => ξ t ω) fun ω => (lifetime 1 fun t => ξ t ω).toReal) ∧
      (mean < ∫ x, x⁻¹ ∂Lam → ∀ β, 1 < β → Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m →
        DriftsToBot ξ ν ∧
        TendstoInLaw atTop μ (fun n => rescaled (fun n => n) n (X n)) ν
          (fun ω => lamperti 1 fun t => ξ t ω) ∧
        ∀ q, 1 ≤ q → q < β → mean < ∫ x, (1 - (1 - x) ^ q) / q * (x ^ 2)⁻¹ ∂Lam →
          ∫⁻ ω, lifetime 1 (fun t => ξ t ω) ^ q ∂ν < ⊤ ∧
          Tendsto (fun n : ℕ+ => ∫⁻ ω, ((returnTime (X n) 1 ω : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q ∂μ n) atTop
            (𝓝 (∫⁻ ω, lifetime 1 (fun t => ξ t ω) ^ q ∂ν)))

end Applications

end SelfSimilarMarkovChains
