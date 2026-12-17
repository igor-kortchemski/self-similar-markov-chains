/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import SelfSimilarMarkovChains.Bridges.AssemblyStopped
public import SelfSimilarMarkovChains.Convergence.Perturbation
public import SelfSimilarMarkovChains.Estimates.Lifetime
public import SelfSimilarMarkovChains.Estimates.SmallFoster
public import SelfSimilarMarkovChains.Proofs.Lemma4_1
public import SelfSimilarMarkovChains.Proofs.PowerDrift

/-!
# Helpers for the proof of Theorem 3(i)

Under (A3) and drift to `-∞`, some small exponent has a negative Laplace exponent. The power drift
of that exponent is then bounded away from `0` above some state, which gives a Foster drift on a
monotone scale `v` equivalent to `a`. The stopped chain and its return time converge jointly on
compact horizons at the scale `v`; since `v_n / a_n → 1`, the convergence holds at the scale `a`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Analysis.RegularVariation BGW.Skorokhod
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains.Theorem3_i

/-! ## Change of scale -/

/-- Joint convergence in law is unchanged when the limit is replaced almost surely. -/
theorem tendstoInLawJoint_congr_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {ι : Type*} {u : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {S : ∀ n, Ω n → E} {Z Z' : Ω' → ℝ≥0 → ℝ} {R R' : Ω' → E}
    (h : TendstoInLawJoint u μ Y S ν Z R) (hZ : Z =ᵐ[ν] Z') (hR : R =ᵐ[ν] R') :
    TendstoInLawJoint u μ Y S ν Z' R' := by
  obtain ⟨hmY, hmZ, hcY, hcZ, hlim⟩ := h
  refine ⟨hmY, ⟨fun t => (hmZ.1 t).congr ?_, hmZ.2.congr hR⟩, hcY, ?_, fun F hF hb hc => ?_⟩
  · filter_upwards [hZ] with ω hω
    rw [hω]
  · filter_upwards [hcZ, hZ] with ω hω hω'
    rwa [← hω']
  · have heq : ∫ ω, F (Z ω, R ω) ∂ν = ∫ ω, F (Z' ω, R' ω) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hZ, hR] with ω hω hω'
      rw [hω, hω']
    rw [← heq]
    exact hlim F hF hb hc

/-- Compact joint convergence at a scale `v` equivalent to `a`, of rescaled integer-valued
processes and of normalized random times, gives joint convergence in law at the scale `a`. -/
theorem tendstoInLawJoint_rescaled_of_restrict {a v : ℕ → ℝ} {γ : ℝ} (ha : IsScale γ a)
    (hv : EquivalentMonotoneScale a v)
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℕ → Ω n → ℕ+} (hX : ∀ n k, Measurable (X n k))
    {T : ∀ n, Ω n → ℝ} (hT : ∀ n, Measurable (T n))
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Z : Ω' → DLoc} (hZ : Measurable Z) {R : Ω' → ℝ} (hR : Measurable R)
    {H : ℕ → ℝ≥0} (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict (H k) (rescaledPath v n (X n) ω), T n ω / v n)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω))))) :
    TendstoInLawJoint atTop μ (fun n => rescaled a n (X n)) (fun n ω => T n ω / a n) ν
      (fun ω => (Z ω).1) R := by
  have ha₀ (n : ℕ+) : 0 < a n := ha.pos n n.pos
  have hv₀ (n : ℕ+) : 0 < v n := hv.2.1 n n.pos
  have hva : Tendsto (fun n : ℕ+ => v n / a n) atTop (𝓝 1) :=
    PNat.tendsto_comp_val_iff.mpr hv.2.2.2
  have hav : Tendsto (fun n : ℕ+ => (a n / v n).toNNReal) atTop (𝓝 1) := by
    have h := hva.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h
    simpa only [Function.comp_def, Real.toNNReal_one] using
      (continuous_real_toNNReal.tendsto 1).comp h
  have hpath (n : ℕ+) (ω : Ω n) (t : ℝ≥0) : (rescaledPath a n (X n) ω).1 t =
      (rescaledPath v n (X n) ω).1 ((a n / v n).toNNReal * t) := by
    change (X n ⌊a n * (t : ℝ)⌋₊ ω : ℝ) / n =
      (X n ⌊v n * (((a n / v n).toNNReal * t : ℝ≥0) : ℝ)⌋₊ ω : ℝ) / n
    have hmul : v n * (((a n / v n).toNNReal * t : ℝ≥0) : ℝ) = a n * t := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_pos (ha₀ n) (hv₀ n)).le]
      field_simp [(hv₀ n).ne']
    rw [hmul]
  have hscalar (n : ℕ+) (ω : Ω n) : T n ω / a n = v n / a n * (T n ω / v n) := by
    field_simp [(hv₀ n).ne', (ha₀ n).ne']
  refine tendstoInLawJoint_of_restrict_perturb (fun n => rescaledPath v n (X n))
    (fun n ω => T n ω / v n) Z R (fun n => rescaledPath a n (X n)) (fun n ω => T n ω / a n)
    (fun n => (a n / v n).toNNReal) (fun n x => v n / a n * x)
    (fun n => measurable_rescaledPath (hX n) v n) (fun n => (hT n).div_const _) hZ hR
    (fun n => measurable_rescaledPath (hX n) a n) (fun n => (hT n).div_const _)
    (fun n => Real.toNNReal_pos.mpr (div_pos (ha₀ n) (hv₀ n))) hav (fun x => ?_)
    (fun S ε hε => ?_) (fun {ε} hε => ?_) H hH hconv
  · simpa only [Function.comp_def, one_mul] using
      (hva.comp tendsto_fst).mul (tendsto_snd (f := (atTop : Filter ℕ+)) (g := 𝓝 x))
  · have hempty (n : ℕ+) : {ω | ∃ t ≤ S, ε < |(rescaledPath a n (X n) ω).1 t -
        (rescaledPath v n (X n) ω).1 ((a n / v n).toNNReal * t)|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω => ?_
      rintro ⟨t, -, ht⟩
      rw [hpath, sub_self, abs_zero] at ht
      exact lt_asymm hε ht
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  · have hempty (n : ℕ+) :
        {ω | ε < dist (T n ω / a n) (v n / a n * (T n ω / v n))} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      rw [mem_ofPred_eq, ← hscalar, dist_self] at hω
      exact lt_asymm hε hω
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds

/-! ## Compact convergence under (A3) -/

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Under (A3) and drift to `-∞`, the lifetime of the limit is almost surely finite. -/
theorem lifetime_ne_top_of_a3 (hset : Setting p a Pi b σ γ μ X ν ξ) (hA3 : A3 p a)
    (hdrift : DriftsToBot ξ ν) : ∀ᵐ ω ∂ν, lifetime γ (fun t => ξ t ω) ≠ ⊤ := by
  have := hset.prob_limit
  obtain ⟨β, hβ, htail⟩ := hA3
  exact hset.levy.lifetime_ne_top_of_driftsToBot hset.levyMeasure hβ
    (lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1 htail hβ) hdrift
    hset.scale.index_pos

/-- Under (A3) and drift to `-∞`, a monotone scale equivalent to `a` satisfies a Foster drift of
exponent in `(0, 1)` above a cutoff at least `K`. -/
theorem exists_foster_scale_of_a3 (hset : Setting p a Pi b σ γ μ X ν ξ) (hA3 : A3 p a)
    (hdrift : DriftsToBot ξ ν) (K : ℕ+) :
    ∃ v : ℕ → ℝ, EquivalentMonotoneScale a v ∧ RegularlyVaryingSeq γ v ∧
      ∃ M : ℕ, (K : ℕ) ≤ M ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ FosterDrift (chainKernel p) v M q := by
  obtain ⟨β, hβ, htail⟩ := hA3
  have hexp := lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1 htail hβ
  have hexp' : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β / 2 * x)) ∂Pi < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun x hx => ?_) hexp
    have hx' : (1 : ℝ) ≤ x := hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  obtain ⟨r, hr, hrβ, hneg⟩ := (Lemma4_5.lemma4_5_proof hset.levyMeasure hset.prob_limit
    hset.levy hdrift (β / 2) (half_pos hβ) hexp').1
  have hrβ' : r < β := hrβ.trans_lt (half_lt_self hβ)
  have hlim := tendsto_powerDrift hset.scale hset.levyMeasure hset.a1 hset.a2 htail hr hrβ'
  have hhalf : laplaceExponent σ b Pi r < laplaceExponent σ b Pi r / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop K).and
    ((hlim.eventually (gt_mem_nhds hhalf)).and (eventually_hasMoment hset.scale htail hβ)))
  have hN' (n : ℕ+) (hn : (N : ℕ) < n) := (hN n (le_of_lt (show N < n from hn))).2
  obtain ⟨v, hv, hrv, M, hNM, q, hq₀, hq₁, hfoster⟩ := exists_small_foster_scale hset.scale hr
    (c := -(laplaceExponent σ b Pi r / 2)) (N := N) (by linarith)
    (fun n hn => hasMoment_mono (hN' n hn).2 hrβ'.le hr.le)
    (fun n hn => by
      rw [neg_neg]
      exact (hN' n hn).1.le)
  have hKN : (K : ℕ) ≤ N := (hN N le_rfl).1
  exact ⟨v, hv, hrv, M, hKN.trans hNM, q, hq₀, hq₁, hfoster⟩

/-- Under the hypotheses of Theorem 3(i), joint convergence on compact horizons of the stopped
chain and of its normalized return time, at a monotone scale `v` equivalent to `a` with a Foster
drift of exponent in `(0, 1)` above a cutoff `M ≥ K`. The limit path `Z` is a measurable càdlàg
version of the Lamperti transform. -/
theorem tendsto_compact_stopped_of_a3 (hset : Setting p a Pi b σ γ μ X ν ξ) (hA3 : A3 p a)
    (hdrift : DriftsToBot ξ ν) {K : ℕ+} (hacc : Accessible p K) :
    have := hset.prob
    have := hset.prob_limit
    ∃ v : ℕ → ℝ, EquivalentMonotoneScale a v ∧ RegularlyVaryingSeq γ v ∧
      (∃ M : ℕ, (K : ℕ) ≤ M ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ FosterDrift (chainKernel p) v M q) ∧
      ∃ (H : ℕ → ℝ≥0) (Z : Ω' → DLoc), (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
        (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
        ∀ k, Tendsto
          (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
            (fun ω => (DLoc.restrict (H k) (rescaledPath v n (stoppedChain (X n) K) ω),
              (returnTime (X n) K ω : ℝ≥0∞).toReal / v n)))
          atTop
          (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
            (fun ω => (DLoc.restrict (H k) (Z ω), (lifetime γ fun t => ξ t ω).toReal)))) := by
  intro _ _
  obtain ⟨v, hv, hrv, M, hKM, q, hq₀, hq₁, hfoster⟩ :=
    exists_foster_scale_of_a3 hset hA3 hdrift K
  exact ⟨v, hv, hrv, ⟨M, hKM, q, hq₀, hq₁, hfoster⟩,
    tendsto_compact_stopped hset.scale hset.levyMeasure hset.a1 hset.a2 hv hrv hKM hq₀ hq₁
      hfoster hacc hset.chain hset.levy hdrift (lifetime_ne_top_of_a3 hset hA3 hdrift)⟩

/-- Theorem 3(i): joint convergence of the stopped chain and of its absorption time. -/
theorem theorem3_i_proof : Theorem3i p a Pi b σ γ μ X ν ξ := by
  intro hset hA3 hdrift K hacc
  have := hset.prob
  have := hset.prob_limit
  refine ⟨?_, lifetime_ne_top_of_a3 hset hA3 hdrift, ?_⟩
  · obtain ⟨β, hβ, htail⟩ := hA3
    exact (Lemma4_1.lemma4_1_proof hset hdrift β hβ htail K hacc).2.2
  obtain ⟨v, hv, -, -, H, Z, -, hH, hZ, hZξ, hconv⟩ :=
    tendsto_compact_stopped_of_a3 hset hA3 hdrift hacc
  have hR : Measurable fun ω => (lifetime γ fun t => ξ t ω).toReal :=
    (measurable_lifetime hset.levy.cadlag hset.levy.measurable γ).ennreal_toReal
  have hT (n : ℕ+) : Measurable fun ω => (returnTime (X n) K ω : ℝ≥0∞).toReal := by
    simpa only [div_one] using measurable_returnTime_div (hset.chain n).measurable K 1
  exact tendstoInLawJoint_congr_limit (tendstoInLawJoint_rescaled_of_restrict hset.scale hv
    (fun n k => measurable_stoppedChain (hset.chain n).measurable K k) hT hZ hR hH hconv)
    hZξ EventuallyEq.rfl

end SelfSimilarMarkovChains.Theorem3_i
