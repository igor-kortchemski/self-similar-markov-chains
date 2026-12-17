/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import SelfSimilarMarkovChains.Applications.ZeroDriftLimit
public import SelfSimilarMarkovChains.Convergence.CompactTransfer
public import SelfSimilarMarkovChains.Estimates.Unstopping
public import SelfSimilarMarkovChains.Proofs.Remark4_10
public import SelfSimilarMarkovChains.Proofs.Theorem3_i

/-!
# Helpers for the proof of Theorem 4

Assumption (A5) gives (A3), drift to `-∞` and an accessible set `{1, …, K}`. The chain stopped on
reaching this set converges on compact intervals by the proof of Theorem 3(i). The chain that is not
stopped has the same limit as soon as the two rescaled paths are uniformly close in probability on
compact intervals. This last estimate, `UnstoppedError`, is a hypothesis of the first statements
below. It holds under (A5), by `unstoppedErrorOfA5`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace SelfSimilarMarkovChains.Theorem4

/-- The rescaled chain and the rescaled chain stopped on reaching `{1, …, K}` are uniformly close in
probability on every compact interval, for every `K`. -/
@[expose] def UnstoppedError (a : ℕ → ℝ) {Ω : ℕ+ → Type}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → ℕ+) : Prop :=
  ∀ (K : ℕ+) (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n : ℕ+ => μ n {ω | ∃ t ≤ T,
    ε < |rescaled a n (X n) ω t - rescaled a n (stoppedChain (X n) K) ω t|}) atTop (𝓝 0)

/-- The estimate `UnstoppedError` holds for all chains that satisfy `Setting` and (A5). -/
@[expose] def UnstoppedErrorOfA5 : Prop :=
  ∀ {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ} {β₀ : ℝ},
    Setting p a Pi b σ γ μ X ν ξ → A5 p a Pi b σ γ β₀ → UnstoppedError a μ X

private theorem map_fst_eq {W A B : Type*} [MeasurableSpace W] [MeasurableSpace A]
    [MeasurableSpace B] (q : ProbabilityMeasure W) {f : W → A} {g : W → B}
    (hf : Measurable f) (hg : Measurable g) :
    ProbabilityMeasure.map (ProbabilityMeasure.map q fun ω => (f ω, g ω)) Prod.fst =
      ProbabilityMeasure.map q f :=
  Subtype.ext (Measure.map_map measurable_fst (hf.prodMk hg))

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Assumption (A4) contains (A3). -/
theorem a3_of_a4 (hset : Setting p a Pi b σ γ μ X ν ξ) {β₀ : ℝ} (hA4 : A4 p a Pi b σ γ β₀) :
    A3 p a :=
  ⟨β₀, hset.scale.index_pos.trans hA4.index_lt, hA4.tail⟩

/-- Under (A3) and drift to `-∞`, some set `{1, …, K}` is accessible. -/
theorem exists_accessible_of_a3 (hset : Setting p a Pi b σ γ μ X ν ξ) (hA3 : A3 p a)
    (hdrift : DriftsToBot ξ ν) : ∃ K, Accessible p K := by
  obtain ⟨β, hβ, htail⟩ := hA3
  have hexp := lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1 htail hβ
  have hexp' : ∫⁻ x in Ici 1, ENNReal.ofReal (Real.exp (β / 2 * x)) ∂Pi < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun x hx => ?_) hexp
    have hx' : (1 : ℝ) ≤ x := hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  obtain ⟨r, hr, hrβ, hneg⟩ := (Lemma4_5.lemma4_5_proof hset.levyMeasure hset.prob_limit
    hset.levy hdrift (β / 2) (half_pos hβ) hexp').1
  have hlim := tendsto_powerDrift hset.scale hset.levyMeasure hset.a1 hset.a2 htail hr
    (hrβ.trans_lt (half_lt_self hβ))
  exact ZeroDriftLimit.exists_accessible_of_eventually_powerDrift_neg hset.scale hr
    (hlim.eventually (gt_mem_nhds hneg))

/-- Under the hypotheses of Theorem 3(i), joint convergence on compact intervals, at the original
scale, of the return time and of any process whose rescaled paths are uniformly close in
probability to those of the stopped chain. -/
theorem tendsto_compact_joint_of_error (hset : Setting p a Pi b σ γ μ X ν ξ) (hA3 : A3 p a)
    (hdrift : DriftsToBot ξ ν) {K : ℕ+} (hacc : Accessible p K) {X' : ∀ n, ℕ → Ω n → ℕ+}
    (hX' : ∀ n k, Measurable (X' n k))
    (herr : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n : ℕ+ => μ n {ω | ∃ t ≤ T,
      ε < |rescaled a n (X' n) ω t - rescaled a n (stoppedChain (X n) K) ω t|}) atTop (𝓝 0)) :
    have := hset.prob
    have := hset.prob_limit
    ∃ (H : ℕ → ℝ≥0) (Z : Ω' → DLoc), (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
      (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
      ∀ k, Tendsto
        (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
          (fun ω => (DLoc.restrict (H k) (rescaledPath a n (X' n) ω),
            (returnTime (X n) K ω : ℝ≥0∞).toReal / a n)))
        atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => (DLoc.restrict (H k) (Z ω), (lifetime γ fun t => ξ t ω).toReal)))) := by
  intro _ _
  obtain ⟨v, hv, -, -, H, Z, -, hH, hZ, hZξ, hconv⟩ :=
    Theorem3_i.tendsto_compact_stopped_of_a3 hset hA3 hdrift hacc
  obtain ⟨H', hH'pos, hH', hcont⟩ := exists_continuity_horizons (ν := ν) hZ
  refine ⟨H', Z, hH'pos, hH', hZ, hZξ, fun k => ?_⟩
  have ha₀ (n : ℕ+) : 0 < a n := hset.scale.pos n n.pos
  have hv₀ (n : ℕ+) : 0 < v n := hv.2.1 n n.pos
  have hva : Tendsto (fun n : ℕ+ => v n / a n) atTop (𝓝 1) :=
    PNat.tendsto_comp_val_iff.mpr hv.2.2.2
  have hav : Tendsto (fun n : ℕ+ => (a n / v n).toNNReal) atTop (𝓝 1) := by
    have h := hva.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h
    simpa only [Function.comp_def, Real.toNNReal_one] using
      (continuous_real_toNNReal.tendsto 1).comp h
  have hpath (n : ℕ+) (ω : Ω n) (t : ℝ≥0) :
      (rescaledPath v n (stoppedChain (X n) K) ω).1 ((a n / v n).toNNReal * t) =
        rescaled a n (stoppedChain (X n) K) ω t := by
    change (stoppedChain (X n) K ⌊v n * (((a n / v n).toNNReal * t : ℝ≥0) : ℝ)⌋₊ ω : ℝ) / n =
      (stoppedChain (X n) K ⌊a n * (t : ℝ)⌋₊ ω : ℝ) / n
    have hmul : v n * (((a n / v n).toNNReal * t : ℝ≥0) : ℝ) = a n * t := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_pos (ha₀ n) (hv₀ n)).le]
      field_simp [(hv₀ n).ne']
    rw [hmul]
  have hR : Measurable fun ω => (lifetime γ fun t => ξ t ω).toReal :=
    (measurable_lifetime hset.levy.cadlag hset.levy.measurable γ).ennreal_toReal
  refine tendsto_restrict_of_restrict_perturb
    (fun n => rescaledPath v n (stoppedChain (X n) K))
    (fun n ω => (returnTime (X n) K ω : ℝ≥0∞).toReal / v n) Z
    (fun ω => (lifetime γ fun t => ξ t ω).toReal) (fun n => rescaledPath a n (X' n))
    (fun n ω => (returnTime (X n) K ω : ℝ≥0∞).toReal / a n)
    (fun n => (a n / v n).toNNReal) (fun n x => v n / a n * x)
    (fun n => measurable_rescaledPath (measurable_stoppedChain (hset.chain n).measurable K) v n)
    (fun n => measurable_returnTime_div (hset.chain n).measurable K _) hZ hR
    (fun n => measurable_rescaledPath (hX' n) a n)
    (fun n => measurable_returnTime_div (hset.chain n).measurable K _)
    (fun n => Real.toNNReal_pos.mpr (div_pos (ha₀ n) (hv₀ n))) hav (fun x => ?_)
    (fun T ε hε => ?_) (fun {ε} hε => ?_) H hH hconv (hH'pos k) (hcont k)
  · simpa only [Function.comp_def, one_mul] using
      (hva.comp tendsto_fst).mul (tendsto_snd (f := (atTop : Filter ℕ+)) (g := 𝓝 x))
  · simp only [hpath]
    exact herr T ε hε
  · have hempty (n : ℕ+) : {ω | ε < dist ((returnTime (X n) K ω : ℝ≥0∞).toReal / a n)
        (v n / a n * ((returnTime (X n) K ω : ℝ≥0∞).toReal / v n))} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      have heq : (returnTime (X n) K ω : ℝ≥0∞).toReal / a n =
          v n / a n * ((returnTime (X n) K ω : ℝ≥0∞).toReal / v n) := by
        field_simp [(hv₀ n).ne', (ha₀ n).ne']
      rw [mem_ofPred_eq, ← heq, dist_self] at hω
      exact lt_asymm hε hω
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds

/-- Under the hypotheses of Theorem 3(i), joint convergence on compact intervals of the stopped
chain and of its return time, at the original scale. -/
theorem tendsto_compact_stopped_scale (hset : Setting p a Pi b σ γ μ X ν ξ) (hA3 : A3 p a)
    (hdrift : DriftsToBot ξ ν) {K : ℕ+} (hacc : Accessible p K) :
    have := hset.prob
    have := hset.prob_limit
    ∃ (H : ℕ → ℝ≥0) (Z : Ω' → DLoc), (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
      (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
      ∀ k, Tendsto
        (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
          (fun ω => (DLoc.restrict (H k) (rescaledPath a n (stoppedChain (X n) K) ω),
            (returnTime (X n) K ω : ℝ≥0∞).toReal / a n)))
        atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => (DLoc.restrict (H k) (Z ω), (lifetime γ fun t => ξ t ω).toReal)))) := by
  refine tendsto_compact_joint_of_error hset hA3 hdrift hacc
    (fun n => measurable_stoppedChain (hset.chain n).measurable K) fun T ε hε => ?_
  simp [not_lt_of_ge hε.le]

/-- Under (A5) and the estimate `UnstoppedError`, the rescaled chain that is not stopped converges
on compact intervals. The limit path `Z` is a measurable version of the Lamperti transform. -/
theorem tendsto_compact_of_a5 (hset : Setting p a Pi b σ γ μ X ν ξ) {β₀ : ℝ}
    (hA5 : A5 p a Pi b σ γ β₀) (hun : UnstoppedError a μ X) :
    have := hset.prob
    have := hset.prob_limit
    ∃ (H : ℕ → ℝ≥0) (Z : Ω' → DLoc), (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
      (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
      ∀ k, Tendsto
        (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
          (fun ω => DLoc.restrict (H k) (rescaledPath a n (X n) ω)))
        atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => DLoc.restrict (H k) (Z ω)))) := by
  intro _ _
  have hA3 := a3_of_a4 hset hA5.toA4
  have hdrift := Remark4_10.driftsToBot_of_A4 hset hA5.toA4
  obtain ⟨K, hK⟩ := exists_accessible_of_a3 hset hA3 hdrift
  obtain ⟨H, Z, hHpos, hH, hZ, hZξ, hconv⟩ := tendsto_compact_joint_of_error hset hA3 hdrift hK
    (fun n => (hset.chain n).measurable) (hun K)
  refine ⟨H, Z, hHpos, hH, hZ, hZξ, fun k => ?_⟩
  have hR : Measurable fun ω => (lifetime γ fun t => ξ t ω).toReal :=
    (measurable_lifetime hset.levy.cadlag hset.levy.measurable γ).ennreal_toReal
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hconv k)
    (continuous_fst : Continuous (Prod.fst : D (H k : ℝ) ℝ × ℝ → D (H k : ℝ) ℝ))
  have hlimit := map_fst_eq (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
    ((DLoc.measurable_restrict (H k)).comp hZ) hR
  exact hlimit ▸ h.congr fun n => map_fst_eq (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
    ((DLoc.measurable_restrict (H k)).comp
      (measurable_rescaledPath (hset.chain n).measurable a n))
    (measurable_returnTime_div (hset.chain n).measurable K (a n))

/-- Theorem 4, from the estimate `UnstoppedError` under `Setting` and (A5). -/
theorem theorem4_of
    (hun : ∀ {β₀ : ℝ}, Setting p a Pi b σ γ μ X ν ξ → A5 p a Pi b σ γ β₀ →
      UnstoppedError a μ X) :
    SelfSimilarMarkovChains.Theorem4 p a Pi b σ γ μ X ν ξ := by
  intro hset β₀ hA5
  have := hset.prob
  have := hset.prob_limit
  obtain ⟨H, Z, -, hH, hZ, hZξ, hconv⟩ := tendsto_compact_of_a5 hset hA5 (hun hset hA5)
  have h := tendstoInLaw_of_restrict (fun n => rescaledPath a n (X n)) Z
    (fun n => measurable_rescaledPath (hset.chain n).measurable a n) hZ H hH hconv
  exact (tendstoInLawJoint_congr_ae (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    hZξ EventuallyEq.rfl).mp h

/-- The estimate `UnstoppedError` holds under (A5). -/
theorem unstoppedErrorOfA5 : UnstoppedErrorOfA5 :=
  fun hset hA5 K T _ hε => tendsto_measure_unstopped_error hset hA5 K T hε

/-- Theorem 4: convergence of the chain that is not stopped. -/
theorem theorem4_proof : SelfSimilarMarkovChains.Theorem4 p a Pi b σ γ μ X ν ξ :=
  theorem4_of unstoppedErrorOfA5

end SelfSimilarMarkovChains.Theorem4
