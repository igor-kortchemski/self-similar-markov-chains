/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.ChainLaw
public import SelfSimilarMarkovChains.Estimates.Lifetime
public import SelfSimilarMarkovChains.Estimates.SmallFoster
public import BGW.Analysis.RegularVariation.Consequences

/-!
# Power estimates for excursions after a low-state visit
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open BGW.Analysis.RegularVariation
open BGW.Skorokhod Preorder
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

private theorem exists_high_powerDrift_neg {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ γ β₀ q : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) (hA5 : A5 p a Pi b σ γ β₀)
    (hγq : γ < q) (hqβ : q < β₀) :
    ∃ M : ℕ, ∀ n : ℕ+, M < n → powerDrift p a n q < 0 := by
  let data := generatorData p (cleanScale a) Pi b σ
  have hdata : data.Valid := valid_generatorData hset.scale hset.levyMeasure
  have hA4 : HasUpwardTailBoundAndNegativeLaplaceExponentAboveIndex data β₀ γ :=
    hA5.toA4.bgw hset.scale hset.levyMeasure hset.a1
  have hmom : PowerMomentsAboveCutoff data 0 β₀ := by
    intro n hn
    exact hA5.positiveStateMoments n (Nat.succ_le_of_lt hn)
  have hrv : RegularlyVaryingSeq γ data.a := hset.scale.cleanScale.regularlyVaryingSeq
  have hpos : ∀ n, 1 ≤ n → 0 < data.a n := hset.scale.cleanScale.pos
  obtain ⟨M, -, c, hc, hdrift⟩ :=
    compoundWholeLineDrift_eventually_le_neg_of_interior data hdata hset.a1.generatorData
      hset.a2.generatorData 0 hA4 hmom hrv hpos q hγq hqβ
  refine ⟨M, fun n hn => ?_⟩
  have hn' : M < (n : ℕ) := by exact_mod_cast hn
  have h := (hdrift (n : ℕ) hn').trans_lt (show -c < 0 by linarith)
  rw [powerDrift_eq_compoundWholeLineDrift (p := p) (a := a) (Pi := Pi)
    (b := b) (σ := σ) (β := q) n]
  exact h

/-- A5 gives decay of the limiting Lévy process. -/
theorem A5.driftsToBot {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ β₀ : ℝ} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}
    {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) (hA5 : A5 p a Pi b σ γ β₀) :
    DriftsToBot ξ ν := by
  let _ : IsProbabilityMeasure ν := hset.prob_limit
  have hβ₀ : 0 < β₀ := hset.scale.index_pos.trans hA5.index_lt
  have htail := lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1 hA5.tail hβ₀
  exact hset.levy.driftsToBot_of_laplaceExponent_neg hset.levyMeasure hβ₀ htail
    hA5.laplace_neg

/-- A5 implies the upward-tail hypothesis A3. -/
theorem A5.a3 {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ β₀ : ℝ} (ha : IsScale γ a) (hA5 : A5 p a Pi b σ γ β₀) : A3 p a := by
  exact ⟨β₀, ha.index_pos.trans hA5.index_lt, hA5.tail⟩

private theorem exists_lower_step {p : ℕ+ → PMF ℕ+} {n : ℕ+} {q : ℝ}
    (hq : 0 < q) (hmoment : HasMoment p n q)
    (hdrift : ∫ k : ℕ+, (k : ℝ) ^ q ∂(p n).toMeasure < (n : ℝ) ^ q) :
    ∃ k : ℕ+, k < n ∧ p n k ≠ 0 := by
  classical
  by_contra! h
  have hnull : (p n).toMeasure (Set.Iio n) = 0 := by
    rw [← Set.biUnion_of_singleton (Set.Iio n)]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun k hk => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), h k hk]
  have hae : ∀ᵐ k : ℕ+ ∂(p n).toMeasure, (n : ℝ) ^ q ≤ (k : ℝ) ^ q := by
    rw [ae_iff]
    apply measure_mono_null _ hnull
    intro k hk
    change ¬(n : ℝ) ^ q ≤ (k : ℝ) ^ q at hk
    have hkn : (k : ℝ) < (n : ℝ) := by
      by_contra! hnk
      exact hk (Real.rpow_le_rpow (by positivity) hnk hq.le)
    exact_mod_cast hkn
  have hle : (n : ℝ) ^ q ≤ ∫ k : ℕ+, (k : ℝ) ^ q ∂(p n).toMeasure := by
    calc
      (n : ℝ) ^ q = ∫ _k : ℕ+, (n : ℝ) ^ q ∂(p n).toMeasure := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _)
        (ChainBasic.hasMoment_iff_integrable.mp hmoment) hae
  exact (not_le_of_gt hdrift) hle

private theorem integral_chainKernel_eq {p : ℕ+ → PMF ℕ+} (n : ℕ+) (q : ℝ) :
    (∫ k : ℕ, (k : ℝ) ^ q ∂chainKernel p n) =
      ∫ k : ℕ+, (k : ℝ) ^ q ∂(p n).toMeasure := by
  rw [chainKernel_apply]
  exact integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

private theorem accessible_of_high_powerDrift {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {q : ℝ}
    (hq : 0 < q) {M : ℕ+}
    (hmoment : ∀ n, HasMoment p n q)
    (hdrift : ∀ n : ℕ+, M < n → powerDrift p a n q < 0)
    (ha : ∀ n : ℕ+, 0 < a n) {K : ℕ+} (hMK : M ≤ K) : Accessible p K := by
  classical
  suffices H : ∀ m : ℕ, ∀ hm : 0 < m,
      ∃ (k : ℕ) (x : ℕ → ℕ+), x 0 = ⟨m, hm⟩ ∧ x k ≤ K ∧
        ∀ i < k, p (x i) (x (i + 1)) ≠ 0 by
    intro n
    exact H n n.pos
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let n : ℕ+ := ⟨m, hm⟩
    by_cases hnK : n ≤ K
    · exact ⟨0, fun _ => n, rfl, hnK, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · have hMn : M < n := hMK.trans_lt (lt_of_not_ge hnK)
      have hrow : ∫ k : ℕ+, (k : ℝ) ^ q ∂(p n).toMeasure < (n : ℝ) ^ q := by
        have hp := hdrift n hMn
        rw [powerDrift_eq_row (a := a) (n := n) (β := q) (hmoment n)] at hp
        rw [integral_chainKernel_eq] at hp
        have hnq : 0 < (n : ℝ) ^ q := Real.rpow_pos_of_pos (by positivity) _
        have hfac : (∫ k : ℕ+, (k : ℝ) ^ q ∂(p n).toMeasure) / (n : ℝ) ^ q - 1 < 0 := by
          by_contra! hfac
          have hm := mul_nonneg (ha n).le hfac
          linarith
        exact (div_lt_one hnq).mp (by linarith)
      obtain ⟨j, hjn, hpj⟩ := exists_lower_step hq (hmoment n) hrow
      obtain ⟨k, x, hx0, hxk, hxp⟩ := ih (j : ℕ) hjn j.pos
      change x 0 = j at hx0
      refine ⟨k + 1, fun t => Nat.casesOn t n x, rfl, ?_, ?_⟩
      · simpa using hxk
      · intro l hl
        cases l with
        | zero => simpa [hx0] using hpj
        | succ l =>
          have hl' : l < k := by omega
          simpa using hxp l hl'

private theorem A5.exists_accessible_aux {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {Pi : Measure ℝ} {b σ γ β₀ : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) (hA5 : A5 p a Pi b σ γ β₀) :
    ∃ M : ℕ+, ∀ K : ℕ+, M ≤ K → Accessible p K := by
  let q := (γ + β₀) / 2
  have hγq : γ < q := by dsimp [q]; linarith [hA5.index_lt]
  have hqβ : q < β₀ := by dsimp [q]; linarith [hA5.index_lt]
  have hq : 0 < q := hset.scale.index_pos.trans hγq
  obtain ⟨M, hdrift⟩ := exists_high_powerDrift_neg hset hA5 hγq hqβ
  let M' : ℕ+ := ⟨max M 1, by omega⟩
  have hmoment : ∀ n, HasMoment p n q := fun n =>
    hasMoment_mono (hA5.moment n) hqβ.le hq.le
  have ha : ∀ n : ℕ+, 0 < a n := fun n => hset.scale.pos n n.pos
  refine ⟨M', fun K hK => accessible_of_high_powerDrift hq hmoment (fun n hn => ?_) ha hK⟩
  apply hdrift n
  have hn' : (M' : ℕ) < (n : ℕ) := by exact_mod_cast hn
  exact_mod_cast (lt_of_le_of_lt (le_max_left M 1) hn')

/-- A5 makes every sufficiently large low-state set accessible. -/
theorem A5.exists_accessible {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ β₀ : ℝ} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}
    {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) (hA5 : A5 p a Pi b σ γ β₀) :
    ∃ M : ℕ+, ∀ K : ℕ+, M ≤ K → Accessible p K :=
  A5.exists_accessible_aux hset hA5

/-- The one-step power drift is globally bounded by an additive constant. -/
theorem exists_global_power_drift {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ β₀ q : ℝ} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}
    {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) (hA5 : A5 p a Pi b σ γ β₀)
    (hγq : γ < q) (hqβ : q < β₀) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i, HasMoment p i q) ∧
      ∀ i : ℕ+, (∫ k : ℕ+, (k : ℝ) ^ q ∂(p i).toMeasure) ≤ (i : ℝ) ^ q + C := by
  have hq : 0 < q := hset.scale.index_pos.trans hγq
  obtain ⟨M, hdrift⟩ := exists_high_powerDrift_neg hset hA5 hγq hqβ
  have hmoment : ∀ i, HasMoment p i q := fun i =>
    hasMoment_mono (hA5.moment i) hqβ.le hq.le
  let D : ℕ → ℝ := fun j => if hj : 0 < j then
    (∫ k : ℕ+, (k : ℝ) ^ q ∂(p ⟨j, hj⟩).toMeasure) - (j : ℝ) ^ q else 0
  let C : ℝ := ∑ j ∈ Finset.Iic M, max 0 (D j)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨C, hC, hmoment, fun i => ?_⟩
  by_cases hi : M < (i : ℕ)
  · have hnneg : powerDrift p a i q ≤ 0 := (hdrift i (by exact_mod_cast hi)).le
    have hle := ChainBasic.integral_power_natKernel_le i (hset.scale.pos i i.pos)
      (hmoment i) hnneg
    rw [show ChainBasic.natKernel p = chainKernel p from natKernel_eq_chainKernel,
      integral_chainKernel_eq] at hle
    linarith
  · have hiM : (i : ℕ) ∈ Finset.Iic M := Finset.mem_Iic.mpr (le_of_not_gt hi)
    have hs : max 0 (D (i : ℕ)) ≤ C :=
      Finset.single_le_sum (fun j _ => le_max_left (0 : ℝ) (D j)) hiM
    have hD : D (i : ℕ) =
        (∫ k : ℕ+, (k : ℝ) ^ q ∂(p i).toMeasure) - (i : ℝ) ^ q := by
      simp only [D, i.pos, dite_true]
      rw [show (⟨(i : ℕ), i.pos⟩ : ℕ+) = i from Subtype.ext rfl]
    rw [hD] at hs
    have hd : (∫ k : ℕ+, (k : ℝ) ^ q ∂(p i).toMeasure) - (i : ℝ) ^ q ≤
        max 0 ((∫ k : ℕ+, (k : ℝ) ^ q ∂(p i).toMeasure) - (i : ℝ) ^ q) :=
      le_max_right _ _
    linarith

private theorem restrict_canonicalChain_unstopping {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (i k : ℕ) {A : Set (Π _ : Finset.Iic k, ℕ)} (hA : MeasurableSet A) :
    (canonicalChainMeasure P i).restrict (frestrictLe k ⁻¹' A) =
      Kernel.traj (X := fun _ : ℕ => ℕ) (ChainBasic.lastKernel P) k ∘ₘ
        (((canonicalChainMeasure P i).map (frestrictLe k)).restrict A) := by
  rw [ChainBasic.canonicalChainMeasure_eq_trajMeasure, Kernel.trajMeasure,
    Measure.map_dirac, Measure.dirac_bind (Kernel.measurable _)]
  rw [Kernel.traj_map_frestrictLe_apply]
  exact AbsorbedConvergenceAux.restrict_traj (Nat.zero_le k) (fun _ => i) hA

private theorem setLIntegral_chain_succ_le_add {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {q C : ℝ} {i k : ℕ} {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s) (hC : 0 ≤ C)
    (hint : ∀ j, Integrable (fun z : ℕ => (z : ℝ) ^ q) (P j))
    (hdrift : ∀ j, ∫ z, (z : ℝ) ^ q ∂(P j) ≤ (j : ℝ) ^ q + C) :
    (∫⁻ ω in s, ENNReal.ofReal ((ω (k + 1) : ℝ) ^ q) ∂canonicalChainMeasure P i) ≤
      (∫⁻ ω in s, ENNReal.ofReal ((ω k : ℝ) ^ q) ∂canonicalChainMeasure P i) +
        ENNReal.ofReal C * canonicalChainMeasure P i s := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  let last := fun x : Π _ : Finset.Iic k, ℕ => x ⟨k, by simp⟩
  let f (z : ℕ) := ENNReal.ofReal ((z : ℝ) ^ q)
  have hf : Measurable f := measurable_of_countable _
  let next (ω : ℕ → ℕ) := ω (k + 1)
  have hnext : Measurable next := measurable_pi_apply _
  have hlast : Measurable last := measurable_pi_apply
    (X := fun _ : Finset.Iic k => ℕ) _
  have hbound (x : Π _ : Finset.Iic k, ℕ) :
      (∫⁻ ω, (f ∘ next) ω ∂
        Kernel.traj (X := fun _ : ℕ => ℕ) (ChainBasic.lastKernel P) k x) ≤
        f (last x) + ENNReal.ofReal C := by
    rw [lintegral_comp hf hnext, ← Kernel.map_apply _ hnext, Kernel.map_traj_succ_self]
    obtain ⟨ω, rfl⟩ := Subtype.surjective_restrict (β := fun _ : ℕ => ℕ)
      (fun l => l ∈ Finset.Iic k) x
    change (∫⁻ z, f z ∂P (ω k)) ≤ f (ω k) + ENNReal.ofReal C
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _)
      (ae_of_all _ fun z => Real.rpow_nonneg (Nat.cast_nonneg z) q)]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (Nat.cast_nonneg _) q) hC]
    exact ENNReal.ofReal_le_ofReal (hdrift (ω k))
  change (∫⁻ ω in frestrictLe k ⁻¹' A, (f ∘ next) ω ∂canonicalChainMeasure P i) ≤
    (∫⁻ ω in frestrictLe k ⁻¹' A, (f ∘ last) (frestrictLe k ω) ∂
      canonicalChainMeasure P i) + ENNReal.ofReal C * canonicalChainMeasure P i
        (frestrictLe k ⁻¹' A)
  rw [← setLIntegral_map hA (hf.comp hlast)
    (measurable_frestrictLe (X := fun _ : ℕ => ℕ) k)]
  rw [restrict_canonicalChain_unstopping i k hA,
    Measure.lintegral_bind (Kernel.aemeasurable _) (hf.comp hnext).aemeasurable]
  calc
    (∫⁻ x in A, (∫⁻ ω, (f ∘ next) ω ∂
        Kernel.traj (X := fun _ : ℕ => ℕ) (ChainBasic.lastKernel P) k x) ∂
        ((canonicalChainMeasure P i).map (frestrictLe k))) ≤
      ∫⁻ x in A, (f (last x) + ENNReal.ofReal C) ∂
        ((canonicalChainMeasure P i).map (frestrictLe k)) :=
      setLIntegral_mono' hA fun x _ => hbound x
    _ = (∫⁻ x in A, f (last x) ∂
        ((canonicalChainMeasure P i).map (frestrictLe k))) +
          ENNReal.ofReal C * ((canonicalChainMeasure P i).map (frestrictLe k)) A := by
      change (∫⁻ x in A, (f ∘ last) x + ENNReal.ofReal C ∂
        (canonicalChainMeasure P i).map (frestrictLe k)) = _
      rw [lintegral_add_left (hf.comp hlast), setLIntegral_const]
      rfl
    _ = (∫⁻ x in A, (f ∘ last) x ∂(canonicalChainMeasure P i).map (frestrictLe k)) +
        ENNReal.ofReal C * canonicalChainMeasure P i (frestrictLe k ⁻¹' A) := by
      rw [Measure.map_apply (measurable_frestrictLe _) hA]
      simp only [Function.comp_def]

private theorem lintegral_stoppedProcess_le {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {q C y : ℝ} {i : ℕ} (hC : 0 ≤ C)
    (hint : ∀ j, Integrable (fun z : ℕ => (z : ℝ) ^ q) (P j))
    (hdrift : ∀ j, ∫ z, (z : ℝ) ^ q ∂(P j) ≤ (j : ℝ) ^ q + C) (m : ℕ) :
    (∫⁻ ω, stoppedProcess (fun k (ω : ℕ → ℕ) =>
        ENNReal.ofReal ((ω k : ℝ) ^ q))
        (hittingAfter (fun k ω => ω k) {x | y ≤ (x : ℝ)} 0) m ω ∂
        canonicalChainMeasure P i) ≤ ENNReal.ofReal ((i : ℝ) ^ q + C * m) := by
  let μ := canonicalChainMeasure P i
  let τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) {x | y ≤ (x : ℝ)} 0
  let f : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun k ω => ENNReal.ofReal ((ω k : ℝ) ^ q)
  let Z := stoppedProcess f τ
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) τ :=
    AbsorbedConvergenceAux.isStoppingTime_chain_hit
  have hf (k : ℕ) : Measurable (f k) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_of_countable (fun n : ℕ => (n : ℝ) ^ q)).comp
        (measurable_pi_apply k))
  have hstep {k : ℕ} {ω : ℕ → ℕ} (hω : (k : WithTop ℕ) < τ ω) :
      ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
    cases hval : τ ω with
    | top => exact le_top
    | coe l =>
      rw [hval] at hω
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hω))
  have hactive (k : ℕ) :
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
        {ω | (k : WithTop ℕ) < τ ω} := by
    have hset : {ω | (k : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (k : WithTop ℕ)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hset]
    exact (hτ.measurableSet_le k).compl
  have hzero : Z 0 = f 0 := funext fun _ =>
    stoppedProcess_eq_of_le (show ((0 : ℕ) : WithTop ℕ) ≤ τ _ from bot_le)
  change (∫⁻ ω, Z m ω ∂μ) ≤ ENNReal.ofReal ((i : ℝ) ^ q + C * m)
  induction m with
  | zero =>
      rw [hzero]
      have hinit : ∀ᵐ ω ∂μ, f 0 ω = ENNReal.ofReal ((i : ℝ) ^ q) := by
        filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with ω hω
        simp only [f, hω]
      rw [lintegral_congr_ae hinit]
      simp
  | succ k ih =>
      let A := {ω | (k : WithTop ℕ) < τ ω}
      have hAf : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] A := hactive k
      have hA : MeasurableSet A := (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _ hAf
      have hnext : (∫⁻ ω in A, Z (k + 1) ω ∂μ) = ∫⁻ ω in A, f (k + 1) ω ∂μ := by
        apply setLIntegral_congr_fun hA
        intro ω hω
        exact stoppedProcess_eq_of_le (hstep hω)
      have hnow : (∫⁻ ω in A, Z k ω ∂μ) = ∫⁻ ω in A, f k ω ∂μ := by
        apply setLIntegral_congr_fun hA
        intro ω hω
        exact stoppedProcess_eq_of_le hω.le
      have hflat : (∫⁻ ω in Aᶜ, Z (k + 1) ω ∂μ) = ∫⁻ ω in Aᶜ, Z k ω ∂μ := by
        apply setLIntegral_congr_fun hA.compl
        intro ω hω
        have hle : τ ω ≤ (k : WithTop ℕ) := le_of_not_gt hω
        have hle' : τ ω ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
          hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))
        exact (stoppedProcess_eq_of_ge hle').trans (stoppedProcess_eq_of_ge hle).symm
      have hadd := setLIntegral_chain_succ_le_add (P := P) (q := q) (C := C)
        (i := i) (k := k) (s := A) hAf hC hint hdrift
      change (∫⁻ ω in A, f (k + 1) ω ∂μ) ≤
        (∫⁻ ω in A, f k ω ∂μ) + ENNReal.ofReal C * μ A at hadd
      change (∫⁻ ω, Z (k + 1) ω ∂μ) ≤
        ENNReal.ofReal ((i : ℝ) ^ q + C * ((k + 1 : ℕ) : ℝ))
      change (∫⁻ ω, Z k ω ∂μ) ≤ ENNReal.ofReal ((i : ℝ) ^ q + C * k) at ih
      calc
        (∫⁻ ω, Z (k + 1) ω ∂μ) =
            (∫⁻ ω in A, Z (k + 1) ω ∂μ) + ∫⁻ ω in Aᶜ, Z (k + 1) ω ∂μ :=
          (lintegral_add_compl₀ _ hA.nullMeasurableSet).symm
        _ = (∫⁻ ω in A, f (k + 1) ω ∂μ) + ∫⁻ ω in Aᶜ, Z k ω ∂μ := by
          rw [hnext, hflat]
        _ ≤ ((∫⁻ ω in A, f k ω ∂μ) + ENNReal.ofReal C * μ A) +
            ∫⁻ ω in Aᶜ, Z k ω ∂μ := add_le_add hadd le_rfl
        _ = (∫⁻ ω, Z k ω ∂μ) + ENNReal.ofReal C * μ A := by
          rw [← hnow, add_right_comm, lintegral_add_compl₀ _ hA.nullMeasurableSet]
        _ ≤ ENNReal.ofReal ((i : ℝ) ^ q + C * k) + ENNReal.ofReal C := by
          apply add_le_add ih
          have hm : μ A ≤ 1 := by
            simpa only [measure_univ] using measure_mono (μ := μ) (subset_univ A)
          simpa [mul_comm] using mul_le_mul_left hm (ENNReal.ofReal C)
        _ = ENNReal.ofReal ((i : ℝ) ^ q + C * ((k + 1 : ℕ) : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) hC]
          congr 1
          push_cast
          ring

private theorem canonical_maximal_power {p : ℕ+ → PMF ℕ+} {q C y : ℝ}
    (i : ℕ) (hq : 0 ≤ q) (hC : 0 ≤ C) (hy : 0 < y)
    (hmoment : ∀ j, HasMoment p j q)
    (hdrift : ∀ j : ℕ+, (∫ k : ℕ+, (k : ℝ) ^ q ∂(p j).toMeasure) ≤
      (j : ℝ) ^ q + C) (m : ℕ) :
    (canonicalChainMeasure (ChainBasic.natKernel p) i).real {ω | ∃ k ≤ m, y ≤ (ω k : ℝ)} ≤
      ((i : ℝ) ^ q + C * m) / y ^ q := by
  let μ := canonicalChainMeasure (ChainBasic.natKernel p) i
  let τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) {x | y ≤ (x : ℝ)} 0
  let f : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun k ω => ENNReal.ofReal ((ω k : ℝ) ^ q)
  let Z := stoppedProcess f τ
  have hint (j : ℕ) : Integrable (fun z : ℕ => (z : ℝ) ^ q) (ChainBasic.natKernel p j) := by
    by_cases hj : 0 < j
    · have h := ChainBasic.integrable_power_natKernel ⟨j, hj⟩ (hmoment ⟨j, hj⟩)
      exact h
    · have hj0 : j = 0 := by omega
      subst j
      rw [natKernel_eq_chainKernel]
      exact integrable_dirac (by simp)
  have hd (j : ℕ) : (∫ z, (z : ℝ) ^ q ∂ChainBasic.natKernel p j) ≤ (j : ℝ) ^ q + C := by
    by_cases hj : 0 < j
    · let n : ℕ+ := ⟨j, hj⟩
      rw [natKernel_eq_chainKernel]
      change (∫ z, (z : ℝ) ^ q ∂chainKernel p n) ≤ (n : ℝ) ^ q + C
      rw [integral_chainKernel_eq]
      exact hdrift n
    · have hj0 : j = 0 := by omega
      subst j
      rw [natKernel_eq_chainKernel]
      simp [chainKernel_zero, hC]
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) τ :=
    AbsorbedConvergenceAux.isStoppingTime_chain_hit
  have hf (k : ℕ) : Measurable (f k) := by
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_of_countable (fun n : ℕ => (n : ℝ) ^ q)).comp
        (measurable_pi_apply k))
  have had : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ)) f := by
    intro k
    apply StronglyMeasurable.comp_measurable ENNReal.continuous_ofReal.stronglyMeasurable
    exact (measurable_of_countable (fun n : ℕ => (n : ℝ) ^ q)).comp
      (AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable
  have hprog : IsStronglyProgressive (Filtration.piLE (X := fun _ : ℕ => ℕ)) f :=
    had.isStronglyProgressive_of_discrete
  have hmZ : Measurable (Z m) :=
    (hprog.stronglyAdapted_stoppedProcess hτ m).measurable.mono
      ((Filtration.piLE (X := fun _ : ℕ => ℕ)).le m) le_rfl
  have hsub : {ω | ∃ k ≤ m, y ≤ (ω k : ℝ)} ⊆ {ω | ENNReal.ofReal (y ^ q) ≤ Z m ω} := by
    rintro ω ⟨k, hkm, hyk⟩
    have hle : τ ω ≤ (k : WithTop ℕ) := hittingAfter_le_of_mem (Nat.zero_le k) hyk
    have htop : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    have hmem := hittingAfter_mem_set_of_ne_top htop
    have hkm' : τ ω ≤ (m : WithTop ℕ) := hle.trans (WithTop.coe_le_coe.mpr hkm)
    change y ≤ (ω (τ ω).untopA : ℝ) at hmem
    change ENNReal.ofReal (y ^ q) ≤ Z m ω
    rw [show Z m ω = f (τ ω).untopA ω from stoppedProcess_eq_of_ge hkm']
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hy.le hmem hq)
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hmZ (ENNReal.ofReal (y ^ q))
  have hbound : (∫⁻ ω, Z m ω ∂μ) ≤ ENNReal.ofReal ((i : ℝ) ^ q + C * m) := by
    exact lintegral_stoppedProcess_le (P := ChainBasic.natKernel p) hC hint hd m
  have hmul : ENNReal.ofReal (y ^ q) * μ {ω | ∃ k ≤ m, y ≤ (ω k : ℝ)} ≤
      ENNReal.ofReal ((i : ℝ) ^ q + C * m) := by
    apply le_trans _ (hmarkov.trans hbound)
    simpa [mul_comm] using
      mul_le_mul_left (measure_mono (μ := μ) hsub) (ENNReal.ofReal (y ^ q))
  have hnum : 0 ≤ (i : ℝ) ^ q + C * m := by positivity
  have hreal0 := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    ENNReal.ofReal_ne_top).mpr hmul
  have hreal : y ^ q * μ.real {ω | ∃ k ≤ m, y ≤ (ω k : ℝ)} ≤
      (i : ℝ) ^ q + C * m := by
    simpa [ENNReal.toReal_mul, measureReal_def, ENNReal.toReal_ofReal hnum,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le q)] using hreal0
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hy q)).2 (by
    simpa [mul_comm] using hreal)

/-- A global additive power drift gives a finite-horizon maximal estimate. -/
theorem IsChain.measureReal_exists_le_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {X : ℕ → Ω → ℕ+} {i : ℕ+}
    (hX : IsChain p i X μ) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hmoment : ∀ j, HasMoment p j q)
    (hdrift : ∀ j : ℕ+, (∫ k : ℕ+, (k : ℝ) ^ q ∂(p j).toMeasure) ≤
      (j : ℝ) ^ q + C) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    μ.real {ω | ∃ k ≤ m, y ≤ (X k ω : ℝ)} ≤ ((i : ℝ) ^ q + C * m) / y ^ q := by
  let E : Set Ω := {ω | ∃ k ≤ m, y ≤ (X k ω : ℝ)}
  let EN : Set (ℕ → ℕ) := {ω | ∃ k ≤ m, y ≤ (ω k : ℝ)}
  have hm : MeasurableSet E := by
    rw [show E = ⋃ k ∈ Finset.Iic m, {ω | y ≤ (X k ω : ℝ)} by
      ext ω
      simp [E]]
    exact MeasurableSet.biUnion (to_countable _) fun k _ =>
      measurableSet_le measurable_const
        ((measurable_of_countable fun n : ℕ+ => (n : ℝ)).comp (hX.measurable k))
  have hmN : MeasurableSet EN := by
    rw [show EN = ⋃ k ∈ Finset.Iic m, {ω : ℕ → ℕ | y ≤ (ω k : ℝ)} by
      ext ω
      simp [EN]]
    exact MeasurableSet.biUnion (to_countable _) fun k _ =>
      measurableSet_le measurable_const
        ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_pi_apply k))
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have heq : μ E = canonicalChainMeasure (ChainBasic.natKernel p) i EN := by
    rw [← ChainBasic.IsChain.map_nat_eq_canonical hX, Measure.map_apply hY hmN]
    congr 1
  change (μ E).toReal ≤ ((i : ℝ) ^ q + C * m) / y ^ q
  rw [heq]
  exact canonical_maximal_power (i : ℕ) hq hC hy hmoment hdrift m

/-- A high value occurs after a positive-time visit to the low states. -/
def postLowHigh {Ω : Type*} (X : ℕ → Ω → ℕ) (K : ℕ) (y : ℝ) (m : ℕ) (ω : Ω) : Prop :=
  ∃ j k, 1 ≤ j ∧ j ≤ k ∧ k ≤ m ∧ X j ω ≤ K ∧ y ≤ (X k ω : ℝ)

private def firstLowSet {Ω : Type*} (X : ℕ → Ω → ℕ) (K j l : ℕ) : Set Ω :=
  {ω | (1 ≤ j ∧ X j ω ≤ K ∧ ∀ r, 1 ≤ r → r < j → K < X r ω) ∧ X j ω = l}

private def highWithin {Ω : Type*} (X : ℕ → Ω → ℕ) (y : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ k ≤ m, y ≤ (X k ω : ℝ)}

private theorem measurableSet_highWithin {X : ℕ → (ℕ → ℕ) → ℕ}
    (hX : ∀ k, Measurable (X k)) (y : ℝ) (m : ℕ) : MeasurableSet (highWithin X y m) := by
  rw [show highWithin X y m = ⋃ k ∈ Finset.Iic m, {ω | y ≤ (X k ω : ℝ)} by
    ext ω
    simp [highWithin]]
  exact MeasurableSet.biUnion (to_countable _) fun k _ =>
    measurableSet_le measurable_const
      ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp (hX k))

private theorem measurableSet_firstLowSet (K j l : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) j]
      (firstLowSet (fun k (ω : ℕ → ℕ) => ω k) K j l) := by
  classical
  by_cases hj : 1 ≤ j
  · have htime : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) j]
        {ω : ℕ → ℕ | 1 ≤ j} := by simp [hj]
    have hcoord (r : ℕ) (hr : r ≤ j) (A : Set ℕ) :
        MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) j] {ω | ω r ∈ A} := by
      apply (Filtration.piLE (X := fun _ : ℕ => ℕ)).mono hr _ _
      exact (AbsorbedConvergenceAux.stronglyAdapted_chain r).measurable
        (MeasurableSet.of_discrete)
    have hbefore : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) j]
        {ω | ∀ r, 1 ≤ r → r < j → K < ω r} := by
      rw [show {ω : ℕ → ℕ | ∀ r, 1 ≤ r → r < j → K < ω r} =
          ⋂ r, {ω : ℕ → ℕ | 1 ≤ r → r < j → K < ω r} by ext; simp]
      apply MeasurableSet.iInter
      intro r
      by_cases hr : 1 ≤ r ∧ r < j
      · have hm := hcoord r hr.2.le (Set.Ioi K)
        convert hm using 1
        ext ω
        simp [hr]
      · have heq : {ω : ℕ → ℕ | 1 ≤ r → r < j → K < ω r} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro h1 hlt
          exact (hr ⟨h1, hlt⟩).elim
        rw [heq]
        exact MeasurableSet.univ
    have heq : firstLowSet (fun k (ω : ℕ → ℕ) => ω k) K j l =
        ({ω : ℕ → ℕ | 1 ≤ j} ∩ ({ω : ℕ → ℕ | ω j ∈ Iic K} ∩
          {ω : ℕ → ℕ | ∀ r, 1 ≤ r → r < j → K < ω r})) ∩
        {ω : ℕ → ℕ | ω j ∈ ({l} : Set ℕ)} := by
      ext ω
      simp [firstLowSet]
    rw [heq]
    exact (htime.inter ((hcoord j le_rfl (Set.Iic K)).inter hbefore)).inter
      (hcoord j le_rfl {l})
  · have heq : firstLowSet (fun k (ω : ℕ → ℕ) => ω k) K j l = ∅ := by
      ext ω
      simp [firstLowSet, hj]
    rw [heq]
    exact @MeasurableSet.empty _ ((Filtration.piLE (X := fun _ : ℕ => ℕ)) j)

private theorem firstLowSet_pairwise_disjoint {X : ℕ → (ℕ → ℕ) → ℕ} {K : ℕ}
    {u v : ℕ × ℕ} (hne : u ≠ v) :
    Disjoint (firstLowSet X K u.1 u.2) (firstLowSet X K v.1 v.2) := by
  apply Set.disjoint_left.2
  intro ω hu hv
  rcases lt_trichotomy u.1 v.1 with hjv | hjv | hjv
  · exact (not_le_of_gt (hv.1.2.2 u.1 hu.1.1 hjv)) hu.1.2.1
  · have huv : u.2 ≠ v.2 := by
      intro h
      apply hne
      exact Prod.ext hjv h
    have hv2 : X u.1 ω = v.2 :=
      (congrArg (fun r => X r ω) hjv).trans hv.2
    exact huv (hu.2.symm.trans hv2)
  · exact (not_le_of_gt (hu.1.2.2 v.1 hv.1.1 hjv)) hv.1.2.1

private theorem postLowHigh_cover {K : ℕ} {y : ℝ} {m : ℕ} (ω : ℕ → ℕ)
    (hω : postLowHigh (fun k (ω : ℕ → ℕ) => ω k) K y m ω) :
    ∃ u : ℕ × ℕ, u ∈ (Finset.Icc 1 m).product (Finset.Iic K) ∧
      ω ∈ firstLowSet (fun k (ω : ℕ → ℕ) => ω k) K u.1 u.2 ∩
        (fun z n => z (u.1 + n)) ⁻¹'
          highWithin (fun k (ω : ℕ → ℕ) => ω k) y (m - u.1) := by
  obtain ⟨j, k, hj1, hjk, hkm, hjK, hyk⟩ := hω
  let Q : ℕ → Prop := fun r => 1 ≤ r ∧ r ≤ m ∧ ω r ≤ K
  have hQ : ∃ r, Q r := ⟨j, hj1, hjk.trans hkm, hjK⟩
  let r := Nat.find hQ
  have hr : Q r := Nat.find_spec hQ
  have hrj : r ≤ j := Nat.find_le (show Q j from ⟨hj1, hjk.trans hkm, hjK⟩)
  have hmin (l : ℕ) (hl : l < r) : ¬ Q l := Nat.find_min hQ hl
  have hfirst : (1 ≤ r ∧ ω r ≤ K ∧ ∀ l, 1 ≤ l → l < r → K < ω l) ∧ ω r = ω r := by
    refine ⟨⟨hr.1, hr.2.2, fun l hl1 hlr => ?_⟩, rfl⟩
    apply lt_of_not_ge
    intro hlK
    exact hmin l hlr ⟨hl1, (hlr.trans_le hr.2.1).le, hlK⟩
  refine ⟨(r, ω r), ?_, hfirst, k - r, ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr.1, hr.2.1⟩,
      Finset.mem_Iic.mpr hr.2.2⟩
  · omega
  · have hidx : r + (k - r) = k := Nat.add_sub_of_le (hrj.trans hjk)
    change y ≤ (ω (r + (k - r)) : ℝ)
    simpa only [hidx] using hyk

private theorem canonical_measureReal_postLowHigh_le {p : ℕ+ → PMF ℕ+}
    {K : ℕ+} {q C y : ℝ} {i : ℕ} (hq : 0 ≤ q) (hC : 0 ≤ C) (hy : 0 < y)
    (hmoment : ∀ j, HasMoment p j q)
    (hdrift : ∀ j : ℕ+, (∫ k : ℕ+, (k : ℝ) ^ q ∂(p j).toMeasure) ≤
      (j : ℝ) ^ q + C) (m : ℕ) :
    (canonicalChainMeasure (ChainBasic.natKernel p) i).real
        {ω | postLowHigh (fun k ω => ω k) K y m ω} ≤ (K ^ q + C * m) / y ^ q := by
  let μ := canonicalChainMeasure (ChainBasic.natKernel p) i
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k ω => ω k
  let Q := (Finset.Icc 1 m).product (Finset.Iic (K : ℕ))
  let S : ℕ × ℕ → Set (ℕ → ℕ) := fun u => firstLowSet X K u.1 u.2
  let B : ℕ × ℕ → Set (ℕ → ℕ) := fun u => highWithin X y (m - u.1)
  let E : Set (ℕ → ℕ) := {ω | postLowHigh X K y m ω}
  have hX : ∀ k, Measurable (X k) := fun k => measurable_pi_apply k
  have hmS (u : ℕ × ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) u.1] (S u) :=
    measurableSet_firstLowSet K u.1 u.2
  have hmB (u : ℕ × ℕ) : MeasurableSet (B u) := measurableSet_highWithin hX y (m - u.1)
  have hD0 : 0 ≤ ((K : ℝ) ^ q + C * m) / y ^ q := by positivity
  have hreal (u : ℕ × ℕ) :
      μ.real (S u ∩ (fun z n => z (u.1 + n)) ⁻¹' B u) =
        μ.real (S u) * (canonicalChainMeasure (ChainBasic.natKernel p) u.2).real (B u) := by
    have h := Lamperti.canonicalChain_shift_inter_of_measurable
      (P := ChainBasic.natKernel p) i u.1 u.2 (hmS u)
      (fun _ hω => hω.2) (hmB u)
    have hr := congrArg ENNReal.toReal h
    simpa [μ, S, B, X, measureReal_def, ENNReal.toReal_mul] using hr
  have hbound (u : ℕ × ℕ) (hu : u ∈ Q) :
      μ.real (S u ∩ (fun z n => z (u.1 + n)) ⁻¹' B u) ≤
        μ.real (S u) * (((K : ℝ) ^ q + C * m) / y ^ q) := by
    have huK : u.2 ≤ (K : ℕ) := Finset.mem_Iic.mp (Finset.mem_product.mp hu).2
    have hum : u.1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_product.mp hu).1).2
    have hmax := canonical_maximal_power (p := p) u.2 hq hC hy hmoment hdrift (m - u.1)
    have hnum : (u.2 : ℝ) ^ q + C * (m - u.1 : ℕ) ≤ (K : ℝ) ^ q + C * m := by
      have hpow : (u.2 : ℝ) ^ q ≤ (K : ℝ) ^ q := by
        apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hq
        exact_mod_cast huK
      have hCm : C * (m - u.1 : ℕ) ≤ C * m := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact_mod_cast Nat.sub_le m u.1
      linarith
    rw [hreal]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hmax.trans (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy.le q))
  have hsum : ∑ u ∈ Q, μ.real (S u) ≤ 1 := by
    have hd : PairwiseDisjoint (↑Q) S := by
      intro u _ v _ huv
      exact firstLowSet_pairwise_disjoint huv
    have hm : ∀ u ∈ Q, MeasurableSet (S u) := by
      intro u _
      exact (Filtration.piLE (X := fun _ : ℕ => ℕ)).le u.1 _ (hmS u)
    rw [← measureReal_biUnion_finset hd hm]
    exact measureReal_le_one
  have hcov : E ⊆ ⋃ u ∈ Q, S u ∩ (fun z n => z (u.1 + n)) ⁻¹' B u := by
    intro ω hω
    obtain ⟨u, hu, hmem⟩ := postLowHigh_cover (K := (K : ℕ)) (y := y) ω hω
    exact Set.mem_biUnion hu hmem
  calc
    μ.real E ≤ μ.real (⋃ u ∈ Q, S u ∩ (fun z n => z (u.1 + n)) ⁻¹' B u) :=
      measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ u ∈ Q, μ.real (S u ∩ (fun z n => z (u.1 + n)) ⁻¹' B u) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ Q, μ.real (S u) * (((K : ℝ) ^ q + C * m) / y ^ q) := by
      exact Finset.sum_le_sum fun u hu => hbound u hu
    _ = (∑ u ∈ Q, μ.real (S u)) * (((K : ℝ) ^ q + C * m) / y ^ q) := by
      rw [Finset.sum_mul]
    _ ≤ 1 * (((K : ℝ) ^ q + C * m) / y ^ q) :=
      mul_le_mul_of_nonneg_right hsum hD0
    _ = ((K : ℝ) ^ q + C * m) / y ^ q := one_mul _

private theorem stoppedChain_le_of_return_le {Ω : Type*} (X : ℕ → Ω → ℕ+)
    (K : ℕ+) {k : ℕ} {ω : Ω} (hk : returnTime X K ω ≤ (k : ℕ∞)) :
    (stoppedChain X K k ω : ℕ) ≤ (K : ℕ) := by
  have hne : returnTime X K ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hk
  have hhit : hittingAfter X (Iic K) 1 ω ≠ ⊤ := by
    intro htop
    apply hne
    rw [ChainBasic.returnTime_eq_hittingAfter, htop]
    rfl
  have hmem := hittingAfter_mem_set_of_ne_top hhit
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hhit
  rw [← hr] at hmem
  simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, mem_Iic] at hmem
  have hret : returnTime X K ω = (r : ℕ∞) := by
    rw [ChainBasic.returnTime_eq_hittingAfter, ← hr]
    rfl
  rw [stoppedChain, min_eq_right hk, hret]
  exact_mod_cast hmem

private theorem exists_low_of_return_le {Ω : Type*} (X : ℕ → Ω → ℕ+)
    (K : ℕ+) {k : ℕ} {ω : Ω} (hk : returnTime X K ω ≤ (k : ℕ∞)) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ (X j ω : ℕ) ≤ (K : ℕ) := by
  have hne : returnTime X K ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hk
  have hhit : hittingAfter X (Iic K) 1 ω ≠ ⊤ := by
    intro htop
    apply hne
    rw [ChainBasic.returnTime_eq_hittingAfter, htop]
    rfl
  have hmem := hittingAfter_mem_set_of_ne_top hhit
  have hlow := le_hittingAfter (u := X) (s := Iic K) (n := 1) ω
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hhit
  rw [← hr] at hmem hlow
  simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, mem_Iic] at hmem
  have hret : returnTime X K ω = (r : ℕ∞) := by
    rw [ChainBasic.returnTime_eq_hittingAfter, ← hr]
    rfl
  refine ⟨r, ?_, ?_, hmem⟩
  · exact WithTop.coe_le_coe.mp hlow
  · rw [hret] at hk
    exact ENat.toNat_le_of_le_natCast hk

private theorem unstopped_error_subset {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+)
    (a : ℕ → ℝ) (n : ℕ+) (T : ℝ≥0) {ε : ℝ} (ha : 0 < a n) (hεpos : 0 < ε)
    (hK : (K : ℝ) / (n : ℝ) ≤ ε / 2) :
    {ω | ∃ t ≤ T, ε < |rescaled a n X ω t - rescaled a n (stoppedChain X K) ω t|} ⊆
      {ω | postLowHigh (fun k ω => (X k ω : ℕ)) K (ε * (n : ℝ) / 2)
        ⌊a n * T⌋₊ ω} := by
  rintro ω ⟨t, htT, hε⟩
  let k := ⌊a n * t⌋₊
  have hkm : k ≤ ⌊a n * T⌋₊ := by
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast htT) ha.le
  by_cases hk : (k : ℕ∞) < returnTime X K ω
  · have heq : stoppedChain X K k ω = X k ω := by
      simp [stoppedChain, min_eq_left hk.le]
    change ε < |(X k ω : ℝ) / (n : ℝ) - (stoppedChain X K k ω : ℝ) / (n : ℝ)| at hε
    rw [heq, sub_self, abs_zero] at hε
    linarith
  · have hkret : returnTime X K ω ≤ (k : ℕ∞) := le_of_not_gt hk
    obtain ⟨j, hj1, hjk, hjK⟩ := exists_low_of_return_le X K hkret
    by_cases hyk : ε * (n : ℝ) / 2 ≤ (X k ω : ℝ)
    · exact ⟨j, k, hj1, hjk, hkm, hjK, hyk⟩
    · have hstop := stoppedChain_le_of_return_le X K hkret
      have hn : (0 : ℝ) < (n : ℝ) := by positivity
      have hsmallX : (X k ω : ℝ) / (n : ℝ) < ε / 2 := by
        apply (div_lt_iff₀ hn).2
        convert lt_of_not_ge hyk using 1
        ring
      have hsmallS : (stoppedChain X K k ω : ℝ) / (n : ℝ) ≤ ε / 2 := by
        apply le_trans _ hK
        exact div_le_div_of_nonneg_right (by exact_mod_cast hstop) hn.le
      change ε < |(X k ω : ℝ) / (n : ℝ) - (stoppedChain X K k ω : ℝ) / (n : ℝ)| at hε
      have htri : |(X k ω : ℝ) / (n : ℝ) - (stoppedChain X K k ω : ℝ) / (n : ℝ)| ≤
          (X k ω : ℝ) / (n : ℝ) + (stoppedChain X K k ω : ℝ) / (n : ℝ) := by
        calc
          _ ≤ |(X k ω : ℝ) / (n : ℝ)| + |(stoppedChain X K k ω : ℝ) / (n : ℝ)| := by
            simpa using (_root_.abs_sub_le ((X k ω : ℝ) / (n : ℝ)) 0
              ((stoppedChain X K k ω : ℝ) / (n : ℝ)))
          _ = _ := by
            rw [abs_of_nonneg (div_nonneg (by positivity) hn.le),
              abs_of_nonneg (div_nonneg (by positivity) hn.le)]
      linarith

private theorem measurableSet_postLowHigh {X : ℕ → (ℕ → ℕ) → ℕ}
    (hX : ∀ k, Measurable (X k)) (K : ℕ) (y : ℝ) (m : ℕ) :
    MeasurableSet {ω | postLowHigh X K y m ω} := by
  rw [show {ω | postLowHigh X K y m ω} =
      ⋃ j ∈ Finset.Icc 1 m, ⋃ k ∈ Finset.Icc j m,
        {ω | X j ω ≤ K} ∩ {ω | y ≤ (X k ω : ℝ)} by
    ext ω
    simp only [postLowHigh, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨j, k, hj1, hjk, hkm, hjK, hyk⟩
      exact ⟨j, ⟨hj1, hjk.trans hkm⟩, k, ⟨hjk, hkm⟩, ⟨hjK, hyk⟩⟩
    · rintro ⟨j, ⟨hj1, hjm⟩, k, ⟨hjk, hkm⟩, hjK, hyk⟩
      exact ⟨j, k, hj1, hjk, hkm, hjK, hyk⟩]
  apply MeasurableSet.biUnion (to_countable _)
  intro j hj
  apply MeasurableSet.biUnion (to_countable _)
  intro k hk
  exact (hX j measurableSet_Iic).inter
    (measurableSet_le measurable_const
      ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp (hX k)))

/-- The probability of a high excursion after a strict low-state visit is uniformly bounded. -/
theorem IsChain.measureReal_postLowHigh_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {X : ℕ → Ω → ℕ+} {i K : ℕ+}
    (hX : IsChain p i X μ) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hmoment : ∀ j, HasMoment p j q)
    (hdrift : ∀ j : ℕ+, (∫ k : ℕ+, (k : ℝ) ^ q ∂(p j).toMeasure) ≤
      (j : ℝ) ^ q + C) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    μ.real {ω | postLowHigh (fun k ω => (X k ω : ℕ)) K y m ω} ≤
      (K ^ q + C * m) / y ^ q := by
  let E : Set Ω := {ω | postLowHigh (fun k ω => (X k ω : ℕ)) K y m ω}
  let EN : Set (ℕ → ℕ) := {ω | postLowHigh (fun k ω => ω k) K y m ω}
  have hmN : MeasurableSet EN := by
    exact measurableSet_postLowHigh (fun k => measurable_pi_apply k) K y m
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have heq : μ E = canonicalChainMeasure (ChainBasic.natKernel p) i EN := by
    rw [← ChainBasic.IsChain.map_nat_eq_canonical hX, Measure.map_apply hY hmN]
    congr 1
  change (μ E).toReal ≤ (K ^ q + C * m) / y ^ q
  rw [heq]
  exact canonical_measureReal_postLowHigh_le hq hC hy hmoment hdrift m

private theorem eventually_pnat_of_nat_unstopping {R : ℕ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, R n) : ∀ᶠ n : ℕ+ in atTop, R n.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨⟨N + 1, Nat.succ_pos _⟩, fun n hn => hN n.val ?_⟩
  have hn' : N + 1 ≤ n.val := by exact_mod_cast hn
  omega

private theorem eventually_nat_of_pnat_unstopping {R : ℕ → Prop}
    (h : ∀ᶠ n : ℕ+ in atTop, R n.val) : ∀ᶠ n : ℕ in atTop, R n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hnpos : 0 < n := N.pos.trans_le hn
  exact hN ⟨n, hnpos⟩ (by exact_mod_cast hn)

private theorem tendsto_postLowHigh_bound {v : ℕ → ℝ} {K q C ε : ℝ} (T : ℝ≥0)
    (hq : 0 < q) (hε : 0 < ε) (hvnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ v n)
    (hv : Tendsto (fun n : ℕ => v n / (n : ℝ) ^ q) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (K ^ q + C * ⌊v n * T⌋₊) / (ε * (n : ℝ) / 2) ^ q)
      atTop (𝓝 0) := by
  let m : ℕ → ℕ := fun n => ⌊v n * T⌋₊
  have hright : Tendsto (fun n : ℕ => T * (v n / (n : ℝ) ^ q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (T : ℝ))).mul hv
  have hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ) ^ q) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
    · filter_upwards with n
      exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hvnonneg, eventually_ge_atTop 1] with n hvn hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hfloor : (m n : ℝ) ≤ v n * T := Nat.floor_le (mul_nonneg hvn T.coe_nonneg)
      calc
        (m n : ℝ) / (n : ℝ) ^ q ≤ (v n * T) / (n : ℝ) ^ q :=
          div_le_div_of_nonneg_right hfloor (Real.rpow_nonneg hnR.le _)
        _ = T * (v n / (n : ℝ) ^ q) := by ring
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ q) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop
  let c : ℝ := (ε / 2) ^ q
  have hlim : Tendsto (fun n : ℕ => (K ^ q / c) * (1 / (n : ℝ) ^ q) +
      (C / c) * ((m n : ℝ) / (n : ℝ) ^ q)) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds (x := K ^ q / c)).mul hinv
    have h₂ := (tendsto_const_nhds (x := C / c)).mul hm
    simpa only [mul_zero, zero_add] using h₁.add h₂
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
  have hnq : (n : ℝ) ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnR _)
  symm
  rw [show ε * (n : ℝ) / 2 = (ε / 2) * n by ring,
    Real.mul_rpow (by positivity) hnR.le]
  dsimp [c, m]
  field_simp

/-- Every scale grows more slowly than every strictly larger power. -/
theorem tendsto_scale_div_rpow {a : ℕ → ℝ} {γ q : ℝ} (ha : IsScale γ a) (hγq : γ < q) :
    Tendsto (fun n : ℕ => a n / (n : ℝ) ^ q) atTop (𝓝 0) := by
  obtain ⟨v, hv, hrv⟩ := exists_equivalent_monotone_scale ha
  have hδ : 0 < (q - γ) / 2 := by linarith
  have hbound := hrv.eventually_rpow_le_le hv.2.2.1 hv.2.1
    ha.index_pos.le hδ
  have hvlim : Tendsto (fun n : ℕ => v n / (n : ℝ) ^ q) atTop (𝓝 0) := by
    apply tendsto_zero_of_le_mul_rpow le_rfl (C := 1)
      (γ := γ + (q - γ) / 2 - q) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (hv.2.1 n hn).le (Real.rpow_nonneg (by positivity) _)
    · filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      calc
        v n / (n : ℝ) ^ q ≤ (n : ℝ) ^ (γ + (q - γ) / 2) / (n : ℝ) ^ q :=
          div_le_div_of_nonneg_right hn.2 (Real.rpow_nonneg hnpos.le _)
        _ = 1 * (n : ℝ) ^ (γ + (q - γ) / 2 - q) := by
          rw [one_mul, Real.rpow_sub hnpos]
  have hrecip : Tendsto (fun n : ℕ => a n / v n) atTop (𝓝 1) := by
    simpa only [one_div, inv_div, inv_one] using hv.2.2.2.inv₀ one_ne_zero
  have hprod : Tendsto (fun n => a n / v n * (v n / (n : ℝ) ^ q)) atTop (𝓝 0) := by
    simpa only [one_mul, zero_mul] using hrecip.mul hvlim
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1,
    hv.2.2.2.eventually_ne one_ne_zero] with n hn hne
  have hv0 : v n ≠ 0 := by
    intro hv0
    apply hne
    simp [hv0]
  field_simp [hv0]

private theorem tendsto_measureReal_unstopped_error_of_scale
    {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ β₀ q : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) (hA5 : A5 p a Pi b σ γ β₀)
    (hγq : γ < q) (hqβ : q < β₀) (v : ℕ → ℝ)
    (hvnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ v n) (hvpos : ∀ᶠ n : ℕ+ in atTop, 0 < v n)
    (hv : Tendsto (fun n : ℕ => v n / (n : ℝ) ^ q) atTop (𝓝 0))
    (K : ℕ+) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => (μ n).real {ω |
      ∃ t ≤ T, ε < |rescaled v n (X n) ω t - rescaled v n (stoppedChain (X n) K) ω t|})
      atTop (𝓝 0) := by
  let _ : ∀ n, IsProbabilityMeasure (μ n) := hset.prob
  have hq : 0 < q := hset.scale.index_pos.trans hγq
  obtain ⟨C, hC, hmoment, hdrift⟩ := exists_global_power_drift hset hA5 hγq hqβ
  have hKn : ∀ᶠ n : ℕ in atTop, (K : ℝ) / (n : ℝ) ≤ ε / 2 := by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
    exact hlim.mono fun _ hn => hn.le
  have hbound := tendsto_postLowHigh_bound (v := v) (K := (K : ℝ)) (q := q) (C := C)
    (ε := ε) T hq hε hvnonneg hv
  have hboundP : Tendsto (fun n : ℕ+ =>
      ((K : ℝ) ^ q + C * ⌊v n * T⌋₊) / (ε * (n : ℝ) / 2) ^ q) atTop (𝓝 0) :=
    PNat.tendsto_comp_val_iff.mpr hbound
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    hboundP
  filter_upwards [hvpos, eventually_pnat_of_nat_unstopping hKn] with n hvn hKn
  apply (measureReal_mono (unstopped_error_subset (X n) K v n T hvn hε hKn)
    (measure_ne_top _ _)).trans
  exact (hset.chain n).measureReal_postLowHigh_le hq.le hC hmoment hdrift
    ⌊v n * T⌋₊ (by positivity)

/-- The rescaled unstopped and stopped paths agree on compacts outside a vanishing event. -/
theorem tendsto_measure_unstopped_error {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ : ℝ} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}
    {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) {β₀ : ℝ} (hA5 : A5 p a Pi b σ γ β₀)
    (K : ℕ+) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => μ n {ω |
      ∃ t ≤ T, ε < |rescaled a n (X n) ω t - rescaled a n (stoppedChain (X n) K) ω t|})
      atTop (𝓝 0) := by
  let _ : ∀ n, IsProbabilityMeasure (μ n) := hset.prob
  let q := (γ + β₀) / 2
  have hγq : γ < q := by dsimp [q]; linarith [hA5.index_lt]
  have hqβ : q < β₀ := by dsimp [q]; linarith [hA5.index_lt]
  have hposN : ∀ᶠ n : ℕ in atTop, 0 < a n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hset.scale.pos n hn
  have hposP : ∀ᶠ n : ℕ+ in atTop, 0 < a n :=
    Eventually.of_forall fun n => hset.scale.pos n n.pos
  have hr := tendsto_measureReal_unstopped_error_of_scale hset hA5 hγq hqβ a
    (hposN.mono fun _ hn => hn.le) hposP (tendsto_scale_div_rpow hset.scale hγq) K T hε
  have h := ENNReal.tendsto_ofReal hr
  simp only [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards with n
  exact ofReal_measureReal (measure_ne_top _ _)

/-- The unstopping error also vanishes for a second scale asymptotic to the original one. -/
theorem tendsto_measure_unstopped_error_of_equivalent_scale
    {p : ℕ+ → PMF ℕ+} {a v : ℕ → ℝ} {Pi : Measure ℝ}
    {b σ γ : ℝ} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}
    {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}
    (hset : Setting p a Pi b σ γ μ X ν ξ) {β₀ : ℝ} (hA5 : A5 p a Pi b σ γ β₀)
    (hv : Tendsto (fun n : ℕ => v n / a n) atTop (𝓝 1))
    (K : ℕ+) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => μ n {ω |
      ∃ t ≤ T, ε < |rescaled v n (X n) ω t - rescaled v n (stoppedChain (X n) K) ω t|})
      atTop (𝓝 0) := by
  let _ : ∀ n, IsProbabilityMeasure (μ n) := hset.prob
  let q := (γ + β₀) / 2
  have hγq : γ < q := by dsimp [q]; linarith [hA5.index_lt]
  have hqβ : q < β₀ := by dsimp [q]; linarith [hA5.index_lt]
  have hscale : Tendsto (fun n : ℕ => v n / (n : ℝ) ^ q) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ => v n / a n * (a n / (n : ℝ) ^ q)) atTop (𝓝 0) := by
      simpa only [one_mul, zero_mul] using hv.mul (tendsto_scale_div_rpow hset.scale hγq)
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [(hset.scale.pos n hn).ne']
  have hposN : ∀ᶠ n : ℕ in atTop, 0 < v n := by
    filter_upwards [eventually_ge_atTop 1,
      hv.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hvpos
    exact (div_pos_iff_of_pos_right (hset.scale.pos n hn)).mp hvpos
  have hposP : ∀ᶠ n : ℕ+ in atTop, 0 < v n := eventually_pnat_of_nat_unstopping hposN
  have hr := tendsto_measureReal_unstopped_error_of_scale hset hA5 hγq hqβ v
    (hposN.mono fun _ hn => hn.le) hposP hscale K T hε
  have h := ENNReal.tendsto_ofReal hr
  simp only [ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards with n
  exact ofReal_measureReal (measure_ne_top _ _)

end SelfSimilarMarkovChains
