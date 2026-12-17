/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Data
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Probability.TimeChange.FosterLifetime

/-! # Laws and absorption times of the canonical discrete chains -/

public section

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal Topology

open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

variable {p : ℕ+ → PMF ℕ+}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {n K : ℕ+} {X : ℕ → Ω → ℕ+}

/-- The natural-valued path associated with a positive-natural-valued process. -/
def natPath (X : ℕ → Ω → ℕ+) (ω : Ω) (k : ℕ) : ℕ :=
  X k ω

/-- A natural number viewed as a positive natural, with zero sent to one. -/
def positiveState (j : ℕ) : ℕ+ :=
  ⟨max 1 j, by omega⟩

/-- Positive coordinates obtained from a natural-valued path. -/
def positiveCoordinates (k : ℕ) (w : ℕ → ℕ) : ℕ+ :=
  positiveState (w k)

/-- The bridge kernel is the extension of the positive-natural kernel used in the chain proofs. -/
theorem natKernel_eq_chainKernel : ChainBasic.natKernel p = chainKernel p :=
  rfl

/-- The natural-valued path of a chain has the canonical law for the bridge kernel. -/
theorem IsChain.natPath_law (hX : IsChain p n X μ) :
    μ.map (natPath X) = canonicalChainMeasure (chainKernel p) n := by
  exact ChainBasic.IsChain.map_nat_eq_canonical hX

private theorem positiveState_coe (j : ℕ+) : positiveState (j : ℕ) = j := by
  apply Subtype.ext
  exact max_eq_right j.pos

private theorem measurableSet_prefix {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Y : ℕ → Ω → α}
    (hY : ∀ k, Measurable (Y k)) (k : ℕ) (x : ℕ → α) :
    MeasurableSet {ω | ∀ i ≤ k, Y i ω = x i} := by
  rw [show {ω | ∀ i ≤ k, Y i ω = x i} =
      ⋂ i : {i : ℕ // i ≤ k}, Y i ⁻¹' {x i} by ext ω; simp]
  exact MeasurableSet.iInter fun i => hY i (measurableSet_singleton _)

omit [IsProbabilityMeasure μ] in
private theorem measurable_natPath (hX : IsChain p n X μ) : Measurable (natPath X) :=
  Measurable.of_eval fun k => (measurable_of_countable _).comp (hX.measurable k)

/-- Almost every canonical path for the bridge kernel has strictly positive coordinates. -/
theorem ae_canonical_positive (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    ∀ᵐ w ∂canonicalChainMeasure (chainKernel p) n, ∀ k, 0 < w k := by
  let Y : (ℕ → ℕ+) → (ℕ → ℕ) := fun z k => (z k : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (measurable_pi_apply k)
  have hlaw : (ChainBasic.canonicalPNatMeasure p n).map Y =
      canonicalChainMeasure (chainKernel p) n := by
    exact ChainBasic.IsChain.map_nat_eq_canonical
      (ChainBasic.isChain_canonicalPNatMeasure p n)
  have hset : MeasurableSet {w : ℕ → ℕ | ∀ k, 0 < w k} := by
    rw [show {w : ℕ → ℕ | ∀ k, 0 < w k} = ⋂ k, (fun w : ℕ → ℕ => w k) ⁻¹' Ioi 0 by
      ext w; simp]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_Ioi
  have h : ∀ᵐ w ∂(ChainBasic.canonicalPNatMeasure p n).map Y, ∀ k, 0 < w k :=
    (ae_map_iff hY.aemeasurable hset).2 (ae_of_all _ fun z k => (z k).pos)
  rwa [hlaw] at h

private theorem measure_positiveCoordinates_prefix (p : ℕ+ → PMF ℕ+) (n : ℕ+)
    (k : ℕ) (x : ℕ → ℕ+) :
    (canonicalChainMeasure (chainKernel p) n)
        {w | ∀ i ≤ k, positiveCoordinates i w = x i} =
      (ChainBasic.canonicalPNatMeasure p n) {z | ∀ i ≤ k, z i = x i} := by
  let Y : (ℕ → ℕ+) → (ℕ → ℕ) := fun z k => (z k : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (measurable_pi_apply k)
  have hZ : ∀ k, Measurable (positiveCoordinates k) := fun k =>
    (measurable_of_countable _).comp (measurable_pi_apply k)
  have hlaw : (ChainBasic.canonicalPNatMeasure p n).map Y =
      canonicalChainMeasure (chainKernel p) n := by
    exact ChainBasic.IsChain.map_nat_eq_canonical
      (ChainBasic.isChain_canonicalPNatMeasure p n)
  rw [← hlaw, Measure.map_apply hY (measurableSet_prefix hZ k x)]
  congr 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, Y, positiveCoordinates, positiveState_coe]

/-- The positive coordinates of the canonical natural-valued path form a chain. -/
theorem isChain_positiveCoordinates (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    IsChain p n positiveCoordinates (canonicalChainMeasure (chainKernel p) n) := by
  have hmeas : ∀ k, Measurable (positiveCoordinates k) := fun k =>
    (measurable_of_countable _).comp (measurable_pi_apply k)
  have hstart : ∀ᵐ w ∂canonicalChainMeasure (chainKernel p) n,
      positiveCoordinates 0 w = n := by
    filter_upwards [ae_apply_zero_canonicalChainMeasure (chainKernel p) (n : ℕ)] with w hw
    change positiveState (w 0) = n
    rw [hw]
    exact positiveState_coe n
  refine ⟨hmeas, hstart, ?_⟩
  intro k x
  rw [measure_positiveCoordinates_prefix p n (k + 1) x,
    measure_positiveCoordinates_prefix p n k x]
  exact (ChainBasic.isChain_canonicalPNatMeasure p n).step k x

omit [MeasurableSpace Ω] in
/-- The project return time is the strict hitting time of the natural-valued path. -/
theorem returnTime_eq_hittingAfter (X : ℕ → Ω → ℕ+) (K : ℕ+) (ω : Ω) :
    returnTime X K ω =
      hittingAfter (fun k w => w k) (Iic (K : ℕ)) 1 (natPath X ω) :=
  ChainBasic.returnTime_eq_hittingAfter_nat X K ω

omit [MeasurableSpace Ω] in
/-- The project return time is the library's strict absorption time of the natural-valued path. -/
theorem returnTime_eq_strictAbsorptionTime (X : ℕ → Ω → ℕ+) (K : ℕ+) (ω : Ω) :
    (returnTime X K ω : ℝ≥0∞) =
      strictAbsorptionTime (fun k w => w k) K (natPath X ω) := by
  rw [strictAbsorptionTime, returnTime_eq_hittingAfter]

/-- Above the cutoff, the strict return time agrees almost surely with time-zero absorption. -/
theorem IsChain.returnTime_eq_extended (hX : IsChain p n X μ) (hn : K < n) :
    ∀ᵐ ω ∂μ, (returnTime X K ω : ℝ≥0∞) =
      extendedAbsorptionTime (fun k w => w k) K (natPath X ω) := by
  have hcanonical :
      hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 0
        =ᵐ[canonicalChainMeasure (chainKernel p) (n : ℕ)]
      hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 1 :=
    FosterEstimates.ae_hittingAfter_zero_eq_one (chainKernel p) K n (by exact_mod_cast hn)
  have hmap : ∀ᵐ w ∂μ.map (natPath X),
      extendedAbsorptionTime (fun k w => w k) K w =
        strictAbsorptionTime (fun k w => w k) K w := by
    rw [hX.natPath_law]
    exact hcanonical.mono fun _ hw => congrArg ENat.toENNReal hw
  filter_upwards [ae_of_ae_map (measurable_natPath hX).aemeasurable hmap] with ω hω
  rw [returnTime_eq_strictAbsorptionTime]
  exact hω.symm

private theorem measurable_strictAbsorptionTime_eval (K : ℕ) :
    Measurable (strictAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K) := by
  change Measurable (fun w : ℕ → ℕ => ENat.toENNReal (show ℕ∞ from
    hittingAfter (fun k w => w k) (Iic K) 1 w))
  apply Measurable.comp (measurable_of_countable ENat.toENNReal)
  rw [ENat.measurable_iff]
  intro n
  have heq : (fun w : ℕ → ℕ => (show ℕ∞ from
      hittingAfter (fun k w => w k) (Iic K) 1 w)) ⁻¹' {↑n} =
      {w | hittingAfter (fun k w => w k) (Iic K) 1 w ≤ (n : WithTop ℕ)} \
        {w | hittingAfter (fun k w => w k) (Iic K) 1 w < (n : WithTop ℕ)} := by
    ext w
    change (show ℕ∞ from hittingAfter (fun k w => w k) (Iic K) 1 w) = ↑n ↔
      hittingAfter (fun k w => w k) (Iic K) 1 w ≤ (n : WithTop ℕ) ∧
        ¬hittingAfter (fun k w => w k) (Iic K) 1 w < (n : WithTop ℕ)
    constructor
    · intro h
      have h' : hittingAfter (fun k w => w k) (Iic K) 1 w = (n : WithTop ℕ) := h
      rw [h']
      exact ⟨le_rfl, lt_irrefl _⟩
    · rintro ⟨hle, hlt⟩
      exact le_antisymm hle (le_of_not_gt hlt)
  have hle : MeasurableSet
      {w : ℕ → ℕ | hittingAfter (fun k w => w k) (Iic K) 1 w ≤ (n : WithTop ℕ)} := by
    rw [show {w : ℕ → ℕ | hittingAfter (fun k w => w k) (Iic K) 1 w ≤ (n : WithTop ℕ)} =
        ⋃ j ∈ Icc 1 n, (fun w : ℕ → ℕ => w j) ⁻¹' Iic K by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_preimage]
      exact hittingAfter_le_iff]
    exact MeasurableSet.biUnion (to_countable _) fun j _ => measurable_pi_apply j measurableSet_Iic
  have hlt : MeasurableSet
      {w : ℕ → ℕ | hittingAfter (fun k w => w k) (Iic K) 1 w < (n : WithTop ℕ)} := by
    rw [show {w : ℕ → ℕ | hittingAfter (fun k w => w k) (Iic K) 1 w < (n : WithTop ℕ)} =
        ⋃ j ∈ Ico 1 n, (fun w : ℕ → ℕ => w j) ⁻¹' Iic K by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_preimage]
      exact hittingAfter_lt_iff]
    exact MeasurableSet.biUnion (to_countable _) fun j _ => measurable_pi_apply j measurableSet_Iic
  rw [heq]
  exact hle.diff hlt

/-- Lintegrals of the natural-valued path transfer to the canonical bridge law. -/
theorem IsChain.lintegral_natPath (hX : IsChain p n X μ)
    (f : (ℕ → ℕ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (natPath X ω) ∂μ = ∫⁻ w, f w ∂canonicalChainMeasure (chainKernel p) n := by
  rw [← hX.natPath_law]
  exact (lintegral_map hf (measurable_natPath hX)).symm

/-- Every nonnegative real moment of the return time equals the canonical strict-absorption
moment. -/
theorem IsChain.lintegral_returnTime_pow_eq_strict (hX : IsChain p n X μ)
    (K : ℕ+) {q : ℝ} (_hq : 0 ≤ q) :
    ∫⁻ ω, (returnTime X K ω : ℝ≥0∞) ^ q ∂μ =
      ∫⁻ w, strictAbsorptionTime (fun k w => w k) K w ^ q
        ∂canonicalChainMeasure (chainKernel p) n := by
  rw [← hX.lintegral_natPath _ ((measurable_strictAbsorptionTime_eval K).pow_const q)]
  apply lintegral_congr
  intro ω
  rw [returnTime_eq_strictAbsorptionTime]

/-- Above the cutoff, every nonnegative real return-time moment equals the canonical
 time-zero-absorption moment. -/
theorem IsChain.lintegral_returnTime_pow_eq_extended (hX : IsChain p n X μ)
    (hn : K < n) {q : ℝ} (_hq : 0 ≤ q) :
    ∫⁻ ω, (returnTime X K ω : ℝ≥0∞) ^ q ∂μ =
      ∫⁻ w, extendedAbsorptionTime (fun k w => w k) K w ^ q
        ∂canonicalChainMeasure (chainKernel p) n := by
  calc
    _ = ∫⁻ ω, (extendedAbsorptionTime (fun k w => w k) K (natPath X ω)) ^ q ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hX.returnTime_eq_extended hn] with ω hω
      rw [hω]
    _ = _ := hX.lintegral_natPath _
      ((measurable_extendedAbsorptionTime _ measurable_pi_apply K).pow_const q)

/-- Accessibility gives positive bounded-time hitting probability for every positive start. -/
theorem Accessible.bounded_canonical (h : Accessible p K) :
    ∀ j : ℕ, 1 ≤ j → ∃ r : ℕ, 0 <
      (canonicalChainMeasure (chainKernel p) j).real {w | ∃ k ≤ r, w k ∈ Iic (K : ℕ)} := by
  intro j hj
  let j' : ℕ+ := ⟨j, hj⟩
  exact ChainBasic.IsChain.exists_bounded_access
    (ChainBasic.isChain_canonicalPNatMeasure p j') h

/-- Accessibility is the library's low-state accessibility property for the bridge kernel. -/
theorem Accessible.lowStateAccessible (h : Accessible p K) :
    LowStateAccessible (chainKernel p) K := by
  intro j hj
  obtain ⟨r, hr⟩ := h.bounded_canonical j hj
  apply hr.trans_le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro w ⟨k, _, hk⟩
  exact ⟨k, hk⟩

end SelfSimilarMarkovChains
