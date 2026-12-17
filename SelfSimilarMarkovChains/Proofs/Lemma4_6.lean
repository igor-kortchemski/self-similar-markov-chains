/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Results.Lemma4_1
public import SelfSimilarMarkovChains.Bridges.Moments
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Probability.TimeChange.AbsorbedConvergence

/-! # Helpers for the proof of Lemma 4.6 -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains.Lemma4_6

/-- Reach `level` at some time while staying above `K` at all earlier positive times. -/
def highExcursion {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (level : ℝ)
    (ω : Ω) : Prop :=
  ∃ k, level ≤ (X k ω : ℝ) ∧ ∀ j, 1 ≤ j → j ≤ k → K < X j ω

private def natHighExcursion {Ω : Type*} (X : ℕ → Ω → ℕ) (K N : ℕ)
    (ω : Ω) : Prop :=
  ∃ k, N ≤ X k ω ∧ ∀ j, 1 ≤ j → j ≤ k → K < X j ω

private theorem highExcursion_iff_natHighExcursion {Ω : Type*}
    (X : ℕ → Ω → ℕ+) (K : ℕ+) (ε : ℝ) (n : ℕ) (ω : Ω) :
    highExcursion X K (ε * n) ω ↔
      natHighExcursion (fun k ω => (X k ω : ℕ)) K (chainHighLevel ε n) ω := by
  have hlevel (x : ℕ+) : ε * (n : ℝ) ≤ (x : ℝ) ↔
      chainHighLevel ε n ≤ (x : ℕ) := by
    constructor
    · intro h
      exact max_le (by exact_mod_cast x.pos) (Nat.ceil_le.mpr h)
    · intro h
      calc
        ε * (n : ℝ) ≤ (Nat.ceil (ε * n) : ℝ) := Nat.le_ceil _
        _ ≤ (chainHighLevel ε n : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil (ε * n))
        _ ≤ (x : ℝ) := by exact_mod_cast h
  constructor
  · rintro ⟨k, hk, hpath⟩
    exact ⟨k, (hlevel _).mp hk, hpath⟩
  · rintro ⟨k, hk, hpath⟩
    exact ⟨k, (hlevel _).mpr hk, hpath⟩

private theorem highExcursion_set {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+)
    (ε : ℝ) (n : ℕ) :
    {ω | highExcursion X K (ε * n) ω} =
      {ω | natHighExcursion (fun k ω => (X k ω : ℕ)) K (chainHighLevel ε n) ω} := by
  ext ω
  exact highExcursion_iff_natHighExcursion X K ε n ω

private theorem measurableSet_natHighExcursion {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ k, Measurable (X k)) (K N : ℕ) :
    MeasurableSet {ω | natHighExcursion X K N ω} := by
  unfold natHighExcursion
  measurability

private theorem tendsto_measureReal_natHighExcursion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → ℕ)
    (hX : ∀ k, Measurable (X k)) (K : ℕ)
    (hlow : ∀ᵐ ω ∂μ, hittingAfter X (Iic K) 1 ω ≠ ⊤) :
    Tendsto (fun N : ℕ => μ.real {ω | natHighExcursion X K N ω}) atTop (𝓝 0) := by
  let B (N : ℕ) := {ω | natHighExcursion X K N ω}
  have hanti : Antitone B := by
    intro a b hab ω hω
    obtain ⟨k, hk, hpath⟩ := hω
    exact ⟨k, hab.trans hk, hpath⟩
  have hnull : μ (⋂ N, B N) = 0 := by
    have hnever : ∀ᵐ ω ∂μ, ω ∉ ⋂ N, B N := by
      filter_upwards [hlow] with ω hω
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω
      have hrmem := hittingAfter_mem_set_of_ne_top hω
      rw [← hr] at hrmem
      have hr1 : 1 ≤ r := by
        have hle := le_hittingAfter (u := X) (s := Iic K) (n := 1) ω
        rw [← hr] at hle
        exact_mod_cast hle
      let N := (Finset.Iic r).sup (fun k => X k ω) + 1
      intro hmem
      obtain ⟨k, hk, hpath⟩ := mem_iInter.mp hmem N
      change X r ω ≤ K at hrmem
      have hkr : k < r := by
        by_contra! h
        exact (not_le_of_gt (hpath r hr1 h)) hrmem
      have hsup : X k ω ≤ (Finset.Iic r).sup (fun k => X k ω) :=
        Finset.le_sup (f := fun k => X k ω) (Finset.mem_Iic.mpr hkr.le)
      change N ≤ X k ω at hk
      omega
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp hnever)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun N => (measurableSet_natHighExcursion X hX K N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  simpa only [B, Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

/-- Finite strict return makes fixed-start high-excursion probabilities vanish as time grows. -/
theorem tendsto_measureReal_highExcursion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → ℕ+)
    (hX : ∀ k, Measurable (X k)) (K : ℕ+)
    (hlow : ∀ᵐ ω ∂μ, returnTime X K ω ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ.real {ω | highExcursion X K (ε * n) ω}) atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℕ := fun k ω => (X k ω : ℕ)
  have hY : ∀ k, Measurable (Y k) := fun k =>
    (measurable_of_countable _).comp (hX k)
  have hlowY : ∀ᵐ ω ∂μ, hittingAfter Y (Iic (K : ℕ)) 1 ω ≠ ⊤ := by
    filter_upwards [hlow] with ω hω
    change hittingAfter (fun k ω => (X k ω : ℕ)) (Iic (K : ℕ)) 1 ω ≠ ⊤
    intro htop
    apply hω
    rw [ChainBasic.returnTime_eq_hittingAfter_nat, htop]
    rfl
  have hnat := tendsto_measureReal_natHighExcursion μ Y hY K hlowY
  have hceil (n : ℕ) : ε * n ≤ (chainHighLevel ε n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (ε * n)))
  have hlevel : Tendsto (chainHighLevel ε) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hreal : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hε
    filter_upwards [hreal.eventually_ge_atTop (b : ℝ)] with n hn
    exact_mod_cast hn.trans (hceil n)
  simpa only [Y, Function.comp_def, highExcursion_set] using hnat.comp hlevel

private theorem natHighExcursion_iff_highBeforeLow {Ω : Type*}
    (X : ℕ → Ω → ℕ) (K N : ℕ) (ω : Ω) (hstart : K < X 0 ω) :
    natHighExcursion X K N ω ↔ highBeforeLow X K N ω := by
  unfold highBeforeLow
  constructor
  · rintro ⟨k, hk, hpath⟩
    have hhi : hittingAfter X (Ici N) 0 ω ≤ (k : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le k) hk
    apply hhi.trans_lt
    apply lt_of_not_ge
    intro hl
    obtain ⟨j, hj, hlow⟩ := hittingAfter_le_iff.mp hl
    have hj1 : 1 ≤ j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      subst j
      exact (not_le_of_gt hstart) hlow
    exact (not_le_of_gt (hpath j hj1 hj.2)) hlow
  · intro h
    have htop : hittingAfter X (Ici N) 0 ω ≠ ⊤ := (h.trans_le le_top).ne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hmem := hittingAfter_mem_set_of_ne_top htop
    rw [← hk] at h hmem
    refine ⟨k, hmem, ?_⟩
    intro j hj1 hjk
    apply lt_of_not_ge
    intro hjlow
    have hl := hittingAfter_le_of_mem (u := X) (s := Iic K) (n := 0)
      (ω := ω) (i := j) (Nat.zero_le j) hjlow
    have hkj : (k : WithTop ℕ) < (j : WithTop ℕ) :=
      h.trans_le hl
    have : k < j := by exact_mod_cast hkj
    omega

private theorem measure_highExcursion_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {i : ℕ+}
    {X : ℕ → Ω → ℕ+} (hX : IsChain p i X μ) (K : ℕ+) (hKi : K < i)
    (ε : ℝ) (n : ℕ) :
    μ {ω | highExcursion X K (ε * n) ω} =
      canonicalChainMeasure (ChainBasic.natKernel p) i
        {x | highBeforeLow (fun k x => x k) K (chainHighLevel ε n) x} := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (ChainBasic.natKernel p) i :=
    ChainBasic.IsChain.map_nat_eq_canonical hX
  have hB : MeasurableSet {x : ℕ → ℕ |
      highBeforeLow (fun k x => x k) K (chainHighLevel ε n) x} := by
    simpa only [highBeforeLow] using
      (AbsorbedConvergenceAux.measurableSet_chain_crossing K (chainHighLevel ε n))
  rw [← hlaw, Measure.map_apply hY hB]
  apply measure_congr
  filter_upwards [hX.start] with ω hω
  apply propext
  change highExcursion X K (ε * n) ω ↔
    highBeforeLow (fun k x => x k) K (chainHighLevel ε n) (Y ω)
  rw [highExcursion_iff_natHighExcursion]
  apply natHighExcursion_iff_highBeforeLow
  rw [hω]
  exact hKi

private theorem measurableSet_chain_hittingAfter_ne_top (K m : ℕ) :
    MeasurableSet {x : ℕ → ℕ |
      hittingAfter (fun k x => x k) (Iic K) m x ≠ ⊤} := by
  have heq : {x : ℕ → ℕ | hittingAfter (fun k x => x k) (Iic K) m x ≠ ⊤} =
      ⋃ j ∈ Ici m, {x : ℕ → ℕ | x j ∈ Iic K} := by
    ext x
    simp only [mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, not_forall, not_not,
      mem_iUnion, mem_Ici, mem_Iic, exists_prop]
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun j _ => measurable_pi_apply j measurableSet_Iic

private theorem ae_canonical_hittingAfter_zero_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {K i : ℕ+}
    {X : ℕ → Ω → ℕ+} (hX : IsChain p i X μ) (hKi : K < i)
    (hlow : ∀ᵐ ω ∂μ, returnTime X K ω ≠ ⊤) :
    ∀ᵐ x ∂canonicalChainMeasure (ChainBasic.natKernel p) i,
      hittingAfter (fun k x => x k) (Iic (K : ℕ)) 0 x ≠ ⊤ := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (ChainBasic.natKernel p) i :=
    ChainBasic.IsChain.map_nat_eq_canonical hX
  have hstrict : ∀ᵐ ω ∂μ,
      hittingAfter (fun k ω => (X k ω : ℕ)) (Iic (K : ℕ)) (1 : ℕ) ω ≠ ⊤ := by
    filter_upwards [hlow] with ω hω
    intro htop
    apply hω
    rw [ChainBasic.returnTime_eq_hittingAfter_nat, htop]
    rfl
  have hone : ∀ᵐ x ∂canonicalChainMeasure (ChainBasic.natKernel p) i,
      hittingAfter (fun k x => x k) (Iic (K : ℕ)) 1 x ≠ ⊤ := by
    rw [← hlaw]
    exact (ae_map_iff hY.aemeasurable (measurableSet_chain_hittingAfter_ne_top K 1)).mpr hstrict
  filter_upwards [hone, FosterEstimates.ae_hittingAfter_zero_eq_one
    (ChainBasic.natKernel p) (K : ℕ) (i : ℕ) (by exact_mod_cast hKi)] with x hx heq
  rw [heq]
  exact hx

/-- Lemma 4.6: a uniform high-excursion bound for all sufficiently small initial states. -/
theorem lemma4_6_proof {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ} : Lemma4_6 p a Pi b σ γ μ X ν ξ := by
  intro hS hdrift β hβ htail K hacc β₀ hβ₀ hinterior hψ ε hε
  have hrec := (SelfSimilarMarkovChains.lemma4_1 hS hdrift β hβ htail K hacc).2.2
  have hmoment : ∀ᶠ n : ℕ+ in atTop, HasMoment p n β₀ :=
    (eventually_hasMoment hS.scale htail hβ).mono fun n hn =>
      hasMoment_mono hn hinterior.le hβ₀.le
  have hdriftneg : ∀ᶠ n : ℕ+ in atTop, powerDrift p a n β₀ < 0 :=
    (tendsto_powerDrift hS.scale hS.levyMeasure hS.a1 hS.a2 htail hβ₀
      hinterior).eventually_lt_const hψ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoment.and hdriftneg)
  let M : ℕ+ := max K N
  have hKM : K ≤ M := le_max_left _ _
  have hM (j : ℕ+) (hMj : M < j) : HasMoment p j β₀ ∧ powerDrift p a j β₀ ≤ 0 := by
    have hj := hN j ((le_max_right K N).trans hMj.le)
    exact ⟨hj.1, hj.2.le⟩
  have hint : ∀ j : ℕ, (M : ℕ) < j →
      Integrable (fun k : ℕ => (k : ℝ) ^ β₀) (ChainBasic.natKernel p j) := by
    intro j hj
    have hj0 : 0 < j := M.pos.trans hj
    let j' : ℕ+ := ⟨j, hj0⟩
    have hMj : M < j' := by exact_mod_cast hj
    exact ChainBasic.integrable_power_natKernel j' (hM j' hMj).1
  have hstep : ∀ j : ℕ, (M : ℕ) < j →
      ∫ k, (k : ℝ) ^ β₀ ∂ChainBasic.natKernel p j ≤ (j : ℝ) ^ β₀ := by
    intro j hj
    have hj0 : 0 < j := M.pos.trans hj
    let j' : ℕ+ := ⟨j, hj0⟩
    have hMj : M < j' := by exact_mod_cast hj
    exact ChainBasic.integral_power_natKernel_le j' (hS.scale.pos j hj0)
      (hM j' hMj).1 (hM j' hMj).2
  have hlow : ∀ j : ℕ, (K : ℕ) < j → j ≤ (M : ℕ) →
      ∀ᵐ x ∂canonicalChainMeasure (ChainBasic.natKernel p) j,
        hittingAfter (fun k x => x k) (Iic (K : ℕ)) 0 x ≠ ⊤ := by
    intro j hKj _
    have hj0 : 0 < j := K.pos.trans hKj
    let j' : ℕ+ := ⟨j, hj0⟩
    let _ := hS.prob j'
    apply ae_canonical_hittingAfter_zero_ne_top (hS.chain j') (by exact_mod_cast hKj)
    exact hrec j'
  have hbgw := eventually_measureReal_highBeforeLow_le_two_rpow
    (P := ChainBasic.natKernel p) (β := β₀) (η := ε) (K := (K : ℕ)) (M := (M : ℕ))
    hβ₀.le hε (by exact_mod_cast hKM) hint hstep hlow
  have hbound : 0 < 2 * ε ^ β₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hε β₀)
  have hfinite : {i : ℕ+ | i ≤ K}.Finite := by
    change ((fun i : ℕ+ => (i : ℕ)) ⁻¹' Iic (K : ℕ)).Finite
    exact (Set.finite_Iic _).preimage PNat.coe_injective.injOn
  have hlowStarts : ∀ᶠ n : ℕ in atTop, ∀ i ∈ {i : ℕ+ | i ≤ K},
      (μ i).real {ω | highExcursion (X i) K (ε * n) ω} ≤ 2 * ε ^ β₀ := by
    rw [hfinite.eventually_all]
    intro i _
    let _ := hS.prob i
    exact (tendsto_measureReal_highExcursion (μ i) (X i) (hS.chain i).measurable K
      (hrec i) hε).eventually_le_const hbound
  have hnat : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ+, (i : ℝ) ≤ ε ^ 2 * n →
      μ i {ω | highExcursion (X i) K (ε * n) ω} ≤ ENNReal.ofReal (2 * ε ^ β₀) := by
    filter_upwards [hbgw, hlowStarts] with n hn hln
    intro i hi
    let _ := hS.prob i
    have hr : (μ i).real {ω | highExcursion (X i) K (ε * n) ω} ≤ 2 * ε ^ β₀ := by
      by_cases hiK : i ≤ K
      · exact hln i hiK
      · have hKi : K < i := lt_of_not_ge hiK
        change (μ i {ω | highExcursion (X i) K (ε * n) ω}).toReal ≤ 2 * ε ^ β₀
        rw [measure_highExcursion_eq (hS.chain i) K hKi ε n]
        exact hn i.val i.pos (by exact_mod_cast hi)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hr
  have hval : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop :=
    PNat.tendsto_comp_val_iff.mpr tendsto_id
  change ∀ᶠ n : ℕ+ in atTop, ∀ i : ℕ+, (i : ℝ) ≤ ε ^ 2 * n →
    μ i {ω | highExcursion (X i) K (ε * (n : ℝ)) ω} ≤ ENNReal.ofReal (2 * ε ^ β₀)
  exact hval.eventually hnat

end SelfSimilarMarkovChains.Lemma4_6
