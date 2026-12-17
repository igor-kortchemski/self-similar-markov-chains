/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Auxiliary
public import BGW.Probability.ExponentialSums
public import BGW.Probability.RealWalk
public import BGW.Probability.TimeChange.AbsorptionTimeConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# Counts of exponential arrivals

The canonical-product calculations and deterministic arrival-time arguments are adapted from the
library `random-trees-lean`. They are repeated here because the corresponding library declarations
are private to its Lamperti-assembly modules.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace SelfSimilarMarkovChains

/-- The `k`-th arrival associated with a sequence of gaps. -/
@[expose] noncomputable def arrival (z : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, z i

/-- Gaps are good when they are positive and their arrival times diverge. -/
@[expose] def GoodGaps (z : ℕ → ℝ) : Prop := (∀ i, 0 < z i) ∧ Tendsto (arrival z) atTop atTop

private noncomputable def arrivalIndex (A : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, t < A (k + 1) then Nat.find h else 0

private theorem arrivalIndex_eq_iff {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) (t : ℝ) (k : ℕ) :
    arrivalIndex A t = k ↔ (k = 0 ∨ A k ≤ t) ∧ t < A (k + 1) := by
  classical
  have hex : ∃ k : ℕ, t < A (k + 1) := by
    obtain ⟨j, hj⟩ := (hdiv.eventually_gt_atTop t).exists
    exact ⟨j, hj.trans (hA (Nat.lt_succ_self j))⟩
  rw [arrivalIndex, dite_eq_left hex]
  constructor
  · rintro rfl
    refine ⟨?_, Nat.find_spec hex⟩
    by_cases h : Nat.find hex = 0
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hc => by
        have hlt : Nat.find hex - 1 < Nat.find hex := by omega
        rcases Nat.find_min hex hlt with hn
        apply hn
        rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega])
  · rintro ⟨h₁, h₂⟩
    have hle := Nat.find_min' hex h₂
    by_contra hne
    have hlt : Nat.find hex < k := lt_of_le_of_ne hle hne
    have htk := Nat.find_spec hex
    rcases h₁ with rfl | hk
    · omega
    exact (htk.trans_le ((hA.monotone (Nat.succ_le_of_lt hlt)).trans hk)).false

private theorem measurable_arrivalIndex {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → ℕ → ℝ} {u : Ω → ℝ} (hA : ∀ k, Measurable (fun ω => A ω k))
    (hu : Measurable u) (hm : ∀ ω, StrictMono (A ω))
    (hdiv : ∀ ω, Tendsto (A ω) atTop atTop) :
    Measurable (fun ω => arrivalIndex (A ω) (u ω)) := by
  apply measurable_to_countable'
  intro k
  have heq : (fun ω => arrivalIndex (A ω) (u ω)) ⁻¹' {k} =
      {ω | k = 0 ∨ A ω k ≤ u ω} ∩ {ω | u ω < A ω (k + 1)} := by
    ext ω
    exact arrivalIndex_eq_iff (hm ω) (hdiv ω) (u ω) k
  rw [heq]
  have h₂ : MeasurableSet {ω | u ω < A ω (k + 1)} := measurableSet_lt hu (hA _)
  by_cases hk : k = 0
  · simpa only [hk, true_or, ofPred_true, univ_inter] using h₂
  · simpa only [hk, false_or] using (measurableSet_le (hA k) hu).inter h₂

private theorem isCadlag_arrivalIndex_comp {T E : Type*} [LinearOrder T]
    [TopologicalSpace T] [TopologicalSpace E] {u : T → ℝ}
    (hu : Continuous u) (hu' : StrictMono u) {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) (v : ℕ → E) :
    IsCadlag (fun t => v (arrivalIndex A (u t))) := by
  constructor
  · intro t
    let k := arrivalIndex A (u t)
    obtain ⟨hl, hr⟩ := (arrivalIndex_eq_iff hA hdiv (u t) k).mp rfl
    have he : ∀ᶠ s in 𝓝[>] t, arrivalIndex A (u s) = k := by
      have hI : ∀ᶠ s in 𝓝[>] t, u s < A (k + 1) :=
        (hu.continuousAt.tendsto.eventually (Iio_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hI] with s hs hsr
      apply (arrivalIndex_eq_iff hA hdiv (u s) k).mpr
      exact ⟨hl.imp_right fun h => h.trans (hu'.monotone (le_of_lt hs)), hsr⟩
    exact tendsto_const_nhds.congr' (he.mono fun _ hs => congrArg v hs.symm)
  · intro t
    let k := arrivalIndex A (u t)
    obtain ⟨hl, hr⟩ := (arrivalIndex_eq_iff hA hdiv (u t) k).mp rfl
    by_cases he : k = 0 ∨ A k < u t
    · refine ⟨v k, tendsto_const_nhds.congr' ?_⟩
      have hh : ∀ᶠ s in 𝓝[<] t, k = 0 ∨ A k ≤ u s := by
        rcases he with h | h
        · exact Eventually.of_forall fun _ => Or.inl h
        · exact ((hu.continuousAt.tendsto.eventually (Ioi_mem_nhds h)).filter_mono
            nhdsWithin_le_nhds).mono fun _ hs => Or.inr hs.le
      filter_upwards [self_mem_nhdsWithin, hh] with s hs hsl
      exact congrArg v ((arrivalIndex_eq_iff hA hdiv (u s) k).mpr
        ⟨hsl, (hu' hs).trans hr⟩).symm
    · have hk₀ : k ≠ 0 := fun h => he (Or.inl h)
      have hkt : A k = u t :=
        (hl.resolve_left hk₀).antisymm (le_of_not_gt (fun h => he (Or.inr h)))
      have hk : k - 1 + 1 = k := by omega
      have hleft : A (k - 1) < u t := (hA (by omega : k - 1 < k)).trans_eq hkt
      refine ⟨v (k - 1), tendsto_const_nhds.congr' ?_⟩
      have hI : ∀ᶠ s in 𝓝[<] t, A (k - 1) < u s :=
        (hu.continuousAt.tendsto.eventually (Ioi_mem_nhds hleft)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hI] with s hs hsl
      exact congrArg v ((arrivalIndex_eq_iff hA hdiv (u s) (k - 1)).mpr
        ⟨Or.inr hsl.le, (hu' hs).trans_eq (hkt.symm.trans (congrArg A hk.symm))⟩).symm

private theorem monotone_arrivalIndex {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) : Monotone (arrivalIndex A) := by
  intro s t hst
  by_contra! h
  obtain ⟨hs, _⟩ := (arrivalIndex_eq_iff hA hdiv s (arrivalIndex A s)).mp rfl
  obtain ⟨_, ht⟩ := (arrivalIndex_eq_iff hA hdiv t (arrivalIndex A t)).mp rfl
  have hs' := hs.resolve_left (by omega)
  exact (ht.trans_le ((hA.monotone (Nat.succ_le_of_lt h)).trans (hs'.trans hst))).false

private theorem measurable_arrival (k : ℕ) : Measurable (fun z : ℕ → ℝ => arrival z k) := by
  unfold arrival
  fun_prop

private theorem measurableSet_goodGaps : MeasurableSet {z : ℕ → ℝ | GoodGaps z} := by
  have heq : {z : ℕ → ℝ | GoodGaps z} = (⋂ i : ℕ, {z : ℕ → ℝ | 0 < z i}) ∩
      ⋂ m : ℕ, ⋃ n : ℕ, ⋂ k : ℕ, if n ≤ k then
        {z | (m : ℝ) ≤ arrival z k} else univ := by
    ext z
    simp only [GoodGaps, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      and_congr_right_iff]
    intro _
    constructor
    · intro ht m
      obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_atTop.mp ht (m : ℝ))
      refine ⟨n, fun k => ?_⟩
      split_ifs with h
      · exact hn k h
      · exact trivial
    · intro h
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨m, hm⟩ := exists_nat_ge b
      obtain ⟨n, hn⟩ := h m
      exact eventually_atTop.mpr
        ⟨n, fun k hk => hm.trans (by simpa only [ite_eq_left hk, mem_ofPred_eq] using hn k)⟩
  rw [heq]
  refine (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun k => ?_
  split_ifs
  · exact measurableSet_le measurable_const (measurable_arrival k)
  · exact MeasurableSet.univ

private noncomputable def regularGaps (z : ℕ → ℝ) : ℕ → ℝ := by
  classical
  exact if GoodGaps z then z else fun _ => 1

private theorem measurable_regularGaps : Measurable regularGaps := by
  classical
  exact measurable_id.ite measurableSet_goodGaps measurable_const

private theorem regularGaps_good (z : ℕ → ℝ) : GoodGaps (regularGaps z) := by
  classical
  by_cases hz : GoodGaps z
  · simpa only [regularGaps, ite_eq_left hz] using hz
  · rw [regularGaps, ite_eq_right hz]
    refine ⟨fun _ => one_pos, ?_⟩
    change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ)) atTop atTop
    simpa [arrival] using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

private theorem strictMono_arrival_of_pos {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) :
    StrictMono (arrival z) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold arrival
  rw [Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (hz k)

/-- The right-continuous number of arrivals by time `t`, regularized on bad gap sequences. -/
noncomputable def expCount (z : ℕ → ℝ) (t : ℝ) : ℕ :=
  arrivalIndex (arrival (regularGaps z)) t

/-- The exponential count is jointly measurable in the gaps and the time. -/
theorem measurable_expCount :
    Measurable (fun p : (ℕ → ℝ) × ℝ => expCount p.1 p.2) :=
  measurable_arrivalIndex
    (fun k => (measurable_arrival k).comp (measurable_regularGaps.comp measurable_fst))
    measurable_snd
    (fun p => strictMono_arrival_of_pos (regularGaps_good p.1).1)
    (fun p => (regularGaps_good p.1).2)

/-- The exponential count is nondecreasing in time. -/
theorem monotone_expCount (z : ℕ → ℝ) : Monotone (expCount z) :=
  monotone_arrivalIndex (strictMono_arrival_of_pos (regularGaps_good z).1)
    (regularGaps_good z).2

/-- The exponential count vanishes at nonpositive times. -/
theorem expCount_nonpos (z : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) : expCount z t = 0 := by
  apply (arrivalIndex_eq_iff (strictMono_arrival_of_pos (regularGaps_good z).1)
    (regularGaps_good z).2 t 0).mpr
  refine ⟨Or.inl rfl, ht.trans_lt ?_⟩
  simpa [arrival] using (regularGaps_good z).1 0

/-- The exponential count at time zero is zero. -/
@[simp] theorem expCount_zero (z : ℕ → ℝ) : expCount z 0 = 0 := expCount_nonpos z le_rfl

/-- The exponential count has càdlàg real-valued paths. -/
theorem isCadlag_expCount (z : ℕ → ℝ) : IsCadlag (fun t => (expCount z t : ℝ)) :=
  isCadlag_arrivalIndex_comp continuous_id strictMono_id
    (strictMono_arrival_of_pos (regularGaps_good z).1) (regularGaps_good z).2 Nat.cast

/-- On good gaps, attaining at least `k` arrivals is equivalent to passing the `k`-th arrival. -/
theorem le_expCount_iff {z : ℕ → ℝ} (hz : GoodGaps z) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    k ≤ expCount z t ↔ arrival z k ≤ t := by
  have hreg : regularGaps z = z := by classical simp [regularGaps, hz]
  rw [expCount, hreg]
  have hi := (arrivalIndex_eq_iff (strictMono_arrival_of_pos hz.1) hz.2 t
    (arrivalIndex (arrival z) t)).mp rfl
  constructor
  · intro h
    apply ((strictMono_arrival_of_pos hz.1).monotone h).trans
    rcases hi.1 with hzero | hlo
    · simpa only [hzero, arrival, Finset.range_zero, Finset.sum_empty] using ht
    · exact hlo
  · intro h
    by_contra! hlt
    exact hi.2.not_ge (((strictMono_arrival_of_pos hz.1).monotone
      (Nat.succ_le_of_lt hlt)).trans h)

/-- On good gaps and at a nonnegative time, the count identifies its adjacent arrival times. -/
theorem expCount_eq_iff {z : ℕ → ℝ} (hz : GoodGaps z) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    expCount z t = k ↔ arrival z k ≤ t ∧ t < arrival z (k + 1) := by
  have hreg : regularGaps z = z := by classical simp [regularGaps, hz]
  rw [expCount, hreg, arrivalIndex_eq_iff (strictMono_arrival_of_pos hz.1) hz.2]
  refine and_congr_left' ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · simpa [arrival] using ht
  · exact h

end SelfSimilarMarkovChains
