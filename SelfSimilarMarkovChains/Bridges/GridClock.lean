/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.JumpLaw
public import BGW.Probability.ExponentialSums

/-!
# Jump processes on the logarithmic lattice as chains with unit exponential clocks

The lattice point `state n j = log j - log n` encodes the integer `j` at scale `n`. We show that
a jump process with these rates and started at `0` is driven by an embedded chain `J` and
independent unit exponential clocks `E` (`GridClock.Source`, `IsJumpProcess.grid_source`), and
that after the clock change `GridClock.Source.timeChange_grid` the path equals `state n (J k)` on
the `k`-th partial-sum interval of the clocks (`IsJumpProcess.timeChange_grid`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

namespace GridClock

/-- The state corresponding to a positive integer in the logarithmic lattice. -/
@[expose] noncomputable def state (n j : ℕ+) : ℝ := Real.log j - Real.log n

/-- Exponentiating a lattice point recovers the rescaled integer. -/
theorem exp_state (n j : ℕ+) : Real.exp (state n j) = (j : ℝ) / n := by
  rw [state, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]

private theorem mul_exp_state (n j : ℕ+) : (n : ℝ) * Real.exp (state n j) = j := by
  rw [exp_state, mul_comm, div_mul_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

private theorem floor_state (n j : ℕ+) : ⌊(n : ℝ) * Real.exp (state n j)⌋₊ = j := by
  rw [mul_exp_state]
  exact Nat.floor_natCast _

private theorem state_injective (n : ℕ+) : Function.Injective (state n) := by
  intro j k h
  have he : (j : ℝ) = (k : ℝ) := by
    rw [← mul_exp_state n j, ← mul_exp_state n k, h]
  exact Subtype.ext (Nat.cast_injective he)

/-- The interpolated rate measure at a lattice state is the corresponding scaled row. -/
theorem jumpRates_state (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n j : ℕ+) :
    jumpRates p a n (state n j) = ENNReal.ofReal (a j) • jumpLaw p j := by
  rw [jumpRates, floor_state, mul_exp_state]
  simp [Int.fract_natCast, scaledJumpLaw, j.pos]
  rfl

/-- The total jump rate on the lattice is the nonnegative part of the corresponding scale. -/
theorem jumpRates_state_univ (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n j : ℕ+) :
    jumpRates p a n (state n j) univ = ENNReal.ofReal (a j) := by
  rw [jumpRates_state, Measure.smul_apply, smul_eq_mul, jumpLaw,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

/-- The embedded transition row, with absorption at states of zero jump rate. -/
@[expose] noncomputable def transition (p : ℕ+ → PMF ℕ+) (c : ℕ → ℝ) (j : ℕ+) : PMF ℕ+ :=
  if 0 < c j then p j else PMF.pure j

/-- A strictly positive scale leaves all embedded transition rows unchanged. -/
theorem transition_eq (p : ℕ+ → PMF ℕ+) {c : ℕ → ℝ} (hc : ∀ j : ℕ+, 0 < c j) :
    transition p c = p := by
  funext j
  simp [transition, hc j]

/-- The embedded transition law at a lattice point is the logarithmic image of its row. -/
theorem nextLaw_state (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n j : ℕ+) :
    nextLaw (jumpRates p a n) (state n j) = (transition p a j).toMeasure.map (state n) := by
  classical
  rw [nextLaw, jumpRates_state_univ]
  by_cases hj : 0 < a j
  · have hadd : Measurable (fun x : ℝ => state n j + x) := measurable_const.add measurable_id
    rw [ite_eq_right (ne_of_gt (ENNReal.ofReal_pos.mpr hj)), transition, ite_eq_left hj,
      jumpRates_state, Measure.map_smul _ hadd.aemeasurable, smul_smul,
      ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hj)) ENNReal.ofReal_ne_top,
      one_smul, jumpLaw, Measure.map_map hadd (measurable_of_countable _)]
    congr 1
    funext k
    unfold Function.comp state
    ring
  · rw [ite_eq_left (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj)), transition, ite_eq_right hj,
      PMF.toMeasure_pure, Measure.map_dirac' (measurable_of_countable _)]

/-- At positive rate the next-state law is the logarithmic image of the original row. -/
theorem nextLaw_state_of_pos (p : ℕ+ → PMF ℕ+) {a : ℕ → ℝ} (n j : ℕ+)
    (hj : 0 < a j) :
    nextLaw (jumpRates p a n) (state n j) = (p j).toMeasure.map (state n) := by
  rw [nextLaw_state, transition, ite_eq_left hj]

/-- At nonpositive rate the next-state law is concentrated at the current state. -/
theorem nextLaw_state_of_nonpos (p : ℕ+ → PMF ℕ+) {a : ℕ → ℝ} (n j : ℕ+)
    (hj : a j ≤ 0) :
    nextLaw (jumpRates p a n) (state n j) = Measure.dirac (state n j) := by
  rw [nextLaw_state, transition, ite_eq_right (not_lt.mpr hj), PMF.toMeasure_pure,
    Measure.map_dirac' (measurable_of_countable _)]

/-- The lattice jump times, allowing infinite holding times at zero rate. -/
@[expose] noncomputable def jumpTimes (c : ℕ → ℝ) (J : ℕ → ℕ+) (E : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, ENNReal.ofReal (E i) / ENNReal.ofReal (c (J i))

/-- The path agrees with the embedded chain on holding intervals and is at the cemetery after
accumulation. -/
@[expose] def Follows (c : ℕ → ℝ) (n : ℕ+) (J : ℕ → ℕ+) (E : ℕ → ℝ) (l : ℝ≥0 → EReal) : Prop :=
  ∀ t : ℝ≥0,
    (∀ k, jumpTimes c J E k ≤ t → (t : ℝ≥0∞) < jumpTimes c J E (k + 1) →
      l t = (state n (J k) : EReal)) ∧
    ((∀ k, jumpTimes c J E k ≤ t) → l t = ⊤)

/-- An embedded lattice chain and independent exponential clocks realizing the given process. -/
structure Source {Ω : Type*} [MeasurableSpace Ω] (p : ℕ+ → PMF ℕ+) (c : ℕ → ℝ)
    (n : ℕ+) (J : ℕ → Ω → ℕ+) (E : ℕ → Ω → ℝ) (L : ℝ≥0 → Ω → EReal) (μ : Measure Ω) :
    Prop where
  chain : IsChain (transition p c) n J μ
  measurable_clock : ∀ k, Measurable (E k)
  clock_law : ∀ k, μ.map (E k) = expMeasure 1
  indep_clock : iIndepFun E μ
  indep : IndepFun (fun ω k => J k ω) (fun ω k => E k ω) μ
  follows : ∀ᵐ ω ∂μ, Follows c n (fun k => J k ω) (fun k => E k ω) (fun t => L t ω)

/-- At strictly positive rates the source chain has the original rows. -/
theorem Source.chain_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ+ → PMF ℕ+} {c : ℕ → ℝ} {n : ℕ+} {J : ℕ → Ω → ℕ+} {E : ℕ → Ω → ℝ}
    {L : ℝ≥0 → Ω → EReal} {μ : Measure Ω} (h : Source p c n J E L μ)
    (hc : ∀ j : ℕ+, 0 < c j) : IsChain p n J μ := by
  simpa only [transition_eq p hc] using h.chain

private noncomputable def decode (n : ℕ+) (z : ℝ) : ℕ+ :=
  open Classical in
  if h : ∃ j, state n j = z then Classical.choose h else n

private theorem decode_state (n j : ℕ+) : decode n (state n j) = j := by
  classical
  unfold decode
  rw [dite_eq_left (show ∃ k, state n k = state n j from ⟨j, rfl⟩)]
  exact state_injective n (Classical.choose_spec (show ∃ k, state n k = state n j from ⟨j, rfl⟩))

private theorem measurable_decode (n : ℕ+) : Measurable (decode n) := by
  classical
  apply measurable_to_countable' (f := decode n)
  intro j
  have he (z : ℝ) : decode n z = j ↔ z = state n j ∨
      (z ∉ range (state n) ∧ n = j) := by
    by_cases hz : ∃ k, state n k = z
    · obtain ⟨k, rfl⟩ := hz
      simp [decode_state, (state_injective n).eq_iff]
    · have hne : z ≠ state n j := fun h => hz ⟨j, h.symm⟩
      simp [decode, hz, hne, mem_range]
  have hs : {z | decode n z = j} =
      {state n j} ∪ ((range (state n))ᶜ ∩ {z | n = j}) := by
    ext z
    exact he z
  change MeasurableSet {z | decode n z = j}
  rw [hs]
  exact (measurableSet_singleton _).union
    ((countable_range _).measurableSet.compl.inter (MeasurableSet.const _))

end GridClock

open GridClock (state transition jumpTimes Source)

/-- Every lattice-started jump process admits a lattice chain and independent unit clocks. -/
theorem IsJumpProcess.grid_source {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ+ → PMF ℕ+} {c : ℕ → ℝ} {n : ℕ+}
    {L : ℝ≥0 → Ω → EReal} (hL : IsJumpProcess (jumpRates p c n) 0 L μ) :
    ∃ (J : ℕ → Ω → ℕ+) (E : ℕ → Ω → ℝ), Source p c n J E L μ := by
  classical
  obtain ⟨Z, E, hZ, hE, hzero, hstep, hclock, hindClock, hind, hpath⟩ := hL.exists_states
  let G := range (state n)
  have hG : MeasurableSet G := (countable_range _).measurableSet
  have hzero' : state n n = 0 := sub_self _
  have hsupport (k : ℕ) : ∀ᵐ ω ∂μ, Z k ω ∈ G := by
    induction k with
    | zero =>
        filter_upwards [hzero] with ω hω
        exact ⟨n, hzero'.trans hω.symm⟩
    | succ k ih =>
        have hmass : μ {ω | Z (k + 1) ω ∈ Gᶜ} = 0 := by
          have h := hstep k univ Gᶜ MeasurableSet.univ hG.compl
          simp only [mem_univ, ofPred_true, univ_inter, Measure.restrict_univ] at h
          rw [h]
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [ih] with ω hω
          obtain ⟨j, hj⟩ := hω
          rw [← hj, GridClock.nextLaw_state,
            Measure.map_apply (measurable_of_countable _) hG.compl]
          have hpre : state n ⁻¹' Gᶜ = ∅ := by
            ext z
            simp [G]
          rw [hpre, measure_empty]
          rfl
        simpa only [mem_ofPred_eq, mem_compl_iff, not_not] using
          (measure_eq_zero_iff_ae_notMem.mp hmass)
  let J (k : ℕ) (ω : Ω) : ℕ+ := GridClock.decode n (Z k ω)
  have hJ (k : ℕ) : Measurable (J k) := (GridClock.measurable_decode n).comp (hZ k)
  have hencode : ∀ᵐ ω ∂μ, ∀ k, state n (J k ω) = Z k ω := by
    filter_upwards [ae_all_iff.mpr hsupport] with ω hω k
    obtain ⟨j, hj⟩ := hω k
    rw [show J k ω = j by dsimp [J]; rw [← hj, GridClock.decode_state], hj]
  refine ⟨J, E, ?_, hE, hclock, hindClock, ?_, ?_⟩
  · refine ⟨hJ, ?_, ?_⟩
    · filter_upwards [hzero] with ω hω
      dsimp [J]
      rw [hω, ← hzero', GridClock.decode_state]
    · intro k x
      let A : Set (Iic k → ℝ) := {fun i : Iic k => state n (x i)}
      let B : Set ℝ := {state n (x (k + 1))}
      let past : Set Ω := {ω | (fun i : Iic k => Z i ω) ∈ A}
      let joint : Set Ω := past ∩ {ω | Z (k + 1) ω ∈ B}
      have hpast : past =ᵐ[μ] {ω | ∀ i ≤ k, J i ω = x i} := by
        filter_upwards [hencode] with ω hω
        change ((fun i : Iic k => Z i ω) ∈ A) = _
        simp only [A, mem_singleton_iff, funext_iff, ← hω, (GridClock.state_injective n).eq_iff]
        exact propext ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.property⟩
      have hjoint : joint =ᵐ[μ] {ω | ∀ i ≤ k + 1, J i ω = x i} := by
        filter_upwards [hpast, hencode] with ω hp hω
        change (ω ∈ past ∧ Z (k + 1) ω ∈ B) = _
        simp only [hp, B, mem_singleton_iff, ← hω, (GridClock.state_injective n).eq_iff]
        exact propext ⟨fun h i hi => (Nat.le_succ_iff_eq_or_le.mp hi).elim
          (fun e => e.symm ▸ h.2) (h.1 i), fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩⟩
      have hmA : MeasurableSet A := measurableSet_singleton _
      have hmB : MeasurableSet B := measurableSet_singleton _
      have hmpast : MeasurableSet past := (Measurable.of_eval fun i : Iic k => hZ i) hmA
      have hrow :
          nextLaw (jumpRates p c n) (state n (x k)) B = transition p c (x k) (x (k + 1)) := by
        rw [GridClock.nextLaw_state, Measure.map_apply (measurable_of_countable _) hmB]
        have hpre : state n ⁻¹' B = {x (k + 1)} := by
          ext j
          simp [B, (GridClock.state_injective n).eq_iff]
        rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have hconst : ∀ ω ∈ past, nextLaw (jumpRates p c n) (Z k ω) B =
          transition p c (x k) (x (k + 1)) := by
        intro ω hω
        have hEq : (fun i : Iic k => Z i ω) = fun i : Iic k => state n (x i) :=
          mem_singleton_iff.mp hω
        have hk := congrFun hEq (⟨k, mem_Iic.mpr le_rfl⟩ : Iic k)
        change Z k ω = state n (x k) at hk
        rw [hk, hrow]
      rw [← measure_congr hjoint, ← measure_congr hpast]
      change μ joint = _
      rw [show μ joint = ∫⁻ ω in past, nextLaw (jumpRates p c n) (Z k ω) B ∂μ from
        hstep k A B hmA hmB, setLIntegral_congr_fun hmpast hconst, lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
  · exact hind.comp (Measurable.of_eval fun k =>
      (GridClock.measurable_decode n).comp (measurable_pi_apply k)) measurable_id
  · filter_upwards [hencode] with ω hω
    have htimes (k : ℕ) : jumpTime (jumpRates p c n) Z E k ω =
        jumpTimes c (fun i => J i ω) (fun i => E i ω) k := by
      unfold jumpTime jumpTimes
      exact Finset.sum_congr rfl fun i _ => by rw [← hω i, GridClock.jumpRates_state_univ]
    intro t
    refine ⟨?_, ?_⟩
    · intro k hk hk'
      rw [← htimes] at hk hk'
      change L t ω = (state n (J k ω) : EReal)
      rw [(hpath ω t).1 k hk hk', hω]
    · intro ht
      exact (hpath ω t).2 (fun k => htimes k ▸ ht k)


namespace GridClock

/-- On the lattice the clock integrand is the ratio of the two scale values. -/
theorem relativeRate_state (a : ℕ → ℝ) (n j : ℕ+) :
    relativeRate a n (state n j : EReal) = ENNReal.ofReal (a j / a n) := by
  rw [relativeRate, EReal.toReal_coe, floor_state]

/-- A holding interval retains its lattice state after the clock change, even if the jump times
have a finite accumulation point. -/
theorem timeChange_grid_path {a : ℕ → ℝ} {n : ℕ+} {J : ℕ → ℕ+} {E : ℕ → ℝ}
    {l : ℝ≥0 → EReal} (ha : ∀ j : ℕ+, 0 < a j) (hE : ∀ i, 0 < E i)
    (hl : Follows a n J E l) (k : ℕ) (t : ℝ≥0)
    (hleft : (∑ i ∈ Finset.range k, E i) ≤ a n * t)
    (hright : a n * t < ∑ i ∈ Finset.range (k + 1), E i) :
    l (timeChange a n l t) = (state n (J k) : EReal) := by
  let S (i : ℕ) : ℝ≥0 := ⟨∑ j ∈ Finset.range i, E j / a (J j),
    Finset.sum_nonneg fun j _ => (div_pos (hE j) (ha _)).le⟩
  let T (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, E j
  let A (u : ℝ≥0) : ℝ≥0∞ :=
    ∫⁻ s in Ioc 0 (u : ℝ), relativeRate a n (l s.toNNReal)
  have hS (i : ℕ) : (S i : ℝ≥0∞) = jumpTimes a J E i := by
    rw [ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal (∑ j ∈ Finset.range i, E j / a (J j)) = _
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => (div_pos (hE j) (ha _)).le]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_div_of_pos (ha _)
  have hSsucc (i : ℕ) : (S (i + 1) : ℝ) = S i + E i / a (J i) := Finset.sum_range_succ ..
  have hTsucc (i : ℕ) : T (i + 1) = T i + E i := Finset.sum_range_succ ..
  have hSle (i : ℕ) : S i ≤ S (i + 1) := by
    change (S i : ℝ) ≤ (S (i + 1) : ℝ)
    rw [hSsucc]
    exact le_add_of_nonneg_right (div_pos (hE i) (ha _)).le
  have hTnonneg (i : ℕ) : 0 ≤ T i := Finset.sum_nonneg fun j _ => (hE j).le
  have hAmono : Monotone A := by
    intro u v huv
    exact lintegral_mono_set (Ioc_subset_Ioc_right (show (u : ℝ) ≤ v from huv))
  have hinc (i : ℕ) (u : ℝ≥0) (hu : S i ≤ u) (hu' : u ≤ S (i + 1)) :
      A u = A (S i) + ENNReal.ofReal (((u : ℝ) - S i) * (a (J i) / a n)) := by
    have hvol :
        (∫⁻ s in Ioc (S i : ℝ) (u : ℝ), relativeRate a n (l s.toNNReal)) =
          ENNReal.ofReal (((u : ℝ) - S i) * (a (J i) / a n)) := by
      rw [← restrict_Ico_eq_restrict_Ioc]
      calc
        _ = ∫⁻ _ in Ico (S i : ℝ) (u : ℝ), ENNReal.ofReal (a (J i) / a n) := by
          apply setLIntegral_congr_fun measurableSet_Ico
          intro s hs
          have hs0 : 0 ≤ s := (S i).2.trans hs.1
          have hsa : S i ≤ s.toNNReal := by
            change (S i : ℝ) ≤ (s.toNNReal : ℝ)
            rw [Real.toNNReal_of_nonneg hs0]
            exact hs.1
          have hsb : s.toNNReal < S (i + 1) := by
            change (s.toNNReal : ℝ) < (S (i + 1) : ℝ)
            rw [Real.toNNReal_of_nonneg hs0]
            exact hs.2.trans_le hu'
          change relativeRate a n (l s.toNNReal) = _
          rw [(hl s.toNNReal).1 i (by rw [← hS]; exact ENNReal.coe_le_coe.mpr hsa)
            (by rw [← hS]; exact ENNReal.coe_lt_coe.mpr hsb), relativeRate_state]
        _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, mul_comm,
            ENNReal.ofReal_mul (sub_nonneg.mpr (show (S i : ℝ) ≤ u from hu))]
    have hsplit := Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ S i from (S i).2)
      (show (S i : ℝ) ≤ u from hu)
    dsimp only [A]
    conv_lhs => rw [← hsplit]
    rw [lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hvol]
  have hAk (i : ℕ) : A (S i) = ENNReal.ofReal (T i / a n) := by
    induction i with
    | zero =>
        have hSzero : S 0 = 0 := Subtype.ext (Finset.sum_range_zero (fun j => E j / a (J j)))
        simp [A, hSzero, T]
    | succ i ih =>
        rw [hinc i (S (i + 1)) (hSle i) le_rfl, ih, hSsucc, hTsucc]
        have hprod : ((S i : ℝ) + E i / a (J i) - S i) * (a (J i) / a n) =
            E i / a n := by
          rw [add_sub_cancel_left]
          field_simp [(ha (J i)).ne']
        rw [hprod, ← ENNReal.ofReal_add (div_nonneg (hTnonneg i) (ha n).le)
          (div_pos (hE i) (ha n)).le, add_div]
  have hformula (u : ℝ≥0) (hu : S k ≤ u) (hu' : u ≤ S (k + 1)) :
      A u = ENNReal.ofReal (T k / a n + ((u : ℝ) - S k) * (a (J k) / a n)) := by
    rw [hinc k u hu hu', hAk, ENNReal.ofReal_add (div_nonneg (hTnonneg k) (ha n).le)
      (mul_nonneg (sub_nonneg.mpr (show (S k : ℝ) ≤ u from hu))
        (div_pos (ha _) (ha _)).le)]
  let d : ℝ := (a n * (t : ℝ) - T k) / a (J k)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hleft) (ha _).le
  let r : ℝ≥0 := ⟨S k + d, add_nonneg (S k).2 hd⟩
  have hr₀ : S k ≤ r := le_add_of_nonneg_right hd
  have hr₁ : r < S (k + 1) := by
    change (S k : ℝ) + d < (S (k + 1) : ℝ)
    rw [hSsucc, add_lt_add_iff_left]
    apply (div_lt_div_iff_of_pos_right (ha (J k))).2
    change a n * (t : ℝ) - T k < E k
    change a n * (t : ℝ) < T (k + 1) at hright
    rw [hTsucc] at hright
    linarith
  have hval : T k / a n + ((r : ℝ) - S k) * (a (J k) / a n) = t := by
    change T k / a n + ((S k : ℝ) + d - S k) * (a (J k) / a n) = (t : ℝ)
    rw [add_sub_cancel_left]
    dsimp only [d]
    field_simp [(ha (J k)).ne', (ha n).ne']
    ring
  have hAr : A r = (t : ℝ≥0∞) := by
    rw [hformula r hr₀ hr₁.le, hval]
    simp
  let D : Set ℝ≥0 := {u | (t : ℝ≥0∞) < A u}
  have hwitness (v : ℝ≥0) (hv : r < v) : ∃ u ∈ D, u < v := by
    obtain ⟨u, hru, huv⟩ := exists_between (lt_min hv hr₁)
    refine ⟨u, ?_, huv.trans_le (min_le_left _ _)⟩
    change (t : ℝ≥0∞) < A u
    rw [hformula u (hr₀.trans hru.le) (huv.le.trans (min_le_right _ _))]
    -- The clock is strictly increasing on the holding interval.
    have hlt : T k / a n + ((r : ℝ) - S k) * (a (J k) / a n) <
        T k / a n + ((u : ℝ) - S k) * (a (J k) / a n) := by
      gcongr
      exact div_pos (ha _) (ha _)
    rw [ENNReal.coe_nnreal_eq, ← hval]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by rw [hval]; exact t.2)).mpr hlt
  have hr : timeChange a n l t = r := by
    change sInf D = r
    apply le_antisymm
    · by_contra! h
      obtain ⟨u, hu, hlu⟩ := hwitness (sInf D) h
      exact (not_lt_of_ge (csInf_le (OrderBot.bddBelow D) hu)) hlu
    · obtain ⟨u, hu, _⟩ := hwitness (S (k + 1)) hr₁
      apply le_csInf ⟨u, hu⟩
      intro v hv
      by_contra! h
      exact (not_lt_of_ge ((hAmono h.le).trans_eq hAr)) hv
  rw [hr]
  exact (hl r).1 k (by rw [← hS]; exact ENNReal.coe_le_coe.mpr hr₀)
    (by rw [← hS]; exact ENNReal.coe_lt_coe.mpr hr₁)

/-- At positive rates the time-changed path uses the unscaled exponential partial sums,
simultaneously at all times. -/
theorem Source.timeChange_grid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {n : ℕ+}
    {J : ℕ → Ω → ℕ+} {E : ℕ → Ω → ℝ} {L : ℝ≥0 → Ω → EReal}
    (h : Source p a n J E L μ) (ha : IsScale γ a) :
    ∀ᵐ ω ∂μ,
      (∀ k (t : ℝ≥0), (∑ i ∈ Finset.range k, E i ω) ≤ a n * t →
        a n * t < (∑ i ∈ Finset.range (k + 1), E i ω) →
        L (timeChange a n (fun s => L s ω) t) ω = (state n (J k ω) : EReal)) ∧
      (∀ t : ℝ≥0, ∃ k, (∑ i ∈ Finset.range k, E i ω) ≤ a n * t ∧
        a n * t < (∑ i ∈ Finset.range (k + 1), E i ω)) := by
  classical
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro hs
    have hlim := hs.tendsto_atTop_zero
    simp only [inv_one] at hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  have hpos := BGW.Probability.ae_forall_pos_of_exponential μ E (fun _ => 1)
    h.measurable_clock h.clock_law
  have hdiv := BGW.Probability.ae_tendsto_sum_atTop_of_iIndepFun_exponential μ E (fun _ => 1)
    h.measurable_clock h.indep_clock h.clock_law (fun _ => one_pos) hnot
  have ha' (j : ℕ+) : 0 < a j := ha.pos j j.pos
  filter_upwards [h.follows, hpos, hdiv] with ω hω hE hsum
  refine ⟨fun k t => timeChange_grid_path ha' hE hω k t, ?_⟩
  intro t
  let T (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, E i ω
  have ht : ∃ k, a n * (t : ℝ) < T (k + 1) := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_atTop.1 hsum (a n * (t : ℝ) + 1))
    exact ⟨m, (lt_add_one _).trans_le (hm (m + 1) (Nat.le_succ m))⟩
  refine ⟨Nat.find ht, ?_, Nat.find_spec ht⟩
  change T (Nat.find ht) ≤ a n * (t : ℝ)
  cases hk : Nat.find ht with
  | zero => exact mul_nonneg (ha' n).le t.2
  | succ k =>
      exact le_of_not_gt (Nat.find_min ht (by omega : k < Nat.find ht))

/-- At every time the transformed path is finite, and exponentiating gives the rescaled state. -/
theorem Source.timeChange_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {n : ℕ+}
    {J : ℕ → Ω → ℕ+} {E : ℕ → Ω → ℝ} {L : ℝ≥0 → Ω → EReal}
    (h : Source p a n J E L μ) (ha : IsScale γ a) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      L (timeChange a n (fun s => L s ω) t) ω ≠ ⊤ ∧
      ∀ k, (∑ i ∈ Finset.range k, E i ω) ≤ a n * t →
        a n * t < (∑ i ∈ Finset.range (k + 1), E i ω) →
        Real.exp (L (timeChange a n (fun s => L s ω) t) ω).toReal = (J k ω : ℝ) / n := by
  filter_upwards [h.timeChange_grid ha] with ω hω t
  obtain ⟨k, hk, hk'⟩ := hω.2 t
  refine ⟨?_, fun j hj hj' => ?_⟩
  · rw [hω.1 k t hk hk']
    exact EReal.coe_ne_top _
  · rw [hω.1 j t hj hj', EReal.toReal_coe, exp_state]

end GridClock

/-- Every lattice-started jump process admits a source giving the time-changed path at all times. -/
theorem IsJumpProcess.timeChange_grid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {n : ℕ+}
    {L : ℝ≥0 → Ω → EReal} (hL : IsJumpProcess (jumpRates p a n) 0 L μ)
    (ha : IsScale γ a) :
    ∃ (J : ℕ → Ω → ℕ+) (E : ℕ → Ω → ℝ), Source p a n J E L μ ∧ IsChain p n J μ ∧
      ∀ᵐ ω ∂μ,
        (∀ k (t : ℝ≥0), (∑ i ∈ Finset.range k, E i ω) ≤ a n * t →
          a n * t < (∑ i ∈ Finset.range (k + 1), E i ω) →
          L (timeChange a n (fun s => L s ω) t) ω = (state n (J k ω) : EReal)) ∧
        (∀ t : ℝ≥0, ∃ k, (∑ i ∈ Finset.range k, E i ω) ≤ a n * t ∧
          a n * t < (∑ i ∈ Finset.range (k + 1), E i ω)) := by
  obtain ⟨J, E, h⟩ := hL.grid_source
  exact ⟨J, E, h, h.chain_of_pos (fun j => ha.pos j j.pos), h.timeChange_grid ha⟩

end SelfSimilarMarkovChains
