/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.GridClock
public import SelfSimilarMarkovChains.Bridges.ChainLaw
public import SelfSimilarMarkovChains.Bridges.JumpLaw
public import SelfSimilarMarkovChains.Bridges.LevyLaw
public import SelfSimilarMarkovChains.Bridges.Clock
public import SelfSimilarMarkovChains.Estimates.SmallFoster
public import SelfSimilarMarkovChains.Convergence.PoissonFloor
public import SelfSimilarMarkovChains.Proofs.Lemma4_8Rate
public import SelfSimilarMarkovChains.Proofs.Lemma4_8Sum
public import SelfSimilarMarkovChains.Proofs.Lemma4_8Transfer
public import SelfSimilarMarkovChains.Proofs.Theorem3_i
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxStopped

/-!
# Helpers for the proof of Lemma 4.8

The truncated logarithmic paths converge on compact time intervals. The integral of the relative
rate is at least the exponential clock at a fixed time, up to a small error, and at most the sum of
the exponential clocks of the embedded chain before its entrance in `{1, …, M}`, divided by the
scale. The embedded chain satisfies the assumptions of Theorem 3(i), which gives the limit of the
Laplace transform of its entrance time, and the joint convergence follows.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains.Lemma4_8

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}
  {Θ : ℕ+ → Type} [∀ n, MeasurableSpace (Θ n)] {P : ∀ n, Measure (Θ n)}
  [∀ n, IsProbabilityMeasure (P n)] {L : ∀ n, ℝ≥0 → Θ n → EReal}

private theorem truncatedScale_nonneg (ha : IsScale γ a) (M : ℕ+) (j : ℕ) :
    0 ≤ truncatedScale a M j := by
  unfold truncatedScale
  split_ifs with hj
  · exact le_rfl
  · exact (ha.pos j (by have := M.pos; omega)).le

private theorem clean_truncatedScale (M : ℕ+) :
    cleanScale (truncatedScale a M) = stoppedLampertiRate (cleanScale a) M := by
  funext j
  by_cases hj : (M : ℕ) < j
  · have hj0 : j ≠ 0 := by omega
    simp [cleanScale, truncatedScale, hj0, not_le_of_gt hj, hj]
  · have hj' := le_of_not_gt hj
    by_cases hj0 : j = 0 <;> simp [cleanScale, truncatedScale, hj0, hj']

private theorem levyLocalLaw_stopped (d : LogJumpGeneratorData) (hd : validLevyData d)
    (M : ℕ) (x : ℝ) :
    levyLocalLaw (stoppedRateData d M) x = levyLocalLaw d x := by
  apply levyLocalLaw_unique d hd
  exact levyLocalLaw_spec (stoppedRateData d M) hd x

/-- The truncated logarithmic paths are nonexplosive and converge on every fixed raw horizon. -/
theorem truncated_raw_convergence (ha : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) [IsProbabilityMeasure ν]
    (hξ : IsLevy σ b Pi ξ ν) (M : ℕ+)
    (hL : ∀ n, IsJumpProcess (jumpRates p (truncatedScale a M) n) 0 (L n) (P n)) :
    (∀ n, ∀ᵐ ω ∂P n, ∀ t, L n t ω ≠ ⊤) ∧
    ∃ Y : ∀ n, Θ n → DLoc, (∀ n, Measurable (Y n)) ∧
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, (Y n ω).1 t = (L n t ω).toReal) ∧
      ∀ T : ℝ≥0, Tendsto
        (fun n : ℕ+ => ProbabilityMeasure.map (⟨P n, inferInstance⟩ : ProbabilityMeasure (Θ n))
          (fun ω => DLoc.restrict T (Y n ω))) atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => DLoc.restrict T (levyPath hξ 0 ω)))) := by
  let d := generatorData p (cleanScale a) Pi b σ
  let ds := stoppedRateData d M
  have hd : ds.Valid := valid_stoppedRateData d (valid_generatorData ha hPi) M
  have h1 : scaledJumpRatioVagueConvergence ds :=
    scaledJumpRatioVagueConvergence_stopped d hA1.generatorData M
  have h2 : scaledTruncatedLogJumpMomentsConverge ds :=
    scaledTruncatedLogJumpMomentsConverge_stopped d hA2.generatorData M
  have hq (n : ℕ+) : jumpRates p (truncatedScale a M) n = interpJumpMeasure ds n := by
    rw [jumpRates_eq_interpJumpMeasure_of_nonneg (truncatedScale_nonneg ha M),
      clean_truncatedScale]
    rfl
  have hlocal (n : ℕ+) := (hL n).localLaw (hq n) hd h1 h2
  choose Y hY hYeq hYlaw using fun n => (hlocal n).2
  refine ⟨fun n => (hlocal n).1, Y, hY, hYeq, ?_⟩
  let Z := levyPath hξ 0
  have hZ : Measurable Z := measurable_levyPath hξ 0
  have hZlaw : ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') Z =
      levyLocalLaw ds 0 := by
    rw [levyLocalLaw_stopped d (validLevyData_generatorData hPi)]
    exact hξ.localLaw hPi 0
  intro T
  have hT := tendstoOnFixedHorizonRestrictions_localProcessLaw_levyLocalLaw ds hd h1 h2 0 T
  have hT' : Tendsto (fun n : ℕ+ =>
      (localProcessLaw ds hd h1 h2 n.val 0).map (DLoc.restrict T)) atTop
      (𝓝 ((levyLocalLaw ds 0).map (DLoc.restrict T))) :=
    PNat.tendsto_comp_val_iff.mpr hT
  have hs (n : ℕ+) : ProbabilityMeasure.map (⟨P n, inferInstance⟩ : ProbabilityMeasure (Θ n))
      (fun ω => DLoc.restrict T (Y n ω)) =
        (localProcessLaw ds hd h1 h2 n.val 0).map (DLoc.restrict T) := by
    rw [← hYlaw n]
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (DLoc.measurable_restrict T) (hY n)).symm
  have hz : ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
      (fun ω => DLoc.restrict T (Z ω)) = (levyLocalLaw ds 0).map (DLoc.restrict T) := by
    rw [← hZlaw]
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (DLoc.measurable_restrict T) hZ).symm
  exact hz ▸ hT'.congr (fun n => (hs n).symm)

/-! ## The embedded chain -/

private theorem eventually_lt_index (M : ℕ+) : ∀ᶠ n : ℕ+ in atTop, M < n :=
  (eventually_ge_atTop (M + 1)).mono fun _ hn => PNat.add_one_le_iff.mp hn

private theorem truncatedScale_of_lt (a : ℕ → ℝ) {M j : ℕ+} (hj : M < j) :
    truncatedScale a M j = a j := by
  simp [truncatedScale, hj]

private theorem truncatedScale_of_le (a : ℕ → ℝ) {M j : ℕ+} (hj : j ≤ M) :
    truncatedScale a M j = 0 := by
  simp [truncatedScale, hj]

/-- Above the truncation level the rows of the embedded chain are the original ones. -/
theorem transition_truncatedScale (ha : IsScale γ a) {M j : ℕ+} (hj : M < j) :
    GridClock.transition p (truncatedScale a M) j = p j := by
  have h : 0 < truncatedScale a M j := by
    rw [truncatedScale_of_lt a hj]
    exact ha.pos j j.pos
  rw [GridClock.transition, ite_eq_left h]

private theorem eventually_jumpLaw_transition (p : ℕ+ → PMF ℕ+) (ha : IsScale γ a) (M : ℕ+) :
    ∀ᶠ n : ℕ+ in atTop,
      jumpLaw p n = jumpLaw (GridClock.transition p (truncatedScale a M)) n := by
  filter_upwards [eventually_lt_index M] with n hn
  rw [jumpLaw, jumpLaw, transition_truncatedScale ha hn]

private theorem accessible_transition (ha : IsScale γ a) {M : ℕ+} (hacc : Accessible p M) :
    Accessible (GridClock.transition p (truncatedScale a M)) M := by
  classical
  intro n
  obtain ⟨k, x, h0, hk, hstep⟩ := hacc n
  have hex : ∃ k, x k ≤ M := ⟨k, hk⟩
  refine ⟨Nat.find hex, x, h0, Nat.find_spec hex, fun i hi => ?_⟩
  rw [transition_truncatedScale ha (lt_of_not_ge (Nat.find_min hex hi))]
  exact hstep i (hi.trans_le (Nat.find_min' hex hk))

private theorem setting_transition (ha : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) [IsProbabilityMeasure ν] (hξ : IsLevy σ b Pi ξ ν)
    (M : ℕ+) {J : ∀ n, ℕ → Θ n → ℕ+}
    (hJ : ∀ n, IsChain (GridClock.transition p (truncatedScale a M)) n (J n) (P n)) :
    Setting (GridClock.transition p (truncatedScale a M)) a Pi b σ γ P J ν ξ where
  scale := ha
  levyMeasure := hPi
  a1 f hf h0 := (hA1 f hf h0).congr'
    ((eventually_jumpLaw_transition p ha M).mono fun n hn => by simp only [hn])
  a2 := ⟨hA2.1.congr' ((eventually_jumpLaw_transition p ha M).mono fun n hn => by simp only [hn]),
    hA2.2.congr' ((eventually_jumpLaw_transition p ha M).mono fun n hn => by simp only [hn])⟩
  prob := inferInstance
  chain := hJ
  prob_limit := inferInstance
  levy := hξ

private theorem a3_transition (ha : IsScale γ a) (M : ℕ+) (hA3 : A3 p a) :
    A3 (GridClock.transition p (truncatedScale a M)) a := by
  obtain ⟨β, hβ, h⟩ := hA3
  refine ⟨β, hβ, ?_⟩
  unfold UpwardTailBound at h ⊢
  refine (limsup_congr ?_).trans_lt h
  filter_upwards [eventually_jumpLaw_transition p ha M] with n hn
  rw [hn]

private theorem toReal_toENNReal_eq_toNat (m : ℕ∞) : (m : ℝ≥0∞).toReal = (m.toNat : ℝ) := by
  cases m <;> simp

private theorem measurable_lintegral_rate {W : Type*} [MeasurableSpace W] {X : W → DLoc}
    (hX : Measurable X) (c : ℕ → ℝ) (n : ℕ+) :
    Measurable fun ω => ∫⁻ s in Ioi (0 : ℝ), relativeRate c n ((X ω).1 s.toNNReal : EReal) := by
  have h1 : Measurable fun q : W × ℝ => (X q.1).1 q.2.toNNReal :=
    DLoc.measurable_eval₂.comp
      ((hX.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd))
  have h2 : Measurable fun y : ℝ => relativeRate c n (y : EReal) := by
    simp only [relativeRate, EReal.toReal_coe]
    exact (((measurable_of_countable c).comp (Nat.measurable_floor.comp
      (Real.measurable_exp.const_mul (n : ℝ)))).div_const _).ennreal_ofReal
  exact (h2.comp h1).lintegral_prod_right'

/-- **Lemma 4.8**. -/
theorem lemma4_8_proof : Lemma4_8 p a Pi b σ γ ν ξ := by
  intro ha hPi hA1 hA2 hA3 hν hξ hdrift M hacc Θ _ P _ L hL α
  obtain ⟨hfinL, Y, hY, hYeq, hconv⟩ := truncated_raw_convergence ha hPi hA1 hA2 hξ M hL
  choose J E hsrc using fun n => (hL n).grid_source
  obtain ⟨hret, hlife, hjoint⟩ := Theorem3_i.theorem3_i_proof
    (setting_transition ha hPi hA1 hA2 hξ M fun n => (hsrc n).chain) (a3_transition ha M hA3)
    hdrift M (accessible_transition ha hacc)
  have hapos (n : ℕ+) : 0 < a n := ha.pos n n.pos
  let T (n : ℕ+) (ω : Θ n) : ℕ := (returnTime (J n) M ω).toNat
  have hE (n : ℕ+) : ∀ᵐ ω ∂P n, ∀ i, 0 < E n i ω :=
    BGW.Probability.ae_forall_pos_of_exponential (P n) (E n) (fun _ => 1)
      (hsrc n).measurable_clock (hsrc n).clock_law
  -- The total clock is at most the sum of the exponential clocks before the entrance time.
  have hbound (n : ℕ+) (hn : M < n) : ∀ᵐ ω ∂P n,
      α n ω ≤ ENNReal.ofReal ((∑ i ∈ Finset.range (T n ω), E n i ω) / a n) := by
    filter_upwards [(hsrc n).follows, hE n, hret n, (hsrc n).chain.start] with ω hf hp hr h0
    obtain ⟨-, hlow, hhigh⟩ := returnTime_toNat_spec hr
    have hcn : truncatedScale a M n = a n := truncatedScale_of_lt a hn
    have h := lintegral_relativeRate_le_sum (T := T n ω) hp hf (hcn ▸ hapos n) (fun i hi => ?_)
      (truncatedScale_of_le a hlow)
    · rw [hcn] at h
      exact h
    · have hi' : M < J n i ω := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [h0]
          exact hn
        · exact hhigh i hi0 hi
      rw [truncatedScale_of_lt a hi']
      exact hapos _
  have hαfin (n : ℕ+) : ∀ᵐ ω ∂P n, α n ω ≠ ⊤ := by
    rcases le_or_gt n M with hn | hn
    · refine ae_of_all _ fun ω => ?_
      have h0 : truncatedScale a M n = 0 := truncatedScale_of_le a hn
      simp [α, relativeRate, h0]
    · filter_upwards [hbound n hn] with ω hω
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω
  -- The total clock as a measurable functional of the path.
  let I (n : ℕ+) (ω : Θ n) : ℝ≥0∞ :=
    ∫⁻ s in Ioi (0 : ℝ), relativeRate (truncatedScale a M) n ((Y n ω).1 s.toNNReal : EReal)
  let S (n : ℕ+) (ω : Θ n) : ℝ := (I n ω).toReal
  have hS (n : ℕ+) : Measurable (S n) :=
    (measurable_lintegral_rate (hY n) (truncatedScale a M) n).ennreal_toReal
  have hαI (n : ℕ+) : ∀ᵐ ω ∂P n, α n ω = I n ω := by
    filter_upwards [hYeq n] with ω hω
    simp only [α, I, relativeRate, EReal.toReal_coe, hω]
  let G (n : ℕ+) : Set (Θ n) := {ω | I n ω ≠ ⊤}
  have hG (n : ℕ+) : P n (G n)ᶜ = 0 := by
    have h : ∀ᵐ ω ∂P n, I n ω ≠ ⊤ := by
      filter_upwards [hαI n, hαfin n] with ω h1 h2
      exact h1 ▸ h2
    exact ae_iff.mp h
  have hZval (ω : Ω') : (levyPath hξ 0 ω).1 = fun t => ξ t ω := levyPath_zero_val hξ ω
  -- The Laplace transform of the rescaled entrance time.
  let c (n : ℕ+) : ℝ := ∫ ω, Real.exp (-((T n ω : ℝ) / a n)) ∂P n
  have hc : Tendsto c atTop
      (𝓝 (∫ ω, Real.exp (-(lifetime γ (levyPath hξ 0 ω).1).toReal) ∂ν)) := by
    have hbd (s : ℝ) : ‖Real.exp (-|s|)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg s))
    have h := hjoint.snd (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s : ℝ => Real.exp (-|s|)) (Real.continuous_exp.comp continuous_abs.neg) 1 hbd)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, toReal_toENNReal_eq_toNat,
      abs_of_nonneg ENNReal.toReal_nonneg] at h
    simp only [hZval]
    refine h.congr fun n => integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ (T n ω : ℝ) / a n := div_nonneg (Nat.cast_nonneg _) (hapos n).le
    change Real.exp (-|(T n ω : ℝ) / a n|) = Real.exp (-((T n ω : ℝ) / a n))
    rw [abs_of_nonneg h0]
  have hcS : ∀ᶠ n in atTop, c n ≤ ∫ ω, Real.exp (-S n ω) ∂P n := by
    filter_upwards [eventually_lt_index M] with n hn
    have hτ : Measurable fun x : ℕ → ℕ+ =>
        (returnTime (fun k (x : ℕ → ℕ+) => x k) M x).toNat :=
      (measurable_of_countable fun m : ℕ∞ => m.toNat).comp
        (measurable_returnTime (fun k => measurable_pi_apply k) M)
    have hTm : Measurable (T n) := hτ.comp (Measurable.of_eval (hsrc n).chain.measurable)
    have hind : IndepFun (T n) (fun ω k => E n k ω) (P n) :=
      (hsrc n).indep.comp hτ measurable_id
    refine (integral_exp_neg_index_le (hsrc n).measurable_clock (hsrc n).clock_law
      (hsrc n).indep_clock hTm hind (hapos n)).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le)
      (integrable_exp_neg (hS n) fun ω => ENNReal.toReal_nonneg) ?_
    filter_upwards [hbound n hn, hαI n, hE n] with ω h1 h2 h3
    refine Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_le_of_le_ofReal ?_ (h2 ▸ h1)))
    exact div_nonneg (Finset.sum_nonneg fun i _ => (h3 i).le) (hapos n).le
  have hmain := tendstoInLawJoint_of_clock_le (γ := γ) (μ := P) (ν := ν) (S := S) (G := G) hY
    (measurable_levyPath hξ 0) hS (fun n ω => ENNReal.toReal_nonneg) hG
    (hlife.mono fun ω hω => by rw [hZval]; exact hω) hconv
    (fun U n z x hn hz hx ε hε => ?_) hc hcS
  · refine ⟨fun n => (hfinL n).and (hαfin n), hlife, ?_⟩
    refine (tendstoInLawJoint_congr_ae (fun n => ?_) (fun n => ?_)
      (ae_of_all _ fun ω => hZval ω) (ae_of_all _ fun ω => by rw [hZval])).1 hmain
    · filter_upwards [hYeq n] with ω hω
      exact funext hω
    · filter_upwards [hαI n] with ω hω
      exact congrArg ENNReal.toReal hω.symm
  · obtain ⟨R, hR, hb⟩ := exists_bound_of_tendsto_restrict hx
    filter_upwards [hb, hn.eventually (eventually_clock_le_lintegral_rate ha M U hR hε)]
      with j h1 h2
    have h3 := h2 (Y (n j) (z j)) h1
    have hne : I (n j) (z j) ≠ ⊤ := hz j
    change _ ≤ I (n j) (z j) + _ at h3
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hε.le)).mp h3

end SelfSimilarMarkovChains.Lemma4_8
