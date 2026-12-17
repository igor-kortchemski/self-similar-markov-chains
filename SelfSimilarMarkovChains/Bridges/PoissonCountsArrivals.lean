/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.PoissonCountsLaw

/-!
# Arrival times of Poisson clocks

The no-skipped-level estimate and the deterministic extraction of first hitting times are adapted
from the library `random-trees-lean`.
-/

open Filter MeasureTheory ProbabilityTheory Set Function
open BGW.Probability BGW.Probability.TimeChange
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace SelfSimilarMarkovChains


private theorem poisson_large_increment_le (r : ℝ≥0) :
    Po(ℝ, r).real (Ici 2) ≤ (r : ℝ) ^ 2 := by
  have he : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 2 = {0, 1} := by
    ext k
    simp only [mem_preimage, mem_Iio, mem_insert_iff, mem_singleton_iff]
    norm_cast
    omega
  have hmass : Po(ℝ, r).real (Iio 2) = Real.exp (-(r : ℝ)) * (1 + (r : ℝ)) := by
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iio, he,
      ← measureReal_def]
    change Po(r).real ({0} ∪ {1}) = _
    rw [measureReal_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
      poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    simp [mul_add]
  have h := measureReal_add_measureReal_compl (μ := Po(ℝ, r)) (s := Iio 2) measurableSet_Iio
  rw [compl_Iio, probReal_univ, hmass] at h
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r : ℝ)))
    (show 0 ≤ 1 + (r : ℝ) by positivity)
  nlinarith

private theorem exists_eq_between_integer_steps {f : ℕ → ℝ} {R k : ℕ}
    (h₀ : f 0 = 0) (hR : (k : ℝ) ≤ f R) (hnat : ∀ i, ∃ j : ℕ, f i = j)
    (hstep : ∀ i < R, f (i + 1) - f i < 2) :
    ∃ j ≤ R, f j = (k : ℝ) := by
  let p (j : ℕ) := (k : ℝ) ≤ f j
  have hex : ∃ j, p j := ⟨R, hR⟩
  let j := Nat.find hex
  have hj : j ≤ R := Nat.find_min' hex hR
  have hkj : (k : ℝ) ≤ f j := Nat.find_spec hex
  refine ⟨j, hj, ?_⟩
  by_cases h : j = 0
  · rw [h, h₀] at hkj ⊢
    exact (hkj.antisymm (Nat.cast_nonneg k)).symm
  · have hj' : j - 1 < j := by omega
    have hbefore : f (j - 1) < (k : ℝ) := lt_of_not_ge (Nat.find_min hex hj')
    have hlt := hstep (j - 1) (hj'.trans_le hj)
    rw [show j - 1 + 1 = j by omega] at hlt
    obtain ⟨u, hu⟩ := hnat (j - 1)
    obtain ⟨v, hv⟩ := hnat j
    rw [hu, hv] at hlt
    rw [hu] at hbefore
    rw [hv] at hkj ⊢
    norm_cast at hbefore hkj ⊢
    have hsucc : v < u + 2 := by exact_mod_cast (show (v : ℝ) < (u : ℝ) + 2 by linarith)
    omega

private theorem ae_clock_hits_every_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : Ω → ℝ → ℝ}
    (h₀ : ∀ ω, N ω 0 = 0) (hnat : ∀ ω t, ∃ j : ℕ, N ω t = j)
    (hlarge : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      μ.real {ω | 2 ≤ N ω t - N ω s} ≤ (t - s) ^ 2)
    (hdev : ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      μ.real {ω | ε < |N ω t - t|} ≤ t / ε ^ 2) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ N ω t = k := by
  have hunbounded : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ R : ℕ, (k : ℝ) ≤ N ω R := by
    rw [ae_all_iff]
    intro k
    apply ae_iff.mpr
    rw [← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have hlim : Tendsto (fun R : ℝ => 4 / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (4 : ℝ)
    apply ge_of_tendsto (hlim.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop (2 * k + 1)] with R hR
    have hR' : (2 * (k : ℝ) + 1) < R := by exact_mod_cast hR
    have hR₀ : 0 < (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (measureReal_mono
      (s₂ := {ω | (R : ℝ) / 2 < |N ω R - R|}) ?_).trans ?_
    · intro ω hω
      have h : N ω R < (k : ℝ) := lt_of_not_ge fun hh => hω ⟨R, hh⟩
      exact (by linarith : (R : ℝ) / 2 < - (N ω R - R)).trans_le (neg_le_abs _)
    · refine (hdev R ((R : ℝ) / 2) hR₀.le (half_pos hR₀)).trans_eq ?_
      change (R : ℝ) / ((R : ℝ) / 2) ^ 2 = 4 / (R : ℝ)
      field_simp
      ring
  have hgrid : ∀ᵐ ω ∂μ, ∀ R : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ i < q,
      N ω ((R : ℝ) * (i + 1) / q) - N ω ((R : ℝ) * i / q) < 2 := by
    rw [ae_all_iff]
    intro R
    apply ae_iff.mpr
    rw [← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have hlim : Tendsto (fun q : ℝ => (R : ℝ) ^ 2 / q) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul ((R : ℝ) ^ 2)
    apply ge_of_tendsto (hlim.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    let B (i : Fin q) := {ω | 2 ≤
      N ω ((R : ℝ) * ((i : ℕ) + 1) / q) - N ω ((R : ℝ) * (i : ℕ) / q)}
    have hsub : {ω | ¬∃ q : ℕ, 0 < q ∧ ∀ i < q,
        N ω ((R : ℝ) * (i + 1) / q) - N ω ((R : ℝ) * i / q) < 2} ⊆ ⋃ i, B i := by
      intro ω hω
      by_contra hn
      apply hω
      refine ⟨q, hq, fun i hi => lt_of_not_ge fun hb => hn (mem_iUnion.mpr ?_)⟩
      exact ⟨⟨i, hi⟩, hb⟩
    calc
      _ ≤ ∑ i : Fin q, μ.real (B i) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin q, ((R : ℝ) / q) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := hlarge ((R : ℝ) * (i : ℕ) / q) ((R : ℝ) * ((i : ℕ) + 1) / q)
          (by positivity) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg R)) hq'.le)
        have he : (R : ℝ) * ((i : ℕ) + 1) / q - (R : ℝ) * (i : ℕ) / q = (R : ℝ) / q :=
          by ring
        exact h.trans_eq (congrArg (· ^ (2 : ℕ)) he)
      _ = (R : ℝ) ^ 2 / q := by simp; field_simp
  filter_upwards [hunbounded, hgrid] with ω hR hq
  intro k
  obtain ⟨R, hRk⟩ := hR k
  obtain ⟨q, hq₀, hqR⟩ := hq R
  let f (i : ℕ) := N ω ((R : ℝ) * i / q)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hR' : (k : ℝ) ≤ f q := by simpa only [f, mul_div_cancel_right₀ _ hq'] using hRk
  obtain ⟨j, _, hj⟩ := exists_eq_between_integer_steps
    (f := f) (by simpa [f] using h₀ ω) hR' (fun _ => hnat _ _) (by simpa [f] using hqR)
  exact ⟨(R : ℝ) * j / q, by positivity, hj⟩

private theorem first_clock_level {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici 0))
    (hright : IsRightContinuous F) {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hk : F t = k) :
    ∃ s : ℝ, 0 ≤ s ∧ F s = k ∧ ∀ u ≥ 0, ((k : ℝ) ≤ F u ↔ s ≤ u) := by
  let A := {u : ℝ | 0 ≤ u ∧ (k : ℝ) ≤ F u}
  let s := sInf A
  have hAt : t ∈ A := ⟨ht, hk.ge⟩
  have hb : BddBelow A := ⟨0, fun _ hu => hu.1⟩
  have hs : 0 ≤ s := le_csInf ⟨_, hAt⟩ fun _ hu => hu.1
  have habove (u : ℝ) (hu : s < u) : (k : ℝ) ≤ F u := by
    obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hb ⟨t, hAt⟩).mp hu
    exact hv.2.trans (hmono hv.1 (hv.1.trans hvu.le) hvu.le)
  have hks : (k : ℝ) ≤ F s := by
    apply ge_of_tendsto (hright s)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact habove u hu
  have hst : s ≤ t := csInf_le hb hAt
  refine ⟨s, hs, hks.antisymm' ((hmono hs ht hst).trans_eq hk), ?_⟩
  intro u hu
  exact ⟨fun h => csInf_le hb ⟨hu, h⟩, fun h => hks.trans (hmono hs hu h)⟩

private theorem exists_clock_arrivalTimes {F : ℝ → ℝ}
    (hzero : F 0 = 0) (hmono : MonotoneOn F (Ici 0)) (hright : IsRightContinuous F)
    (hhits : ∀ k : ℕ, ∃ t ≥ 0, F t = k) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ StrictMono A ∧ (∀ k, F (A k) = k) ∧
      ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ F t ↔ A k ≤ t) := by
  classical
  have h (k : ℕ) : ∃ s : ℝ, 0 ≤ s ∧ F s = k ∧
      ∀ u ≥ 0, ((k : ℝ) ≤ F u ↔ s ≤ u) := by
    obtain ⟨t, ht, hk⟩ := hhits k
    exact first_clock_level hmono hright ht hk
  choose A hA₀ hAc hAl using h
  refine ⟨A, ((hAl 0 0 le_rfl).mp (by simp [hzero])).antisymm (hA₀ 0), ?_, hAc, hAl⟩
  intro i j hij
  apply lt_of_not_ge
  intro he
  have hf := hmono (hA₀ j) (hA₀ i) he
  rw [hAc, hAc] at hf
  exact (not_le_of_gt (by exact_mod_cast hij : (i : ℝ) < j)) hf

private theorem scaled_clock_arrivalTimes {N : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hzero : N 0 = 0) (hmono : Monotone N) (hright : IsRightContinuous N)
    (hhits : ∀ k : ℕ, ∃ t ≥ 0, N t = k) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ StrictMono A ∧ (∀ k, N (r * A k) = k) ∧
      ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ N (r * t) ↔ A k ≤ t) := by
  let F (t : ℝ) := N (r * t)
  have hFzero : F 0 = 0 := by simpa only [F, mul_zero] using hzero
  have hFmono : Monotone F := fun _ _ h => hmono (mul_le_mul_of_nonneg_left h hr.le)
  have hFright : IsRightContinuous F := by
    intro t
    have hc : Continuous (fun u : ℝ => r * u) := continuous_const.mul continuous_id
    have hm : MapsTo (fun u : ℝ => r * u) (Ioi t) (Ioi (r * t)) :=
      fun _ h => mul_lt_mul_of_pos_left h hr
    exact (hright (r * t)).comp hc.continuousAt.continuousWithinAt hm
  apply exists_clock_arrivalTimes hFzero (hFmono.monotoneOn _) hFright
  intro k
  obtain ⟨s, hs, hk⟩ := hhits k
  exact ⟨s / r, div_nonneg hs hr.le, by simpa only [F, mul_div_cancel₀ _ hr.ne'] using hk⟩

private theorem isProbabilityMeasure_of_isUnitPoissonClock
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℝ → ℝ}
    (hN : IsUnitPoissonClock μ N) : IsProbabilityMeasure μ := by
  have hm : Measurable (fun ω => N ω 0 - N ω 0) := by
    have hm₀ : Measurable (fun ω => N ω 0) :=
      hN.1.comp (measurable_id.prodMk measurable_const)
    exact hm₀.sub hm₀
  have hlaw := hN.2.2.2.2.2.2 (s := 0) (t := 0) le_rfl le_rfl
  have : IsProbabilityMeasure (μ.map (fun ω => N ω 0 - N ω 0)) := by rw [hlaw]; infer_instance
  exact Measure.isProbabilityMeasure_of_map hm.aemeasurable

private theorem ae_clock_has_every_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ t ≥ 0, N ω t = k := by
  have := isProbabilityMeasure_of_isUnitPoissonClock hN
  have hlarge (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      μ.real {ω | 2 ≤ N ω t - N ω s} ≤ (t - s) ^ 2 := by
    have hm : Measurable (fun ω => N ω t - N ω s) :=
      (hN.1.comp (measurable_id.prodMk measurable_const)).sub
        (hN.1.comp (measurable_id.prodMk measurable_const))
    have hmap := Measure.map_apply (μ := μ) hm (measurableSet_Ici (a := (2 : ℝ)))
    rw [hN.2.2.2.2.2.2 hs hst] at hmap
    change (μ ((fun ω => N ω t - N ω s) ⁻¹' Ici 2)).toReal ≤ _
    rw [← hmap]
    simpa only [measureReal_def, Real.coe_toNNReal _ (sub_nonneg.mpr hst)] using
      poisson_large_increment_le (t - s).toNNReal
  exact ae_clock_hits_every_count μ
    (fun ω => hN.2.2.2.1 ω 0 le_rfl) hN.2.2.2.2.1 hlarge
    (fun _ _ ht hε => measureReal_poissonClock_centered_deviation_le μ hN ht hε)

/-- A unit Poisson clock almost surely has strictly increasing, divergent scaled arrival times. -/
public theorem ae_exists_arrivals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N) :
    ∀ᵐ ω ∂μ, ∀ r > 0, ∃ A : ℕ → ℝ, A 0 = 0 ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ k : ℕ, N ω (r * A k) = k) ∧
      ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ N ω (r * t) ↔ A k ≤ t) := by
  filter_upwards [ae_clock_has_every_count hN] with ω hhits
  intro r hr
  obtain ⟨A, hzero, hstrict, hcount, hlevel⟩ := scaled_clock_arrivalTimes hr
    (hN.2.2.2.1 ω 0 le_rfl) (hN.2.2.1 ω) (hN.2.1 ω).1 hhits
  refine ⟨A, hzero, hstrict, ?_, hcount, hlevel⟩
  apply tendsto_atTop.2
  intro b
  let t := max b 0
  obtain ⟨n, hn⟩ := hN.2.2.2.2.1 ω (r * t)
  filter_upwards [eventually_gt_atTop n] with k hk
  have ht : 0 ≤ t := le_max_right _ _
  have hnot : ¬A k ≤ t := by
    intro hAk
    have hklevel := (hlevel k t ht).mpr hAk
    rw [hn] at hklevel
    exact (not_le_of_gt hk) (by exact_mod_cast hklevel)
  exact (le_max_left _ _).trans (lt_of_not_ge hnot).le

end SelfSimilarMarkovChains
