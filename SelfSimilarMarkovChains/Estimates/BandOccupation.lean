/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.ChainLaw
public import BGW.Probability.TimeChange.ChainFosterDriftAuxEntrance
public import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended

/-! # Occupation of a finite band before absorption -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

private noncomputable def absorption (K : ℕ+) (w : ℕ → ℕ) : WithTop ℕ :=
  hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 0 w

private def bandEvent (K : ℕ+) (M k : ℕ) : Set (ℕ → ℕ) :=
  {w | (k : WithTop ℕ) < absorption K w ∧ w k ∈ Ioc (K : ℕ) M}

private def hitWithin (K : ℕ+) (L : ℕ) : Set (ℕ → ℕ) :=
  {w | ∃ k ≤ L, w k ∈ Iic (K : ℕ)}

private theorem measurableSet_bandEvent (K : ℕ+) (M k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] (bandEvent K M k) := by
  have hstop := BGW.Probability.TimeChange.AbsorbedConvergenceAux.isStoppingTime_chain_hit
    (B := Iic (K : ℕ))
  have hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
      {w | (k : WithTop ℕ) < absorption K w} := by
    exact (hstop.measurableSet_le k).compl.congr (by ext w; simp [absorption])
  exact hs.inter
    ((BGW.Probability.TimeChange.AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable
      (t := Ioc (K : ℕ) M) MeasurableSet.of_discrete)

private theorem measurableSet_bandEvent' (K : ℕ+) (M k : ℕ) : MeasurableSet (bandEvent K M k) :=
  (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _ (measurableSet_bandEvent K M k)

private theorem measurableSet_hitWithin (K : ℕ+) (L : ℕ) : MeasurableSet (hitWithin K L) := by
  rw [show hitWithin K L = ⋃ k : Fin (L + 1),
      (fun w : ℕ → ℕ => w k) ⁻¹' Iic (K : ℕ) by
    ext w
    simp only [hitWithin, mem_ofPred_eq, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨k, hk, hw⟩ => ⟨⟨k, by omega⟩, hw⟩,
      fun ⟨⟨k, hk⟩, hw⟩ => ⟨k, by omega, hw⟩⟩]
  exact MeasurableSet.iUnion fun k => measurable_pi_apply (k : ℕ) MeasurableSet.of_discrete

private theorem hitWithin_mono {K : ℕ+} {L L' : ℕ} (h : L ≤ L') :
    hitWithin K L ⊆ hitWithin K L' := by
  rintro w ⟨k, hk, hw⟩
  exact ⟨k, hk.trans h, hw⟩

private theorem exists_uniform_band_access {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) :
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ Ioc (K : ℕ) M,
      δ ≤ (canonicalChainMeasure (chainKernel p) j).real (hitWithin K L) := by
  classical
  let r (j : ℕ) : ℕ := if hj : 1 ≤ j then Classical.choose
    (haccess.bounded_canonical j hj) else 0
  have hr (j : ℕ) (hj : 1 ≤ j) : 0 <
      (canonicalChainMeasure (chainKernel p) j).real (hitWithin K (r j)) := by
    change 0 < (canonicalChainMeasure (chainKernel p) j).real
      (hitWithin K (if hj : 1 ≤ j then Classical.choose
        (haccess.bounded_canonical j hj) else 0))
    split
    · exact Classical.choose_spec (haccess.bounded_canonical j hj)
    · contradiction
  let S := Finset.Ioc (K : ℕ) M
  let L := ∑ j ∈ S, r j
  let δ := ∏ j ∈ S, (canonicalChainMeasure (chainKernel p) j).real (hitWithin K L)
  have hrL (j : ℕ) (hj : j ∈ S) : 0 <
      (canonicalChainMeasure (chainKernel p) j).real (hitWithin K L) := by
    have hj' := Finset.mem_Ioc.mp hj
    have hrj : r j ≤ L := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
    exact (hr j (by omega)).trans_le (measureReal_mono (hitWithin_mono hrj))
  refine ⟨L, δ, Finset.prod_pos hrL, fun j hj => ?_⟩
  have hle : ∏ l ∈ S, (canonicalChainMeasure (chainKernel p) l).real (hitWithin K L) ≤
      ∏ l ∈ {j}, (canonicalChainMeasure (chainKernel p) l).real (hitWithin K L) := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.singleton_subset_iff.mpr (show j ∈ S by exact Finset.mem_Ioc.mpr hj))
    · intro l hl
      exact ENNReal.toReal_nonneg
    · intro l hl _
      exact measureReal_le_one
  simpa only [Finset.prod_singleton] using hle


private def exitEvent (K : ℕ+) (L t : ℕ) : Set (ℕ → ℕ) :=
  {w | (t : WithTop ℕ) < absorption K w ∧ absorption K w ≤ (t + L : ℕ)}

private theorem measurableSet_exitEvent (K : ℕ+) (L t : ℕ) :
    MeasurableSet (exitEvent K L t) := by
  have hstop := BGW.Probability.TimeChange.AbsorbedConvergenceAux.isStoppingTime_chain_hit
    (B := Iic (K : ℕ))
  have h₁ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) t]
      {w | (t : WithTop ℕ) < absorption K w} :=
    (hstop.measurableSet_le t).compl.congr (by ext w; simp [absorption])
  have h₂ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) (t + L)]
      {w | absorption K w ≤ (t + L : ℕ)} := hstop.measurableSet_le (t + L)
  exact ((Filtration.piLE (X := fun _ : ℕ => ℕ)).le t _ h₁).inter
    ((Filtration.piLE (X := fun _ : ℕ => ℕ)).le (t + L) _ h₂)

private theorem band_mul_le_exit {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M L t i : ℕ}
    {δ : ℝ}
    (haccess : ∀ j ∈ Ioc (K : ℕ) M,
      δ ≤ (canonicalChainMeasure (chainKernel p) j).real (hitWithin K L)) :
    ENNReal.ofReal δ * canonicalChainMeasure (chainKernel p) i (bandEvent K M t) ≤
      canonicalChainMeasure (chainKernel p) i (exitEvent K L t) := by
  classical
  let μ := canonicalChainMeasure (chainKernel p) i
  let A (j : ℕ) := bandEvent K M t ∩ {w : ℕ → ℕ | w t = j}
  let shift (w : ℕ → ℕ) (k : ℕ) := w (t + k)
  let R (j : ℕ) := A j ∩ shift ⁻¹' hitWithin K L
  have hA (j : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) t] (A j) :=
    (measurableSet_bandEvent K M t).inter
      ((BGW.Probability.TimeChange.AbsorbedConvergenceAux.stronglyAdapted_chain t).measurable
        (measurableSet_singleton j))
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro j l hjl
    exact disjoint_left.mpr fun _ hw hw' => hjl (hw.2.symm.trans hw'.2)
  have hRdisj : Pairwise (Function.onFun Disjoint R) := by
    intro j l hjl
    exact (hdisj hjl).mono inter_subset_left inter_subset_left
  have hcover : (⋃ j, A j) = bandEvent K M t := by
    ext w
    exact ⟨fun hw => (mem_iUnion.mp hw).choose_spec.1,
      fun hw => mem_iUnion.mpr ⟨w t, hw, rfl⟩⟩
  have hstep (j : ℕ) : ENNReal.ofReal δ * μ (A j) ≤ μ (R j) := by
    by_cases hj : j ∈ Ioc (K : ℕ) M
    · have hfactor : μ (R j) =
          μ (A j) * canonicalChainMeasure (chainKernel p) j (hitWithin K L) :=
        Lamperti.canonicalChain_shift_inter_of_measurable i t j (hA j)
          (fun _ hw => hw.2) (measurableSet_hitWithin K L)
      rw [hfactor, mul_comm (ENNReal.ofReal δ)]
      apply mul_le_mul_right
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (haccess j hj)
    · have hAempty : A j = ∅ := by
        ext w
        exact ⟨fun hw => hj (hw.2 ▸ hw.1.2), by simp⟩
      simp [hAempty, R]
  have hexit : (⋃ j, R j) ⊆ exitEvent K L t := by
    intro w hw
    obtain ⟨j, hwj⟩ := mem_iUnion.mp hw
    refine ⟨hwj.1.1.1, ?_⟩
    obtain ⟨k, hk, hwk⟩ := hwj.2
    apply hittingAfter_le_iff.mpr
    refine ⟨t + k, ⟨by simp, ?_⟩, hwk⟩
    exact_mod_cast (show t + k ≤ t + L by omega)
  calc
    _ = ∑' j, ENNReal.ofReal δ * μ (A j) := by
      rw [← hcover, measure_iUnion hdisj (fun j =>
        (Filtration.piLE (X := fun _ : ℕ => ℕ)).le t _ (hA j)), ENNReal.tsum_mul_left]
    _ ≤ ∑' j, μ (R j) := ENNReal.tsum_le_tsum hstep
    _ = μ (⋃ j, R j) := (measure_iUnion hRdisj (fun j =>
      ((Filtration.piLE (X := fun _ : ℕ => ℕ)).le t _ (hA j)).inter
        ((measurableSet_hitWithin K L).preimage (Measurable.of_eval
          fun k => measurable_pi_apply (t + k))))).symm
    _ ≤ _ := measure_mono hexit


private theorem tsum_exit_indicator_le (K : ℕ+) (L : ℕ) (w : ℕ → ℕ) :
    ∑' t : ℕ, (exitEvent K L t).indicator (fun _ => (1 : ℝ≥0∞)) w ≤ (L : ℝ≥0∞) := by
  classical
  by_cases hfin : absorption K w = ⊤
  · have hzero (t : ℕ) : (exitEvent K L t).indicator (fun _ => (1 : ℝ≥0∞)) w = 0 := by
      apply Set.indicator_of_notMem
      simp [exitEvent, hfin]
    simp [hzero]
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    let S := Finset.Ico (m - L) m
    calc
      _ = ∑ t ∈ S, (exitEvent K L t).indicator (fun _ => (1 : ℝ≥0∞)) w := by
        apply tsum_eq_sum
        intro t ht
        apply Set.indicator_of_notMem
        intro hw
        have hlt : t < m := by
          have h := hw.1
          rw [← hm] at h
          exact WithTop.coe_lt_coe.mp h
        have hle : m ≤ t + L := by
          have h := hw.2
          rw [← hm] at h
          exact WithTop.coe_le_coe.mp h
        exact ht (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
      _ ≤ ∑ _t ∈ S, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases htE : w ∈ exitEvent K L t <;> simp [Set.indicator, htE]
      _ = (S.card : ℝ≥0∞) := by simp
      _ ≤ (L : ℝ≥0∞) := by
        have hc : S.card ≤ L := by
          simp only [S, Nat.card_Ico]
          omega
        exact_mod_cast hc

private theorem tsum_exitEvent_measure_le {p : ℕ+ → PMF ℕ+} (K : ℕ+) (L i : ℕ) :
    ∑' t : ℕ, canonicalChainMeasure (chainKernel p) i (exitEvent K L t) ≤
      (L : ℝ≥0∞) := by
  let μ := canonicalChainMeasure (chainKernel p) i
  calc
    _ = ∑' t : ℕ, ∫⁻ w, (exitEvent K L t).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
      apply tsum_congr
      intro t
      exact (lintegral_indicator_one (measurableSet_exitEvent K L t)).symm
    _ = ∫⁻ w, ∑' t : ℕ, (exitEvent K L t).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
      rw [lintegral_tsum]
      intro t
      exact (measurable_const.indicator (measurableSet_exitEvent K L t)).aemeasurable
    _ ≤ ∫⁻ _w, (L : ℝ≥0∞) ∂μ := lintegral_mono fun w => tsum_exit_indicator_le K L w
    _ = (L : ℝ≥0∞) := by simp [μ]


private theorem natCast_lt_extended_iff {K : ℕ+} {k : ℕ} {w : ℕ → ℕ} :
    (k : ℝ≥0∞) < extendedAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K w ↔
      (k : WithTop ℕ) < absorption K w := by
  change (k : ℝ≥0∞) < ENat.toENNReal (absorption K w) ↔ _
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_lt

private theorem canonical_band_bound {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ,
      ∑' k : ℕ, canonicalChainMeasure (chainKernel p) i (bandEvent K M k) ≤ C := by
  obtain ⟨L, δ, hδ, hband⟩ := exists_uniform_band_access haccess (M := M)
  refine ⟨(L : ℝ≥0∞) / ENNReal.ofReal δ,
    ENNReal.div_ne_top (by simp) (ENNReal.ofReal_pos.mpr hδ).ne', fun i => ?_⟩
  have hmul : ENNReal.ofReal δ *
      (∑' k : ℕ, canonicalChainMeasure (chainKernel p) i (bandEvent K M k)) ≤
        (L : ℝ≥0∞) := by
    calc
      _ = ∑' k : ℕ, ENNReal.ofReal δ *
          canonicalChainMeasure (chainKernel p) i (bandEvent K M k) :=
        ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, canonicalChainMeasure (chainKernel p) i (exitEvent K L k) :=
        ENNReal.tsum_le_tsum fun k => band_mul_le_exit hband
      _ ≤ (L : ℝ≥0∞) := tsum_exitEvent_measure_le K L i
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδ).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  simpa only [mul_comm] using hmul

/-- Bounded accessibility gives a uniform bound on occupation of a finite band. -/
theorem exists_band_occupation_bound {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ,
      ∑' k : ℕ, canonicalChainMeasure (chainKernel p) i
        {w | (k : ℝ≥0∞) < extendedAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K w ∧
          w k ∈ Ioc (K : ℕ) M} ≤ C := by
  obtain ⟨C, hC, hbound⟩ := canonical_band_bound (M := M) haccess
  refine ⟨C, hC, fun i => ?_⟩
  calc
    _ = ∑' k : ℕ, canonicalChainMeasure (chainKernel p) i (bandEvent K M k) := by
      apply tsum_congr
      intro k
      congr 1
      ext w
      exact and_congr natCast_lt_extended_iff Iff.rfl
    _ ≤ C := hbound i


private noncomputable def occupation (p : ℕ+ → PMF ℕ+) (K : ℕ+) (M i : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, canonicalChainMeasure (chainKernel p) i (bandEvent K M k)

private theorem measure_band_zero {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M i : ℕ} :
    canonicalChainMeasure (chainKernel p) i (bandEvent K M 0) =
      if i ∈ Ioc (K : ℕ) M then 1 else 0 := by
  let μ := canonicalChainMeasure (chainKernel p) i
  have hmem (w : ℕ → ℕ) : w ∈ bandEvent K M 0 ↔ w 0 ∈ Ioc (K : ℕ) M := by
    constructor
    · exact fun hw => hw.2
    · intro hw
      refine ⟨?_, hw⟩
      apply lt_of_not_ge
      intro hle
      obtain ⟨j, hj, hjK⟩ := hittingAfter_le_iff.mp hle
      have hj0 : j = 0 := by simpa using hj.2
      subst j
      exact (not_le_of_gt hw.1) hjK
  split_ifs with hi
  · calc
      _ = μ Set.univ := by
        apply measure_congr
        filter_upwards [ae_apply_zero_canonicalChainMeasure (chainKernel p) i] with w hw
        apply propext
        simp only [mem_univ, iff_true]
        exact (hmem w).mpr (hw.symm ▸ hi)
      _ = 1 := by simp [μ]
  · calc
      _ = μ ∅ := by
        apply measure_congr
        filter_upwards [ae_apply_zero_canonicalChainMeasure (chainKernel p) i] with w hw
        apply propext
        simp only [mem_empty_iff_false, iff_false]
        exact fun hw' => hi (hw ▸ (hmem w).mp hw')
      _ = 0 := measure_empty

private theorem measure_band_succ {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M i k : ℕ}
    (hi : (K : ℕ) < i) :
    canonicalChainMeasure (chainKernel p) i (bandEvent K M (k + 1)) =
      ∑' j : ℕ, chainKernel p i {j} *
        canonicalChainMeasure (chainKernel p) j (bandEvent K M k) := by
  let shift (w : ℕ → ℕ) (n : ℕ) := w (1 + n)
  have heq : canonicalChainMeasure (chainKernel p) i (bandEvent K M (k + 1)) =
      canonicalChainMeasure (chainKernel p) i (shift ⁻¹' bandEvent K M k) := by
    apply measure_congr
    filter_upwards [ae_apply_zero_canonicalChainMeasure (chainKernel p) i] with w hw
    have hwK : (K : ℕ) < w 0 := hw.symm ▸ hi
    have hshift : absorption K w = absorption K (shift w) + 1 := by
      apply BGW.Probability.TimeChange.AbsorbedConvergenceAux.hittingAfter_shift_of_notMem
      intro l hl
      have hl0 : l = 0 := by omega
      subst l
      exact not_le_of_gt hwK
    apply propext
    change ((k + 1 : ℕ) : WithTop ℕ) < absorption K w ∧ w (k + 1) ∈ Ioc (K : ℕ) M ↔
      (k : WithTop ℕ) < absorption K (shift w) ∧ shift w k ∈ Ioc (K : ℕ) M
    rw [hshift]
    have hkcast : ((k + 1 : ℕ) : WithTop ℕ) = (k : WithTop ℕ) + 1 := by norm_cast
    rw [hkcast, WithTop.add_lt_add_iff_right (by simp : (1 : WithTop ℕ) ≠ ⊤)]
    simp only [shift, Nat.add_comm 1 k]
  rw [heq]
  exact FosterEstimates.measure_shift_one (chainKernel p) i (measurableSet_bandEvent' K M k)

private theorem occupation_one_step {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M i : ℕ}
    (hi : (K : ℕ) < i) :
    occupation p K M i = (if i ∈ Ioc (K : ℕ) M then 1 else 0) +
      ∑' j : ℕ, chainKernel p i {j} * occupation p K M j := by
  rw [occupation, tsum_eq_zero_add' ENNReal.summable, measure_band_zero]
  congr 1
  calc
    _ = ∑' k : ℕ, ∑' j : ℕ, chainKernel p i {j} *
        canonicalChainMeasure (chainKernel p) j (bandEvent K M k) := by
      apply tsum_congr
      intro k
      exact measure_band_succ hi
    _ = ∑' j : ℕ, ∑' k : ℕ, chainKernel p i {j} *
        canonicalChainMeasure (chainKernel p) j (bandEvent K M k) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [ENNReal.tsum_mul_left]
      rfl


private theorem occupation_eq_zero_of_le {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M i : ℕ}
    (hi : i ≤ (K : ℕ)) : occupation p K M i = 0 := by
  rw [occupation]
  rw [ENNReal.tsum_eq_zero]
  intro k
  calc
    _ = canonicalChainMeasure (chainKernel p) i ∅ := by
      apply measure_congr
      filter_upwards [ae_apply_zero_canonicalChainMeasure (chainKernel p) i] with w hw
      apply propext
      simp only [mem_empty_iff_false, iff_false]
      intro hw'
      have hwK : w 0 ≤ (K : ℕ) := hw.symm ▸ hi
      have hzero : absorption K w = 0 := by
        apply le_antisymm _ bot_le
        exact hittingAfter_le_of_mem (Nat.zero_le 0) hwK
      change (k : WithTop ℕ) < absorption K w ∧ w k ∈ Ioc (K : ℕ) M at hw'
      rw [hzero] at hw'
      exact (not_lt_of_ge bot_le) hw'.1
    _ = 0 := measure_empty

private theorem occupation_ne_top {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) (i : ℕ) : occupation p K M i ≠ ⊤ := by
  obtain ⟨C, hC, hbound⟩ := canonical_band_bound (M := M) haccess
  exact ne_top_of_le_ne_top hC (hbound i)

private theorem occupation_drift {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) {i : ℕ} (hi : (K : ℕ) < i) :
    let G (j : ℕ) := (occupation p K M j).toReal
    G i - ∫ j, G j ∂chainKernel p i = if i ≤ M then 1 else 0 := by
  dsimp only
  have hfin (j : ℕ) : occupation p K M j ≠ ⊤ := occupation_ne_top haccess j
  have hGint : Integrable (fun j => (occupation p K M j).toReal) (chainKernel p i) := by
    obtain ⟨C, hC, hbound⟩ := canonical_band_bound (M := M) haccess
    apply (integrable_const C.toReal).mono' (measurable_of_countable _).aestronglyMeasurable
    apply ae_of_all
    intro j
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC (hbound j)
  rw [integral_countable hGint]
  have hstep := occupation_one_step (p := p) (K := K) (M := M) hi
  have hsum : (∑' j : ℕ, chainKernel p i {j} * occupation p K M j) ≠ ⊤ := by
    have htotal := hfin i
    rw [hstep] at htotal
    exact (ENNReal.add_ne_top.mp htotal).2
  have hreal := congrArg ENNReal.toReal hstep
  rw [ENNReal.toReal_add (by split_ifs <;> simp) hsum,
    ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (measure_ne_top _ _) (hfin j))]
    at hreal
  simp only [ENNReal.toReal_mul] at hreal
  simp only [smul_eq_mul, measureReal_def]
  have hicond : i ∈ Ioc (K : ℕ) M ↔ i ≤ M := by
    exact ⟨And.right, fun hiM => ⟨hi, hiM⟩⟩
  simp only [hicond] at hreal
  by_cases hiM : i ≤ M
  · simp [hiM] at hreal
    simp [hiM]
    linarith
  · simp [hiM] at hreal
    simp [hiM]
    linarith


/-- The expected occupation of a finite band solves the finite Poisson equation. -/
theorem exists_band_potential {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) :
    ∃ G : ℕ → ℝ, ∃ C : ℝ,
      (∀ i, 0 ≤ G i ∧ G i ≤ C) ∧
      (∀ i, i ≤ (K : ℕ) → G i = 0) ∧
      ∀ i, (K : ℕ) < i →
        G i - ∫ j, G j ∂chainKernel p i = if i ≤ M then 1 else 0 := by
  obtain ⟨C, hC, hbound⟩ := canonical_band_bound (M := M) haccess
  let G (i : ℕ) := (occupation p K M i).toReal
  refine ⟨G, C.toReal, ?_, ?_, ?_⟩
  · intro i
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hC (hbound i)⟩
  · intro i hi
    exact congrArg ENNReal.toReal (occupation_eq_zero_of_le (p := p) (K := K) (M := M) hi)
  · intro i hi
    exact occupation_drift haccess hi


private def strictBandEvent (K : ℕ+) (M k : ℕ) : Set (ℕ → ℕ) :=
  {w | (k : ℝ≥0∞) < ENat.toENNReal
      (hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 1 w) ∧
    w k ∈ Ioc (K : ℕ) M}

private theorem measurableSet_strictBandEvent (K : ℕ+) (M k : ℕ) :
    MeasurableSet (strictBandEvent K M k) := by
  unfold strictBandEvent
  have hstop : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 1) :=
    BGW.Probability.TimeChange.AbsorbedConvergenceAux.stronglyAdapted_chain.adapted
      |>.isStoppingTime_hittingAfter MeasurableSet.of_discrete
  have hm' : @Measurable (ℕ → ℕ) ℕ∞ _ _ (fun w : ℕ → ℕ =>
      hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 1 w) := by
    apply ENat.measurable_iff.mpr
    intro n
    exact (Filtration.piLE (X := fun _ : ℕ => ℕ)).le n _
      (hstop.measurableSet_eq_of_countable n)
  have hm := (measurable_of_countable ENat.toENNReal).comp hm'
  exact (measurableSet_lt measurable_const hm).inter
    (show MeasurableSet ((fun w : ℕ → ℕ => w k) ⁻¹' Ioc (K : ℕ) M) from
      measurable_pi_apply k MeasurableSet.of_discrete)

private theorem chain_band_measure {p : ℕ+ → PMF ℕ+}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K n : ℕ+} {X : ℕ → Ω → ℕ+} (hX : IsChain p n X μ) (hn : K < n)
    (M k : ℕ) :
    μ {ω | (k : ℝ≥0∞) < (returnTime X K ω : ℝ≥0∞) ∧
        (X k ω : ℕ) ∈ Ioc (K : ℕ) M} =
      canonicalChainMeasure (chainKernel p) n (bandEvent K M k) := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (chainKernel p) n := by
    simpa only [natKernel_eq_chainKernel] using ChainBasic.IsChain.map_nat_eq_canonical hX
  have hpre : {ω | (k : ℝ≥0∞) < (returnTime X K ω : ℝ≥0∞) ∧
        (X k ω : ℕ) ∈ Ioc (K : ℕ) M} = Y ⁻¹' strictBandEvent K M k := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, strictBandEvent, Y]
    have hret : returnTime X K ω = hittingAfter (fun k ω => Y ω k) (Iic (K : ℕ)) 1 ω :=
      ChainBasic.returnTime_eq_hittingAfter X K ω
    rw [hret]
    rfl
  calc
    _ = (μ.map Y) (strictBandEvent K M k) := by
      rw [hpre, Measure.map_apply hY (measurableSet_strictBandEvent K M k)]
    _ = canonicalChainMeasure (chainKernel p) n (strictBandEvent K M k) := by rw [hlaw]
    _ = _ := by
      apply measure_congr
      filter_upwards [FosterEstimates.ae_hittingAfter_zero_eq_one
        (chainKernel p) K n hn] with w hw
      apply propext
      change (k : ℝ≥0∞) < ENat.toENNReal
          (hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic (K : ℕ)) 1 w) ∧
          w k ∈ Ioc (K : ℕ) M ↔
        (k : WithTop ℕ) < absorption K w ∧ w k ∈ Ioc (K : ℕ) M
      rw [← hw]
      exact and_congr natCast_lt_extended_iff Iff.rfl

/-- Bounded accessibility also bounds band occupation for every chain in the sense of `IsChain`. -/
theorem exists_band_occupation_bound_of_isChain {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    (haccess : Accessible p K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {n : ℕ+} {X : ℕ → Ω → ℕ+},
        IsChain p n X μ → K < n →
        ∑' k : ℕ, μ {ω | (k : ℝ≥0∞) < (returnTime X K ω : ℝ≥0∞) ∧
          (X k ω : ℕ) ∈ Ioc (K : ℕ) M} ≤ C := by
  obtain ⟨C, hC, hbound⟩ := canonical_band_bound (M := M) haccess
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ n X hX hn
  calc
    _ = ∑' k : ℕ, canonicalChainMeasure (chainKernel p) n (bandEvent K M k) := by
      apply tsum_congr
      intro k
      exact chain_band_measure hX hn M k
    _ ≤ C := hbound n


private theorem rpow_le_one_add_self {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    x ^ s ≤ 1 + x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 hs).trans (by linarith)
  · have h1x : 1 ≤ x := le_of_not_ge hx1
    have hle := Real.rpow_le_rpow_of_exponent_le h1x hs1
    rw [Real.rpow_one] at hle
    linarith

private theorem root_pow {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (x ^ (1 / q)) ^ q = x := by
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ hq.ne', Real.rpow_one]

private theorem root_pow_sub_one {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (x ^ (1 / q)) ^ (q - 1) = x ^ (1 - 1 / q) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp


/-- A finite-band potential correction lowers the Foster cutoff to the original one. -/
theorem exists_absorptionTime_rpow_bound_of_band {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    {v : ℕ → ℝ} {q c : ℝ} (hKM : (K : ℕ) ≤ M) (haccess : Accessible p K)
    (hq : 1 ≤ q) (hc : 0 < c) (hv0 : ∀ j, 0 ≤ v j)
    (hvpos : ∀ j, 1 ≤ j → 0 < v j) (hvmono : Monotone v)
    (hint : ∀ i, (K : ℕ) < i → Integrable (fun k => v k ^ q) (chainKernel p i))
    (hdrift : ∀ i, M < i →
      (∫ k, v k ^ q ∂chainKernel p i) - v i ^ q ≤ -c * v i ^ (q - 1)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, (K : ℕ) < i →
      (∫⁻ w, extendedAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K w ^ q ∂
        canonicalChainMeasure (chainKernel p) i) ≤ C * ENNReal.ofReal (v i ^ q) := by
  classical
  obtain ⟨G, Cg, hG, hGlow, hGdrift⟩ := exists_band_potential (M := M) haccess
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hCg0 : 0 ≤ Cg := (hG 0).1.trans (hG 0).2
  let S := Finset.Ioc (K : ℕ) M
  let R := ∑ j ∈ S, max 0 ((∫ k, v k ^ q ∂chainKernel p j) - v j ^ q)
  let H := v M ^ q
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hH0 : 0 ≤ H := Real.rpow_nonneg (hv0 M) q
  have hR (i : ℕ) (hiK : (K : ℕ) < i) (hiM : i ≤ M) :
      (∫ k, v k ^ q ∂chainKernel p i) - v i ^ q ≤ R := by
    calc
      _ ≤ max 0 ((∫ k, v k ^ q ∂chainKernel p i) - v i ^ q) := le_max_right _ _
      _ ≤ R := by
        have hiS : i ∈ S := by
          exact Finset.mem_Ioc.mpr ⟨hiK, hiM⟩
        simpa only [R] using Finset.single_le_sum
          (f := fun j => max 0 ((∫ k, v k ^ q ∂chainKernel p j) - v j ^ q))
          (fun _ _ => le_max_left _ _) hiS
  let D := 2 * (R + c * (1 + H)) + 1
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  let C0 := 1 + D * Cg / v 1 ^ q
  have hv1q : 0 < v 1 ^ q := Real.rpow_pos_of_pos (hvpos 1 le_rfl) q
  have hC01 : 1 ≤ C0 := by
    dsimp [C0]
    have : 0 ≤ D * Cg / v 1 ^ q := div_nonneg (mul_nonneg hD0 hCg0) hv1q.le
    linarith
  have hC00 : 0 < C0 := zero_lt_one.trans_le hC01
  let c' := min (c / (C0 + 1)) (1 / (2 * (Cg + 1)))
  have hc'0 : 0 < c' := by
    apply lt_min
    · exact div_pos hc (by linarith)
    · exact one_div_pos.mpr (by nlinarith)
  have hc'c : c' ≤ c := by
    calc
      c' ≤ c / (C0 + 1) := min_le_left _ _
      _ ≤ c := div_le_self hc.le (by linarith)
  have hc'G : c' * Cg ≤ 1 / 2 := by
    calc
      c' * Cg ≤ (1 / (2 * (Cg + 1))) * Cg :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hCg0
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by nlinarith : 0 < 2 * (Cg + 1))]
        nlinarith
  have hc'GD : c' * D * Cg ≤ D / 2 := by
    calc
      c' * D * Cg = (c' * Cg) * D := by ring
      _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hc'G hD0
      _ = D / 2 := by ring
  have hD : R + c' * (1 + H + D * Cg) ≤ D := by
    have hc'H : c' * (1 + H) ≤ c * (1 + H) :=
      mul_le_mul_of_nonneg_right hc'c (by positivity)
    dsimp [D]
    nlinarith
  let V (j : ℕ) := v j ^ q + D * G j
  let s := 1 - 1 / q
  have hs0 : 0 ≤ s := by
    dsimp [s]
    have hqi : 1 / q ≤ 1 := (div_le_one hq0).mpr hq
    linarith
  have hs1 : s ≤ 1 := by
    dsimp [s]
    have : 0 ≤ 1 / q := by positivity
    linarith
  have hV0 (j : ℕ) : 0 ≤ V j := add_nonneg (Real.rpow_nonneg (hv0 j) q)
    (mul_nonneg hD0 (hG j).1)
  have hVpos (j : ℕ) (hj : (K : ℕ) < j) : 0 < V j := by
    have hj1 : 1 ≤ j := by have := K.pos; omega
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hvpos j hj1) q)
      (mul_nonneg hD0 (hG j).1)
  have hGint (i : ℕ) : Integrable G (chainKernel p i) := by
    apply (integrable_const Cg).mono' (measurable_of_countable _).aestronglyMeasurable
    apply ae_of_all
    intro j
    rw [Real.norm_of_nonneg (hG j).1]
    exact (hG j).2
  have hVint (i : ℕ) (hi : (K : ℕ) < i) : Integrable V (chainKernel p i) := by
    exact (hint i hi).add ((hGint i).const_mul D)
  have hdecomp {i : ℕ} (hi : (K : ℕ) < i) :
      (∫ j, V j ∂chainKernel p i) - V i =
        ((∫ j, v j ^ q ∂chainKernel p i) - v i ^ q) +
          - D * (G i - ∫ j, G j ∂chainKernel p i) := by
    dsimp [V]
    rw [integral_add (hint i hi) ((hGint i).const_mul D), integral_const_mul]
    ring
  have hVcompare (i : ℕ) (hi : (K : ℕ) < i) : V i ≤ C0 * v i ^ q := by
    have hi1 : 1 ≤ i := by have := K.pos; omega
    have hv1i : v 1 ^ q ≤ v i ^ q :=
      Real.rpow_le_rpow (hvpos 1 le_rfl).le (hvmono hi1) hq0.le
    have hmul := mul_le_mul_of_nonneg_left hv1i (mul_nonneg hD0 hCg0)
    have hscale : D * Cg ≤ (C0 - 1) * v i ^ q := by
      have hC0eq : C0 - 1 = D * Cg / v 1 ^ q := by dsimp [C0]; ring
      rw [hC0eq, div_mul_eq_mul_div, le_div_iff₀ hv1q]
      nlinarith
    have hcorg : D * G i ≤ D * Cg := mul_le_mul_of_nonneg_left (hG i).2 hD0
    dsimp [V]
    nlinarith
  have hVpower (i : ℕ) (hi : (K : ℕ) < i) : V i ^ s ≤ C0 * v i ^ (q - 1) := by
    have hqs : q * s = q - 1 := by dsimp [s]; field_simp
    calc
      V i ^ s ≤ (C0 * v i ^ q) ^ s :=
        Real.rpow_le_rpow (hV0 i) (hVcompare i hi) hs0
      _ = C0 ^ s * (v i ^ q) ^ s :=
        Real.mul_rpow hC00.le (Real.rpow_nonneg (hv0 i) q)
      _ = C0 ^ s * v i ^ (q - 1) := by rw [← Real.rpow_mul (hv0 i), hqs]
      _ ≤ C0 * v i ^ (q - 1) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hv0 i) (q - 1))
        simpa using Real.rpow_le_rpow_of_exponent_le hC01 hs1
  have hVdrift (i : ℕ) (hi : (K : ℕ) < i) :
      (∫ j, V j ∂chainKernel p i) - V i ≤ -c' * V i ^ s := by
    have hdec := hdecomp hi
    have hGd := hGdrift i hi
    by_cases hiM : i ≤ M
    · simp only [hiM, ↓reduceIte] at hGd
      have hVb : V i ≤ H + D * Cg := by
        have hvi : v i ^ q ≤ H :=
          Real.rpow_le_rpow (hv0 i) (hvmono hiM) hq0.le
        exact add_le_add hvi (mul_le_mul_of_nonneg_left (hG i).2 hD0)
      have hpow : V i ^ s ≤ 1 + H + D * Cg := by
        calc
          V i ^ s ≤ 1 + V i := rpow_le_one_add_self (hV0 i) hs0 hs1
          _ ≤ 1 + H + D * Cg := by linarith
      have hcpow := mul_le_mul_of_nonneg_left hpow hc'0.le
      rw [hdec, hGd]
      nlinarith [hR i hi hiM]
    · have hMi : M < i := lt_of_not_ge hiM
      simp only [hiM, ↓reduceIte] at hGd
      have hpow := hVpower i (hKM.trans_lt hMi)
      have hcpow := mul_le_mul_of_nonneg_left hpow hc'0.le
      have hcC : c' * C0 ≤ c := by
        calc
          c' * C0 ≤ (c / (C0 + 1)) * C0 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hC00.le
          _ ≤ c := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < C0 + 1)]
            nlinarith [hc.le, hC00.le]
      have hcCpow := mul_le_mul_of_nonneg_right hcC
        (Real.rpow_nonneg (hv0 i) (q - 1))
      rw [hdec, hGd]
      nlinarith [hdrift i hMi]
  let w (j : ℕ) := V j ^ (1 / q)
  have hw0 (j : ℕ) : 0 ≤ w j := Real.rpow_nonneg (hV0 j) _
  have hwpos (j : ℕ) (hj : (K : ℕ) < j) : 0 < w j :=
    Real.rpow_pos_of_pos (hVpos j hj) _
  have hwq (j : ℕ) : w j ^ q = V j := root_pow (hV0 j) hq0
  have hwdrift (j : ℕ) (hj : (K : ℕ) < j) :
      (∫ k, w k ^ q ∂chainKernel p j) - w j ^ q ≤ -c' * w j ^ (q - 1) := by
    simp only [hwq]
    rw [root_pow_sub_one (hV0 j) hq0]
    exact hVdrift j hj
  obtain ⟨CL, hCL, hlib⟩ := exists_absorptionTime_rpow_bound
    (BGW.Probability.IsFosterExponentPair.of_one_le hq) hc'0
  have hbound := hlib (P := chainKernel p) (a := w) (M := (K : ℕ)) hw0 hwpos
    (fun j hj => by simpa only [hwq] using hVint j hj) hwdrift
  refine ⟨ENNReal.ofReal (CL * C0), by simp, fun i hi => ?_⟩
  have hlibi := hbound i
  rw [hwq] at hlibi
  calc
    _ ≤ ENNReal.ofReal (CL * V i) := hlibi
    _ ≤ ENNReal.ofReal (CL * (C0 * v i ^ q)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hVcompare i hi) hCL.le)
    _ = ENNReal.ofReal (CL * C0) * ENNReal.ofReal (v i ^ q) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hCL.le hC00.le)]


/-- The finite-band Foster moment bound at cutoff `K`, for chains in the sense of `IsChain`. -/
theorem exists_returnTime_rpow_bound_of_band {p : ℕ+ → PMF ℕ+} {K : ℕ+} {M : ℕ}
    {v : ℕ → ℝ} {q c : ℝ} (hKM : (K : ℕ) ≤ M) (haccess : Accessible p K)
    (hq : 1 ≤ q) (hc : 0 < c) (hv0 : ∀ j, 0 ≤ v j)
    (hvpos : ∀ j, 1 ≤ j → 0 < v j) (hvmono : Monotone v)
    (hint : ∀ i, (K : ℕ) < i → Integrable (fun k => v k ^ q) (chainKernel p i))
    (hdrift : ∀ i, M < i →
      (∫ k, v k ^ q ∂chainKernel p i) - v i ^ q ≤ -c * v i ^ (q - 1)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {n : ℕ+} {X : ℕ → Ω → ℕ+},
        IsChain p n X μ → K < n →
        (∫⁻ ω, (returnTime X K ω : ℝ≥0∞) ^ q ∂μ) ≤
          C * ENNReal.ofReal (v n ^ q) := by
  obtain ⟨C, hC, hbound⟩ := exists_absorptionTime_rpow_bound_of_band hKM haccess hq hc
    hv0 hvpos hvmono hint hdrift
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ n X hX hn
  rw [hX.lintegral_returnTime_pow_eq_extended hn (zero_lt_one.trans_le hq).le]
  exact hbound n hn

end SelfSimilarMarkovChains
