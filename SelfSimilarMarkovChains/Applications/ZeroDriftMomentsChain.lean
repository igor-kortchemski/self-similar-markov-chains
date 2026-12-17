/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.FosterLifetime
public import BGW.Probability.TimeChange.LampertiAssembly
public import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Occupation estimates and moments of the entrance time of a discrete chain

For the canonical chain of a Markov kernel on `ℕ`, with entrance time `T` into `{0, …, K}`:
* the Markov property at a deterministic time, for nonnegative functions of the future;
* the occupation estimate given by a drift inequality above `K`;
* the bound of the moment of order `q ≥ 1` of `T` by the occupation of the moments of order `q - 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains.ZeroDriftMoments

/-- The entrance time into `{0, …, K}` of a path, time zero included. -/
noncomputable abbrev entrance (K : ℕ) (w : ℕ → ℕ) : ℝ≥0∞ :=
  extendedAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K w

/-- The paths that stay above `K` up to time `k` included. -/
@[expose] def aboveUntil (K k : ℕ) : Set (ℕ → ℕ) := {w | ∀ j ≤ k, K < w j}

/-- The entrance time exceeds `k` exactly when the path stays above `K` up to time `k`. -/
theorem natCast_lt_entrance_iff {K k : ℕ} {w : ℕ → ℕ} :
    (k : ℝ≥0∞) < entrance K w ↔ w ∈ aboveUntil K k := by
  have h1 : (k : ℝ≥0∞) < entrance K w ↔
      ¬ hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic K) 0 w ≤ (k : WithTop ℕ) :=
    (ENat.natCast_lt_toENNReal (n := show ℕ∞ from
      hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic K) 0 w)).trans not_le.symm
  refine h1.trans ((not_congr hittingAfter_le_iff).trans ?_)
  simp only [mem_Icc, mem_Iic, not_exists, not_and, not_le, aboveUntil, mem_ofPred_eq]
  exact ⟨fun h j hj => h j ⟨Nat.zero_le j, hj⟩, fun h j hj => h j hj.2⟩

/-- The entrance time is `N` when `N` is the first index at which the path is at most `K`. -/
theorem entrance_eq_natCast {K N : ℕ} {w : ℕ → ℕ} (h : ∀ j < N, K < w j) (hN : w N ≤ K) :
    entrance K w = N := by
  apply le_antisymm
  · by_contra! hlt
    exact absurd hN (not_le_of_gt (natCast_lt_entrance_iff.mp hlt N le_rfl))
  · rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · by_contra! hlt
      have hle : hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic K) 0 w < (N : WithTop ℕ) :=
        (ENat.toENNReal_lt_natCast (m := show ℕ∞ from
          hittingAfter (fun k (w : ℕ → ℕ) => w k) (Iic K) 0 w)).mp hlt
      obtain ⟨j, hj, hjK⟩ := hittingAfter_lt_iff.mp hle
      exact absurd hjK (not_le_of_gt (h j hj.2))

/-- The paths that stay above `K` up to time `k` form an event of the past at time `k`. -/
theorem measurableSet_aboveUntil_piLE (K k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] (aboveUntil K k) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨{u | ∀ j, K < u j}, (Set.to_countable _).measurableSet, ?_⟩
  ext w
  simp only [mem_preimage, mem_ofPred_eq, aboveUntil, Preorder.frestrictLe_apply]
  exact ⟨fun h j hj => h ⟨j, Finset.mem_Iic.mpr hj⟩, fun h j => h j (Finset.mem_Iic.mp j.2)⟩

/-- The paths that stay above `K` up to time `k` form a measurable set. -/
theorem measurableSet_aboveUntil (K k : ℕ) : MeasurableSet (aboveUntil K k) :=
  (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _ (measurableSet_aboveUntil_piLE K k)

private lemma measurable_shift (k : ℕ) : Measurable (fun (w : ℕ → ℕ) n => w (k + n)) :=
  Measurable.of_eval fun n => measurable_pi_apply (k + n)

/-- The Markov property at time `k`, for nonnegative functions of the future. -/
theorem setLIntegral_shift {P : Kernel ℕ ℕ} [IsMarkovKernel P] (i k : ℕ) {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s) {f : (ℕ → ℕ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w in s, f (fun n => w (k + n)) ∂canonicalChainMeasure P i =
      ∫⁻ w in s, ∫⁻ v, f v ∂canonicalChainMeasure P (w k) ∂canonicalChainMeasure P i := by
  let B (j : ℕ) : Set (ℕ → ℕ) := s ∩ {w | w k = j}
  have hval (j : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
      {w : ℕ → ℕ | w k = j} := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    refine ⟨{u | u ⟨k, Finset.mem_Iic.mpr le_rfl⟩ = j}, (Set.to_countable _).measurableSet, ?_⟩
    ext w
    simp
  have hB (j : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] (B j) :=
    hs.inter (hval j)
  have hBm (j : ℕ) : MeasurableSet (B j) := (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _ (hB j)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro j l hjl
    refine disjoint_left.mpr fun w hw hw' => hjl ?_
    exact (show w k = j from hw.2).symm.trans (show w k = l from hw'.2)
  have hU : s = ⋃ j, B j := by
    ext w
    simp [B]
  rw [hU, lintegral_iUnion hBm hd, lintegral_iUnion hBm hd]
  congr 1 with j
  have hmap : ((canonicalChainMeasure P i).restrict (B j)).map (fun w n => w (k + n)) =
      canonicalChainMeasure P i (B j) • canonicalChainMeasure P j := by
    ext A hA
    rw [Measure.map_apply (measurable_shift k) hA,
      Measure.restrict_apply (measurable_shift k hA), inter_comm,
      Lamperti.canonicalChain_shift_inter_of_measurable i k j (hB j) (fun w hw => hw.2) hA]
    rfl
  rw [← lintegral_map hf (measurable_shift k), hmap, lintegral_smul_measure,
    setLIntegral_congr_fun (g := fun _ => ∫⁻ v, f v ∂canonicalChainMeasure P j) (hBm j)
      (fun w hw => by simp only [show w k = j from hw.2]), setLIntegral_const, mul_comm]
  rfl

/-- The one-step Markov property, for nonnegative functions of the next state. -/
theorem setLIntegral_succ {P : Kernel ℕ ℕ} [IsMarkovKernel P] (i k : ℕ) {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s) (V : ℕ → ℝ≥0∞) :
    ∫⁻ w in s, V (w (k + 1)) ∂canonicalChainMeasure P i =
      ∫⁻ w in s, ∫⁻ z, V z ∂P (w k) ∂canonicalChainMeasure P i := by
  have hV : Measurable V := measurable_of_countable V
  rw [setLIntegral_shift i k hs (f := fun v => V (v 1)) (hV.comp (measurable_pi_apply 1))]
  congr 1 with w
  rw [← lintegral_map hV (measurable_pi_apply 1), map_one_canonicalChainMeasure]

private lemma measurable_coord (V : ℕ → ℝ≥0∞) (k : ℕ) : Measurable (fun w : ℕ → ℕ => V (w k)) :=
  (measurable_of_countable V).comp (measurable_pi_apply k)

/-- The expected number of visits to `(K, M]` before the entrance into `{0, …, K}`. -/
@[expose] noncomputable def bandTime (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K M i : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, canonicalChainMeasure P i {w | (k : ℝ≥0∞) < entrance K w ∧ w k ∈ Ioc K M}

/-- The expectation of the sum of `c` along the chain before the entrance into `{0, …, K}`. -/
@[expose] noncomputable def occupation (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K : ℕ)
    (c : ℕ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∫⁻ w in aboveUntil K k, c (w k) ∂canonicalChainMeasure P i

/-- The occupation of the indicator of a band is the expected time spent in the band. -/
theorem occupation_indicator (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K M i : ℕ) :
    occupation P K ((Ioc K M).indicator 1) i = bandTime P K M i := by
  unfold occupation bandTime
  congr 1 with k
  have hm : MeasurableSet {w : ℕ → ℕ | w k ∈ Ioc K M} :=
    measurable_pi_apply k (Set.to_countable _).measurableSet
  have he : (fun w : ℕ → ℕ => (Ioc K M).indicator (1 : ℕ → ℝ≥0∞) (w k)) =
      {w : ℕ → ℕ | w k ∈ Ioc K M}.indicator 1 := rfl
  rw [he, lintegral_indicator_one hm, Measure.restrict_apply hm, inter_comm]
  congr 1
  ext w
  simp only [mem_inter_iff, mem_ofPred_eq, natCast_lt_entrance_iff]

/-- The occupation is additive and homogeneous in the weight. -/
theorem occupation_const_mul_add (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K : ℕ)
    (C D : ℝ≥0∞) (c d : ℕ → ℝ≥0∞) (i : ℕ) :
    occupation P K (fun j => C * c j + D * d j) i =
      C * occupation P K c i + D * occupation P K d i := by
  unfold occupation
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  congr 1 with k
  rw [lintegral_add_left ((measurable_coord c k).const_mul C),
    lintegral_const_mul _ (measurable_coord c k), lintegral_const_mul _ (measurable_coord d k)]

/-- The occupation is monotone in the values of the weight above `K`. -/
theorem occupation_mono {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K : ℕ} {c d : ℕ → ℝ≥0∞}
    (h : ∀ j, K < j → c j ≤ d j) (i : ℕ) : occupation P K c i ≤ occupation P K d i :=
  ENNReal.tsum_le_tsum fun k => setLIntegral_mono (measurable_coord d k)
    fun _ hw => h _ (hw k le_rfl)

/-- The occupation estimate: if `V` decreases in mean by at least `c` at every state above `K`,
up to an error `D` on the band `(K, M]`, then the occupation of `c` is at most `V`, up to `D` times
the time spent in the band. -/
theorem occupation_le {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ} {V c : ℕ → ℝ≥0∞} {D : ℝ≥0∞}
    (h : ∀ j, K < j → ∫⁻ z, V z ∂P j + c j ≤ V j + D * (Ioc K M).indicator 1 j) (i : ℕ) :
    occupation P K c i ≤ V i + D * bandTime P K M i := by
  let L := canonicalChainMeasure P i
  let v (k : ℕ) := ∫⁻ w in aboveUntil K k, V (w k) ∂L
  let o (k : ℕ) := ∫⁻ w in aboveUntil K k, c (w k) ∂L
  let b (k : ℕ) := ∫⁻ w in aboveUntil K k, (Ioc K M).indicator (1 : ℕ → ℝ≥0∞) (w k) ∂L
  have hstep (k : ℕ) : v (k + 1) + o k ≤ v k + D * b k := by
    have hsub : aboveUntil K (k + 1) ⊆ aboveUntil K k := fun w hw j hj => hw j (hj.trans k.le_succ)
    calc
      v (k + 1) + o k ≤ (∫⁻ w in aboveUntil K k, V (w (k + 1)) ∂L) + o k := by
        gcongr
        exact lintegral_mono_set (f := fun w => V (w (k + 1))) hsub
      _ = ∫⁻ w in aboveUntil K k, (∫⁻ z, V z ∂P (w k)) + c (w k) ∂L := by
        rw [setLIntegral_succ i k (measurableSet_aboveUntil_piLE K k),
          lintegral_add_left (measurable_coord (fun j => ∫⁻ z, V z ∂P j) k)]
      _ ≤ ∫⁻ w in aboveUntil K k, V (w k) + D * (Ioc K M).indicator 1 (w k) ∂L :=
        setLIntegral_mono (measurable_coord (fun j => V j + D * (Ioc K M).indicator 1 j) k)
          fun w hw => h _ (hw k le_rfl)
      _ = v k + D * b k := by
        rw [lintegral_add_left (measurable_coord V k),
          lintegral_const_mul _ (measurable_coord ((Ioc K M).indicator 1) k)]
  have hv0 : v 0 ≤ V i := by
    calc
      v 0 ≤ ∫⁻ w, V (w 0) ∂L := setLIntegral_le_lintegral _ _
      _ = ∫⁻ _w, V i ∂L := lintegral_congr_ae <| by
        filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with w hw
        rw [hw]
      _ = V i := by simp [L]
  have hsum (N : ℕ) : ∑ k ∈ Finset.range N, o k + v N ≤ V i + D * ∑ k ∈ Finset.range N, b k := by
    induction N with
    | zero => simpa using hv0
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      calc
        ∑ k ∈ Finset.range N, o k + o N + v (N + 1)
            = ∑ k ∈ Finset.range N, o k + (v (N + 1) + o N) := by ring
        _ ≤ ∑ k ∈ Finset.range N, o k + (v N + D * b N) :=
          add_le_add le_rfl (hstep N)
        _ = (∑ k ∈ Finset.range N, o k + v N) + D * b N := by ring
        _ ≤ (V i + D * ∑ k ∈ Finset.range N, b k) + D * b N := by gcongr
        _ = _ := by ring
  rw [← occupation_indicator]
  change ∑' k, o k ≤ V i + D * ∑' k, b k
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => le_self_add.trans ((hsum N).trans ?_)
  gcongr
  exact ENNReal.sum_le_tsum _

/-! ## Moments of the entrance time -/

private lemma rpow_le_sum_range {q : ℝ} (hq : 1 ≤ q) (N : ℕ) :
    (N : ℝ) ^ q ≤ q * ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ (q - 1) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  induction N with
  | zero => simp [Real.zero_rpow hq0.ne']
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hb := one_add_mul_self_le_rpow_one_add (s := -1 / ((N : ℝ) + 1))
      (by rw [le_div_iff₀ hN]; linarith [Nat.cast_nonneg (α := ℝ) N]) hq
    have hb' : ((N : ℝ) + 1) ^ q * (1 + q * (-1 / ((N : ℝ) + 1))) ≤ (N : ℝ) ^ q := by
      calc
        _ ≤ ((N : ℝ) + 1) ^ q * (1 + -1 / ((N : ℝ) + 1)) ^ q := by gcongr
        _ = (N : ℝ) ^ q := by
          have h0 : (0 : ℝ) ≤ 1 + -1 / ((N : ℝ) + 1) := by
            have : 1 + -1 / ((N : ℝ) + 1) = N / (N + 1) := by field_simp; ring
            rw [this]
            positivity
          rw [← Real.mul_rpow hN.le h0]
          congr 1
          field_simp
          ring
    have he : ((N : ℝ) + 1) ^ q * (1 + q * (-1 / ((N : ℝ) + 1))) =
        ((N : ℝ) + 1) ^ q - q * ((N : ℝ) + 1) ^ (q - 1) := by
      rw [Real.rpow_sub_one hN.ne']
      field_simp
      ring
    push_cast
    linarith

/-- The power `q ≥ 1` of the entrance time is at most `q` times the sum, over the times before the
entrance, of the remaining times to the power `q - 1`. -/
theorem entrance_rpow_le {q : ℝ} (hq : 1 ≤ q) (K : ℕ) (w : ℕ → ℕ) :
    entrance K w ^ q ≤ ENNReal.ofReal q * ∑' k : ℕ,
      (aboveUntil K k).indicator (fun w => entrance K (fun n => w (k + n)) ^ (q - 1)) w := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  by_cases htop : entrance K w = ⊤
  · have hall : ∀ j, K < w j := extendedAbsorptionTime_eq_top_iff.mp htop
    have hterm (k : ℕ) : (1 : ℝ≥0∞) ≤
        (aboveUntil K k).indicator (fun w => entrance K (fun n => w (k + n)) ^ (q - 1)) w := by
      rw [indicator_of_mem (show w ∈ aboveUntil K k from fun j _ => hall j)]
      have hs : entrance K (fun n => w (k + n)) = ⊤ :=
        extendedAbsorptionTime_eq_top_iff.mpr fun j => hall (k + j)
      rw [hs]
      rcases (sub_nonneg.mpr hq).eq_or_lt with h | h
      · simp [← h]
      · simp [ENNReal.top_rpow_of_pos h]
    have hsum : ∑' k : ℕ,
        (aboveUntil K k).indicator (fun w => entrance K (fun n => w (k + n)) ^ (q - 1)) w = ⊤ :=
      top_le_iff.mp ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.le.trans
        (ENNReal.tsum_le_tsum hterm))
    rw [hsum, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq0).ne']
    exact le_top
  · have hex : ∃ N, w N ≤ K := by
      by_contra! h
      exact htop (extendedAbsorptionTime_eq_top_iff.mpr h)
    classical
    let N := Nat.find hex
    have hN : w N ≤ K := Nat.find_spec hex
    have hlt : ∀ j < N, K < w j := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
    have hterm : ∀ k ∈ Finset.range N,
        (aboveUntil K k).indicator (fun w => entrance K (fun n => w (k + n)) ^ (q - 1)) w =
          ENNReal.ofReal (((N - 1 - k : ℕ) + 1 : ℝ) ^ (q - 1)) := by
      intro k hk
      have hk' : k < N := Finset.mem_range.mp hk
      rw [indicator_of_mem (show w ∈ aboveUntil K k from fun j hj => hlt j (hj.trans_lt hk'))]
      have hs : entrance K (fun n => w (k + n)) = ((N - 1 - k + 1 : ℕ) : ℝ≥0∞) := by
        apply entrance_eq_natCast
        · intro j hj
          exact hlt _ (by omega)
        · rwa [show k + (N - 1 - k + 1) = N by omega]
      rw [hs, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (sub_nonneg.mpr hq)]
      push_cast
      rfl
    calc
      entrance K w ^ q = ENNReal.ofReal ((N : ℝ) ^ q) := by
        rw [entrance_eq_natCast hlt hN, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
      _ ≤ ENNReal.ofReal (q * ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ (q - 1)) :=
        ENNReal.ofReal_le_ofReal (rpow_le_sum_range hq N)
      _ = ENNReal.ofReal q * ∑ k ∈ Finset.range N,
          ENNReal.ofReal (((N - 1 - k : ℕ) + 1 : ℝ) ^ (q - 1)) := by
        rw [ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        congr 1
        exact (Finset.sum_range_reflect
          (fun m : ℕ => ENNReal.ofReal (((m : ℝ) + 1) ^ (q - 1))) N).symm
      _ = ENNReal.ofReal q * ∑ k ∈ Finset.range N, (aboveUntil K k).indicator
          (fun w => entrance K (fun n => w (k + n)) ^ (q - 1)) w := by
        rw [Finset.sum_congr rfl hterm]
      _ ≤ _ := by
        gcongr
        exact ENNReal.sum_le_tsum _

/-- The moment of order `q` of the entrance time, from the state `i`. -/
@[expose] noncomputable def entranceMoment (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K : ℕ) (q : ℝ)
    (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ w, entrance K w ^ q ∂canonicalChainMeasure P i

/-- The entrance time is a measurable function of the path. -/
theorem measurable_entrance (K : ℕ) : Measurable (entrance K) :=
  measurable_extendedAbsorptionTime _ measurable_pi_apply K

/-- The moment of order zero is one. -/
theorem entranceMoment_zero (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K i : ℕ) :
    entranceMoment P K 0 i = 1 := by
  simp [entranceMoment]

/-- The moment of order `q ≥ 1` is at most `q` times the occupation of the moment of order
`q - 1`. -/
theorem entranceMoment_le_occupation (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K : ℕ) {q : ℝ}
    (hq : 1 ≤ q) (i : ℕ) :
    entranceMoment P K q i ≤
      ENNReal.ofReal q * occupation P K (entranceMoment P K (q - 1)) i := by
  have hf : Measurable (fun w => entrance K w ^ (q - 1)) :=
    (measurable_entrance K).pow_const (q - 1)
  have hm (k : ℕ) : Measurable ((aboveUntil K k).indicator
      (fun w => entrance K (fun n => w (k + n)) ^ (q - 1))) :=
    (hf.comp (measurable_shift k)).indicator (measurableSet_aboveUntil K k)
  calc
    entranceMoment P K q i ≤ ∫⁻ w, ENNReal.ofReal q * ∑' k : ℕ, (aboveUntil K k).indicator
        (fun w => entrance K (fun n => w (k + n)) ^ (q - 1)) w ∂canonicalChainMeasure P i :=
      lintegral_mono fun w => entrance_rpow_le hq K w
    _ = ENNReal.ofReal q * occupation P K (entranceMoment P K (q - 1)) i := by
      rw [lintegral_const_mul _ (Measurable.tsum hm),
        lintegral_tsum fun k => (hm k).aemeasurable]
      unfold occupation
      congr 2 with k
      rw [lintegral_indicator (measurableSet_aboveUntil K k),
        setLIntegral_shift i k (measurableSet_aboveUntil_piLE K k) hf]
      rfl

end SelfSimilarMarkovChains.ZeroDriftMoments
