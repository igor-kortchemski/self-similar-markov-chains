/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Data
public import BGW.Probability.TimeChange.LogJumpGenerator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Process.Basic

/-!
# The path law of a Lévy process
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

variable {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℝ≥0 → Ω → ℝ}
  {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
  {Pi : Measure ℝ} {σ b γ : ℝ}

/-- The càdlàg path obtained by translating a Lévy process by its initial value. -/
noncomputable def levyPath
    (hξ : IsLevy σ b Pi ξ μ) (x : ℝ) (ω : Ω) : DLoc :=
  ⟨fun t => ξ t ω + x, (hξ.cadlag ω).add IsCadlag.const⟩

omit [IsProbabilityMeasure μ] in
/-- Evaluation of the packaged translated path. -/
@[simp] theorem levyPath_apply
    (hξ : IsLevy σ b Pi ξ μ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    (levyPath hξ x ω).1 t = ξ t ω + x :=
  rfl

omit [IsProbabilityMeasure μ] in
/-- Translation of a measurable Lévy process is measurable as a càdlàg path. -/
theorem measurable_levyPath
    (hξ : IsLevy σ b Pi ξ μ) (x : ℝ) :
    Measurable (levyPath hξ x) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (levyPath hξ x)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact ((hξ.measurable t).add_const x).comap_le

omit [IsProbabilityMeasure μ] in
/-- A Lévy process is jointly measurable in its sample and time variables. -/
theorem IsLevy.measurable_path (hξ : IsLevy σ b Pi ξ μ) :
    Measurable (fun q : Ω × ℝ≥0 => ξ q.2 q.1) := by
  have h := DLoc.measurable_eval₂.comp
    ((measurable_levyPath hξ 0).comp measurable_fst |>.prodMk measurable_snd)
  have heq : (fun q : Ω × ℝ≥0 => ξ q.2 q.1) =
      (fun q : DLoc × ℝ≥0 => q.1.1 q.2) ∘
        (fun q : Ω × ℝ≥0 => (levyPath hξ 0 q.1, q.2)) := by
    funext q
    change ξ q.2 q.1 = ξ q.2 q.1 + 0
    exact (add_zero _).symm
  rw [heq]
  exact h

omit [IsProbabilityMeasure μ] in
private theorem iIndepFun_map_path {ι Ω' : Type*} [MeasurableSpace Ω']
    {F : Ω → Ω'} (hF : Measurable F) {Y : ι → Ω' → ℝ}
    (hY : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => Y i (F ω)) μ) :
    iIndepFun Y (μ.map F) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hmS : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) := by
    apply MeasurableSet.biInter S.countable_toSet
    intro i hi
    exact hY i (hsets i hi)
  calc
    (μ.map F) (⋂ i ∈ S, Y i ⁻¹' sets i) =
        μ (⋂ i ∈ S, (fun ω => Y i (F ω)) ⁻¹' sets i) := by
      rw [Measure.map_apply hF hmS]
      simp only [preimage_iInter, preimage_preimage]
    _ = ∏ i ∈ S, μ ((fun ω => Y i (F ω)) ⁻¹' sets i) := h S hsets
    _ = ∏ i ∈ S, (μ.map F) (Y i ⁻¹' sets i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Measure.map_apply hF (hY i (hsets i hi))]
      rfl

omit [IsProbabilityMeasure μ] in
private theorem hasIndepIncrements_levyPath
    (hξ : IsLevy σ b Pi ξ μ) (x : ℝ) :
    HasIndepIncrements (fun t (q : DLoc) => q.1 t)
      (μ.map (levyPath hξ x)) := by
  intro n t ht
  let d : Fin n → DLoc → ℝ := fun i q => q.1 (t i.succ) - q.1 (t i.castSucc)
  change iIndepFun d (μ.map (levyPath hξ x))
  apply iIndepFun_map_path (measurable_levyPath hξ x)
    (fun i => (DLoc.measurable_eval _).sub (DLoc.measurable_eval _))
  have h := hξ.indep n t ht
  apply h.congr
  intro i
  filter_upwards with ω
  change ξ (t i.succ) ω - ξ (t i.castSucc) ω =
    (levyPath hξ x ω).1 (t i.succ) - (levyPath hξ x ω).1 (t i.castSucc)
  simp only [levyPath_apply]
  ring

/-- The path law of a Lévy process is the uniquely determined local Lévy law. -/
theorem IsLevy.localLaw
    (hξ : IsLevy σ b Pi ξ μ)
    (hPi : IsLevyMeasure Pi) (x : ℝ) :
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω)
      (levyPath hξ x) =
        levyLocalLaw (generatorData p a Pi b σ) x := by
  apply levyLocalLaw_unique _ (validLevyData_generatorData hPi) x
  refine ⟨?_, hasIndepIncrements_levyPath hξ x, ?_⟩
  · change (μ.map (levyPath hξ x)).map (DLoc.eval 0) = Measure.dirac x
    rw [Measure.map_map (DLoc.measurable_eval 0) (measurable_levyPath hξ x)]
    have heq : (fun ω => DLoc.eval 0 (levyPath hξ x ω)) = fun _ => x := by
      funext ω
      change ξ 0 ω + x = x
      rw [hξ.zero, zero_add]
    rw [Function.comp_def, heq, Measure.map_const]
    simp
  · intro s t hst u
    change charFun ((μ.map (levyPath hξ x)).map
      (fun q : DLoc => DLoc.eval t q - DLoc.eval s q)) u = _
    have hm : Measurable (fun q : DLoc => DLoc.eval t q - DLoc.eval s q) :=
      (DLoc.measurable_eval t).sub (DLoc.measurable_eval s)
    rw [Measure.map_map hm (measurable_levyPath hξ x)]
    have heq : (fun ω => DLoc.eval t (levyPath hξ x ω) -
        DLoc.eval s (levyPath hξ x ω)) = fun ω => ξ t ω - ξ s ω := by
      funext ω
      change ξ t ω + x - (ξ s ω + x) = ξ t ω - ξ s ω
      ring
    rw [Function.comp_def, heq, hξ.charFun_increment s t hst u,
      ← charExponent_generatorData]
    congr 2
    norm_cast

omit [IsProbabilityMeasure μ] in
private theorem isLevy_shift (hξ : IsLevy σ b Pi ξ μ) (T : ℝ≥0) :
    IsLevy σ b Pi (fun u ω => ξ (T + u) ω - ξ T ω) μ where
  measurable u := (hξ.measurable (T + u)).sub (hξ.measurable T)
  cadlag ω := by
    have h := (DLoc.shift T (levyPath hξ 0 ω)).2
    simpa [DLoc.shift, levyPath] using h
  zero ω := by simp only [add_zero, sub_self]
  indep n t ht := by
    have h := hξ.indep n (fun i => T + t i) (fun _ _ hij => add_le_add (le_refl T) (ht hij))
    apply h.congr
    intro i
    filter_upwards with ω
    ring
  charFun_increment s t hst l := by
    have heq : (fun ω => (ξ (T + t) ω - ξ T ω) - (ξ (T + s) ω - ξ T ω)) =
        fun ω => ξ (T + t) ω - ξ (T + s) ω := by
      funext ω
      ring
    rw [heq]
    convert hξ.charFun_increment (T + s) (T + t) (add_le_add (le_refl T) hst) l using 1
    congr 2
    norm_cast
    rw [NNReal.coe_sub hst]
    simp

omit [IsProbabilityMeasure μ] in
private theorem continuousAt_of_leftLim_eq {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0)
    (hleft : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto f (𝓝[<] t) (𝓝 (f t))
    simpa only [hleft] using hf.tendsto_nhdsLT_leftLim t
  · exact hf.isRightContinuous t

private theorem map_increment_eq_map (hξ : IsLevy σ b Pi ξ μ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    μ.map (fun ω => ξ t ω - ξ s ω) = μ.map (ξ (t - s)) := by
  apply Measure.ext_of_charFun
  funext l
  rw [hξ.charFun_increment s t hst l]
  have hzero := hξ.charFun_increment 0 (t - s) bot_le l
  have heq : (fun ω => ξ (t - s) ω - ξ 0 ω) = ξ (t - s) := by
    funext ω
    rw [hξ.zero, sub_zero]
  rw [heq] at hzero
  simp only [tsub_zero, NNReal.coe_zero] at hzero
  rw [hzero]
  congr 2
  norm_cast

/-- A Lévy process is almost surely continuous at every deterministic time. -/
theorem IsLevy.ae_continuousAt
    (hξ : IsLevy σ b Pi ξ μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, ContinuousAt (fun s => ξ s ω) t := by
  by_cases ht0 : t = 0
  · subst t
    exact Eventually.of_forall fun ω => continuousAt_of_leftLim_eq (hξ.cadlag ω) 0
      (leftLim_eq_of_isBot isBot_bot)
  have htpos : 0 < (t : ℝ) := by
    exact_mod_cast pos_iff_ne_zero.mpr ht0
  let d : ℕ → ℝ := fun n => (t : ℝ) / (n + 1)
  have hdpos (n : ℕ) : 0 < d n := by
    dsimp [d]
    positivity
  let s : ℕ → ℝ≥0 := fun n =>
    ⟨(t : ℝ) - d n, by
      have hden : 1 ≤ (n + 1 : ℝ) := by norm_cast; omega
      have hdle : d n ≤ (t : ℝ) := by
        dsimp [d]
        exact div_le_self (by positivity) hden
      exact sub_nonneg.mpr hdle⟩
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, div_eq_mul_inv, mul_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  have hslt (n : ℕ) : s n < t := by
    apply Subtype.coe_lt_coe.mpr
    change (t : ℝ) - d n < (t : ℝ)
    exact sub_lt_self _ (hdpos n)
  have hst (n : ℕ) : s n ≤ t := (hslt n).le
  have hsval : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hconst : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
    have h := hconst.sub hd
    change Tendsto (fun n => (t : ℝ) - d n) atTop (𝓝 (t : ℝ))
    simpa using h
  have hsLim : Tendsto s atTop (𝓝 t) := tendsto_subtype_rng.mpr hsval
  have hsWithin : Tendsto s atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsLim, Eventually.of_forall hslt⟩
  have hleftSeq (ω : Ω) :
      Tendsto (fun n => ξ (s n) ω) atTop
        (𝓝 (Function.leftLim (fun u => ξ u ω) t)) :=
    ((hξ.cadlag ω).tendsto_nhdsLT_leftLim t).comp hsWithin
  let X : ℕ → Ω → ℝ := fun n ω => ξ t ω - ξ (s n) ω
  have hXmeas (n : ℕ) : Measurable (X n) :=
    (hξ.measurable t).sub (hξ.measurable (s n))
  have hXjump : ∀ ω : Ω, Tendsto (fun n => X n ω) atTop
      (𝓝 (ξ t ω - Function.leftLim (fun u => ξ u ω) t)) := by
    intro ω
    exact tendsto_const_nhds.sub (hleftSeq ω)
  have htscoe (n : ℕ) : ((t - s n : ℝ≥0) : ℝ) = (t : ℝ) - (s n : ℝ) :=
    NNReal.coe_sub (hst n)
  have hsmallTime : Tendsto (fun n => t - s n) atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    simpa [← htscoe] using (tendsto_const_nhds.sub hsval :
      Tendsto (fun n => (t : ℝ) - (s n : ℝ)) atTop (𝓝 ((t : ℝ) - (t : ℝ))))
  have hsmall (ω : Ω) : Tendsto (fun n => ξ (t - s n) ω) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun u => ξ u ω) 0 :=
      continuousAt_of_leftLim_eq (hξ.cadlag ω) 0 (leftLim_eq_of_isBot isBot_bot)
    have hlim := hcont.tendsto.comp hsmallTime
    simpa only [Function.comp_def, hξ.zero] using hlim
  have hbase : TendstoInMeasure μ (fun n ω => ξ (t - s n) ω) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (hξ.measurable (t - s n)).aestronglyMeasurable)
      (Eventually.of_forall hsmall)
  have hmap (n : ℕ) : μ.map (X n) = μ.map (ξ (t - s n)) :=
    map_increment_eq_map hξ (hst n)
  have hXzero : TendstoInMeasure μ X atTop (fun _ => 0) := by
    intro ε hε
    have hA : MeasurableSet {x : ℝ | ε ≤ edist x 0} :=
      measurableSet_Ici.preimage (measurable_id.edist measurable_const)
    have hEq (n : ℕ) : μ {ω | ε ≤ edist (X n ω) 0} =
        μ {ω | ε ≤ edist (ξ (t - s n) ω) 0} := by
      calc
        μ {ω | ε ≤ edist (X n ω) 0} =
            (μ.map (X n)) {x | ε ≤ edist x 0} := by
          rw [Measure.map_apply (hXmeas n) hA]
          rfl
        _ = (μ.map (ξ (t - s n))) {x | ε ≤ edist x 0} := by rw [hmap n]
        _ = μ {ω | ε ≤ edist (ξ (t - s n) ω) 0} := by
          rw [Measure.map_apply (hξ.measurable (t - s n)) hA]
          rfl
    exact (hbase ε hε).congr' (Eventually.of_forall fun n => (hEq n).symm)
  have hXlim : TendstoInMeasure μ X atTop
      (fun ω => ξ t ω - Function.leftLim (fun u => ξ u ω) t) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hXmeas n).aestronglyMeasurable)
      (Eventually.of_forall hXjump)
  have hjump : (fun _ : Ω => (0 : ℝ)) =ᵐ[μ]
      fun ω => ξ t ω - Function.leftLim (fun u => ξ u ω) t :=
    tendstoInMeasure_ae_unique hXzero hXlim
  have hleft : ∀ᵐ ω ∂μ, Function.leftLim (fun u => ξ u ω) t = ξ t ω := by
    filter_upwards [hjump] with ω hω
    change (0 : ℝ) = ξ t ω - Function.leftLim (fun u => ξ u ω) t at hω
    linarith
  filter_upwards [hleft] with ω hω
  exact continuousAt_of_leftLim_eq (hξ.cadlag ω) t hω

private noncomputable def levyInitialSum {n : ℕ} (a : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if i.succ ≤ a then x i else 0

private noncomputable def levyIntervalSum {n : ℕ} (a b : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if a ≤ i.castSucc ∧ i.succ ≤ b then x i else 0

private lemma levyInitialSum_apply {n : ℕ} (a : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    levyInitialSum a (fun i => f i.succ - f i.castSucc) = f a - f 0 := by
  classical
  induction a using Fin.cases with
  | zero => simp [levyInitialSum]
  | succ a =>
      have hsum : levyInitialSum a.succ (fun i => f i.succ - f i.castSucc) =
          ∑ i ≤ a, (f i.succ - f i.castSucc) := by
        simp [levyInitialSum, Fin.succ_le_succ_iff, Finset.sum_ite,
          Finset.filter_ge_eq_Iic]
      rw [hsum, Fin.sum_Iic_sub]

private lemma levyIntervalSum_eq {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b)
    (x : Fin n → ℝ) :
    levyIntervalSum a b x = levyInitialSum b x - levyInitialSum a x := by
  classical
  simp only [levyIntervalSum, levyInitialSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Fin.succ_le_or_le_castSucc a i with hia | hai
  · have hib : i.succ ≤ b := hia.trans hab
    have hna : ¬a ≤ i.castSucc :=
      not_le_of_gt (lt_of_lt_of_le Fin.castSucc_lt_succ hia)
    simp [hia, hib, hna]
  · have hna : ¬i.succ ≤ a := by
      intro hia
      exact (not_lt_of_ge hia) (lt_of_le_of_lt hai Fin.castSucc_lt_succ)
    by_cases hib : i.succ ≤ b
    · simp [hai, hib, hna]
    · simp [hai, hib, hna]

omit [IsProbabilityMeasure μ] in
private theorem indepFun_finset_eval_shift
    (hξ : IsLevy σ b Pi ξ μ) (T : ℝ≥0)
    (I : Finset (Set.Iic T)) (J : Finset ℝ≥0) :
    IndepFun (fun (ω : Ω) (i : I) => ξ (i : ℝ≥0) ω)
      (fun (ω : Ω) (j : J) => ξ (T + j.1) ω - ξ T ω) μ := by
  classical
  let U : Finset ℝ≥0 := ({0, T} ∪ I.image (fun i : Set.Iic T => (i : ℝ≥0))) ∪
    J.image (fun j => T + j)
  have h0U : 0 ∈ U := by simp [U]
  have hTU : T ∈ U := by simp [U]
  have hIU (i : Set.Iic T) (hi : i ∈ I) : i.1 ∈ U := by
    simp only [U]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hJU (j : ℝ≥0) (hj : j ∈ J) : T + j ∈ U := by
    simp only [U]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hUcard : 0 < U.card := Finset.card_pos.mpr ⟨0, h0U⟩
  let n := U.card - 1
  have hcard : U.card = n + 1 := by
    dsimp [n]
    omega
  let t : Fin (n + 1) → ℝ≥0 := fun i => U.orderEmbOfFin hcard i
  have ht : StrictMono t := by
    intro i j hij
    exact (U.orderEmbOfFin hcard).strictMono hij
  let index (x : ℝ≥0) (hx : x ∈ U) : Fin (n + 1) :=
    (U.orderIsoOfFin hcard).symm ⟨x, hx⟩
  let a : I → Fin (n + 1) := fun i => index (i : ℝ≥0) (hIU i.1 i.2)
  let b : J → Fin (n + 1) := fun j => index (T + j.1) (hJU j.1 j.2)
  let aT : Fin (n + 1) := index T hTU
  have ht_index (x : ℝ≥0) (hx : x ∈ U) : t (index x hx) = x := by
    change ((U.orderIsoOfFin hcard) ((U.orderIsoOfFin hcard).symm ⟨x, hx⟩) : U).1 = x
    rw [OrderIso.apply_symm_apply]
  have ht_a (i : I) : t (a i) = (i : ℝ≥0) := ht_index _ _
  have ht_b (j : J) : t (b j) = T + j.1 := ht_index _ _
  have ht_aT : t aT = T := ht_index _ _
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have hle : t 0 ≤ t (index 0 h0U) := ht.monotone (Fin.zero_le _)
      rw [ht_index] at hle
      exact hle
    · exact bot_le
  let A : Set (Fin n) := {i | i.succ ≤ aT}
  let B : Set (Fin n) := {i | aT ≤ i.castSucc}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro i hiA hiB
    exact (not_lt_of_ge hiA) (lt_of_le_of_lt hiB Fin.castSucc_lt_succ)
  let inc : Ω → Fin n → ℝ := fun ω i => ξ (t i.succ) ω - ξ (t i.castSucc) ω
  have hinc (i : Fin n) : Measurable (fun ω => inc ω i) :=
    (hξ.measurable _).sub (hξ.measurable _)
  have hind : iIndepFun (fun i ω => inc ω i) μ := hξ.indep n t ht.monotone
  have hbase : IndepFun (fun ω (i : A) => inc ω i) (fun ω (i : B) => inc ω i) μ :=
    hind.indepFun_set A B hAB hinc
  let pa : (A → ℝ) → (I → ℝ) := fun x i =>
    levyInitialSum (a i) (fun k => if hk : k ∈ A then x ⟨k, hk⟩ else 0)
  let fu : (B → ℝ) → (J → ℝ) := fun x j =>
    levyIntervalSum aT (b j) (fun k => if hk : k ∈ B then x ⟨k, hk⟩ else 0)
  have hpa : Measurable pa := by
    apply Measurable.of_eval
    intro i
    simp only [pa, levyInitialSum]
    fun_prop
  have hfu : Measurable fu := by
    apply Measurable.of_eval
    intro j
    simp only [fu, levyIntervalSum]
    fun_prop
  have hpast : (fun ω => pa (fun i : A => inc ω i)) =ᵐ[μ]
      (fun (ω : Ω) (i : I) => ξ (i : ℝ≥0) ω) := by
    filter_upwards [] with ω
    funext i
    have hai : a i ≤ aT := by
      apply ht.le_iff_le.mp
      rw [ht_a, ht_aT]
      exact i.1.2
    have hsum : levyInitialSum (a i)
        (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) =
        levyInitialSum (a i) (inc ω) := by
      unfold levyInitialSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hka : k.succ ≤ a i
      · have hkA : k ∈ A := hka.trans hai
        simp [hkA, hka]
      · simp [hka]
    change levyInitialSum (a i)
      (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum]
    change levyInitialSum (a i) (fun k => ξ (t k.succ) ω - ξ (t k.castSucc) ω) = _
    rw [levyInitialSum_apply (a i) (fun q => ξ (t q) ω), ht0, ht_a, hξ.zero, sub_zero]
  have hfuture : (fun ω => fu (fun i : B => inc ω i)) =ᵐ[μ]
      (fun (ω : Ω) (j : J) => ξ (T + j.1) ω - ξ T ω) := by
    filter_upwards [] with ω
    funext j
    have hab : aT ≤ b j := by
      apply ht.le_iff_le.mp
      rw [ht_aT, ht_b]
      exact le_add_of_nonneg_right j.1.2
    have hsum : levyIntervalSum aT (b j)
        (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) =
        levyIntervalSum aT (b j) (inc ω) := by
      unfold levyIntervalSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkb : aT ≤ k.castSucc ∧ k.succ ≤ b j
      · have hkB : k ∈ B := hkb.1
        simp [hkB, hkb]
      · simp [hkb]
    change levyIntervalSum aT (b j)
      (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum, levyIntervalSum_eq _ _ hab]
    change levyInitialSum (b j) (fun k => ξ (t k.succ) ω - ξ (t k.castSucc) ω) -
      levyInitialSum aT (fun k => ξ (t k.succ) ω - ξ (t k.castSucc) ω) = _
    rw [levyInitialSum_apply (b j) (fun q => ξ (t q) ω),
      levyInitialSum_apply aT (fun q => ξ (t q) ω), ht_b, ht_aT]
    rw [ht0]
    ring
  exact (hbase.comp hpa hfu).congr hpast hfuture

private theorem indepFun_process_shift
    (hξ : IsLevy σ b Pi ξ μ) (T : ℝ≥0) :
    IndepFun (fun (ω : Ω) (s : Set.Iic T) => ξ s ω)
      (fun (ω : Ω) (u : ℝ≥0) => ξ (T + u) ω - ξ T ω) μ := by
  apply IndepFun.process_indepFun_process
    (X := fun (s : Set.Iic T) (ω : Ω) => ξ s ω)
    (Y := fun (u : ℝ≥0) (ω : Ω) => ξ (T + u) ω - ξ T ω)
    (fun s => hξ.measurable (s : ℝ≥0))
    (fun u => (hξ.measurable (T + u)).sub (hξ.measurable T))
  intro I J
  exact indepFun_finset_eval_shift hξ T I J

omit [IsProbabilityMeasure μ] in
private theorem comap_past_eq_pathFiltration (hξ : IsLevy σ b Pi ξ μ) (T : ℝ≥0) :
    MeasurableSpace.comap (fun (ω : Ω) (s : Set.Iic T) => ξ s ω) inferInstance =
      pathFiltration ξ hξ.measurable T := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]
  change (⨆ s : Set.Iic T, MeasurableSpace.comap (ξ s.1) inferInstance) =
    ⨆ s ≤ T, MeasurableSpace.comap (ξ s) inferInstance
  apply le_antisymm
  · exact iSup_le fun s => le_iSup_of_le s.1 (le_iSup_of_le s.2 le_rfl)
  · exact iSup₂_le fun s hs => le_iSup_of_le (⟨s, hs⟩ : Set.Iic T) le_rfl

omit [IsProbabilityMeasure μ] in
private theorem comap_shift_eq_dloc (hξ : IsLevy σ b Pi ξ μ) (T : ℝ≥0) :
    MeasurableSpace.comap
      (fun (ω : Ω) (u : ℝ≥0) => ξ (T + u) ω - ξ T ω) inferInstance =
      MeasurableSpace.comap (fun ω => DLoc.shift T (levyPath hξ 0 ω)) inferInstance := by
  change MeasurableSpace.comap
      (fun (ω : Ω) (u : ℝ≥0) => ξ (T + u) ω - ξ T ω)
      (⨆ u, MeasurableSpace.comap (Function.eval u) inferInstance) =
    MeasurableSpace.comap (fun ω => DLoc.shift T (levyPath hξ 0 ω))
      (⨆ u, MeasurableSpace.comap (DLoc.eval u) inferInstance)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  apply iSup_congr
  intro u
  congr 1
  funext ω
  change ξ (T + u) ω - ξ T ω = (ξ (T + u) ω + 0) - (ξ T ω + 0)
  ring

/-- The centered shift is again Lévy and is independent of the past filtration. -/
theorem IsLevy.map_shift (hξ : IsLevy σ b Pi ξ μ) (T : ℝ≥0) :
    IsLevy σ b Pi (fun u ω => ξ (T + u) ω - ξ T ω) μ ∧
      Indep (pathFiltration ξ hξ.measurable T)
        (MeasurableSpace.comap (fun ω => DLoc.shift T (levyPath hξ 0 ω)) inferInstance) μ := by
  refine ⟨isLevy_shift hξ T, ?_⟩
  rw [← comap_past_eq_pathFiltration hξ T, ← comap_shift_eq_dloc hξ T]
  exact indepFun_process_shift hξ T

end SelfSimilarMarkovChains
