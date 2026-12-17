/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.DLocBasic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import SelfSimilarMarkovChains.MainStatements

/-!
# Diagonal criteria for local J₁ convergence in law

Local J₁ convergence of paths follows from vanishing Skorokhod distances between restrictions to
horizons tending to infinity (`j1Tendsto_of_restrict_dist`). We deduce criteria for weak
convergence from coordinate laws and a diagonal estimate on good sets
(`tendsto_law_of_diagonal_closed`), and convergence in law of the whole path from convergence on
horizons tending to infinity (`tendstoInLawJoint_of_restrict`, `tendstoInLaw_of_restrict`). Joint
convergence is preserved under almost sure equality of paths and scalars
(`tendstoInLawJoint_congr_ae`).
-/

public section

open BGW.Skorokhod Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SelfSimilarMarkovChains

private noncomputable def extendTimeChangeFun {T : ℝ≥0} (σ : TimeChange (T : ℝ)) (t : ℝ≥0) : ℝ≥0 :=
  if ht : (t : ℝ) ≤ (T : ℝ) then
    ⟨(σ ⟨t, t.2, ht⟩ : ℝ), (σ ⟨t, t.2, ht⟩).2.1⟩
  else t

private theorem extendTimeChangeFun_of_le {T t : ℝ≥0} (σ : TimeChange (T : ℝ))
    (ht : (t : ℝ) ≤ (T : ℝ)) :
    extendTimeChangeFun σ t = ⟨σ ⟨t, t.2, ht⟩, (σ ⟨t, t.2, ht⟩).2.1⟩ := by
  unfold extendTimeChangeFun
  exact dite_eq_left ht

private theorem extendTimeChangeFun_of_lt {T t : ℝ≥0} (σ : TimeChange (T : ℝ))
    (ht : (T : ℝ) < (t : ℝ)) : extendTimeChangeFun σ t = t := by
  unfold extendTimeChangeFun
  exact dite_eq_right ht.not_ge

private noncomputable def extendTimeChange {T : ℝ≥0} (σ : TimeChange (T : ℝ)) :
    ℝ≥0 ≃o ℝ≥0 := by
  have hc : StrictMono (extendTimeChangeFun σ) := by
    intro s t hst
    change (s : ℝ) < (t : ℝ) at hst
    by_cases ht : (t : ℝ) ≤ (T : ℝ)
    · have hs := hst.le.trans ht
      rw [extendTimeChangeFun_of_le σ hs, extendTimeChangeFun_of_le σ ht]
      exact σ.strictMono (show (⟨s, s.2, hs⟩ : Icc (0 : ℝ) (T : ℝ)) < ⟨t, t.2, ht⟩ from hst)
    · rw [extendTimeChangeFun_of_lt σ (lt_of_not_ge ht)]
      by_cases hs : (s : ℝ) ≤ (T : ℝ)
      · rw [extendTimeChangeFun_of_le σ hs]
        exact ((σ ⟨s, s.2, hs⟩).2.2).trans_lt (lt_of_not_ge ht)
      · rw [extendTimeChangeFun_of_lt σ (lt_of_not_ge hs)]
        exact hst
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ hc) ?_
  intro t
  change ∃ s, extendTimeChangeFun σ s = t
  by_cases ht : (t : ℝ) ≤ (T : ℝ)
  · let u := σ.symm ⟨t, t.2, ht⟩
    refine ⟨⟨u, u.2.1⟩, ?_⟩
    rw [extendTimeChangeFun_of_le (t := ⟨u, u.2.1⟩) σ u.2.2]
    apply Subtype.ext
    change (σ u : ℝ) = (t : ℝ)
    exact congrArg Subtype.val (σ.apply_symm_apply ⟨t, t.2, ht⟩)
  · exact ⟨t, extendTimeChangeFun_of_lt σ (lt_of_not_ge ht)⟩

private theorem exists_timeChange_close {T : ℝ≥0} (f g : DLoc) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : TimeChange (T : ℝ), ∀ t : Icc (0 : ℝ) (T : ℝ),
      |(σ t : ℝ) - t| < dist (DLoc.restrict T g) (DLoc.restrict T f) + ε ∧
      dist (DLoc.restrict T g t) (DLoc.restrict T f (σ t)) <
        dist (DLoc.restrict T g) (DLoc.restrict T f) + ε := by
  let cost (σ : TimeChange (T : ℝ)) :=
    max (⨆ t, |(σ t : ℝ) - t|)
      (⨆ t, dist (DLoc.restrict T g t) (DLoc.restrict T f (σ t)))
  let : Nonempty (TimeChange (T : ℝ)) := ⟨OrderIso.refl _⟩
  have hcost : iInf cost < dist (DLoc.restrict T g) (DLoc.restrict T f) + ε := by
    change dist (DLoc.restrict T g) (DLoc.restrict T f) < _
    linarith
  obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt hcost
  have hb : BddAbove (range fun t => |(σ t : ℝ) - t|) :=
    ⟨T, by rintro _ ⟨t, rfl⟩; exact TimeChange.abs_sub_le σ T.2 t⟩
  refine ⟨σ, fun t => ⟨?_, ?_⟩⟩
  · exact ((le_ciSup hb t).trans (le_max_left _ _)).trans_lt hσ
  · exact ((le_ciSup (bddAbove_range_dist _ _ σ) t).trans (le_max_right _ _)).trans_lt hσ

private theorem diagonalTolerance_tendsto :
    Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Vanishing restriction distances along horizons tending to infinity give local J₁ convergence. -/
theorem j1Tendsto_of_restrict_dist
    (f : ℕ → DLoc) (g : DLoc)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hd : Tendsto
      (fun k => dist (DLoc.restrict (H k) g)
        (DLoc.restrict (H k) (f k))) atTop (𝓝 0)) :
    J1Tendsto (fun k => (f k).1) g.1 := by
  choose σ hσ using fun k => exists_timeChange_close (T := H k) (f k) g
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have he := hd.add diagonalTolerance_tendsto
  refine ⟨fun k => extendTimeChange (σ k), ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [he.eventually_lt_const (show 0 + 0 < ε by simpa using hε)] with k hk t
    change dist t (extendTimeChangeFun (σ k) t) < ε
    by_cases ht : (t : ℝ) ≤ (H k : ℝ)
    · rw [NNReal.dist_eq, extendTimeChangeFun_of_le (σ k) ht, abs_sub_comm]
      exact (hσ k ⟨t, t.2, ht⟩).1.trans hk
    · simpa [extendTimeChangeFun_of_lt (σ k) (lt_of_not_ge ht)] using hε
  · intro T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_atTop.mp hH) T,
      he.eventually_lt_const (show 0 + 0 < ε by simpa using hε)] with k hTk hk t ht
    have ht' : t ≤ H k := ht.trans hTk
    change dist (g.1 t) ((f k).1 (extendTimeChangeFun (σ k) t)) < ε
    rw [extendTimeChangeFun_of_le (σ k) (show (t : ℝ) ≤ (H k : ℝ) from ht')]
    exact (hσ k ⟨t, t.2, ht'⟩).2.trans hk

/-- Simultaneous almost sure equality of the paths and scalars preserves joint convergence. -/
theorem tendstoInLawJoint_congr_ae
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {ι : Type*} {u : Filter ι}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Y Y' : ∀ n, Ω n → ℝ≥0 → ℝ} {S S' : ∀ n, Ω n → E}
    {Z Z' : Ω' → ℝ≥0 → ℝ} {R R' : Ω' → E}
    (hY : ∀ n, Y n =ᵐ[μ n] Y' n) (hS : ∀ n, S n =ᵐ[μ n] S' n)
    (hZ : Z =ᵐ[ν] Z') (hR : R =ᵐ[ν] R') :
    TendstoInLawJoint u μ Y S ν Z R ↔ TendstoInLawJoint u μ Y' S' ν Z' R' := by
  suffices transfer : ∀ {Y Y' : ∀ n, Ω n → ℝ≥0 → ℝ} {S S' : ∀ n, Ω n → E}
      {Z Z' : Ω' → ℝ≥0 → ℝ} {R R' : Ω' → E},
      (∀ n, Y n =ᵐ[μ n] Y' n) → (∀ n, S n =ᵐ[μ n] S' n) →
      Z =ᵐ[ν] Z' → R =ᵐ[ν] R' →
      TendstoInLawJoint u μ Y S ν Z R → TendstoInLawJoint u μ Y' S' ν Z' R' from
    ⟨transfer hY hS hZ hR, transfer (fun n => (hY n).symm) (fun n => (hS n).symm) hZ.symm hR.symm⟩
  intro Y Y' S S' Z Z' R R' hY hS hZ hR h
  rcases h with ⟨hmY, hmZ, hcY, hcZ, hlim⟩
  refine ⟨fun n => ⟨fun t => ((hmY n).1 t).congr ((hY n).mono fun _ h => congrFun h t),
    (hmY n).2.congr (hS n)⟩, ⟨fun t => (hmZ.1 t).congr (hZ.mono fun _ h => congrFun h t),
      hmZ.2.congr hR⟩, ?_, ?_, ?_⟩
  · intro n
    filter_upwards [hcY n, hY n] with w hw he using he ▸ hw
  · filter_upwards [hcZ, hZ] with w hw he using he ▸ hw
  · intro F hF hb hc
    have hsource (n : ι) :
        (∫ w, F (Y n w, S n w) ∂μ n) = ∫ w, F (Y' n w, S' n w) ∂μ n := by
      apply integral_congr_ae
      filter_upwards [hY n, hS n] with w hw hs
      rw [hw, hs]
    have htarget : (∫ w, F (Z w, R w) ∂ν) = ∫ w, F (Z' w, R' w) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hZ, hR] with w hw hs
      rw [hw, hs]
    rw [← htarget]
    exact (hlim F hF hb hc).congr hsource

private theorem limsup_add_le_pnat (a b : ℕ+ → ℝ≥0∞) :
    limsup (fun n => a n + b n) atTop ≤ limsup a atTop + limsup b atTop := by
  have ht (f : ℕ+ → ℝ≥0∞) :
      Tendsto (fun m : ℕ+ => ⨆ n ≥ m, f n) atTop (𝓝 (limsup f atTop)) := by
    rw [atTop_basis.limsup_eq_iInf_iSup]
    simp only [mem_Ici, iInf_true]
    exact tendsto_atTop_iInf (fun m k h => iSup_le fun n => iSup_le fun hn =>
      le_iSup_of_le n (le_iSup_of_le (h.trans hn) le_rfl))
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds ((ht a).add (ht b)) fun m => ?_
  refine limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop m).mono fun n hn => ?_)
  exact add_le_add (le_iSup_of_le n (le_iSup_of_le hn le_rfl))
    (le_iSup_of_le n (le_iSup_of_le hn le_rfl))

/-- Weak convergence follows from coordinate laws and a diagonal criterion on good sets. -/
theorem tendsto_law_of_diagonal_closed
    {A : ℕ → Type*}
    [∀ k, MetricSpace (A k)]
    [∀ k, MeasurableSpace (A k)]
    [∀ k, BorelSpace (A k)]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (U : ∀ k n, Ω n → A k) (V : ∀ k, Ω' → A k)
    (f : ∀ n, Ω n → ℝ) (g : Ω' → ℝ)
    (good : ℕ → ∀ n, Set (Ω n))
    (hU : ∀ k n, Measurable (U k n))
    (hV : ∀ k, Measurable (V k))
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ =>
        ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n)) (U k n))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') (V k))))
    (herr : Tendsto
      (fun k => limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop)
      atTop (𝓝 0))
    (hdiag : ∀ᵐ w ∂ν, ∀ (k : ℕ → ℕ) (n : ℕ → ℕ+)
      (z : ∀ j, Ω (n j)),
      Tendsto k atTop atTop →
      (∀ j, k j < (n j : ℕ)) →
      (∀ j, z j ∈ good (k j) (n j)) →
      Tendsto (fun j => dist (U (k j) (n j) (z j))
        (V (k j) w)) atTop (𝓝 0) →
      Tendsto (fun j => f (n j) (z j)) atTop (𝓝 (g w))) :
    Tendsto
      (fun n : ℕ+ =>
        ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n)) (f n))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') g)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  have hsource (n : ℕ+) : ((μ n).map (f n)) C = μ n (f n ⁻¹' C) :=
    Measure.map_apply (hf n) hC.measurableSet
  have htarget : (ν.map g) C = ν (g ⁻¹' C) := Measure.map_apply hg hC.measurableSet
  change limsup (fun n => ((μ n).map (f n)) C) atTop ≤ (ν.map g) C
  simp only [hsource, htarget]
  -- Close the images of the good witnesses for the fixed closed test set.
  let image (k : ℕ) : Set (A k) :=
    {x | ∃ (n : ℕ+) (w : Ω n), k < (n : ℕ) ∧ w ∈ good k n ∧ f n w ∈ C ∧ U k n w = x}
  let hit (k : ℕ) : Set Ω' := V k ⁻¹' closure (image k)
  let tail (m : ℕ) : Set Ω' := ⋃ k : Ici m, hit k
  have hhit (k : ℕ) : MeasurableSet (hit k) :=
    isClosed_closure.measurableSet.preimage (hV k)
  have htail (m : ℕ) : MeasurableSet (tail m) := MeasurableSet.iUnion fun k => hhit k
  have hanti : Antitone tail := by
    intro m k h w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨⟨i, h.trans i.2⟩, hi⟩
  have habove (k : ℕ) :
      limsup (fun n => μ n (f n ⁻¹' C)) atTop ≤
        ν (tail k) + limsup (fun n => μ n (good k n)ᶜ) atTop := by
    have hcompact := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hconv k)
      (F := closure (image k)) isClosed_closure
    change limsup (fun n => ((μ n).map (U k n)) (closure (image k))) atTop ≤
      (ν.map (V k)) (closure (image k)) at hcompact
    have hu (n : ℕ+) : ((μ n).map (U k n)) (closure (image k)) =
        μ n (U k n ⁻¹' closure (image k)) :=
      Measure.map_apply (hU k n) isClosed_closure.measurableSet
    simp only [hu, Measure.map_apply (hV k) isClosed_closure.measurableSet] at hcompact
    have hb : ∀ᶠ n : ℕ+ in atTop, μ n (f n ⁻¹' C) ≤
        μ n (U k n ⁻¹' closure (image k)) + μ n (good k n)ᶜ := by
      let m : ℕ+ := ⟨k + 1, Nat.zero_lt_succ k⟩
      filter_upwards [eventually_ge_atTop m] with n hn
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro w hw
      by_cases hwgood : w ∈ good k n
      · exact Or.inl (subset_closure ⟨n, w, hn, hwgood, hw, rfl⟩)
      · exact Or.inr hwgood
    have hhit_tail : hit k ⊆ tail k := by
      intro w hw
      exact mem_iUnion.mpr ⟨(⟨k, mem_Ici.mpr le_rfl⟩ : Ici k), hw⟩
    exact ((limsup_le_limsup hb).trans (limsup_add_le_pnat _ _)).trans
      (add_le_add_left (hcompact.trans (measure_mono hhit_tail)) _)
  -- Membership in every tail supplies arbitrarily large horizons for the diagonal.
  have hsubset : (⋂ m, tail m) ≤ᵐ[ν] g ⁻¹' C := by
    filter_upwards [hdiag] with w hw
    intro hmem
    have hwitness (j : ℕ) : ∃ (k : ℕ) (n : ℕ+) (z : Ω n),
        j ≤ k ∧ k < (n : ℕ) ∧ z ∈ good k n ∧ f n z ∈ C ∧
          dist (U k n z) (V k w) < 1 / ((j : ℝ) + 1) := by
      obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hmem j)
      obtain ⟨x, ⟨n, z, hn, hz, hzC, rfl⟩, hx⟩ :=
        Metric.mem_closure_iff.mp hk (1 / ((j : ℝ) + 1)) (by positivity)
      exact ⟨k, n, z, k.2, hn, hz, hzC, by simpa only [dist_comm] using hx⟩
    choose k n z hkj hn hz hzC hd using hwitness
    exact hC.mem_of_tendsto (hw k n z (tendsto_atTop_mono hkj tendsto_id) hn hz
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hd j).le) diagonalTolerance_tendsto))
      (Eventually.of_forall hzC)
  have htailLim := tendsto_measure_iInter_atTop (μ := ν)
    (fun m => (htail m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds (htailLim.add herr) habove
  exact (by simpa only [add_zero] using hlim :
    limsup (fun n => μ n (f n ⁻¹' C)) atTop ≤ ν (⋂ m, tail m)).trans (measure_mono_ae hsubset)

private noncomputable def clippedIdentity (C : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-|C|) (min |C| x), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * |C|) (by
      intro x y
      have hb (z : ℝ) : -|C| ≤ max (-|C|) (min |C| z) ∧ max (-|C|) (min |C| z) ≤ |C| :=
        ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
      change dist (max (-|C|) (min |C| x)) (max (-|C|) (min |C| y)) ≤ 2 * |C|
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])

private theorem clippedIdentity_eq {C x : ℝ} (h : |x| ≤ C) : clippedIdentity C x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp (h.trans (le_abs_self C))
  change max (-|C|) (min |C| x) = x
  rw [min_eq_right hr, max_eq_right hl]

/-- Joint weak convergence on horizons tending to infinity implies local J₁ convergence in law. -/
theorem tendstoInLawJoint_of_restrict
    {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → DLoc) (S : ∀ n, Ω n → E)
    (Z : Ω' → DLoc) (R : Ω' → E)
    (hY : ∀ n, Measurable (Y n))
    (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict (H k) (Y n ω), S n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω))))) :
    TendstoInLawJoint atTop μ
      (fun n ω => (Y n ω).1) S ν
      (fun ω => (Z ω).1) R := by
  have hmY (n : ℕ+) (t : ℝ≥0) : Measurable (fun w => (Y n w).1 t) :=
    (DLoc.measurable_eval t).comp (hY n)
  have hmZ (t : ℝ≥0) : Measurable (fun w => (Z w).1 t) := (DLoc.measurable_eval t).comp hZ
  refine ⟨fun n => ⟨fun t => (hmY n t).aemeasurable, (hS n).aemeasurable⟩,
    ⟨fun t => (hmZ t).aemeasurable, hR.aemeasurable⟩,
    fun n => Eventually.of_forall fun w => (Y n w).2,
    Eventually.of_forall fun w => (Z w).2, ?_⟩
  intro F hF hbounded hcont
  let f (n : ℕ+) (w : Ω n) := F ((Y n w).1, S n w)
  let g (w : Ω') := F ((Z w).1, R w)
  have hf (n : ℕ+) : Measurable (f n) := hF.comp ((Measurable.of_eval (hmY n)).prodMk (hS n))
  have hg : Measurable g := hF.comp ((Measurable.of_eval hmZ).prodMk hR)
  let U (k : ℕ) (n : ℕ+) (w : Ω n) := (DLoc.restrict (H k) (Y n w), S n w)
  let V (k : ℕ) (w : Ω') := (DLoc.restrict (H k) (Z w), R w)
  have hU (k : ℕ) (n : ℕ+) : Measurable (U k n) :=
    ((DLoc.measurable_restrict (H k)).comp (hY n)).prodMk (hS n)
  have hV (k : ℕ) : Measurable (V k) :=
    ((DLoc.measurable_restrict (H k)).comp hZ).prodMk hR
  have hdiag := tendsto_law_of_diagonal_closed U V f g (fun _ _ => univ) hU hV hf hg hconv
  have hweak := hdiag (by simp) (Eventually.of_forall (fun w k n z hk _ _ hd => by
    have hpath : Tendsto
        (fun j => dist (DLoc.restrict (H (k j)) (Z w))
          (DLoc.restrict (H (k j)) (Y (n j) (z j)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hd
      rw [dist_comm, Prod.dist_eq]
      exact le_max_left _ _
    have hscalar : Tendsto (fun j => S (n j) (z j)) atTop (𝓝 (R w)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hd
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact hcont (fun j => (Y (n j) (z j)).1) (Z w).1 _ _
      (fun j => (Y (n j) (z j)).2) (Z w).2
      (j1Tendsto_of_restrict_dist _ _ (H ∘ k) (hH.comp hk) hpath) hscalar))
  obtain ⟨C, hC⟩ := hbounded
  have hsource (n : ℕ+) :
      (∫ x, clippedIdentity C x ∂(μ n).map (f n)) = ∫ w, f n w ∂μ n := by
    rw [integral_map (hf n).aemeasurable (clippedIdentity C).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => clippedIdentity_eq (hC _))
  have htarget :
      (∫ x, clippedIdentity C x ∂ν.map g) = ∫ w, g w ∂ν := by
    rw [integral_map hg.aemeasurable (clippedIdentity C).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => clippedIdentity_eq (hC _))
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (clippedIdentity C)
  change Tendsto (fun n => ∫ x, clippedIdentity C x ∂(μ n).map (f n)) atTop
    (𝓝 (∫ x, clippedIdentity C x ∂ν.map g)) at hlim
  rw [htarget] at hlim
  exact hlim.congr hsource

private theorem probabilityMap_comp {W X V : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace V]
    (p : ProbabilityMeasure W) {f : W → X} {g : X → V} (hf : Measurable f) (hg : Measurable g) :
    ProbabilityMeasure.map (ProbabilityMeasure.map p f) g =
      ProbabilityMeasure.map p (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

/-- Weak convergence on horizons tending to infinity implies local J₁ convergence in law. -/
theorem tendstoInLaw_of_restrict
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → DLoc) (Z : Ω' → DLoc)
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict (H k) (Y n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω))))) :
    TendstoInLaw atTop μ (fun n ω => (Y n ω).1) ν (fun ω => (Z ω).1) := by
  refine tendstoInLawJoint_of_restrict (E := Unit) Y (fun _ _ => ()) Z (fun _ => ())
    hY (fun _ => measurable_const) hZ measurable_const H hH fun k => ?_
  let addUnit (x : D (H k : ℝ) ℝ) : D (H k : ℝ) ℝ × Unit := (x, ())
  have hcontinuous : Continuous addUnit := continuous_id.prodMk continuous_const
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hconv k) hcontinuous
  have hs (n : ℕ+) := probabilityMap_comp (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
    ((DLoc.measurable_restrict (H k)).comp (hY n)) hcontinuous.measurable
  have hz := probabilityMap_comp (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
    ((DLoc.measurable_restrict (H k)).comp hZ) hcontinuous.measurable
  exact hz ▸ h.congr hs

end SelfSimilarMarkovChains
