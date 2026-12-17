/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import SelfSimilarMarkovChains.Proofs.BesselUniquenessMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Localization of the stopped Bessel martingale problem

A smooth function on the positive half-line coincides near any positive compact interval with a
smooth compactly supported test (`exists_besselTest_eq_near_Icc`). Stopping a solution at the
exit time of a positive annulus (`besselExitTime`, `isStoppingTime_besselExitTime`) therefore
gives the martingale identity for every smooth test
(`SolvesBesselMartingaleProblem.setIntegral_stopped_test`) and constant expectation for
harmonic tests (`SolvesBesselMartingaleProblem.integral_harmonic_stopped`). For nonnegative
index, paths started at a positive point stay positive
(`SolvesBesselMartingaleProblem.ae_pos_of_nonneg_index`), and bounded tests with bounded
generator satisfy the unrestricted identity
(`SolvesBesselMartingaleProblem.setIntegral_bounded_besselTest`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

private abbrev Paths := C(ℝ≥0, ℝ)
private abbrev coord (t : ℝ≥0) (w : Paths) : ℝ := w t
private abbrev history := pathFiltration coord measurable_coordinate

open scoped ContDiff

private lemma generator_congr_eventually {ν y : ℝ} {f g : ℝ → ℝ}
    (h : f =ᶠ[𝓝 y] g) : besselGenerator ν f y = besselGenerator ν g y := by
  simp only [besselGenerator, h.deriv_eq, h.deriv.deriv_eq]

/-- Every smooth function on the positive half-line agrees near a positive compact
interval with a smooth compactly supported test for the Bessel generator. -/
theorem exists_besselTest_eq_near_Icc {l b : ℝ} (hl : 0 < l) (hlb : l ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioi 0 ∧
      ∀ y ∈ Icc l b, g =ᶠ[𝓝 y] f := by
  let c := (l + b) / 2
  let χ : ContDiffBump c :=
    { rIn := (b - l) / 2 + l / 4
      rOut := (b - l) / 2 + l / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hχ : tsupport (χ : ℝ → ℝ) ⊆ Ioi 0 := by
    intro y hy
    rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    change 0 < y
    change -((b - l) / 2 + l / 3) ≤ y - c ∧
      y - c ≤ (b - l) / 2 + l / 3 at hy
    dsimp [c] at hy
    linarith [hy.1]
  let g := (χ : ℝ → ℝ) * f
  have hg : tsupport g ⊆ Ioi 0 := tsupport_mul_subset_left.trans hχ
  refine ⟨g, contDiff_iff_contDiffAt.2 (fun y => ?_), χ.hasCompactSupport.mul_right, hg, ?_⟩
  · by_cases hy : y ∈ Ioi (0 : ℝ)
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_Ioi.mem_nhds hy))
    · have hzero : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 y] g := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show y ∉ tsupport g from
          fun hy' => hy (hg hy'))] with z hz
        exact (image_eq_zero_of_notMem_tsupport hz).symm
      exact contDiffAt_const.congr_of_eventuallyEq hzero.symm
  · intro y hy
    have hy' : y ∈ Metric.ball c χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -((b - l) / 2 + l / 4) < y - c ∧
        y - c < (b - l) / 2 + l / 4
      dsimp [c]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hy'] with z hz
    change χ z * f z = f z
    rw [show χ z = 1 from hz, one_mul]

/-- The extension of the Bessel generator by zero is continuous for every admissible test. -/
theorem continuous_besselGenerator_of_tsupport {ν : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioi 0) :
    Continuous (besselGenerator ν f) := by
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdSmooth : ContDiff ℝ ∞ (deriv f) :=
    ContDiff.deriv' (n := ∞) (by simpa using hf)
  have hdd : Continuous (deriv (deriv f)) := hdSmooth.continuous_deriv (by simp)
  apply continuous_iff_continuousAt.2
  intro y
  by_cases hy : 0 < y
  · have hloc : besselGenerator ν f =ᶠ[𝓝 y] fun z =>
        deriv (deriv f) z / 2 + (2 * ν + 1) / (2 * z) * deriv f z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact ite_eq_left hz
    exact ((hdd.continuousAt.div_const 2).add
      ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero two_ne_zero hy.ne')).mul hd.continuousAt)).congr hloc.symm
  · have hv : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show y ∉ tsupport f from fun h => hy (hs h))] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hgen : besselGenerator ν f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hv.deriv, hv.deriv.deriv] with z h₁ h₂
      simp only [deriv_const] at h₁ h₂
      simp [besselGenerator, h₁, h₂]
    exact continuousAt_const.congr hgen.symm

private noncomputable def closedHit (F : Set ℝ) (w : Paths) : WithTop ℝ≥0 := by
  classical
  exact if ∃ t, w t ∈ F then (sInf {t | w t ∈ F} : ℝ≥0) else ⊤

private lemma isLeast_hit {F : Set ℝ} (hF : IsClosed F) (w : Paths)
    (h : ∃ t, w t ∈ F) : IsLeast {t | w t ∈ F} (sInf {t | w t ∈ F}) := by
  obtain ⟨t, ht⟩ := h
  have hc : IsCompact (Iic t ∩ {s | w s ∈ F}) := by
    have ht : IsCompact (Iic t) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    exact ht.inter_right (hF.preimage w.continuous)
  obtain ⟨r, hr⟩ := hc.exists_isLeast ⟨t, le_rfl, ht⟩
  have hleast : IsLeast {s | w s ∈ F} r := by
    refine ⟨hr.1.2, fun s hs => ?_⟩
    by_cases hst : s ≤ t
    · exact hr.2 ⟨hst, hs⟩
    · exact hr.1.1.trans (le_of_not_ge hst)
  rwa [hleast.csInf_eq]

private lemma closedHit_le_iff {F : Set ℝ} (hF : IsClosed F) (w : Paths) (t : ℝ≥0) :
    closedHit F w ≤ t ↔ ∃ s ≤ t, w s ∈ F := by
  classical
  by_cases hh : ∃ s, w s ∈ F
  · rw [closedHit, ite_eq_left hh, WithTop.coe_le_coe]
    have hs := isLeast_hit hF w hh
    exact ⟨fun ht => ⟨_, ht, hs.1⟩, fun ⟨s, ht, hmem⟩ => (hs.2 hmem).trans ht⟩
  · rw [closedHit, ite_eq_right hh]
    exact ⟨fun ht => (WithTop.coe_ne_top (top_unique ht)).elim, fun ⟨s, _, hs⟩ => (hh ⟨s, hs⟩).elim⟩

private lemma isStoppingTime_closedHit {F : Set ℝ} (hF : IsClosed F) :
    IsStoppingTime history (closedHit F) := by
  intro t
  have ht : IsCompact (Iic t) := by
    rw [← Icc_bot]
    exact isCompact_Icc
  let : CompactSpace (Iic t) := isCompact_iff_compactSpace.mp ht
  let W (w : Paths) : C(Iic t, ℝ) := w.restrict (Iic t)
  have hW : @Measurable Paths C(Iic t, ℝ) (history t) inferInstance W :=
    (@ContinuousMap.measurable_iff_eval (Iic t) ℝ _ _ _ _ _ _ _ _ Paths (history t) W).2
      fun s => measurable_coord_history s.2
  have hopen : IsOpen {v : C(Iic t, ℝ) | MapsTo v univ Fᶜ} := by
    exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hF.isOpen_compl
  have he : {w | closedHit F w ≤ (t : WithTop ℝ≥0)} =
      W ⁻¹' ({v : C(Iic t, ℝ) | MapsTo v univ Fᶜ}ᶜ) := by
    classical
    ext w
    rw [mem_ofPred_eq, closedHit_le_iff hF]
    change (∃ s ≤ t, w s ∈ F) ↔ ¬ (∀ v : Iic t, v ∈ (univ : Set (Iic t)) → w v ∉ F)
    simp
  rw [he]
  exact hW hopen.measurableSet.compl

private noncomputable def dyadicUp (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (((⌈(r : ℝ) * 2 ^ n⌉₊ : ℕ) : ℝ) / 2 ^ n)

private noncomputable def roundedTime (t : ℝ≥0) (n : ℕ) (τ : WithTop ℝ≥0) : ℝ≥0 :=
  min t (dyadicUp n (τ.untopD 0))

private lemma coe_dyadicUp (n : ℕ) (r : ℝ≥0) :
    (dyadicUp n r : ℝ) = (((⌈(r : ℝ) * 2 ^ n⌉₊ : ℕ) : ℝ) / 2 ^ n) := by
  rw [dyadicUp, Real.coe_toNNReal]
  positivity

private lemma le_dyadicUp (n : ℕ) (r : ℝ≥0) : r ≤ dyadicUp n r := by
  rw [← NNReal.coe_le_coe, coe_dyadicUp]
  apply (le_div_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).2
  exact Nat.le_ceil _

private lemma tendsto_dyadicUp (r : ℝ≥0) :
    Tendsto (fun n => dyadicUp n r) atTop (𝓝 r) := by
  apply NNReal.tendsto_coe.1
  simp_rw [coe_dyadicUp]
  exact (tendsto_nat_ceil_mul_div_atTop r.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))

private lemma roundedTime_le (t : ℝ≥0) (n : ℕ) (τ : WithTop ℝ≥0) :
    roundedTime t n τ ≤ t := min_le_left _ _

private lemma le_roundedTime {t r : ℝ≥0} {τ : WithTop ℝ≥0}
    (hτ : τ = (r : WithTop ℝ≥0)) (hrt : r ≤ t) (n : ℕ) : r ≤ roundedTime t n τ := by
  rw [roundedTime, hτ, WithTop.untopD_coe]
  exact le_min hrt (le_dyadicUp n r)

private lemma tendsto_roundedTime {t r : ℝ≥0} {τ : WithTop ℝ≥0}
    (hτ : τ = (r : WithTop ℝ≥0)) :
    Tendsto (fun n => roundedTime t n τ) atTop (𝓝 (min t r)) := by
  simpa only [roundedTime, hτ, WithTop.untopD_coe] using
    tendsto_const_nhds.min (tendsto_dyadicUp r)

private lemma countable_range_roundedTime {Ω : Type*} (t : ℝ≥0) (n : ℕ) (τ : Ω → WithTop ℝ≥0) :
    (Set.range (fun f => (roundedTime t n (τ f) : WithTop ℝ≥0))).Countable := by
  apply (Set.countable_range (fun k : ℕ =>
    (min t (Real.toNNReal ((k : ℝ) / 2 ^ n)) : WithTop ℝ≥0))).mono
  rintro _ ⟨f, rfl⟩
  refine ⟨⌈(((τ f).untopD 0 : ℝ≥0) : ℝ) * 2 ^ n⌉₊, ?_⟩
  simp only [roundedTime, dyadicUp]
  norm_cast

private lemma dyadicUp_le_iff {n : ℕ} {r s : ℝ≥0} :
    dyadicUp n r ≤ s ↔ (r : ℝ) * 2 ^ n ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ := by
  rw [← NNReal.coe_le_coe, coe_dyadicUp, div_le_iff₀ (by positivity)]
  constructor
  · intro h
    have hc : ⌈(r : ℝ) * 2 ^ n⌉₊ ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ := by
      by_cases hz : ⌈(r : ℝ) * 2 ^ n⌉₊ = 0
      · simp [hz]
      · exact (Nat.le_floor_iff' hz).2 h
    exact (Nat.ceil_le).1 hc
  · intro h
    have hn := (Nat.ceil_le).2 h
    have hn' : (⌈(r : ℝ) * 2 ^ n⌉₊ : ℝ) ≤ (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) := by
      exact_mod_cast hn
    exact hn'.trans (Nat.floor_le (by positivity : 0 ≤ (s : ℝ) * 2 ^ n))

private lemma roundedTime_le_iff {n : ℕ} {t r s : ℝ≥0} {τ : WithTop ℝ≥0}
    (hτ : τ = (r : WithTop ℝ≥0)) (hst : s < t) :
    roundedTime t n τ ≤ s ↔ (r : ℝ) * 2 ^ n ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ := by
  constructor
  · intro h
    apply dyadicUp_le_iff.mp
    rw [roundedTime, hτ, WithTop.untopD_coe] at h
    have hut : dyadicUp n r ≤ t := by
      by_contra hn
      have htn : t ≤ dyadicUp n r := le_of_not_ge hn
      rw [min_eq_left htn] at h
      exact (not_le_of_gt hst) h
    rwa [min_eq_right hut] at h
  · intro h
    have hu : dyadicUp n r ≤ s := dyadicUp_le_iff.mpr h
    rw [roundedTime, hτ, WithTop.untopD_coe]
    exact (min_le_right _ _).trans hu

private lemma isStoppingTime_roundedTime {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ f, τ f ≤ t) (n : ℕ) :
    IsStoppingTime ℱ (fun f => (roundedTime t n (τ f) : WithTop ℝ≥0)) := by
  intro s
  by_cases hst : s < t
  · have hset : {f : Ω | (roundedTime t n (τ f) : WithTop ℝ≥0) ≤ s} =
        {f : Ω | τ f ≤ (Real.toNNReal
          (((⌊(s : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n) : WithTop ℝ≥0)} := by
      ext f
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
      have hfin : τ f ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le f)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← hr, WithTop.coe_le_coe,
        roundedTime_le_iff (τ := ((r : ℝ≥0) : WithTop ℝ≥0)) rfl hst]
      constructor
      · intro h
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
        exact (le_div_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).2 h
      · intro h
        have hr : (r : ℝ) ≤
            (((⌊(s : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n) := by
          have hr' : r ≤ Real.toNNReal
              (((⌊(s : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n) := h
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)] at hr'
          exact hr'
        calc
          (r : ℝ) * 2 ^ n ≤ (((⌊(s : ℝ) * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n) * 2 ^ n :=
            mul_le_mul_of_nonneg_right hr (by positivity)
          _ = (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ) := div_mul_cancel₀ _ (by positivity)
    rw [hset]
    exact ℱ.mono (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))) _ (hτ _)
  · have hset : {f : Ω | (roundedTime t n (τ f) : WithTop ℝ≥0) ≤ s} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, WithTop.coe_le_coe]
      exact (roundedTime_le t n (τ f)).trans (le_of_not_gt hst)
    rw [hset]
    exact MeasurableSet.univ

private lemma untopA_coe_nnreal (r : ℝ≥0) :
    ((r : WithTop ℝ≥0).untopA) = r := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  exact (WithTop.untop_eq_iff _).2 rfl

private lemma setIntegral_stoppedValue_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {P : Measure Ω}
    [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcont : ∀ w, Continuous fun s => M s w) {s t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hs : ∀ w, (s : WithTop ℝ≥0) ≤ τ w)
    (ht : ∀ w, τ w ≤ t) {B : ℝ}
    (hB : ∀ r ≤ t, ∀ w, ‖M r w‖ ≤ B) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, stoppedValue M τ w ∂P) = ∫ w in A, M t w ∂P := by
  let r (n : ℕ) (w : Ω) : ℝ≥0 := roundedTime t n (τ w)
  let σ (n : ℕ) (w : Ω) : WithTop ℝ≥0 := r n w
  have hσ (n : ℕ) : IsStoppingTime ℱ (σ n) := isStoppingTime_roundedTime hτ ht n
  have hr_t (n : ℕ) (w : Ω) : r n w ≤ t := roundedTime_le t n (τ w)
  have hr_s (n : ℕ) (w : Ω) : s ≤ r n w := by
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (ht w))
    have hvt : v ≤ t := WithTop.coe_le_coe.mp (hv ▸ ht w)
    exact (WithTop.coe_le_coe.mp (hv ▸ hs w)).trans (le_roundedTime hv.symm hvt n)
  have hval (n : ℕ) (w : Ω) : stoppedValue M (σ n) w = M (r n w) w := by
    exact congrArg (fun v => M v w) (untopA_coe_nnreal _)
  have hvalue (n : ℕ) := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    (hσ n) (fun w => WithTop.coe_le_coe.mpr (hr_t n w)) (countable_range_roundedTime t n τ)
  have hA' : MeasurableSet A := ℱ.le s A hA
  have heq (n : ℕ) : (∫ w in A, M (r n w) w ∂P) = ∫ w in A, M t w ∂P := by
    have hh := (hσ n).le_measurableSpace_of_const_le
      (fun w => WithTop.coe_le_coe.mpr (hr_s n w)) A hA
    calc
      _ = ∫ w in A, stoppedValue M (σ n) w ∂P := by simp only [hval]
      _ = ∫ w in A, (P[M t | (hσ n).measurableSpace]) w ∂P :=
        setIntegral_congr_ae hA' ((hvalue n).mono fun _ h _ => h)
      _ = _ := setIntegral_condExp (hσ n).measurableSpace_le (hM.integrable t) hh
  have hlim : Tendsto (fun n => ∫ w in A, M (r n w) w ∂P) atTop
      (𝓝 (∫ w in A, stoppedValue M τ w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hh := integrable_condExp.congr (hvalue n).symm
      rw [funext (hval n)] at hh
      exact hh.aestronglyMeasurable.restrict
    · exact fun n => ae_of_all _ fun w => hB _ (hr_t n w) _
    · refine ae_of_all _ fun w => ?_
      obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top (ht w))
      have ht' : v ≤ t := WithTop.coe_le_coe.mp (hv ▸ ht w)
      have hd : Tendsto (fun n => r n w) atTop (𝓝 v) := by
        simpa [min_eq_right ht'] using tendsto_roundedTime (t := t) hv.symm
      change Tendsto (fun n => M (r n w) w) atTop (𝓝 (M (τ w).untopA w))
      rw [← hv, untopA_coe_nnreal]
      exact (hcont w).continuousAt.tendsto.comp hd
  exact tendsto_nhds_unique hlim (by simpa only [heq] using tendsto_const_nhds)

private lemma norm_le_of_continuous_compact {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) : ∃ C ≥ 0, ∀ y, ‖f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · exact (hC y hy).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact le_max_right _ _

private lemma hasCompactSupport_besselGenerator {ν : ℝ} {f : ℝ → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (besselGenerator ν f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf ?_
  intro y hy
  by_contra hn
  have hn' : y ∉ tsupport (deriv f) := fun h => hn (tsupport_deriv_subset h)
  have hn'' : y ∉ tsupport (deriv (deriv f)) := fun h => hn' (tsupport_deriv_subset h)
  have hzero : besselGenerator ν f y = 0 := by
    simp [besselGenerator, image_eq_zero_of_notMem_tsupport hn',
      image_eq_zero_of_notMem_tsupport hn'']
  exact hy hzero

private noncomputable abbrev besselTestProcess (ν : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) (w : Paths) : ℝ :=
  f (w t) - f (w 0) - ∫ r in (0 : ℝ)..t, besselGenerator ν f (w r.toNNReal)

private lemma continuous_besselTestProcess {ν : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Ioi 0) (w : Paths) :
    Continuous (fun t => besselTestProcess ν f t w) := by
  have hcont : Continuous fun r : ℝ => besselGenerator ν f (w r.toNNReal) :=
    (continuous_besselGenerator_of_tsupport hf hs).comp (w.continuous.comp continuous_real_toNNReal)
  have hint := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hcont.intervalIntegrable a b) 0
  exact ((hf.continuous.comp w.continuous).sub continuous_const).sub
    (hint.comp NNReal.continuous_coe)

private lemma bounded_besselTestProcess {ν : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) (T : ℝ≥0) :
    ∃ B, ∀ t ≤ T, ∀ w, ‖besselTestProcess ν f t w‖ ≤ B := by
  obtain ⟨C, _, hC⟩ := norm_le_of_continuous_compact hf.continuous hfc
  obtain ⟨D, hD₀, hD⟩ := norm_le_of_continuous_compact
    (continuous_besselGenerator_of_tsupport hf hs) (hasCompactSupport_besselGenerator hfc)
  refine ⟨C + C + D * T, fun t ht w => ?_⟩
  have hI : ‖∫ r in (0 : ℝ)..t, besselGenerator ν f (w r.toNNReal)‖ ≤ D * t := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (fun r _ => hD (w r.toNNReal))
    simpa [abs_of_nonneg t.coe_nonneg] using hh
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))
    (hI.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hD₀)))

/-- The first exit of a continuous path from an open annulus on the positive half-line. -/
noncomputable def besselExitTime (l b : ℝ) (w : C(ℝ≥0, ℝ)) : WithTop ℝ≥0 :=
  closedHit (Ioo l b)ᶜ w

/-- The first exit of a continuous path from an open annulus is a stopping time. -/
theorem isStoppingTime_besselExitTime (l b : ℝ) :
    IsStoppingTime (pathFiltration (fun s (w : C(ℝ≥0, ℝ)) => w s) measurable_coordinate)
      (besselExitTime l b) :=
  isStoppingTime_closedHit isOpen_Ioo.isClosed_compl

private lemma besselExitTime_le_iff {l b : ℝ} {w : Paths} {t : ℝ≥0} :
    besselExitTime l b w ≤ t ↔ ∃ s ≤ t, w s ∉ Ioo l b :=
  closedHit_le_iff isOpen_Ioo.isClosed_compl w t

private lemma mem_Ioo_of_lt_exit {l b : ℝ} {w : Paths} {r : ℝ≥0}
    (hr : (r : WithTop ℝ≥0) < besselExitTime l b w) : w r ∈ Ioo l b := by
  by_contra hn
  exact hr.not_ge (besselExitTime_le_iff.mpr ⟨r, le_rfl, hn⟩)

private lemma mem_Icc_of_le_exit {l b : ℝ} {w : Paths} {r : ℝ≥0}
    (hw : w 0 ∈ Ioo l b) (hr : (r : WithTop ℝ≥0) ≤ besselExitTime l b w) :
    w r ∈ Icc l b := by
  constructor
  · by_contra! h
    obtain ⟨q, hq, hv⟩ := intermediate_value_Icc' (show 0 ≤ r by positivity)
      w.continuous.continuousOn (show l ∈ Icc (w r) (w 0) from ⟨h.le, hw.1.le⟩)
    have hqr : q < r := hq.2.lt_of_ne (by rintro rfl; exact h.ne hv)
    have hi := mem_Ioo_of_lt_exit ((WithTop.coe_lt_coe.mpr hqr).trans_le hr)
    exact hi.1.ne' hv
  · by_contra! h
    obtain ⟨q, hq, hv⟩ := intermediate_value_Icc (show 0 ≤ r by positivity)
      w.continuous.continuousOn (show b ∈ Icc (w 0) (w r) from ⟨hw.2.le, h.le⟩)
    have hqr : q < r := hq.2.lt_of_ne (by rintro rfl; exact h.ne' hv)
    have hi := mem_Ioo_of_lt_exit ((WithTop.coe_lt_coe.mpr hqr).trans_le hr)
    exact hi.2.ne hv

private lemma coe_untopA_min (t : ℝ≥0) (r : WithTop ℝ≥0) :
    ((min (t : WithTop ℝ≥0) r).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) r := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (t : WithTop ℝ≥0) r))
  rw [← hs, untopA_coe_nnreal]

private lemma integrable_stoppedProcess_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {P : Measure Ω}
    [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcont : ∀ w, Continuous fun s => M s w) (t : ℝ≥0) {B : ℝ}
    (hB : ∀ r ≤ t, ∀ w, ‖M r w‖ ≤ B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Integrable (stoppedProcess M τ t) P := by
  have hp := hM.stronglyAdapted.isStronglyProgressive_of_continuous hcont
  have hm := hp.stronglyMeasurable_stoppedProcess hτ t
  refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun w => ?_)
  apply hB _ _ w
  exact WithTop.coe_le_coe.mp (by rw [coe_untopA_min]; exact min_le_left _ _)

private lemma setIntegral_stoppedProcess_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {P : Measure Ω}
    [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcont : ∀ w, Continuous fun s => M s w) {s t : ℝ≥0} (hst : s ≤ t) {B : ℝ}
    (hB : ∀ r ≤ t, ∀ w, ‖M r w‖ ≤ B) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, stoppedProcess M τ s w ∂P) = ∫ w in A, stoppedProcess M τ t w ∂P := by
  let E : Set Ω := {w | τ w ≤ (s : WithTop ℝ≥0)}
  have hE : MeasurableSet[ℱ s] E := hτ s
  have hEm : MeasurableSet E := ℱ.le s E hE
  have h₁ : (∫ w in A ∩ E, stoppedProcess M τ s w ∂P) =
      ∫ w in A ∩ E, stoppedProcess M τ t w ∂P := by
    apply setIntegral_congr_fun (ℱ.le s _ (hA.inter hE))
    intro w hw
    rw [stoppedProcess_eq_of_ge hw.2,
      stoppedProcess_eq_of_ge (hw.2.trans (WithTop.coe_le_coe.mpr hst))]
  let ρ (w : Ω) := max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ w))
  have hρ : IsStoppingTime ℱ ρ :=
    (isStoppingTime_const _ s).max ((isStoppingTime_const _ t).min hτ)
  have hρt (w : Ω) : ρ w ≤ t := max_le (WithTop.coe_le_coe.mpr hst) (min_le_left _ _)
  have hρs (w : Ω) : (s : WithTop ℝ≥0) ≤ ρ w := le_max_left _ _
  have hAE : MeasurableSet[ℱ s] (A \ E) := hA.diff hE
  have hAEm : MeasurableSet (A \ E) := ℱ.le s _ hAE
  have h₂ : (∫ w in A \ E, stoppedProcess M τ s w ∂P) =
      ∫ w in A \ E, stoppedProcess M τ t w ∂P := by
    calc
      _ = ∫ w in A \ E, M s w ∂P := by
        apply setIntegral_congr_fun hAEm
        intro w hw
        exact stoppedProcess_eq_of_le (le_of_not_ge hw.2)
      _ = ∫ w in A \ E, M t w ∂P := hM.setIntegral_eq hst hAE
      _ = ∫ w in A \ E, stoppedValue M ρ w ∂P :=
        (setIntegral_stoppedValue_eq hM hcont hρ hρs hρt hB hAE).symm
      _ = _ := by
        apply setIntegral_congr_fun hAEm
        intro w hw
        have hmin : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ w) :=
          le_min (WithTop.coe_le_coe.mpr hst) (le_of_not_ge hw.2)
        change M ((ρ w).untopA) w = M ((min (t : WithTop ℝ≥0) (τ w)).untopA) w
        rw [show ρ w = _ from max_eq_right hmin]
  have hIs := integrable_stoppedProcess_of_bound hM hcont s
    (fun r hr => hB r (hr.trans hst)) hτ
  have hIt := integrable_stoppedProcess_of_bound hM hcont t hB hτ
  rw [← integral_inter_add_sdiff hEm hIs.integrableOn,
    ← integral_inter_add_sdiff hEm hIt.integrableOn, h₁, h₂]

/-- On a positive annulus the stopped martingale identity applies to every smooth test on the
positive half-line. The generator is integrated up to the stopped time. -/
theorem SolvesBesselMartingaleProblem.setIntegral_stopped_test
    {ν x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : SolvesBesselMartingaleProblem ν x P)
    {l b : ℝ} (hl : 0 < l) (hx : x ∈ Ioo l b) {u t : ℝ≥0} (hut : u ≤ t)
    {A : Set C(ℝ≥0, ℝ)}
    (hA : MeasurableSet[pathFiltration (fun s (w : C(ℝ≥0, ℝ)) => w s) measurable_coordinate u] A)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    let M (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) :=
      let r := (min (s : WithTop ℝ≥0) (besselExitTime l b w)).untopA
      f (w r) - f (w 0) - ∫ a in (0 : ℝ)..(r : ℝ), besselGenerator ν f (w a.toNNReal)
    (∫ w in A, M u w ∂P) = ∫ w in A, M t w ∂P := by
  let := hP.prob
  obtain ⟨g, hg, hgc, hgs, hge⟩ := exists_besselTest_eq_near_Icc hl (hx.1.trans hx.2).le hf
  obtain ⟨B, hB⟩ := bounded_besselTestProcess hg hgc hgs t
  let τ := besselExitTime l b
  have hh := setIntegral_stoppedProcess_eq (hP.martingale g hg hgc hgs)
    (continuous_besselTestProcess hg hgs) hut hB (isStoppingTime_besselExitTime l b) hA
  dsimp only
  have hc (s : ℝ≥0) : ∀ᵐ w ∂P,
      let r := (min (s : WithTop ℝ≥0) (τ w)).untopA
      stoppedProcess (besselTestProcess ν g) τ s w =
        f (w r) - f (w 0) - ∫ a in (0 : ℝ)..(r : ℝ), besselGenerator ν f (w a.toNNReal) := by
    filter_upwards [hP.start] with w hstart
    let r := (min (s : WithTop ℝ≥0) (τ w)).untopA
    have h₀ : w 0 ∈ Ioo l b := hstart ▸ hx
    have hi (a : ℝ≥0) (ha : a ≤ r) : w a ∈ Icc l b :=
      mem_Icc_of_le_exit h₀ ((WithTop.coe_le_coe.mpr ha).trans (by
        dsimp only [r, τ]
        rw [coe_untopA_min]
        exact min_le_right _ _))
    change g (w r) - g (w 0) - _ = f (w r) - f (w 0) - _
    rw [(hge _ (hi _ le_rfl)).eq_of_nhds, (hge _ (hi 0 (by positivity))).eq_of_nhds]
    congr 1
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le r.coe_nonneg] at ha
    exact generator_congr_eventually (hge _ (hi _ (Real.toNNReal_le_iff_le_coe.mpr ha.2)))
  exact (integral_congr_ae (ae_restrict_of_ae (hc u))).symm.trans
    (hh.trans (integral_congr_ae (ae_restrict_of_ae (hc t))))

private lemma integrable_stopped_coordinate_test {ν x : ℝ} {P : Measure Paths}
    (hP : SolvesBesselMartingaleProblem ν x P) {l b : ℝ}
    (hl : 0 < l) (hx : x ∈ Ioo l b) (t : ℝ≥0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    Integrable (fun w : Paths => f (stoppedProcess coord (besselExitTime l b) t w)) P := by
  let := hP.prob
  have hc : StronglyAdapted history coord := fun s =>
    (measurable_coord_history (le_refl s)).stronglyMeasurable
  have hp := hc.isStronglyProgressive_of_continuous (fun w => w.continuous)
  have hm := hp.stronglyMeasurable_stoppedProcess (isStoppingTime_besselExitTime l b) t
  obtain ⟨g, hg, hgc, _, hge⟩ := exists_besselTest_eq_near_Icc hl (hx.1.trans hx.2).le hf
  obtain ⟨B, _, hB⟩ := norm_le_of_continuous_compact hg.continuous hgc
  have hh : Integrable (fun w => g (stoppedProcess coord (besselExitTime l b) t w)) P :=
    Integrable.of_bound (hg.continuous.measurable.comp hm.measurable).aestronglyMeasurable
      B (ae_of_all _ fun _ => hB _)
  apply hh.congr
  filter_upwards [hP.start] with w hw
  change g (w _) = f (w _)
  apply (hge _ (mem_Icc_of_le_exit (hw ▸ hx) ?_)).eq_of_nhds
  rw [coe_untopA_min]
  exact min_le_right _ _

private lemma integral_superharmonic_stopped {ν x : ℝ} {P : Measure Paths}
    (hP : SolvesBesselMartingaleProblem ν x P) {l b : ℝ} (hl : 0 < l) (hx : x ∈ Ioo l b)
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hLf : ∀ y ∈ Icc l b, besselGenerator ν f y ≤ 0) :
    (∫ w : Paths, f (stoppedProcess coord (besselExitTime l b) t w) ∂P) ≤ f x := by
  let := hP.prob
  let τ := besselExitTime l b
  let r (w : Paths) := (min (t : WithTop ℝ≥0) (τ w)).untopA
  obtain ⟨g, hg, hgc, hgs, hge⟩ := exists_besselTest_eq_near_Icc hl (hx.1.trans hx.2).le hf
  obtain ⟨B, hB⟩ := bounded_besselTestProcess hg hgc hgs t
  let M := besselTestProcess ν g
  have hM : Martingale M history P := hP.martingale g hg hgc hgs
  have hτ : IsStoppingTime history τ := isStoppingTime_besselExitTime l b
  have hI := integrable_stoppedProcess_of_bound hM (continuous_besselTestProcess hg hgs) t hB hτ
  have hzero : (∫ w, stoppedProcess M τ t w ∂P) = 0 := by
    have hh := setIntegral_stoppedProcess_eq hM (continuous_besselTestProcess hg hgs)
      (show (0 : ℝ≥0) ≤ t by positivity) hB hτ (A := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hh
    rw [← hh]
    have he (w : Paths) : stoppedProcess M τ 0 w = M 0 w :=
      stoppedProcess_eq_of_le bot_le
    simp [he, M, besselTestProcess]
  have hdom : ∀ᵐ w ∂P, f (w (r w)) ≤ stoppedProcess M τ t w + f x := by
    filter_upwards [hP.start] with w hw
    have hi (a : ℝ≥0) (ha : a ≤ r w) : w a ∈ Icc l b :=
      mem_Icc_of_le_exit (hw ▸ hx) ((WithTop.coe_le_coe.mpr ha).trans (by
        dsimp only [r, τ]
        rw [coe_untopA_min]
        exact min_le_right _ _))
    have hj : (∫ a in (0 : ℝ)..(r w : ℝ), besselGenerator ν g (w a.toNNReal)) ≤ 0 := by
      apply neg_nonneg.mp
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg (r w).coe_nonneg
      intro a ha
      have hy := hi _ (Real.toNNReal_le_iff_le_coe.mpr ha.2)
      exact neg_nonneg.mpr ((generator_congr_eventually (hge _ hy)).trans_le (hLf _ hy))
    change f (w (r w)) ≤ g (w (r w)) - g (w 0) - _ + f x
    rw [(hge _ (hi _ le_rfl)).eq_of_nhds, hw, (hge _ ⟨hx.1.le, hx.2.le⟩).eq_of_nhds]
    linarith
  calc
    _ ≤ ∫ w, stoppedProcess M τ t w + f x ∂P :=
      integral_mono_ae (integrable_stopped_coordinate_test hP hl hx t hf)
        (hI.add (integrable_const _)) hdom
    _ = _ := by
      rw [integral_add hI (integrable_const _), hzero]
      simp

/-- Every smooth harmonic test on a positive annulus has constant expectation up to the
first exit, when the initial point is in the annulus. -/
theorem SolvesBesselMartingaleProblem.integral_harmonic_stopped
    {ν x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : SolvesBesselMartingaleProblem ν x P)
    {l b : ℝ} (hl : 0 < l) (hx : x ∈ Ioo l b) (t : ℝ≥0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hLf : ∀ y ∈ Icc l b, besselGenerator ν f y = 0) :
    (∫ w, f (stoppedProcess (fun s (v : C(ℝ≥0, ℝ)) => v s) (besselExitTime l b) t w) ∂P) =
      f x := by

  have h₁ := integral_superharmonic_stopped hP hl hx t hf (fun y hy => (hLf y hy).le)
  have hneg (y : ℝ) : besselGenerator ν (-f) y = -besselGenerator ν f y := by
    by_cases hy : 0 < y
    · have hdd : deriv (fun z => -deriv f z) y = -deriv (deriv f) y := deriv.neg
      simp only [besselGenerator, ite_eq_left hy, deriv.neg', hdd]
      ring
    · simp [besselGenerator, hy]
  have h₂ := integral_superharmonic_stopped hP hl hx t (f := -f) hf.neg
    (fun y hy => by rw [hneg, hLf y hy, neg_zero])
  have h₂' : -(∫ w : Paths, f (stoppedProcess coord (besselExitTime l b) t w) ∂P) ≤ -f x := by
    simpa only [Pi.neg_apply, integral_neg] using h₂
  exact le_antisymm h₁ (neg_le_neg_iff.mp h₂')

private lemma generator_logBarrier {ν b y : ℝ} (hy : 0 < y) :
    besselGenerator ν (fun z => Real.log b - Real.log z) y = -ν / y^2 := by
  have hd : deriv (fun z => Real.log b - Real.log z) = fun z : ℝ => -z⁻¹ := by
    funext z
    rw [deriv_const_sub, Real.deriv_log]
  have hdd : deriv (fun z : ℝ => -z⁻¹) y = -(-(y ^ 2)⁻¹) :=
    (hasDerivAt_inv hy.ne').neg.deriv
  rw [besselGenerator, ite_eq_left hy, hd, hdd]
  field_simp
  ring

/-- For nonnegative index a solution started at a positive point has strictly positive paths
at all finite times, almost surely. -/
theorem SolvesBesselMartingaleProblem.ae_pos_of_nonneg_index {ν x : ℝ}
    {P : Measure C(ℝ≥0, ℝ)} (hP : SolvesBesselMartingaleProblem ν x P) (hν : 0 ≤ ν)
    (hx : 0 < x) : ∀ᵐ w ∂P, ∀ t, 0 < w t := by
  let := hP.prob
  classical
  let E (T : ℝ≥0) (b : ℝ) : Set Paths :=
    {w | w 0 = x ∧ (∃ s ≤ T, w s = 0) ∧ (∀ r ≤ T, w r < b)}
  have hE (T : ℝ≥0) (b : ℝ) (hb : x < b) : P (E T b) = 0 := by
    let f (z : ℝ) := Real.log b - Real.log z
    have hf : ContDiffOn ℝ ∞ f (Ioi 0) := by
      intro z hz
      exact (contDiffAt_const.sub (Real.contDiffAt_log.mpr (ne_of_gt hz))).contDiffWithinAt
    by_contra hn
    let m := (P (E T b)).toReal
    have hm : 0 < m := ENNReal.toReal_pos hn (measure_ne_top _ _)
    have hlim : ∀ᶠ l in 𝓝[>] (0 : ℝ), Real.log l < Real.log b - f x / m :=
      Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot _
    have hlmem : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioi (0 : ℝ) :=
      self_mem_nhdsWithin
    have hlxmem : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < x :=
      nhdsWithin_le_nhds (Iio_mem_nhds hx)
    obtain ⟨l, ⟨(hl : 0 < l), (hlx : l < x)⟩, hlarge⟩ :=
      ((hlmem.and hlxmem).and hlim).exists
    have hx' : x ∈ Ioo l b := ⟨hlx, hb⟩
    let Z := stoppedProcess coord (besselExitTime l b) T
    have hZ (w : Paths) (hw : w ∈ E T b) : Z w = l := by
      obtain ⟨h₀, ⟨s, hsT, hs⟩, hB⟩ := hw
      have hex : ∃ a : ℝ≥0, w a ∉ Ioo l b := ⟨s, by simp [hs, not_lt_of_ge hl.le]⟩
      have ht : besselExitTime l b w ≤ T :=
        besselExitTime_le_iff.mpr ⟨s, hsT, by simp [hs, not_lt_of_ge hl.le]⟩
      have hr : (besselExitTime l b w).untopA ≤ T := by
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
        rw [← hv, untopA_coe_nnreal]
        exact WithTop.coe_le_coe.mp (hv ▸ ht)
      have hclosed : Z w ∉ Ioo l b := by
        rw [show Z w = w (besselExitTime l b w).untopA from stoppedProcess_eq_of_ge ht]
        have hh : ∃ a : ℝ≥0, w a ∈ (Ioo l b)ᶜ := hex
        rw [besselExitTime, closedHit, ite_eq_left hh, untopA_coe_nnreal]
        exact (isLeast_hit isOpen_Ioo.isClosed_compl w hh).1
      have hz := mem_Icc_of_le_exit (h₀ ▸ hx') (r := (min (T : WithTop ℝ≥0)
        (besselExitTime l b w)).untopA) (by rw [coe_untopA_min]; exact min_le_right _ _)
      have hlt : Z w < b := by
        rw [show Z w = w (besselExitTime l b w).untopA from stoppedProcess_eq_of_ge ht]
        exact hB _ hr
      have hle : l ≤ Z w := hz.1
      exact le_antisymm (le_of_not_gt fun h => hclosed ⟨h, hlt⟩) hle
    have hi := integrable_stopped_coordinate_test hP hl hx' T hf
    have hpos : ∀ᵐ w ∂P, 0 ≤ f (Z w) := by
      filter_upwards [hP.start] with w hw
      have hz := mem_Icc_of_le_exit (hw ▸ hx') (r := (min (T : WithTop ℝ≥0)
        (besselExitTime l b w)).untopA) (by rw [coe_untopA_min]; exact min_le_right _ _)
      exact sub_nonneg.mpr (Real.log_le_log (hl.trans_le hz.1) hz.2)
    have hbound := integral_superharmonic_stopped hP hl hx' T hf (fun y hy => by
      rw [generator_logBarrier (hl.trans_le hy.1)]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (sq_nonneg y))
    have hmarkov := mul_meas_ge_le_lintegral₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ENNReal.ofReal (f l))
    have hsub : E T b ⊆ {w | ENNReal.ofReal (f l) ≤ ENNReal.ofReal (f (Z w))} :=
      fun w hw => by simp [hZ w hw]
    have hmass := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (f l))).trans hmarkov
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi hpos] at hmass
    have hfl : 0 ≤ f l := sub_nonneg.mpr (Real.log_le_log hl (hlx.trans hb).le)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfl,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)] at hh
    have hlarge' : f x < f l * m := (div_lt_iff₀ hm).mp (by dsimp [f]; linarith)
    exact (hlarge'.not_ge (hh.trans hbound))
  have hall : ∀ᵐ w ∂P, ∀ T b : ℕ, x < b → w ∉ E T b := by
    refine ae_all_iff.mpr fun T => ae_all_iff.mpr fun b => ?_
    by_cases hb : x < (b : ℝ)
    · have he : ∀ᵐ w ∂P, w ∉ E T b := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hE T b hb
      exact he.mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hb h).elim
  filter_upwards [hP.start, hP.nonneg, hall] with w hw hnon hwE
  intro t
  by_contra! h
  let T : ℕ := ⌈(t : ℝ)⌉₊
  have htT : t ≤ (T : ℝ≥0) := NNReal.coe_le_coe.mp (by simpa [T] using Nat.le_ceil (t : ℝ))
  have hc : IsCompact (Iic (T : ℝ≥0)) := by
    rw [← Icc_bot]
    exact isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn w.continuous.continuousOn
  obtain ⟨b, hb⟩ := exists_nat_gt (max x C)
  apply hwE T b ((le_max_left _ _).trans_lt hb)
  refine ⟨hw, ⟨t, htT, le_antisymm h (hnon t)⟩, fun r hr => ?_⟩
  exact (le_abs_self _).trans_lt <| (by simpa [Real.norm_eq_abs] using hC r hr : |w r| ≤ C)
    |>.trans_lt ((le_max_right _ _).trans_lt hb)

private noncomputable def lowerRadius (x : ℝ) (n : ℕ) := x / ((n : ℝ) + 2)
private noncomputable def upperRadius (x : ℝ) (n : ℕ) := x + (n : ℝ) + 1

private lemma tendsto_exit_min {x : ℝ} (w : Paths) (hn : ∀ t, 0 ≤ w t) (hx : 0 < x)
    (t : ℝ≥0) :
    Tendsto (fun n => (min (t : WithTop ℝ≥0)
      (besselExitTime (lowerRadius x n) (upperRadius x n) w)).untopA) atTop
      (𝓝 (min (t : WithTop ℝ≥0) (closedHit {0} w)).untopA) := by
  let r (n : ℕ) := (min (t : WithTop ℝ≥0)
    (besselExitTime (lowerRadius x n) (upperRadius x n) w)).untopA
  let s := (min (t : WithTop ℝ≥0) (closedHit {0} w)).untopA
  have hs : (s : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (closedHit {0} w) :=
    coe_untopA_min _ _
  have hr (n : ℕ) := coe_untopA_min t (besselExitTime (lowerRadius x n) (upperRadius x n) w)
  have hrt (n : ℕ) : r n ≤ s := by
    apply WithTop.coe_le_coe.mp
    change ((r n : ℝ≥0) : WithTop ℝ≥0) ≤ s
    rw [hr n, hs]
    apply min_le_min_left
    by_cases hz : ∃ v, w v ∈ ({0} : Set ℝ)
    · rw [closedHit, ite_eq_left hz]
      apply besselExitTime_le_iff.mpr
      refine ⟨_, le_rfl, ?_⟩
      have hh := (isLeast_hit isClosed_singleton w hz).1
      have hzero : w (sInf {v | w v ∈ ({0} : Set ℝ)}) = 0 := hh
      intro h
      have hh' := h.1
      rw [hzero] at hh'
      exact (not_lt_of_ge (show 0 ≤ lowerRadius x n by dsimp [lowerRadius]; positivity)) hh'
    · rw [closedHit, ite_eq_right hz]
      exact le_top
  apply tendsto_order.mpr
  refine ⟨fun v hv => ?_, fun v hv => Eventually.of_forall fun n => (hrt n).trans_lt hv⟩
  have hvs : (v : WithTop ℝ≥0) < min (t : WithTop ℝ≥0) (closedHit {0} w) := by
    rw [← hs]
    exact WithTop.coe_lt_coe.mpr hv
  have hvzero (a : ℝ≥0) (ha : a ≤ v) : 0 < w a := by
    refine lt_of_le_of_ne (hn a) (Ne.symm fun hz => ?_)
    exact (hvs.trans_le (min_le_right _ _)).not_ge
      ((closedHit_le_iff isClosed_singleton _ _).mpr ⟨a, ha, hz⟩)
  have hc : IsCompact (Iic v) := by rw [← Icc_bot]; exact isCompact_Icc
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn ⟨0, by simp⟩ w.continuous.continuousOn
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn w.continuous.continuousOn
  have hnat (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n : ℝ) :=
    tendsto_atTop.1 tendsto_natCast_atTop_atTop a
  have hlow : Tendsto (lowerRadius x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop.2 fun a => (hnat (a - 2)).mono fun _ h => by linarith
  have hhigh : Tendsto (upperRadius x) atTop atTop :=
    tendsto_atTop.2 fun a => (hnat (a - x - 1)).mono fun n h => by
      dsimp [upperRadius]
      linarith
  filter_upwards [hlow.eventually_lt_const (hvzero a ha), hhigh.eventually_gt_atTop B] with n hl hb
  apply WithTop.coe_lt_coe.mp
  change (v : WithTop ℝ≥0) < r n
  rw [hr]
  refine lt_min (hvs.trans_le (min_le_left _ _)) (lt_of_not_ge fun h => ?_)
  obtain ⟨q, hq, hout⟩ := besselExitTime_le_iff.mp h
  exact hout ⟨hl.trans_le (hmin hq), ((le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using hB q hq)).trans_lt hb⟩

private lemma stoppedAtZero_data {w : Paths} (t : ℝ≥0)
    (ha : ∀ s t : ℝ≥0, s ≤ t → w s = 0 → w t = 0) :
    let r := (min (t : WithTop ℝ≥0) (closedHit {0} w)).untopA
    r ≤ t ∧ w r = w t ∧ ∀ a ∈ Icc r t, r < t → w a = 0 := by
  let r := (min (t : WithTop ℝ≥0) (closedHit {0} w)).untopA
  have hr : (r : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (closedHit {0} w) :=
    coe_untopA_min _ _
  have hrt : r ≤ t := WithTop.coe_le_coe.mp (hr.trans_le (min_le_left _ _))
  have hz (h : r < t) : w r = 0 := by
    have hh : closedHit {0} w < t := by
      by_contra! h'
      exact h.ne (WithTop.coe_injective (hr.trans (min_eq_left h')))
    obtain ⟨s, _, hs⟩ := (closedHit_le_iff isClosed_singleton w t).mp hh.le
    have hex : ∃ a, w a ∈ ({0} : Set ℝ) := ⟨s, hs⟩
    rw [min_eq_right hh.le, closedHit, ite_eq_left hex] at hr
    rw [WithTop.coe_injective hr]
    exact (isLeast_hit isClosed_singleton w hex).1
  change r ≤ t ∧ w r = w t ∧ ∀ a ∈ Icc r t, r < t → w a = 0
  refine ⟨hrt, ?_, ?_⟩
  · rcases hrt.eq_or_lt with he | hlt
    · rw [he]
    · rw [hz hlt, ha r t hrt (hz hlt)]
  · exact fun a h hlt => ha r a h.1 (hz hlt)

private lemma measurable_pathIntegral {G : ℝ → ℝ} (hG : Measurable G)
    {r : Paths → ℝ≥0} (hr : Measurable r) :
    Measurable fun w : Paths => ∫ a in (0 : ℝ)..(r w : ℝ), G (w a.toNNReal) := by
  have hme : Measurable (fun p : Paths × ℝ => G (p.1 p.2.toNNReal)) :=
    hG.comp (continuous_eval.measurable.comp
      (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd)))
  let S : Set (Paths × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ (r p.1 : ℝ)}
  have hr' : Measurable (fun p : Paths × ℝ => (r p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hr.comp measurable_fst)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd hr')
  have hh := (hme.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hh.measurable using 1
  funext w
  rw [intervalIntegral.integral_of_le (r w).coe_nonneg, ← integral_indicator measurableSet_Ioc]
  rfl

/-- Bounded smooth tests with bounded measurable generator satisfy the unrestricted
martingale identity. Absorption gives convergence of the stopped tests at the lower boundary. -/
theorem SolvesBesselMartingaleProblem.setIntegral_bounded_besselTest
    {ν x : ℝ} {P : Measure C(ℝ≥0, ℝ)} (hP : SolvesBesselMartingaleProblem ν x P)
    (hx : 0 < x) {u t : ℝ≥0} (hut : u ≤ t) {A : Set C(ℝ≥0, ℝ)}
    (hA : MeasurableSet[pathFiltration (fun s (w : C(ℝ≥0, ℝ)) => w s) measurable_coordinate u] A)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hc : Continuous f)
    (hG : Measurable (besselGenerator ν f)) {C D : ℝ}
    (hC : ∀ y ≥ 0, ‖f y‖ ≤ C) (hD : ∀ y ≥ 0, ‖besselGenerator ν f y‖ ≤ D) :
    (∫ w in A, f (w u) - f (w 0) - (∫ r in (0 : ℝ)..u,
      besselGenerator ν f (w r.toNNReal)) ∂P) =
    ∫ w in A, f (w t) - f (w 0) - (∫ r in (0 : ℝ)..t,
      besselGenerator ν f (w r.toNNReal)) ∂P := by
  let := hP.prob
  let R (s : ℝ≥0) (n : ℕ) (w : Paths) :=
    (min (s : WithTop ℝ≥0) (besselExitTime (lowerRadius x n) (upperRadius x n) w)).untopA
  let M (s : ℝ≥0) (n : ℕ) (w : Paths) :=
    f (w (R s n w)) - f (w 0) -
      ∫ a in (0 : ℝ)..(R s n w : ℝ), besselGenerator ν f (w a.toNNReal)
  have he (n : ℕ) : (∫ w in A, M u n w ∂P) = ∫ w in A, M t n w ∂P := by
    apply hP.setIntegral_stopped_test
      (show 0 < lowerRadius x n from by dsimp [lowerRadius]; positivity)
      (show x ∈ Ioo (lowerRadius x n) (upperRadius x n) from ?_) hut hA hf
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    refine ⟨?_, ?_⟩
    · dsimp [lowerRadius]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · dsimp [upperRadius]
      linarith
  have hlim (s : ℝ≥0) :
      Tendsto (fun n => ∫ w in A, M s n w ∂P) atTop
        (𝓝 (∫ w in A, besselTestProcess ν f s w ∂P)) := by
    have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 le_rfl)
    refine tendsto_integral_of_dominated_convergence (fun _ => C + C + D * s)
      ?_ (integrable_const _) ?_ ?_
    · intro n
      have hR : Measurable (R s n) :=
        (((isStoppingTime_const history s).min
          (isStoppingTime_besselExitTime (lowerRadius x n) (upperRadius x n))).measurable').untopA
      have hZ : Measurable fun w : Paths => w (R s n w) :=
        continuous_eval.measurable.comp (measurable_id.prodMk hR)
      exact (((hc.measurable.comp hZ).sub (hc.measurable.comp (measurable_coordinate 0))).sub
        (measurable_pathIntegral hG hR)).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_of_ae hP.nonneg] with w hw
      have hr : R s n w ≤ s := WithTop.coe_le_coe.mp
        ((coe_untopA_min s _).trans_le (min_le_left _ _))
      have hI : ‖∫ a in (0 : ℝ)..(R s n w : ℝ), besselGenerator ν f (w a.toNNReal)‖ ≤
          D * (R s n w : ℝ) := by
        simpa [abs_of_nonneg (R s n w).coe_nonneg] using
          intervalIntegral.norm_integral_le_of_norm_le_const
            (a := 0) (b := (R s n w : ℝ)) (fun a _ => hD _ (hw _))
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hC _ (hw _)) (hC _ (hw _))))
        (hI.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) hD₀)))
    · filter_upwards [ae_restrict_of_ae hP.nonneg, ae_restrict_of_ae hP.absorbed] with w hw ha
      let r := (min (s : WithTop ℝ≥0) (closedHit {0} w)).untopA
      obtain ⟨hrt, hcoord, hrest⟩ := stoppedAtZero_data s ha
      let G (a : ℝ) := besselGenerator ν f (w a.toNNReal)
      have hGi : ∀ a b, IntervalIntegrable G volume a b := by
        intro a b
        rw [intervalIntegrable_iff]
        have hm : Measurable G :=
          hG.comp (w.continuous.measurable.comp continuous_real_toNNReal.measurable)
        exact volume.integrableOn_of_bounded (by simp [uIoc])
          hm.aestronglyMeasurable (ae_of_all _ fun a => hD _ (hw _))
      have hsp := tendsto_exit_min w hw hx s
      have hI : (∫ a in (0 : ℝ)..(r : ℝ), G a) = ∫ a in (0 : ℝ)..(s : ℝ), G a := by
        rcases hrt.eq_or_lt with heq | hlt
        · rw [show r = s from heq]
        · have hz : (∫ a in (r : ℝ)..(s : ℝ), G a) = 0 := by
            calc
              _ = ∫ a in (r : ℝ)..(s : ℝ), (fun _ : ℝ => (0 : ℝ)) a := by
                apply intervalIntegral.integral_congr
                intro a ha'
                rw [uIcc_of_le (NNReal.coe_le_coe.mpr hrt)] at ha'
                have hmem : a.toNNReal ∈ Icc r s :=
                  ⟨NNReal.coe_le_coe.mp (ha'.1.trans (Real.le_coe_toNNReal a)),
                    Real.toNNReal_le_iff_le_coe.mpr ha'.2⟩
                change besselGenerator ν f (w a.toNNReal) = 0
                rw [hrest _ hmem hlt]
                simp [besselGenerator]
              _ = 0 := intervalIntegral.integral_zero
          rw [← intervalIntegral.integral_add_adjacent_intervals (hGi 0 r) (hGi r s), hz, add_zero]
      have hGc := (intervalIntegral.continuous_primitive hGi 0).comp NNReal.continuous_coe
      have hcv := ((hc.comp w.continuous).continuousAt.tendsto.comp hsp).sub
        (tendsto_const_nhds (x := f (w 0)))
      have h := hcv.sub (hGc.continuousAt.tendsto.comp hsp)
      change Tendsto (fun n => M s n w) atTop
        (𝓝 (f (w r) - f (w 0) - (∫ a in (0 : ℝ)..(r : ℝ), G a))) at h
      rw [show w r = w s from hcoord, hI] at h
      exact h
  exact tendsto_nhds_unique (hlim u) ((hlim t).congr (fun n => (he n).symm))

end SelfSimilarMarkovChains
