/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Clock
public import SelfSimilarMarkovChains.Bridges.LevyLaw
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Probability.TimeChange.LampertiAssembly
public import BGW.Probability.TimeChange.AbsorbedConvergence
public import BGW.Skorokhod.MeasurableJumps
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Assembly of the Lamperti convergence

For a monotone scale `v` equivalent to `a`, vanishing at `0` after cleaning, this module constructs
the couplings of the chain with a unit Poisson clock, proves the convergence of their logarithmic
paths to the Lévy process, chooses deterministic horizons at which the time-changed limit is almost
surely continuous, and identifies the laws of the sampled paths and of the absorption time with
those of the rescaled chain of the main statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Analysis.RegularVariation BGW.Skorokhod
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains

/-! ## The cleaned scale -/

section Scale

variable {p : ℕ+ → PMF ℕ+} {a v : ℕ → ℝ} {γ : ℝ}

/-- A monotone regularly varying equivalent of a scale is a scale. -/
theorem isScale_of_equivalentMonotoneScale (ha : IsScale γ a) (hv : EquivalentMonotoneScale a v)
    (hrv : RegularlyVaryingSeq γ v) : IsScale γ v :=
  ⟨ha.index_pos, hv.2.1, hrv⟩

/-- Cleaning does not change a scale at a positive index. -/
theorem cleanScale_of_pos {n : ℕ} (hn : 0 < n) : cleanScale v n = v n := by
  simp [cleanScale, hn.ne']

/-- Cleaning does not change a scale at a positive natural number. -/
@[simp] theorem cleanScale_pnat (n : ℕ+) : cleanScale v n = v n :=
  cleanScale_of_pos n.pos

/-- The cleaned scale is still monotone, nonnegative, positive from `1` on and equivalent to the
original one. -/
theorem equivalentMonotoneScale_cleanScale (hv : EquivalentMonotoneScale a v) :
    EquivalentMonotoneScale a (cleanScale v) := by
  have hnn (j : ℕ) : 0 ≤ cleanScale v j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact le_of_eq rfl
    · exact (hv.1 j).trans_eq (cleanScale_of_pos hj).symm
  refine ⟨hnn, fun j hj => ?_, fun i j hij => ?_, ?_⟩
  · rw [cleanScale_of_pos hj]
    exact hv.2.1 j hj
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hnn j
    · rw [cleanScale_of_pos hi, cleanScale_of_pos (hi.trans_le hij)]
      exact hv.2.2.1 hij
  · refine hv.2.2.2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cleanScale_of_pos hn]

/-- The Foster drift of the rows is unchanged by cleaning, since no positive state charges `0`. -/
theorem fosterDrift_cleanScale {M : ℕ} {q : ℝ} (h : FosterDrift (chainKernel p) v M q) :
    FosterDrift (chainKernel p) (cleanScale v) M q := by
  obtain ⟨c, hc, hint, hdrift⟩ := h
  have heq (j : ℕ) (hj : M < j) :
      (fun k => v k ^ q) =ᵐ[chainKernel p j] fun k => cleanScale v k ^ q := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (chainKernel_no_zero p j (Nat.zero_lt_of_lt hj))] with k hk
    rw [cleanScale_of_pos (Nat.pos_of_ne_zero hk)]
  refine ⟨c, hc, fun j hj => (hint j hj).congr (heq j hj), fun j hj => ?_⟩
  have hI : (∫ k, cleanScale v k ^ q ∂chainKernel p j) = ∫ k, v k ^ q ∂chainKernel p j :=
    (integral_congr_ae (heq j hj)).symm
  rw [hI, cleanScale_of_pos (Nat.zero_lt_of_lt hj)]
  exact hdrift j hj

end Scale

/-! ## Couplings and convergence of the logarithmic paths -/

section Coupling

variable {p : ℕ+ → PMF ℕ+} {a v : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}

/-- For every index there is a coupling of the canonical chain and of an independent unit Poisson
clock, at the cleaned scale. -/
theorem exists_assembly_coupling (ha : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) (hv : EquivalentMonotoneScale a v)
    (hrv : RegularlyVaryingSeq γ v) :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)),
      Nonempty (∀ n, LampertiCoupling (Ω n) (chainKernel p) (cleanScale v) n) := by
  let data := generatorData p (cleanScale v) Pi b σ
  have hs := isScale_of_equivalentMonotoneScale ha hv hrv
  have hdata : data.Valid := valid_generatorData hs hPi
  have hA1' : scaledJumpRatioVagueConvergence data := (hA1.equiv_scale ha hv.2.2.2).generatorData
  have hA2' : scaledTruncatedLogJumpMomentsConverge data :=
    (hA2.equiv_scale ha hv.2.2.2).generatorData
  have : IsMarkovKernel data.P := chainKernel_isMarkovKernel p
  have h := orbitwise_nonsummable_inv_rates data hdata hA1' hA2' hs.cleanScale.pos
  choose Ω mΩ hC using fun n =>
    exists_lampertiCoupling (P := chainKernel p) (a := cleanScale v) hs.cleanScale.pos h n
  exact ⟨Ω, mΩ, ⟨fun n => (hC n).some⟩⟩

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
  {ξ : ℝ≥0 → Ω₀ → ℝ}

/-- On every raw horizon and at every cutoff, the logarithmic paths of the couplings converge in
law to the Lévy process, represented by any measurable version of its path. -/
theorem tendsto_restrict_logPath (ha : IsScale γ a) (hPi : IsLevyMeasure Pi)
    (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ) (hv : EquivalentMonotoneScale a v)
    (hrv : RegularlyVaryingSeq γ v) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : ∀ n, LampertiCoupling (Ω n) (chainKernel p) (cleanScale v) n)
    (hξ : IsLevy σ b Pi ξ ν) {x₀ : Ω₀ → DLoc} (hx₀ : Measurable x₀)
    (hx : x₀ =ᵐ[ν] levyPath hξ 0) (M : ℕ) (T : ℝ≥0) :
    Tendsto (fun n => (C n).law.map fun ω => DLoc.restrict T ((C n).logPath M ω)) atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω₀)
        fun ω => DLoc.restrict T (x₀ ω))) := by
  let data := generatorData p (cleanScale v) Pi b σ
  have hs := isScale_of_equivalentMonotoneScale ha hv hrv
  have : IsMarkovKernel data.P := chainKernel_isMarkovKernel p
  have hlimit : ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω₀) x₀ =
      levyLocalLaw data 0 :=
    (Subtype.ext (Measure.map_congr hx)).trans (hξ.localLaw hPi 0)
  exact logPath_restrict_tendsto_of_canonical data (valid_generatorData hs hPi)
    (hA1.equiv_scale ha hv.2.2.2).generatorData (hA2.equiv_scale ha hv.2.2.2).generatorData
    hs.cleanScale.pos C M _ hx₀ hlimit T

end Coupling

/-! ## Regular versions of the limit path -/

section Versions

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {ξ : ℝ≥0 → Ω → ℝ}
  {Pi : Measure ℝ} {b σ γ : ℝ}

/-- The path of a Lévy process started from `0`, as a function. -/
theorem levyPath_zero_val (hξ : IsLevy σ b Pi ξ ν) (ω : Ω) :
    (levyPath hξ 0 ω).1 = fun t => ξ t ω :=
  funext fun _ => add_zero _

private theorem exists_levyPath_version (hξ : IsLevy σ b Pi ξ ν) {Q : DLoc → Prop} {y : DLoc}
    (hy : Q y) (h : ∀ᵐ ω ∂ν, Q (levyPath hξ 0 ω)) :
    ∃ x₀ : Ω → DLoc, Measurable x₀ ∧ x₀ =ᵐ[ν] levyPath hξ 0 ∧ ∀ ω, Q (x₀ ω) := by
  classical
  let N := toMeasurable ν {ω | ¬ Q (levyPath hξ 0 ω)}
  have hN : ν N = 0 := (measure_toMeasurable _).trans (ae_iff.mp h)
  refine ⟨fun ω => if ω ∈ N then y else levyPath hξ 0 ω,
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const (measurable_levyPath hξ 0),
    ?_, fun ω => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with ω hω
    split_ifs
    rfl
  · dsimp only
    split_ifs with hω
    · exact hy
    · exact not_not.mp fun hn => hω (subset_toMeasurable _ _ hn)

/-- A Lévy process that drifts to `-∞` has a measurable version all of whose paths do. -/
theorem exists_decaying_levyPath (hξ : IsLevy σ b Pi ξ ν) (hdrift : DriftsToBot ξ ν) :
    ∃ x₀ : Ω → DLoc, Measurable x₀ ∧ x₀ =ᵐ[ν] levyPath hξ 0 ∧
      ∀ ω, Tendsto (x₀ ω).1 atTop atBot := by
  have hc : Continuous fun t : ℝ≥0 => -(t : ℝ) := by fun_prop
  refine exists_levyPath_version hξ (Q := fun x => Tendsto x.1 atTop atBot)
    (y := ⟨fun t => -(t : ℝ), hc.isCadlag⟩) ?_ ?_
  · exact tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  · filter_upwards [hdrift] with ω hω
    rw [levyPath_zero_val]
    exact hω

/-- A Lévy process with almost surely infinite lifetime has a measurable version all of whose
paths have infinite lifetime. -/
theorem exists_infinite_lifetime_levyPath (hξ : IsLevy σ b Pi ξ ν)
    (hlife : ∀ᵐ ω ∂ν, lifetime γ (fun t => ξ t ω) = ⊤) :
    ∃ x₀ : Ω → DLoc, Measurable x₀ ∧ x₀ =ᵐ[ν] levyPath hξ 0 ∧
      ∀ ω, lifetime γ (x₀ ω).1 = ⊤ := by
  refine exists_levyPath_version hξ (Q := fun x => lifetime γ x.1 = ⊤)
    (y := ⟨fun _ => 0, IsCadlag.const⟩) ?_ ?_
  · simp [lifetime]
  · filter_upwards [hlife] with ω hω
    rw [levyPath_zero_val]
    exact hω

/-- A family of càdlàg paths is measurable as soon as its evaluations are. -/
theorem measurable_dloc_mk {Z : Ω → DLoc} (hZ : ∀ t, Measurable fun ω => (Z ω).1 t) :
    Measurable Z := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap Z
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
  exact fun t => (hZ t).comap_le

/-- The Lamperti transform of a path that decays, or has infinite lifetime, as a càdlàg path. -/
noncomputable def lampertiPath (γ : ℝ) (x : DLoc)
    (h : Tendsto x.1 atTop atBot ∨ lifetime γ x.1 = ⊤) : DLoc :=
  ⟨lamperti γ x.1, isCadlag_lamperti x.2 γ h⟩

/-- The transformed path of a measurable family of paths is measurable. -/
theorem measurable_lampertiPath {x : Ω → DLoc} (hx : Measurable x)
    (h : ∀ ω, Tendsto (x ω).1 atTop atBot ∨ lifetime γ (x ω).1 = ⊤) :
    Measurable fun ω => lampertiPath γ (x ω) (h ω) :=
  measurable_dloc_mk fun t => measurable_lamperti (Z := fun ω => (x ω).1) (fun ω => (x ω).2)
    (fun u => (DLoc.measurable_eval u).comp hx) γ t

end Versions

/-! ## Good horizons -/

section Horizons

/-- The capped inverse of the clock is a left inverse of the clock up to the cap. -/
theorem boundedInverse_exponentialClock {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (γ : ℝ) {s N : ℝ≥0}
    (hs : s ≤ N) : boundedExponentialClockInverse γ x N (exponentialClock γ x s) = s := by
  rw [boundedExponentialClockInverse,
    exponentialClockInverse_clock (exponentialClockLocallyIntegrable_of_isCadlag hx),
    min_eq_left (ENNReal.coe_le_coe.2 hs), ENNReal.toNNReal_coe]

/-- If the path transformed up to a raw time `N ≥ T` has no jump at the level `H` below the clock
at time `T`, then the raw path is continuous at the raw time of level `H`. -/
theorem continuousAt_boundedInverse_of_leftLim_eq (x : DLoc) (γ : ℝ) {T N : ℝ≥0} (hTN : T ≤ N)
    {L H : ℝ} (hH : 0 < H) (hHL : H < L) (hHT : H < exponentialClock γ x.1 T)
    (hjump : Function.leftLim (stoppedExpPath x γ x.1
        (exponentialClockLocallyIntegrable_of_isCadlag x.2) N L) ⟨H, hH.le, hHL.le⟩ =
      stoppedExpPath x γ x.1 (exponentialClockLocallyIntegrable_of_isCadlag x.2) N L
        ⟨H, hH.le, hHL.le⟩) :
    ContinuousAt x.1 (boundedExponentialClockInverse γ x.1 T H) := by
  have hloc : exponentialClockLocallyIntegrable γ x.1 :=
    exponentialClockLocallyIntegrable_of_isCadlag x.2
  let y := stoppedExpPath x γ x.1 hloc N L
  let h : Icc (0 : ℝ) L := ⟨H, hH.le, hHL.le⟩
  have hy : ContinuousAt y h := by
    apply continuousAt_iff_continuous_left'_right'.2
    constructor
    · have hl := (BGW.Skorokhod.isCadlag y).tendsto_nhdsLT_leftLim h
      rw [show Function.leftLim y h = y h from hjump] at hl
      exact hl
    · exact (BGW.Skorokhod.isCadlag y).isRightContinuous h
  let u := boundedExponentialClockInverse γ x.1 T H
  have hAu : exponentialClock γ x.1 u = H := by
    rw [exponentialClock_boundedExponentialClockInverse hloc T hH.le, min_eq_left hHT.le]
  have huT : u < T := (strictMono_exponentialClock hloc).lt_iff_lt.mp (hAu.trans_lt hHT)
  let c : ℝ≥0 → Icc (0 : ℝ) L := fun s => ⟨min (exponentialClock γ x.1 s) L,
    le_min (exponentialClock_nonneg γ x.1 s) (hH.le.trans hHL.le), min_le_right _ _⟩
  have hcc : Continuous c := Continuous.subtype_mk
    ((continuous_exponentialClock hloc).min continuous_const) _
  have hcu : c u = h := Subtype.ext (by
    change min (exponentialClock γ x.1 u) L = H
    rw [hAu, min_eq_left hHL.le])
  have hyc : ContinuousAt (fun s => y (c s)) u :=
    ContinuousAt.comp (f := c) (g := y) (by rw [hcu]; exact hy) hcc.continuousAt
  have hlog : ContinuousAt (fun s => Real.log (y (c s))) u := hyc.log (Real.exp_pos _).ne'
  refine hlog.congr ?_
  filter_upwards [((continuous_exponentialClock hloc).tendsto u).eventually
    (gt_mem_nhds (hAu.trans_lt hHL)), Iio_mem_nhds (huT.trans_le hTN)] with s hs hsN
  change Real.log (Real.exp (x.1 (boundedExponentialClockInverse γ x.1 N
    (min (exponentialClock γ x.1 s) L)))) = x.1 s
  rw [Real.log_exp, min_eq_left (le_of_lt hs), boundedInverse_exponentialClock x.2 γ (le_of_lt hsN)]

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
  {ξ : ℝ≥0 → Ω₀ → ℝ} {Pi : Measure ℝ} {b σ : ℝ}

private theorem exists_horizon_no_jump {x₀ : Ω₀ → DLoc} (hx₀ : Measurable x₀) (γ : ℝ) (k : ℕ) :
    ∃ H : ℝ≥0, (k : ℝ) + 1 < H ∧ ∀ T : ℝ≥0, ∀ᵐ ω ∂ν, (H : ℝ) < exponentialClock γ (x₀ ω).1 T →
      ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H) := by
  let L : ℝ := k + 3
  let y (N : ℕ) (ω : Ω₀) : D L ℝ := stoppedExpPath (x₀ ω) γ (x₀ ω).1
    (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) N L
  have hy (N : ℕ) : Measurable (y N) := measurable_stoppedExpPath hx₀ γ N L
  let P (N : ℕ) : ProbabilityMeasure (D L ℝ) :=
    ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω₀) (y N)
  let bad : Set ℝ := ⋃ N : ℕ, Subtype.val '' {t : Icc (0 : ℝ) L |
    (P N : Measure (D L ℝ)) {f | Function.leftLim f t ≠ f t} ≠ 0}
  have hbad : bad.Countable :=
    countable_iUnion fun N => (countable_setOf_measure_jump_ne_zero (P N)).image _
  obtain ⟨H, hHbad, hH1, hH2⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (show (k : ℝ) + 1 < k + 2 by linarith))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hH0 : 0 < H := by linarith
  have hHL : H < L := by
    change H < (k : ℝ) + 3
    linarith
  refine ⟨⟨H, hH0.le⟩, hH1, fun T => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge T
  have hnull : (P N : Measure (D L ℝ))
      {f | Function.leftLim f ⟨H, hH0.le, hHL.le⟩ ≠ f ⟨H, hH0.le, hHL.le⟩} = 0 := by
    by_contra hne
    exact hHbad (mem_iUnion.2 ⟨N, ⟨H, hH0.le, hHL.le⟩, hne, rfl⟩)
  have hae : ∀ᵐ ω ∂ν, Function.leftLim (y N ω) ⟨H, hH0.le, hHL.le⟩ =
      y N ω ⟨H, hH0.le, hHL.le⟩ :=
    ae_of_ae_map (hy N).aemeasurable (ae_iff.mpr hnull)
  filter_upwards [hae] with ω hω hHT
  exact continuousAt_boundedInverse_of_leftLim_eq (x₀ ω) γ hN hH0 hHL hHT hω

/-- There are deterministic physical horizons, tending to infinity, at which the two endpoint
conditions of the convergence theorems hold almost surely for every raw cap. No assumption is made
on the behaviour of the Lévy process at infinity. -/
theorem exists_good_horizons (hξ : IsLevy σ b Pi ξ ν) (γ : ℝ) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hx : x₀ =ᵐ[ν] levyPath hξ 0) :
    ∃ H : ℕ → ℝ≥0, (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ ∀ (k : ℕ) (T : ℝ≥0),
      (∀ᵐ ω ∂ν, 0 < (H k : ℝ) → (H k : ℝ) < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T (H k))) ∧
      (∀ᵐ ω ∂ν, 0 < (H k : ℝ) → (H k : ℝ) = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T) := by
  choose H hH hcont using exists_horizon_no_jump (ν := ν) hx₀ γ
  have hkH (k : ℕ) : (k : ℝ≥0) ≤ H k := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    linarith [hH k]
  refine ⟨H, fun k => ?_, tendsto_atTop_mono hkH tendsto_natCast_atTop_atTop, fun k T => ⟨?_, ?_⟩⟩
  · rw [← NNReal.coe_pos]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [hH k]
  · exact (hcont k T).mono fun ω hω _ => hω
  · filter_upwards [hx, hξ.ae_continuousAt T] with ω hω hT _ _
    rw [hω, levyPath_zero_val]
    exact hT.continuousWithinAt

end Horizons

/-! ## The rescaled chain as a càdlàg path -/

section Transfer

/-- A sequence sampled at the integer part of a linear clock is càdlàg. -/
theorem isCadlag_floor_mul (c : ℝ) (g : ℕ → ℝ) : IsCadlag fun t : ℝ≥0 => g ⌊c * t⌋₊ := by
  rcases le_or_gt c 0 with hc | hc
  · have h : (fun t : ℝ≥0 => g ⌊c * t⌋₊) = fun _ => g 0 := by
      funext t
      rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc t.coe_nonneg)]
    rw [h]
    exact IsCadlag.const
  have hcont : Continuous fun t : ℝ≥0 => c * (t : ℝ) := by fun_prop
  have hnn (t : ℝ≥0) : 0 ≤ c * (t : ℝ) := mul_nonneg hc.le t.2
  constructor
  · intro t
    have heq : (fun s : ℝ≥0 => g ⌊c * s⌋₊) =ᶠ[𝓝[>] t] fun _ => g ⌊c * t⌋₊ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hcont.tendsto t).eventually (gt_mem_nhds (Nat.lt_floor_add_one (c * t))))] with s hts hs
      have hts' : (t : ℝ) ≤ s := le_of_lt hts
      rw [(Nat.floor_eq_iff (hnn s)).2
        ⟨(Nat.floor_le (hnn t)).trans (mul_le_mul_of_nonneg_left hts' hc.le), hs⟩]
    exact tendsto_const_nhds.congr' heq.symm
  · intro t
    let m := ⌈c * (t : ℝ)⌉₊
    have hm : (m : ℝ) - 1 < c * t := by linarith [Nat.ceil_lt_add_one (hnn t)]
    refine ⟨g (m - 1), ?_⟩
    have heq : (fun s : ℝ≥0 => g ⌊c * s⌋₊) =ᶠ[𝓝[<] t] fun _ => g (m - 1) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hcont.tendsto t).eventually (lt_mem_nhds hm))] with s hst hs
      have hst' : c * (s : ℝ) < c * t := mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.2 hst) hc
      have hsm : c * (s : ℝ) < m := hst'.trans_le (Nat.le_ceil _)
      have hm0 : 0 < m := by exact_mod_cast (hnn s).trans_lt hsm
      have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := Nat.cast_pred hm0
      rw [(Nat.floor_eq_iff (hnn s)).2 ⟨by rw [hcast]; exact hs.le, by rw [hcast]; linarith⟩]
    exact tendsto_const_nhds.congr' heq.symm

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℕ+}

omit [MeasurableSpace Ω] in
/-- The rescaled path of the main statements is càdlàg, for every scale and every outcome. -/
theorem isCadlag_rescaled (a : ℕ → ℝ) (n : ℕ+) (X : ℕ → Ω → ℕ+) (ω : Ω) :
    IsCadlag (rescaled a n X ω) :=
  isCadlag_floor_mul (a n) fun k => (X k ω : ℝ) / n

/-- The rescaled path of the main statements as a random càdlàg path. -/
noncomputable def rescaledPath (a : ℕ → ℝ) (n : ℕ+) (X : ℕ → Ω → ℕ+) (ω : Ω) : DLoc :=
  ⟨rescaled a n X ω, isCadlag_rescaled a n X ω⟩

omit [MeasurableSpace Ω] in
/-- Cleaning the scale does not change the rescaled paths. -/
@[simp] theorem rescaledPath_cleanScale (v : ℕ → ℝ) (n : ℕ+) (X : ℕ → Ω → ℕ+) :
    rescaledPath (cleanScale v) n X = rescaledPath v n X := by
  funext ω
  apply Subtype.ext
  funext t
  change (X ⌊cleanScale v n * t⌋₊ ω : ℝ) / n = (X ⌊v n * t⌋₊ ω : ℝ) / n
  rw [cleanScale_pnat]

/-- The rescaled path is measurable. -/
theorem measurable_rescaledPath (hX : ∀ k, Measurable (X k)) (a : ℕ → ℝ) (n : ℕ+) :
    Measurable (rescaledPath a n X) :=
  measurable_dloc_mk fun _ => (measurable_of_countable fun j : ℕ+ => (j : ℝ) / n).comp (hX _)

/-- The return time is measurable. -/
theorem measurable_returnTime (hX : ∀ k, Measurable (X k)) (K : ℕ+) :
    Measurable (returnTime X K) := by
  rw [ENat.measurable_iff]
  intro n
  have heq : returnTime X K ⁻¹' {(n : ℕ∞)} =
      (⋃ j ∈ Icc 1 n, X j ⁻¹' Iic K) \ ⋃ j ∈ Ico 1 n, X j ⁻¹' Iic K := by
    ext ω
    have hle : hittingAfter X (Iic K) 1 ω ≤ (n : WithTop ℕ) ↔ ∃ j ∈ Icc 1 n, X j ω ∈ Iic K :=
      hittingAfter_le_iff
    have hlt : hittingAfter X (Iic K) 1 ω < (n : WithTop ℕ) ↔ ∃ j ∈ Ico 1 n, X j ω ∈ Iic K :=
      hittingAfter_lt_iff
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, exists_prop]
    rw [← hle, ← hlt, ChainBasic.returnTime_eq_hittingAfter, not_lt]
    exact ⟨fun h => ⟨le_of_eq h, ge_of_eq h⟩, fun h => le_antisymm h.1 h.2⟩
  rw [heq]
  have hK : MeasurableSet (Iic K) := (to_countable _).measurableSet
  exact (MeasurableSet.biUnion (to_countable _) fun j _ => hX j hK).diff
    (MeasurableSet.biUnion (to_countable _) fun j _ => hX j hK)

/-- The normalized return time is measurable. -/
theorem measurable_returnTime_div (hX : ∀ k, Measurable (X k)) (K : ℕ+) (c : ℝ) :
    Measurable fun ω => (returnTime X K ω : ℝ≥0∞).toReal / c :=
  (((measurable_of_countable ENat.toENNReal).comp
    (measurable_returnTime hX K)).ennreal_toReal).div_const c

/-- The stopped chain is measurable at every time. -/
theorem measurable_stoppedChain (hX : ∀ k, Measurable (X k)) (K : ℕ+) (k : ℕ) :
    Measurable (stoppedChain X K k) := by
  have hX' : Measurable fun q : Ω × ℕ => X q.2 q.1 :=
    measurable_from_prod_countable_left fun k => hX k
  have hi : Measurable fun ω => (min (k : ℕ∞) (returnTime X K ω)).toNat :=
    (measurable_of_countable fun j : ℕ∞ => (min (k : ℕ∞) j).toNat).comp
      (measurable_returnTime hX K)
  exact hX'.comp (measurable_id.prodMk hi)

end Transfer

/-! ## Identification of the laws -/

section Laws

/-- The path of a natural-valued trajectory stopped on entering `{0, …, K}`, divided by `n` and
sampled at the integer part of `c t`. -/
noncomputable def stoppedFloorPath (c : ℝ) (n K : ℕ) (w : ℕ → ℕ) : DLoc :=
  ⟨fun t => stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
    (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0) ⌊c * t⌋₊ w,
    isCadlag_floor_mul c fun k => stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0) k w⟩

/-- The stopped sampled path depends measurably on the trajectory. -/
theorem measurable_stoppedFloorPath (c : ℝ) (n K : ℕ) : Measurable (stoppedFloorPath c n K) := by
  refine measurable_dloc_mk fun t => ?_
  have had : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (fun k (x : ℕ → ℕ) => (x k : ℝ) / n) := fun k =>
    (measurable_of_countable fun j : ℕ => (j : ℝ) / n).stronglyMeasurable.comp_measurable
      (AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable
  exact (had.isStronglyProgressive_of_discrete.stronglyMeasurable_stoppedProcess
    AbsorbedConvergenceAux.isStoppingTime_chain_hit ⌊c * (t : ℝ)⌋₊).measurable

/-- The floor path of a coupling is the restriction of the stopped sampled path of its chain. -/
theorem floorPath_eq_restrict {Ω₁ : Type*} [MeasurableSpace Ω₁] {P : Kernel ℕ ℕ}
    [IsMarkovKernel P] {v : ℕ → ℝ} {n : ℕ} (C : LampertiCoupling Ω₁ P v n) (K : ℕ) (H : ℝ≥0)
    (ω : Ω₁) :
    C.floorPath K H ω = DLoc.restrict H (stoppedFloorPath (v n) n K (C.chain ω)) := by
  ext t
  rw [C.floorPath_eval]
  rfl

variable {p : ℕ+ → PMF ℕ+} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℕ+} {n K : ℕ+}

omit [IsProbabilityMeasure μ] in
private theorem measurable_natTrajectory (hX : IsChain p n X μ) :
    Measurable fun ω k => (X k ω : ℕ) :=
  Measurable.of_eval fun k => (measurable_of_countable _).comp (hX.measurable k)

/-- A measurable functional of the chain of a coupling has the same law as any random variable
equal almost surely to the same functional of a chain with the same transitions and start. -/
theorem IsChain.map_coupling_chain (hX : IsChain p n X μ) {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {v : ℕ → ℝ} (C : LampertiCoupling Ω₁ (chainKernel p) v n) {E : Type*} [MeasurableSpace E]
    {G : (ℕ → ℕ) → E} (hG : Measurable G) {F : Ω → E}
    (hF : (fun ω => G fun k => (X k ω : ℕ)) =ᵐ[μ] F) :
    C.law.map (fun ω => G (C.chain ω)) =
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) F := by
  apply Subtype.ext
  have hlaw : μ.map (fun ω k => (X k ω : ℕ)) = canonicalChainMeasure (chainKernel p) n :=
    ChainBasic.IsChain.map_nat_eq_canonical hX
  calc
    (C.law : Measure Ω₁).map (G ∘ C.chain) = ((C.law : Measure Ω₁).map C.chain).map G :=
      (Measure.map_map hG C.measurable_chain).symm
    _ = (μ.map fun ω k => (X k ω : ℕ)).map G := by rw [C.chain_law, hlaw]
    _ = μ.map (G ∘ fun ω k => (X k ω : ℕ)) := Measure.map_map hG (measurable_natTrajectory hX)
    _ = μ.map F := Measure.map_congr hF

/-- For a chain started above `K`, stopping on entering `{1, …, K}` at a nonnegative time or at a
positive time almost surely gives the same path and the same absorption time. -/
theorem IsChain.ae_stoppedFloorPath_eq (hX : IsChain p n X μ) (hn : K < n) (v : ℕ → ℝ) :
    ∀ᵐ ω ∂μ, stoppedFloorPath (v n) n K (fun k => (X k ω : ℕ)) =
        rescaledPath v n (stoppedChain X K) ω ∧
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (fun k => (X k ω : ℕ)) =
        (returnTime X K ω : ℝ≥0∞) := by
  have hcan := FosterEstimates.ae_hittingAfter_zero_eq_one (chainKernel p) K n
    (by exact_mod_cast hn)
  have hlaw : μ.map (fun ω k => (X k ω : ℕ)) = canonicalChainMeasure (chainKernel p) n :=
    ChainBasic.IsChain.map_nat_eq_canonical hX
  rw [← hlaw] at hcan
  filter_upwards [ae_of_ae_map (measurable_natTrajectory hX).aemeasurable hcan] with ω hω
  constructor
  · apply Subtype.ext
    funext t
    change stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic (K : ℕ)) 0) ⌊v n * t⌋₊
        (fun k => (X k ω : ℕ)) = (stoppedChain X K ⌊v n * t⌋₊ ω : ℝ) / n
    have h := ChainBasic.stoppedPower_eq_comp X K 1 ⌊v n * (t : ℝ)⌋₊ ω
    simp only [stoppedProcess, Real.rpow_one] at h ⊢
    rw [hω, h]
  · exact (congrArg ENat.toENNReal hω).trans
      (congrArg ENat.toENNReal (ChainBasic.returnTime_eq_hittingAfter_nat X K ω)).symm

omit [MeasurableSpace Ω] in
/-- At cutoff `0` a positive trajectory is never stopped. -/
theorem stoppedFloorPath_zero (X : ℕ → Ω → ℕ+) (v : ℕ → ℝ) (n : ℕ+) (ω : Ω) :
    stoppedFloorPath (v n) n 0 (fun k => (X k ω : ℕ)) = rescaledPath v n X ω := by
  apply Subtype.ext
  funext t
  have htop : hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic 0) 0 (fun k => (X k ω : ℕ)) = ⊤ :=
    hittingAfter_eq_top_iff.mpr fun k _ hk => (X k ω).ne_zero (Nat.le_zero.mp hk)
  change stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
    (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic 0) 0) ⌊v n * t⌋₊ (fun k => (X k ω : ℕ)) =
      (fun k (x : ℕ → ℕ) => (x k : ℝ) / n) ⌊v n * t⌋₊ (fun k => (X k ω : ℕ))
  exact stoppedProcess_eq_of_le (by rw [htop]; exact le_top)

variable {Ω₁ : Type*} [MeasurableSpace Ω₁] {v : ℕ → ℝ}

/-- Global form of the identification of the stopped path and of the absorption time. -/
theorem IsChain.map_stoppedFloorPath_absorption (hX : IsChain p n X μ) (hn : K < n)
    (C : LampertiCoupling Ω₁ (chainKernel p) v n) :
    C.law.map (fun ω => (stoppedFloorPath (v n) n K (C.chain ω),
      (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (C.chain ω)).toReal / v n)) =
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (fun ω =>
      (rescaledPath v n (stoppedChain X K) ω, (returnTime X K ω : ℝ≥0∞).toReal / v n)) := by
  refine hX.map_coupling_chain C (G := fun w => (stoppedFloorPath (v n) n K w,
    (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K w).toReal / v n)) ?_ ?_
  · exact (measurable_stoppedFloorPath _ _ _).prodMk ((measurable_extendedAbsorptionTime _
      measurable_pi_apply K).ennreal_toReal.div_const _)
  · filter_upwards [hX.ae_stoppedFloorPath_eq hn v] with ω hω
    rw [hω.1, hω.2]

/-- For a chain started above `K`, the floor path of the coupling on `[0, H]` and its normalized
absorption time have the joint law of the rescaled stopped chain and of its return time. -/
theorem IsChain.map_floorPath_absorption (hX : IsChain p n X μ) (hn : K < n)
    (C : LampertiCoupling Ω₁ (chainKernel p) v n) (H : ℝ≥0) :
    C.law.map (fun ω => (C.floorPath K H ω,
      (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (C.chain ω)).toReal / v n)) =
    ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (fun ω =>
      (DLoc.restrict H (rescaledPath v n (stoppedChain X K) ω),
        (returnTime X K ω : ℝ≥0∞).toReal / v n)) := by
  simp only [floorPath_eq_restrict]
  refine hX.map_coupling_chain C (G := fun w => (DLoc.restrict H (stoppedFloorPath (v n) n K w),
    (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K w).toReal / v n)) ?_ ?_
  · exact ((DLoc.measurable_restrict H).comp (measurable_stoppedFloorPath _ _ _)).prodMk
      ((measurable_extendedAbsorptionTime _ measurable_pi_apply K).ennreal_toReal.div_const _)
  · filter_upwards [hX.ae_stoppedFloorPath_eq hn v] with ω hω
    rw [hω.1, hω.2]

/-- Global form of the identification of the path that is not stopped. -/
theorem IsChain.map_stoppedFloorPath_zero (hX : IsChain p n X μ)
    (C : LampertiCoupling Ω₁ (chainKernel p) v n) :
    C.law.map (fun ω => stoppedFloorPath (v n) n 0 (C.chain ω)) =
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (rescaledPath v n X) :=
  hX.map_coupling_chain C (measurable_stoppedFloorPath _ _ _)
    (ae_of_all _ fun ω => stoppedFloorPath_zero X v n ω)

/-- At cutoff `0`, the floor path of the coupling on `[0, H]` has the law of the rescaled chain,
for every starting point. -/
theorem IsChain.map_floorPath_zero (hX : IsChain p n X μ)
    (C : LampertiCoupling Ω₁ (chainKernel p) v n) (H : ℝ≥0) :
    C.law.map (C.floorPath 0 H) =
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω)
        (fun ω => DLoc.restrict H (rescaledPath v n X ω)) := by
  have hfun : C.floorPath 0 H = fun ω =>
      DLoc.restrict H (stoppedFloorPath (v n) n 0 (C.chain ω)) :=
    funext fun ω => floorPath_eq_restrict C 0 H ω
  rw [hfun]
  exact hX.map_coupling_chain C
    (G := fun w => DLoc.restrict H (stoppedFloorPath (v n) n 0 w))
    ((DLoc.measurable_restrict H).comp (measurable_stoppedFloorPath _ _ _))
    (ae_of_all _ fun ω => congrArg (DLoc.restrict H) (stoppedFloorPath_zero X v n ω))

end Laws

end SelfSimilarMarkovChains
