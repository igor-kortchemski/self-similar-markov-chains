/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Consequences
public import SelfSimilarMarkovChains.Bridges.Assembly
public import SelfSimilarMarkovChains.Convergence.PoissonFloor
public import SelfSimilarMarkovChains.Estimates.Lifetime
public import SelfSimilarMarkovChains.Estimates.SmallFoster

/-! # Helpers for the proof of Theorem 1 -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Analysis.RegularVariation BGW.Skorokhod
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains.Theorem1

private theorem tendsto_uncapped
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀) (H : ℝ)
    {Y : ∀ n, Ω n → E} {Z : Ω₀ → E}
    {Ycap : ∀ n, ℕ → Ω n → E} {Zcap : ℕ → Ω₀ → E}
    {A : ∀ n, ℕ → Ω n → ℝ} {B : ℕ → Ω₀ → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hYcap : ∀ n k, Measurable (Ycap n k)) (hZcap : ∀ k, Measurable (Zcap k))
    (hA : ∀ n k, Measurable (A n k)) (hB : ∀ k, Measurable (B k))
    (hconv : ∀ k, Tendsto (fun n => (μ n).map (fun ω => (Ycap n k ω, A n k ω))) atTop
      (𝓝 (ν.map (fun ω => (Zcap k ω, B k ω)))))
    (hYe : ∀ n k ω, H < A n k ω → Ycap n k ω = Y n ω)
    (hZe : ∀ k ω, H < B k ω → Zcap k ω = Z ω)
    (hmono : ∀ ω, Monotone (fun k => B k ω)) (hunbounded : ∀ ω, ∃ k, H < B k ω) :
    Tendsto (fun n => (μ n).map (Y n)) atTop (𝓝 (ν.map Z)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let S (k : ℕ) := (Z ⁻¹' F) ∪ {ω | B k ω ≤ H}
  have hSm (k : ℕ) : MeasurableSet (S k) :=
    (hZ hF.measurableSet).union (measurableSet_le (hB k) measurable_const)
  have hSm' : Antitone S := fun i j hij =>
    union_subset_union_right _ fun ω hω => (hmono ω hij).trans hω
  have hInter : (⋂ k, S k) = Z ⁻¹' F := by
    ext ω
    constructor
    · intro hω
      obtain ⟨k, hk⟩ := hunbounded ω
      exact (mem_iInter.mp hω k).resolve_right (not_le_of_gt hk)
    · exact fun hω => mem_iInter.mpr fun _ => Or.inl hω
  rw [ProbabilityMeasure.map_apply' _ hZ.aemeasurable hF.measurableSet, ← hInter,
    hSm'.measure_iInter (fun k => (hSm k).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun k => ?_
  -- A path in the closed set either agrees with its capped version or has a short clock.
  let G : Set (E × ℝ) := Prod.fst ⁻¹' F ∪ Prod.snd ⁻¹' Iic H
  have hG : IsClosed G :=
    (hF.preimage continuous_fst).union (isClosed_Iic.preimage continuous_snd)
  have hle (n : ℕ) : ((μ n).map (Y n) : Measure E) F ≤
      ((μ n).map (fun ω => (Ycap n k ω, A n k ω)) : Measure (E × ℝ)) G := by
    rw [ProbabilityMeasure.map_apply' _ (hY n).aemeasurable hF.measurableSet,
      ProbabilityMeasure.map_apply' _ ((hYcap n k).prodMk (hA n k)).aemeasurable
        hG.measurableSet]
    apply measure_mono
    intro ω hω
    by_cases h : H < A n k ω
    · exact Or.inl (show Ycap n k ω ∈ F by rwa [hYe n k ω h])
    · exact Or.inr (le_of_not_gt h)
  refine (limsup_le_limsup (Eventually.of_forall hle)).trans
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hconv k) hG).trans ?_)
  rw [ProbabilityMeasure.map_apply' _ ((hZcap k).prodMk (hB k)).aemeasurable
    hG.measurableSet]
  apply measure_mono
  intro ω hω
  by_cases h : H < B k ω
  · have h' : Zcap k ω ∈ F := hω.resolve_right (not_le_of_gt h)
    exact Or.inl (show Z ω ∈ F by rwa [← hZe k ω h])
  · exact Or.inr (le_of_not_gt h)

private theorem measurable_capped_clock {Ω : Type*} [MeasurableSpace Ω] {x : Ω → DLoc}
    (hx : Measurable x) (a : ℕ → ℝ) (M n : ℕ) (T : ℝ≥0) :
    Measurable (fun ω => lampertiCappedIntegral a M n (x ω) T) := by
  have he : Measurable (fun p : Ω × ℝ => (x p.1).1 p.2.toNNReal) :=
    DLoc.measurable_eval₂.comp ((hx.comp measurable_fst).prodMk (by fun_prop))
  have hr : Measurable (fun p : Ω × ℝ =>
      stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp ((x p.1).1 p.2.toNNReal)⌋₊ / a n) :=
    (measurable_of_countable (fun j => stoppedLampertiRate a M j / a n)).comp
      (Nat.measurable_floor.comp (measurable_const.mul (Real.measurable_exp.comp he)))
  exact (hr.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (T : ℝ)))).measurable

private theorem stoppedExpPath_eq_restrict (γ : ℝ) (x : DLoc)
    (hlife : lifetime γ x.1 = ⊤) (T H : ℝ≥0)
    (hT : (H : ℝ) ≤ exponentialClock γ x.1 T) :
    stoppedExpPath x γ x.1 (exponentialClockLocallyIntegrable_of_isCadlag x.2) T H =
      DLoc.restrict H (lampertiPath γ x (Or.inr hlife)) := by
  ext t
  have hloc := exponentialClockLocallyIntegrable_of_isCadlag (γ := γ) x.2
  have htop : exponentialClockLifetime γ x.1 = ⊤ :=
    (lifetime_eq_exponentialClockLifetime x.2 γ).symm.trans hlife
  have ht : ENNReal.ofReal t.1 < exponentialClockLifetime γ x.1 := by simp [htop]
  have hle := (exponentialClockInverse_le_coe_iff hloc T t.1).mpr (t.2.2.trans hT)
  change _ = lamperti γ x.1 ⟨t.1, t.2.1⟩
  refine Eq.trans ?_ (lamperti_eq_absorbedExponentialTimeChange x.2 γ ⟨t.1, t.2.1⟩).symm
  rw [stoppedExpPath_self_apply]
  change stoppedExponentialTimeChange γ x.1 T t.1 = absorbedExponentialTimeChange γ x.1 t.1
  rw [absorbedExponentialTimeChange_eq_exp ht, stoppedExponentialTimeChange,
    boundedExponentialClockInverse, min_eq_left hle]

private theorem exists_nat_clock_gt (γ : ℝ) (x : DLoc)
    (hlife : lifetime γ x.1 = ⊤) (H : ℝ≥0) :
    ∃ k : ℕ, (H : ℝ) < exponentialClock γ x.1 k := by
  by_contra! h
  have htop : exponentialClockLifetime γ x.1 = ⊤ :=
    (lifetime_eq_exponentialClockLifetime x.2 γ).symm.trans hlife
  have hle : exponentialClockLifetime γ x.1 ≤ ENNReal.ofReal H := by
    apply iSup_le
    intro T
    obtain ⟨k, hk⟩ := exists_nat_ge T
    exact ENNReal.ofReal_le_ofReal ((monotone_exponentialClock
      (exponentialClockLocallyIntegrable_of_isCadlag x.2) hk).trans (h k))
  simp [htop] at hle

private theorem isCadlag_of_compact_restrictions {f : ℝ≥0 → ℝ}
    (hf : ∀ H : ℝ≥0, IsCadlag (fun t : Icc (0 : ℝ) (H : ℝ) => f ⟨t.1, t.2.1⟩)) :
    IsCadlag f := by
  have localize (t : ℝ≥0) :
      ∃ (H : ℝ≥0) (c : ℝ≥0 → Icc (0 : ℝ) (H : ℝ)),
        (∀ᶠ u in 𝓝 t, (c u : ℝ) = (u : ℝ)) ∧ Continuous c := by
    let H := t + 1
    let c (u : ℝ≥0) : Icc (0 : ℝ) (H : ℝ) :=
      ⟨min (u : ℝ) H, le_min u.2 H.2, min_le_right _ _⟩
    refine ⟨H, c, ?_, (continuous_subtype_val.min continuous_const).subtype_mk _⟩
    have htH : t < H := by simp [H]
    filter_upwards [Iio_mem_nhds htH] with u hu
    exact min_eq_left (NNReal.coe_le_coe.mpr (le_of_lt hu))
  constructor
  · intro t
    obtain ⟨H, c, he, hc⟩ := localize t
    have ht := he.self_of_nhds
    have hmap : Tendsto c (𝓝[>] t) (𝓝[>] c t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu htu
      change (c t : ℝ) < (c u : ℝ)
      rw [ht, hu]
      exact htu
    have hlim := ((hf H).isRightContinuous (c t)).tendsto.comp hmap
    change Tendsto f (𝓝[>] t) (𝓝 (f t))
    have heq : f ⟨(c t : ℝ), (c t).2.1⟩ = f t := congrArg f (Subtype.ext ht)
    rw [← heq]
    apply hlim.congr'
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun u hu => congrArg f (Subtype.ext hu)
  · intro t
    obtain ⟨H, c, he, hc⟩ := localize t
    have ht := he.self_of_nhds
    have hmap : Tendsto c (𝓝[<] t) (𝓝[<] c t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hut
      change (c u : ℝ) < (c t : ℝ)
      rw [ht, hu]
      exact hut
    obtain ⟨l, hl⟩ := (hf H).tendsto_nhdsLT (c t)
    refine ⟨l, (hl.comp hmap).congr' ?_⟩
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun u hu => congrArg f (Subtype.ext hu)

section PoissonPath

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : Kernel ℕ ℕ} [IsMarkovKernel P] {v : ℕ → ℝ} {n : ℕ}

/-- The rescaled stopped chain evaluated at a discrete step. -/
noncomputable def stoppedValue (C : LampertiCoupling Ω P v n) (M : ℕ) (ω : Ω) (j : ℕ) : ℝ :=
  stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
    (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0) j (C.chain ω)

/-- The coupled Poisson path on the nonnegative half-line. -/
noncomputable def poissonPath (C : LampertiCoupling Ω P v n) (M : ℕ) (ω : Ω) : DLoc :=
  ⟨fun t => stoppedValue C M ω ⌊C.clock ω (v n * t)⌋₊, by
    apply isCadlag_of_compact_restrictions
    intro H
    convert (C.poissonPath M H ω).isCadlag' using 1
    funext t
    exact (C.poissonPath_eval M H ω t).symm⟩

/-- Evaluation of the Poisson path samples the stopped chain at the clock count. -/
theorem poissonPath_apply (C : LampertiCoupling Ω P v n) (M : ℕ) (ω : Ω) (t : ℝ≥0) :
    (poissonPath C M ω).1 t = stoppedValue C M ω ⌊C.clock ω (v n * t)⌋₊ := by rfl

/-- The restriction of the Poisson path agrees with the coupling on every compact interval. -/
theorem restrict_poissonPath (C : LampertiCoupling Ω P v n) (M : ℕ) (ω : Ω) (H : ℝ≥0) :
    DLoc.restrict H (poissonPath C M ω) = C.poissonPath M H ω := by
  ext t
  exact (C.poissonPath_eval M H ω t).symm

/-- The Poisson path is measurable in the evaluation σ-algebra. -/
theorem measurable_poissonPath (C : LampertiCoupling Ω P v n) (M : ℕ) :
    Measurable (poissonPath C M) := by
  apply measurable_dloc_mk
  intro t
  let te : Icc (0 : ℝ) (t : ℝ) := ⟨t, t.2, le_rfl⟩
  have hm := (BGW.Skorokhod.measurable_eval (E := ℝ) te).comp
    (C.measurable_poissonPath M t)
  convert hm using 1
  funext ω
  exact (C.poissonPath_eval M t ω te).symm

end PoissonPath

variable {p : ℕ+ → PMF ℕ+} {a v : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- The coupled Poisson paths at cutoff zero converge on compact horizons tending to infinity.
The limit path is a measurable version of the Lamperti transform. -/
theorem tendsto_compact_poisson [IsProbabilityMeasure ν]
    (ha : IsScale γ a) (hPi : IsLevyMeasure Pi) (hA1 : A1 p a Pi) (hA2 : A2 p a Pi b σ)
    (hv : EquivalentMonotoneScale a v) (hrv : RegularlyVaryingSeq γ v)
    (hξ : IsLevy σ b Pi ξ ν) (hdrift : ¬ DriftsToBot ξ ν) :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (C : ∀ n, LampertiCoupling (Ω n) (chainKernel p) (cleanScale v) n)
      (H : ℕ → ℝ≥0) (Z : Ω' → DLoc),
      (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
      (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
      ∀ k, Tendsto (fun n : ℕ+ => (C n).law.map
        (fun ω => DLoc.restrict (H k) (poissonPath (C n) 0 ω))) atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => DLoc.restrict (H k) (Z ω)))) := by
  obtain ⟨Ω, _, ⟨C⟩⟩ := exists_assembly_coupling ha hPi hA1 hA2 hv hrv
  have hlife := hξ.lifetime_top_of_not_driftsToBot hPi ha.index_pos hdrift
  obtain ⟨x₀, hx₀, hx, hinfinite⟩ := exists_infinite_lifetime_levyPath hξ hlife
  obtain ⟨H, hH, hHtop, hgood⟩ := exists_good_horizons hξ γ hx₀ hx
  let Z (ω : Ω') := lampertiPath γ (x₀ ω) (Or.inr (hinfinite ω))
  have hZ : Measurable Z := measurable_lampertiPath hx₀ _
  refine ⟨Ω, inferInstance, C, H, Z, hH, hHtop, hZ, ?_, fun k => ?_⟩
  · filter_upwards [hx] with ω hω
    change lamperti γ (x₀ ω).1 = _
    rw [hω, levyPath_zero_val]
  let q : ProbabilityMeasure Ω' := ⟨ν, inferInstance⟩
  have hs := (isScale_of_equivalentMonotoneScale ha hv hrv).cleanScale
  have hcap (j : ℕ) :=
    tendsto_probabilityMap_lamperti_and_cappedIntegral C (M := 0)
      hs.regularlyVaryingSeq (equivalentMonotoneScale_cleanScale hv).2.2.1 hs.pos
      ha.index_pos (H k).2 q hx₀ j
      (tendsto_restrict_logPath ha hPi hA1 hA2 hv hrv C hξ hx₀ hx 0 j)
      (hgood k j).1 (hgood k j).2
  have hmZ : Measurable (fun ω => DLoc.restrict (H k) (Z ω)) :=
    (DLoc.measurable_restrict _).comp hZ
  have hxEval : Measurable (fun p : Ω' × ℝ≥0 => (x₀ p.1).1 p.2) :=
    DLoc.measurable_eval₂.comp ((hx₀.comp measurable_fst).prodMk measurable_snd)
  have hfull := tendsto_uncapped (fun n => (C n).law) q (H k)
    (fun n => (C n).measurable_poissonPath 0 (H k)) hmZ
    (fun n j => (C n).measurable_cappedPath 0 j (H k))
    (fun j => measurable_stoppedExpPath hx₀ γ j (H k))
    (fun n j => measurable_capped_clock ((C n).measurable_logPath 0) _ _ _ j)
    (fun j => measurable_exponentialClock_apply hxEval j)
    hcap (fun n j ω h => ?_) (fun j ω h => ?_) (fun ω i j hij => ?_)
    (fun ω => exists_nat_clock_gt γ (x₀ ω) (hinfinite ω) (H k))
  · simpa only [restrict_poissonPath] using PNat.tendsto_comp_val_iff.mpr hfull
  · ext t
    rw [LampertiCoupling.cappedPath_eval, (C n).poissonPath_eval,
      min_eq_left (t.2.2.trans h.le)]
  · exact stoppedExpPath_eq_restrict γ (x₀ ω) (hinfinite ω) j (H k) h.le
  · exact monotone_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2)
      (Nat.cast_le.mpr hij)

private theorem measurable_path_pair {W : Type*} [MeasurableSpace W] {Y : W → DLoc}
    (hY : Measurable Y) : Measurable (fun ω => ((Y ω).1, ())) :=
  (Measurable.of_eval fun t => (DLoc.measurable_eval t).comp hY).prodMk measurable_const

/-- The non-drifting-to-`-∞` case of the scaling limit for the original discrete chains. -/
theorem theorem1_proof
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} :
    SelfSimilarMarkovChains.Theorem1 p a Pi b σ γ μ X ν ξ := by
  intro h hdrift
  let : ∀ n, IsProbabilityMeasure (μ n) := h.prob
  let : IsProbabilityMeasure ν := h.prob_limit
  obtain ⟨v, hv, hrv⟩ := exists_equivalent_monotone_scale h.scale
  obtain ⟨Ωc, _, C, H, Z, _, hH, hZ, hZeq, hconv⟩ :=
    tendsto_compact_poisson h.scale h.levyMeasure h.a1 h.a2 hv hrv h.levy hdrift
  let μc (n : ℕ+) : Measure (Ωc n) := (C n).law
  let (n : ℕ+) : IsProbabilityMeasure (μc n) := (C n).law.prop
  let c := cleanScale v
  have hc (n : ℕ+) : 0 < c n := (equivalentMonotoneScale_cleanScale hv).2.1 n n.pos
  have hctop : Tendsto (fun n : ℕ+ => c n) atTop atTop :=
    (PNat.tendsto_comp_val_iff.mpr
      (hrv.tendsto_atTop hv.2.2.1 hv.2.1 h.scale.index_pos)).congr
        (fun n => (cleanScale_pnat n).symm)
  let r (n : ℕ+) : ℝ≥0 := (a n / c n).toNNReal
  have hr (n : ℕ+) : 0 < r n := Real.toNNReal_pos.mpr (div_pos (h.scale.pos n n.pos) (hc n))
  have hra (n : ℕ+) : (r n : ℝ) = a n / c n :=
    Real.coe_toNNReal _ (div_nonneg (h.scale.pos n n.pos).le (hc n).le)
  have hratio : Tendsto (fun n : ℕ+ => c n / a n) atTop (𝓝 1) :=
    PNat.tendsto_comp_val_iff.mpr (equivalentMonotoneScale_cleanScale hv).2.2.2
  have htr : Tendsto r atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ+ => a n / c n) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero
    simpa only [Real.toNNReal_one, Function.comp_def, r] using
      continuous_real_toNNReal.continuousAt.tendsto.comp hinv
  let Y' (n : ℕ+) (ω : Ωc n) := stoppedFloorPath (a n) n 0 ((C n).chain ω)
  have hY' (n : ℕ+) : Measurable (Y' n) :=
    (measurable_stoppedFloorPath _ _ _).comp (C n).measurable_chain
  have hfloor : TendstoInLaw atTop μc (fun n ω => (Y' n ω).1) ν (fun ω => (Z ω).1) := by
    refine tendstoInLaw_poissonFloor (fun n => (C n).clock) (fun n => (C n).clock_poisson)
      (fun n => c n) hc hctop r hr htr (fun n => stoppedValue (C n) 0)
      (fun n => poissonPath (C n) 0) Z Y' (fun n => measurable_poissonPath (C n) 0)
      hZ hY' (fun n => ae_of_all _ fun _ _ => rfl) (fun n => ae_of_all _ fun ω t => ?_)
      H hH hconv
    have htime : c n * ((r n : ℝ) * t) = a n * t := by
      rw [hra, ← mul_assoc, mul_div_cancel₀ _ (hc n).ne']
    rw [htime]
    rfl
  have hX (n : ℕ+) : Measurable (rescaledPath a n (X n)) :=
    measurable_rescaledPath (h.chain n).measurable a n
  have hmap (n : ℕ+) :
      (C n).law.map (Y' n) =
        ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
          (rescaledPath a n (X n)) :=
    (h.chain n).map_coupling_chain (C n) (measurable_stoppedFloorPath _ _ _)
      (ae_of_all _ fun ω => stoppedFloorPath_zero (X n) a n ω)
  have hlaw (n : ℕ+) :
      (μc n).map (fun ω => ((Y' n ω).1, ())) =
        (μ n).map (fun ω => (rescaled a n (X n) ω, ())) := by
    let toPair (y : DLoc) := (y.1, ())
    have hm : Measurable toPair := measurable_path_pair measurable_id
    change (μc n).map (toPair ∘ Y' n) = (μ n).map (toPair ∘ rescaledPath a n (X n))
    rw [← Measure.map_map hm (hY' n), ← Measure.map_map hm (hX n)]
    exact congrArg (fun q : ProbabilityMeasure DLoc => (q : Measure DLoc).map toPair) (hmap n)
  have hgiven : TendstoInLaw atTop μ (fun n => rescaled a n (X n)) ν (fun ω => (Z ω).1) :=
    tendstoInLawJoint_congr_law
      (fun n => (measurable_path_pair (hY' n)).aemeasurable)
      (fun n => (measurable_path_pair (hX n)).aemeasurable) hlaw hfloor
      (fun n => ⟨fun t => ((DLoc.measurable_eval t).comp (hX n)).aemeasurable,
        measurable_const.aemeasurable⟩)
      (fun n => ae_of_all _ fun ω => (rescaledPath a n (X n) ω).2)
  exact (tendstoInLawJoint_congr_ae (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    hZeq EventuallyEq.rfl).mp hgiven

end SelfSimilarMarkovChains.Theorem1
