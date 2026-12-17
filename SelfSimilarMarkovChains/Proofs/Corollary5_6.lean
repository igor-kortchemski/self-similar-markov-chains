/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.ApplicationStatements
public import SelfSimilarMarkovChains.Applications.EmbeddedCharacteristics
public import SelfSimilarMarkovChains.Applications.PowerTransfer
public import SelfSimilarMarkovChains.Convergence.CompactTransfer
public import SelfSimilarMarkovChains.Proofs.Remark4_10
public import SelfSimilarMarkovChains.Proofs.Theorem1
public import SelfSimilarMarkovChains.Proofs.Theorem3_i
public import SelfSimilarMarkovChains.Proofs.Theorem4

/-!
# Helpers for the proof of Corollary 5.6

The chain is transformed by the power embedding of order `d > 1`, chosen so that the Lévy measure of
the transformed chain has no atom at `-1`. The general theorems apply to the transformed chains, of
scale `powerScale d` and index `1 / d`, with limit `d ξ`. Their conclusions on compact intervals are
then transferred to the given chains by taking roots of order `d`. The return time to `1` of the
given chain started from `n` has the law of that of the transformed chain started from the image
of `n`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Analysis.RegularVariation BGW.Skorokhod
open BGW.Probability.TimeChange hiding UpwardTailBound

namespace SelfSimilarMarkovChains.Corollary5_6

/-! ## Theorem 1 on compact intervals -/

section General

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Without drift to `-∞`, the rescaled chains converge on compact intervals. The limit path `Z` is
a measurable version of the Lamperti transform. -/
theorem tendsto_compact_of_not_driftsToBot (h : Setting p a Pi b σ γ μ X ν ξ)
    (hdrift : ¬ DriftsToBot ξ ν) :
    have := h.prob
    have := h.prob_limit
    ∃ (H : ℕ → ℝ≥0) (Z : Ω' → DLoc), (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧ Measurable Z ∧
      (∀ᵐ ω ∂ν, (Z ω).1 = lamperti γ fun t => ξ t ω) ∧
      ∀ k, Tendsto
        (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
          (fun ω => DLoc.restrict (H k) (rescaledPath a n (X n) ω)))
        atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
          (fun ω => DLoc.restrict (H k) (Z ω)))) := by
  intro _ _
  obtain ⟨v, hv, hrv⟩ := exists_equivalent_monotone_scale h.scale
  obtain ⟨Ωc, _, C, H, Z, _, hH, hZ, hZeq, hconv⟩ :=
    Theorem1.tendsto_compact_poisson h.scale h.levyMeasure h.a1 h.a2 hv hrv h.levy hdrift
  obtain ⟨H', hH'pos, hH', hcont⟩ := exists_continuity_horizons (ν := ν) hZ
  refine ⟨H', Z, hH'pos, hH', hZ, hZeq, fun k => ?_⟩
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
  have htr : Tendsto r atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ+ => c n / a n) atTop (𝓝 1) :=
      PNat.tendsto_comp_val_iff.mpr (equivalentMonotoneScale_cleanScale hv).2.2.2
    have hinv : Tendsto (fun n : ℕ+ => a n / c n) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero
    simpa only [Real.toNNReal_one, Function.comp_def, r] using
      continuous_real_toNNReal.continuousAt.tendsto.comp hinv
  let Y' (n : ℕ+) (ω : Ωc n) := stoppedFloorPath (a n) n 0 ((C n).chain ω)
  have hY' (n : ℕ+) : Measurable (Y' n) :=
    (measurable_stoppedFloorPath _ _ _).comp (C n).measurable_chain
  have hfloor := tendsto_restrict_path_poissonFloor (μ := μc) (fun n => (C n).clock)
    (fun n => (C n).clock_poisson) (fun n => c n) hc hctop r hr htr
    (fun n ω j => stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / (n : ℕ))
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic 0) 0) j ((C n).chain ω))
    (fun n => Theorem1.poissonPath (C n) 0) Z Y'
    (fun n => Theorem1.measurable_poissonPath (C n) 0) hZ hY'
    (fun n => ae_of_all _ fun ω t => by
      have heval := (C n).poissonPath_eval 0 t ω ⟨t, t.2, le_rfl⟩
      rw [← Theorem1.restrict_poissonPath] at heval
      exact heval) (fun n => ae_of_all _ fun ω t => by
      have htime : c n * ((r n : ℝ) * t) = a n * t := by
        rw [hra, ← mul_assoc, mul_div_cancel₀ _ (hc n).ne']
      rw [htime]
      rfl) H hH hconv (hH'pos k) (hcont k)
  refine hfloor.congr fun n => ?_
  exact (h.chain n).map_coupling_chain (C n)
    (G := fun w => DLoc.restrict (H' k) (stoppedFloorPath (a n) n 0 w))
    ((DLoc.measurable_restrict (H' k)).comp (measurable_stoppedFloorPath _ _ _))
    (ae_of_all _ fun ω => congrArg (DLoc.restrict (H' k)) (stoppedFloorPath_zero (X n) a n ω))

end General

/-- A positive multiple of a process drifts to `-∞` if and only if the process does. -/
theorem driftsToBot_const_mul_iff {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ξ : ℝ≥0 → Ω' → ℝ} {d : ℝ} (hd : 0 < d) :
    DriftsToBot (fun t ω => d * ξ t ω) ν ↔ DriftsToBot ξ ν := by
  simp only [DriftsToBot, tendsto_const_mul_atBot_of_pos hd]

/-! ## The transformed chains -/

/-- The coordinate process on sequences of states, for every starting point. -/
@[expose] def coordinateChain (_n : ℕ+) (k : ℕ) (x : ℕ → ℕ+) : ℕ+ := x k

section ReturnTime

variable {p : ℕ+ → PMF ℕ+} {d : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {n : ℕ+} {X : ℕ → Ω → ℕ+}

private theorem measurable_returnTime_coordinate (N : ℕ+) :
    Measurable (returnTime (coordinateChain N) 1) :=
  measurable_returnTime (fun k => measurable_pi_apply k) 1

/-- The return time to `1` of a chain started from `n` has the law of that of the transformed chain
started from `powerEmbed d n`. -/
theorem map_returnTime_embedded (hd : 1 < d) (hX : IsChain p n X μ) :
    (ChainBasic.canonicalPNatMeasure (embeddedPMF d p) (powerEmbed d n)).map
      (returnTime (coordinateChain (powerEmbed d n)) 1) = μ.map (returnTime X 1) := by
  have hF := hX.powerEmbed hd
  have hlaw := ChainBasic.IsChain.map_eq_map
    (ChainBasic.isChain_canonicalPNatMeasure (embeddedPMF d p) (powerEmbed d n)) hF
  have hm := measurable_returnTime_coordinate (powerEmbed d n)
  have hpath : Measurable fun ω k => powerEmbed d (X k ω) :=
    Measurable.of_eval fun k => hF.measurable k
  have hpath₁ : Measurable fun (x : ℕ → ℕ+) k => x k := measurable_id
  calc
    _ = ((ChainBasic.canonicalPNatMeasure (embeddedPMF d p) (powerEmbed d n)).map
          fun x k => x k).map (returnTime (coordinateChain (powerEmbed d n)) 1) :=
        (Measure.map_map hm hpath₁).symm
    _ = (μ.map fun ω k => powerEmbed d (X k ω)).map
          (returnTime (coordinateChain (powerEmbed d n)) 1) := by rw [hlaw]
    _ = μ.map (returnTime (fun k ω => powerEmbed d (X k ω)) 1) := Measure.map_map hm hpath
    _ = μ.map (returnTime X 1) := congrArg μ.map (funext fun ω => returnTime_powerEmbed hd X ω)

/-- If the transformed chain started from `powerEmbed d n` returns to `1`, so does the chain started
from `n`. -/
theorem ae_returnTime_ne_top_of_embedded (hd : 1 < d) (hX : IsChain p n X μ)
    (h : ∀ᵐ x ∂ChainBasic.canonicalPNatMeasure (embeddedPMF d p) (powerEmbed d n),
      returnTime (coordinateChain (powerEmbed d n)) 1 x ≠ ⊤) :
    ∀ᵐ ω ∂μ, returnTime X 1 ω ≠ ⊤ := by
  have hs : MeasurableSet {t : ℕ∞ | t ≠ ⊤} := (measurableSet_singleton (⊤ : ℕ∞)).compl
  have h' := (ae_map_iff (measurable_returnTime_coordinate _).aemeasurable hs).2 h
  rw [map_returnTime_embedded hd hX] at h'
  exact (ae_map_iff (measurable_returnTime hX.measurable 1).aemeasurable hs).1 h'

/-- Expectations of functions of the return time to `1` are the same for the chain started from `n`
and for the transformed chain started from `powerEmbed d n`. -/
theorem lintegral_returnTime_embedded (hd : 1 < d) (hX : IsChain p n X μ) (f : ℕ∞ → ℝ≥0∞) :
    ∫⁻ x, f (returnTime (coordinateChain (powerEmbed d n)) 1 x)
        ∂ChainBasic.canonicalPNatMeasure (embeddedPMF d p) (powerEmbed d n) =
      ∫⁻ ω, f (returnTime X 1 ω) ∂μ := by
  have hf : Measurable f := measurable_of_countable f
  rw [← lintegral_map hf (measurable_returnTime_coordinate _), map_returnTime_embedded hd hX,
    lintegral_map hf (measurable_returnTime hX.measurable 1)]

end ReturnTime

section Transformed

variable {p : ℕ+ → PMF ℕ+} {Lam : Measure ℝ} {m : Measure ℕ+} {d : ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {ξ : ℝ≥0 → Ω' → ℝ}

/-- The canonical chains of the transformed transition probabilities and the process `d ξ` satisfy
the common setting, with scale `powerScale d` and index `1 / d`. -/
theorem setting_embedded (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    (hatom : coagulationPiNormalized Lam m {-1 / d} = 0)
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν) :
    Setting (Ω := fun _ => ℕ → ℕ+) (embeddedPMF d p) (powerScale d)
      (embeddedCoagulationPi d Lam m) (embeddedCoagulationDrift d Lam m) 0 (1 / d)
      (ChainBasic.canonicalPNatMeasure (embeddedPMF d p)) coordinateChain ν
      (fun t ω => d * ξ t ω) where
  scale := powerScale_isScale hd
  levyMeasure := EmbeddedCharacteristics.isLevyMeasure h hd hatom
  a1 := EmbeddedCharacteristics.a1 h hd
  a2 := EmbeddedCharacteristics.a2 h hd hatom
  prob _ := inferInstance
  chain N := ChainBasic.isChain_canonicalPNatMeasure (embeddedPMF d p) N
  prob_limit := inferInstance
  levy := EmbeddedCharacteristics.isLevy_embedded h (zero_lt_one.trans hd) hξ

/-- The transformed chain satisfies (A5) at the exponent `v / d` when the fragmentation measure has
a moment of order `v > 1` and the Laplace exponent of `ξ` is negative at `v`. -/
theorem a5_embedded (h : FragmentationCoagulation p Lam m) (hd : 1 < d) {v : ℝ} (hv : 1 < v)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ v) m)
    (hneg : laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) v < 0) :
    A5 (embeddedPMF d p) (powerScale d) (embeddedCoagulationPi d Lam m)
      (embeddedCoagulationDrift d Lam m) 0 (1 / d) (v / d) where
  index_lt := div_lt_div_of_pos_right hv (zero_lt_one.trans hd)
  tail := EmbeddedCharacteristics.upwardTailBound_embedded h hd hv.le hm
  laplace_neg := by
    rwa [EmbeddedCharacteristics.laplaceExponent_embedded h (zero_lt_one.trans hd)
      (zero_le_one.trans hv.le)]
  moment := EmbeddedCharacteristics.hasMoment_embedded h hd hv.le hm

/-- A fragmentation moment of order `β` gives those of every smaller order. -/
theorem integrable_rpow_of_le {v β : ℝ} (hvβ : v ≤ β)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) :
    Integrable (fun j : ℕ+ => (j : ℝ) ^ v) m := by
  refine hm.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun j => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast j.pos) hvβ

/-! ## Conclusions for the given chains -/

variable {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℕ → Ω n → ℕ+}

/-- Without drift to `-∞`, the rescaled chains converge to the Lamperti transform of `ξ`. -/
theorem tendstoInLaw_of_not_driftsToBot (h : FragmentationCoagulation p Lam m)
    (hX : ∀ n, IsChain p n (X n) (μ n))
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν)
    (hdrift : ¬ DriftsToBot ξ ν) :
    TendstoInLaw atTop μ (fun n => rescaled (fun n => n) n (X n)) ν
      fun ω => lamperti 1 fun t => ξ t ω := by
  obtain ⟨d, hd, hatom⟩ := EmbeddedCharacteristics.exists_power_no_cutoff_atom h
  have hset := setting_embedded h hd hatom hξ
  obtain ⟨H, Z, -, hH, hZ, hZξ, hconv⟩ := tendsto_compact_of_not_driftsToBot hset
    (mt (driftsToBot_const_mul_iff (zero_lt_one.trans hd)).1 hdrift)
  exact tendstoInLaw_chain_of_embedded hd hset.chain hX
    (Y₁ := fun N => rescaledPath (powerScale d) N (coordinateChain N))
    (fun _ => ae_of_all _ fun _ _ => rfl) hZ (hZξ.mono fun _ hω t => congrFun hω t) H hH hconv

/-- With drift to `-∞`, the return times to `1` and the lifetime of the limit are finite, and the
chains stopped at `1` converge jointly with their return times. -/
theorem tendstoInLawJoint_of_driftsToBot (h : FragmentationCoagulation p Lam m)
    (hX : ∀ n, IsChain p n (X n) (μ n))
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν)
    (hdrift : DriftsToBot ξ ν) :
    (∀ n, ∀ᵐ ω ∂μ n, returnTime (X n) 1 ω ≠ ⊤) ∧
      (∀ᵐ ω ∂ν, lifetime 1 (fun t => ξ t ω) ≠ ⊤) ∧
      TendstoInLawJoint atTop μ (fun n => rescaled (fun n => n) n (stoppedChain (X n) 1))
        (fun n ω => (returnTime (X n) 1 ω : ℝ≥0∞).toReal / n) ν
        (fun ω => lamperti 1 fun t => ξ t ω) fun ω => (lifetime 1 fun t => ξ t ω).toReal := by
  obtain ⟨d, hd, hatom⟩ := EmbeddedCharacteristics.exists_power_no_cutoff_atom h
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hset := setting_embedded h hd hatom hξ
  have hLam : Lam ≠ 0 := fun h0 =>
    EmbeddedCharacteristics.not_driftsToBot_of_zero h h0 hξ hdrift
  have hacc := (EmbeddedCharacteristics.accessible_one h hLam hd).2
  have hA3 := EmbeddedCharacteristics.a3 h hd
  have hdrift' := (driftsToBot_const_mul_iff hd0).2 hdrift
  obtain ⟨hfin, hlife, -⟩ := Theorem3_i.theorem3_i_proof hset hA3 hdrift' 1 hacc
  refine ⟨fun n => ae_returnTime_ne_top_of_embedded hd (hX n) (hfin (powerEmbed d n)), ?_, ?_⟩
  · simpa only [lifetime_one_div_mul hd0.ne'] using hlife
  obtain ⟨H, Z, -, hH, hZ, hZξ, hconv⟩ :=
    Theorem4.tendsto_compact_stopped_scale hset hA3 hdrift' hacc
  exact tendstoInLawJoint_stoppedChain_of_embedded hd hset.chain hX
    (Y₁ := fun N => rescaledPath (powerScale d) N (stoppedChain (coordinateChain N) 1))
    (fun _ => ae_of_all _ fun _ _ => rfl) (fun _ => ae_of_all _ fun _ => rfl) hZ
    (measurable_lifetime hset.levy.cadlag hset.levy.measurable (1 / d)).ennreal_toReal
    (hZξ.mono fun _ hω t => congrFun hω t) (ae_of_all _ fun _ => rfl) H hH hconv

/-- When the Laplace exponent of `ξ` is negative at `1` and the fragmentation measure has a moment
of order `β > 1`, the process `ξ` drifts to `-∞` and the chains that are not stopped converge. -/
theorem driftsToBot_and_tendstoInLaw (hun : Theorem4.UnstoppedErrorOfA5)
    (h : FragmentationCoagulation p Lam m) (hX : ∀ n, IsChain p n (X n) (μ n))
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν)
    (hneg : laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) 1 < 0)
    {β : ℝ} (hβ : 1 < β) (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) :
    DriftsToBot ξ ν ∧
      TendstoInLaw atTop μ (fun n => rescaled (fun n => n) n (X n)) ν
        fun ω => lamperti 1 fun t => ξ t ω := by
  obtain ⟨d, hd, hatom⟩ := EmbeddedCharacteristics.exists_power_no_cutoff_atom h
  have hset := setting_embedded h hd hatom hξ
  obtain ⟨v, hv, hvneg⟩ :=
    EmbeddedCharacteristics.exists_laplaceExponent_neg h one_pos hβ hneg
  have hA5 := a5_embedded h hd hv.1 (integrable_rpow_of_le hv.2.le hm) hvneg
  refine ⟨(driftsToBot_const_mul_iff (zero_lt_one.trans hd)).1
    (Remark4_10.driftsToBot_of_A4 hset hA5.toA4), ?_⟩
  obtain ⟨H, Z, -, hH, hZ, hZξ, hconv⟩ :=
    Theorem4.tendsto_compact_of_a5 hset hA5 (hun hset hA5)
  exact tendstoInLaw_chain_of_embedded hd hset.chain hX
    (Y₁ := fun N => rescaledPath (powerScale d) N (coordinateChain N))
    (fun _ => ae_of_all _ fun _ _ => rfl) hZ (hZξ.mono fun _ hω t => congrFun hω t) H hH hconv

/-- When the Laplace exponent of `ξ` is negative at `q ≥ 1` and the fragmentation measure has a
moment of order `β > q`, the moments of order `q` of the rescaled return times to `1` converge to
that of the lifetime of the limit, which is finite. -/
theorem tendsto_moment_returnTime (h : FragmentationCoagulation p Lam m)
    (hX : ∀ n, IsChain p n (X n) (μ n))
    (hξ : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν)
    (hdrift : DriftsToBot ξ ν) {q β : ℝ} (hq : 1 ≤ q) (hqβ : q < β)
    (hneg : laplaceExponent 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) q < 0)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) :
    ∫⁻ ω, lifetime 1 (fun t => ξ t ω) ^ q ∂ν < ⊤ ∧
      Tendsto (fun n : ℕ+ => ∫⁻ ω, ((returnTime (X n) 1 ω : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q ∂μ n) atTop
        (𝓝 (∫⁻ ω, lifetime 1 (fun t => ξ t ω) ^ q ∂ν)) := by
  obtain ⟨d, hd, hatom⟩ := EmbeddedCharacteristics.exists_power_no_cutoff_atom h
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hset := setting_embedded h hd hatom hξ
  obtain ⟨v, hv, hvneg⟩ :=
    EmbeddedCharacteristics.exists_laplaceExponent_neg h (zero_lt_one.trans_le hq) hqβ hneg
  have hA5 := a5_embedded h hd (hq.trans_lt hv.1) (integrable_rpow_of_le hv.2.le hm) hvneg
  have hLam : Lam ≠ 0 := fun h0 =>
    EmbeddedCharacteristics.not_driftsToBot_of_zero h h0 hξ hdrift
  have hexp : v / d / (1 / d) = v := by field_simp
  obtain ⟨hfin, hlim⟩ := Remark4_10.remark4_10_proof hset 1
    (EmbeddedCharacteristics.accessible_one h hLam hd).2 (v / d) hA5.toA4
    (fun N _ => hA5.moment N) q hq (by rw [hexp]; exact hv.1)
  simp only [lifetime_one_div_mul hd0.ne'] at hfin hlim
  refine ⟨hfin, (hlim.comp (tendsto_powerEmbed_atTop hd)).congr fun n => ?_⟩
  have hscale : ENNReal.ofReal (powerScale d (powerEmbed d n)) = (n : ℝ≥0∞) := by
    rw [powerScale_powerEmbed hd, ENNReal.ofReal_natCast]
  simp only [Function.comp_apply, hscale]
  exact lintegral_returnTime_embedded hd (hX n) fun t => ((t : ℝ≥0∞) / (n : ℝ≥0∞)) ^ q

end Transformed

/-- Corollary 5.6, from the estimate `UnstoppedError` for all chains that satisfy `Setting`
and (A5). -/
theorem corollary5_6_of (hun : Theorem4.UnstoppedErrorOfA5) {p : ℕ+ → PMF ℕ+}
    {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℕ+} : SelfSimilarMarkovChains.Corollary5_6 p μ X := by
  intro Lam m h _ hX mean Pi Pi' b Ω' _ ν _ ξ hξ
  have hξ' : IsLevy 0 (coagulationDrift Lam m) (coagulationPiNormalized Lam m) ξ ν := hξ
  refine ⟨tendstoInLaw_of_not_driftsToBot h hX hξ', tendstoInLawJoint_of_driftsToBot h hX hξ',
    fun hmean β hβ hm => ?_⟩
  obtain ⟨hdrift, hlaw⟩ := driftsToBot_and_tendstoInLaw hun h hX hξ'
    ((EmbeddedCharacteristics.laplaceExponent_one_neg_iff h).2 hmean) hβ hm
  exact ⟨hdrift, hlaw, fun q hq hqβ hineq => tendsto_moment_returnTime h hX hξ' hdrift hq hqβ
    ((EmbeddedCharacteristics.laplaceExponent_neg_iff h (zero_lt_one.trans_le hq)).2 hineq) hm⟩

/-- Corollary 5.6: the number of particles in a fragmentation-coagulation process. -/
theorem corollary5_6_proof {p : ℕ+ → PMF ℕ+} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+} :
    SelfSimilarMarkovChains.Corollary5_6 p μ X :=
  corollary5_6_of Theorem4.unstoppedErrorOfA5

end SelfSimilarMarkovChains.Corollary5_6
