/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Data
public import SelfSimilarMarkovChains.Proofs.JumpProcess
public import BGW.Probability.CompetingClocksAuxLaw
public import BGW.Probability.TimeChange.LogJumpGenerator
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernelConstruction

/-!
# Laws of arbitrary pure jump processes
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function Preorder
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains

private theorem weighted_scaledJumpLaw (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < j → 0 ≤ a j) (j : ℕ) (u : ℝ) :
    ENNReal.ofReal u • scaledJumpLaw p a j =
      ENNReal.ofReal (u * cleanScale a j) • logRatioJumpLaw (chainKernel p) j := by
  by_cases hj : 0 < j
  · have hrow := logRatioJumpLaw_chainKernel p (⟨j, hj⟩ : ℕ+)
    change logRatioJumpLaw (chainKernel p) j = _ at hrow
    rw [hrow, scaledJumpLaw, dite_eq_left hj, cleanScale, ite_eq_right (Nat.ne_of_gt hj),
      ENNReal.ofReal_mul' (ha j hj), mul_smul]
  · have hzero : j = 0 := by omega
    subst j
    simp [scaledJumpLaw, cleanScale]

private theorem jumpRates_interp_of_pos_nonneg
    {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ : ℝ}
    (ha : ∀ j, 0 < j → 0 ≤ a j) (n : ℕ+) :
    jumpRates p a n = interpJumpMeasure (generatorData p (cleanScale a) Pi b σ) n := by
  funext x
  have hf : interpFraction n x = Int.fract ((n : ℝ) * Real.exp x) := by
    unfold interpFraction interpFloor Int.fract
    rw [natCast_floor_eq_intCast_floor (by positivity)]
  unfold jumpRates interpJumpMeasure
  rw [hf]
  change _ =
    ENNReal.ofReal ((1 - Int.fract ((n : ℝ) * Real.exp x)) *
        cleanScale a ⌊(n : ℝ) * Real.exp x⌋₊) •
      logRatioJumpLaw (chainKernel p) ⌊(n : ℝ) * Real.exp x⌋₊ +
    ENNReal.ofReal (Int.fract ((n : ℝ) * Real.exp x) *
        cleanScale a (⌊(n : ℝ) * Real.exp x⌋₊ + 1)) •
      logRatioJumpLaw (chainKernel p) (⌊(n : ℝ) * Real.exp x⌋₊ + 1)
  rw [weighted_scaledJumpLaw p a ha, weighted_scaledJumpLaw p a ha]

/-- Interpolation agrees with BGW for nonnegative scales, including scales with zero rates. -/
theorem jumpRates_eq_interpJumpMeasure_of_nonneg
    {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ : ℝ}
    (ha : ∀ j, 0 ≤ a j) (n : ℕ+) :
    jumpRates p a n = interpJumpMeasure (generatorData p (cleanScale a) Pi b σ) n :=
  jumpRates_interp_of_pos_nonneg (fun j _ => ha j) n

/-- The interpolated rates of a positive scale agree with BGW's jump measure. -/
theorem jumpRates_eq_interpJumpMeasure
    {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
    (ha : IsScale γ a) (n : ℕ+) :
    jumpRates p a n = interpJumpMeasure (generatorData p (cleanScale a) Pi b σ) n :=
  jumpRates_interp_of_pos_nonneg (fun j hj => (ha.pos j hj).le) n

/-- Embed a cemetery-valued real state into the extended real line. -/
noncomputable def cemeteryToEReal (z : WithTop ℝ) : EReal :=
  z.recTopCoe (⊤ : EReal) (fun u : ℝ => (u : EReal))

private theorem map_nextLaw_cemetery
    {d : LogJumpGeneratorData} {n : ℕ} {x : ℝ} (Q : MinimalCemeteryProcess d n x) (z : ℝ) :
    (nextLaw (interpJumpMeasure d n) z).map (fun y : ℝ => (y : WithTop ℝ)) =
      Q.jumpKernel (z : WithTop ℝ) := by
  classical
  rw [Q.jumpKernel_apply, LogJumpApproximation.cemeteryRate_coe, nextLaw]
  by_cases hz : interpJumpMeasure d n z univ = 0
  · rw [ite_eq_left hz, ite_eq_left hz, Measure.map_dirac' WithTop.measurable_coe]
  · rw [ite_eq_right hz, ite_eq_right hz, Measure.map_smul _ WithTop.measurable_coe.aemeasurable,
      Measure.map_map WithTop.measurable_coe (by fun_prop)]
    rfl

private noncomputable def cemeteryLastKernel
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (k : ℕ) :
    Kernel (Finset.Iic k → WithTop ℝ) (WithTop ℝ) :=
  κ.comap (fun u => u ⟨k, by simp⟩) (measurable_pi_apply _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {q : ℝ → Measure ℝ} {x : ℝ} {L : ℝ≥0 → Ω → EReal}
  {d : LogJumpGeneratorData} {n : ℕ}

private theorem map_cemetery_states
    (Q : MinimalCemeteryProcess d n x) (Z : ℕ → Ω → ℝ) (hZ : ∀ k, Measurable (Z k))
    (hzero : ∀ᵐ ω ∂μ, Z 0 ω = x)
    (hstep : ∀ (k : ℕ) (A : Set (Iic k → ℝ)) (B : Set ℝ),
      MeasurableSet A → MeasurableSet B →
      μ ({ω | (fun i : Iic k => Z i ω) ∈ A} ∩ {ω | Z (k + 1) ω ∈ B}) =
        ∫⁻ ω in {ω | (fun i : Iic k => Z i ω) ∈ A},
          nextLaw (interpJumpMeasure d n) (Z k ω) B ∂μ) :
    μ.map (fun ω k => (Z k ω : WithTop ℝ)) =
      canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ) := by
  let Y (ω : Ω) (k : ℕ) := (Z k ω : WithTop ℝ)
  have hY : Measurable Y := Measurable.of_eval fun k => WithTop.measurable_coe.comp (hZ k)
  let _ := Q.jumpKernel_markov
  let _ (k : ℕ) : IsMarkovKernel (cemeteryLastKernel Q.jumpKernel k) := by
    unfold cemeteryLastKernel
    infer_instance
  change μ.map Y = Kernel.trajMeasure (Measure.dirac (x : WithTop ℝ))
    (cemeteryLastKernel Q.jumpKernel)
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ Y hY
  · filter_upwards [hzero] with ω hω
    exact congrArg (fun z : ℝ => (z : WithTop ℝ)) hω
  · intro k
    have hh : Measurable (fun ω => frestrictLe k (Y ω)) := (measurable_frestrictLe k).comp hY
    have hp : Measurable (fun ω => (frestrictLe k (Y ω), Y ω (k + 1))) :=
      hh.prodMk (Measurable.eval hY)
    apply Measure.ext_prod
    intro A B hA hB
    let enc (f : Iic k → ℝ) (i : Finset.Iic k) :=
      (f ⟨i, Finset.mem_Iic.mp i.property⟩ : WithTop ℝ)
    have henc : Measurable enc :=
      Measurable.of_eval fun _ => WithTop.measurable_coe.comp (measurable_pi_apply _)
    rw [Measure.map_apply hp (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe (cemeteryLastKernel Q.jumpKernel k) hB) hh]
    change μ ({ω | (fun i : Iic k => Z i ω) ∈ enc ⁻¹' A} ∩
        {ω | Z (k + 1) ω ∈ (fun z : ℝ => (z : WithTop ℝ)) ⁻¹' B}) =
      ∫⁻ ω in {ω | (fun i : Iic k => Z i ω) ∈ enc ⁻¹' A},
        Q.jumpKernel (Z k ω : WithTop ℝ) B ∂μ
    rw [hstep k _ _ (henc hA) (WithTop.measurable_coe hB)]
    apply setLIntegral_congr_fun (hh hA)
    intro ω _
    simpa only [Measure.map_apply WithTop.measurable_coe hB] using
      congrArg (fun m : Measure (WithTop ℝ) => m B) (map_nextLaw_cemetery Q (Z k ω))

/-- Every realization has the canonical chain-and-clock law and the same path at all times. -/
theorem IsJumpProcess.canonical_source
    (hL : IsJumpProcess q x L μ) (hq : q = interpJumpMeasure d n)
    (Q : MinimalCemeteryProcess d n x) :
    ∃ w : Ω → (ℕ → WithTop ℝ) × (ℕ → ℝ),
      Measurable w ∧
      μ.map w =
        (canonicalCemeteryChainLaw Q.jumpKernel
          Q.jumpKernel_markov (x : WithTop ℝ)).prod iidUnitExponentialLaw ∧
      ∀ ω t, L t ω =
        cemeteryToEReal
          (minimalCemeteryPathValue (w ω).1
            (cemeteryRate d n) (w ω).2 (t : ℝ)) := by
  subst q
  obtain ⟨Z, E, hZ, hE, hzero, hstep, hclock, hindClock, hind, hpath⟩ := hL.exists_states
  let Y (ω : Ω) (k : ℕ) := (Z k ω : WithTop ℝ)
  let H (ω : Ω) (k : ℕ) := E k ω
  have hY : Measurable Y := Measurable.of_eval fun k => WithTop.measurable_coe.comp (hZ k)
  have hH : Measurable H := Measurable.of_eval hE
  refine ⟨fun ω => (Y ω, H ω), hY.prodMk hH, ?_, ?_⟩
  · have hind' : IndepFun Y H μ :=
      hind.comp (Measurable.of_eval fun k => WithTop.measurable_coe.comp (measurable_pi_apply k))
        measurable_id
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hH.aemeasurable).mp hind']
    rw [map_cemetery_states Q Z hZ hzero hstep]
    congr 1
    change μ.map (fun ω k => E k ω) = Measure.infinitePi (fun _ : ℕ => expMeasure 1)
    rw [hindClock.map_fun_eq_infinitePi_map hE]
    congr 1
    funext k
    exact hclock k
  · intro ω t
    have htime (k : ℕ) :
        cemeteryJumpTime (Y ω) (cemeteryRate d n) (H ω) k =
          jumpTime (interpJumpMeasure d n) Z E k ω := by
      unfold cemeteryJumpTime jumpTime
      simp only [Y, H, LogJumpApproximation.cemeteryRate_coe]
    have ht : ENNReal.ofReal (t : ℝ) = (t : ℝ≥0∞) := by simp
    change L t ω = cemeteryToEReal
      (minimalCemeteryPathValue (Y ω) (cemeteryRate d n) (H ω) (t : ℝ))
    rw [minimalCemeteryPathValue, ht]
    split_ifs with h
    · have hleft : jumpTime (interpJumpMeasure d n) Z E (Nat.find h) ω ≤ t := by
        cases hk : Nat.find h with
        | zero => simp [jumpTime]
        | succ k =>
            rw [← htime, ← not_lt]
            exact Nat.find_min h (show k < Nat.find h by omega)
      exact (hpath ω t).1 _ hleft (htime _ ▸ Nat.find_spec h)
    · apply (hpath ω t).2
      intro k
      cases k with
      | zero => simp [jumpTime]
      | succ k => exact le_of_not_gt (fun hk => h ⟨k, (htime (k + 1)).symm ▸ hk⟩)

private theorem cemeteryToEReal_toReal (z : WithTop ℝ) :
    (cemeteryToEReal z).toReal = z.recTopCoe 0 id := by
  cases z using WithTop.recTopCoe <;> rfl

private theorem cemeteryToEReal_ne_top {z : WithTop ℝ} (hz : z ≠ ⊤) :
    cemeteryToEReal z ≠ ⊤ := by
  cases z using WithTop.recTopCoe with
  | top => exact (hz rfl).elim
  | coe r => exact EReal.coe_ne_top r

/-- Under the generator hypotheses, all times avoid explosion almost surely, and the real
realization has the canonical local càdlàg law. -/
theorem IsJumpProcess.localLaw
    (hL : IsJumpProcess q x L μ) (hq : q = interpJumpMeasure d n)
    (hd : d.Valid)
    (h1 : scaledJumpRatioVagueConvergence d)
    (h2 : scaledTruncatedLogJumpMomentsConverge d) :
    (∀ᵐ ω ∂μ, ∀ t, L t ω ≠ ⊤) ∧
    ∃ Y : Ω → DLoc, Measurable Y ∧
      (∀ᵐ ω ∂μ, ∀ t, (Y ω).1 t = (L t ω).toReal) ∧
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) Y =
        localProcessLaw d hd h1 h2 n x := by
  classical
  let Q := minimalCemeteryProcess d hd n x
  obtain ⟨w, hw, hwlaw, hweval⟩ := hL.canonical_source hq Q
  have hwmp : MeasurePreserving w μ
      ((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
        iidUnitExponentialLaw) :=
    ⟨hw, hwlaw⟩
  have horizon (T : ℝ≥0) : ∃ G : Ω → D (T : ℝ) ℝ,
      μ.map G = (fixedHorizonProcessLaw d hd h1 h2 n x T : Measure _) ∧
      ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) (T : ℝ),
        L ⟨t.1, t.2.1⟩ ω ≠ ⊤ ∧ G ω t = (L ⟨t.1, t.2.1⟩ ω).toReal := by
    let C := Q.path T ∘ w
    have hC : Measurable C := (Q.measurable_path T).comp hw
    have hClaw : μ.map C = (Q.law T : Measure _) := by
      rw [← Measure.map_map (Q.measurable_path T) hw, hwlaw, Q.law_eq]
    have hCmp : MeasurePreserving C μ (Q.law T : Measure _) := ⟨hC, hClaw⟩
    obtain ⟨F, hF, hFlaw, hFeval⟩ := (realLogJumpPathLaws d hd h1 h2 n x).transport T
    refine ⟨F ∘ C, ?_, ?_⟩
    · rw [← Measure.map_map hF hC, hClaw]
      exact hFlaw.symm
    · have hnon := minimalCemeteryProcess_nonexplosive d hd h1 h2 n x T
      filter_upwards [hwmp.quasiMeasurePreserving.ae (Q.path_eval T),
        hCmp.quasiMeasurePreserving.ae hnon, hCmp.quasiMeasurePreserving.ae hFeval]
        with ω heval hnone hreal
      intro t
      have hLt : L ⟨t.1, t.2.1⟩ ω = cemeteryToEReal ((C ω).1 t) := by
        exact (hweval ω ⟨t.1, t.2.1⟩).trans
          (congrArg cemeteryToEReal (heval t).symm)
      exact ⟨hLt ▸ cemeteryToEReal_ne_top (hnone t),
        (hreal t).trans ((cemeteryToEReal_toReal _).symm.trans (congrArg EReal.toReal hLt).symm)⟩
  choose G hGlaw hGeval using horizon
  let T (k : ℕ) : ℝ≥0 := ⟨(k : ℝ) + 1, by positivity⟩
  have hall := ae_all_iff.mpr (fun k : ℕ => hGeval (T k))
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  have hgood : ∀ ω ∉ N, ∀ (k : ℕ) (t : Icc (0 : ℝ) (T k : ℝ)),
      L ⟨t.1, t.2.1⟩ ω ≠ ⊤ ∧ G (T k) ω t = (L ⟨t.1, t.2.1⟩ ω).toReal := by
    intro ω hω
    by_contra hn
    exact hω (hNsub hn)
  have htime (t : ℝ≥0) : (t : ℝ) ≤ (T ⌈(t : ℝ)⌉₊ : ℝ) :=
    (Nat.le_ceil _).trans (by
      change (⌈(t : ℝ)⌉₊ : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) + 1
      exact le_add_of_nonneg_right zero_le_one)
  have hcompat (ω : Ω) (hω : ω ∉ N) (k : ℕ) :
      BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
          (G (T (k + 1)) ω) = G (T k) ω := by
    apply BGW.Skorokhod.ext
    intro t
    let t' : Icc (0 : ℝ) (T (k + 1) : ℝ) :=
      ⟨t.1, t.2.1, t.2.2.trans (strictMono_succHorizon.monotone (Nat.le_succ k))⟩
    exact ((hgood ω hω (k + 1) t').2).trans (hgood ω hω k t).2.symm
  let P (ω : Ω) (hω : ω ∉ N) :
      CompatiblePaths (fun k : ℕ => (k : ℝ) + 1) strictMono_succHorizon :=
    ⟨fun k => G (T k) ω, hcompat ω hω⟩
  let zeroPath : DLoc := ⟨fun _ => 0, IsCadlag.const⟩
  let Y (ω : Ω) : DLoc := if hω : ω ∉ N then DLoc.glue (P ω hω) else zeroPath
  have hYeval (ω : Ω) (hω : ω ∉ N) (t : ℝ≥0) :
      (Y ω).1 t = (L t ω).toReal := by
    let k : ℕ := ⌈(t : ℝ)⌉₊
    let s : Icc (0 : ℝ) (T k : ℝ) := ⟨t, t.2, htime t⟩
    dsimp only [Y]
    rw [dite_eq_left hω]
    exact (DLoc.restrict_glue (P ω hω) k s).trans (hgood ω hω k s).2
  have hY : Measurable Y := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap Y (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t)
      inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    have heq : DLoc.eval t ∘ Y = Nᶜ.piecewise (fun ω => (L t ω).toReal) (fun _ => 0) := by
      funext ω
      by_cases hω : ω ∈ N
      · simp [DLoc.eval, Y, hω, zeroPath]
      · simpa [DLoc.eval, hω] using hYeval ω hω t
    rw [heq]
    exact ((measurable_ereal_toReal.comp (hL.measurable t)).piecewise hNmeas.compl
      measurable_const).comap_le
  have hae : ∀ᵐ ω ∂μ, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp hNnull
  refine ⟨?_, Y, hY, hae.mono hYeval, ?_⟩
  · filter_upwards [hae] with ω hω
    intro t
    exact (hgood ω hω ⌈(t : ℝ)⌉₊ ⟨t, t.2, htime t⟩).1
  · apply ProbabilityMeasure.toMeasure_injective
    apply DLoc.measure_ext_of_restrict
    intro k
    let S : ℝ≥0 := k
    change (μ.map Y).map (DLoc.restrict S) =
      (localProcessLaw d hd h1 h2 n x : Measure DLoc).map (DLoc.restrict S)
    have hEq : DLoc.restrict S ∘ Y =ᵐ[μ] G S := by
      filter_upwards [hae, hGeval S] with ω hω hGe
      apply BGW.Skorokhod.ext
      intro t
      exact (hYeval ω hω ⟨t.1, t.2.1⟩).trans (hGe t).2.symm
    rw [Measure.map_map (DLoc.measurable_restrict S) hY, Measure.map_congr hEq, hGlaw]
    exact congrArg ProbabilityMeasure.toMeasure (localProcessLaw_restrict d hd h1 h2 n x S).symm

end SelfSimilarMarkovChains
