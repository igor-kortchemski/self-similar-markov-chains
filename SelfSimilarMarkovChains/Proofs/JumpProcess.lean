/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Auxiliary
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Probability.JumpHold
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Order.Restriction
public import Mathlib.Probability.Kernel.IonescuTulcea.Maps

/-!
# Existence of pure jump processes
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function Preorder
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- Every scaled jump law is a finite measure. -/
theorem isFiniteMeasure_scaledJumpLaw (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (j : ℕ) :
    IsFiniteMeasure (scaledJumpLaw p a j) := by
  unfold scaledJumpLaw
  split
  · exact (p _).toMeasure.map _ |>.smul_finite ENNReal.ofReal_ne_top
  · infer_instance

/-- The interpolated jump rates depend measurably on the current state. -/
theorem measurable_jumpRates (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n : ℕ+) :
    Measurable (jumpRates p a n) := by
  apply Measure.measurable_measure.2
  intro s hs
  simp only [jumpRates, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hmf : Measurable (fun x : ℝ => (n : ℝ) * Real.exp x) :=
    measurable_const.mul Real.measurable_exp
  have hmn : Measurable (fun x : ℝ => ⌊(n : ℝ) * Real.exp x⌋₊) :=
    Nat.measurable_floor.comp hmf
  have hfract : Measurable (fun x => Int.fract ((n : ℝ) * Real.exp x)) :=
    measurable_fract.comp hmf
  have h₀ : Measurable (fun x : ℝ => (scaledJumpLaw p a ⌊(n : ℝ) * Real.exp x⌋₊) s) :=
    (measurable_of_countable (fun j : ℕ => (scaledJumpLaw p a j) s)).comp hmn
  have h₁ : Measurable (fun x : ℝ =>
      (scaledJumpLaw p a (⌊(n : ℝ) * Real.exp x⌋₊ + 1)) s) :=
    (measurable_of_countable (fun j : ℕ => (scaledJumpLaw p a j) s)).comp (hmn.add_const 1)
  exact ((measurable_const.sub hfract).ennreal_ofReal.mul h₀).add
    (hfract.ennreal_ofReal.mul h₁)

/-- Every interpolated jump-rate measure is finite. -/
theorem isFiniteMeasure_jumpRates (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n : ℕ+) (x : ℝ) :
    IsFiniteMeasure (jumpRates p a n x) := by
  let _ (j : ℕ) : IsFiniteMeasure (scaledJumpLaw p a j) :=
    isFiniteMeasure_scaledJumpLaw p a j
  unfold jumpRates
  let _ : IsFiniteMeasure (ENNReal.ofReal (1 - Int.fract (n * Real.exp x)) •
      scaledJumpLaw p a ⌊n * Real.exp x⌋₊) :=
    (scaledJumpLaw p a _).smul_finite ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure (ENNReal.ofReal (Int.fract (n * Real.exp x)) •
      scaledJumpLaw p a (⌊n * Real.exp x⌋₊ + 1)) :=
    (scaledJumpLaw p a _).smul_finite ENNReal.ofReal_ne_top
  infer_instance

private theorem measurable_smul_measure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {w : α → ℝ≥0∞} {μ : α → Measure β}
    (hw : Measurable w) (hμ : Measurable μ) : Measurable (fun x => w x • μ x) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hμ)

private theorem isSFiniteKernel_of_finite (q : ℝ → Measure ℝ) (hq : Measurable q)
    [∀ x, IsFiniteMeasure (q x)] : IsSFiniteKernel (⟨q, hq⟩ : Kernel ℝ ℝ) := by
  let κ : Kernel ℝ ℝ := ⟨q, hq⟩
  let band (n : ℕ) : Set ℝ := {x | ⌊(q x univ).toReal⌋₊ = n}
  have hrate : Measurable (fun x => q x univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp hq
  have hband (n : ℕ) : MeasurableSet (band n) := by
    change MeasurableSet ((fun x => ⌊(q x univ).toReal⌋₊) ⁻¹' {n})
    exact (Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp hrate))
      (measurableSet_singleton n)
  classical
  let κn (n : ℕ) : Kernel ℝ ℝ := Kernel.piecewise (hband n) κ 0
  have hfin (n : ℕ) : IsFiniteKernel (κn n) := by
    refine ⟨⟨n + 1, by simp, fun x => ?_⟩⟩
    rw [Kernel.piecewise_apply']
    by_cases hx : x ∈ band n
    · rw [ite_eq_left hx]
      apply (ENNReal.toReal_le_toReal (measure_ne_top (q x) univ) (by simp)).mp
      exact hx ▸ (Nat.lt_floor_add_one (q x univ).toReal).le
    · simp [hx]
  refine ⟨⟨κn, hfin, ?_⟩⟩
  ext x s hs
  rw [Kernel.sum_apply' _ _ hs]
  change q x s = ∑' n, (κn n x) s
  simp only [κn, Kernel.piecewise_apply']
  change q x s = ∑' n, if x ∈ band n then q x s else 0
  simp [band]

private theorem measurable_translate (q : ℝ → Measure ℝ) (hq : Measurable q)
    [∀ x, IsFiniteMeasure (q x)] : Measurable (fun x : ℝ => (q x).map (x + ·)) := by
  let κ : Kernel ℝ ℝ := ⟨q, hq⟩
  let _ : IsSFiniteKernel κ := isSFiniteKernel_of_finite q hq
  apply Measure.measurable_measure.mpr
  intro s hs
  have heq : (fun x : ℝ => (q x).map (x + ·) s) =
      fun x => ∫⁻ y, s.indicator (fun _ => 1) (x + y) ∂κ x := by
    funext x
    rw [Measure.map_apply (by fun_prop : Measurable (fun y : ℝ => x + y)) hs]
    have hpre : MeasurableSet ((fun y => x + y) ⁻¹' s) :=
      (by fun_prop : Measurable (fun y : ℝ => x + y)) hs
    have hind : (fun y => s.indicator (fun _ => (1 : ℝ≥0∞)) (x + y)) =
        ((fun y => x + y) ⁻¹' s).indicator (fun _ => 1) := by
      funext y
      simp only [Set.indicator, Set.mem_preimage]
      rfl
    rw [hind, ← setLIntegral_one, ← lintegral_indicator hpre]
    rfl
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right
    ((Measurable.indicator measurable_const hs).comp (by fun_prop))

private theorem measurable_nextLaw (q : ℝ → Measure ℝ) (hq : Measurable q)
    [∀ x, IsFiniteMeasure (q x)] : Measurable (nextLaw q) := by
  classical
  have hrate : Measurable (fun x => q x univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp hq
  unfold nextLaw
  exact Measurable.ite (hrate (measurableSet_singleton 0)) Measure.measurable_dirac
    (measurable_smul_measure hrate.inv (measurable_translate q hq))

private noncomputable def nextKernel (q : ℝ → Measure ℝ) (hq : Measurable q)
    [∀ x, IsFiniteMeasure (q x)] : Kernel ℝ ℝ := ⟨nextLaw q, measurable_nextLaw q hq⟩

private theorem isMarkovKernel_nextKernel (q : ℝ → Measure ℝ) (hq : Measurable q)
    [∀ x, IsFiniteMeasure (q x)] : IsMarkovKernel (nextKernel q hq) := by
  constructor
  intro x
  constructor
  change nextLaw q x univ = 1
  classical
  unfold nextLaw
  by_cases hx : q x univ = 0
  · simp [hx]
  · rw [ite_eq_right hx, Measure.smul_apply,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp only [Set.preimage_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hx (measure_ne_top (q x) univ)

private noncomputable def lastStateKernel (κ : Kernel ℝ ℝ) (n : ℕ) :
    Kernel (Finset.Iic n → ℝ) ℝ :=
  κ.comap (fun u => u ⟨n, by simp⟩) (measurable_pi_apply _)

private noncomputable def realChainLaw (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ) (x : ℝ) :
    Measure (ℕ → ℝ) := by
  letI := hκ
  letI (n : ℕ) : IsMarkovKernel (lastStateKernel κ n) := by
    unfold lastStateKernel
    infer_instance
  exact Kernel.trajMeasure (Measure.dirac x) (lastStateKernel κ)

private theorem isProbabilityMeasure_realChainLaw (κ : Kernel ℝ ℝ)
    (hκ : IsMarkovKernel κ) (x : ℝ) : IsProbabilityMeasure (realChainLaw κ hκ x) := by
  let _ := hκ
  let _ (n : ℕ) : IsMarkovKernel (lastStateKernel κ n) := by
    unfold lastStateKernel
    infer_instance
  unfold realChainLaw
  infer_instance

private def historyIndexEquiv (k : ℕ) : Set.Iic k ≃ Finset.Iic k :=
  Equiv.subtypeEquivRight fun i => by simp

private def historyEquiv (k : ℕ) : (Set.Iic k → ℝ) ≃ᵐ (Finset.Iic k → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Finset.Iic k => ℝ) (historyIndexEquiv k)

private def infiniteHistory (k : ℕ) (z : ℕ → ℝ) : Set.Iic k → ℝ := fun i => z i

private lemma historyEquiv_infiniteHistory (k : ℕ) (z : ℕ → ℝ) :
    historyEquiv k (infiniteHistory k z) = frestrictLe k z := by
  funext i
  rfl

private lemma preimage_infiniteHistory (k : ℕ) (A : Set (Set.Iic k → ℝ)) (z : ℕ → ℝ) :
    infiniteHistory k z ∈ A ↔ frestrictLe k z ∈ (historyEquiv k).symm ⁻¹' A := by
  rw [← historyEquiv_infiniteHistory]
  simp

private theorem realChain_step (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ) (x : ℝ)
    (k : ℕ) (A : Set (Set.Iic k → ℝ)) (B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let Q := realChainLaw κ hκ x
    Q ({z | infiniteHistory k z ∈ A} ∩ {z | z (k + 1) ∈ B}) =
      ∫⁻ z in {z | infiniteHistory k z ∈ A}, κ (z k) B ∂Q := by
  dsimp only
  let _ := hκ
  let _ (n : ℕ) : IsMarkovKernel (lastStateKernel κ n) := by
    unfold lastStateKernel
    infer_instance
  let Q := realChainLaw κ hκ x
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_realChainLaw κ hκ x
  let A' := (historyEquiv k).symm ⁻¹' A
  have hA' : MeasurableSet A' := (historyEquiv k).symm.measurable hA
  let pair (z : ℕ → ℝ) := (frestrictLe k z, z (k + 1))
  have hpair : Measurable pair := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  have hpre : {z | infiniteHistory k z ∈ A} = frestrictLe k ⁻¹' A' := by
    ext z
    exact preimage_infiniteHistory k A z
  have htraj : Q.map pair = Q.map (frestrictLe k) ⊗ₘ lastStateKernel κ k := by
    dsimp only [Q, pair]
    unfold realChainLaw
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hleft : Q ({z | infiniteHistory k z ∈ A} ∩ {z | z (k + 1) ∈ B}) =
      Q.map pair (A' ×ˢ B) := by
    rw [Measure.map_apply hpair (hA'.prod hB)]
    apply congrArg Q
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, pair]
    rw [preimage_infiniteHistory]
  rw [hleft, htraj, Measure.compProd_apply_prod hA' hB]
  exact setLIntegral_map hA' (Kernel.measurable_coe (lastStateKernel κ k) hB)
    (measurable_frestrictLe k)

private noncomputable def minimalJumpPath (q : ℝ → Measure ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ) × (ℕ → ℝ)) : EReal := by
  classical
  exact if h : ∃ k, (t : ℝ≥0∞) < jumpTime q (fun k z => z.1 k) (fun k z => z.2 k)
      (k + 1) ω then (ω.1 (Nat.find h) : ℝ) else ⊤

private theorem measurable_jumpTime (q : ℝ → Measure ℝ) (hq : Measurable q) (k : ℕ) :
    Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) =>
      jumpTime q (fun k z => z.1 k) (fun k z => z.2 k) k ω) := by
  unfold jumpTime
  apply Finset.measurable_fun_sum
  intro i hi
  have hstate : Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hclock : Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hclock.ennreal_ofReal.div
    ((Measure.measurable_coe MeasurableSet.univ).comp hq |>.comp hstate)

private theorem measurable_minimalJumpPath (q : ℝ → Measure ℝ) (hq : Measurable q)
    (t : ℝ≥0) : Measurable (minimalJumpPath q t) := by
  classical
  have h (k : ℕ) : MeasurableSet {ω : (ℕ → ℝ) × (ℕ → ℝ) |
      (t : ℝ≥0∞) < jumpTime q (fun k z => z.1 k) (fun k z => z.2 k) (k + 1) ω} :=
    measurableSet_lt measurable_const (measurable_jumpTime q hq (k + 1))
  let S := {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∃ k,
    (t : ℝ≥0∞) < jumpTime q (fun k z => z.1 k) (fun k z => z.2 k) (k + 1) ω}
  have hS : MeasurableSet S := measurableSet_setOfPred.mpr
    (Measurable.exists fun k => measurableSet_setOfPred.mp (h k))
  have hm (k : ℕ) : Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hv : Measurable (fun ω : S => (ω.1.1 (Nat.find ω.2) : EReal)) :=
    measurable_coe_real_ereal.comp (Measurable.find (fun k => (hm k).comp measurable_subtype_coe)
      (fun k => measurable_subtype_coe (h k)) Subtype.property)
  exact hv.dite measurable_const hS

private noncomputable def realSourceLaw (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ)
    (x : ℝ) : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (realChainLaw κ hκ x).prod BGW.Probability.JumpHold.unitExponentialLaw

private theorem isProbabilityMeasure_realSourceLaw (κ : Kernel ℝ ℝ)
    (hκ : IsMarkovKernel κ) (x : ℝ) : IsProbabilityMeasure (realSourceLaw κ hκ x) := by
  let _ := isProbabilityMeasure_realChainLaw κ hκ x
  let _ := BGW.Probability.JumpHold.isProbabilityMeasure_unitExponentialLaw
  unfold realSourceLaw
  infer_instance

private theorem map_clock (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ) (x : ℝ) (k : ℕ) :
    (realSourceLaw κ hκ x).map (fun ω => ω.2 k) = expMeasure 1 := by
  let _ := isProbabilityMeasure_realChainLaw κ hκ x
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    fun _ => isProbabilityMeasure_expMeasure one_pos
  let _ := BGW.Probability.JumpHold.isProbabilityMeasure_unitExponentialLaw
  have he : Measurable (fun h : ℕ → ℝ => h k) := measurable_pi_apply k
  change ((realChainLaw κ hκ x).prod BGW.Probability.JumpHold.unitExponentialLaw).map
    ((fun h : ℕ → ℝ => h k) ∘ Prod.snd) = expMeasure 1
  rw [← Measure.map_map he measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  unfold BGW.Probability.JumpHold.unitExponentialLaw
  exact @Measure.infinitePi_map_eval ℕ (fun _ => ℝ) _ (fun _ => expMeasure (1 : ℝ))
    (fun _ => isProbabilityMeasure_expMeasure one_pos) k

private theorem map_clockSequence (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ) (x : ℝ) :
    (realSourceLaw κ hκ x).map (fun ω k => ω.2 k) =
      BGW.Probability.JumpHold.unitExponentialLaw := by
  let _ := isProbabilityMeasure_realChainLaw κ hκ x
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    fun _ => isProbabilityMeasure_expMeasure one_pos
  let _ := BGW.Probability.JumpHold.isProbabilityMeasure_unitExponentialLaw
  have he : Measurable (fun h : ℕ → ℝ => h) := measurable_id
  change ((realChainLaw κ hκ x).prod BGW.Probability.JumpHold.unitExponentialLaw).map
    ((fun h : ℕ → ℝ => h) ∘ Prod.snd) = BGW.Probability.JumpHold.unitExponentialLaw
  rw [← Measure.map_map he measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  simp

private theorem iIndepFun_clocks (κ : Kernel ℝ ℝ) (hκ : IsMarkovKernel κ) (x : ℝ) :
    iIndepFun (fun k ω => ω.2 k) (realSourceLaw κ hκ x) := by
  let _ : IsProbabilityMeasure (realSourceLaw κ hκ x) := isProbabilityMeasure_realSourceLaw κ hκ x
  have hm (k : ℕ) : Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm, map_clockSequence]
  unfold BGW.Probability.JumpHold.unitExponentialLaw
  congr 1
  funext k
  exact (map_clock κ hκ x k).symm

private theorem monotone_jumpTime (q : ℝ → Measure ℝ) (Z E : ℕ →
    ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    Monotone (fun k => jumpTime q Z E k ω) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [jumpTime, jumpTime, Finset.sum_range_succ]
  exact le_self_add

private theorem minimalJumpPath_eq (q : ℝ → Measure ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ)
    (hk₀ : jumpTime q (fun k z => z.1 k) (fun k z => z.2 k) k ω ≤ t)
    (hk₁ : (t : ℝ≥0∞) < jumpTime q (fun k z => z.1 k) (fun k z => z.2 k)
      (k + 1) ω) :
    minimalJumpPath q t ω = (ω.1 k : ℝ) := by
  classical
  let J (k : ℕ) := jumpTime q (fun k z => z.1 k) (fun k z => z.2 k) k ω
  have h' : ∃ k, (t : ℝ≥0∞) < jumpTime q (fun k z => z.1 k) (fun k z => z.2 k)
      (k + 1) ω := ⟨k, hk₁⟩
  have h : ∃ k, (t : ℝ≥0∞) < J (k + 1) := h' 
  have hfind := Nat.find_spec h
  have hkj : k = Nat.find h := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.find_min h hlt) hk₁
    · have hle : J (Nat.find h + 1) ≤ J k :=
        monotone_jumpTime q _ _ ω (Nat.succ_le_of_lt hgt)
      exact (not_lt_of_ge (hle.trans hk₀)) hfind
  simp [minimalJumpPath, h', hkj]

private theorem minimalJumpPath_eq_top (q : ℝ → Measure ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ) × (ℕ → ℝ))
    (h : ∀ k, jumpTime q (fun k z => z.1 k) (fun k z => z.2 k) k ω ≤ t) :
    minimalJumpPath q t ω = ⊤ := by
  classical
  have hn : ¬ ∃ k, (t : ℝ≥0∞) < jumpTime q (fun k z => z.1 k) (fun k z => z.2 k)
      (k + 1) ω := by
    rintro ⟨k, hk⟩
    exact (not_lt_of_ge (h (k + 1))) hk
  simp [minimalJumpPath, hn]

/-- A measurable family of finite jump-rate measures determines a pure jump process. -/
theorem exists_isJumpProcess_of_measurable (q : ℝ → Measure ℝ) (hq : Measurable q)
    (hqfin : ∀ x, IsFiniteMeasure (q x)) (x : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (L : ℝ≥0 → Ω → EReal), IsJumpProcess q x L μ := by
  let _ (y : ℝ) := hqfin y
  let κ := nextKernel q hq
  have hκ : IsMarkovKernel κ := isMarkovKernel_nextKernel q hq
  let Q := realChainLaw κ hκ x
  let M := BGW.Probability.JumpHold.unitExponentialLaw
  let μ := realSourceLaw κ hκ x
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_realChainLaw κ hκ x
  let _ : IsProbabilityMeasure M := BGW.Probability.JumpHold.isProbabilityMeasure_unitExponentialLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_realSourceLaw κ hκ x
  refine ⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, μ, inferInstance, minimalJumpPath q, ?_⟩
  constructor
  · exact measurable_minimalJumpPath q hq
  · have hmZ (k : ℕ) : Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    have hmE (k : ℕ) : Measurable (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have hmapped : ∀ᵐ y ∂Q.map (fun z : ℕ → ℝ => z 0), y = x := by
      let _ := hκ
      rw [show Q.map (fun z : ℕ → ℝ => z 0) = Measure.dirac x from
        ChainBasic.map_initialState κ x]
      simp
    have hstartQ : ∀ᵐ z ∂Q, z 0 = x :=
      (ae_map_iff (μ := Q) (f := fun z : ℕ → ℝ => z 0)
        (measurable_pi_apply 0).aemeasurable (measurableSet_singleton x)).mp hmapped
    have hstart : ∀ᵐ ω ∂μ, ω.1 0 = x :=
      (Measure.quasiMeasurePreserving_fst (ν := M)).ae hstartQ
    have hstep (k : ℕ) (A : Set (Iic k → ℝ)) (B : Set ℝ)
        (hA : MeasurableSet A) (hB : MeasurableSet B) :
        μ ({ω | (fun i : Iic k => ω.1 i) ∈ A} ∩ {ω | ω.1 (k + 1) ∈ B}) =
          ∫⁻ ω in {ω | (fun i : Iic k => ω.1 i) ∈ A}, nextLaw q (ω.1 k) B ∂μ := by
      let S : Set (ℕ → ℝ) := {z | infiniteHistory k z ∈ A}
      let R : Set (ℕ → ℝ) := S ∩ {z | z (k + 1) ∈ B}
      have hmH : Measurable (infiniteHistory k) :=
        Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
      have hS : MeasurableSet S := hmH hA
      have hR : MeasurableSet R := hS.inter ((measurable_pi_apply (k + 1)) hB)
      have hF : Measurable (fun z : ℕ → ℝ => κ (z k) B) :=
        (Kernel.measurable_coe κ hB).comp (measurable_pi_apply k)
      have hfst : μ.map Prod.fst = Q := by
        change ((Q.prod M).map Prod.fst) = Q
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have hchain := realChain_step κ hκ x k A B hA hB
      change Q R = ∫⁻ z in S, κ (z k) B ∂Q at hchain
      calc
        μ ({ω | (fun i : Iic k => ω.1 i) ∈ A} ∩ {ω | ω.1 (k + 1) ∈ B}) =
            μ (Prod.fst ⁻¹' R) := by rfl
        _ = Q R := by rw [← Measure.map_apply measurable_fst hR, hfst]
        _ = ∫⁻ z in S, κ (z k) B ∂Q := hchain
        _ = ∫⁻ z in S, nextLaw q (z k) B ∂Q := by rfl
        _ = ∫⁻ ω in Prod.fst ⁻¹' S, nextLaw q (ω.1 k) B ∂μ := by
          rw [← hfst]
          exact setLIntegral_map hS hF measurable_fst
    have hclocks : iIndepFun (fun k ω => ω.2 k) μ := iIndepFun_clocks κ hκ x
    have hindep : IndepFun (fun ω k => ω.1 k) (fun ω k => ω.2 k) μ := by
      change IndepFun (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.1)
        (fun ω : (ℕ → ℝ) × (ℕ → ℝ) => ω.2) (Q.prod M)
      exact indepFun_prod measurable_id measurable_id
    refine ⟨fun k ω => ω.1 k, fun k ω => ω.2 k, hmZ, hmE, hstart, hstep, ?_, hclocks,
      hindep, ?_⟩
    · exact map_clock κ hκ x
    · intro ω t
      exact ⟨fun k hk₀ hk₁ => minimalJumpPath_eq q t ω k hk₀ hk₁,
        minimalJumpPath_eq_top q t ω⟩

/-- The interpolated jump-rate measures determine a pure jump process. -/
theorem exists_isJumpProcess (p : ℕ+ → PMF ℕ+) (a : ℕ → ℝ) (n : ℕ+) (x : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (L : ℝ≥0 → Ω → EReal), IsJumpProcess (jumpRates p a n) x L μ := by
  apply exists_isJumpProcess_of_measurable (jumpRates p a n) (measurable_jumpRates p a n)
    (fun y => isFiniteMeasure_jumpRates p a n y) x

end SelfSimilarMarkovChains
