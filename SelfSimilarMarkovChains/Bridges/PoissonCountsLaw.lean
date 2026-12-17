/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.PoissonCountsCore
public import BGW.Probability.TimeChange.LampertiAssembly

/-!
# Laws of exponential counts

The restart and finite-cylinder calculations are adapted from the library `random-trees-lean`.
-/


open MeasureTheory ProbabilityTheory Set Function Filter
open BGW.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace SelfSimilarMarkovChains

private noncomputable def iidExp : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

local instance : IsProbabilityMeasure iidExp :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => expMeasure 1))

private theorem iidExp_isProbabilityMeasure : IsProbabilityMeasure iidExp := inferInstance

private theorem iidExp_map_eval (i : ℕ) :
    iidExp.map (fun z => z i) = expMeasure 1 :=
  Measure.infinitePi_map_eval _ i

private theorem iidExp_indep :
    iIndepFun (fun (i : ℕ) (z : ℕ → ℝ) => z i) iidExp :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (by fun_prop)

private theorem iidExp_ae_pos : ∀ᵐ z ∂iidExp, ∀ i, 0 < z i :=
  ae_forall_pos_of_exponential iidExp (fun i z => z i) (fun _ => 1)
    measurable_pi_apply iidExp_map_eval

private theorem measurable_prefix (m : ℕ) : Measurable (RealWalk.prefixVec m) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem prefix_indep_shift (m : ℕ) :
    IndepFun (RealWalk.prefixVec m) (RealWalk.shift m) iidExp := by
  have hdisj : Disjoint (Iio m) (Ici m) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge (mem_Ici.mp h₂)) (mem_Iio.mp h₁)
  have h := iidExp_indep.indepFun_set _ _ hdisj measurable_pi_apply
  exact h.comp
    (Measurable.of_eval fun i : Fin m => measurable_pi_apply ⟨i, i.isLt⟩)
    (Measurable.of_eval fun i : ℕ => measurable_pi_apply ⟨m + i, Nat.le_add_right m i⟩)

private theorem iidExp_shift_map (m : ℕ) :
    iidExp.map (RealWalk.shift m) = iidExp :=
  Measure.map_infinitePi_infinitePi_of_inj (f := (m + ·)) (add_right_injective m)

private theorem iidExp_head_tail :
    iidExp.map (fun z => (z 0, RealWalk.shift 1 z)) = (expMeasure 1).prod iidExp := by
  have h : IndepFun (fun z => z 0) (RealWalk.shift 1) iidExp :=
    (prefix_indep_shift 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id
  have hs : Measurable (RealWalk.shift 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  rw [h.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable hs.aemeasurable,
    iidExp_map_eval, iidExp_shift_map]

private theorem first_count_mass (q : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x)))
      ∂iidExp.map (fun z => RealWalk.partialSum z q)) = poissonMeasure a.toNNReal {q} := by
  classical
  let F (q : ℕ) (t : ℝ) :=
    ∫⁻ z, (Iic t).indicator (fun s => ENNReal.ofReal (Real.exp (-(t - s))))
      (RealWalk.partialSum z q) ∂iidExp
  have hF (q : ℕ) (t : ℝ) :
      (∫⁻ x in Iic t, ENNReal.ofReal (Real.exp (-(t - x)))
        ∂iidExp.map (fun z => RealWalk.partialSum z q)) = F q t := by
    rw [← lintegral_indicator measurableSet_Iic,
      lintegral_map (Measurable.indicator (by fun_prop) measurableSet_Iic)
        (RealWalk.measurable_partialSum _)]
  rw [hF]
  have hnonneg (q : ℕ) : ∀ᵐ z ∂iidExp, 0 ≤ RealWalk.partialSum z q := by
    filter_upwards [iidExp_ae_pos] with z hz
    exact Finset.sum_nonneg fun i _ => (hz i).le
  have hzero (q : ℕ) {t : ℝ} (ht : t < 0) : F q t = 0 := by
    have hfun : (fun z : ℕ → ℝ =>
        (Iic t).indicator (fun s => ENNReal.ofReal (Real.exp (-(t - s))))
          (RealWalk.partialSum z q)) =ᵐ[iidExp] (fun _ => 0) := by
      filter_upwards [hnonneg q] with z hz
      exact indicator_of_notMem (s := Iic t) (not_le.mpr (ht.trans_le hz)) _
    exact (lintegral_congr_ae hfun).trans (by simp)
  induction q generalizing a with
  | zero =>
      simp [F, RealWalk.partialSum, ha, poissonMeasure_singleton]
  | succ q ih =>
      have hm (z : ℕ → ℝ) : RealWalk.partialSum z (q + 1) =
          z 0 + RealWalk.partialSum (RealWalk.shift 1 z) q := by
        rw [Nat.add_comm q 1, RealWalk.partialSum_add]
        simp [RealWalk.partialSum, RealWalk.blockSum_eq_partialSum_shift]
      let f (p : ℝ × (ℕ → ℝ)) :=
        (Iic a).indicator (fun s => ENNReal.ofReal (Real.exp (-(a - s))))
          (p.1 + RealWalk.partialSum p.2 q)
      have hf : Measurable f := by
        exact ((show Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(a - s)))) by
          fun_prop).indicator measurableSet_Iic).comp
          (measurable_fst.add ((RealWalk.measurable_partialSum _).comp measurable_snd))
      have hp : Measurable (fun z => (z 0, RealWalk.shift 1 z)) :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
      have hdecomp : F (q + 1) a = ∫⁻ x, F q (a - x) ∂expMeasure 1 := by
        simp only [F, hm]
        change ∫⁻ z, f (z 0, RealWalk.shift 1 z) ∂iidExp = _
        rw [← lintegral_map hf hp, iidExp_head_tail, lintegral_prod f hf.aemeasurable]
        apply lintegral_congr
        intro x
        apply lintegral_congr
        intro z
        change (Iic a).indicator _ (x + RealWalk.partialSum z q) =
          (Iic (a - x)).indicator _ (RealWalk.partialSum z q)
        simp only [Set.indicator, mem_Iic]
        have hc : x + RealWalk.partialSum z q ≤ a ↔
            RealWalk.partialSum z q ≤ a - x := by
          constructor <;> intro h <;> linarith
        have he : a - (x + RealWalk.partialSum z q) = (a - x) - RealWalk.partialSum z q := by
          ring
        simp only [hc, he]
      rw [hdecomp]
      have hmeas : Measurable (fun x => F q (a - x)) := by
        let h (p : ℝ × (ℕ → ℝ)) :=
          (if RealWalk.partialSum p.2 q ≤ a - p.1 then
            ENNReal.ofReal (Real.exp (-((a - p.1) - RealWalk.partialSum p.2 q))) else 0)
        have hmeas : Measurable h :=
          Measurable.ite
            (measurableSet_le ((RealWalk.measurable_partialSum _).comp measurable_snd)
              (measurable_const.sub measurable_fst))
            (Real.measurable_exp.comp (((measurable_const.sub measurable_fst).sub
              ((RealWalk.measurable_partialSum _).comp measurable_snd)).neg)).ennreal_ofReal
            measurable_const
        exact hmeas.lintegral_prod_right'
      change (∫⁻ x, F q (a - x) ∂volume.withDensity (exponentialPDF 1)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF 1) hmeas]
      have heq : (fun x : ℝ => exponentialPDF 1 x * F q (a - x)) =
          (Icc 0 a).indicator (fun x =>
            ENNReal.ofReal (Real.exp (-a) / q.factorial * (a - x) ^ q)) := by
        funext x
        by_cases hx : 0 ≤ x
        · by_cases hxa : x ≤ a
          · have hax : 0 ≤ a - x := sub_nonneg.mpr hxa
            rw [ih hax, indicator_of_mem (show x ∈ Icc 0 a from ⟨hx, hxa⟩),
              exponentialPDF_of_nonneg hx,
              poissonMeasure_singleton, Real.coe_toNNReal _ hax, one_mul, one_mul,
              ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1
            rw [show Real.exp (-x) * (Real.exp (-(a - x)) * (a - x) ^ q / q.factorial) =
                (Real.exp (-x) * Real.exp (-(a - x))) / q.factorial * (a - x) ^ q by ring,
              ← Real.exp_add]
            ring_nf
          · rw [hzero q (sub_neg.mpr (lt_of_not_ge hxa)), mul_zero,
              indicator_of_notMem (fun h => hxa h.2)]
        · rw [exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul,
            indicator_of_notMem (fun h => hx h.1)]
      rw [show (exponentialPDF 1 * fun x => F q (a - x)) =
          (fun x => exponentialPDF 1 x * F q (a - x)) from rfl, heq,
        lintegral_indicator measurableSet_Icc]
      have hc : Continuous (fun x : ℝ => Real.exp (-a) / q.factorial * (a - x) ^ q) :=
        by fun_prop
      have hI : IntegrableOn (fun x : ℝ => Real.exp (-a) / q.factorial * (a - x) ^ q)
          (Icc 0 a) := hc.integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hI]
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
          intervalIntegral.integral_const_mul,
          show (∫ x in (0 : ℝ)..a, (a - x) ^ q) =
              a ^ (q + 1) / ((q : ℝ) + 1) by
            rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ q) a,
              sub_self, sub_zero, integral_pow, zero_pow (by omega), sub_zero],
          poissonMeasure_singleton, Real.coe_toNNReal _ ha, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_succ]
        congr 1
        field_simp
      · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := a))]
          with x hx
        exact
          mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) _)

private theorem iidExp_split (q : ℕ) :
    iidExp.map (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) =
      (iidExp.map (fun z => RealWalk.partialSum z q)).prod iidExp := by
  let S (p : Fin q → ℝ) := ∑ i, p i
  have hS : Measurable S := by fun_prop
  have hEq (z : ℕ → ℝ) : (S ∘ RealWalk.prefixVec q) z = RealWalk.partialSum z q :=
    Fin.sum_univ_eq_sum_range (fun i => z i) q
  have h := (prefix_indep_shift q).comp hS measurable_id
  have hind : IndepFun (fun z => RealWalk.partialSum z q) (RealWalk.shift q) iidExp := by
    rw [← funext hEq]
    exact h
  have hs : Measurable (RealWalk.shift q) :=
    Measurable.of_eval fun i => measurable_pi_apply (q + i)
  rw [hind.map_prod_eq_prod_map_map (RealWalk.measurable_partialSum _).aemeasurable
    hs.aemeasurable, iidExp_shift_map]

private def prepend (y : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  Nat.casesOn i y z

private theorem measurable_prepend :
    Measurable (fun z : ℝ × (ℕ → ℝ) => prepend z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

private def restart (q : ℕ) (a : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  prepend (RealWalk.partialSum z (q + 1) - a) (RealWalk.shift (q + 1) z)

private theorem measurable_restart (q : ℕ) (a : ℝ) : Measurable (restart q a) :=
  measurable_prepend.comp (((RealWalk.measurable_partialSum _).sub_const a).prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (q + 1 + i)))

private theorem prepend_map :
    ((expMeasure 1).prod iidExp).map (fun z => prepend z.1 z.2) = iidExp := by
  rw [← iidExp_head_tail, Measure.map_map measurable_prepend
    ((measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i)))]
  have h : (fun z : ℕ → ℝ => prepend (z 0) (RealWalk.shift 1 z)) = id := by
    funext z i
    cases i with
    | zero => rfl
    | succ i => simp [prepend, RealWalk.shift, Nat.add_comm]
  change iidExp.map (fun z => prepend (z 0) (RealWalk.shift 1 z)) = iidExp
  rw [h, Measure.map_id]

private theorem residual_event {d : ℝ} (hd : 0 ≤ d) (A : Set (ℕ → ℝ))
    (hA : MeasurableSet A) :
    iidExp {z | d < z 0 ∧ prepend (z 0 - d) (RealWalk.shift 1 z) ∈ A} =
      ENNReal.ofReal (Real.exp (-d)) * iidExp A := by
  let F (z : ℝ × (ℕ → ℝ)) := (z.1 - d, z.2)
  have hF : Measurable F := (measurable_fst.sub_const d).prodMk measurable_snd
  have hp : Measurable (fun z : ℕ → ℝ => (z 0, RealWalk.shift 1 z)) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
  let D := (fun z : ℝ × (ℕ → ℝ) => prepend z.1 z.2) ⁻¹' A
  have hD : MeasurableSet D := measurable_prepend hA
  have htail : MeasurableSet (Ioi d ×ˢ (univ : Set (ℕ → ℝ))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hpre : {z | d < z 0 ∧ prepend (z 0 - d) (RealWalk.shift 1 z) ∈ A} =
      (fun z => (z 0, RealWalk.shift 1 z)) ⁻¹' (F ⁻¹' D ∩ (Ioi d ×ˢ univ)) := by
    ext z
    simp [F, D, and_comm]
  rw [hpre, ← Measure.map_apply hp ((hF hD).inter htail), iidExp_head_tail,
    ← Measure.restrict_apply (hF hD), ← Measure.map_apply hF hD,
    ← Measure.prod_restrict, Measure.restrict_univ]
  have hmap : F = Prod.map (fun y : ℝ => y - d) id := rfl
  have hres := Measure.map_prod_map ((expMeasure 1).restrict (Ioi d)) iidExp
    (measurable_sub_const d) measurable_id
  rw [Measure.map_id, exponential_residual_law one_pos hd, one_mul,
    Measure.prod_smul_left] at hres
  rw [hmap, ← hres, Measure.smul_apply]
  rw [← Measure.map_apply measurable_prepend hA, prepend_map, smul_eq_mul]

private theorem restart_event (q : ℕ) {a : ℝ} (ha : 0 ≤ a) (A : Set (ℕ → ℝ))
    (hA : MeasurableSet A) :
    iidExp {z | RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
      restart q a z ∈ A} = poissonMeasure a.toNNReal {q} * iidExp A := by
  let D : Set (ℝ × (ℕ → ℝ)) := {p | p.1 ≤ a ∧
    a - p.1 < p.2 0 ∧ prepend (p.2 0 - (a - p.1)) (RealWalk.shift 1 p.2) ∈ A}
  have hshift : Measurable (RealWalk.shift 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  have hm : Measurable (fun z : ℝ × (ℕ → ℝ) => prepend (z.2 0 - (a - z.1))
      (RealWalk.shift 1 z.2)) :=
    measurable_prepend.comp ((((measurable_pi_apply 0).comp measurable_snd).sub
      (measurable_const.sub measurable_fst)).prodMk
      (hshift.comp measurable_snd))
  have h₁ : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 ≤ a} :=
    measurableSet_le measurable_fst measurable_const
  have h₂ : MeasurableSet {p : ℝ × (ℕ → ℝ) | a - p.1 < p.2 0} :=
    measurableSet_lt (measurable_const.sub measurable_fst)
      ((measurable_pi_apply 0).comp measurable_snd)
  have hD : MeasurableSet D := h₁.inter (h₂.inter (hm hA))
  have hpre : {z | RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
      restart q a z ∈ A} = (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) ⁻¹' D := by
    ext z
    change (RealWalk.partialSum z q ≤ a ∧ a < RealWalk.partialSum z (q + 1) ∧
        prepend (RealWalk.partialSum z (q + 1) - a) (RealWalk.shift (q + 1) z) ∈ A) ↔
      (RealWalk.partialSum z q ≤ a ∧ a - RealWalk.partialSum z q < z q ∧
        prepend (z q - (a - RealWalk.partialSum z q)) (RealWalk.shift 1 (RealWalk.shift q z)) ∈ A)
    have ht : a < RealWalk.partialSum z q + z q ↔ a - RealWalk.partialSum z q < z q := by
      constructor <;> intro h <;> linarith
    have hshift' : RealWalk.shift (q + 1) z = RealWalk.shift 1 (RealWalk.shift q z) := by
      funext i
      simp [RealWalk.shift, Nat.add_assoc]
    rw [show RealWalk.partialSum z (q + 1) = RealWalk.partialSum z q + z q from
      Finset.sum_range_succ _ _, ht, hshift',
      show RealWalk.partialSum z q + z q - a = z q - (a - RealWalk.partialSum z q) by ring]
  have hPair : Measurable (fun z => (RealWalk.partialSum z q, RealWalk.shift q z)) :=
    (RealWalk.measurable_partialSum _).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (q + i))
  rw [hpre, ← Measure.map_apply hPair hD, iidExp_split, Measure.prod_apply hD]
  let μ := iidExp.map fun z => RealWalk.partialSum z q
  calc
    _ = ∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x))) * iidExp A ∂μ := by
      rw [← lintegral_indicator measurableSet_Iic]
      apply lintegral_congr
      intro x
      by_cases hx : x ≤ a
      · rw [indicator_of_mem (show x ∈ Iic a from hx)]
        change iidExp {z | x ≤ a ∧ a - x < z 0 ∧
          prepend (z 0 - (a - x)) (RealWalk.shift 1 z) ∈ A} = _
        simp only [hx, true_and]
        exact residual_event (sub_nonneg.mpr hx) A hA
      · rw [indicator_of_notMem (show x ∉ Iic a from hx)]
        simp [D, hx]
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop), first_count_mass q ha]

private theorem restart_partialSum (q : ℕ) (a : ℝ) (z : ℕ → ℝ) (m : ℕ) :
    RealWalk.partialSum (restart q a z) (m + 1) = RealWalk.partialSum z (q + (m + 1)) - a := by
  induction m with
  | zero => simp [RealWalk.partialSum, restart, prepend]
  | succ m ih =>
      rw [show RealWalk.partialSum (restart q a z) (m + 1 + 1) =
        RealWalk.partialSum (restart q a z) (m + 1) + restart q a z (m + 1) from
        Finset.sum_range_succ _ _, ih,
        show q + (m + 1 + 1) = q + (m + 1) + 1 by omega,
        show RealWalk.partialSum z (q + (m + 1) + 1) =
          RealWalk.partialSum z (q + (m + 1)) + z (q + (m + 1)) from
          Finset.sum_range_succ _ _]
      simp only [restart, prepend, RealWalk.shift, Nat.add_assoc, Nat.add_comm 1 m]
      ring

private def arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) : Set (ℕ → ℝ) :=
  {j | ∀ i, j (q i) ≤ t i ∧ t i < j (q i + 1)}

private theorem measurableSet_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) :
    MeasurableSet (arrivalCylinder t q) := by
  have h : arrivalCylinder t q = ⋂ i, {j | j (q i) ≤ t i ∧ t i < j (q i + 1)} := by
    ext j
    simp [arrivalCylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (measurable_pi_apply (q i)) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply (q i + 1)))

private theorem arrivalCylinder_succ {k : ℕ} (t : Fin (k + 1) → ℝ) (q : Fin (k + 1) → ℕ)
    (ht : Monotone t) (hq : Monotone q) (z : ℕ → ℝ)
    (hl : RealWalk.partialSum z (q 0) ≤ t 0) :
    (∀ i : Fin k, RealWalk.partialSum z (q i.succ) ≤ t i.succ ∧
      t i.succ < RealWalk.partialSum z (q i.succ + 1)) ↔
      RealWalk.partialSum (restart (q 0) (t 0) z) ∈
        arrivalCylinder (fun i => t i.succ - t 0) (fun i => q i.succ - q 0) := by
  apply forall_congr'
  intro i
  have ht' : t 0 ≤ t i.succ := ht (Fin.zero_le _)
  have hq' : q 0 ≤ q i.succ := hq (Fin.zero_le _)
  change (_ ∧ _) ↔
    (RealWalk.partialSum (restart (q 0) (t 0) z) (q i.succ - q 0) ≤ t i.succ - t 0 ∧
      t i.succ - t 0 < RealWalk.partialSum (restart (q 0) (t 0) z) (q i.succ - q 0 + 1))
  have hr := restart_partialSum (q 0) (t 0) z (q i.succ - q 0)
  rw [show q 0 + (q i.succ - q 0 + 1) = q i.succ + 1 by omega] at hr
  rw [hr, sub_lt_sub_iff_right]
  apply and_congr_left'
  cases he : q i.succ - q 0 with
  | zero =>
      rw [show q i.succ = q 0 by omega]
      have hzero : RealWalk.partialSum (restart (q 0) (t 0) z) 0 = 0 := by
        simp [RealWalk.partialSum]
      rw [hzero]
      exact iff_of_true (hl.trans ht') (sub_nonneg.mpr ht')
  | succ j =>
      rw [restart_partialSum, show q 0 + (j + 1) = q i.succ by omega, sub_le_sub_iff_right]

private theorem exp_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ)
    (htpos : ∀ i, 0 ≤ t i) (ht : Monotone t) (hq : Monotone q) :
    iidExp ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q) =
      ∏ i : Fin k,
        poissonMeasure (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  induction k with
  | zero =>
      simp [arrivalCylinder]
  | succ k ih =>
      let t' (i : Fin k) := t i.succ - t 0
      let q' (i : Fin k) := q i.succ - q 0
      let A := (fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t' q'
      have hA : MeasurableSet A :=
        (Measurable.of_eval RealWalk.measurable_partialSum) (measurableSet_arrivalCylinder _ _)
      have hset : (fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t q =
          {z | RealWalk.partialSum z (q 0) ≤ t 0 ∧ t 0 < RealWalk.partialSum z (q 0 + 1) ∧
            restart (q 0) (t 0) z ∈ A} := by
        ext z
        simp only [mem_preimage, arrivalCylinder, mem_ofPred_eq, Fin.forall_fin_succ]
        constructor
        · rintro ⟨⟨hl, hu⟩, h⟩
          exact ⟨hl, hu, (arrivalCylinder_succ t q ht hq z hl).mp h⟩
        · rintro ⟨hl, hu, h⟩
          exact ⟨⟨hl, hu⟩, (arrivalCylinder_succ t q ht hq z hl).mpr h⟩
      rw [hset, restart_event (q 0) (htpos 0) A hA]
      have ht' : Monotone t' := fun _ _ hij =>
        sub_le_sub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _
      have hq' : Monotone q' := fun _ _ hij =>
        Nat.sub_le_sub_right (hq (Fin.succ_le_succ_iff.mpr hij)) _
      have htp' (i : Fin k) : 0 ≤ t' i := sub_nonneg.mpr (ht (Fin.zero_le _))
      change poissonMeasure (t 0).toNNReal {q 0} *
        iidExp ((fun z => RealWalk.partialSum z) ⁻¹' arrivalCylinder t' q') = _
      rw [ih t' q' htp' ht' hq', Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, Nat.succ_sub_one,
        ↓reduceDIte, sub_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i.val = 0
      · simp only [dite_eq_left hi, sub_zero, t', q']
        rw [show (⟨i.val, by omega⟩ : Fin (k + 1)) = 0 from Fin.ext hi, Nat.sub_zero]
      · simp only [dite_eq_right hi, t', q']
        have hidx : (⟨i.val - 1, by omega⟩ : Fin k).succ =
            (⟨i.val, by omega⟩ : Fin (k + 1)) := Fin.ext (by simp; omega)
        rw [hidx, sub_sub_sub_cancel_right]
        congr 2
        have hp : q 0 ≤ q (⟨i.val, by omega⟩ : Fin (k + 1)) := hq (Fin.zero_le _)
        have hs : q 0 ≤ q i.succ := hq (Fin.zero_le _)
        omega


private theorem ae_goodGaps_iidExp : ∀ᵐ z ∂iidExp, GoodGaps z := by
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro h
    have h' := h.tendsto_atTop_zero
    simp only [inv_one] at h'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  filter_upwards [iidExp_ae_pos, ae_tendsto_sum_atTop_of_iIndepFun_exponential iidExp
    (fun i z => z i) (fun _ => 1) measurable_pi_apply iidExp_indep iidExp_map_eval
    (fun _ => one_pos) hnot] with z hz hsum
  exact ⟨hz, hsum⟩

private theorem expCount_cylinder {l : ℕ} (t : Fin l → ℝ) (q : Fin l → ℕ)
    (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) (hq : Monotone q) :
    iidExp {z | ∀ i, expCount z (t i) = q i} =
      ∏ i : Fin l,
        poissonMeasure (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  classical
  refine (measure_congr ?_).trans (exp_arrivalCylinder t q ht0 ht hq)
  filter_upwards [ae_goodGaps_iidExp] with z hz
  apply propext
  change (∀ i, expCount z (t i) = q i) ↔
    ∀ i, RealWalk.partialSum z (q i) ≤ t i ∧ t i < RealWalk.partialSum z (q i + 1)
  apply forall_congr'
  intro i
  exact expCount_eq_iff hz (ht0 i) (q i)

private def previous {α : Type*} [Zero α] {l : ℕ}
    (s : Fin l → α) (i : Fin l) : α :=
  if h : i.val = 0 then 0 else s ⟨i.val - 1, by omega⟩

private theorem map_expCount_increments {l : ℕ} (t : Fin l → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) :
    iidExp.map (fun z i => expCount z (t i) - previous (fun j => expCount z (t j)) i) =
      Measure.pi (fun i => poissonMeasure (t i - previous t i).toNNReal) := by
  let I (z : ℕ → ℝ) (i : Fin l) := expCount z (t i) - previous (fun j => expCount z (t j)) i
  have hm : Measurable I := by
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
      ((measurable_expCount.comp (measurable_id.prodMk measurable_const)).prodMk
        (show Measurable (fun z => previous (fun j => expCount z (t j)) i) by
          by_cases hi : i.val = 0
          · simp only [previous, dite_eq_left hi]
            exact measurable_const
          · simp only [previous, dite_eq_right hi]
            exact measurable_expCount.comp (measurable_id.prodMk measurable_const)))
  change iidExp.map I = _
  apply Measure.ext_of_singleton
  intro y
  let y' (k : ℕ) := if hk : k < l then y ⟨k, hk⟩ else 0
  let q (i : Fin l) := ∑ k ∈ Finset.range (i.val + 1), y' k
  have hq : Monotone q := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
      (fun _ _ _ => zero_le)
  have hstep (i : Fin l) : q i = previous q i + y i := by
    change (∑ k ∈ Finset.range (i.val + 1), y' k) = previous q i + y i
    rw [Finset.sum_range_succ]
    dsimp only [y']
    rw [dite_eq_left i.isLt]
    by_cases hi : i.val = 0
    · simp [previous, hi]
      congr 1
      exact Fin.ext hi.symm
    · simp only [previous, dite_eq_right hi, q]
      rw [show i.val - 1 + 1 = i.val by omega]
  have hpre : I ⁻¹' {y} = {z | ∀ i, expCount z (t i) = q i} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro h
      have hx (k : ℕ) : ∀ hk : k < l, expCount z (t ⟨k, hk⟩) = q ⟨k, hk⟩ := by
        intro hk
        induction k using Nat.strong_induction_on with
        | h k ih =>
          let i : Fin l := ⟨k, hk⟩
          have hi := congrFun h i
          change expCount z (t i) - previous (fun j => expCount z (t j)) i = y i at hi
          have he : previous (fun j => expCount z (t j)) i = previous q i := by
            by_cases h₀ : k = 0
            · simp [previous, i, h₀]
            · simp only [previous, i, dite_eq_right h₀]
              exact ih (k - 1) (by omega) (by omega)
          have hle : previous (fun j => expCount z (t j)) i ≤ expCount z (t i) := by
            unfold previous
            split_ifs
            · simp
            · exact monotone_expCount z (ht (by exact Nat.sub_le _ _))
          change expCount z (t i) = q i
          rw [hstep, ← he]
          omega
      exact fun i => hx i.val i.isLt
    · intro h
      funext i
      have he : previous (fun j => expCount z (t j)) i = previous q i := by
        unfold previous
        split_ifs
        · rfl
        · exact h _
      change expCount z (t i) - previous (fun j => expCount z (t j)) i = y i
      rw [h, he, hstep]
      omega
  rw [Measure.map_apply hm (measurableSet_singleton _), hpre, Measure.pi_singleton,
    expCount_cylinder t q ht0 ht hq]
  apply Finset.prod_congr rfl
  intro i _
  change poissonMeasure (t i - previous t i).toNNReal {q i - previous q i} = _
  rw [hstep]
  simp

private theorem map_expCount_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    iidExp.map (fun z => (expCount z t : ℝ) - (expCount z s : ℝ)) =
      Po(ℝ, (t - s).toNNReal) := by
  let u : Fin 2 → ℝ := ![s, t]
  have hu₀ (i : Fin 2) : 0 ≤ u i := by fin_cases i <;> simp [u, hs, hs.trans hst]
  have hu : Monotone u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [u]
  let I (z : ℕ → ℝ) (i : Fin 2) := expCount z (u i) - previous (fun j => expCount z (u j)) i
  have hmap := map_expCount_increments u hu₀ hu
  change iidExp.map I = _ at hmap
  have hm (i : Fin 2) : Measurable (fun z => expCount z (u i)) :=
    measurable_expCount.comp (measurable_id.prodMk measurable_const)
  have hI : Measurable I := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · simpa [I, previous] using hm 0
    · exact (hm 1).sub (hm 0)
  have heval := congrArg (Measure.map (fun z : Fin 2 → ℕ => z 1)) hmap
  rw [Measure.map_map (measurable_pi_apply _) hI, (measurePreserving_eval _ 1).map_eq] at heval
  have hnat : iidExp.map (fun z => expCount z t - expCount z s) =
      poissonMeasure (t - s).toNNReal := by
    simpa [I, u, previous, Function.comp_def] using heval
  have hm' : Measurable (fun z => expCount z t - expCount z s) :=
    (measurable_expCount.comp (measurable_id.prodMk measurable_const)).sub
      (measurable_expCount.comp (measurable_id.prodMk measurable_const))
  rw [← hnat, Measure.map_map (by fun_prop) hm']
  congr 1
  funext z
  exact (Nat.cast_sub (monotone_expCount z hst)).symm

private theorem expCount_hasIndepIncrements :
    HasIndepIncrements (fun t z => (expCount z t : ℝ)) iidExp := by
  intro n t ht
  let u (i : Fin (n + 1)) := max 0 (t i)
  let I (z : ℕ → ℝ) (i : Fin (n + 1)) := expCount z (u i) -
    previous (fun j => expCount z (u j)) i
  have hmap := map_expCount_increments u (fun _ => le_max_left _ _)
    (fun _ _ hij => max_le_max_left _ (ht hij))
  change iidExp.map I = _ at hmap
  have hm (i : Fin (n + 1)) : Measurable (I · i) := by
    unfold I
    apply Measurable.sub (measurable_expCount.comp (measurable_id.prodMk measurable_const))
    by_cases hi : i.val = 0
    · simp only [previous, dite_eq_left hi]
      exact measurable_const
    · simp only [previous, dite_eq_right hi]
      exact measurable_expCount.comp (measurable_id.prodMk measurable_const)
  have hI := Measurable.of_eval hm
  have hlaw (i : Fin (n + 1)) :
      iidExp.map (I · i) = poissonMeasure (u i - previous u i).toNNReal :=
    calc
      _ = (iidExp.map I).map (fun z => z i) :=
        (Measure.map_map (measurable_pi_apply i) hI).symm
      _ = _ := by rw [hmap, (measurePreserving_eval _ i).map_eq]
  have hind : iIndepFun (fun i z => I z i) iidExp := by
    apply (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).mpr
    simpa only [hlaw] using hmap
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hh := (hind.precomp (Fin.succ_injective n)).comp (fun _ => (Nat.cast : ℕ → ℝ))
    (fun _ => hcast)
  have heq (i : Fin n) (z : ℕ → ℝ) :
      ((I z i.succ : ℕ) : ℝ) = (expCount z (t i.succ) : ℝ) - expCount z (t i.castSucc) := by
    have he (r : ℝ) : expCount z (max 0 r) = expCount z r := by
      rcases le_total 0 r with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, expCount_nonpos z le_rfl, expCount_nonpos z h]
    have hprev : previous (fun j => expCount z (u j)) i.succ = expCount z (u i.castSucc) := by
      unfold previous
      have hi : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      rw [dite_eq_right hi]
      rfl
    rw [show I z i.succ = expCount z (u i.succ) - expCount z (u i.castSucc) by
      dsimp only [I]
      rw [hprev]]
    simp only [u, he]
    exact Nat.cast_sub (monotone_expCount z (ht (Fin.castSucc_le_succ i)))
  simpa only [Function.comp_def, heq] using hh



/-- Independent unit exponential gaps almost surely form a good gap sequence. -/
public theorem ae_goodGaps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) (hind : iIndepFun E μ)
    (hlaw : ∀ k, μ.map (E k) = expMeasure 1) :
    ∀ᵐ ω ∂μ, GoodGaps (fun k => E k ω) := by
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro h
    have h' := h.tendsto_atTop_zero
    simp only [inv_one] at h'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  filter_upwards [ae_forall_pos_of_exponential μ E (fun _ => 1) hE hlaw,
    ae_tendsto_sum_atTop_of_iIndepFun_exponential μ E (fun _ => 1) hE hind hlaw
      (fun _ => one_pos) hnot] with ω hpos hsum
  exact ⟨hpos, hsum⟩

private theorem map_gapSequence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k))
    (hind : iIndepFun E μ) (hlaw : ∀ k, μ.map (E k) = expMeasure 1) :
    μ.map (fun ω k => E k ω) = iidExp := by
  rw [hind.map_fun_eq_infinitePi_map hE]
  simp only [hlaw, iidExp]

private theorem measurePreserving_gapSequence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k))
    (hind : iIndepFun E μ) (hlaw : ∀ k, μ.map (E k) = expMeasure 1) :
    MeasurePreserving (fun ω k => E k ω) μ iidExp :=
  ⟨Measurable.of_eval hE, map_gapSequence hE hind hlaw⟩

private theorem map_comp_of_preserving {Ω Ω' F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace F] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {g : Ω' → F} (hg : Measurable g) :
    μ.map (g ∘ f) = ν.map g := by
  rw [← Measure.map_map hg hf.measurable, hf.map_eq]

private theorem iIndepFun_comp_of_preserving {ι Ω Ω' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {g : ι → Ω' → ℝ}
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g ν) :
    iIndepFun (fun i => g i ∘ f) μ := by
  apply (iIndepFun_iff_map_fun_eq_pi_map fun i => ((hg i).comp hf.measurable).aemeasurable).mpr
  simp_rw [map_comp_of_preserving hf (hg _)]
  exact (map_comp_of_preserving hf (Measurable.of_eval hg)).trans
    (hi.map_fun_eq_pi_map fun i => (hg i).aemeasurable)

/-- Independent unit exponential gaps realize BGW's unit Poisson clock. -/
public theorem isUnitPoissonClock_expCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ}
    (hE : ∀ k, Measurable (E k)) (hind : iIndepFun E μ)
    (hlaw : ∀ k, μ.map (E k) = expMeasure 1) :
    BGW.Probability.TimeChange.IsUnitPoissonClock μ
      (fun ω t => (expCount (fun k => E k ω) t : ℝ)) := by
  let f : Ω → (ℕ → ℝ) := fun ω k => E k ω
  have hf : MeasurePreserving f μ iidExp := measurePreserving_gapSequence hE hind hlaw
  have hm (t : ℝ) : Measurable (fun z : ℕ → ℝ => (expCount z t : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_expCount.comp (measurable_id.prodMk measurable_const))
  refine ⟨?_, fun ω => isCadlag_expCount (f ω), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp measurable_expCount).comp
      ((hf.measurable.comp measurable_fst).prodMk measurable_snd)
  · exact fun ω => Nat.mono_cast.comp (monotone_expCount (f ω))
  · intro ω t ht
    change (expCount (f ω) t : ℝ) = 0
    rw [expCount_nonpos (f ω) ht, Nat.cast_zero]
  · exact fun ω t => ⟨expCount (f ω) t, rfl⟩
  · intro n t ht
    exact iIndepFun_comp_of_preserving hf
      (fun i : Fin n => (hm (t i.succ)).sub (hm (t i.castSucc)))
      (expCount_hasIndepIncrements n t ht)
  · intro s t hs hst
    exact (map_comp_of_preserving hf ((hm t).sub (hm s))).trans
      (map_expCount_increment hs hst)


private noncomputable def observationTimes {T : Type*} [LinearOrder T] [Bot T]
    (I : Finset T) (i : Fin (I.card + 1)) : T :=
  if h : i = 0 then ⊥ else I.orderEmbOfFin rfl (i.pred h)

@[simp] private theorem observationTimes_zero {T : Type*} [LinearOrder T] [Bot T]
    (I : Finset T) : observationTimes I 0 = ⊥ := rfl

private theorem observationTimes_succ {T : Type*} [LinearOrder T] [Bot T]
    (I : Finset T) (i : Fin I.card) :
    observationTimes I i.succ = I.orderEmbOfFin rfl i := by
  rw [observationTimes, dite_eq_right (Fin.succ_ne_zero i), Fin.pred_succ]

private theorem monotone_observationTimes {T : Type*} [LinearOrder T] [OrderBot T]
    (I : Finset T) : Monotone (observationTimes I) := by
  intro i j hij
  obtain rfl | hi := eq_or_ne i 0
  · simp
  rw [observationTimes, dite_eq_right hi, observationTimes, dite_eq_right (by grind)]
  exact OrderEmbedding.monotone _ (by simpa)

private noncomputable def incrementsToObservations (I : Finset ℝ≥0)
    (x : Fin I.card → ℝ) (t : I) : ℝ :=
  ∑ j ≤ (I.orderIsoOfFin rfl).symm t, x j

private theorem measurable_incrementsToObservations (I : Finset ℝ≥0) :
    Measurable (incrementsToObservations I) := by
  apply Measurable.of_eval
  intro t
  unfold incrementsToObservations
  fun_prop

private theorem map_restrict_eq_of_increment_laws {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hXzero : ∀ᵐ ω ∂μ, X 0 ω = 0) (hYzero : ∀ᵐ ω ∂ν, Y 0 ω = 0)
    (hXindep : HasIndepIncrements (fun t ω => X t ω) μ)
    (hYindep : HasIndepIncrements (fun t ω => Y t ω) ν)
    (hlaw : ∀ {s t : ℝ≥0}, s ≤ t →
      μ.map (fun ω => X t ω - X s ω) = ν.map (fun ω => Y t ω - Y s ω))
    (I : Finset ℝ≥0) :
    μ.map (fun ω (t : I) => X t ω) = ν.map (fun ω (t : I) => Y t ω) := by
  let τ := observationTimes I
  let ix (ω : Ω) (i : Fin I.card) := X (τ i.succ) ω - X (τ i.castSucc) ω
  let iy (ω : Ω') (i : Fin I.card) := Y (τ i.succ) ω - Y (τ i.castSucc) ω
  have hixm' (i : Fin I.card) : Measurable (fun ω => ix ω i) := (hXm _).sub (hXm _)
  have hiym' (i : Fin I.card) : Measurable (fun ω => iy ω i) := (hYm _).sub (hYm _)
  have hixm : Measurable (fun ω i => ix ω i) := Measurable.of_eval hixm'
  have hiym : Measurable (fun ω i => iy ω i) := Measurable.of_eval hiym'
  have hix : iIndepFun (fun i ω => ix ω i) μ :=
    hXindep I.card τ (monotone_observationTimes I)
  have hiy : iIndepFun (fun i ω => iy ω i) ν :=
    hYindep I.card τ (monotone_observationTimes I)
  have hmaps : μ.map (fun ω i => ix ω i) = ν.map (fun ω i => iy ω i) := by
    rw [hix.map_fun_eq_pi_map (fun i => (hixm' i).aemeasurable),
      hiy.map_fun_eq_pi_map (fun i => (hiym' i).aemeasurable)]
    congr 1
    funext i
    exact hlaw (monotone_observationTimes I (Fin.castSucc_le_succ i))
  have hm := congrArg (Measure.map (incrementsToObservations I)) hmaps
  rw [Measure.map_map (measurable_incrementsToObservations I) hixm,
    Measure.map_map (measurable_incrementsToObservations I) hiym] at hm
  have hrecX : (fun ω (t : I) => X t ω) =ᵐ[μ]
      (incrementsToObservations I) ∘ (fun ω i => ix ω i) := by
    filter_upwards [hXzero] with ω hω
    funext t
    simp only [incrementsToObservations, ix, Function.comp_apply]
    rw [Fin.sum_Iic_sub _ (fun j => X (τ j) ω)]
    simp [hω, τ, observationTimes, Finset.orderEmbOfFin]
  have hrecY : (fun ω (t : I) => Y t ω) =ᵐ[ν]
      (incrementsToObservations I) ∘ (fun ω i => iy ω i) := by
    filter_upwards [hYzero] with ω hω
    funext t
    simp only [incrementsToObservations, iy, Function.comp_apply]
    rw [Fin.sum_Iic_sub _ (fun j => Y (τ j) ω)]
    simp [hω, τ, observationTimes, Finset.orderEmbOfFin]
  exact (Measure.map_congr hrecX).trans (hm.trans (Measure.map_congr hrecY).symm)

/-- Finite observations of exponential counts have the laws of a Poisson process. -/
public theorem map_expCount_eq_of_isPoissonProcess {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {P : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {E : ℕ → Ω → ℝ}
    (hE : ∀ k, Measurable (E k)) (hind : iIndepFun E μ)
    (hlaw : ∀ k, μ.map (E k) = expMeasure 1) {r : ℝ} (hr : 0 < r)
    {N : ℝ≥0 → Ω' → ℕ} (hN : IsPoissonProcess r N P) (I : Finset ℝ≥0) :
    μ.map (fun ω (t : I) => expCount (fun k => E k ω) (r * t)) =
      P.map (fun ω (t : I) => N t ω) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => expCount (fun k => E k ω) (r * t)
  let Y : ℝ≥0 → Ω' → ℝ := fun t ω => N t ω
  have hExp := isUnitPoissonClock_expCount hE hind hlaw
  have hXm (t : ℝ≥0) : Measurable (X t) := hExp.1.comp
    (measurable_id.prodMk (measurable_const.mul measurable_const))
  have hYm (t : ℝ≥0) : Measurable (Y t) := by
    exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hN.measurable t)
  have hXzero : ∀ᵐ ω ∂μ, X 0 ω = 0 := .of_forall fun ω => by simp [X]
  have hYzero : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    filter_upwards [hN.zero] with ω hω
    simp [Y, hω]
  have hXindep : HasIndepIncrements (fun t ω => X t ω) μ := by
    intro n τ hτ
    let u : Fin (n + 1) → ℝ := fun i => r * (τ i : ℝ)
    have hu : Monotone u := fun _ _ hij =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hτ hij) hr.le
    exact hExp.2.2.2.2.2.1 n u hu
  have hlawXY : ∀ {s t : ℝ≥0}, s ≤ t →
      μ.map (fun ω => X t ω - X s ω) = P.map (fun ω => Y t ω - Y s ω) := by
    intro s t hst
    have hst' : r * (s : ℝ) ≤ r * (t : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hr.le
    dsimp only [X, Y]
    have hscalar := hExp.2.2.2.2.2.2 (s := r * (s : ℝ)) (t := r * (t : ℝ))
      (mul_nonneg hr.le s.2) hst'
    change μ.map (fun ω => (expCount (fun k => E k ω) (r * (t : ℝ)) : ℝ) -
      (expCount (fun k => E k ω) (r * (s : ℝ)) : ℝ)) = _ at hscalar
    have hnat : P.map (fun ω => ((N t ω - N s ω : ℕ) : ℝ)) =
        Po(ℝ, r.toNNReal * (t - s)) := by
      let D : Ω' → ℕ := fun ω => N t ω - N s ω
      have hD : Measurable D := (hN.measurable t).sub (hN.measurable s)
      have hlawN : P.map D = poissonMeasure (r.toNNReal * (t - s)) :=
        hN.law_increment s t hst
      change P.map (fun ω => (D ω : ℝ)) = Po(ℝ, r.toNNReal * (t - s))
      calc
        _ = (P.map D).map (Nat.cast : ℕ → ℝ) := by
          change P.map ((Nat.cast : ℕ → ℝ) ∘ D) = _
          exact (Measure.map_map (measurable_of_countable (Nat.cast : ℕ → ℝ)) hD).symm
        _ = _ := by rw [hlawN]
    have hrealN : P.map (fun ω => (N t ω : ℝ) - (N s ω : ℝ)) =
        Po(ℝ, r.toNNReal * (t - s)) := by
      calc
        _ = P.map (fun ω => ((N t ω - N s ω : ℕ) : ℝ)) := by
          apply Measure.map_congr
          filter_upwards [hN.path] with ω hω
          exact (Nat.cast_sub (hω.1 hst)).symm
        _ = _ := hnat
    rw [hscalar, hrealN]
    congr 1
    exact (by rw [← mul_sub, Real.toNNReal_mul hr.le, ← NNReal.coe_sub hst,
      Real.toNNReal_coe])
  have hreal := map_restrict_eq_of_increment_laws hXm hYm hXzero hYzero
    hXindep hN.indep hlawXY I
  let floorVec : (I → ℝ) → (I → ℕ) := fun x t => ⌊x t⌋₊
  have hfloor : Measurable floorVec := Measurable.of_eval fun t =>
    Nat.measurable_floor.comp (measurable_pi_apply t)
  have hm := congrArg (Measure.map floorVec) hreal
  have hrealXm : Measurable (fun ω (t : I) => X t ω) := Measurable.of_eval fun t => hXm t
  have hrealYm : Measurable (fun ω (t : I) => Y t ω) := Measurable.of_eval fun t => hYm t
  rw [Measure.map_map hfloor hrealXm, Measure.map_map hfloor hrealYm] at hm
  simpa only [floorVec, Function.comp_def, Nat.floor_natCast, X, Y] using hm

end SelfSimilarMarkovChains
