/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.GridClock
public import SelfSimilarMarkovChains.Bridges.Moments
public import BGW.Probability.ExponentialResidual
public import BGW.Skorokhod.StepApprox

/-! # Helpers for the proof of Corollary 4.4 -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Corollary4_4

variable {Θ : Type*} [mΘ : MeasurableSpace Θ]
variable {q : ℝ → Measure ℝ} {x : ℝ} {P : Measure Θ} {L : ℝ≥0 → Θ → EReal}

private theorem holdRight (hL : IsJumpProcess q x L P) (ω : Θ) (t : ℝ≥0) :
    ∃ b : ℝ≥0, t < b ∧ ∀ u ∈ Ico t b, L u ω = L t ω := by
  classical
  obtain ⟨Z, E, _, _, _, _, _, _, _, hpath⟩ := hL.exists_states
  let J := fun k => jumpTime q Z E k ω
  by_cases h : ∃ k, (t : ℝ≥0∞) < J (k + 1)
  · let k := Nat.find h
    have hr : (t : ℝ≥0∞) < J (k + 1) := Nat.find_spec h
    have hl : J k ≤ (t : ℝ≥0∞) := by
      cases hk : k with
      | zero => simp [J, jumpTime]
      | succ i =>
        exact le_of_not_gt (Nat.find_min h (show i < Nat.find h by omega))
    obtain ⟨b, hb, hb'⟩ := exists_between hr
    have hfin : b ≠ ⊤ := ne_top_of_lt hb'
    refine ⟨b.toNNReal, ?_, ?_⟩
    · exact ENNReal.coe_lt_coe.mp (by simpa only [ENNReal.coe_toNNReal hfin] using hb)
    · intro u hu
      have hleft := hl.trans (ENNReal.coe_le_coe.mpr hu.1)
      have hright : (u : ℝ≥0∞) < J (k + 1) := by
        have hcast := ENNReal.coe_lt_coe.mpr hu.2
        rw [ENNReal.coe_toNNReal hfin] at hcast
        exact hcast.trans hb'
      exact ((hpath ω u).1 k hleft hright).trans ((hpath ω t).1 k hl hr).symm
  · have hh (k : ℕ) : J k ≤ (t : ℝ≥0∞) := by
      cases k with
      | zero => simp [J, jumpTime]
      | succ k => exact le_of_not_gt (fun hk => h ⟨k, hk⟩)
    refine ⟨t + 1, by simp, fun u hu => ?_⟩
    rw [(hpath ω t).2 hh, (hpath ω u).2 fun k => (hh k).trans (ENNReal.coe_le_coe.mpr hu.1)]

private def InLow (n M : ℕ+) (z : EReal) : Prop :=
  z ≠ ⊤ ∧ (n : ℝ) * Real.exp z.toReal ≤ M

private noncomputable def clippedTime (n M : ℕ+) (L : ℝ≥0 → Θ → EReal)
    (t : ℝ≥0) (ω : Θ) : ℝ≥0∞ :=
  min (t : ℝ≥0∞) (entranceTime n M fun u => L u ω)

private theorem clippedTime_countable (hL : IsJumpProcess q x L P)
    (n M : ℕ+) (t : ℝ≥0) (ω : Θ) :
    clippedTime n M L t ω =
      (by
        classical
        exact ⨅ r : ℚ, if (r : ℝ).toNNReal ≤ t ∧ InLow n M (L (r : ℝ).toNNReal ω)
          then ((r : ℝ).toNNReal : ℝ≥0∞) else (t : ℝ≥0∞)) := by
  classical
  let f (r : ℚ) : ℝ≥0∞ :=
    if (r : ℝ).toNNReal ≤ t ∧ InLow n M (L (r : ℝ).toNNReal ω)
    then ((r : ℝ).toNNReal : ℝ≥0∞) else (t : ℝ≥0∞)
  change clippedTime n M L t ω = ⨅ r, f r
  apply le_antisymm
  · apply le_iInf
    intro r
    dsimp only [f]
    split_ifs with h
    · exact (min_le_right _ _).trans
        ((iInf_le _ (r : ℝ).toNNReal).trans (iInf_le _ h.2))
    · exact min_le_left _ _
  · have ht : (⨅ r, f r) ≤ (t : ℝ≥0∞) :=
      (iInf_le f 0).trans (by
        dsimp only [f]
        split_ifs with h
        · exact ENNReal.coe_le_coe.mpr h.1
        · rfl)
    apply le_min ht
    apply le_iInf
    intro v
    apply le_iInf
    intro hv
    by_contra! h
    have hvt : v < t := ENNReal.coe_lt_coe.mp (h.trans_le ht)
    obtain ⟨b, hvb, hb⟩ := holdRight hL ω v
    have hfin : (⨅ r, f r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    have hvc : v < (⨅ r, f r).toNNReal := ENNReal.coe_lt_coe.mp
      (by rwa [ENNReal.coe_toNNReal hfin])
    have hmin : v < min (min b t) (⨅ r, f r).toNNReal :=
      lt_min (lt_min hvb hvt) hvc
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show (v : ℝ) <
        (min (min b t) (⨅ r, f r).toNNReal : ℝ≥0) from hmin)
    have hnn : 0 ≤ (r : ℝ) := v.prop.trans hr₁.le
    rw [← Real.coe_toNNReal _ hnn] at hr₁ hr₂
    have hr₁' : v ≤ (r : ℝ).toNNReal := hr₁.le
    have hr₂' : (r : ℝ).toNNReal < min (min b t) (⨅ r, f r).toNNReal := hr₂
    have hb' : (r : ℝ).toNNReal < b := (lt_min_iff.mp (lt_min_iff.mp hr₂').1).1
    have ht' : (r : ℝ).toNNReal ≤ t := (lt_min_iff.mp (lt_min_iff.mp hr₂').1).2.le
    have hlow : InLow n M (L (r : ℝ).toNNReal ω) := by
      rw [hb _ ⟨hr₁', hb'⟩]
      exact hv
    have hlt : f r < ⨅ r, f r := by
      rw [show f r = ((r : ℝ).toNNReal : ℝ≥0∞) from ite_eq_left ⟨ht', hlow⟩]
      simpa only [ENNReal.coe_toNNReal hfin] using
        ENNReal.coe_lt_coe.mpr (lt_min_iff.mp hr₂').2
    exact hlt.not_ge (iInf_le f r)

/-- The stopped exponential is strongly adapted to the raw coordinate filtration. -/
theorem stronglyAdapted_stoppedExp (hL : IsJumpProcess q x L P) (n M : ℕ+) (β c : ℝ) :
    StronglyAdapted (pathFiltration L hL.measurable)
      (fun (t : ℝ≥0) ω =>
        let u := (min (t : ℝ≥0∞) (entranceTime n M fun s => L s ω)).toNNReal
        Real.exp (β * (L u ω).toReal + c * u)) := by
  classical
  intro t
  let m := pathFiltration L hL.measurable t
  have hcoord (r : ℝ≥0) (hr : r ≤ t) : Measurable[m] (L r) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
  have htime : Measurable[m] (clippedTime n M L t) := by
    rw [funext (@clippedTime_countable Θ mΘ q x P L hL n M t)]
    apply Measurable.iInf
    intro r
    by_cases hr : (r : ℝ).toNNReal ≤ t
    · simp only [hr, true_and]
      have h := hcoord _ hr
      have hlow : MeasurableSet[m] {ω | InLow n M (L (r : ℝ).toNNReal ω)} :=
        (h (measurableSet_singleton ⊤)).compl.inter
          (measurableSet_le (measurable_const.mul (measurable_ereal_toReal.comp h).exp)
            measurable_const)
      exact measurable_const.ite hlow measurable_const
    · simpa only [hr, false_and, ite_false] using
        (show Measurable[m] (fun _ : Θ => (t : ℝ≥0∞)) from measurable_const)
  let u (ω : Θ) := (clippedTime n M L t ω).toNNReal
  have hu : Measurable[m] u := htime.ennreal_toNNReal
  have hut (ω : Θ) : u ω ≤ t := by
    have hm : clippedTime n M L t ω ≤ (t : ℝ≥0∞) := min_le_left _ _
    change (clippedTime n M L t ω).toNNReal ≤ t
    exact ENNReal.coe_le_coe.mp (by
      simpa only [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hm)] using hm)
  let v (ω : Θ) : Icc (0 : ℝ) (t : ℝ) := ⟨u ω, (u ω).prop, hut ω⟩
  let lift (r : Icc (0 : ℝ) (t : ℝ)) : ℝ≥0 := ⟨r.1, r.2.1⟩
  have hv : Measurable[m] v := hu.coe_nnreal_real.subtype_mk
  let σ (k : ℕ) := BGW.Skorokhod.dyadicRightTime t.prop k
  have hval : Measurable[m] (fun ω => (L (u ω) ω).toReal) := by
    apply measurable_of_tendsto_metrizable
      (f := fun k ω => (L (lift (σ k (v ω))) ω).toReal)
    · intro k
      let g := σ k ∘ v
      have hg : Measurable[m] g := (BGW.Skorokhod.measurable_dyadicRightTime t.prop k).comp hv
      let S := range (σ k)
      let _ : Countable S := BGW.Skorokhod.countable_range_dyadicRightTime t.prop k
      intro U hU
      have he : (fun ω => (L (lift (g ω)) ω).toReal) ⁻¹' U =
          ⋃ r : S, {ω | g ω = r.1} ∩ (fun ω => (L (lift r.1) ω).toReal) ⁻¹' U := by
        ext ω
        constructor
        · intro h
          exact mem_iUnion.mpr ⟨⟨g ω, ⟨v ω, rfl⟩⟩, rfl, h⟩
        · intro h
          obtain ⟨r, hr, hval⟩ := mem_iUnion.mp h
          change (L (lift (g ω)) ω).toReal ∈ U
          change g ω = r.1 at hr
          rwa [hr]
      change MeasurableSet[m] ((fun ω => (L (lift (g ω)) ω).toReal) ⁻¹' U)
      rw [he]
      exact MeasurableSet.iUnion fun r => (hg (measurableSet_singleton r.1)).inter
        ((measurable_ereal_toReal.comp (hcoord (lift r.1) r.1.2.2)) hU)
    · apply tendsto_pi_nhds.mpr
      intro ω
      obtain ⟨b, hb, he⟩ := @holdRight Θ mΘ q x P L hL ω (u ω)
      have hlim : Tendsto (fun k => (σ k (v ω) : ℝ)) atTop (𝓝 (u ω : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp
          (BGW.Skorokhod.tendsto_dyadicRightTime t.prop (v ω))
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually (gt_mem_nhds (show (u ω : ℝ) < (b : ℝ) from hb))]
        with k hk
      have hle : u ω ≤ lift (σ k (v ω)) := BGW.Skorokhod.le_dyadicRightTime t.prop k (v ω)
      exact (congrArg EReal.toReal (he _ ⟨hle, hk⟩)).symm
  exact ((measurable_const.mul hval).add (measurable_const.mul hu.coe_nnreal_real)).exp
    |>.stronglyMeasurable

end SelfSimilarMarkovChains.Corollary4_4

namespace SelfSimilarMarkovChains.Corollary4_4

/-- At a positive lattice state, the power drift controls the expected normalized power
after the next ring. -/
theorem row_drift {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {β c : ℝ} (n j : ℕ+)
    (ha : 0 < a j) (hm : HasMoment p j β) (hd : powerDrift p a j β ≤ -c) :
    Integrable (fun k : ℕ+ => Real.exp (β * GridClock.state n k)) (p j).toMeasure ∧
      (∫ k : ℕ+, Real.exp (β * GridClock.state n k) ∂(p j).toMeasure) ≤
        (1 - c / a j) * Real.exp (β * GridClock.state n j) := by
  let d := (n : ℝ) ^ β
  have hdpos : 0 < d := Real.rpow_pos_of_pos (by positivity) _
  have he (k : ℕ+) : Real.exp (β * GridClock.state n k) = (k : ℝ) ^ β / d := by
    rw [GridClock.state, mul_sub, Real.exp_sub, mul_comm β, Real.exp_mul,
      mul_comm β, Real.exp_mul, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have he' : (fun k : ℕ+ => Real.exp (β * GridClock.state n k)) =
      (fun k : ℕ => (k : ℝ) ^ β / d) ∘ (fun k : ℕ+ => (k : ℕ)) := by
    funext k
    simp [he]
  have hi := hasMoment_iff_integrable.mp hm
  constructor
  · rw [he', ← integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable, ← chainKernel_apply]
    exact hi.div_const d
  have hmap := integral_map (μ := (p j).toMeasure) (φ := fun k : ℕ+ => (k : ℕ))
    (f := fun k : ℕ => (k : ℝ) ^ β / d)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable
  change (∫ k : ℕ, (k : ℝ) ^ β / d ∂(p j).toMeasure.map (fun k : ℕ+ => (k : ℕ))) =
    integral (p j).toMeasure ((fun k : ℕ => (k : ℝ) ^ β / d) ∘ (fun k : ℕ+ => (k : ℕ)))
    at hmap
  rw [he', ← hmap, ← chainKernel_apply, integral_div, he j,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hdpos]
  rw [powerDrift_eq_row hm] at hd
  have hj : 0 < (j : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) _
  apply (div_le_iff₀ hj).mp
  have hdiv : ((∫ k : ℕ, (k : ℝ) ^ β ∂chainKernel p j) / (j : ℝ) ^ β - 1) ≤ -c / a j :=
    (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hd)
  exact (sub_le_iff_le_add.mp hdiv).trans_eq (by ring)

/-- A unit exponential clock, with the payoff averaged over the next state at a ring, gives
the one-holding-interval Lyapunov bound at a fixed horizon. -/
theorem one_hold_bound {a c T V W : ℝ} (ha : 0 < a) (hc : c < a) (hT : 0 ≤ T)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hrow : W ≤ (1 - c / a) * V) :
    (∫⁻ e, (if e ≤ a * T then ENNReal.ofReal (Real.exp ((c / a) * e) * W)
      else ENNReal.ofReal (Real.exp (c * T) * V)) ∂expMeasure 1) ≤ ENNReal.ofReal V := by
  let r := 1 - c / a
  let d := a * T
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by simpa using hc))
  have hd : 0 ≤ d := mul_nonneg ha.le hT
  let μ := expMeasure 1
  let f (e : ℝ) := ENNReal.ofReal (Real.exp ((c / a) * e))
  have hf : Measurable f := (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    |>.ennreal_ofReal
  have htilt : μ.withDensity f = ENNReal.ofReal (1 / r) • expMeasure r := by
    simpa only [f, μ, r, neg_mul, neg_neg, sub_eq_add_neg] using
      BGW.Probability.exponential_weighted_law (a := 1) (b := -(c / a)) one_pos hr
  have hmass : expMeasure r (Iic d) = ENNReal.ofReal (1 - Real.exp (-(r * d))) := by
    have := isProbabilityMeasure_expMeasure hr
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      BGW.Probability.expMeasure_Ioi_of_nonneg hr hd, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  have hhead : (∫⁻ e in Iic d, f e ∂μ) =
      ENNReal.ofReal ((1 / r) * (1 - Real.exp (-(r * d)))) := by
    rw [← withDensity_apply _ measurableSet_Iic, htilt, Measure.smul_apply, smul_eq_mul, hmass,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr hr.le)]
  have hbreak :
      (∫⁻ e, (if e ≤ d then ENNReal.ofReal (Real.exp ((c / a) * e) * W)
        else ENNReal.ofReal (Real.exp (c * T) * V)) ∂μ) =
      (∫⁻ e in Iic d, f e * ENNReal.ofReal W ∂μ) +
        ∫⁻ _ : ℝ in Ioi d, ENNReal.ofReal (Real.exp (c * T) * V) ∂μ := by
    rw [← lintegral_add_compl _ (measurableSet_Iic (a := d)), compl_Iic]
    congr 1
    · apply setLIntegral_congr_fun measurableSet_Iic
      intro e he
      simp only [mem_Iic] at he
      dsimp only [f]
      rw [ite_eq_left he, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · apply setLIntegral_congr_fun measurableSet_Ioi
      intro e he
      exact ite_eq_right (not_le_of_gt he)
  change (∫⁻ e, (if e ≤ d then _ else _) ∂μ) ≤ _
  rw [hbreak, lintegral_mul_const _ hf, hhead, setLIntegral_const,
    BGW.Probability.expMeasure_Ioi_of_nonneg one_pos hd, one_mul]
  have hn : 0 ≤ 1 - Real.exp (-(r * d)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hr.le hd)
  rw [← ENNReal.ofReal_mul (mul_nonneg (one_div_nonneg.mpr hr.le) hn),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hV), ← ENNReal.ofReal_add]
  · apply ENNReal.ofReal_le_ofReal
    have hfactor : c * T + -d = -(r * d) := by
      dsimp [r, d]
      field_simp [ha.ne']
      ring
    rw [mul_right_comm _ V, ← Real.exp_add, hfactor]
    calc
      _ ≤ (1 / r * (1 - Real.exp (-(r * d)))) * (r * V) + Real.exp (-(r * d)) * V := by
        gcongr
      _ = V := by field_simp [hr.ne']; ring
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hr.le) hn) hW
  · positivity

/-- Conditional on the clock surviving to the earlier horizon, the payoff at the later horizon
has expected value at most the earlier payoff. -/
theorem one_hold_residual_bound {a c S T V W : ℝ} (ha : 0 < a) (hc : c < a)
    (hS : 0 ≤ S) (hST : S ≤ T) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hrow : W ≤ (1 - c / a) * V) :
    (∫⁻ e in Ioi (a * S), (if e ≤ a * T then ENNReal.ofReal (Real.exp ((c / a) * e) * W)
      else ENNReal.ofReal (Real.exp (c * T) * V)) ∂expMeasure 1) ≤
        ENNReal.ofReal (Real.exp (c * S) * V) * expMeasure 1 (Ioi (a * S)) := by
  let μ := expMeasure 1
  let d := a * S
  let v := T - S
  let K (e : ℝ) :=
    if e ≤ a * v then ENNReal.ofReal (Real.exp ((c / a) * e) * W)
    else ENNReal.ofReal (Real.exp (c * v) * V)
  have hK : Measurable K :=
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul_const W).ennreal_ofReal)
      |>.ite measurableSet_Iic measurable_const
  have hd : 0 ≤ d := mul_nonneg ha.le hS
  have hshift :
      ((μ.restrict (Ioi d)).map (fun e : ℝ => e - d)) =
        μ (Ioi d) • μ := by
    rw [BGW.Probability.exponential_residual_law one_pos hd,
      BGW.Probability.expMeasure_Ioi_of_nonneg one_pos hd]
  have hcalc (e : ℝ) : (if e ≤ a * T then ENNReal.ofReal (Real.exp ((c / a) * e) * W)
      else ENNReal.ofReal (Real.exp (c * T) * V)) =
        ENNReal.ofReal (Real.exp (c * S)) * K (e - d) := by
    have hcut : e - d ≤ a * v ↔ e ≤ a * T := by
      dsimp [d, v]
      rw [mul_sub]
      exact sub_le_sub_iff_right _
    simp only [K, hcut]
    split_ifs with h
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 3
      dsimp [d]
      field_simp [ha.ne']
      ring
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 3
      dsimp [v]
      ring
  change (∫⁻ e in Ioi d, _ ∂μ) ≤ _
  simp_rw [hcalc]
  change (∫⁻ e in Ioi d, ENNReal.ofReal (Real.exp (c * S)) * (K ∘ (· - d)) e ∂μ) ≤ _
  rw [lintegral_const_mul _ (hK.comp (measurable_sub_const d))]
  change ENNReal.ofReal (Real.exp (c * S)) * (∫⁻ e in Ioi d, K (e - d) ∂μ) ≤
    ENNReal.ofReal (Real.exp (c * S) * V) * μ (Ioi d)
  rw [← lintegral_map hK (measurable_sub_const d), hshift, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, mul_comm (ENNReal.ofReal V)]
  gcongr
  exact one_hold_bound ha hc (sub_nonneg.mpr hST) hV hW hrow

end SelfSimilarMarkovChains.Corollary4_4

namespace SelfSimilarMarkovChains.Corollary4_4

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]
variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {n : ℕ+} {L : ℝ≥0 → Θ → EReal}

/-- Under the generator hypotheses, all times avoid the cemetery and each finite time is covered
by a holding interval of the lattice source, almost surely. -/
theorem grid_nonexplosion {Pi : Measure ℝ} {b σ γ : ℝ}
    (ha : IsScale γ a) (hPi : IsLevyMeasure Pi) (h₁ : A1 p a Pi) (h₂ : A2 p a Pi b σ)
    (hL : IsJumpProcess (jumpRates p a n) 0 L P) :
    (∀ᵐ ω ∂P, ∀ t, L t ω ≠ ⊤) ∧
    ∃ J : ℕ → Θ → ℕ+, ∃ E : ℕ → Θ → ℝ, GridClock.Source p a n J E L P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ k,
        (t : ℝ≥0∞) < GridClock.jumpTimes a (fun i => J i ω) (fun i => E i ω) (k + 1) := by
  have hnon := (hL.localLaw (jumpRates_eq_interpJumpMeasure ha n)
    (valid_generatorData ha hPi) h₁.generatorData h₂.generatorData).1
  obtain ⟨J, E, h⟩ := hL.grid_source
  refine ⟨hnon, J, E, h, ?_⟩
  filter_upwards [hnon, h.follows] with ω hn hf
  intro t
  by_contra! h
  have hh (k : ℕ) :
      GridClock.jumpTimes a (fun i => J i ω) (fun i => E i ω) k ≤ (t : ℝ≥0∞) := by
    cases k with
    | zero => simp [GridClock.jumpTimes]
    | succ k => exact h k
  exact hn t ((hf t).2 hh)

section Prefix

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]
  {p : ℕ+ → PMF ℕ+} {n : ℕ+} {J : ℕ → Θ → ℕ+} {E : ℕ → Θ → ℝ}

open Preorder

private abbrev States (k : ℕ) := Finset.Iic k → ℕ+
private abbrev Holds (k : ℕ) := Iio k → ℝ

private def states (k : ℕ) (ω : Θ) : States k := fun i => J i ω
private def holds (k : ℕ) (ω : Θ) : Holds k := fun i => E i ω
private def last (k : ℕ) (z : States k) : ℕ+ := z ⟨k, by simp⟩

private noncomputable def rowKernel (p : ℕ+ → PMF ℕ+) (k : ℕ) : Kernel (States k) ℕ+ :=
  Kernel.ofFunOfCountable fun z => (p (last k z)).toMeasure

private instance (k : ℕ) : IsMarkovKernel (rowKernel p k) where
  isProbabilityMeasure z := by
    change IsProbabilityMeasure (p (last k z)).toMeasure
    infer_instance

private theorem states_pair_law (hJ : IsChain p n J P) (k : ℕ) :
    P.map (fun ω => (states (J := J) k ω, J (k + 1) ω)) =
      (P.map (states (J := J) k)) ⊗ₘ rowKernel p k := by
  classical
  have hz : Measurable (states (J := J) k) :=
    Measurable.of_eval fun i => hJ.measurable i
  have hy := hJ.measurable (k + 1)
  apply Measure.ext_of_singleton
  rintro ⟨z, y⟩
  rw [← singleton_prod_singleton, Measure.map_apply (hz.prodMk hy)
    ((measurableSet_singleton z).prod (measurableSet_singleton y)),
    Measure.compProd_apply_prod (measurableSet_singleton z) (measurableSet_singleton y),
    lintegral_singleton]
  rw [Measure.map_apply hz (measurableSet_singleton z)]
  let path (i : ℕ) := if hi : i ≤ k then z ⟨i, Finset.mem_Iic.mpr hi⟩ else y
  have he (ω : Θ) : states (J := J) k ω = z ↔ ∀ i ≤ k, J i ω = path i := by
    constructor
    · intro h i hi
      simpa only [path, states, dite_eq_left hi] using congrFun h ⟨i, Finset.mem_Iic.mpr hi⟩
    · intro h
      funext i
      simpa only [path, states, dite_eq_left (Finset.mem_Iic.mp i.2)] using
        h i (Finset.mem_Iic.mp i.2)
  have he' (ω : Θ) :
      (states (J := J) k ω = z ∧ J (k + 1) ω = y) ↔
        ∀ i ≤ k + 1, J i ω = path i := by
    constructor
    · rintro ⟨h, hy⟩ i hi
      by_cases hki : i ≤ k
      · exact (he ω).mp h i hki
      · have : i = k + 1 := by omega
        subst i
        simpa [path] using hy
    · intro h
      exact ⟨(he ω).mpr (fun i hi => h i (hi.trans (Nat.le_succ k))),
        by simpa [path] using h (k + 1) le_rfl⟩
  have hleft : (fun ω => (states (J := J) k ω, J (k + 1) ω)) ⁻¹' ({z} ×ˢ {y}) =
      {ω | ∀ i ≤ k + 1, J i ω = path i} := by
    ext ω
    exact he' ω
  have hright : states (J := J) k ⁻¹' {z} = {ω | ∀ i ≤ k, J i ω = path i} := by
    ext ω
    exact he ω
  rw [hleft, hright, hJ.step k path]
  rw [show rowKernel p k z {y} = (p (last k z)).toMeasure {y} from rfl,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hpk : path k = last k z := dite_eq_left le_rfl
  have hpy : path (k + 1) = y := dite_eq_right (not_le_of_gt (Nat.lt_succ_self k))
  rw [hpk, hpy]
  exact mul_comm _ _

private theorem lintegral_grid_prefix
    {L : ℝ≥0 → Θ → EReal} {a : ℕ → ℝ} (h : GridClock.Source p a n J E L P)
    (ha : ∀ j : ℕ+, 0 < a j) (k : ℕ)
    (G : (States k × ℕ+) × (Holds k × ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, G ((states (J := J) k ω, J (k + 1) ω), (holds (E := E) k ω, E k ω)) ∂P) =
      ∫⁻ z, ∫⁻ y, ∫⁻ v, ∫⁻ e, G ((z, y), (v, e)) ∂expMeasure 1
        ∂P.map (holds (E := E) k) ∂(p (last k z)).toMeasure ∂P.map (states (J := J) k) := by
  have hz : Measurable (states (J := J) k) :=
    Measurable.of_eval fun i => h.chain.measurable i
  have hv : Measurable (holds (E := E) k) :=
    Measurable.of_eval fun i => h.measurable_clock i
  have hZ := hz.prodMk (h.chain.measurable (k + 1))
  have hH := hv.prodMk (h.measurable_clock k)
  have hdisj : Disjoint (Iio k) ({k} : Set ℕ) := by simp
  have hclock : IndepFun (holds (E := E) k) (E k) P := by
    change IndepFun (fun ω (i : Iio k) => E i ω) (fun ω => E k ω) P
    simpa only [holds, Function.comp_def, id_eq] using
      (h.indep_clock.indepFun_set _ _ hdisj h.measurable_clock).comp measurable_id
        (measurable_pi_apply (⟨k, by simp⟩ : ({k} : Set ℕ)))
  have hind :
      IndepFun (fun ω => (states (J := J) k ω, J (k + 1) ω))
        (fun ω => (holds (E := E) k ω, E k ω)) P :=
    h.indep.comp
      ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _))
      ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [← lintegral_map hG (hZ.prodMk hH), hind.map_prod_eq_prod_map_map hZ.aemeasurable
    hH.aemeasurable, states_pair_law (h.chain_of_pos ha),
    hclock.map_prod_eq_prod_map_map hv.aemeasurable (h.measurable_clock k).aemeasurable,
    h.clock_law, lintegral_prod _ hG.aemeasurable,
    Measure.lintegral_compProd hG.lintegral_prod_right']
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro y
  exact lintegral_prod _ (hG.comp measurable_prodMk_left).aemeasurable

end Prefix

section OneStep

variable {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]

private noncomputable def intervalPayoff (a c d t V e W : ℝ) : ℝ≥0∞ :=
  if e ≤ a * (t - d) then ENNReal.ofReal (Real.exp (c * (d + e / a)) * W)
  else ENNReal.ofReal (Real.exp (c * t) * V)

private theorem row_intervalPayoff {U : α → ℝ} (hU : Integrable U Q)
    (hU₀ : ∀ y, 0 ≤ U y) (a c d t V e : ℝ) :
    (∫⁻ y, intervalPayoff a c d t V e (U y) ∂Q) =
      intervalPayoff a c d t V e (∫ y, U y ∂Q) := by
  unfold intervalPayoff
  split_ifs
  · simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul'' _ hU.aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hU (ae_of_all _ hU₀)]
  · rw [lintegral_const, measure_univ, mul_one]

private theorem intervalPayoff_bound {a c d s t V W : ℝ}
    (ha : 0 < a) (hc : c < a) (hst : s ≤ t) (hdt : d ≤ t)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hrow : W ≤ (1 - c / a) * V) :
    (∫⁻ e in Ioi (a * (s - d)), intervalPayoff a c d t V e W ∂expMeasure 1) ≤
      ENNReal.ofReal (Real.exp (c * max s d) * V) * expMeasure 1 (Ioi (a * (s - d))) := by
  let μ := expMeasure 1
  have hexp : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  let f (e : ℝ) := if e ≤ a * (t - d) then
    ENNReal.ofReal (Real.exp ((c / a) * e) * W)
    else ENNReal.ofReal (Real.exp (c * (t - d)) * V)
  have hf : Measurable f :=
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul_const W).ennreal_ofReal)
      |>.ite measurableSet_Iic measurable_const
  have he (e : ℝ) : intervalPayoff a c d t V e W = ENNReal.ofReal (Real.exp (c * d)) * f e := by
    simp only [intervalPayoff, f]
    split_ifs
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
  simp_rw [he, lintegral_const_mul _ hf]
  by_cases hs : d ≤ s
  · have hh := one_hold_residual_bound ha hc (sub_nonneg.mpr hs) (sub_le_sub_right hst d)
      hV hW hrow
    change (∫⁻ e in Ioi (a * (s - d)), f e ∂μ) ≤ _ at hh
    have hre : ENNReal.ofReal (Real.exp (c * max s d) * V) =
        ENNReal.ofReal (Real.exp (c * d)) * ENNReal.ofReal (Real.exp (c * (s - d)) * V) := by
      rw [max_eq_left hs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [hre, mul_assoc]
    gcongr
  · have hs' : s < d := lt_of_not_ge hs
    have hcut : a * (s - d) < 0 := mul_neg_of_pos_of_neg ha (sub_neg.mpr hs')
    rw [max_eq_right hs'.le, BGW.Probability.expMeasure_Ioi_of_neg one_pos hcut,
      mul_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (one_hold_bound ha hc (sub_nonneg.mpr hdt) hV hW hrow)

end OneStep

section Path

variable {Θ : Type*} [MeasurableSpace Θ]
variable {J : ℕ → Θ → ℕ+} {E : ℕ → Θ → ℝ} {a : ℕ → ℝ}

private noncomputable def times (a : ℕ → ℝ) (J : ℕ → Θ → ℕ+) (E : ℕ → Θ → ℝ)
    (k : ℕ) (ω : Θ) : ℝ :=
  ∑ i ∈ Finset.range k, max 0 (E i ω) / a (J i ω)

private theorem measurable_times (hJ : ∀ i, Measurable (J i)) (hE : ∀ i, Measurable (E i))
    (k : ℕ) : Measurable (times a J E k) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.max (hE i)).div ((measurable_of_countable (fun j : ℕ+ => a j)).comp (hJ i))

omit [MeasurableSpace Θ] in
private theorem times_mono (ha : ∀ j : ℕ+, 0 < a j) (ω : Θ) :
    Monotone (fun k => times a J E k ω) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [times, times, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (ha _).le)

omit [MeasurableSpace Θ] in
private theorem times_nonneg (ha : ∀ j : ℕ+, 0 < a j) (k : ℕ) (ω : Θ) :
    0 ≤ times a J E k ω := by
  simpa only [times, Finset.range_zero, Finset.sum_empty] using
    times_mono (J := J) (E := E) ha ω (Nat.zero_le k)

omit [MeasurableSpace Θ] in
private theorem jumpTimes_eq (ha : ∀ j : ℕ+, 0 < a j) (k : ℕ) (ω : Θ) :
    GridClock.jumpTimes a (fun i => J i ω) (fun i => E i ω) k =
      ENNReal.ofReal (times a J E k ω) := by
  induction k with
  | zero => simp [GridClock.jumpTimes, times]
  | succ k ih =>
    rw [GridClock.jumpTimes, Finset.sum_range_succ, ← GridClock.jumpTimes, ih,
      show times a J E (k + 1) ω = times a J E k ω + max 0 (E k ω) / a (J k ω) by
        exact Finset.sum_range_succ _ _,
      ENNReal.ofReal_add (times_nonneg ha k ω)
        (div_nonneg (le_max_left _ _) (ha _).le), ENNReal.ofReal_div_of_pos (ha _)]
    simp

private def fillState (k : ℕ) (i : ℕ) (z : States k) : ℕ+ :=
  if hi : i ≤ k then z ⟨i, Finset.mem_Iic.mpr hi⟩ else last k z

private def fillClock (k : ℕ) (i : ℕ) (e : Holds k) : ℝ :=
  if hi : i < k then e ⟨i, hi⟩ else 0

private abbrev Prefix (k : ℕ) := States k × Holds k

private noncomputable def prefixTime (a : ℕ → ℝ) (k i : ℕ) : Prefix k → ℝ :=
  times a (fun j v => fillState k j v.1) (fun j v => fillClock k j v.2) i

private theorem measurable_fillState (k i : ℕ) : Measurable (fillState k i) :=
  measurable_of_countable _

private theorem measurable_fillClock (k i : ℕ) : Measurable (fillClock k i) := by
  by_cases hi : i < k
  · have he : fillClock k i = fun v : Holds k => v ⟨i, hi⟩ := funext fun _ => dite_eq_left hi
    rw [he]
    exact measurable_pi_apply _
  · have he : fillClock k i = fun _ : Holds k => (0 : ℝ) :=
      funext fun _ => dite_eq_right hi
    rw [he]
    exact measurable_const

private theorem measurable_prefixTime (k i : ℕ) : Measurable (prefixTime a k i) :=
  measurable_times (fun j => (measurable_fillState k j).comp measurable_fst)
    (fun j => (measurable_fillClock k j).comp measurable_snd) i

omit [MeasurableSpace Θ] in
private theorem prefixTime_eq {k i : ℕ} (hi : i ≤ k) (ω : Θ) :
    prefixTime a k i (states (J := J) k ω, holds (E := E) k ω) = times a J E i ω := by
  unfold prefixTime times
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := (Finset.mem_range.mp hj).trans_le hi
  simp only [fillState, fillClock, dite_eq_left hjk, dite_eq_left hjk.le, states, holds]

open scoped Classical in
private noncomputable def prefixIndex (a : ℕ → ℝ) (k : ℕ) (r : ℝ) (v : Prefix k) : ℕ :=
  Nat.find (show ∃ i, r < prefixTime a k (i + 1) v ∨ k ≤ i from ⟨k, Or.inr le_rfl⟩)

private theorem measurable_prefixEval (a : ℕ → ℝ) (n : ℕ+) (k : ℕ) (r : ℝ≥0) :
    Measurable (fun v : Prefix k => (GridClock.state n (fillState k (prefixIndex a k r v) v.1)
      : EReal)) := by
  apply measurable_coe_real_ereal.comp
  apply (measurable_of_countable (GridClock.state n)).comp
  apply Measurable.find (fun i => (measurable_fillState k i).comp measurable_fst)
  intro i
  exact (measurableSet_lt measurable_const (measurable_prefixTime k (i + 1))).union
    (MeasurableSet.const _)

omit [MeasurableSpace Θ] in
private theorem prefixEval_eq (ha : ∀ j : ℕ+, 0 < a j) {L : ℝ≥0 → Θ → EReal} {n : ℕ+}
    {ω : Θ} (hf : GridClock.Follows a n (fun i => J i ω) (fun i => E i ω) (fun r => L r ω))
    (k : ℕ) {r : ℝ≥0} (hr : (r : ℝ) < times a J E (k + 1) ω) :
    (GridClock.state n (fillState k
      (prefixIndex a k r (states (J := J) k ω, holds (E := E) k ω))
      (states (J := J) k ω)) : EReal) = L r ω := by
  classical
  let h : ∃ i, (r : ℝ) < times a J E (i + 1) ω := ⟨k, hr⟩
  let m := Nat.find h
  have hm : m ≤ k := Nat.find_min' h hr
  have hidx : prefixIndex a k r (states (J := J) k ω, holds (E := E) k ω) = m := by
    unfold prefixIndex
    apply (Nat.find_eq_iff _).mpr
    constructor
    · obtain he | hlt := hm.eq_or_lt
      · exact Or.inr he.ge
      · exact Or.inl (by rw [prefixTime_eq hlt]; exact Nat.find_spec h)
    · intro i hi
      have hik : i + 1 ≤ k := by omega
      rw [prefixTime_eq hik]
      exact not_or.mpr ⟨Nat.find_min h hi, by omega⟩
  rw [hidx, fillState, dite_eq_left hm]
  have hleft : times a J E m ω ≤ r := by
    cases hm' : m with
    | zero => simp [times]
    | succ i =>
      exact le_of_not_gt (Nat.find_min h (show i < Nat.find h by omega))
  have hright : (r : ℝ) < times a J E (m + 1) ω := Nat.find_spec h
  apply ((hf r).1 m ?_ ?_).symm
  · rw [jumpTimes_eq ha, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hleft
  · rw [jumpTimes_eq ha, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.prop).mpr hright

private theorem event_from_coordinates {L : ℝ≥0 → Θ → EReal} (hL : ∀ r, Measurable (L r))
    {s : ℝ≥0} {A : Set Θ} (hA : MeasurableSet[pathFiltration L hL s] A) :
    ∃ B : Set (Iic s → EReal), MeasurableSet B ∧ (fun ω r => L r.1 ω) ⁻¹' B = A := by
  have he : (pathFiltration L hL s : MeasurableSpace Θ) =
      MeasurableSpace.comap (fun (ω : Θ) (r : Iic s) => L r.1 ω) inferInstance := by
    change (⨆ r ≤ s, MeasurableSpace.comap (L r) inferInstance) = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    apply le_antisymm
    · exact iSup₂_le fun r hr => le_iSup (fun r : Iic s => MeasurableSpace.comap (L r.1) _) ⟨r, hr⟩
    · exact iSup_le fun r : Iic s => le_iSup_of_le r.1 (le_iSup_of_le r.2 le_rfl)
  rw [he] at hA
  exact MeasurableSpace.measurableSet_comap.mp hA

private theorem event_prefix {P : Measure Θ} {L : ℝ≥0 → Θ → EReal} {n : ℕ+}
    (ha : ∀ j : ℕ+, 0 < a j) (hL : ∀ r, Measurable (L r))
    (hf : ∀ᵐ ω ∂P, GridClock.Follows a n (fun i => J i ω) (fun i => E i ω) (fun r => L r ω))
    {s : ℝ≥0} {A : Set Θ} (hA : MeasurableSet[pathFiltration L hL s] A) (k : ℕ) :
    ∃ C : Set (Prefix k), MeasurableSet C ∧ ∀ᵐ ω ∂P,
      (s : ℝ) < times a J E (k + 1) ω →
        (ω ∈ A ↔ (states (J := J) k ω, holds (E := E) k ω) ∈ C) := by
  obtain ⟨B, hB, hBA⟩ := event_from_coordinates hL hA
  let f (v : Prefix k) (r : Iic s) : EReal :=
    GridClock.state n (fillState k (prefixIndex a k r.1 v) v.1)
  have hm : Measurable f := Measurable.of_eval fun r => measurable_prefixEval a n k r
  refine ⟨f ⁻¹' B, hm hB, ?_⟩
  filter_upwards [hf] with ω hw hs
  have he : f (states (J := J) k ω, holds (E := E) k ω) = fun r : Iic s => L r.1 ω := by
    funext r
    exact prefixEval_eq ha hw k (r.2.trans_lt hs)
  rw [← hBA]
  change ((fun r : Iic s => L r.1 ω) ∈ B) ↔ f _ ∈ B
  rw [he]

end Path

section Localization

variable {Θ : Type*} [MeasurableSpace Θ]
variable {J : ℕ → Θ → ℕ+} {E : ℕ → Θ → ℝ} {a : ℕ → ℝ}
variable {c : ℝ} {V : ℕ+ → ℝ} {M : ℕ+}

private def active (M : ℕ+) (J : ℕ → Θ → ℕ+) (k : ℕ) (ω : Θ) : Prop :=
  ∀ i ≤ k, M < J i ω

private theorem measurableSet_active (hJ : ∀ i, Measurable (J i)) (k : ℕ) :
    MeasurableSet {ω | active M J k ω} := by
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro i
  apply Measurable.imp measurable_const
  exact (measurable_of_countable (fun j : ℕ+ => M < j)).comp (hJ i)

private noncomputable def statePayoff (c : ℝ) (V : ℕ+ → ℝ) (z : ℕ+) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * t) * V z)

open scoped Classical in
private noncomputable def localValue
    (a : ℕ → ℝ) (J : ℕ → Θ → ℕ+) (E : ℕ → Θ → ℝ) (c : ℝ) (V : ℕ+ → ℝ) (M : ℕ+)
    (t : ℝ) (ω : Θ) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (V (J 0 ω))
  | k + 1 => if active M J k ω ∧ times a J E k ω ≤ t then
      if times a J E (k + 1) ω ≤ t then statePayoff c V (J (k + 1) ω) (times a J E (k + 1) ω)
      else statePayoff c V (J k ω) t
    else localValue a J E c V M t ω k

private theorem measurable_localValue (hJ : ∀ i, Measurable (J i)) (hE : ∀ i, Measurable (E i))
    (t : ℝ) (k : ℕ) : Measurable (fun ω => localValue a J E c V M t ω k) := by
  classical
  have hV (i : ℕ) : Measurable (fun ω => V (J i ω)) := (measurable_of_countable _).comp (hJ i)
  induction k with
  | zero => exact (hV 0).ennreal_ofReal
  | succ k ih =>
    have hj₁ := measurable_times (a := a) hJ hE (k + 1)
    have hj₀ := measurable_times (a := a) hJ hE k
    have ha : Measurable (fun ω => statePayoff c V (J (k + 1) ω) (times a J E (k + 1) ω)) :=
      ((hj₁.const_mul c).exp.mul (hV (k + 1))).ennreal_ofReal
    have hb : Measurable (fun ω => statePayoff c V (J k ω) t) :=
      (measurable_const.mul (hV k)).ennreal_ofReal
    exact (ha.ite (measurableSet_le hj₁ measurable_const) hb).ite
      ((measurableSet_active hJ k).inter (measurableSet_le hj₀ measurable_const)) ih

omit [MeasurableSpace Θ] in
private theorem localValue_at_time (ha : ∀ j : ℕ+, 0 < a j) {ω : Θ} {k : ℕ} {t : ℝ}
    (ht : times a J E k ω ≤ t) (hactive : ∀ i < k, M < J i ω) :
    localValue a J E c V M t ω k = statePayoff c V (J k ω) (times a J E k ω) := by
  classical
  cases k with
  | zero => simp [localValue, statePayoff, times]
  | succ k =>
    rw [localValue, ite_eq_left ⟨fun i hi => hactive i (Nat.lt_succ_of_le hi),
      (times_mono ha ω (Nat.le_succ k)).trans ht⟩, ite_eq_left ht]

omit [MeasurableSpace Θ] in
private theorem localValue_stable {ω : Θ} {t : ℝ} {k : ℕ}
    (h : ∀ i ≥ k, ¬ (active M J i ω ∧ times a J E i ω ≤ t)) :
    ∀ i ≥ k, localValue a J E c V M t ω i = localValue a J E c V M t ω k := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => classical rw [localValue, ite_eq_right (h i hi), ih]

omit [MeasurableSpace Θ] in
private theorem localValue_zero_time {ω : Θ} (ha : ∀ j : ℕ+, 0 < a j) (hE : 0 < E 0 ω)
    (k : ℕ) : localValue a J E c V M 0 ω k = ENNReal.ofReal (V (J 0 ω)) := by
  have hb : 0 < times a J E 1 ω := by
    simpa [times, max_eq_right hE.le] using div_pos hE (ha (J 0 ω))
  cases k with
  | zero => rfl
  | succ k =>
    rw [localValue_stable (k := 1) (fun i hi h => (hb.trans_le (times_mono ha ω hi)).not_ge h.2)
      (k + 1) (by omega)]
    classical
    by_cases h : active M J 0 ω
    · simp [localValue, hb.not_ge, statePayoff, h, show times a J E 0 ω = 0 by simp [times]]
    · simp [localValue, h]

end Localization

section Comparison

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]
variable {J : ℕ → Θ → ℕ+} {E : ℕ → Θ → ℝ} {a : ℕ → ℝ} {p : ℕ+ → PMF ℕ+}
variable {n M : ℕ+} {L : ℝ≥0 → Θ → EReal} {c : ℝ} {V : ℕ+ → ℝ}

private theorem lintegral_grid_prefix_swap (h : GridClock.Source p a n J E L P)
    (ha : ∀ j : ℕ+, 0 < a j) (k : ℕ)
    (G : (States k × ℕ+) × (Holds k × ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, G ((states (J := J) k ω, J (k + 1) ω), (holds (E := E) k ω, E k ω)) ∂P) =
      ∫⁻ z, ∫⁻ v, ∫⁻ e, ∫⁻ y, G ((z, y), (v, e)) ∂(p (last k z)).toMeasure
        ∂expMeasure 1 ∂P.map (holds (E := E) k) ∂P.map (states (J := J) k) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [lintegral_grid_prefix h ha k G hG]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun u : ℕ+ × Holds k × ℝ => G ((z, u.1), u.2)) :=
    hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  calc
    _ = ∫⁻ v, ∫⁻ y, ∫⁻ e, G ((z, y), (v, e)) ∂expMeasure 1 ∂(p (last k z)).toMeasure
        ∂P.map (holds (E := E) k) :=
      lintegral_lintegral_swap (((hm.comp
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd))).lintegral_prod_right' (ν := expMeasure 1)).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro v
      exact lintegral_lintegral_swap
        ((hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable)

private theorem measurable_intervalPayoff {Ω : Type*} [MeasurableSpace Ω]
    {a c d t V e W : Ω → ℝ}
    (ha : Measurable a) (hc : Measurable c) (hd : Measurable d) (ht : Measurable t)
    (hV : Measurable V) (he : Measurable e) (hW : Measurable W) :
    Measurable (fun ω => intervalPayoff (a ω) (c ω) (d ω) (t ω) (V ω) (e ω) (W ω)) :=
  ((hc.mul (hd.add (he.div ha))).exp.mul hW).ennreal_ofReal.ite
    (measurableSet_le he (ha.mul (ht.sub hd))) (((hc.mul ht).exp.mul hV).ennreal_ofReal)

omit [IsProbabilityMeasure P] in
private theorem exp_clock_pos (h : GridClock.Source p a n J E L P) (k : ℕ) :
    ∀ᵐ ω ∂P, 0 < E k ω := by
  have hexp : ∀ᵐ e ∂expMeasure 1, 0 < e := by
    have := isProbabilityMeasure_expMeasure (r := 1) one_pos
    apply (mem_ae_iff_prob_eq_one (measurableSet_Ioi (a := (0 : ℝ)))).mpr
    rw [BGW.Probability.expMeasure_Ioi_of_nonneg one_pos le_rfl]
    simp
  rw [← h.clock_law k] at hexp
  exact (ae_map_iff (h.measurable_clock k).aemeasurable measurableSet_Ioi).mp hexp

private theorem next_comparison (h : GridClock.Source p a n J E L P)
    (ha : ∀ j : ℕ+, 0 < a j) (hnn : ∀ j, 0 ≤ V j)
    (hrow : ∀ j > M, c < a j ∧ Integrable V (p j).toMeasure ∧
      (∫ y, V y ∂(p j).toMeasure) ≤ (1 - c / a j) * V j)
    {s t : ℝ} (hst : s ≤ t) (k : ℕ)
    (A : Set Θ) (hAm : MeasurableSet A)
    (htrace : ∃ C : Set (Prefix k), MeasurableSet C ∧ ∀ᵐ ω ∂P,
      s < times a J E (k + 1) ω →
        (ω ∈ A ↔ (states (J := J) k ω, holds (E := E) k ω) ∈ C)) :
    let f r i ω := localValue a J E c V M r ω i
    (∫⁻ ω in A, f t (k + 1) ω + f s k ω ∂P) ≤
      ∫⁻ ω in A, f t k ω + f s (k + 1) ω ∂P := by
  classical
  dsimp only
  obtain ⟨C, hC, htr⟩ := htrace
  let B : Set Θ := {ω | ω ∈ A ∧ active M J k ω ∧ times a J E k ω ≤ t ∧
    s < times a J E (k + 1) ω}
  have hB : MeasurableSet B := hAm.inter ((measurableSet_active h.chain.measurable k).inter
    ((measurableSet_le (measurable_times h.chain.measurable h.measurable_clock k)
      measurable_const).inter
      (measurableSet_lt measurable_const
        (measurable_times h.chain.measurable h.measurable_clock (k + 1)))))
  let f r i ω := localValue a J E c V M r ω i
  -- Compare the two increments using sums of nonnegative payoffs.
  let F₁ (ω : Θ) := f t (k + 1) ω + f s k ω
  let F₂ (ω : Θ) := f t k ω + f s (k + 1) ω
  change (∫⁻ ω in A, F₁ ω ∂P) ≤ ∫⁻ ω in A, F₂ ω ∂P
  rw [← Measure.restrict_inter_add_sdiff A hB, lintegral_add_measure, lintegral_add_measure]
  apply add_le_add
  · have hAB : A ∩ B = B := inter_eq_right.mpr (fun _ hw => hw.1)
    rw [hAB]
    let U₁ (ω : Θ) := f t (k + 1) ω
    let U₂ (ω : Θ) := statePayoff c V (J k ω) (max s (times a J E k ω))
    have hsame (ω : Θ) (hw : ω ∈ B) :
        F₂ ω = U₂ ω + f s k ω := by
      change f t k ω + f s (k + 1) ω = U₂ ω + f s k ω
      have ht₀ := localValue_at_time (c := c) (V := V) (M := M) ha hw.2.2.1
        (fun i hi => hw.2.1 i hi.le)
      by_cases hs : times a J E k ω ≤ s
      · have hs₀ := localValue_at_time (c := c) (V := V) (M := M) ha hs
          (fun i hi => hw.2.1 i hi.le)
        rw [show f s (k + 1) ω = statePayoff c V (J k ω) s by
          simp only [f, localValue, hw.2.1, hs, and_self, ite_true, not_le_of_gt hw.2.2.2,
            ite_false]]
        simp only [U₂, f] at ht₀ hs₀ ⊢
        rw [max_eq_left hs, ht₀, hs₀, add_comm]
      · have hss : f s (k + 1) ω = f s k ω := by
          simp only [f, localValue, not_and_of_not_right _ hs, ite_false]
        simp only [U₂, max_eq_right (le_of_not_ge hs)]
        rw [hss, show f t k ω = _ from ht₀]
    rw [setLIntegral_congr_fun hB hsame]
    have hfm r i := measurable_localValue (a := a) (c := c) (V := V) (M := M)
      h.chain.measurable h.measurable_clock r i
    rw [show F₁ = fun ω => U₁ ω + f s k ω from rfl, lintegral_add_right _ (hfm s k),
      lintegral_add_right _ (hfm s k)]
    apply add_le_add_left
    let D (z : States k) (v : Holds k) := prefixTime a k k (z, v)
    let Test (z : States k) (v : Holds k) (e : ℝ) : Prop :=
      (z, v) ∈ C ∧ (∀ i : Finset.Iic k, M < z i) ∧ D z v ≤ t ∧ a (last k z) * (s - D z v) < e
    let G₁ (u : (States k × ℕ+) × (Holds k × ℝ)) :=
      if Test u.1.1 u.2.1 u.2.2 then
        intervalPayoff (a (last k u.1.1)) c (D u.1.1 u.2.1) t
          (V (last k u.1.1)) u.2.2 (V u.1.2) else 0
    let G₂ (u : (States k × ℕ+) × (Holds k × ℝ)) :=
      if Test u.1.1 u.2.1 u.2.2 then
        statePayoff c V (last k u.1.1) (max s (D u.1.1 u.2.1)) else 0
    have hz : Measurable (fun u : (States k × ℕ+) × (Holds k × ℝ) => last k u.1.1) :=
      (measurable_of_countable (last k)).comp (measurable_fst.comp measurable_fst)
    have hd : Measurable (fun u : (States k × ℕ+) × (Holds k × ℝ) => D u.1.1 u.2.1) :=
      (measurable_prefixTime k k).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))
    have hrate := (measurable_of_countable (fun j : ℕ+ => a j)).comp hz
    have hV_z := (measurable_of_countable V).comp hz
    have htest : MeasurableSet {u : (States k × ℕ+) × (Holds k × ℝ) |
        Test u.1.1 u.2.1 u.2.2} := by
      refine (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)) hC).inter ?_
      have hact : MeasurableSet {u : (States k × ℕ+) × (Holds k × ℝ) |
          ∀ i : Finset.Iic k, M < u.1.1 i} :=
        measurableSet_setOfPred.mpr
          ((measurable_of_countable (fun z : States k => ∀ i, M < z i)).comp
            (measurable_fst.comp measurable_fst))
      refine hact.inter ?_
      exact (measurableSet_le hd measurable_const).inter
        (measurableSet_lt (hrate.mul (measurable_const.sub hd))
          (measurable_snd.comp measurable_snd))
    have hm₁ : Measurable G₁ :=
      (measurable_intervalPayoff hrate measurable_const hd measurable_const hV_z
        (measurable_snd.comp measurable_snd)
        ((measurable_of_countable V).comp (measurable_snd.comp measurable_fst))).ite
        htest measurable_const
    have hm₂ : Measurable G₂ :=
      (((((measurable_const.max hd).const_mul c).exp.mul hV_z).ennreal_ofReal)).ite
        htest measurable_const
    let data (ω : Θ) := ((states (J := J) k ω, J (k + 1) ω), (holds (E := E) k ω, E k ω))
    have hdata : ∀ᵐ ω ∂P, (B.indicator U₁ ω = G₁ (data ω)) ∧ (B.indicator U₂ ω = G₂ (data ω)) := by
      filter_upwards [htr, exp_clock_pos h k] with ω hw he
      have hd' : D (data ω).1.1 (data ω).2.1 = times a J E k ω := prefixTime_eq le_rfl ω
      have hlast : last k (data ω).1.1 = J k ω := rfl
      have htime : times a J E (k + 1) ω = times a J E k ω + E k ω / a (J k ω) := by
        rw [times, Finset.sum_range_succ, max_eq_right he.le]
        rfl
      have hearlier : a (J k ω) * (s - times a J E k ω) < E k ω ↔
          s < times a J E (k + 1) ω := by
        rw [htime, ← sub_lt_iff_lt_add', lt_div_iff₀ (ha _), mul_comm]
      have hcut : E k ω ≤ a (J k ω) * (t - times a J E k ω) ↔
          times a J E (k + 1) ω ≤ t := by
        rw [htime, ← le_sub_iff_add_le', div_le_iff₀ (ha _), mul_comm]
      have hact : (∀ i : Finset.Iic k, M < (data ω).1.1 i) ↔ active M J k ω :=
        ⟨fun h i hi => h ⟨i, Finset.mem_Iic.mpr hi⟩, fun h i => h i (Finset.mem_Iic.mp i.2)⟩
      have htest' : Test (data ω).1.1 (data ω).2.1 (data ω).2.2 ↔ ω ∈ B := by
        simp only [Test, hd', hlast, hact, data, hearlier, B, mem_ofPred_eq]
        exact ⟨fun ⟨hC, h₁, h₂, h₃⟩ => ⟨(hw h₃).mpr hC, h₁, h₂, h₃⟩,
          fun ⟨hA, h₁, h₂, h₃⟩ => ⟨(hw h₃).mp hA, h₁, h₂, h₃⟩⟩
      by_cases hBω : ω ∈ B
      · have ht := htest'.mpr hBω
        rw [indicator_of_mem hBω, indicator_of_mem hBω]
        constructor
        · rw [show G₁ (data ω) = _ from ite_eq_left ht, hd', hlast, intervalPayoff]
          simp only [U₁, f, localValue, hBω.2.1, hBω.2.2.1, and_self, ite_true, data, hcut,
            htime, statePayoff]
        · rw [show G₂ (data ω) = _ from ite_eq_left ht, hd', hlast]
      · simp only [G₁, G₂, htest'.not.mpr hBω, ite_false, indicator_of_notMem hBω, and_self]
    rw [← lintegral_indicator hB, ← lintegral_indicator hB,
      lintegral_congr_ae (hdata.mono fun _ hw => hw.1),
      lintegral_congr_ae (hdata.mono fun _ hw => hw.2),
      lintegral_grid_prefix_swap h ha k G₁ hm₁, lintegral_grid_prefix_swap h ha k G₂ hm₂]
    apply lintegral_mono
    intro z
    apply lintegral_mono
    intro v
    by_cases hpre : (z, v) ∈ C ∧ (∀ i : Finset.Iic k, M < z i) ∧ D z v ≤ t
    · obtain ⟨hcr, hvi, hvr⟩ := hrow (last k z) (hpre.2.1 ⟨k, by simp⟩)
      let I := Ioi (a (last k z) * (s - D z v))
      have hG₁ (y : ℕ+) (e : ℝ) : G₁ ((z, y), (v, e)) =
          I.indicator (fun e => intervalPayoff (a (last k z)) c (D z v) t
            (V (last k z)) e (V y)) e := by
        by_cases he : e ∈ I
        · rw [indicator_of_mem he]
          exact ite_eq_left ⟨hpre.1, hpre.2.1, hpre.2.2, he⟩
        · rw [indicator_of_notMem he]
          exact ite_eq_right (fun h => he h.2.2.2)
      have hG₂ (y : ℕ+) (e : ℝ) : G₂ ((z, y), (v, e)) =
          I.indicator (fun _ => statePayoff c V (last k z) (max s (D z v))) e := by
        by_cases he : e ∈ I
        · rw [indicator_of_mem he]
          exact ite_eq_left ⟨hpre.1, hpre.2.1, hpre.2.2, he⟩
        · rw [indicator_of_notMem he]
          exact ite_eq_right (fun h => he h.2.2.2)
      simp_rw [hG₁, hG₂]
      let W := ∫ y, V y ∂(p (last k z)).toMeasure
      have hh (e : ℝ) : (∫⁻ y, I.indicator
          (fun e => intervalPayoff (a (last k z)) c (D z v) t (V (last k z)) e (V y)) e
          ∂(p (last k z)).toMeasure) =
          I.indicator
            (fun e => intervalPayoff (a (last k z)) c (D z v) t (V (last k z)) e W) e := by
        by_cases he : e ∈ I
        · simpa only [indicator_of_mem he, W] using row_intervalPayoff hvi hnn
            (a (last k z)) c (D z v) t (V (last k z)) e
        · simp only [indicator_of_notMem he, lintegral_zero]
      rw [lintegral_congr hh]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [lintegral_indicator (show MeasurableSet I from measurableSet_Ioi),
        lintegral_indicator (show MeasurableSet I from measurableSet_Ioi), setLIntegral_const]
      exact intervalPayoff_bound (ha _) hcr hst hpre.2.2 (hnn _)
        (integral_nonneg hnn) hvr
    · have hnot (e : ℝ) : ¬ Test z v e := fun h => hpre ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [G₁, G₂, hnot, ite_false, lintegral_zero, le_rfl]
  · apply le_of_eq
    apply setLIntegral_congr_fun (hAm.diff hB)
    intro ω hω
    have hnot : ¬ (active M J k ω ∧ times a J E k ω ≤ t ∧ s < times a J E (k + 1) ω) :=
      fun hh => hω.2 ⟨hω.1, hh⟩
    by_cases ht : active M J k ω ∧ times a J E k ω ≤ t
    · have hts : times a J E (k + 1) ω ≤ s := le_of_not_gt (fun h => hnot ⟨ht.1, ht.2, h⟩)
      have hs : times a J E k ω ≤ s := (times_mono ha ω (Nat.le_succ k)).trans hts
      have ht₀ := localValue_at_time (c := c) (V := V) (M := M) ha ht.2
        (fun i hi => ht.1 i hi.le)
      have hs₀ := localValue_at_time (c := c) (V := V) (M := M) ha hs
        (fun i hi => ht.1 i hi.le)
      simp only [F₁, F₂, f, localValue, ht, hs, and_self, ite_true, hts, hts.trans hst]
      rw [ht₀, hs₀, add_comm]
    · have hs : ¬(active M J k ω ∧ times a J E k ω ≤ s) :=
        fun h => ht ⟨h.1, h.2.trans hst⟩
      simp only [F₁, F₂, f, localValue, ht, hs, ite_false]

end Comparison

section PathLimit

variable {Θ : Type*} {J : ℕ → Θ → ℕ+} {E : ℕ → Θ → ℝ} {a : ℕ → ℝ}
variable {L : ℝ≥0 → Θ → EReal} {n M : ℕ+}

private theorem times_strict (ha : ∀ j : ℕ+, 0 < a j) {ω : Θ} (hE : ∀ i, 0 < E i ω) :
    StrictMono (fun k => times a J E k ω) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [times, times, Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (div_pos ((hE k).trans_le (le_max_right _ _)) (ha _))

private theorem holding_eval (ha : ∀ j : ℕ+, 0 < a j) {ω : Θ}
    (hf : GridClock.Follows a n (fun i => J i ω) (fun i => E i ω) (fun r => L r ω))
    {u : ℝ≥0} {k : ℕ} (hl : times a J E k ω ≤ u) (hr : (u : ℝ) < times a J E (k + 1) ω) :
    L u ω = (GridClock.state n (J k ω) : EReal) := by
  apply (hf u).1 k
  · rw [jumpTimes_eq ha, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hl
  · rw [jumpTimes_eq ha, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg u.prop).mpr hr

private theorem low_lattice (n M j : ℕ+) :
    InLow n M (GridClock.state n j : EReal) ↔ j ≤ M := by
  simp only [InLow, EReal.toReal_coe, GridClock.exp_state]
  rw [mul_comm, div_mul_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]
  constructor
  · intro h
    exact_mod_cast h.2
  · intro h
    exact ⟨by simp, by exact_mod_cast h⟩

private theorem before_finite_time {ω : Θ} (ha : ∀ j : ℕ+, 0 < a j) {u : ℝ≥0} {k : ℕ}
    (hk : (u : ℝ) < times a J E k ω) :
    ∃ i < k, times a J E i ω ≤ u ∧ (u : ℝ) < times a J E (i + 1) ω := by
  classical
  have he : ∃ i, (u : ℝ) < times a J E (i + 1) ω := by
    refine ⟨k, hk.trans_le (times_mono ha ω (Nat.le_succ k))⟩
  let i := Nat.find he
  have hi : i < k := by
    cases k with
    | zero => exact (lt_irrefl _ (hk.trans_le (by simp [times]))).elim
    | succ k => exact Nat.lt_succ_of_le (Nat.find_min' he hk)
  refine ⟨i, hi, ?_, Nat.find_spec he⟩
  cases hi' : i with
  | zero => simp [times]
  | succ j =>
    exact le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega))

private theorem localValue_eventually {ω : Θ} (ha : ∀ j : ℕ+, 0 < a j)
    (hE : ∀ i, 0 < E i ω) (c β : ℝ)
    (hf : GridClock.Follows a n (fun i => J i ω) (fun i => E i ω) (fun r => L r ω))
    (t : ℝ≥0) (ht : ∃ k, (t : ℝ) < times a J E k ω) :
    let V (j : ℕ+) := Real.exp (β * GridClock.state n j)
    let u := (min (t : ℝ≥0∞) (entranceTime n M fun s => L s ω)).toNNReal
    ∀ᶠ k in atTop, localValue a J E c V M t ω k =
      ENNReal.ofReal (Real.exp (β * (L u ω).toReal + c * u)) := by
  classical
  dsimp only
  obtain ⟨k, hk⟩ := ht
  obtain ⟨i, hi, hil, hir⟩ := before_finite_time ha hk
  let V (j : ℕ+) := Real.exp (β * GridClock.state n j)
  have hre (u : ℝ≥0) (j : ℕ+) (h : L u ω = (GridClock.state n j : EReal)) :
      ENNReal.ofReal (Real.exp (β * (L u ω).toReal + c * u)) = statePayoff c V j u := by
    rw [h, EReal.toReal_coe, add_comm, Real.exp_add]
    rfl
  by_cases h : ∃ j ≤ i, J j ω ≤ M
  · let h' : ∃ j, J j ω ≤ M := by
      obtain ⟨j, _, hj⟩ := h
      exact ⟨j, hj⟩
    let j := Nat.find h'
    have hji : j ≤ i := by
      obtain ⟨l, hl, hlow⟩ := h
      exact (Nat.find_min' h' hlow).trans hl
    have hl : J j ω ≤ M := Nat.find_spec h'
    have hbefore (l : ℕ) (hl : l < j) : M < J l ω := lt_of_not_ge (Nat.find_min h' hl)
    let v : ℝ≥0 := ⟨times a J E j ω, times_nonneg ha j ω⟩
    have hv : v ≤ t := (times_mono ha ω hji).trans hil
    have hval : L v ω = (GridClock.state n (J j ω) : EReal) :=
      holding_eval ha hf le_rfl (times_strict ha hE (Nat.lt_succ_self j))
    have hentrance : entranceTime n M (fun s => L s ω) = (v : ℝ≥0∞) := by
      apply le_antisymm
      · apply (iInf_le _ v).trans
        apply iInf_le
        change InLow n M (L v ω)
        rw [hval, low_lattice]
        exact hl
      · apply le_iInf
        intro u
        apply le_iInf
        intro hu
        by_contra! hlt
        obtain ⟨l, hlj, hll, hlr⟩ := before_finite_time ha (ENNReal.coe_lt_coe.mp hlt)
        have hv₀ := holding_eval ha hf hll hlr
        change InLow n M (L u ω) at hu
        rw [hv₀, low_lattice] at hu
        exact (hbefore l hlj).not_ge hu
    rw [hentrance, min_eq_right (ENNReal.coe_le_coe.mpr hv), ENNReal.toNNReal_coe, hre v _ hval]
    apply eventually_atTop.mpr
    refine ⟨j, fun l hlj => ?_⟩
    change localValue a J E c V M t ω l = _
    rw [localValue_stable (k := j) (fun m hm hact => (hact.1 j hm).not_ge hl) l hlj]
    exact localValue_at_time ha hv hbefore
  · have hh (j : ℕ) (hj : j ≤ i) : M < J j ω := lt_of_not_ge (fun hj' => h ⟨j, hj, hj'⟩)
    have hentrance : (t : ℝ≥0∞) ≤ entranceTime n M (fun s => L s ω) := by
      apply le_iInf
      intro u
      apply le_iInf
      intro hu
      by_contra! hlt
      have hut : u < t := ENNReal.coe_lt_coe.mp hlt
      obtain ⟨j, hji, hjl, hjr⟩ := before_finite_time ha
        ((show (u : ℝ) < (t : ℝ) from hut).trans hir)
      have hv₀ := holding_eval ha hf hjl hjr
      change InLow n M (L u ω) at hu
      rw [hv₀, low_lattice] at hu
      exact (hh j (Nat.le_of_lt_succ hji)).not_ge hu
    rw [min_eq_left hentrance, ENNReal.toNNReal_coe, hre t _ (holding_eval ha hf hil hir)]
    apply eventually_atTop.mpr
    refine ⟨i + 1, fun l hli => ?_⟩
    rw [localValue_stable (k := i + 1)
      (fun m hm hact => (hir.trans_le (times_mono ha ω hm)).not_ge hact.2) l hli]
    simp only [localValue, show active M J i ω from hh, hil, and_self, ite_true, hir.not_ge,
      ite_false]
    rfl

end PathLimit

section LocalizationIntegrals

variable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} [IsProbabilityMeasure P]
variable {J : ℕ → Θ → ℕ+} {E : ℕ → Θ → ℝ} {a : ℕ → ℝ} {p : ℕ+ → PMF ℕ+}
variable {n M : ℕ+} {L : ℝ≥0 → Θ → EReal} {c : ℝ} {V : ℕ+ → ℝ}

private def HasPrefixTrace (P : Measure Θ) (a : ℕ → ℝ) (J : ℕ → Θ → ℕ+) (E : ℕ → Θ → ℝ)
    (s : ℝ) (A : Set Θ) : Prop :=
  ∀ k, ∃ C : Set (Prefix k), MeasurableSet C ∧ ∀ᵐ ω ∂P,
    s < times a J E (k + 1) ω →
      (ω ∈ A ↔ (states (J := J) k ω, holds (E := E) k ω) ∈ C)

omit [IsProbabilityMeasure P] in
private theorem trace_univ (s : ℝ) : HasPrefixTrace P a J E s univ :=
  fun _ => ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ _ => by simp⟩

omit [IsProbabilityMeasure P] in
private theorem trace_inter {s : ℝ} {A B : Set Θ}
    (hA : HasPrefixTrace P a J E s A) (hB : HasPrefixTrace P a J E s B) :
    HasPrefixTrace P a J E s (A ∩ B) := by
  intro k
  obtain ⟨C, hC, hCae⟩ := hA k
  obtain ⟨D, hD, hDae⟩ := hB k
  refine ⟨C ∩ D, hC.inter hD, ?_⟩
  filter_upwards [hCae, hDae] with ω hw₁ hw₂ hs
  exact and_congr (hw₁ hs) (hw₂ hs)

omit [IsProbabilityMeasure P] in
private theorem trace_ring (ha : ∀ j : ℕ+, 0 < a j) (s : ℝ) (m : ℕ) :
    HasPrefixTrace P a J E s {ω | s < times a J E m ω} := by
  intro k
  by_cases h : m ≤ k
  · refine ⟨{v | s < prefixTime a k m v},
      measurableSet_lt measurable_const (measurable_prefixTime k m), ?_⟩
    exact ae_of_all _ fun ω _ => by simp only [mem_ofPred_eq, prefixTime_eq h ω]
  · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun ω hω => ?_⟩
    exact iff_of_true (hω.trans_le (times_mono ha ω (by omega))) (mem_univ _)

private theorem local_lintegral_bounds (h : GridClock.Source p a n J E L P)
    (ha : ∀ j : ℕ+, 0 < a j) (hnn : ∀ j, 0 ≤ V j)
    (hrow : ∀ j > M, c < a j ∧ Integrable V (p j).toMeasure ∧
      (∫ y, V y ∂(p j).toMeasure) ≤ (1 - c / a j) * V j) :
    let F r k ω := localValue a J E c V M r ω k
    (∀ t ≥ 0, ∀ k, (∫⁻ ω, F t k ω ∂P) ≤ ENNReal.ofReal (V n)) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ A : Set Θ, MeasurableSet A →
      HasPrefixTrace P a J E s A → ∀ k,
      (∫⁻ ω in A, F t k ω ∂P) ≤ ∫⁻ ω in A, F s k ω ∂P := by
  let F r k ω := localValue a J E c V M r ω k
  have hm r k : Measurable (F r k) :=
    measurable_localValue h.chain.measurable h.measurable_clock r k
  have hzero (k : ℕ) : (∫⁻ ω, F 0 k ω ∂P) = ENNReal.ofReal (V n) := by
    calc
      _ = ∫⁻ _ : Θ, ENNReal.ofReal (V n) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [exp_clock_pos h 0, h.chain.start] with ω he hj
        exact (localValue_zero_time ha he k).trans (congrArg (fun j => ENNReal.ofReal (V j)) hj)
      _ = _ := by simp
  have hbound t (ht : 0 ≤ t) (k : ℕ) : (∫⁻ ω, F t k ω ∂P) ≤ ENNReal.ofReal (V n) := by
    induction k with
    | zero => exact (hzero 0).le
    | succ k ih =>
      have hh := next_comparison h ha hnn hrow ht k univ MeasurableSet.univ (trace_univ 0 k)
      change (∫⁻ ω in univ, F t (k + 1) ω + F 0 k ω ∂P) ≤
        ∫⁻ ω in univ, F t k ω + F 0 (k + 1) ω ∂P at hh
      rw [Measure.restrict_univ, lintegral_add_right _ (hm 0 k),
        lintegral_add_right _ (hm 0 (k + 1)), hzero, hzero] at hh
      exact (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hh).trans ih
  refine ⟨hbound, fun s t hs hst A hA hT k => ?_⟩
  change (∫⁻ ω in A, F t k ω ∂P) ≤ ∫⁻ ω in A, F s k ω ∂P
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := next_comparison h ha hnn hrow hst k A hA (hT k)
    change (∫⁻ ω in A, F t (k + 1) ω + F s k ω ∂P) ≤
        ∫⁻ ω in A, F t k ω + F s (k + 1) ω ∂P at hh
    rw [lintegral_add_right _ (hm s k), lintegral_add_right _ (hm s (k + 1))] at hh
    have hfin : (∫⁻ ω in A, F s k ω ∂P) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (hbound s hs k))
    apply ENNReal.le_of_add_le_add_right hfin
    exact hh.trans ((add_le_add_left ih _).trans_eq (add_comm _ _))

end LocalizationIntegrals

private theorem lintegral_le_of_eventuallyEq {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} {F : ℕ → Θ → ℝ≥0∞} {f : Θ → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ k, Measurable (F k))
    (hf : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, F k ω = f ω)
    (hB : ∀ᶠ k in atTop, (∫⁻ ω, F k ω ∂P) ≤ B) :
    (∫⁻ ω, f ω ∂P) ≤ B := by
  have hlim : (fun ω => liminf (fun i => F i ω) atTop) =ᵐ[P] f := by
    filter_upwards [hf] with ω hω
    exact (liminf_congr hω).trans (liminf_const _)
  rw [← lintegral_congr_ae hlim, ← liminf_const (f := (atTop : Filter ℕ)) B]
  exact (lintegral_liminf_le hm).trans (liminf_le_liminf hB
    (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
    (isBoundedUnder_const (r := (· ≤ ·)).isCoboundedUnder_flip))

section Main

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
  {ξ : ℝ≥0 → Ω' → ℝ}

/-- The exponentially weighted power of the jump process stopped on entrance is a
supermartingale in its raw coordinate filtration. -/
theorem corollary4_4_proof : Corollary4_4 p a Pi b σ γ μ X ν ξ := by
  intro hsetting _ _ _ _ _ β _ _ M _ c _ hM n Θ _ P _ L hL
  let ℱ := pathFiltration L hL.measurable
  let Y (t : ℝ≥0) (ω : Θ) :=
    let u := (min (t : ℝ≥0∞) (entranceTime n M fun s => L s ω)).toNNReal
    Real.exp (β * (L u ω).toReal + c * u)
  have had : StronglyAdapted ℱ Y := stronglyAdapted_stoppedExp hL n M β c
  have ha (j : ℕ+) : 0 < a j := hsetting.scale.pos j j.pos
  obtain ⟨_, J, E, h, hnon⟩ :=
    grid_nonexplosion hsetting.scale hsetting.levyMeasure hsetting.a1 hsetting.a2 hL
  let V (j : ℕ+) := Real.exp (β * GridClock.state n j)
  have hnn (j : ℕ+) : 0 ≤ V j := (Real.exp_pos _).le
  have hrow (j : ℕ+) (hj : M < j) : c < a j ∧ Integrable V (p j).toMeasure ∧
      (∫ y, V y ∂(p j).toMeasure) ≤ (1 - c / a j) * V j := by
    obtain ⟨hint, hle⟩ := row_drift n j (ha j) (hM j hj.le).1 (hM j hj.le).2
    have hpos : 0 < ∫ y, V y ∂(p j).toMeasure := integral_exp_pos hint
    have hfac : 0 < 1 - c / a j := by
      by_contra! hfac
      exact hpos.not_ge (hle.trans (mul_nonpos_of_nonpos_of_nonneg hfac (hnn j)))
    exact ⟨(div_lt_iff₀ (ha j)).mp (by linarith) |>.trans_eq (one_mul _), hint, hle⟩
  let Z (t : ℝ≥0) (k : ℕ) (ω : Θ) := localValue a J E c V M t ω k
  let F (t : ℝ≥0) (ω : Θ) := ENNReal.ofReal (Y t ω)
  have hZm t k : Measurable (Z t k) :=
    measurable_localValue h.chain.measurable h.measurable_clock t k
  have hFm t : Measurable (F t) := ((had t).mono (ℱ.le t)).measurable.ennreal_ofReal
  have hnon' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ k, (t : ℝ) < times a J E k ω := by
    filter_upwards [hnon] with ω hw t
    obtain ⟨k, hk⟩ := hw t
    rw [jumpTimes_eq ha, ← ENNReal.ofReal_coe_nnreal] at hk
    exact ⟨k + 1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.prop).mp hk⟩
  have hclocks : ∀ᵐ ω ∂P, ∀ k, 0 < E k ω := ae_all_iff.mpr (exp_clock_pos h)
  have hZ t : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Z t k ω = F t ω := by
    filter_upwards [hclocks, h.follows, hnon'] with ω he hf ht
    exact localValue_eventually ha he c β hf t (ht t)
  obtain ⟨hbound, hset⟩ := local_lintegral_bounds h ha hnn hrow
  have hint t : Integrable (Y t) P := by
    have hf : (∫⁻ ω, F t ω ∂P) ≤ ENNReal.ofReal (V n) :=
      lintegral_le_of_eventuallyEq (hZm t) (hZ t)
        (Eventually.of_forall (hbound t t.prop))
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((had t).mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.exp_pos _).le)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  suffices Submartingale (-Y) ℱ P by simpa only [neg_neg] using this.neg
  apply submartingale_of_setIntegral_le had.neg (fun t => (hint t).neg)
  intro s t hst A hA
  change (∫ ω in A, -Y s ω ∂P) ≤ ∫ ω in A, -Y t ω ∂P
  rw [integral_neg, integral_neg, neg_le_neg_iff]
  have hAA : MeasurableSet A := ℱ.le s _ hA
  have hT : HasPrefixTrace P a J E s A := event_prefix ha hL.measurable h.follows hA
  -- On each of these events the earlier payoff has stabilized by ring m.
  let C (m : ℕ) := A ∩ {ω | (s : ℝ) < times a J E m ω}
  have hC (m : ℕ) : MeasurableSet (C m) := hAA.inter (measurableSet_lt
    measurable_const (measurable_times h.chain.measurable h.measurable_clock m))
  have hlocal (m : ℕ) :
      (∫⁻ ω in C m, F t ω ∂P) ≤ ∫⁻ ω in A, F s ω ∂P := by
    apply lintegral_le_of_eventuallyEq (hZm t) (ae_restrict_of_ae (hZ t))
    refine eventually_atTop.mpr ⟨m, fun k hk => ?_⟩
    have hh := hset s t s.prop hst (C m) (hC m) (trace_inter hT (trace_ring ha s m)) k
    change (∫⁻ ω in C m, Z t k ω ∂P) ≤ ∫⁻ ω in C m, Z s k ω ∂P at hh
    have he : Z s k =ᵐ[P.restrict (C m)] F s :=
      (ae_restrict_iff' (hC m)).mpr ((hZ s).mono fun ω hω hw => by
        have hstab (i : ℕ) (hi : m ≤ i) : Z s i ω = Z s m ω :=
          localValue_stable (fun j hj hact =>
            (hw.2.trans_le (times_mono ha ω hj)).not_ge hact.2) i hi
        obtain ⟨l, hl, hle⟩ := ((eventually_ge_atTop m).and hω).exists
        exact (hstab k hk).trans ((hstab l hl).symm.trans hle))
    rw [lintegral_congr_ae he] at hh
    exact hh.trans (lintegral_mono' (Measure.restrict_mono_set _ inter_subset_left) le_rfl)
  have hfin : (∫⁻ ω in A, F t ω ∂P) ≤ ∫⁻ ω in A, F s ω ∂P := by
    rw [← lintegral_indicator hAA]
    apply lintegral_le_of_eventuallyEq (fun m => (hFm t).indicator (hC m))
    · filter_upwards [hnon'] with ω hw
      obtain ⟨m, hm⟩ := hw s
      apply eventually_atTop.mpr
      refine ⟨m, fun k hk => ?_⟩
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, indicator_of_mem
          (show ω ∈ C k from ⟨hω, hm.trans_le (times_mono ha ω hk)⟩)]
      · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ C k from fun h => hω h.1)]
    · exact Eventually.of_forall fun m => by rw [lintegral_indicator (hC m)]; exact hlocal m
  have hY₀ (r : ℝ≥0) : 0 ≤ᵐ[P.restrict A] Y r := ae_of_all _ fun _ => (Real.exp_pos _).le
  dsimp only [F] at hfin
  rw [← ofReal_integral_eq_lintegral_ofReal (hint t).integrableOn (hY₀ t),
    ← ofReal_integral_eq_lintegral_ofReal (hint s).integrableOn (hY₀ s)] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hY₀ s))).mp hfin

end Main

end SelfSimilarMarkovChains.Corollary4_4
