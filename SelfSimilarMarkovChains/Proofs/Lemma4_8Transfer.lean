/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorptionTimeConvergence
public import SelfSimilarMarkovChains.Bridges.Clock
public import SelfSimilarMarkovChains.Convergence.Diagonal

/-!
# Joint convergence of paths and of a scalar above their exponential clocks

Let random paths converge in law on compact intervals, and let nonnegative scalars dominate, up to
vanishing errors, the exponential clocks of the paths at every fixed time. If the Laplace transform
at `1` of the scalars is asymptotically at least that of the exponential integral of the limit path,
then the scalars are close to the clocks at large times, and the paths and the scalars converge
jointly to the limit path and its exponential integral.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal
open BGW.Skorokhod BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains.Lemma4_8

section Integrals

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]

/-- Convergence in law gives convergence of the integrals of a bounded continuous function. -/
theorem tendsto_integral_comp_of_tendsto_map {X : ∀ n, Ω n → E} {X' : Ω' → E}
    (hX : ∀ n, Measurable (X n)) (hX' : Measurable X')
    (h : Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n)) (X n))
      atTop (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') X')))
    {φ : E → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Tendsto (fun n => ∫ ω, φ (X n ω) ∂μ n) atTop (𝓝 (∫ ω, φ (X' ω) ∂ν)) := by
  let F : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F
  change Tendsto (fun n => ∫ x, φ x ∂(μ n).map (X n)) atTop (𝓝 (∫ x, φ x ∂ν.map X')) at hlim
  rw [integral_map hX'.aemeasurable hφ.measurable.aestronglyMeasurable] at hlim
  exact hlim.congr fun n => integral_map (hX n).aemeasurable hφ.measurable.aestronglyMeasurable

/-- For uniformly bounded random variables, convergence in law gives convergence of the means. -/
theorem tendsto_integral_of_tendsto_map {f : ∀ n, Ω n → ℝ} {g : Ω' → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n)) (f n))
      atTop (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') g)))
    {C : ℝ} (hfC : ∀ n ω, |f n ω| ≤ C) (hgC : ∀ ω, |g ω| ≤ C) :
    Tendsto (fun n => ∫ ω, f n ω ∂μ n) atTop (𝓝 (∫ ω, g ω ∂ν)) := by
  let φ (x : ℝ) : ℝ := max (-|C|) (min |C| x)
  have hφ : Continuous φ := continuous_const.max (continuous_const.min continuous_id)
  have hφC (x : ℝ) : |φ x| ≤ |C| := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
  have heq {x : ℝ} (hx : |x| ≤ C) : φ x = x := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hx.trans (le_abs_self C))
    change max (-|C|) (min |C| x) = x
    rw [min_eq_right hr, max_eq_right hl]
  simpa only [heq (hfC _ _), heq (hgC _)] using
    tendsto_integral_comp_of_tendsto_map hf hg h hφ hφC

end Integrals

/-- A finite lifetime is the limit of the exponential clock along the integers. -/
theorem tendsto_exponentialClock_lifetime (γ : ℝ) (x : DLoc) (h : lifetime γ x.1 ≠ ⊤) :
    Tendsto (fun k : ℕ => exponentialClock γ x.1 k) atTop (𝓝 (lifetime γ x.1).toReal) := by
  have h1 : Tendsto (clock γ x.1) atTop (𝓝 (lifetime γ x.1)) := by
    rw [lifetime_eq_iSup_clock x.2]
    exact tendsto_atTop_iSup (monotone_clock x.2 γ)
  have h2 := (ENNReal.tendsto_toReal h).comp
    (h1.comp (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop))
  refine h2.congr fun k => ?_
  change (clock γ x.1 k).toReal = _
  rw [clock_eq_ofReal_exponentialClock x.2, ENNReal.toReal_ofReal (exponentialClock_nonneg _ _ _)]

private theorem exp_neg_sub_exp_neg_le {s t ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : t ≤ s + ε) :
    Real.exp (-s) - Real.exp (-t) ≤ ε := by
  have h1 : Real.exp (-s) * Real.exp (-ε) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : Real.exp (-s) * (1 - ε) ≤ Real.exp (-t) :=
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1
  nlinarith [Real.exp_pos (-s)]

private theorem abs_exp_neg_le_one {s : ℝ} (hs : 0 ≤ s) : |Real.exp (-s)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- The exponential of the opposite of a nonnegative random variable is integrable. -/
theorem integrable_exp_neg {W : Type*} [MeasurableSpace W] {m : Measure W}
    [IsProbabilityMeasure m] {s : W → ℝ} (hs : Measurable s) (hs0 : ∀ ω, 0 ≤ s ω) :
    Integrable (fun ω => Real.exp (-s ω)) m :=
  Integrable.of_bound hs.neg.exp.aestronglyMeasurable 1
    (ae_of_all _ fun ω => abs_exp_neg_le_one (hs0 ω))

section Transfer

variable {γ : ℝ} {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {Y : ∀ n, Ω n → DLoc} {Z : Ω' → DLoc} {S : ∀ n, Ω n → ℝ} {G : ∀ n, Set (Ω n)}

private theorem measurable_clock_dloc {W : Type*} [MeasurableSpace W] {X : W → DLoc}
    (hX : Measurable X) (T : ℝ≥0) : Measurable fun ω => exponentialClock γ (X ω).1 T := by
  simpa only [Function.comp_def, exponentialClockOn_restrict] using
    (measurable_exponentialClockOn γ T).comp ((DLoc.measurable_restrict T).comp hX)

omit [∀ n, IsProbabilityMeasure (μ n)] in
private theorem limsup_measure_compl_eq_zero (hG : ∀ n, μ n (G n)ᶜ = 0) :
    Tendsto (fun _ : ℕ => limsup (fun n : ℕ+ => μ n (G n)ᶜ) atTop) atTop (𝓝 0) := by
  simp only [hG, limsup_const]
  exact tendsto_const_nhds

private theorem tendsto_defect (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hS : ∀ n, Measurable (S n)) (hS0 : ∀ n ω, 0 ≤ S n ω) (hG : ∀ n, μ n (G n)ᶜ = 0) (T : ℝ≥0)
    (hconv : Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (Y n ω))) atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω)))))
    (hdom : ∀ (n : ℕ → ℕ+) (z : ∀ j, Ω (n j)) (x : DLoc), Tendsto n atTop atTop →
      (∀ j, z j ∈ G (n j)) →
      Tendsto (fun j => DLoc.restrict T (Y (n j) (z j))) atTop (𝓝 (DLoc.restrict T x)) →
      ∀ ε > 0, ∀ᶠ j in atTop,
        exponentialClock γ (Y (n j) (z j)).1 T ≤ S (n j) (z j) + ε) :
    Tendsto (fun n => ∫ ω, max 0 (Real.exp (-S n ω) -
      Real.exp (-exponentialClock γ (Y n ω).1 T)) ∂μ n) atTop (𝓝 0) := by
  let f (n : ℕ+) (ω : Ω n) : ℝ :=
    max 0 (Real.exp (-S n ω) - Real.exp (-exponentialClock γ (Y n ω).1 T))
  have hf (n : ℕ+) : Measurable (f n) :=
    measurable_const.max ((hS n).neg.exp.sub (measurable_clock_dloc (hY n) T).neg.exp)
  have hf0 (n : ℕ+) (ω : Ω n) : 0 ≤ f n ω := le_max_left _ _
  have hf1 (n : ℕ+) (ω : Ω n) : |f n ω| ≤ 1 := by
    rw [abs_of_nonneg (hf0 n ω)]
    refine max_le zero_le_one ?_
    have h1 : Real.exp (-S n ω) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hS0 n ω])
    linarith [Real.exp_pos (-exponentialClock γ (Y n ω).1 T)]
  have hweak := tendsto_law_of_diagonal_closed (μ := μ) (ν := ν)
    (fun (_ : ℕ) n ω => DLoc.restrict T (Y n ω)) (fun _ ω => DLoc.restrict T (Z ω))
    f (fun _ => 0) (fun _ => G) (fun _ n => (DLoc.measurable_restrict T).comp (hY n))
    (fun _ => (DLoc.measurable_restrict T).comp hZ) hf measurable_const (fun _ => hconv)
    (limsup_measure_compl_eq_zero hG) (ae_of_all _ fun w k n z hk hkn hz hd => ?_)
  · simpa using tendsto_integral_of_tendsto_map hf measurable_const hweak hf1 (by simp)
  · have hn : Tendsto n atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [tendsto_atTop.1 hk (b : ℕ)] with j hj
      exact (lt_of_le_of_lt hj (hkn j)).le
    have h := hdom n z (Z w) hn hz (tendsto_iff_dist_tendsto_zero.mpr hd)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 _ _)]
    exact (max_le (half_pos hε).le
      (exp_neg_sub_exp_neg_le (hS0 _ _) (half_pos hε).le hj)).trans_lt (half_lt_self hε)

/-- Joint convergence in law of paths and of scalars that dominate their exponential clocks, from
compact convergence of the paths and an asymptotic lower bound on the Laplace transform of the
scalars at `1`. -/
theorem tendstoInLawJoint_of_clock_le (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hS : ∀ n, Measurable (S n)) (hS0 : ∀ n ω, 0 ≤ S n ω) (hG : ∀ n, μ n (G n)ᶜ = 0)
    (hfin : ∀ᵐ ω ∂ν, lifetime γ (Z ω).1 ≠ ⊤)
    (hconv : ∀ T : ℝ≥0, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (Y n ω))) atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω)))))
    (hdom : ∀ (T : ℝ≥0) (n : ℕ → ℕ+) (z : ∀ j, Ω (n j)) (x : DLoc), Tendsto n atTop atTop →
      (∀ j, z j ∈ G (n j)) →
      Tendsto (fun j => DLoc.restrict T (Y (n j) (z j))) atTop (𝓝 (DLoc.restrict T x)) →
      ∀ ε > 0, ∀ᶠ j in atTop,
        exponentialClock γ (Y (n j) (z j)).1 T ≤ S (n j) (z j) + ε)
    {c : ℕ+ → ℝ}
    (hc : Tendsto c atTop (𝓝 (∫ ω, Real.exp (-(lifetime γ (Z ω).1).toReal) ∂ν)))
    (hcS : ∀ᶠ n in atTop, c n ≤ ∫ ω, Real.exp (-S n ω) ∂μ n) :
    TendstoInLawJoint atTop μ (fun n ω => (Y n ω).1) S ν (fun ω => (Z ω).1)
      fun ω => (lifetime γ (Z ω).1).toReal := by
  let A (k : ℕ) (n : ℕ+) (ω : Ω n) : ℝ := exponentialClock γ (Y n ω).1 k
  let B (k : ℕ) (ω : Ω') : ℝ := exponentialClock γ (Z ω).1 k
  let R (ω : Ω') : ℝ := (lifetime γ (Z ω).1).toReal
  have hA0 (k : ℕ) (n : ℕ+) (ω : Ω n) : 0 ≤ A k n ω := exponentialClock_nonneg _ _ _
  have hAm (k : ℕ) (n : ℕ+) : Measurable (A k n) := measurable_clock_dloc (hY n) k
  have hBm (k : ℕ) : Measurable (B k) := measurable_clock_dloc hZ k
  have hR : Measurable R := (measurable_lifetime (fun ω => (Z ω).2)
    (fun u => (DLoc.measurable_eval u).comp hZ) γ).ennreal_toReal
  have hB : ∀ᵐ ω ∂ν, Tendsto (fun k => B k ω) atTop (𝓝 (R ω)) := by
    filter_upwards [hfin] with ω hω
    exact tendsto_exponentialClock_lifetime γ (Z ω) hω
  -- The gap between the Laplace transforms of the clock at `k` and of the limit.
  let e (k : ℕ) : ℝ := (∫ ω, Real.exp (-B k ω) ∂ν) - ∫ ω, Real.exp (-R ω) ∂ν
  have he : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun k => ∫ ω, Real.exp (-B k ω) ∂ν) atTop
        (𝓝 (∫ ω, Real.exp (-R ω) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun k => (hBm k).neg.exp.aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun ω => ?_) ?_
      · exact abs_exp_neg_le_one (exponentialClock_nonneg _ _ _)
      · filter_upwards [hB] with ω hω
        exact (Real.continuous_exp.tendsto _).comp hω.neg
    simpa only [sub_self] using h.sub_const (∫ ω, Real.exp (-R ω) ∂ν)
  let δ (k : ℕ) : ℝ := √(|e k| + 1 / ((k : ℝ) + 1))
  have hδ0 (k : ℕ) : 0 < δ k := Real.sqrt_pos.mpr (by positivity)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := he.abs.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [δ, Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h
  let d (k : ℕ) (n : ℕ+) (ω : Ω n) : ℝ := |Real.exp (-A k n ω) - Real.exp (-S n ω)|
  have hdm (k : ℕ) (n : ℕ+) : Measurable (d k n) :=
    continuous_abs.measurable.comp ((hAm k n).neg.exp.sub (hS n).neg.exp)
  have hlap (k : ℕ) : Tendsto (fun n => ∫ ω, Real.exp (-A k n ω) ∂μ n) atTop
      (𝓝 (∫ ω, Real.exp (-B k ω) ∂ν)) := by
    have h := tendsto_integral_comp_of_tendsto_map
      (fun n => (DLoc.measurable_restrict (k : ℝ≥0)).comp (hY n))
      ((DLoc.measurable_restrict (k : ℝ≥0)).comp hZ) (hconv k)
      (φ := fun x => Real.exp (-exponentialClockOn γ (k : ℝ≥0) x))
      (Real.continuous_exp.comp (continuous_exponentialClockOn γ (k : ℝ≥0)).neg) (C := 1)
      (fun x => abs_exp_neg_le_one (exponentialClock_nonneg _ _ _))
    simpa only [Function.comp_def, exponentialClockOn_restrict] using h
  have hd (k : ℕ) : ∀ᶠ n in atTop, ∫ ω, d k n ω ∂μ n ≤ δ k ^ 2 := by
    have hdef := tendsto_defect hY hZ hS hS0 hG k (hconv k) (hdom k)
    have hlim := ((hlap k).sub hc).add (hdef.const_mul 2)
    rw [mul_zero, add_zero] at hlim
    have hlt : e k < δ k ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith [le_abs_self (e k)]
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), hcS] with n hn hcn
    let g (ω : Ω n) : ℝ := max 0 (Real.exp (-S n ω) - Real.exp (-A k n ω))
    have hiA : Integrable (fun ω => Real.exp (-A k n ω)) (μ n) :=
      integrable_exp_neg (hAm k n) (hA0 k n)
    have hiS : Integrable (fun ω => Real.exp (-S n ω)) (μ n) := integrable_exp_neg (hS n) (hS0 n)
    have hig : Integrable g (μ n) := (integrable_zero _ _ _).sup (hiS.sub hiA)
    have heq (ω : Ω n) : d k n ω =
        (Real.exp (-A k n ω) - Real.exp (-S n ω)) + 2 * g ω := by
      rcases le_total (Real.exp (-S n ω)) (Real.exp (-A k n ω)) with h | h
      · simp only [d, g]
        rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
        ring
      · simp only [d, g]
        rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
        ring
    simp only [heq]
    have hsum : ∫ ω, (Real.exp (-A k n ω) - Real.exp (-S n ω)) + 2 * g ω ∂μ n =
        (∫ ω, Real.exp (-A k n ω) ∂μ n) - (∫ ω, Real.exp (-S n ω) ∂μ n) +
          2 * ∫ ω, g ω ∂μ n :=
      (integral_add (hiA.sub hiS) (hig.const_mul 2)).trans
        (congrArg₂ (· + ·) (integral_sub hiA hiS) (integral_const_mul 2 g))
    rw [hsum]
    change (∫ ω, Real.exp (-A k n ω) ∂μ n) - c n + 2 * (∫ ω, g ω ∂μ n) < _ at hn
    linarith
  let good (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω | d k n ω < δ k}
  have hgood (k : ℕ) : ∀ᶠ n in atTop, μ n (good k n)ᶜ ≤ ENNReal.ofReal (δ k) := by
    filter_upwards [hd k] with n hn
    have hid : Integrable (d k n) (μ n) :=
      ((integrable_exp_neg (hAm k n) (hA0 k n)).sub (integrable_exp_neg (hS n) (hS0 n))).abs
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hid (δ k)
    have hset : (good k n)ᶜ = {ω | δ k ≤ d k n ω} := by
      ext ω
      simp [good]
    rw [hset]
    have hle : (μ n).real {ω | δ k ≤ d k n ω} ≤ δ k := by
      have h := hmark.trans hn
      rw [sq] at h
      exact le_of_mul_le_mul_left h (hδ0 k)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ n) {ω | δ k ≤ d k n ω})]
    exact ENNReal.ofReal_le_ofReal hle
  have herr : Tendsto (fun k => limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => ENNReal.ofReal (δ k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hδ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun k => limsup_le_of_le (by isBoundedDefault) (hgood k)
  have hmY (n : ℕ+) (t : ℝ≥0) : Measurable (fun w => (Y n w).1 t) :=
    (DLoc.measurable_eval t).comp (hY n)
  have hmZ (t : ℝ≥0) : Measurable (fun w => (Z w).1 t) := (DLoc.measurable_eval t).comp hZ
  refine ⟨fun n => ⟨fun t => (hmY n t).aemeasurable, (hS n).aemeasurable⟩,
    ⟨fun t => (hmZ t).aemeasurable, hR.aemeasurable⟩,
    fun n => Eventually.of_forall fun w => (Y n w).2,
    Eventually.of_forall fun w => (Z w).2, ?_⟩
  intro F hF hbounded hcont
  obtain ⟨C, hC⟩ := hbounded
  let pair (k : ℕ) (x : D ((k : ℝ≥0) : ℝ) ℝ) : D ((k : ℝ≥0) : ℝ) ℝ × ℝ :=
    (x, exponentialClockOn γ (k : ℝ≥0) x)
  have hpair (k : ℕ) : Continuous (pair k) :=
    continuous_id.prodMk (continuous_exponentialClockOn γ _)
  let U (k : ℕ) (n : ℕ+) (w : Ω n) := pair k (DLoc.restrict (k : ℝ≥0) (Y n w))
  let V (k : ℕ) (w : Ω') := pair k (DLoc.restrict (k : ℝ≥0) (Z w))
  have hpm (k : ℕ) : Measurable (pair k) :=
    measurable_id.prodMk (measurable_exponentialClockOn γ _)
  have hrY (k : ℕ) (n : ℕ+) : Measurable fun w => DLoc.restrict (k : ℝ≥0) (Y n w) :=
    (DLoc.measurable_restrict _).comp (hY n)
  have hrZ (k : ℕ) : Measurable fun w => DLoc.restrict (k : ℝ≥0) (Z w) :=
    (DLoc.measurable_restrict _).comp hZ
  have hU (k : ℕ) (n : ℕ+) : Measurable (U k n) := (hpm k).comp (hrY k n)
  have hV (k : ℕ) : Measurable (V k) := (hpm k).comp (hrZ k)
  have hUV (k : ℕ) : Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (U k n)) atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') (V k))) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hconv k) (hpair k)
    have hz : ProbabilityMeasure.map (ProbabilityMeasure.map
        (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        fun w => DLoc.restrict (k : ℝ≥0) (Z w)) (pair k) =
        ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') (V k) :=
      Subtype.ext (Measure.map_map (hpm k) (hrZ k))
    exact hz ▸ h.congr fun n => Subtype.ext (Measure.map_map (hpm k) (hrY k n))
  let f (n : ℕ+) (w : Ω n) := F ((Y n w).1, S n w)
  let g (w : Ω') := F ((Z w).1, R w)
  have hf (n : ℕ+) : Measurable (f n) := hF.comp ((Measurable.of_eval (hmY n)).prodMk (hS n))
  have hg : Measurable g := hF.comp ((Measurable.of_eval hmZ).prodMk hR)
  refine tendsto_integral_of_tendsto_map hf hg ?_ (fun _ _ => hC _) (fun _ => hC _)
  refine tendsto_law_of_diagonal_closed U V f g good hU hV hf hg hUV herr ?_
  filter_upwards [hB] with w hw k n z hk hkn hz hdist
  have hdistY : Tendsto (fun j => dist (DLoc.restrict (k j : ℝ≥0) (Z w))
      (DLoc.restrict (k j : ℝ≥0) (Y (n j) (z j)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hdist
    rw [dist_comm, Prod.dist_eq]
    exact le_max_left _ _
  have hpath := j1Tendsto_of_restrict_dist (fun j => Y (n j) (z j)) (Z w)
    (fun j => (k j : ℝ≥0)) (tendsto_natCast_atTop_atTop.comp hk) hdistY
  have hdistA : Tendsto (fun j => dist (A (k j) (n j) (z j)) (B (k j) w)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hdist
    rw [Prod.dist_eq]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    change _ = dist (exponentialClockOn γ _ (DLoc.restrict _ _))
      (exponentialClockOn γ _ (DLoc.restrict _ _))
    rw [exponentialClockOn_restrict, exponentialClockOn_restrict]
  have hAlim : Tendsto (fun j => A (k j) (n j) (z j)) atTop (𝓝 (R w)) :=
    (tendsto_iff_of_dist hdistA).mpr (hw.comp hk)
  have hexp : Tendsto (fun j => Real.exp (-S (n j) (z j))) atTop (𝓝 (Real.exp (-R w))) := by
    refine (tendsto_iff_of_dist ?_).mp ((Real.continuous_exp.tendsto _).comp hAlim.neg)
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hz j).le) (hδ.comp hk)
  have hScalar : Tendsto (fun j => S (n j) (z j)) atTop (𝓝 (R w)) := by
    have h := (hexp.log (Real.exp_pos _).ne').neg
    simpa only [Real.log_exp, neg_neg] using h
  exact hcont (fun j => (Y (n j) (z j)).1) (Z w).1 _ _ (fun j => (Y (n j) (z j)).2) (Z w).2
    hpath hScalar

end Transfer

end SelfSimilarMarkovChains.Lemma4_8
