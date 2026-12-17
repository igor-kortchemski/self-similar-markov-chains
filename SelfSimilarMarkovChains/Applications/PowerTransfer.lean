/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Applications.PowerEmbedding
public import SelfSimilarMarkovChains.Bridges.Assembly
public import SelfSimilarMarkovChains.Convergence.PoissonFloor
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Skorokhod.Postcomp
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Transfer of convergence from the power-transformed chain to the original chain

Let `F` be the power embedding `powerEmbed d`, with `1 < d`. Convergence in law of the rescaled
chains of kernel `embeddedPMF d p`, along the initial states `F n`, is convergence of the paths
`F (X n) / F n`, where `X n` is a chain of kernel `p` started from `n`. Taking roots of order `d`
gives the convergence of `X n / n`: the root is continuous for the `J₁` topology and the rounding
errors vanish uniformly on compact intervals. The Lamperti transform of `d ξ` with exponent `1 / d`
is the power `d` of that of `ξ` with exponent `1`, and their lifetimes are equal.
-/

public section

open BGW.Skorokhod Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-! ## The Lamperti transform of a multiple -/

private theorem one_div_mul_mul {d : ℝ} (hd : d ≠ 0) (y : ℝ) : 1 / d * (d * y) = 1 * y := by
  field_simp

/-- The clock of `d x` with exponent `1 / d` is the clock of `x` with exponent `1`. -/
theorem clock_one_div_mul {d : ℝ} (hd : d ≠ 0) (x : ℝ≥0 → ℝ) (u : ℝ≥0) :
    clock (1 / d) (fun t => d * x t) u = clock 1 x u := by
  simp only [clock, one_div_mul_mul hd]

/-- The lifetime of `d x` with exponent `1 / d` is the lifetime of `x` with exponent `1`. -/
theorem lifetime_one_div_mul {d : ℝ} (hd : d ≠ 0) (x : ℝ≥0 → ℝ) :
    lifetime (1 / d) (fun t => d * x t) = lifetime 1 x := by
  simp only [lifetime, one_div_mul_mul hd]

/-- The Lamperti transform is nonnegative. -/
theorem lamperti_nonneg (γ : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ lamperti γ x t := by
  unfold lamperti
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The Lamperti transform of `d x` with exponent `1 / d` is the power `d` of that of `x` with
exponent `1`. -/
theorem lamperti_one_div_mul {d : ℝ} (hd : d ≠ 0) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    lamperti (1 / d) (fun t => d * x t) t = lamperti 1 x t ^ d := by
  simp only [lamperti, lifetime_one_div_mul hd, clock_one_div_mul hd]
  split_ifs
  · rw [← Real.exp_mul, mul_comm]
  · rw [Real.zero_rpow hd]

/-- The root of order `d` of the Lamperti transform of `d x` with exponent `1 / d` is the Lamperti
transform of `x` with exponent `1`. -/
theorem lamperti_one_div_mul_rpow {d : ℝ} (hd : d ≠ 0) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    lamperti (1 / d) (fun t => d * x t) t ^ (1 / d) = lamperti 1 x t := by
  rw [lamperti_one_div_mul hd, ← Real.rpow_mul (lamperti_nonneg _ _ _), mul_one_div_cancel hd,
    Real.rpow_one]

/-! ## Rounding errors -/

/-- The root of the embedded value is below the original state. -/
theorem powerEmbed_rpow_one_div_le {d : ℝ} (hd : 1 < d) (k : ℕ+) :
    (powerEmbed d k : ℝ) ^ (1 / d) ≤ k := by
  simpa only [powerIndex_powerEmbed hd] using rpow_inv_le_powerIndex hd (powerEmbed d k)

/-- Embedding a state and taking the root loses at most one. -/
theorem sub_powerEmbed_rpow_one_div_bounds {d : ℝ} (hd : 1 < d) (k : ℕ+) :
    0 ≤ (k : ℝ) - (powerEmbed d k : ℝ) ^ (1 / d) ∧
      (k : ℝ) - (powerEmbed d k : ℝ) ^ (1 / d) ≤ 1 := by
  have h := powerIndex_lt_rpow_inv_add_one hd (powerEmbed d k)
  rw [powerIndex_powerEmbed hd] at h
  exact ⟨sub_nonneg.2 (powerEmbed_rpow_one_div_le hd k), by linarith⟩

/-- Comparison of `k / n` with the root of the ratio of the embedded states. -/
theorem abs_div_sub_powerEmbed_rpow_le {d : ℝ} (hd : 1 < d) (k n : ℕ+) :
    |(k : ℝ) / n - ((powerEmbed d k : ℝ) / powerEmbed d n) ^ (1 / d)| ≤
      1 / n + ((powerEmbed d k : ℝ) / powerEmbed d n) ^ (1 / d) *
        |(powerEmbed d n : ℝ) ^ (1 / d) / n - 1| := by
  obtain ⟨h0, h1⟩ := sub_powerEmbed_rpow_one_div_bounds hd k
  have hn : (0 : ℝ) < n := by positivity
  have hB : (0 : ℝ) < (powerEmbed d n : ℝ) ^ (1 / d) := by positivity
  have hA : (0 : ℝ) ≤ (powerEmbed d k : ℝ) ^ (1 / d) := by positivity
  rw [Real.div_rpow (by positivity) (by positivity)]
  set A := (powerEmbed d k : ℝ) ^ (1 / d)
  set B := (powerEmbed d n : ℝ) ^ (1 / d)
  have hid : (k : ℝ) / n - A / B = (k - A) / n + A / B * (B / n - 1) := by
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (div_nonneg h0 hn.le)]
    exact div_le_div_of_nonneg_right h1 hn.le
  · rw [abs_mul, abs_of_nonneg (div_nonneg hA hB.le)]

/-- The normalization of the roots is within `1 / n` of one. -/
theorem abs_powerEmbed_rpow_div_sub_one_le {d : ℝ} (hd : 1 < d) (n : ℕ+) :
    |(powerEmbed d n : ℝ) ^ (1 / d) / n - 1| ≤ 1 / n := by
  obtain ⟨h0, h1⟩ := sub_powerEmbed_rpow_one_div_bounds hd n
  have hn : (0 : ℝ) < n := by positivity
  have hid : (powerEmbed d n : ℝ) ^ (1 / d) / n - 1 =
      -(((n : ℝ) - (powerEmbed d n : ℝ) ^ (1 / d)) / n) := by
    field_simp
    ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg h0 hn.le)]
  exact div_le_div_of_nonneg_right h1 hn.le

/-- The error between `k / n` and the root of the ratio of the embedded states is of order `1 / n`,
uniformly when this root is bounded. -/
theorem abs_div_sub_powerEmbed_rpow_le_div {d : ℝ} (hd : 1 < d) (k n : ℕ+) :
    |(k : ℝ) / n - ((powerEmbed d k : ℝ) / powerEmbed d n) ^ (1 / d)| ≤
      (1 + ((powerEmbed d k : ℝ) / powerEmbed d n) ^ (1 / d)) / n := by
  refine (abs_div_sub_powerEmbed_rpow_le hd k n).trans ?_
  have h := mul_le_mul_of_nonneg_left (abs_powerEmbed_rpow_div_sub_one_le hd n)
    (show 0 ≤ ((powerEmbed d k : ℝ) / powerEmbed d n) ^ (1 / d) by positivity)
  rw [mul_one_div] at h
  rw [add_div]
  exact add_le_add le_rfl h

private theorem tendsto_pnat_cast : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

/-- The root of the embedded state is asymptotic to the original state. -/
theorem tendsto_powerEmbed_rpow_one_div_div {d : ℝ} (hd : 1 < d) :
    Tendsto (fun n : ℕ+ => (powerEmbed d n : ℝ) ^ (1 / d) / n) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => abs_powerEmbed_rpow_div_sub_one_le hd n)
    (tendsto_const_nhds.div_atTop tendsto_pnat_cast)

/-! ## Composition of local paths with a continuous function -/

private theorem isBounded_image_Iic {g : ℝ≥0 → ℝ} (hg : IsCadlag g) (T : ℝ≥0) :
    Bornology.IsBounded (g '' Iic T) :=
  (isBounded_image_of_isCadlag_of_isCompact hg (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))).subset
    (image_mono fun _ ht => ⟨bot_le, ht⟩)

/-- Composition with a continuous function preserves local J₁ convergence. -/
theorem J1Tendsto.continuous_comp {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : J1Tendsto f g)
    (hg : IsCadlag g) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    J1Tendsto (fun n t => φ (f n t)) (fun t => φ (g t)) := by
  obtain ⟨c, hc, hcomp⟩ := h
  refine ⟨c, hc, fun T => ?_⟩
  have hK : IsCompact (closure (g '' Iic T)) := (isBounded_image_Iic hg T).isCompact_closure
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt φ (fun _ _ => hφ.continuousAt)
      (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hcomp T) δ hδ] with n hn t ht
  exact hclose (hn t ht) (subset_closure ⟨t, ht, rfl⟩)

/-- Paths that converge for local J₁ to a càdlàg path are eventually uniformly bounded on every
compact interval. -/
theorem J1Tendsto.eventually_bounded {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (h : J1Tendsto f g)
    (hg : IsCadlag g) (T : ℝ≥0) : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t ≤ T, |f n t| ≤ C := by
  obtain ⟨c, hc, hcomp⟩ := h
  obtain ⟨M, hM⟩ := (isBounded_image_Iic hg (T + 1)).exists_norm_le
  refine ⟨M + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hc 1 one_pos,
    Metric.tendstoUniformlyOn_iff.1 (hcomp (T + 1)) 1 one_pos] with n hcn hn t ht
  have hs : (c n).symm t ≤ T + 1 := by
    by_contra hlt
    have h1 : c n (T + 1) < t := by simpa using (c n).strictMono (lt_of_not_ge hlt)
    have h2 : dist (T + 1) (c n (T + 1)) < 1 := hcn (T + 1)
    rw [NNReal.dist_eq, abs_lt, NNReal.coe_add, NNReal.coe_one] at h2
    have h3 : (c n (T + 1) : ℝ) < t := h1
    have h4 : (t : ℝ) ≤ T := ht
    linarith [h2.2]
  have h1 : dist (g ((c n).symm t)) (f n (c n ((c n).symm t))) < 1 := hn _ hs
  rw [(c n).apply_symm_apply, Real.dist_eq] at h1
  have h2 : |g ((c n).symm t)| ≤ M := hM _ ⟨_, hs, rfl⟩
  rw [abs_lt] at h1
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The root of a path -/

/-- The root of order `d` of the positive part. The exponent is replaced by `0` when `d ≤ 0`, so
that the function is continuous for every `d`. -/
@[expose] noncomputable def rootMap (d : ℝ) : C(ℝ, ℝ) :=
  ⟨fun z => max z 0 ^ max (1 / d) 0,
    (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (le_max_right _ _)⟩

/-- The root map for a positive order. -/
theorem rootMap_apply {d : ℝ} (hd : 0 < d) (z : ℝ) : rootMap d z = max z 0 ^ (1 / d) := by
  change max z 0 ^ max (1 / d) 0 = _
  rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / d)]

/-- The root of order `d` of the positive part of a local path. -/
@[expose] noncomputable def rootPath (d : ℝ) (f : DLoc) : DLoc :=
  ⟨fun t => rootMap d (f.1 t), f.2.continuous_comp (rootMap d).continuous⟩

/-- The values of the root path. -/
theorem rootPath_apply {d : ℝ} (hd : 0 < d) (f : DLoc) (t : ℝ≥0) :
    (rootPath d f).1 t = max (f.1 t) 0 ^ (1 / d) := rootMap_apply hd _

/-- The values of the root path where the path is nonnegative. -/
theorem rootPath_apply_of_nonneg {d : ℝ} (hd : 0 < d) {f : DLoc} {t : ℝ≥0} (h : 0 ≤ f.1 t) :
    (rootPath d f).1 t = f.1 t ^ (1 / d) := by
  rw [rootPath_apply hd, max_eq_left h]

/-- The root of a path equal to the Lamperti transform of `d x` with exponent `1 / d` is the
Lamperti transform of `x` with exponent `1`. -/
theorem rootPath_eq_lamperti {d : ℝ} (hd : 0 < d) {f : DLoc} {x : ℝ≥0 → ℝ}
    (h : ∀ t, f.1 t = lamperti (1 / d) (fun s => d * x s) t) :
    (rootPath d f).1 = lamperti 1 x := by
  funext t
  rw [rootPath_apply_of_nonneg hd (by rw [h]; exact lamperti_nonneg _ _ _), h,
    lamperti_one_div_mul_rpow hd.ne']

/-- The root of a path is measurable in the path. -/
theorem measurable_rootPath (d : ℝ) : Measurable (rootPath d) :=
  measurable_dloc_mk fun t =>
    (rootMap d).continuous.measurable.comp (DLoc.measurable_eval t)

/-- Taking roots preserves local J₁ convergence. -/
theorem j1Tendsto_rootPath (d : ℝ) {f : ℕ → DLoc} {g : DLoc}
    (h : J1Tendsto (fun n => (f n).1) g.1) :
    J1Tendsto (fun n => (rootPath d (f n)).1) (rootPath d g).1 :=
  h.continuous_comp g.2 (rootMap d).continuous

/-- Taking roots commutes with restriction to a compact interval. -/
theorem restrict_rootPath (d : ℝ) (T : ℝ≥0) (f : DLoc) :
    DLoc.restrict T (rootPath d f) = D.postcomp (rootMap d) (DLoc.restrict T f) := rfl

private theorem map_comp_eq {W X V : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace V]
    (q : ProbabilityMeasure W) {f : W → X} {g : X → V} (hf : Measurable f) (hg : Measurable g) :
    ProbabilityMeasure.map (ProbabilityMeasure.map q f) g = ProbabilityMeasure.map q (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

/-- Joint convergence in law of the restrictions of paths to a compact interval gives that of the
restrictions of their roots. -/
theorem tendsto_restrict_rootPath (d : ℝ)
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} {u : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : ∀ n, Ω n → DLoc} {S : ∀ n, Ω n → E} {Z : Ω' → DLoc} {R : Ω' → E}
    (hY : ∀ n, Measurable (Y n)) (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R) (T : ℝ≥0)
    (h : Tendsto
      (fun n => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (Y n ω), S n ω))) u
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), R ω))))) :
    Tendsto
      (fun n => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (rootPath d (Y n ω)), S n ω))) u
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (rootPath d (Z ω)), R ω)))) := by
  let G : D (T : ℝ) ℝ × E → D (T : ℝ) ℝ × E := Prod.map (D.postcomp (rootMap d)) id
  have hG : Continuous G := (D.continuous_postcomp (rootMap d)).prodMap continuous_id
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hG
  have hs (n : ι) := map_comp_eq (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
    (((DLoc.measurable_restrict T).comp (hY n)).prodMk (hS n)) hG.measurable
  have hz := map_comp_eq (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
    (((DLoc.measurable_restrict T).comp hZ).prodMk hR) hG.measurable
  exact hz ▸ hlim.congr hs

/-! ## From the embedded paths to the original paths -/

/-- If the rescaled images of random sequences by the power embedding converge in law on compact
intervals, jointly with a scalar, then the rescaled sequences converge in law to the root of the
limit, jointly with the same scalar. -/
theorem tendstoInLawJoint_of_powerEmbed {d : ℝ} (hd : 1 < d)
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (x : ∀ n, Ω n → ℕ → ℕ+) (Y Y' : ∀ n, Ω n → DLoc) (S : ∀ n, Ω n → E)
    (Z : Ω' → DLoc) (R : Ω' → E)
    (hY : ∀ n, Measurable (Y n)) (hY' : ∀ n, Measurable (Y' n)) (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R)
    (hYx : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0,
      (Y n ω).1 t = (powerEmbed d (x n ω ⌊(n : ℝ) * t⌋₊) : ℝ) / powerEmbed d n)
    (hYx' : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0, (Y' n ω).1 t = (x n ω ⌊(n : ℝ) * t⌋₊ : ℝ) / n)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict (H k) (Y n ω), S n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω))))) :
    TendstoInLawJoint atTop μ (fun n ω => (Y' n ω).1) S ν
      (fun ω => (rootPath d (Z ω)).1) R := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  refine tendstoInLawJoint_of_restrict_good (fun n ω => rootPath d (Y n ω)) S
    (fun ω => rootPath d (Z ω)) R Y' S (fun n => (measurable_rootPath d).comp (hY n)) hS
    ((measurable_rootPath d).comp hZ) hR hY' hS
    (fun _ n => {ω | (∀ t : ℝ≥0,
      (Y n ω).1 t = (powerEmbed d (x n ω ⌊(n : ℝ) * t⌋₊) : ℝ) / powerEmbed d n) ∧
        ∀ t : ℝ≥0, (Y' n ω).1 t = (x n ω ⌊(n : ℝ) * t⌋₊ : ℝ) / n})
    (fun _ => ?_) ?_ H hH (fun k => tendsto_restrict_rootPath d hY hS hZ hR (H k) (hconv k))
  · have hzero (n : ℕ+) : μ n {ω | (∀ t : ℝ≥0,
        (Y n ω).1 t = (powerEmbed d (x n ω ⌊(n : ℝ) * t⌋₊) : ℝ) / powerEmbed d n) ∧
          ∀ t : ℝ≥0, (Y' n ω).1 t = (x n ω ⌊(n : ℝ) * t⌋₊ : ℝ) / n}ᶜ = 0 :=
      mem_ae_iff.1 ((hYx n).and (hYx' n))
    simp only [hzero]
    exact tendsto_const_nhds
  · intro k n z y s _ hn hz hJ hs
    refine ⟨j1Tendsto_of_uniform_error hJ fun T => ?_, hs⟩
    obtain ⟨C, hC⟩ := hJ.eventually_bounded y.2 T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun j => (1 + C) / (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pnat_cast.comp hn)
    filter_upwards [hC, hlim.eventually_lt_const hε] with j hj hsmall t ht
    obtain ⟨h1, h2⟩ := hz j
    have hroot : (rootPath d (Y (n j) (z j))).1 t =
        ((powerEmbed d (x (n j) (z j) ⌊(n j : ℝ) * t⌋₊) : ℝ) / powerEmbed d (n j)) ^ (1 / d) := by
      rw [rootPath_apply_of_nonneg hd0 (by rw [h1]; positivity), h1]
    have hbound := hj t ht
    rw [hroot] at hbound
    rw [Pi.zero_apply, dist_comm, Real.dist_eq, sub_zero, h2, hroot]
    refine ((abs_div_sub_powerEmbed_rpow_le_div hd _ _).trans ?_).trans_lt hsmall
    exact div_le_div_of_nonneg_right (add_le_add le_rfl ((le_abs_self _).trans hbound))
      (by positivity)

/-- Convergence in law of random paths restricted to a compact interval is joint convergence with
a constant. -/
theorem tendsto_map_restrict_prodMk_unit
    {ι : Type*} {u : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {Y : ∀ n, Ω n → DLoc} {Z : Ω' → DLoc} (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (T : ℝ≥0)
    (h : Tendsto
      (fun n => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (Y n ω))) u
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω))))) :
    Tendsto
      (fun n => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (Y n ω), ()))) u
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), ())))) := by
  let G (w : D (T : ℝ) ℝ) : D (T : ℝ) ℝ × Unit := (w, ())
  have hG : Continuous G := continuous_id.prodMk continuous_const
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hG
  have hs (n : ι) := map_comp_eq (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
    ((DLoc.measurable_restrict T).comp (hY n)) hG.measurable
  have hz := map_comp_eq (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
    ((DLoc.measurable_restrict T).comp hZ) hG.measurable
  exact hz ▸ hlim.congr hs

/-- If the rescaled images of random sequences by the power embedding converge in law on compact
intervals, then the rescaled sequences converge in law to the root of the limit. -/
theorem tendstoInLaw_of_powerEmbed {d : ℝ} (hd : 1 < d)
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (x : ∀ n, Ω n → ℕ → ℕ+) (Y Y' : ∀ n, Ω n → DLoc) (Z : Ω' → DLoc)
    (hY : ∀ n, Measurable (Y n)) (hY' : ∀ n, Measurable (Y' n)) (hZ : Measurable Z)
    (hYx : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0,
      (Y n ω).1 t = (powerEmbed d (x n ω ⌊(n : ℝ) * t⌋₊) : ℝ) / powerEmbed d n)
    (hYx' : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0, (Y' n ω).1 t = (x n ω ⌊(n : ℝ) * t⌋₊ : ℝ) / n)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict (H k) (Y n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω))))) :
    TendstoInLaw atTop μ (fun n ω => (Y' n ω).1) ν (fun ω => (rootPath d (Z ω)).1) :=
  tendstoInLawJoint_of_powerEmbed (E := Unit) hd x Y Y' (fun _ _ => ()) Z (fun _ => ())
    hY hY' (fun _ => measurable_const) hZ measurable_const hYx hYx' H hH
    fun k => tendsto_map_restrict_prodMk_unit hY hZ (H k) (hconv k)

/-! ## Step paths, return times and stopped chains as functions of the sequence -/

private theorem tendsto_natFloor_right (y : ℝ) :
    Tendsto (fun z : ℝ => ⌊z⌋₊) (𝓝[≥] y) (pure ⌊y⌋₊) := by
  rw [← Int.floor_toNat]
  exact (tendsto_pure_pure (fun z : ℤ => z.toNat) _).comp (tendsto_floor_right_pure_floor y)

/-- A sequence sampled at the integer parts of a multiple of time is a càdlàg path. -/
theorem isCadlag_comp_natFloor_mul (a : ℝ) (v : ℕ → ℝ) :
    IsCadlag (fun t : ℝ≥0 => v ⌊a * (t : ℝ)⌋₊) := by
  rcases le_or_gt a 0 with ha | ha
  · have h (t : ℝ≥0) : ⌊a * (t : ℝ)⌋₊ = 0 :=
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha t.2)
    simp only [h]
    exact IsCadlag.const
  · have hcont : Continuous fun t : ℝ≥0 => a * (t : ℝ) := continuous_const.mul NNReal.continuous_coe
    constructor
    · intro t
      have hx : Tendsto (fun s : ℝ≥0 => a * (s : ℝ)) (𝓝[>] t) (𝓝[≥] (a * (t : ℝ))) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact hcont.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (le_of_lt hs)) ha.le
      exact (tendsto_pure_nhds v _).comp ((tendsto_natFloor_right _).comp hx)
    · intro t
      have hx : Tendsto (fun s : ℝ≥0 => a * (s : ℝ)) (𝓝[<] t) (𝓝[<] (a * (t : ℝ))) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact hcont.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.2 hs) ha
      have h := (tendsto_pure_pure (fun z : ℤ => v z.toNat) _).comp
        ((tendsto_floor_left_pure_ceil_sub_one (a * (t : ℝ))).comp hx)
      exact ⟨_, h.mono_right (pure_le_nhds _)⟩

/-- The local path `t ↦ z ⌊a t⌋ / b` attached to a sequence `z` of positive integers. -/
@[expose] noncomputable def floorPath (a b : ℝ) (z : ℕ → ℕ+) : DLoc :=
  ⟨fun t => (z ⌊a * (t : ℝ)⌋₊ : ℝ) / b, isCadlag_comp_natFloor_mul a fun k => (z k : ℝ) / b⟩

/-- The values of the step path. -/
theorem floorPath_apply (a b : ℝ) (z : ℕ → ℕ+) (t : ℝ≥0) :
    (floorPath a b z).1 t = (z ⌊a * (t : ℝ)⌋₊ : ℝ) / b := rfl

/-- The step path is measurable in the sequence. -/
theorem measurable_floorPath (a b : ℝ) : Measurable (floorPath a b) :=
  measurable_dloc_mk fun t =>
    (measurable_of_countable fun m : ℕ+ => (m : ℝ) / b).comp (measurable_pi_apply ⌊a * (t : ℝ)⌋₊)

/-! ## Reindexing along the embedded initial states -/

/-- The scale at a positive index is the inverse power index. -/
theorem powerScale_coe (d : ℝ) (N : ℕ+) : powerScale d N = powerIndex d N := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = Nat.succPNat m := ⟨N.natPred, (PNat.succPNat_natPred N).symm⟩
  rfl

/-- The scale at the embedded initial state `powerEmbed d n` is `n`. -/
theorem powerScale_powerEmbed {d : ℝ} (hd : 1 < d) (n : ℕ+) :
    powerScale d (powerEmbed d n) = n := by
  rw [powerScale_coe, powerIndex_powerEmbed hd]

/-- The embedded initial states tend to infinity. -/
theorem tendsto_powerEmbed_atTop {d : ℝ} (hd : 1 < d) : Tendsto (powerEmbed d) atTop atTop :=
  tendsto_atTop_mono (fun _ => (powerEmbed_strictMono hd).le_apply) tendsto_id

section Reindex

variable {d : ℝ} {p : ℕ+ → PMF ℕ+}
  {Ω₁ : ℕ+ → Type*} [∀ N, MeasurableSpace (Ω₁ N)]
  {μ₁ : ∀ N, Measure (Ω₁ N)} [∀ N, IsProbabilityMeasure (μ₁ N)] {X₁ : ∀ N, ℕ → Ω₁ N → ℕ+}
  {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℕ → Ω n → ℕ+}

/-- Convergence in law of functionals of the chains of kernel `embeddedPMF d p` started from all
states gives, along the embedded initial states, that of the same functionals of the images of the
chains of kernel `p`. -/
theorem tendsto_map_powerEmbed_of_embedded (hd : 1 < d)
    (hX₁ : ∀ N, IsChain (embeddedPMF d p) N (X₁ N) (μ₁ N))
    (hX : ∀ n, IsChain p n (X n) (μ n))
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (V : ℕ+ → (ℕ → ℕ+) → A) (hV : ∀ N, Measurable (V N))
    {U₁ : ∀ N, Ω₁ N → A} {U : ∀ n, Ω n → A}
    (hU₁ : ∀ N, U₁ N =ᵐ[μ₁ N] fun ω => V N fun k => X₁ N k ω)
    (hU : ∀ n, U n =ᵐ[μ n] fun ω => V (powerEmbed d n) fun k => powerEmbed d (X n k ω))
    {L : ProbabilityMeasure A}
    (h : Tendsto (fun N => ProbabilityMeasure.map
      (⟨μ₁ N, inferInstance⟩ : ProbabilityMeasure (Ω₁ N)) (U₁ N)) atTop (𝓝 L)) :
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n)) (U n)) atTop (𝓝 L) := by
  refine (h.comp (tendsto_powerEmbed_atTop hd)).congr fun n => Subtype.ext ?_
  change (μ₁ (powerEmbed d n)).map (U₁ (powerEmbed d n)) = (μ n).map (U n)
  have hXF := (hX n).powerEmbed hd
  have hpath₁ : Measurable fun ω k => X₁ (powerEmbed d n) k ω :=
    Measurable.of_eval fun k => (hX₁ (powerEmbed d n)).measurable k
  have hpath : Measurable fun ω k => powerEmbed d (X n k ω) :=
    Measurable.of_eval fun k => hXF.measurable k
  have hlaw := ChainBasic.IsChain.map_eq_map (hX₁ (powerEmbed d n)) hXF
  rw [Measure.map_congr (hU₁ _), Measure.map_congr (hU n)]
  calc
    _ = ((μ₁ (powerEmbed d n)).map fun ω k => X₁ (powerEmbed d n) k ω).map
        (V (powerEmbed d n)) := (Measure.map_map (hV _) hpath₁).symm
    _ = ((μ n).map fun ω k => powerEmbed d (X n k ω)).map (V (powerEmbed d n)) := by rw [hlaw]
    _ = _ := Measure.map_map (hV _) hpath

/-- Convergence in law on a compact interval of the rescaled chains of kernel `embeddedPMF d p`
gives that of the paths `F (X n ⌊n t⌋) / F n`, with `F` the power embedding and `X n` a chain of
kernel `p` started from `n`. -/
theorem tendsto_restrict_chain_of_embedded (hd : 1 < d)
    (hX₁ : ∀ N, IsChain (embeddedPMF d p) N (X₁ N) (μ₁ N))
    (hX : ∀ n, IsChain p n (X n) (μ n))
    {Y₁ : ∀ N, Ω₁ N → DLoc} {Y : ∀ n, Ω n → DLoc}
    (hY₁ : ∀ N, ∀ᵐ ω ∂μ₁ N, ∀ t, (Y₁ N ω).1 t = rescaled (powerScale d) N (X₁ N) ω t)
    (hY : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0,
      (Y n ω).1 t = (powerEmbed d (X n ⌊(n : ℝ) * t⌋₊ ω) : ℝ) / powerEmbed d n)
    (T : ℝ≥0) {L : ProbabilityMeasure (D (T : ℝ) ℝ)}
    (h : Tendsto (fun N => ProbabilityMeasure.map
      (⟨μ₁ N, inferInstance⟩ : ProbabilityMeasure (Ω₁ N))
        fun ω => DLoc.restrict T (Y₁ N ω)) atTop (𝓝 L)) :
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        fun ω => DLoc.restrict T (Y n ω)) atTop (𝓝 L) := by
  refine tendsto_map_powerEmbed_of_embedded hd hX₁ hX
    (fun N z => DLoc.restrict T (floorPath (powerScale d N) N z))
    (fun N => (DLoc.measurable_restrict T).comp (measurable_floorPath _ _))
    (fun N => ?_) (fun n => ?_) h
  · filter_upwards [hY₁ N] with ω hω
    exact congrArg (DLoc.restrict T) (Subtype.ext (funext hω))
  · filter_upwards [hY n] with ω hω
    refine congrArg (DLoc.restrict T) (Subtype.ext (funext fun t => ?_))
    rw [hω, floorPath_apply, powerScale_powerEmbed hd]

/-- Joint convergence in law on a compact interval of the rescaled chains of kernel
`embeddedPMF d p` stopped at `1` and of their rescaled return times to `1` gives that of the paths
`F (X n ⌊n t⌋) / F n`, with `F` the power embedding and `X n` a chain of kernel `p` started from
`n` and stopped at `1`, and of the return times of `X n` to `1` divided by `n`. -/
theorem tendsto_restrict_stoppedChain_of_embedded (hd : 1 < d)
    (hX₁ : ∀ N, IsChain (embeddedPMF d p) N (X₁ N) (μ₁ N))
    (hX : ∀ n, IsChain p n (X n) (μ n))
    {Y₁ : ∀ N, Ω₁ N → DLoc} {S₁ : ∀ N, Ω₁ N → ℝ} {Y : ∀ n, Ω n → DLoc} {S : ∀ n, Ω n → ℝ}
    (hY₁ : ∀ N, ∀ᵐ ω ∂μ₁ N, ∀ t,
      (Y₁ N ω).1 t = rescaled (powerScale d) N (stoppedChain (X₁ N) 1) ω t)
    (hS₁ : ∀ N, ∀ᵐ ω ∂μ₁ N,
      S₁ N ω = (returnTime (X₁ N) 1 ω : ℝ≥0∞).toReal / powerScale d N)
    (hY : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0,
      (Y n ω).1 t = (powerEmbed d (stoppedChain (X n) 1 ⌊(n : ℝ) * t⌋₊ ω) : ℝ) / powerEmbed d n)
    (hS : ∀ n, ∀ᵐ ω ∂μ n, S n ω = (returnTime (X n) 1 ω : ℝ≥0∞).toReal / n)
    (T : ℝ≥0) {L : ProbabilityMeasure (D (T : ℝ) ℝ × ℝ)}
    (h : Tendsto (fun N => ProbabilityMeasure.map
      (⟨μ₁ N, inferInstance⟩ : ProbabilityMeasure (Ω₁ N))
        fun ω => (DLoc.restrict T (Y₁ N ω), S₁ N ω)) atTop (𝓝 L)) :
    Tendsto (fun n => ProbabilityMeasure.map
      (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        fun ω => (DLoc.restrict T (Y n ω), S n ω)) atTop (𝓝 L) := by
  let c (k : ℕ) (z : ℕ → ℕ+) : ℕ+ := z k
  have hc (k : ℕ) : Measurable (c k) := measurable_pi_apply k
  have hstop : Measurable fun (z : ℕ → ℕ+) (k : ℕ) => stoppedChain c 1 k z :=
    Measurable.of_eval fun k => measurable_stoppedChain hc 1 k
  have hret (N : ℕ+) : Measurable fun z : ℕ → ℕ+ =>
      (returnTime c 1 z : ℝ≥0∞).toReal / powerScale d N :=
    (measurable_of_countable fun m : ℕ∞ => (m : ℝ≥0∞).toReal / powerScale d N).comp
      (measurable_returnTime hc 1)
  refine tendsto_map_powerEmbed_of_embedded hd hX₁ hX
    (fun N z => (DLoc.restrict T (floorPath (powerScale d N) N fun k => stoppedChain c 1 k z),
      (returnTime c 1 z : ℝ≥0∞).toReal / powerScale d N))
    (fun N => ((DLoc.measurable_restrict T).comp
      ((measurable_floorPath _ _).comp hstop)).prodMk (hret N))
    (fun N => ?_) (fun n => ?_) h
  · filter_upwards [hY₁ N, hS₁ N] with ω hω hω'
    exact Prod.ext (congrArg (DLoc.restrict T) (Subtype.ext (funext hω))) hω'
  · filter_upwards [hY n, hS n] with ω hω hω'
    refine Prod.ext (congrArg (DLoc.restrict T) (Subtype.ext (funext fun t => ?_))) ?_
    · rw [hω, floorPath_apply, powerScale_powerEmbed hd, ← stoppedChain_powerEmbed hd]
      rfl
    · change S n ω = (returnTime (fun k ω => powerEmbed d (X n k ω)) 1 ω : ℝ≥0∞).toReal /
        powerScale d (powerEmbed d n)
      rw [hω', returnTime_powerEmbed hd, powerScale_powerEmbed hd]

/-! ## Convergence of the original chains -/

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ξ : ℝ≥0 → Ω' → ℝ}

/-- Convergence in law, on compact intervals, of the rescaled chains of kernel `embeddedPMF d p` to
the Lamperti transform of `d ξ` with exponent `1 / d` gives the convergence in law of the chains of
kernel `p`, with time and space rescaled by the initial state, to the Lamperti transform of `ξ`
with exponent `1`. -/
theorem tendstoInLaw_chain_of_embedded (hd : 1 < d)
    (hX₁ : ∀ N, IsChain (embeddedPMF d p) N (X₁ N) (μ₁ N))
    (hX : ∀ n, IsChain p n (X n) (μ n))
    {Y₁ : ∀ N, Ω₁ N → DLoc} {Z : Ω' → DLoc}
    (hY₁ : ∀ N, ∀ᵐ ω ∂μ₁ N, ∀ t, (Y₁ N ω).1 t = rescaled (powerScale d) N (X₁ N) ω t)
    (hZ : Measurable Z)
    (hZξ : ∀ᵐ ω ∂ν, ∀ t, (Z ω).1 t = lamperti (1 / d) (fun s => d * ξ s ω) t)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun N => ProbabilityMeasure.map (⟨μ₁ N, inferInstance⟩ : ProbabilityMeasure (Ω₁ N))
        (fun ω => DLoc.restrict (H k) (Y₁ N ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω))))) :
    TendstoInLaw atTop μ (fun n => rescaled (fun n => n) n (X n)) ν
      fun ω => lamperti 1 fun t => ξ t ω := by
  have hpath (n : ℕ+) : Measurable fun ω k => X n k ω :=
    Measurable.of_eval fun k => (hX n).measurable k
  have hpathF (n : ℕ+) : Measurable fun ω k => powerEmbed d (X n k ω) :=
    Measurable.of_eval fun k => ((hX n).powerEmbed hd).measurable k
  let Y (n : ℕ+) (ω : Ω n) : DLoc := floorPath n (powerEmbed d n) fun k => powerEmbed d (X n k ω)
  let Y' (n : ℕ+) (ω : Ω n) : DLoc := floorPath n n fun k => X n k ω
  have h := tendstoInLaw_of_powerEmbed hd (fun n ω k => X n k ω) Y Y' Z
    (fun n => (measurable_floorPath _ _).comp (hpathF n))
    (fun n => (measurable_floorPath _ _).comp (hpath n)) hZ
    (fun n => Eventually.of_forall fun ω t => rfl) (fun n => Eventually.of_forall fun ω t => rfl)
    H hH fun k => tendsto_restrict_chain_of_embedded hd hX₁ hX hY₁
      (fun n => Eventually.of_forall fun ω t => rfl) (H k) (hconv k)
  refine (tendstoInLawJoint_congr_ae (fun n => EventuallyEq.rfl) (fun n => EventuallyEq.rfl)
    ?_ EventuallyEq.rfl).1 h
  filter_upwards [hZξ] with ω hω
  exact rootPath_eq_lamperti (zero_lt_one.trans hd) hω

/-- Joint convergence in law, on compact intervals, of the rescaled chains of kernel
`embeddedPMF d p` stopped at `1` and of their rescaled return times, to the Lamperti transform of
`d ξ` with exponent `1 / d` and its lifetime, gives the joint convergence in law of the chains of
kernel `p` stopped at `1` and of their return times, rescaled by the initial state, to the Lamperti
transform of `ξ` with exponent `1` and its lifetime. -/
theorem tendstoInLawJoint_stoppedChain_of_embedded (hd : 1 < d)
    (hX₁ : ∀ N, IsChain (embeddedPMF d p) N (X₁ N) (μ₁ N))
    (hX : ∀ n, IsChain p n (X n) (μ n))
    {Y₁ : ∀ N, Ω₁ N → DLoc} {S₁ : ∀ N, Ω₁ N → ℝ} {Z : Ω' → DLoc} {R : Ω' → ℝ}
    (hY₁ : ∀ N, ∀ᵐ ω ∂μ₁ N, ∀ t,
      (Y₁ N ω).1 t = rescaled (powerScale d) N (stoppedChain (X₁ N) 1) ω t)
    (hS₁ : ∀ N, ∀ᵐ ω ∂μ₁ N,
      S₁ N ω = (returnTime (X₁ N) 1 ω : ℝ≥0∞).toReal / powerScale d N)
    (hZ : Measurable Z) (hR : Measurable R)
    (hZξ : ∀ᵐ ω ∂ν, ∀ t, (Z ω).1 t = lamperti (1 / d) (fun s => d * ξ s ω) t)
    (hRξ : ∀ᵐ ω ∂ν, R ω = (lifetime (1 / d) fun s => d * ξ s ω).toReal)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun N => ProbabilityMeasure.map (⟨μ₁ N, inferInstance⟩ : ProbabilityMeasure (Ω₁ N))
        (fun ω => (DLoc.restrict (H k) (Y₁ N ω), S₁ N ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω))))) :
    TendstoInLawJoint atTop μ (fun n => rescaled (fun n => n) n (stoppedChain (X n) 1))
      (fun n ω => (returnTime (X n) 1 ω : ℝ≥0∞).toReal / n) ν
      (fun ω => lamperti 1 fun t => ξ t ω) fun ω => (lifetime 1 fun t => ξ t ω).toReal := by
  have hstop (n : ℕ+) (k : ℕ) : Measurable (stoppedChain (X n) 1 k) :=
    measurable_stoppedChain (hX n).measurable 1 k
  have hpath (n : ℕ+) : Measurable fun ω k => stoppedChain (X n) 1 k ω :=
    Measurable.of_eval fun k => hstop n k
  have hpathF (n : ℕ+) : Measurable fun ω k => powerEmbed d (stoppedChain (X n) 1 k ω) :=
    Measurable.of_eval fun k => (measurable_of_countable (powerEmbed d)).comp (hstop n k)
  let Y (n : ℕ+) (ω : Ω n) : DLoc :=
    floorPath n (powerEmbed d n) fun k => powerEmbed d (stoppedChain (X n) 1 k ω)
  let Y' (n : ℕ+) (ω : Ω n) : DLoc := floorPath n n fun k => stoppedChain (X n) 1 k ω
  have hS (n : ℕ+) : Measurable fun ω => (returnTime (X n) 1 ω : ℝ≥0∞).toReal / (n : ℝ) :=
    (measurable_of_countable fun m : ℕ∞ => (m : ℝ≥0∞).toReal / (n : ℝ)).comp
      (measurable_returnTime (hX n).measurable 1)
  have h := tendstoInLawJoint_of_powerEmbed hd (fun n ω k => stoppedChain (X n) 1 k ω) Y Y'
    (fun n ω => (returnTime (X n) 1 ω : ℝ≥0∞).toReal / n) Z R
    (fun n => (measurable_floorPath _ _).comp (hpathF n))
    (fun n => (measurable_floorPath _ _).comp (hpath n)) hS hZ hR
    (fun n => Eventually.of_forall fun ω t => rfl) (fun n => Eventually.of_forall fun ω t => rfl)
    H hH fun k => tendsto_restrict_stoppedChain_of_embedded hd hX₁ hX hY₁ hS₁
      (fun n => Eventually.of_forall fun ω t => rfl) (fun n => Eventually.of_forall fun ω => rfl)
      (H k) (hconv k)
  refine (tendstoInLawJoint_congr_ae (fun n => EventuallyEq.rfl) (fun n => EventuallyEq.rfl)
    ?_ ?_).1 h
  · filter_upwards [hZξ] with ω hω
    exact rootPath_eq_lamperti (zero_lt_one.trans hd) hω
  · filter_upwards [hRξ] with ω hω
    rw [hω, lifetime_one_div_mul (zero_lt_one.trans hd).ne']

end Reindex

end SelfSimilarMarkovChains
