/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Convergence.Diagonal

/-!
# Stability of local J₁ convergence under perturbations

Local J₁ convergence of paths is preserved by rescaling time by factors tending to one
(`j1Tendsto_rescale`) and by uniformly vanishing additive errors (`j1Tendsto_of_uniform_error`).
For joint convergence in law of a path and a scalar, we record the path and scalar marginals
(`TendstoInLawJoint.fst`, `TendstoInLawJoint.snd`), and show that the limit depends only on the
joint law (`tendstoInLawJoint_congr_law`) and is unchanged by eventual almost sure replacement
(`tendstoInLawJoint_congr_eventually`). Convergence in law survives equivalent time scales and
vanishing errors (`tendstoInLawJoint_of_restrict_perturb`, `tendstoInLaw_of_restrict_perturb`).
-/

public section

open BGW.Skorokhod Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SelfSimilarMarkovChains

private noncomputable def slowRadius (r : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  min n (if r n = 1 then n else
    Real.toNNReal (1 + 1 / Real.sqrt |(r n : ℝ) - 1|))

private theorem slowRadius_le (r : ℕ → ℝ≥0) (n : ℕ) : slowRadius r n ≤ n :=
  min_le_left _ _

private theorem slowRadius_tendsto (r : ℕ → ℝ≥0) (ht : Tendsto r atTop (𝓝 1)) :
    Tendsto (slowRadius r) atTop atTop := by
  have hδ : Tendsto (fun n => Real.sqrt |(r n : ℝ) - 1|) atTop (𝓝 0) := by
    have h := (continuous_sub_right (1 : ℝ)).continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp ht)
    simpa using h.abs.sqrt
  rw [tendsto_atTop]
  intro b
  by_cases hb : b = 0
  · simp [hb]
  have hbpos : 0 < (b : ℝ) + 1 := by positivity
  filter_upwards [tendsto_atTop.1 tendsto_natCast_atTop_atTop b,
    hδ.eventually (gt_mem_nhds (inv_pos.2 hbpos))] with n hn hδn
  apply le_min hn
  split_ifs with hr
  · exact hn
  have hs : 0 < Real.sqrt |(r n : ℝ) - 1| := by
    apply Real.sqrt_pos.2
    exact abs_pos.2 (sub_ne_zero.2 fun h => hr (NNReal.coe_injective h))
  have hbound : (b : ℝ) ≤ 1 / Real.sqrt |(r n : ℝ) - 1| := by
    rw [le_div_iff₀ hs]
    have hdiv : Real.sqrt |(r n : ℝ) - 1| < 1 / ((b : ℝ) + 1) := by
      simpa only [one_div] using hδn
    have hmul := (lt_div_iff₀ hbpos).1 hdiv
    nlinarith
  have hbq : (b : ℝ) ≤ 1 + 1 / Real.sqrt |(r n : ℝ) - 1| :=
    hbound.trans (le_add_of_nonneg_left zero_le_one)
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤
    1 + 1 / Real.sqrt |(r n : ℝ) - 1|)]
  exact hbq

private theorem slowRadius_mul_abs_sub_le (r : ℕ → ℝ≥0) (n : ℕ) :
    (slowRadius r n : ℝ) * |(r n : ℝ) - 1| ≤
      |(r n : ℝ) - 1| + Real.sqrt |(r n : ℝ) - 1| := by
  by_cases hr : r n = 1
  · have h : (r n : ℝ) = 1 := congrArg NNReal.toReal hr
    simp [h]
  have hδ : 0 < |(r n : ℝ) - 1| := abs_pos.2 (sub_ne_zero.2 fun h => hr (NNReal.coe_injective h))
  have hs : 0 < Real.sqrt |(r n : ℝ) - 1| := Real.sqrt_pos.2 hδ
  have hrad : (slowRadius r n : ℝ) ≤ 1 + 1 / Real.sqrt |(r n : ℝ) - 1| := by
    rw [slowRadius]
    simp only [hr, ↓reduceIte]
    exact (min_le_right _ _).trans_eq (Real.coe_toNNReal _ (by positivity))
  calc
    (slowRadius r n : ℝ) * |(r n : ℝ) - 1| ≤
        (1 + 1 / Real.sqrt |(r n : ℝ) - 1|) * |(r n : ℝ) - 1| :=
      mul_le_mul_of_nonneg_right hrad (abs_nonneg _)
    _ = |(r n : ℝ) - 1| + Real.sqrt |(r n : ℝ) - 1| := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      congr 1
      field_simp
      exact (Real.sq_sqrt hδ.le).symm

private theorem slowRadius_mul_abs_sub_tendsto (r : ℕ → ℝ≥0) (ht : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => (slowRadius r n : ℝ) * |(r n : ℝ) - 1|) atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => |(r n : ℝ) - 1|) atTop (𝓝 0) := by
    have h := (continuous_sub_right (1 : ℝ)).continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp ht)
    simpa using h.abs
  refine squeeze_zero (fun _ => mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))
    (fun n => slowRadius_mul_abs_sub_le r n) ?_
  simpa using hδ.add hδ.sqrt

private noncomputable def rescaledTimeChangeFun (c : ℝ≥0 ≃o ℝ≥0) (r R : ℝ≥0)
    (t : ℝ≥0) : ℝ≥0 :=
  if t ≤ R then c t / r else c R / r + (t - R)

private theorem rescaledTimeChangeFun_of_le {c : ℝ≥0 ≃o ℝ≥0} {r R t : ℝ≥0}
    (ht : t ≤ R) : rescaledTimeChangeFun c r R t = c t / r := by
  simp [rescaledTimeChangeFun, ht]

private theorem rescaledTimeChangeFun_of_lt {c : ℝ≥0 ≃o ℝ≥0} {r R t : ℝ≥0}
    (ht : R < t) : rescaledTimeChangeFun c r R t = c R / r + (t - R) := by
  simp [rescaledTimeChangeFun, not_le_of_gt ht]

private noncomputable def rescaledTimeChange (c : ℝ≥0 ≃o ℝ≥0) {r : ℝ≥0}
    (hr : 0 < r) (R : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 := by
  have hc : StrictMono (rescaledTimeChangeFun c r R) := by
    intro s t hst
    by_cases ht : t ≤ R
    · have hs : s ≤ R := hst.le.trans ht
      rw [rescaledTimeChangeFun_of_le ht, rescaledTimeChangeFun_of_le hs]
      exact div_lt_div_of_pos_right (c.strictMono hst) hr
    · rw [rescaledTimeChangeFun_of_lt (lt_of_not_ge ht)]
      by_cases hs : s ≤ R
      · rw [rescaledTimeChangeFun_of_le hs]
        exact (div_le_div_of_nonneg_right (c.monotone hs) hr.le).trans_lt
          (lt_add_of_pos_right _ (tsub_pos_of_lt (lt_of_not_ge ht)))
      · rw [rescaledTimeChangeFun_of_lt (lt_of_not_ge hs)]
        exact add_lt_add_right (tsub_lt_tsub_right_of_le (le_of_lt (lt_of_not_ge hs)) hst) _
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ hc) ?_
  intro u
  by_cases hu : u ≤ c R / r
  · have hrs : r * u ≤ c R := by
      have hurs : u * r ≤ c R := (le_div_iff₀ hr).1 hu
      simpa only [mul_comm] using hurs
    have hle : c.symm (r * u) ≤ R := by
      rw [← c.le_iff_le]
      simpa using hrs
    refine ⟨c.symm (r * u), ?_⟩
    change rescaledTimeChangeFun c r R (c.symm (r * u)) = u
    rw [rescaledTimeChangeFun_of_le hle]
    apply Subtype.ext
    simp [ne_of_gt hr]
  · refine ⟨R + (u - c R / r), ?_⟩
    have hgt : R < R + (u - c R / r) := by
      simpa using tsub_pos_of_lt (lt_of_not_ge hu)
    change rescaledTimeChangeFun c r R (R + (u - c R / r)) = u
    rw [rescaledTimeChangeFun_of_lt hgt]
    rw [add_tsub_cancel_left, add_tsub_cancel_of_le (le_of_lt (lt_of_not_ge hu))]

private theorem rescaledTimeChange_apply_of_le (c : ℝ≥0 ≃o ℝ≥0) {r : ℝ≥0}
    (hr : 0 < r) {R t : ℝ≥0} (ht : t ≤ R) :
    rescaledTimeChange c hr R t = c t / r := rescaledTimeChangeFun_of_le ht

private theorem rescaledTimeChange_apply_of_lt (c : ℝ≥0 ≃o ℝ≥0) {r : ℝ≥0}
    (hr : 0 < r) {R t : ℝ≥0} (ht : R < t) :
    rescaledTimeChange c hr R t = c R / r + (t - R) := rescaledTimeChangeFun_of_lt ht

private theorem div_sub_dist_le {a r R t : ℝ≥0} (hr : 0 < r) (ht : t ≤ R) :
    dist (a / r) t ≤ (dist a t + (R : ℝ) * |(r : ℝ) - 1|) / (r : ℝ) := by
  rw [NNReal.dist_eq, NNReal.dist_eq]
  have hr' : (0 : ℝ) < r := hr
  have htr : (t : ℝ) ≤ R := ht
  have heq : ((a / r : ℝ≥0) : ℝ) = (a : ℝ) / (r : ℝ) := rfl
  have hdecomp : (a : ℝ) / r - t =
      (((a : ℝ) - (t : ℝ)) + ((1 : ℝ) - (r : ℝ)) * (t : ℝ)) / r := by
    field_simp
    ring
  rw [heq, hdecomp, abs_div, abs_of_pos hr']
  apply div_le_div_of_nonneg_right _ hr'.le
  calc
    |(a : ℝ) - (t : ℝ) + ((1 : ℝ) - (r : ℝ)) * (t : ℝ)| ≤
      |(a : ℝ) - (t : ℝ)| + |((1 : ℝ) - (r : ℝ)) * (t : ℝ)| := abs_add_le _ _
    _ ≤ |(a : ℝ) - t| + |(r : ℝ) - 1| * R := by
      rw [abs_mul, abs_sub_comm (1 : ℝ) (r : ℝ)]
      have ht' : |(t : ℝ)| ≤ (R : ℝ) := by simpa using htr
      nlinarith [mul_le_mul_of_nonneg_left ht' (abs_nonneg ((r : ℝ) - 1))]
    _ = |(a : ℝ) - t| + (R : ℝ) * |(r : ℝ) - 1| := by ring

/-- Rescaling time by factors tending to one preserves local J₁ convergence. -/
theorem j1Tendsto_rescale
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : J1Tendsto f g) (r : ℕ → ℝ≥0)
    (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 1)) :
    J1Tendsto (fun n t => f n (r n * t)) g := by
  obtain ⟨c, hc, hcomp⟩ := hf
  have hrad := slowRadius_mul_abs_sub_tendsto r ht
  have hr' : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ht
  refine ⟨fun n => rescaledTimeChange (c n) (hr n) (slowRadius r n), ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hcr := (Metric.tendstoUniformly_iff.1 hc) (ε / 4) (by linarith)
    have hRsmall := hrad.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)
    have hrhalf := hr'.eventually (Ioi_mem_nhds (show (2⁻¹ : ℝ) < 1 by norm_num))
    filter_upwards [hcr, hRsmall, hrhalf] with n hcn hRn hrn t
    have hct : dist (c n t) t < ε / 4 := by simpa [dist_comm] using hcn t
    have hnum : dist (c n t) t + (slowRadius r n : ℝ) * |(r n : ℝ) - 1| < ε / 2 := by
      linarith
    have hden : ε / 2 < ε * (r n : ℝ) := by
      nlinarith [mul_lt_mul_of_pos_left hrn hε]
    by_cases hle : t ≤ slowRadius r n
    · rw [rescaledTimeChange_apply_of_le (c n) (hr n) hle]
      rw [id_eq, dist_comm t]
      exact (div_sub_dist_le (hr n) hle).trans_lt
        ((div_lt_iff₀ (show (0 : ℝ) < r n from hr n)).2 (hnum.trans hden))
    · rw [rescaledTimeChange_apply_of_lt _ _ (lt_of_not_ge hle)]
      rw [NNReal.dist_eq]
      have hreal : (t : ℝ) -
          (c n (slowRadius r n) / r n + (t - slowRadius r n) : ℝ≥0) =
          (slowRadius r n : ℝ) - (c n (slowRadius r n) / r n : ℝ≥0) := by
        rw [NNReal.coe_add, NNReal.coe_sub (le_of_lt (lt_of_not_ge hle))]
        ring
      change |(t : ℝ) - _| < ε
      rw [hreal, abs_sub_comm, ← NNReal.dist_eq]
      have hnum' : dist (c n (slowRadius r n)) (slowRadius r n) +
          (slowRadius r n : ℝ) * |(r n : ℝ) - 1| < ε / 2 := by
        have := hcn (slowRadius r n)
        rw [id_eq, dist_comm] at this
        linarith
      exact (div_sub_dist_le (hr n) le_rfl).trans_lt
        ((div_lt_iff₀ (show (0 : ℝ) < r n from hr n)).2 (hnum'.trans hden))
  · intro T
    have hlocal := hcomp T
    rw [Metric.tendstoUniformlyOn_iff] at hlocal ⊢
    intro ε hε
    filter_upwards [hlocal ε hε, (tendsto_atTop.1 (slowRadius_tendsto r ht)) T] with n hn hT t htT
    have htR : t ≤ slowRadius r n := htT.trans hT
    rw [rescaledTimeChange_apply_of_le (c n) (hr n) htR]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (hr n))]
    exact hn t htT

/-- Uniformly vanishing additive errors preserve local J₁ convergence. -/
theorem j1Tendsto_of_uniform_error
    {f f' : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : J1Tendsto f g)
    (herr : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f' n t - f n t) 0 atTop (Iic T)) :
    J1Tendsto f' g := by
  obtain ⟨c, hc, hcomp⟩ := hf
  refine ⟨c, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbase := (Metric.tendstoUniformlyOn_iff.1 (hcomp T)) (ε / 2) (half_pos hε)
  have he := (Metric.tendstoUniformlyOn_iff.1 (herr (T + 1))) (ε / 2) (half_pos hε)
  have hcT := (Metric.tendstoUniformly_iff.1 hc) 1 zero_lt_one
  filter_upwards [hbase, he, hcT] with n hn he' hcT' t ht
  have hcT'' : c n t ≤ T + 1 := by
    have htT : c n t ≤ c n T := (c n).monotone ht
    have hc_dist : dist T (c n T) < 1 := by simpa using hcT' T
    rw [NNReal.dist_eq] at hc_dist
    have hc_le : (c n T : ℝ) < (T : ℝ) + 1 := by
      have := (abs_lt.1 hc_dist).1
      linarith
    exact htT.trans (by exact_mod_cast hc_le.le)
  calc
    dist (g t) (f' n (c n t)) ≤
        dist (g t) (f n (c n t)) + dist (f n (c n t)) (f' n (c n t)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_comm] using hn t ht) (by
      have he'' := he' (c n t) hcT''
      simpa [Real.dist_eq, abs_sub_comm] using he'')
    _ = ε := add_halves ε

/-- The path marginal of joint convergence in law converges in law. -/
theorem TendstoInLawJoint.fst
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {ι : Type*} {u : Filter ι}
    {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {S : ∀ n, Ω n → E}
    {Z : Ω' → ℝ≥0 → ℝ} {R : Ω' → E}
    (h : TendstoInLawJoint u μ Y S ν Z R) : TendstoInLaw u μ Y ν Z := by
  rcases h with ⟨hmY, hmZ, hcY, hcZ, hlim⟩
  refine ⟨fun n => ⟨(hmY n).1, measurable_const.aemeasurable⟩,
    ⟨hmZ.1, measurable_const.aemeasurable⟩, hcY, hcZ, ?_⟩
  intro F hF hb hc
  let F' : (ℝ≥0 → ℝ) × E → ℝ := fun z => F (z.1, ())
  have hF' : Measurable F' := hF.comp (measurable_fst.prodMk measurable_const)
  obtain ⟨C, hC⟩ := hb
  have hb' : ∃ C, ∀ z, |F' z| ≤ C := ⟨C, fun z => hC (z.1, ())⟩
  have hc' : J1Continuous F' := by
    intro f g x y hf hg hj hxy
    exact hc f g (fun _ => ()) () hf hg hj tendsto_const_nhds
  exact hlim F' hF' hb' hc'

/-- The scalar marginal of joint convergence in law has convergent expectations. -/
theorem TendstoInLawJoint.snd
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ι : Type*} {u : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {S : ∀ n, Ω n → E}
    {Z : Ω' → ℝ≥0 → ℝ} {R : Ω' → E}
    (h : TendstoInLawJoint u μ Y S ν Z R) (F : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, F (S n ω) ∂μ n) u (𝓝 (∫ ω, F (R ω) ∂ν)) := by
  rcases h with ⟨hmY, hmZ, hcY, hcZ, hlim⟩
  let F' : (ℝ≥0 → ℝ) × E → ℝ := fun z => F z.2
  have hF' : Measurable F' := F.continuous.measurable.comp measurable_snd
  have hb' : ∃ C, ∀ z, |F' z| ≤ C :=
    ⟨‖F‖, fun z => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z.2⟩
  have hc' : J1Continuous F' := by
    intro f g x y hf hg hj hxy
    exact F.continuous.continuousAt.tendsto.comp hxy
  exact hlim F' hF' hb' hc'

/-- Joint convergence at infinity is unchanged by eventual almost sure replacement. -/
theorem tendstoInLawJoint_congr_eventually
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Y Y' : ∀ n, Ω n → ℝ≥0 → ℝ} {S S' : ∀ n, Ω n → E}
    {Z : Ω' → ℝ≥0 → ℝ} {R : Ω' → E}
    (h : TendstoInLawJoint atTop μ Y S ν Z R)
    (hY : ∀ᶠ n in atTop, Y' n =ᵐ[μ n] Y n)
    (hS : ∀ᶠ n in atTop, S' n =ᵐ[μ n] S n)
    (hmY : ∀ n, (∀ t, AEMeasurable (fun ω => Y' n ω t) (μ n)) ∧
      AEMeasurable (S' n) (μ n))
    (hcY : ∀ n, ∀ᵐ ω ∂μ n, IsCadlag (Y' n ω)) :
    TendstoInLawJoint atTop μ Y' S' ν Z R := by
  rcases h with ⟨_, hmZ, _, hcZ, hlim⟩
  refine ⟨hmY, hmZ, hcY, hcZ, ?_⟩
  intro F hF hb hc
  apply Tendsto.congr' _ (hlim F hF hb hc)
  filter_upwards [hY, hS] with n hn hs
  apply integral_congr_ae
  filter_upwards [hn, hs] with ω hy hs'
  rw [hy, hs']

/-- Joint convergence in law depends only on the joint distribution of path and scalar. -/
theorem tendstoInLawJoint_congr_law
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {Ω Ω₁ : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω₁ n)]
    {μ : ∀ n, Measure (Ω n)} {μ₁ : ∀ n, Measure (Ω₁ n)}
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Y : ∀ n, Ω n → ℝ≥0 → ℝ} {S : ∀ n, Ω n → E}
    {Y₁ : ∀ n, Ω₁ n → ℝ≥0 → ℝ} {S₁ : ∀ n, Ω₁ n → E}
    {Z : Ω' → ℝ≥0 → ℝ} {R : Ω' → E}
    (hmP : ∀ n, AEMeasurable (fun ω => (Y n ω, S n ω)) (μ n))
    (hmP₁ : ∀ n, AEMeasurable (fun ω => (Y₁ n ω, S₁ n ω)) (μ₁ n))
    (hlaw : ∀ n, (μ n).map (fun ω => (Y n ω, S n ω)) =
      (μ₁ n).map (fun ω => (Y₁ n ω, S₁ n ω)))
    (h : TendstoInLawJoint atTop μ Y S ν Z R)
    (hmY₁ : ∀ n, (∀ t, AEMeasurable (fun ω => Y₁ n ω t) (μ₁ n)) ∧
      AEMeasurable (S₁ n) (μ₁ n))
    (hcY₁ : ∀ n, ∀ᵐ ω ∂μ₁ n, IsCadlag (Y₁ n ω)) :
    TendstoInLawJoint atTop μ₁ Y₁ S₁ ν Z R := by
  rcases h with ⟨_, hmZ, _, hcZ, hlim⟩
  refine ⟨hmY₁, hmZ, hcY₁, hcZ, ?_⟩
  intro F hF hb hc
  apply Tendsto.congr _ (hlim F hF hb hc)
  intro n
  rw [← integral_map (hmP n) hF.aestronglyMeasurable,
    ← integral_map (hmP₁ n) hF.aestronglyMeasurable, hlaw n]

private noncomputable def perturbClippedIdentity (C : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-|C|) (min |C| x), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * |C|) (by
      intro x y
      have hb (z : ℝ) : -|C| ≤ max (-|C|) (min |C| z) ∧
          max (-|C|) (min |C| z) ≤ |C| :=
        ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
      change dist (max (-|C|) (min |C| x)) (max (-|C|) (min |C| y)) ≤ 2 * |C|
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])

private theorem perturbClippedIdentity_eq {C x : ℝ} (h : |x| ≤ C) :
    perturbClippedIdentity C x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp (h.trans (le_abs_self C))
  change max (-|C|) (min |C| x) = x
  rw [min_eq_right hr, max_eq_right hl]

/-- Joint convergence survives equivalent time scales and vanishing path and scalar errors. -/
theorem tendstoInLawJoint_of_restrict_perturb
    {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → DLoc) (S : ∀ n, Ω n → E)
    (Z : Ω' → DLoc) (R : Ω' → E)
    (Y' : ∀ n, Ω n → DLoc) (S' : ∀ n, Ω n → E)
    (r : ℕ+ → ℝ≥0) (φ : ℕ+ → E → E)
    (hY : ∀ n, Measurable (Y n)) (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R)
    (hY' : ∀ n, Measurable (Y' n)) (hS' : ∀ n, Measurable (S' n))
    (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop (𝓝 1))
    (hφ : ∀ x, Tendsto (fun q : ℕ+ × E => φ q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x))
    (hpath : ∀ (T : ℝ≥0) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {ω |
      ∃ t ≤ T, ε < |(Y' n ω).1 t - (Y n ω).1 (r n * t)|}) atTop (𝓝 0))
    (hscalar : ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {ω |
      ε < dist (S' n ω) (φ n (S n ω))}) atTop (𝓝 0))
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict (H k) (Y n ω), S n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω))))) :
    TendstoInLawJoint atTop μ (fun n ω => (Y' n ω).1) S' ν (fun ω => (Z ω).1) R := by
  have hmY (n : ℕ+) (t : ℝ≥0) : Measurable (fun w => (Y n w).1 t) :=
    (DLoc.measurable_eval t).comp (hY n)
  have hmY' (n : ℕ+) (t : ℝ≥0) : Measurable (fun w => (Y' n w).1 t) :=
    (DLoc.measurable_eval t).comp (hY' n)
  have hmZ (t : ℝ≥0) : Measurable (fun w => (Z w).1 t) := (DLoc.measurable_eval t).comp hZ
  let badPath (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    ∃ t ≤ (k : ℝ≥0), 1 / ((k : ℝ) + 1) < |(Y' n ω).1 t - (Y n ω).1 (r n * t)|}
  let badScalar (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    1 / ((k : ℝ) + 1) < dist (S' n ω) (φ n (S n ω))}
  let good (k : ℕ) (n : ℕ+) : Set (Ω n) := (badPath k n)ᶜ ∩ (badScalar k n)ᶜ
  have hbadPath (k : ℕ) : Tendsto (fun n => μ n (badPath k n)) atTop (𝓝 0) :=
    hpath (k : ℝ≥0) (by positivity)
  have hbadScalar (k : ℕ) : Tendsto (fun n => μ n (badScalar k n)) atTop (𝓝 0) :=
    hscalar (by positivity)
  have hgood (k : ℕ) : Tendsto (fun n => μ n (good k n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (g := fun _ => 0) (h := fun n => μ n (badPath k n) + μ n (badScalar k n))
    · simpa using (hbadPath k).add (hbadScalar k)
    · exact fun _ => bot_le
    · intro n
      change μ n ((badPath k n)ᶜ ∩ (badScalar k n)ᶜ)ᶜ ≤ _
      rw [compl_inter, compl_compl, compl_compl]
      exact measure_union_le _ _
  have herr : Tendsto (fun k => limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop)
      atTop (𝓝 0) := by
    have he (k : ℕ) : limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop = 0 := (hgood k).limsup_eq
    simp_rw [he]
    exact tendsto_const_nhds
  have hmY0 (n : ℕ+) : (∀ t, AEMeasurable (fun ω => (Y' n ω).1 t) (μ n)) ∧
      AEMeasurable (S' n) (μ n) := ⟨fun t => (hmY' n t).aemeasurable, (hS' n).aemeasurable⟩
  refine ⟨hmY0, ⟨fun t => (hmZ t).aemeasurable, hR.aemeasurable⟩,
    fun n => Eventually.of_forall fun w => (Y' n w).2,
    Eventually.of_forall fun w => (Z w).2, ?_⟩
  intro F hF hbounded hcont
  let f (n : ℕ+) (w : Ω n) := F ((Y' n w).1, S' n w)
  let g (w : Ω') := F ((Z w).1, R w)
  have hf (n : ℕ+) : Measurable (f n) := hF.comp ((Measurable.of_eval (hmY' n)).prodMk (hS' n))
  have hg : Measurable g := hF.comp ((Measurable.of_eval hmZ).prodMk hR)
  let U (k : ℕ) (n : ℕ+) (w : Ω n) := (DLoc.restrict (H k) (Y n w), S n w)
  let V (k : ℕ) (w : Ω') := (DLoc.restrict (H k) (Z w), R w)
  have hU (k : ℕ) (n : ℕ+) : Measurable (U k n) :=
    ((DLoc.measurable_restrict (H k)).comp (hY n)).prodMk (hS n)
  have hV (k : ℕ) : Measurable (V k) :=
    ((DLoc.measurable_restrict (H k)).comp hZ).prodMk hR
  have hweak := tendsto_law_of_diagonal_closed U V f g good hU hV hf hg hconv herr
    (Eventually.of_forall (fun w k n z hk hkn hz hd => by
      have hn : Tendsto n atTop atTop := by
        rw [tendsto_atTop]
        intro b
        filter_upwards [tendsto_atTop.1 hk (b : ℕ)] with j hj
        exact (lt_of_le_of_lt hj (hkn j)).le
      have hbasepath : Tendsto
          (fun j => dist (DLoc.restrict (H (k j)) (Z w))
            (DLoc.restrict (H (k j)) (Y (n j) (z j)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hd
        rw [dist_comm, Prod.dist_eq]
        exact le_max_left _ _
      have hbaseScalar : Tendsto (fun j => S (n j) (z j)) atTop (𝓝 (R w)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hd
        rw [Prod.dist_eq]
        exact le_max_right _ _
      have hJbase : J1Tendsto (fun j => (Y (n j) (z j)).1) (Z w).1 :=
        j1Tendsto_of_restrict_dist _ _ (H ∘ k) (hH.comp hk) hbasepath
      have hJrescale : J1Tendsto
          (fun j t => (Y (n j) (z j)).1 (r (n j) * t)) (Z w).1 :=
        j1Tendsto_rescale hJbase (r ∘ n) (fun j => hr (n j)) (htr.comp hn)
      have htol : Tendsto (fun j => 1 / ((k j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
      have herror : ∀ T : ℝ≥0, TendstoUniformlyOn
          (fun j t => (Y' (n j) (z j)).1 t - (Y (n j) (z j)).1 (r (n j) * t))
          0 atTop (Iic T) := by
        intro T
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [htol.eventually_lt_const hε,
          (tendsto_atTop.1 (tendsto_natCast_atTop_atTop.comp hk)) T] with j hj hT t ht
        have htk : t ≤ (k j : ℝ≥0) := ht.trans hT
        have hnot : ¬1 / ((k j : ℝ) + 1) <
            |(Y' (n j) (z j)).1 t - (Y (n j) (z j)).1 (r (n j) * t)| := by
          intro hbad
          exact (hz j).1 ⟨t, htk, hbad⟩
        have habs : |(Y' (n j) (z j)).1 t - (Y (n j) (z j)).1 (r (n j) * t)| < ε :=
          (not_lt.1 hnot).trans_lt hj
        simpa [Real.dist_eq, abs_sub_comm] using habs
      have hJ : J1Tendsto (fun j => (Y' (n j) (z j)).1) (Z w).1 :=
        j1Tendsto_of_uniform_error hJrescale herror
      have hφlim : Tendsto (fun j => φ (n j) (S (n j) (z j))) atTop (𝓝 (R w)) :=
        (hφ (R w)).comp (hn.prodMk hbaseScalar)
      have hφdist : Tendsto (fun j => dist (φ (n j) (S (n j) (z j))) (R w)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 hφlim
      have herrorScalar : Tendsto (fun j => dist (S' (n j) (z j)) (φ (n j) (S (n j) (z j))))
          atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => dist_nonneg) _ htol
        intro j
        exact not_lt.1 fun hbad => (hz j).2 hbad
      have hSlim : Tendsto (fun j => S' (n j) (z j)) atTop (𝓝 (R w)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hsum : Tendsto (fun j => dist (S' (n j) (z j)) (φ (n j) (S (n j) (z j))) +
            dist (φ (n j) (S (n j) (z j))) (R w)) atTop (𝓝 0) := by
          simpa using herrorScalar.add hφdist
        apply squeeze_zero (fun _ => dist_nonneg) _ hsum
        intro j
        exact dist_triangle _ _ _
      exact hcont (fun j => (Y' (n j) (z j)).1) (Z w).1 (fun j => S' (n j) (z j)) (R w)
        (fun j => (Y' (n j) (z j)).2) (Z w).2 hJ hSlim))
  obtain ⟨C, hC⟩ := hbounded
  have hsource (n : ℕ+) :
      (∫ x, perturbClippedIdentity C x ∂(μ n).map (f n)) = ∫ w, f n w ∂μ n := by
    rw [integral_map (hf n).aemeasurable
      (perturbClippedIdentity C).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => perturbClippedIdentity_eq (hC _))
  have htarget :
      (∫ x, perturbClippedIdentity C x ∂ν.map g) = ∫ w, g w ∂ν := by
    rw [integral_map hg.aemeasurable (perturbClippedIdentity C).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => perturbClippedIdentity_eq (hC _))
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    (perturbClippedIdentity C)
  change Tendsto (fun n => ∫ x, perturbClippedIdentity C x ∂(μ n).map (f n)) atTop
    (𝓝 (∫ x, perturbClippedIdentity C x ∂ν.map g)) at hlim
  rw [htarget] at hlim
  exact hlim.congr hsource

private theorem perturbProbabilityMap_comp {W X V : Type*}
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace V]
    (p : ProbabilityMeasure W) {f : W → X} {g : X → V} (hf : Measurable f) (hg : Measurable g) :
    ProbabilityMeasure.map (ProbabilityMeasure.map p f) g =
      ProbabilityMeasure.map p (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

/-- Path convergence in law survives equivalent time scales and vanishing uniform errors. -/
theorem tendstoInLaw_of_restrict_perturb
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → DLoc) (Z : Ω' → DLoc) (Y' : ∀ n, Ω n → DLoc)
    (r : ℕ+ → ℝ≥0)
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z) (hY' : ∀ n, Measurable (Y' n))
    (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop (𝓝 1))
    (hpath : ∀ (T : ℝ≥0) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {ω |
      ∃ t ≤ T, ε < |(Y' n ω).1 t - (Y n ω).1 (r n * t)|}) atTop (𝓝 0))
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict (H k) (Y n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω))))) :
    TendstoInLaw atTop μ (fun n ω => (Y' n ω).1) ν (fun ω => (Z ω).1) := by
  have hφ : ∀ x : Unit, Tendsto (fun q : ℕ+ × Unit => ()) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
    intro x
    simpa only [Subsingleton.elim x ()] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ+ × Unit => ()) (atTop ×ˢ 𝓝 x) (𝓝 ()))
  have hscalar : ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {ω |
      ε < dist (() : Unit) (() : Unit)}) atTop (𝓝 0) := by
    intro ε hε
    simp [not_lt_of_ge hε.le]
  have hconv' : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict (H k) (Y n ω), ()))) atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), ())))) := by
    intro k
    let addUnit (x : D (H k : ℝ) ℝ) : D (H k : ℝ) ℝ × Unit := (x, ())
    have hcontinuous : Continuous addUnit := continuous_id.prodMk continuous_const
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hconv k) hcontinuous
    have hs (n : ℕ+) := perturbProbabilityMap_comp
      (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
      ((DLoc.measurable_restrict (H k)).comp (hY n)) hcontinuous.measurable
    have hz := perturbProbabilityMap_comp (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
      ((DLoc.measurable_restrict (H k)).comp hZ) hcontinuous.measurable
    exact hz ▸ h.congr hs
  exact TendstoInLawJoint.fst (tendstoInLawJoint_of_restrict_perturb
    Y (fun _ _ => ()) Z (fun _ => ()) Y' (fun _ _ => ()) r (fun _ _ => ())
    hY (fun _ => measurable_const) hZ measurable_const hY' (fun _ => measurable_const)
    hr htr hφ hpath hscalar H hH hconv')

end SelfSimilarMarkovChains
