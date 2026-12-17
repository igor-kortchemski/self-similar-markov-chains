/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.PoissonCountsArrivals
public import SelfSimilarMarkovChains.Convergence.Perturbation

/-!
# From the Poisson time scale to deterministic times

Local J₁ convergence is stable under time changes that tend to the identity on compact intervals,
for deterministic paths and then in law. The piecewise linear interpolation of the arrival times of
a unit Poisson clock is such a time change, and turns a sequence sampled at the Poisson counts into
the same sequence sampled at the integer parts of the deterministic times.
-/

public section

open BGW.Probability.TimeChange BGW.Skorokhod Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SelfSimilarMarkovChains

/-! ## Deterministic time changes -/

private theorem exists_orderIso_eq_on (c : ℝ≥0 ≃o ℝ≥0) (R : ℝ≥0) :
    ∃ e : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ R, e t = c t) ∧ ∀ t, R < t → e t = c R + (t - R) := by
  let F (t : ℝ≥0) : ℝ≥0 := if t ≤ R then c t else c R + (t - R)
  have hle {t : ℝ≥0} (ht : t ≤ R) : F t = c t := by simp [F, ht]
  have hgt {t : ℝ≥0} (ht : R < t) : F t = c R + (t - R) := by simp [F, not_le_of_gt ht]
  have hF : StrictMono F := by
    intro s t hst
    by_cases ht : t ≤ R
    · rw [hle ht, hle (hst.le.trans ht)]
      exact c.strictMono hst
    · have ht' := lt_of_not_ge ht
      rw [hgt ht']
      by_cases hs : s ≤ R
      · rw [hle hs]
        exact (c.monotone hs).trans_lt (lt_add_of_pos_right _ (tsub_pos_of_lt ht'))
      · have hs' := lt_of_not_ge hs
        rw [hgt hs']
        exact add_lt_add_right (tsub_lt_tsub_right_of_le hs'.le hst) _
  have hsurj : Function.Surjective F := by
    intro u
    by_cases hu : u ≤ c R
    · refine ⟨c.symm u, ?_⟩
      rw [hle (by rw [← c.le_iff_le]; simpa using hu), c.apply_symm_apply]
    · have hu' := lt_of_not_ge hu
      refine ⟨R + (u - c R), ?_⟩
      rw [hgt (lt_add_of_pos_right _ (tsub_pos_of_lt hu')), add_tsub_cancel_left,
        add_tsub_cancel_of_le hu'.le]
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hF) hsurj,
    fun t ht => hle ht, fun t ht => hgt ht⟩

/-- Time changes tending to the identity on compact intervals agree, on compact intervals and
eventually, with time changes tending to the identity uniformly on the half-line. -/
theorem exists_tendstoUniformly_timeChange (ψ : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hψ : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => ψ n t) id atTop (Iic T)) :
    ∃ e : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => e n t) id atTop ∧
      ∀ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≤ T, e n t = ψ n t := by
  classical
  let P (n k : ℕ) : Prop := k = 0 ∨ ∀ t ≤ (k : ℝ≥0), dist (ψ n t) t < 1 / ((k : ℝ) + 1)
  let k (n : ℕ) : ℕ := Nat.findGreatest (P n) n
  have hk (n : ℕ) : P n (k n) := Nat.findGreatest_spec (P := P n) (Nat.zero_le n) (Or.inl rfl)
  have hktop : Tendsto k atTop atTop := by
    rw [tendsto_atTop]
    intro K
    have h := Metric.tendstoUniformlyOn_iff.1 (hψ K) (1 / ((K : ℝ) + 1)) (by positivity)
    filter_upwards [h, eventually_ge_atTop K] with n hn hKn
    exact Nat.le_findGreatest hKn (Or.inr fun t ht => by simpa [dist_comm] using hn t ht)
  choose e hele hegt using fun n => exists_orderIso_eq_on (ψ n) (k n : ℝ≥0)
  have htol : Tendsto (fun n => 1 / ((k n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hktop
  refine ⟨e, ?_, fun T => ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hktop.eventually_ge_atTop 1, htol.eventually_lt_const hε] with n hn hsmall t
    have hb := (hk n).resolve_left (by omega)
    rw [id_eq, dist_comm]
    rcases le_or_gt t (k n : ℝ≥0) with ht | ht
    · rw [hele n t ht]
      exact (hb t ht).trans hsmall
    · have h := (hb _ le_rfl).trans hsmall
      rw [hegt n t ht]
      rw [NNReal.dist_eq] at h ⊢
      rw [NNReal.coe_add, NNReal.coe_sub ht.le]
      rwa [show (ψ n (k n : ℝ≥0) : ℝ) + ((t : ℝ) - ((k n : ℝ≥0) : ℝ)) - t =
        ψ n (k n : ℝ≥0) - ((k n : ℝ≥0) : ℝ) by ring]
  · filter_upwards [(tendsto_natCast_atTop_atTop.comp hktop).eventually_ge_atTop T] with n hn t ht
    exact hele n t (ht.trans hn)

/-- Local J₁ convergence is preserved by time changes tending to the identity on compact
intervals. -/
theorem j1Tendsto_comp_orderIso
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : J1Tendsto f g) (φ : ℕ → ℝ≥0 ≃o ℝ≥0)
    (hφ : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => φ n t) id atTop (Iic T)) :
    J1Tendsto (fun n t => f n (φ n t)) g := by
  obtain ⟨c, hc, hcomp⟩ := hf
  have hψ : ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n t => (c n).trans (φ n).symm t) id atTop (Iic T) := by
    intro T
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hφ (T + 2)) _ hδ,
      Metric.tendstoUniformly_iff.1 hc _ hδ] with n hn hcn t ht
    change dist t ((φ n).symm (c n t)) < ε
    have hs : φ n ((φ n).symm (c n t)) = c n t := (φ n).apply_symm_apply _
    have hct : dist t (c n t) < min (ε / 2) 1 := hcn t
    have htT : (t : ℝ) ≤ T := ht
    have hsT : (φ n).symm (c n t) ≤ T + 2 := by
      by_contra hlt
      have hmono := (φ n).monotone (lt_of_not_ge hlt).le
      rw [hs] at hmono
      have hmono' : (φ n (T + 2) : ℝ) ≤ c n t := hmono
      have h1 : dist (T + 2) (φ n (T + 2)) < 1 :=
        (hn (T + 2) (mem_Iic.2 le_rfl)).trans_le (min_le_right _ _)
      have h2 := hct.trans_le (min_le_right _ _)
      rw [NNReal.dist_eq, abs_lt] at h1 h2
      have h3 : ((T + 2 : ℝ≥0) : ℝ) = T + 2 := by push_cast; rfl
      rw [h3] at h1
      linarith [h1.2, h2.1]
    have h1 := hn _ hsT
    rw [id_eq, hs] at h1
    calc
      dist t ((φ n).symm (c n t)) ≤ dist t (c n t) + dist (c n t) ((φ n).symm (c n t)) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hct.trans_le (min_le_left _ _))
        (by rw [dist_comm]; exact h1.trans_le (min_le_left _ _))
      _ = ε := add_halves ε
  obtain ⟨e, he, heq⟩ := exists_tendstoUniformly_timeChange _ hψ
  refine ⟨e, he, fun T => (hcomp T).congr ?_⟩
  filter_upwards [heq T] with n hn t ht
  change f n (c n t) = f n (φ n (e n t))
  rw [hn t ht]
  exact congrArg (f n) ((φ n).apply_symm_apply _).symm

/-! ## A transfer principle for joint convergence in law -/

private noncomputable def floorClippedIdentity (C : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-|C|) (min |C| x), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * |C|) (by
      intro x y
      have hb (z : ℝ) : -|C| ≤ max (-|C|) (min |C| z) ∧ max (-|C|) (min |C| z) ≤ |C| :=
        ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
      change dist (max (-|C|) (min |C| x)) (max (-|C|) (min |C| y)) ≤ 2 * |C|
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])

private theorem floorClippedIdentity_eq {C x : ℝ} (h : |x| ≤ C) :
    floorClippedIdentity C x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp (h.trans (le_abs_self C))
  change max (-|C|) (min |C| x) = x
  rw [min_eq_right hr, max_eq_right hl]

/-- Joint convergence on compact intervals transfers from `(Y, S)` to `(Y', S')` when, along good
events of probability tending to one, deterministic convergence of the first pair implies that of
the second. -/
theorem tendstoInLawJoint_of_restrict_good
    {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → DLoc) (S : ∀ n, Ω n → E)
    (Z : Ω' → DLoc) (R : Ω' → E)
    (Y' : ∀ n, Ω n → DLoc) (S' : ∀ n, Ω n → E)
    (hY : ∀ n, Measurable (Y n)) (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R)
    (hY' : ∀ n, Measurable (Y' n)) (hS' : ∀ n, Measurable (S' n))
    (good : ℕ → ∀ n, Set (Ω n))
    (hgood : ∀ k, Tendsto (fun n => μ n (good k n)ᶜ) atTop (𝓝 0))
    (hdiag : ∀ (k : ℕ → ℕ) (n : ℕ → ℕ+) (z : ∀ j, Ω (n j)) (x : DLoc) (y : E),
      Tendsto k atTop atTop → Tendsto n atTop atTop → (∀ j, z j ∈ good (k j) (n j)) →
      J1Tendsto (fun j => (Y (n j) (z j)).1) x.1 →
      Tendsto (fun j => S (n j) (z j)) atTop (𝓝 y) →
      J1Tendsto (fun j => (Y' (n j) (z j)).1) x.1 ∧
        Tendsto (fun j => S' (n j) (z j)) atTop (𝓝 y))
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict (H k) (Y n ω), S n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω))))) :
    TendstoInLawJoint atTop μ (fun n ω => (Y' n ω).1) S' ν (fun ω => (Z ω).1) R := by
  have hmY' (n : ℕ+) (t : ℝ≥0) : Measurable (fun w => (Y' n w).1 t) :=
    (DLoc.measurable_eval t).comp (hY' n)
  have hmZ (t : ℝ≥0) : Measurable (fun w => (Z w).1 t) := (DLoc.measurable_eval t).comp hZ
  have herr : Tendsto (fun k => limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop)
      atTop (𝓝 0) := by
    have he (k : ℕ) : limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop = 0 := (hgood k).limsup_eq
    simp_rw [he]
    exact tendsto_const_nhds
  refine ⟨fun n => ⟨fun t => (hmY' n t).aemeasurable, (hS' n).aemeasurable⟩,
    ⟨fun t => (hmZ t).aemeasurable, hR.aemeasurable⟩,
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
      obtain ⟨hJ, hSlim⟩ := hdiag k n z (Z w) (R w) hk hn hz
        (j1Tendsto_of_restrict_dist _ _ (H ∘ k) (hH.comp hk) hbasepath) hbaseScalar
      exact hcont (fun j => (Y' (n j) (z j)).1) (Z w).1 (fun j => S' (n j) (z j)) (R w)
        (fun j => (Y' (n j) (z j)).2) (Z w).2 hJ hSlim))
  obtain ⟨C, hC⟩ := hbounded
  have hsource (n : ℕ+) :
      (∫ x, floorClippedIdentity C x ∂(μ n).map (f n)) = ∫ w, f n w ∂μ n := by
    rw [integral_map (hf n).aemeasurable
      (floorClippedIdentity C).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => floorClippedIdentity_eq (hC _))
  have htarget :
      (∫ x, floorClippedIdentity C x ∂ν.map g) = ∫ w, g w ∂ν := by
    rw [integral_map hg.aemeasurable (floorClippedIdentity C).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => floorClippedIdentity_eq (hC _))
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    (floorClippedIdentity C)
  change Tendsto (fun n => ∫ x, floorClippedIdentity C x ∂(μ n).map (f n)) atTop
    (𝓝 (∫ x, floorClippedIdentity C x ∂ν.map g)) at hlim
  rw [htarget] at hlim
  exact hlim.congr hsource

/-! ## Random time changes -/

/-- Joint convergence survives random time changes of the paths that tend to the identity in
probability on compact intervals, and vanishing scalar errors. -/
theorem tendstoInLawJoint_of_restrict_timeChange
    {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (Y : ∀ n, Ω n → DLoc) (S : ∀ n, Ω n → E)
    (Z : Ω' → DLoc) (R : Ω' → E)
    (Y' : ∀ n, Ω n → DLoc) (S' : ∀ n, Ω n → E)
    (φ : ℕ+ → E → E)
    (hY : ∀ n, Measurable (Y n)) (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R)
    (hY' : ∀ n, Measurable (Y' n)) (hS' : ∀ n, Measurable (S' n))
    (hφ : ∀ x, Tendsto (fun q : ℕ+ × E => φ q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x))
    (hpath : ∀ (T : ℝ≥0) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {ω |
      ¬∃ ψ : ℝ≥0 ≃o ℝ≥0, (∀ t, (Y' n ω).1 t = (Y n ω).1 (ψ t)) ∧
        ∀ t ≤ T, dist (ψ t) t ≤ ε}) atTop (𝓝 0))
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
  let badPath (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    ¬∃ ψ : ℝ≥0 ≃o ℝ≥0, (∀ t, (Y' n ω).1 t = (Y n ω).1 (ψ t)) ∧
      ∀ t ≤ (k : ℝ≥0), dist (ψ t) t ≤ 1 / ((k : ℝ) + 1)}
  let badScalar (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    1 / ((k : ℝ) + 1) < dist (S' n ω) (φ n (S n ω))}
  refine tendstoInLawJoint_of_restrict_good Y S Z R Y' S' hY hS hZ hR hY' hS'
    (fun k n => (badPath k n)ᶜ ∩ (badScalar k n)ᶜ) (fun k => ?_) ?_ H hH hconv
  · have hbadPath : Tendsto (fun n => μ n (badPath k n)) atTop (𝓝 0) :=
      hpath (k : ℝ≥0) (by positivity)
    have hbadScalar : Tendsto (fun n => μ n (badScalar k n)) atTop (𝓝 0) :=
      hscalar (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hbadPath.add hbadScalar) (fun _ => bot_le) (fun n => ?_)
    change μ n ((badPath k n)ᶜ ∩ (badScalar k n)ᶜ)ᶜ ≤ _
    rw [compl_inter, compl_compl, compl_compl]
    exact measure_union_le _ _
  · intro k n z x y hk hn hz hJ hScalar
    have htol : Tendsto (fun j => 1 / ((k j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
    choose ψ hψeq hψclose using fun j => not_not.1 (hz j).1
    have hψ : ∀ T : ℝ≥0, TendstoUniformlyOn (fun j t => ψ j t) id atTop (Iic T) := by
      intro T
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [htol.eventually_lt_const hε,
        (tendsto_natCast_atTop_atTop.comp hk).eventually_ge_atTop T] with j hj hT t ht
      rw [id_eq, dist_comm]
      exact (hψclose j t (le_trans ht hT)).trans_lt hj
    constructor
    · have h := j1Tendsto_comp_orderIso hJ ψ hψ
      have heq : (fun j => (Y' (n j) (z j)).1) = fun j t => (Y (n j) (z j)).1 (ψ j t) :=
        funext fun j => funext (hψeq j)
      rwa [heq]
    · have hφlim : Tendsto (fun j => φ (n j) (S (n j) (z j))) atTop (𝓝 y) :=
        (hφ y).comp (hn.prodMk hScalar)
      have hsum : Tendsto (fun j => 1 / ((k j : ℝ) + 1) +
          dist (φ (n j) (S (n j) (z j))) y) atTop (𝓝 0) := by
        simpa using htol.add (tendsto_iff_dist_tendsto_zero.1 hφlim)
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hsum
      have hj : ¬1 / ((k j : ℝ) + 1) < dist (S' (n j) (z j)) (φ (n j) (S (n j) (z j))) :=
        (hz j).2
      exact (dist_triangle _ _ _).trans (add_le_add_left (not_lt.1 hj) _)

/-! ## The time change of a Poisson clock -/

private theorem exists_orderIso_interlacing {A : ℕ → ℝ} (h0 : A 0 = 0) (hA : StrictMono A)
    (htop : Tendsto A atTop atTop) :
    ∃ ψ : ℝ≥0 ≃o ℝ≥0, ∀ u : ℝ≥0, A ⌊(u : ℝ)⌋₊ ≤ ψ u ∧ (ψ u : ℝ) < A (⌊(u : ℝ)⌋₊ + 1) := by
  let G (u : ℝ≥0) : ℝ :=
    A ⌊(u : ℝ)⌋₊ + ((u : ℝ) - ⌊(u : ℝ)⌋₊) * (A (⌊(u : ℝ)⌋₊ + 1) - A ⌊(u : ℝ)⌋₊)
  have hpos (k : ℕ) : 0 < A (k + 1) - A k := sub_pos.2 (hA k.lt_succ_self)
  have hnn (k : ℕ) : 0 ≤ A k := h0 ▸ hA.monotone (Nat.zero_le k)
  have hGl (u : ℝ≥0) : A ⌊(u : ℝ)⌋₊ ≤ G u :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (Nat.floor_le u.2)) (hpos _).le)
  have hGu (u : ℝ≥0) : G u < A (⌊(u : ℝ)⌋₊ + 1) := by
    have h := mul_lt_mul_of_pos_right
      (show (u : ℝ) - ⌊(u : ℝ)⌋₊ < 1 by linarith [Nat.lt_floor_add_one (u : ℝ)])
      (hpos ⌊(u : ℝ)⌋₊)
    simp only [G]
    linarith
  have hG : StrictMono G := by
    intro u w huw
    have huw' : (u : ℝ) < w := huw
    rcases (Nat.floor_mono huw'.le).eq_or_lt with h | h
    · simp only [G]
      rw [← h]
      exact add_lt_add_right
        (mul_lt_mul_of_pos_right (sub_lt_sub_right huw' _) (hpos _)) _
    · exact (hGu u).trans_le ((hA.monotone h).trans (hGl w))
  let F (u : ℝ≥0) : ℝ≥0 := ⟨G u, (hnn _).trans (hGl u)⟩
  have hF : StrictMono F := fun _ _ h => hG h
  have hsurj : Function.Surjective F := by
    classical
    intro y
    have hex : ∃ k, (y : ℝ) < A (k + 1) :=
      ((htop.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop (y : ℝ)).exists
    obtain ⟨k, hk1, hkmin⟩ : ∃ k, (y : ℝ) < A (k + 1) ∧ ∀ m < k, ¬(y : ℝ) < A (m + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
    have hk0 : A k ≤ y := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, h0]
        exact y.2
      · have hm := hkmin (k - 1) (by omega)
        rw [Nat.sub_add_cancel h] at hm
        exact not_lt.1 hm
    let θ := ((y : ℝ) - A k) / (A (k + 1) - A k)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hk0) (hpos k).le
    have hθ1 : θ < 1 := (div_lt_one (hpos k)).2 (by linarith)
    let u : ℝ≥0 := ⟨k + θ, by positivity⟩
    have hu : ⌊(u : ℝ)⌋₊ = k := (Nat.floor_eq_iff (NNReal.coe_nonneg u)).2
      ⟨show (k : ℝ) ≤ k + θ by linarith, show (k : ℝ) + θ < k + 1 by linarith⟩
    refine ⟨u, Subtype.ext ?_⟩
    change G u = y
    simp only [G, hu]
    change A k + ((k : ℝ) + θ - k) * (A (k + 1) - A k) = y
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (hpos k).ne']
    ring
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hF) hsurj,
    fun u => ⟨hGl u, hGu u⟩⟩

/-- Almost surely, at every scale, a time change turns a unit Poisson clock into the integer part
of deterministic time. -/
theorem ae_exists_orderIso_poissonClock_eq_floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N) :
    ∀ᵐ ω ∂μ, ∀ v : ℝ, 0 < v →
      ∃ ψ : ℝ≥0 ≃o ℝ≥0, ∀ t : ℝ≥0, N ω (v * ψ t) = (⌊v * (t : ℝ)⌋₊ : ℝ) := by
  filter_upwards [ae_exists_arrivals hN] with ω hω v hv
  obtain ⟨A, h0, hA, htop, -, hlevel⟩ := hω v hv
  obtain ⟨ψ, hψ⟩ := exists_orderIso_interlacing h0 hA htop
  let w : ℝ≥0 := ⟨v, hv.le⟩
  have hw : 0 < w := hv
  refine ⟨(OrderIso.mulLeft₀ w hw).trans ψ, fun t => ?_⟩
  change N ω (v * ψ (w * t)) = _
  obtain ⟨h1, h2⟩ := hψ (w * t)
  change A ⌊v * (t : ℝ)⌋₊ ≤ _ at h1
  change _ < A (⌊v * (t : ℝ)⌋₊ + 1) at h2
  obtain ⟨j, hj⟩ := hN.2.2.2.2.1 ω (v * ψ (w * t))
  have h1' := (hlevel _ _ (NNReal.coe_nonneg _)).2 h1
  have h2' : ¬((⌊v * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ N ω (v * ψ (w * t)) :=
    fun h => h2.not_ge ((hlevel _ _ (NNReal.coe_nonneg _)).1 h)
  rw [hj] at h1' h2' ⊢
  rw [Nat.cast_le] at h1' h2'
  rw [Nat.cast_inj]
  omega

private theorem abs_sub_le_of_clock_close {N : ℝ → ℝ} (hmono : Monotone N) {v R δ s t : ℝ}
    (hv : 0 < v) (hδ : 0 ≤ δ) (hclose : ∀ u ∈ Icc 0 R, |N (v * u) / v - u| ≤ δ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hR : t + δ < R) (hst : N (v * s) = (⌊v * t⌋₊ : ℝ)) :
    |s - t| ≤ δ + 1 / v := by
  have hle : (⌊v * t⌋₊ : ℝ) / v ≤ t := by
    rw [div_le_iff₀ hv, mul_comm t]
    exact Nat.floor_le (by positivity)
  have hge : t - 1 / v < (⌊v * t⌋₊ : ℝ) / v := by
    rw [lt_div_iff₀ hv, sub_mul, one_div_mul_cancel hv.ne', mul_comm t]
    linarith [Nat.lt_floor_add_one (v * t)]
  have hsR : s ≤ R := by
    by_contra h
    have h1 := hmono (mul_le_mul_of_nonneg_left (lt_of_not_ge h).le hv.le)
    rw [hst] at h1
    have h2 := div_le_div_of_nonneg_right h1 hv.le
    have h3 := (abs_le.1 (hclose R ⟨by linarith, le_rfl⟩)).1
    linarith
  have h := abs_le.1 (hclose s ⟨hs, hsR⟩)
  rw [hst] at h
  have hv' := one_div_pos.2 hv
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

private theorem tendsto_measure_clock_deviation
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {N : ∀ n, Ω n → ℝ → ℝ} (hN : ∀ n, IsUnitPoissonClock (μ n) (N n))
    {v : ℕ+ → ℝ} (hvtop : Tendsto v atTop atTop) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ n {ω | ∃ t ∈ Icc 0 R, δ < |N n ω (v n * t) / v n - t|})
      atTop (𝓝 0) := by
  have hsucc : Tendsto Nat.succPNat atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b : ℕ)] with k hk
    exact PNat.coe_le_coe _ _ |>.1 (hk.trans (Nat.le_succ k))
  have hpred : Tendsto PNat.natPred atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b.succPNat] with n hn
    have h : b + 1 ≤ (n : ℕ) := hn
    change b ≤ (n : ℕ) - 1
    omega
  let p (n : ℕ+) : ℝ := (μ n).real {ω | ∃ t ∈ Icc 0 R, δ < |N n ω (v n * t) / v n - t|}
  have h := (tendsto_measureReal_poissonClock_uniform_sub
    (fun k => (⟨μ k.succPNat, inferInstance⟩ : ProbabilityMeasure (Ω k.succPNat)))
    (fun k => hN k.succPNat) (hvtop.comp hsucc) R δ hδ).comp hpred
  have hp : Tendsto p atTop (𝓝 0) :=
    h.congr fun n => congrArg p (PNat.succPNat_natPred n)
  exact (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top _ _)).1 hp

/-- The time changes that turn rescaled Poisson clocks into integer parts of deterministic times
tend to the identity in probability, uniformly on compact intervals. -/
theorem tendsto_measure_not_exists_poissonFloor_timeChange
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {N : ∀ n, Ω n → ℝ → ℝ} (hN : ∀ n, IsUnitPoissonClock (μ n) (N n))
    {v : ℕ+ → ℝ} (hv : ∀ n, 0 < v n) (hvtop : Tendsto v atTop atTop)
    {r : ℕ+ → ℝ≥0} (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop (𝓝 1))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ¬∃ ψ : ℝ≥0 ≃o ℝ≥0,
      (∀ t : ℝ≥0, N n ω (v n * ψ t) = (⌊v n * ((r n : ℝ) * t)⌋₊ : ℝ)) ∧
        ∀ t ≤ T, dist (ψ t) t ≤ ε}) atTop (𝓝 0) := by
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  have htr' : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp htr
  have hrT : Tendsto (fun n => |(r n : ℝ) - 1| * T) atTop (𝓝 0) := by
    simpa using ((htr'.sub_const 1).abs).mul_const (T : ℝ)
  have hvinv : Tendsto (fun n => 1 / v n) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hvtop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_clock_deviation hN hvtop (2 * T + 1) hδ)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [htr'.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    hrT.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith),
    hvinv.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)] with n hr2 hrn hvn
  apply measure_mono_ae
  filter_upwards [ae_exists_orderIso_poissonClock_eq_floor (hN n)] with ω hω hbad
  obtain ⟨ψ, hψ⟩ := hω (v n) (hv n)
  by_contra hgood
  apply hbad
  have hclose : ∀ u ∈ Icc (0 : ℝ) (2 * T + 1), |N n ω (v n * u) / v n - u| ≤ δ :=
    fun u hu => not_lt.1 fun h => hgood ⟨u, hu, h⟩
  refine ⟨(OrderIso.mulLeft₀ (r n) (hr n)).trans ψ, fun t => hψ (r n * t), fun t ht => ?_⟩
  change dist (ψ (r n * t)) t ≤ ε
  have htT : (t : ℝ) ≤ T := ht
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hrt : ((r n * t : ℝ≥0) : ℝ) = r n * t := NNReal.coe_mul _ _
  have hrt' : (r n : ℝ) * t ≤ 2 * T := mul_le_mul hr2.le htT ht0 (by norm_num)
  have h1 := abs_sub_le_of_clock_close ((hN n).2.2.1 ω) (hv n) hδ.le hclose
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg (r n * t)) (by rw [hrt]; linarith) (hψ (r n * t))
  have h2 : |((r n * t : ℝ≥0) : ℝ) - t| ≤ |(r n : ℝ) - 1| * T := by
    rw [hrt, show (r n : ℝ) * t - t = ((r n : ℝ) - 1) * t by ring, abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left htT (abs_nonneg _)
  rw [NNReal.dist_eq]
  have h3 := abs_sub_le (ψ (r n * t) : ℝ) ((r n * t : ℝ≥0) : ℝ) t
  linarith

/-! ## De-Poissonization -/

/-- A sequence sampled at the counts of a Poisson clock and the same sequence sampled at
deterministic times have the same limits in law, jointly with a scalar. The clock need not be
independent of the sequence. -/
theorem tendstoInLawJoint_poissonFloor
    {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (N : ∀ n, Ω n → ℝ → ℝ) (hN : ∀ n, IsUnitPoissonClock (μ n) (N n))
    (v : ℕ+ → ℝ) (hv : ∀ n, 0 < v n) (hvtop : Tendsto v atTop atTop)
    (r : ℕ+ → ℝ≥0) (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop (𝓝 1))
    (g : ∀ n, Ω n → ℕ → ℝ)
    (Y : ∀ n, Ω n → DLoc) (S : ∀ n, Ω n → E)
    (Z : Ω' → DLoc) (R : Ω' → E)
    (Y' : ∀ n, Ω n → DLoc) (S' : ∀ n, Ω n → E)
    (φ : ℕ+ → E → E)
    (hY : ∀ n, Measurable (Y n)) (hS : ∀ n, Measurable (S n))
    (hZ : Measurable Z) (hR : Measurable R)
    (hY' : ∀ n, Measurable (Y' n)) (hS' : ∀ n, Measurable (S' n))
    (hYg : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0, (Y n ω).1 t = g n ω ⌊N n ω (v n * t)⌋₊)
    (hYg' : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0, (Y' n ω).1 t = g n ω ⌊v n * ((r n : ℝ) * t)⌋₊)
    (hφ : ∀ x, Tendsto (fun q : ℕ+ × E => φ q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x))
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
  refine tendstoInLawJoint_of_restrict_timeChange Y S Z R Y' S' φ hY hS hZ hR hY' hS' hφ
    (fun T {ε} hε => ?_) hscalar H hH hconv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_not_exists_poissonFloor_timeChange hN hv hvtop hr htr T hε)
    (fun _ => bot_le) (fun n => measure_mono_ae ?_)
  filter_upwards [hYg n, hYg' n] with ω h h' hbad
  rintro ⟨ψ, hψ, hclose⟩
  refine hbad ⟨ψ, fun t => ?_, hclose⟩
  rw [h, h', hψ, Nat.floor_natCast]

private theorem map_restrict_addUnit {W : Type*} [MeasurableSpace W] (q : ProbabilityMeasure W)
    {X : W → DLoc} (hX : Measurable X) {T : ℝ≥0} :
    ProbabilityMeasure.map (ProbabilityMeasure.map q fun ω => DLoc.restrict T (X ω))
      (fun x => (x, ())) = ProbabilityMeasure.map q fun ω => (DLoc.restrict T (X ω), ()) :=
  Subtype.ext (Measure.map_map (measurable_id.prodMk measurable_const)
    ((DLoc.measurable_restrict T).comp hX))

/-- A sequence sampled at the counts of a Poisson clock and the same sequence sampled at
deterministic times have the same limits in law. -/
theorem tendstoInLaw_poissonFloor
    {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (N : ∀ n, Ω n → ℝ → ℝ) (hN : ∀ n, IsUnitPoissonClock (μ n) (N n))
    (v : ℕ+ → ℝ) (hv : ∀ n, 0 < v n) (hvtop : Tendsto v atTop atTop)
    (r : ℕ+ → ℝ≥0) (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop (𝓝 1))
    (g : ∀ n, Ω n → ℕ → ℝ)
    (Y : ∀ n, Ω n → DLoc) (Z : Ω' → DLoc) (Y' : ∀ n, Ω n → DLoc)
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z) (hY' : ∀ n, Measurable (Y' n))
    (hYg : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0, (Y n ω).1 t = g n ω ⌊N n ω (v n * t)⌋₊)
    (hYg' : ∀ n, ∀ᵐ ω ∂μ n, ∀ t : ℝ≥0, (Y' n ω).1 t = g n ω ⌊v n * ((r n : ℝ) * t)⌋₊)
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict (H k) (Y n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω))))) :
    TendstoInLaw atTop μ (fun n ω => (Y' n ω).1) ν (fun ω => (Z ω).1) := by
  refine tendstoInLawJoint_poissonFloor (E := Unit) N hN v hv hvtop r hr htr g
    Y (fun _ _ => ()) Z (fun _ => ()) Y' (fun _ _ => ()) (fun _ _ => ())
    hY (fun _ => measurable_const) hZ measurable_const hY' (fun _ => measurable_const)
    hYg hYg' (fun _ => tendsto_const_nhds) (fun {ε} hε => ?_) H hH (fun k => ?_)
  · simp [not_lt_of_ge hε.le]
  · let addUnit (x : D (H k : ℝ) ℝ) : D (H k : ℝ) ℝ × Unit := (x, ())
    have hcontinuous : Continuous addUnit := continuous_id.prodMk continuous_const
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hconv k) hcontinuous
    have hlimit := map_restrict_addUnit (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') hZ (T := H k)
    exact hlimit ▸ h.congr fun n => map_restrict_addUnit _ (hY n)

end SelfSimilarMarkovChains
