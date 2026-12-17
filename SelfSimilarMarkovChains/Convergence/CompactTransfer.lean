/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MeasurableJumps
public import BGW.Skorokhod.RestrictContinuity
public import Mathlib.Topology.Algebra.Module.Cardinality
public import SelfSimilarMarkovChains.Convergence.PoissonFloor

/-!
# Convergence on compact intervals after a path transformation

Local J₁ convergence implies J₁ convergence of the restrictions to `[0, T]` as soon as the limit is
continuous at `T`, and almost every deterministic time has this property for a given random path.
The transfer principles for changes of scale, random time changes and vanishing errors therefore
hold with a conclusion of the same form as their hypothesis: weak convergence of the laws of the
restrictions to compact intervals, jointly with a scalar. They can then be applied successively.
-/

public section

open BGW.Probability.TimeChange BGW.Skorokhod Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SelfSimilarMarkovChains

/-! ## Deterministic paths -/

/-- Local J₁ convergence to a path continuous at `T` gives J₁ convergence on `[0, T]`. -/
theorem tendsto_restrict_of_j1Tendsto {f : ℕ → DLoc} {g : DLoc}
    (hf : J1Tendsto (fun n => (f n).1) g.1) {T : ℝ≥0} (hT : 0 < T) (hg : ContinuousAt g.1 T) :
    Tendsto (fun n => DLoc.restrict T (f n)) atTop (𝓝 (DLoc.restrict T g)) := by
  obtain ⟨c, hc, hcomp⟩ := hf
  have hT' : (0 : ℝ) < T := hT
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT'.le⟩⟩
  let inc : Icc (0 : ℝ) T → ℝ≥0 := fun t => ⟨t, t.2.1⟩
  have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η, hη, hgη⟩ := (Metric.continuousAt_iff.mp hg) (ε / 4) (by positivity)
  -- The time changes are kept up to `r`, close to `T`, and made affine on `[r, T]`.
  let δ := min (min (η / 4) (ε / 4)) ((T : ℝ) / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδη : δ ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδT : δ ≤ (T : ℝ) / 2 := min_le_right _ _
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = T - δ := ⟨_, rfl⟩
  have hr : 0 ≤ r := by linarith
  have hrT : r < T := by linarith
  let R : Icc (0 : ℝ) T := ⟨r, hr, hrT.le⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hc (δ / 2) (by positivity),
    Metric.tendstoUniformlyOn_iff.1 (hcomp (T + T)) (ε / 4) (by positivity)] with n hcn hval
  have hdisp (t : ℝ≥0) : |(c n t : ℝ) - t| < δ / 2 := by
    have h := hcn t
    rwa [id_eq, dist_comm, NNReal.dist_eq] at h
  have hRdisp := abs_lt.mp (hdisp (inc R))
  change -(δ / 2) < (c n (inc R) : ℝ) - r ∧ (c n (inc R) : ℝ) - r < δ / 2 at hRdisp
  have hzero : c n 0 = 0 := le_antisymm
    (((c n).monotone zero_le).trans_eq ((c n).apply_symm_apply 0)) zero_le
  obtain ⟨τ, hhead, htail⟩ := exists_endpoint_timeChange hr hrT
    (fun t => (c n (inc t) : ℝ))
    (NNReal.continuous_coe.comp ((c n).continuous.comp hinc))
    (fun x y hxy => (c n).strictMono (show inc x < inc y from hxy))
    (congrArg NNReal.toReal hzero) (show (c n (inc R) : ℝ) < T by linarith [hRdisp.2])
  have htime (t : Icc (0 : ℝ) T) : |(τ t : ℝ) - t| ≤ ε / 2 := by
    by_cases ht : (t : ℝ) ≤ r
    · rw [hhead t ht]
      exact (hdisp (inc t)).le.trans (by linarith)
    · have hrt : (c n (inc R) : ℝ) ≤ τ t := htail t (le_of_not_ge ht)
      have hτT := (τ t).2.2
      have htT := t.2.2
      rw [abs_le]
      constructor <;> linarith [hRdisp.1]
  have hpath (t : Icc (0 : ℝ) T) :
      dist (DLoc.restrict T g t) (DLoc.restrict T (f n) (τ t)) ≤ 3 * ε / 4 := by
    change dist (g.1 (inc t)) ((f n).1 (inc (τ t))) ≤ _
    have htT : (t : ℝ) ≤ T := t.2.2
    by_cases ht : (t : ℝ) ≤ r
    · have heq : inc (τ t) = c n (inc t) := Subtype.ext (hhead t ht)
      have hle : inc t ≤ T + T := (show inc t ≤ T from htT).trans (le_add_of_nonneg_left T.2)
      rw [heq]
      exact (hval _ hle).le.trans (by linarith)
    · let v := (c n).symm (inc (τ t))
      have hcv : c n v = inc (τ t) := (c n).apply_symm_apply _
      have hcv' : (c n v : ℝ) = τ t := congrArg NNReal.toReal hcv
      have hrv : inc R ≤ v := by
        rw [← (c n).le_iff_le, hcv]
        exact htail t (le_of_not_ge ht)
      have hrv' : r ≤ (v : ℝ) := hrv
      have hvd := abs_lt.mp (hdisp v)
      have hτT := (τ t).2.2
      have hvT : v ≤ T + T := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        linarith [hvd.1]
      have hv := hval v hvT
      rw [hcv] at hv
      have hvη : dist v T < η := by
        rw [NNReal.dist_eq, abs_lt]
        constructor <;> linarith [hvd.1]
      have htη : dist (inc t) T < η := by
        rw [NNReal.dist_eq, abs_lt]
        change -η < (t : ℝ) - T ∧ (t : ℝ) - T < η
        constructor <;> linarith [lt_of_not_ge ht]
      calc
        _ ≤ dist (g.1 (inc t)) (g.1 T) + dist (g.1 T) (g.1 v) +
            dist (g.1 v) ((f n).1 (inc (τ t))) := dist_triangle4 _ _ _ _
        _ ≤ 3 * ε / 4 := by
          rw [dist_comm (g.1 T)]
          linarith [hgη htη, hgη hvη]
  rw [dist_comm, dist_eq_j1Dist]
  apply lt_of_le_of_lt (j1Dist_le_timeChange_cost hT'.le _ _ τ)
  apply max_lt
  · exact (ciSup_le htime).trans_lt (by linarith)
  · exact (ciSup_le hpath).trans_lt (by linarith)

/-! ## Deterministic times of continuity of a random path -/

private theorem continuousAt_of_restrict_leftLim_eq (x : DLoc) {L H : ℝ≥0} (hHL : H < L)
    (hjump : Function.leftLim (DLoc.restrict L x) ⟨H, H.2, hHL.le⟩ =
      DLoc.restrict L x ⟨H, H.2, hHL.le⟩) : ContinuousAt x.1 H := by
  let y := DLoc.restrict L x
  let h : Icc (0 : ℝ) L := ⟨H, H.2, hHL.le⟩
  have hy : ContinuousAt y h := by
    apply continuousAt_iff_continuous_left'_right'.2
    constructor
    · have hl := (BGW.Skorokhod.isCadlag y).tendsto_nhdsLT_leftLim h
      rw [show Function.leftLim y h = y h from hjump] at hl
      exact hl
    · exact (BGW.Skorokhod.isCadlag y).isRightContinuous h
  let c : ℝ≥0 → Icc (0 : ℝ) L := fun s =>
    ⟨min (s : ℝ) L, le_min s.2 L.2, min_le_right _ _⟩
  have hcc : Continuous c := Continuous.subtype_mk
    (NNReal.continuous_coe.min continuous_const) _
  have hcH : c H = h := Subtype.ext (min_eq_left (show (H : ℝ) ≤ L from hHL.le))
  have hyc : ContinuousAt (fun s => y (c s)) H :=
    ContinuousAt.comp (f := c) (g := y) (by rw [hcH]; exact hy) hcc.continuousAt
  refine hyc.congr ?_
  filter_upwards [Iio_mem_nhds hHL] with s hs
  exact congrArg x.1 (Subtype.ext (min_eq_left (show (s : ℝ) ≤ L from le_of_lt hs)))

/-- A random càdlàg path is almost surely continuous at each term of some sequence of positive
deterministic times that tends to infinity. -/
theorem exists_continuity_horizons {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {Z : Ω' → DLoc} (hZ : Measurable Z) :
    ∃ H : ℕ → ℝ≥0, (∀ k, 0 < H k) ∧ Tendsto H atTop atTop ∧
      ∀ k, ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 (H k) := by
  have hex (k : ℕ) : ∃ H : ℝ≥0, (k : ℝ≥0) < H ∧ ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 H := by
    let L : ℝ≥0 := k + 1
    have hm : Measurable fun ω => DLoc.restrict L (Z ω) := (DLoc.measurable_restrict L).comp hZ
    let P : ProbabilityMeasure (D (L : ℝ) ℝ) := ProbabilityMeasure.map
      (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') fun ω => DLoc.restrict L (Z ω)
    let bad : Set ℝ := Subtype.val '' {t : Icc (0 : ℝ) L |
      (P : Measure (D (L : ℝ) ℝ)) {f | Function.leftLim f t ≠ f t} ≠ 0}
    have hbad : bad.Countable := (countable_setOf_measure_jump_ne_zero P).image _
    obtain ⟨H, hHbad, hH1, hH2⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (show (k : ℝ) < k + 1 by linarith))
    have hH0 : 0 ≤ H := (Nat.cast_nonneg k).trans hH1.le
    lift H to ℝ≥0 using hH0
    have hHL : H < L := by
      rw [← NNReal.coe_lt_coe]
      simpa [L] using hH2
    refine ⟨H, by rw [← NNReal.coe_lt_coe]; simpa using hH1, ?_⟩
    have hnull : (P : Measure (D (L : ℝ) ℝ))
        {f | Function.leftLim f ⟨H, H.2, hHL.le⟩ ≠ f ⟨H, H.2, hHL.le⟩} = 0 := by
      by_contra hne
      exact hHbad ⟨⟨H, H.2, hHL.le⟩, hne, rfl⟩
    have hae : ∀ᵐ ω ∂ν, Function.leftLim (DLoc.restrict L (Z ω)) ⟨H, H.2, hHL.le⟩ =
        DLoc.restrict L (Z ω) ⟨H, H.2, hHL.le⟩ :=
      ae_of_ae_map hm.aemeasurable (ae_iff.mpr hnull)
    filter_upwards [hae] with ω hω
    exact continuousAt_of_restrict_leftLim_eq (Z ω) hHL hω
  choose H hH hcont using hex
  exact ⟨H, fun k => zero_le.trans_lt (hH k),
    tendsto_atTop_mono (fun k => (hH k).le) tendsto_natCast_atTop_atTop, hcont⟩

/-! ## Transfer on compact intervals -/

private noncomputable def compactClippedIdentity (C : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-|C|) (min |C| x), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * |C|) (by
      intro x y
      have hb (z : ℝ) : -|C| ≤ max (-|C|) (min |C| z) ∧ max (-|C|) (min |C| z) ≤ |C| :=
        ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
      change dist (max (-|C|) (min |C| x)) (max (-|C|) (min |C| y)) ≤ 2 * |C|
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2])

private theorem compactClippedIdentity_eq {C x : ℝ} (h : |x| ≤ C) :
    compactClippedIdentity C x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp (h.trans (le_abs_self C))
  change max (-|C|) (min |C| x) = x
  rw [min_eq_right hr, max_eq_right hl]

section Transfer

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  {Ω : ℕ+ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]

/-- Joint convergence on compact intervals transfers from `(Y, S)` to `(Y', S')`, on every interval
`[0, T]` such that the limit is almost surely continuous at `T`, when, along good events of
probability tending to one, deterministic convergence of the first pair implies that of the
second. -/
theorem tendsto_restrict_of_restrict_good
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
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (Y' n ω), S' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), R ω)))) := by
  have herr : Tendsto (fun k => limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop)
      atTop (𝓝 0) := by
    have he (k : ℕ) : limsup (fun n : ℕ+ => μ n (good k n)ᶜ) atTop = 0 := (hgood k).limsup_eq
    simp_rw [he]
    exact tendsto_const_nhds
  let U (k : ℕ) (n : ℕ+) (w : Ω n) := (DLoc.restrict (H k) (Y n w), S n w)
  let V (k : ℕ) (w : Ω') := (DLoc.restrict (H k) (Z w), R w)
  have hU (k : ℕ) (n : ℕ+) : Measurable (U k n) :=
    ((DLoc.measurable_restrict (H k)).comp (hY n)).prodMk (hS n)
  have hV (k : ℕ) : Measurable (V k) :=
    ((DLoc.measurable_restrict (H k)).comp hZ).prodMk hR
  let p (n : ℕ+) (w : Ω n) := (DLoc.restrict T (Y' n w), S' n w)
  let q (w : Ω') := (DLoc.restrict T (Z w), R w)
  have hp (n : ℕ+) : Measurable (p n) :=
    ((DLoc.measurable_restrict T).comp (hY' n)).prodMk (hS' n)
  have hq : Measurable q := ((DLoc.measurable_restrict T).comp hZ).prodMk hR
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  let f (n : ℕ+) (w : Ω n) : ℝ := F (p n w)
  let g (w : Ω') : ℝ := F (q w)
  have hf (n : ℕ+) : Measurable (f n) := F.continuous.measurable.comp (hp n)
  have hg : Measurable g := F.continuous.measurable.comp hq
  have hweak := tendsto_law_of_diagonal_closed U V f g good hU hV hf hg hconv herr (by
    filter_upwards [hZT] with w hw k n z hk hkn hz hd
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
    exact (F.continuous.tendsto (q w)).comp
      ((tendsto_restrict_of_j1Tendsto hJ hT hw).prodMk_nhds hSlim))
  have hC (x : D (T : ℝ) ℝ × E) : |F x| ≤ ‖F‖ := by
    simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x
  have hsource (n : ℕ+) : (∫ x, compactClippedIdentity ‖F‖ x ∂(μ n).map (f n)) =
      ∫ x, F x ∂(μ n).map (p n) := by
    rw [integral_map (hf n).aemeasurable
      (compactClippedIdentity ‖F‖).continuous.aestronglyMeasurable,
      integral_map (hp n).aemeasurable F.continuous.measurable.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => compactClippedIdentity_eq (hC _))
  have htarget : (∫ x, compactClippedIdentity ‖F‖ x ∂ν.map g) = ∫ x, F x ∂ν.map q := by
    rw [integral_map hg.aemeasurable
      (compactClippedIdentity ‖F‖).continuous.aestronglyMeasurable,
      integral_map hq.aemeasurable F.continuous.measurable.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w => compactClippedIdentity_eq (hC _))
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    (compactClippedIdentity ‖F‖)
  change Tendsto (fun n => ∫ x, compactClippedIdentity ‖F‖ x ∂(μ n).map (f n)) atTop
    (𝓝 (∫ x, compactClippedIdentity ‖F‖ x ∂ν.map g)) at hlim
  rw [htarget] at hlim
  exact hlim.congr hsource

omit [∀ n, IsProbabilityMeasure (μ n)] in
private theorem tendsto_measure_compl_inter_compl {A B : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n => μ n (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n => μ n (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ n ((A n)ᶜ ∩ (B n)ᶜ)ᶜ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hA.add hB) (fun _ => bot_le) (fun n => ?_)
  rw [compl_inter, compl_compl, compl_compl]
  exact measure_union_le _ _

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem tendsto_of_dist_le_of_tendsto_map {φ : ℕ+ → E → E}
    (hφ : ∀ x, Tendsto (fun q : ℕ+ × E => φ q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x))
    {n : ℕ → ℕ+} (hn : Tendsto n atTop atTop) {s s' : ℕ → E} {y : E} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 y))
    (hle : ∀ j, dist (s' j) (φ (n j) (s j)) ≤ e j) : Tendsto s' atTop (𝓝 y) := by
  have hφlim : Tendsto (fun j => φ (n j) (s j)) atTop (𝓝 y) := (hφ y).comp (hn.prodMk hs)
  have hsum : Tendsto (fun j => e j + dist (φ (n j) (s j)) y) atTop (𝓝 0) := by
    simpa using he.add (tendsto_iff_dist_tendsto_zero.1 hφlim)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun j => (dist_triangle _ _ _).trans (add_le_add_left (hle j) _)) hsum

/-- Joint convergence on compact intervals survives equivalent time scales and vanishing path and
scalar errors, on every interval `[0, T]` such that the limit is almost surely continuous
at `T`. -/
theorem tendsto_restrict_of_restrict_perturb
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
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (Y' n ω), S' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), R ω)))) := by
  let badPath (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    ∃ t ≤ (k : ℝ≥0), 1 / ((k : ℝ) + 1) < |(Y' n ω).1 t - (Y n ω).1 (r n * t)|}
  let badScalar (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    1 / ((k : ℝ) + 1) < dist (S' n ω) (φ n (S n ω))}
  refine tendsto_restrict_of_restrict_good Y S Z R Y' S' hY hS hZ hR hY' hS'
    (fun k n => (badPath k n)ᶜ ∩ (badScalar k n)ᶜ)
    (fun k => tendsto_measure_compl_inter_compl (hpath (k : ℝ≥0) (by positivity))
      (hscalar (by positivity))) ?_ H hH hconv hT hZT
  intro k n z x y hk hn hz hJ hScalar
  have htol : Tendsto (fun j => 1 / ((k j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨j1Tendsto_of_uniform_error
    (j1Tendsto_rescale hJ (r ∘ n) (fun j => hr (n j)) (htr.comp hn)) fun T => ?_,
    tendsto_of_dist_le_of_tendsto_map hφ hn htol hScalar fun j => not_lt.1 (hz j).2⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htol.eventually_lt_const hε,
    (tendsto_natCast_atTop_atTop.comp hk).eventually_ge_atTop T] with j hj hTk t ht
  have habs : |(Y' (n j) (z j)).1 t - (Y (n j) (z j)).1 (r (n j) * t)| < ε :=
    (not_lt.1 fun hbad => (hz j).1 ⟨t, le_trans ht hTk, hbad⟩).trans_lt hj
  simpa [Real.dist_eq, abs_sub_comm] using habs

/-- Joint convergence on compact intervals survives random time changes of the paths that tend to
the identity in probability on compact intervals, and vanishing scalar errors, on every interval
`[0, T]` such that the limit is almost surely continuous at `T`. -/
theorem tendsto_restrict_of_restrict_timeChange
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
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (Y' n ω), S' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), R ω)))) := by
  let badPath (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    ¬∃ ψ : ℝ≥0 ≃o ℝ≥0, (∀ t, (Y' n ω).1 t = (Y n ω).1 (ψ t)) ∧
      ∀ t ≤ (k : ℝ≥0), dist (ψ t) t ≤ 1 / ((k : ℝ) + 1)}
  let badScalar (k : ℕ) (n : ℕ+) : Set (Ω n) := {ω |
    1 / ((k : ℝ) + 1) < dist (S' n ω) (φ n (S n ω))}
  refine tendsto_restrict_of_restrict_good Y S Z R Y' S' hY hS hZ hR hY' hS'
    (fun k n => (badPath k n)ᶜ ∩ (badScalar k n)ᶜ)
    (fun k => tendsto_measure_compl_inter_compl (hpath (k : ℝ≥0) (by positivity))
      (hscalar (by positivity))) ?_ H hH hconv hT hZT
  intro k n z x y hk hn hz hJ hScalar
  have htol : Tendsto (fun j => 1 / ((k j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨?_, tendsto_of_dist_le_of_tendsto_map hφ hn htol hScalar fun j => not_lt.1 (hz j).2⟩
  choose ψ hψeq hψclose using fun j => not_not.1 (hz j).1
  have h := j1Tendsto_comp_orderIso hJ ψ fun T => by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htol.eventually_lt_const hε,
      (tendsto_natCast_atTop_atTop.comp hk).eventually_ge_atTop T] with j hj hTk t ht
    rw [id_eq, dist_comm]
    exact (hψclose j t (le_trans ht hTk)).trans_lt hj
  have heq : (fun j => (Y' (n j) (z j)).1) = fun j t => (Y (n j) (z j)).1 (ψ j t) :=
    funext fun j => funext (hψeq j)
  rwa [heq]

/-- A sequence sampled at the counts of a Poisson clock and the same sequence sampled at
deterministic times have the same limits in law on `[0, T]`, jointly with a scalar, as soon as the
limit is almost surely continuous at `T`. The clock need not be independent of the sequence. -/
theorem tendsto_restrict_poissonFloor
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
        (fun ω => (DLoc.restrict (H k) (Z ω), R ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (Y' n ω), S' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), R ω)))) := by
  refine tendsto_restrict_of_restrict_timeChange Y S Z R Y' S' φ hY hS hZ hR hY' hS' hφ
    (fun T {ε} hε => ?_) hscalar H hH hconv hT hZT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_not_exists_poissonFloor_timeChange hN hv hvtop hr htr T hε)
    (fun _ => bot_le) (fun n => measure_mono_ae ?_)
  filter_upwards [hYg n, hYg' n] with ω h h' hbad
  rintro ⟨ψ, hψ, hclose⟩
  refine hbad ⟨ψ, fun t => ?_, hclose⟩
  rw [h, h', hψ, Nat.floor_natCast]

/-! ## Paths alone -/

private theorem probabilityMeasure_map_map {W A B : Type*} [MeasurableSpace W]
    [MeasurableSpace A] [MeasurableSpace B] (q : ProbabilityMeasure W) {X : W → A} {h : A → B}
    (hX : Measurable X) (hh : Measurable h) :
    ProbabilityMeasure.map (ProbabilityMeasure.map q X) h =
      ProbabilityMeasure.map q fun ω => h (X ω) :=
  Subtype.ext (Measure.map_map hh hX)

private theorem tendsto_map_restrict_prodMk_unit_iff
    {X : ∀ n, Ω n → DLoc} {Z : Ω' → DLoc} (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (T : ℝ≥0) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => (DLoc.restrict T (X n ω), ())))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => (DLoc.restrict T (Z ω), ())))) ↔
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (X n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω)))) := by
  have hmX (n : ℕ+) : Measurable fun ω => DLoc.restrict T (X n ω) :=
    (DLoc.measurable_restrict T).comp (hX n)
  have hmZ : Measurable fun ω => DLoc.restrict T (Z ω) := (DLoc.measurable_restrict T).comp hZ
  constructor
  · intro h
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
      (continuous_fst : Continuous (Prod.fst : D (T : ℝ) ℝ × Unit → D (T : ℝ) ℝ))
    have hlimit := probabilityMeasure_map_map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
      (hmZ.prodMk (measurable_const (a := ()))) measurable_fst
    exact hlimit ▸ h'.congr fun n =>
      probabilityMeasure_map_map (X := fun ω => (DLoc.restrict T (X n ω), ())) _
        ((hmX n).prodMk measurable_const) measurable_fst
  · intro h
    have hc : Continuous fun x : D (T : ℝ) ℝ => (x, ()) := continuous_id.prodMk continuous_const
    have hm : Measurable fun x : D (T : ℝ) ℝ => (x, ()) := measurable_id.prodMk measurable_const
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
    have hlimit := probabilityMeasure_map_map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω') hmZ hm
    exact hlimit ▸ h'.congr fun n => probabilityMeasure_map_map _ (hmX n) hm

omit [∀ n, IsProbabilityMeasure (μ n)] in
private theorem tendsto_measure_lt_dist_unit {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {_ω | ε < dist (() : Unit) (() : Unit)}) atTop (𝓝 0) := by
  simp [not_lt_of_ge hε.le]

/-- Convergence of paths on compact intervals survives equivalent time scales and vanishing uniform
errors, on every interval `[0, T]` such that the limit is almost surely continuous at `T`. -/
theorem tendsto_restrict_path_of_restrict_perturb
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
        (fun ω => DLoc.restrict (H k) (Z ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (Y' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω)))) :=
  (tendsto_map_restrict_prodMk_unit_iff hY' hZ T).1
    (tendsto_restrict_of_restrict_perturb (E := Unit) Y (fun _ _ => ()) Z (fun _ => ())
      Y' (fun _ _ => ()) r (fun _ _ => ()) hY (fun _ => measurable_const) hZ measurable_const
      hY' (fun _ => measurable_const) hr htr (fun _ => tendsto_const_nhds) hpath
      tendsto_measure_lt_dist_unit H hH
      (fun k => (tendsto_map_restrict_prodMk_unit_iff hY hZ (H k)).2 (hconv k)) hT hZT)

/-- Convergence of paths on compact intervals survives random time changes that tend to the
identity in probability on compact intervals, on every interval `[0, T]` such that the limit is
almost surely continuous at `T`. -/
theorem tendsto_restrict_path_of_restrict_timeChange
    (Y : ∀ n, Ω n → DLoc) (Z : Ω' → DLoc) (Y' : ∀ n, Ω n → DLoc)
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z) (hY' : ∀ n, Measurable (Y' n))
    (hpath : ∀ (T : ℝ≥0) {ε : ℝ}, 0 < ε → Tendsto (fun n => μ n {ω |
      ¬∃ ψ : ℝ≥0 ≃o ℝ≥0, (∀ t, (Y' n ω).1 t = (Y n ω).1 (ψ t)) ∧
        ∀ t ≤ T, dist (ψ t) t ≤ ε}) atTop (𝓝 0))
    (H : ℕ → ℝ≥0) (hH : Tendsto H atTop atTop)
    (hconv : ∀ k, Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict (H k) (Y n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict (H k) (Z ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (Y' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω)))) :=
  (tendsto_map_restrict_prodMk_unit_iff hY' hZ T).1
    (tendsto_restrict_of_restrict_timeChange (E := Unit) Y (fun _ _ => ()) Z (fun _ => ())
      Y' (fun _ _ => ()) (fun _ _ => ()) hY (fun _ => measurable_const) hZ measurable_const
      hY' (fun _ => measurable_const) (fun _ => tendsto_const_nhds) hpath
      tendsto_measure_lt_dist_unit H hH
      (fun k => (tendsto_map_restrict_prodMk_unit_iff hY hZ (H k)).2 (hconv k)) hT hZT)

/-- A sequence sampled at the counts of a Poisson clock and the same sequence sampled at
deterministic times have the same limits in law on `[0, T]`, as soon as the limit is almost surely
continuous at `T`. -/
theorem tendsto_restrict_path_poissonFloor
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
        (fun ω => DLoc.restrict (H k) (Z ω)))))
    {T : ℝ≥0} (hT : 0 < T) (hZT : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).1 T) :
    Tendsto
      (fun n : ℕ+ => ProbabilityMeasure.map (⟨μ n, inferInstance⟩ : ProbabilityMeasure (Ω n))
        (fun ω => DLoc.restrict T (Y' n ω)))
      atTop
      (𝓝 (ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure Ω')
        (fun ω => DLoc.restrict T (Z ω)))) :=
  (tendsto_map_restrict_prodMk_unit_iff hY' hZ T).1
    (tendsto_restrict_poissonFloor (E := Unit) N hN v hv hvtop r hr htr g
      Y (fun _ _ => ()) Z (fun _ => ()) Y' (fun _ _ => ()) (fun _ _ => ())
      hY (fun _ => measurable_const) hZ measurable_const hY' (fun _ => measurable_const)
      hYg hYg' (fun _ => tendsto_const_nhds) tendsto_measure_lt_dist_unit H hH
      (fun k => (tendsto_map_restrict_prodMk_unit_iff hY hZ (H k)).2 (hconv k)) hT hZT)

end Transfer

end SelfSimilarMarkovChains
