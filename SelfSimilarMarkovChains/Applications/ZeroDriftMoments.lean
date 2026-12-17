/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Applications.BrownianLevy
public import SelfSimilarMarkovChains.Applications.InverseGamma
public import SelfSimilarMarkovChains.Applications.ZeroDriftLimit
public import SelfSimilarMarkovChains.Applications.ZeroDriftMomentsChain
public import SelfSimilarMarkovChains.Applications.ZeroDriftMomentsRow
public import SelfSimilarMarkovChains.Bridges.ChainLaw
public import SelfSimilarMarkovChains.Convergence.Perturbation
public import SelfSimilarMarkovChains.Results.Proposition5_2

/-!
# Moments of the absorption time for asymptotically zero drift

The convergence of the moments of order `q` of the normalized absorption time, for
`1 ≤ q < (1 + r) / 2` and `2 q ≤ P`, the case `2 q = P` included. The upper bound is obtained by
induction on the order, from the sharp asymptotic of the power drift and the occupation estimate;
the lower bound follows from the convergence in law of the normalized absorption time, which is
taken as a hypothesis in the form of Theorem 3(i), together with the bound of the time spent in a
finite band.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SelfSimilarMarkovChains.ZeroDriftMoments

/-! ## Upper bounds of the moments of the entrance time -/

/-- The moments of order `q` of the entrance time into `{0, …, K}` are finite from every state
above `K`, and at most equivalent to `m i ^ (2 q)`. -/
@[expose] def MomentUpperBound (p : ℕ+ → PMF ℕ+) (K : ℕ) (q m : ℝ) : Prop :=
  (∀ i : ℕ, K < i → entranceMoment (chainKernel p) K q i ≠ ⊤) ∧
    ∀ κ : ℝ, m < κ → ∀ᶠ n : ℕ in atTop,
      entranceMoment (chainKernel p) K q n ≤ ENNReal.ofReal (κ * (n : ℝ) ^ (2 * q))

variable {p : ℕ+ → PMF ℕ+} {c s P : ℝ} {K : ℕ}

private lemma MomentUpperBound.exists_band {q m κ : ℝ} (h : MomentUpperBound p K q m)
    (hκ : m < κ) : ∃ (M : ℕ) (D : ℝ≥0∞), D ≠ ⊤ ∧ ∀ i : ℕ, K < i →
      entranceMoment (chainKernel p) K q i ≤
        ENNReal.ofReal (κ * (i : ℝ) ^ (2 * q)) + D * (Ioc K M).indicator 1 i := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h.2 κ hκ)
  refine ⟨M, ∑ j ∈ Finset.Ioc K M, entranceMoment (chainKernel p) K q j,
    ENNReal.sum_ne_top.mpr fun j hj => h.1 j (Finset.mem_Ioc.mp hj).1, fun i hi => ?_⟩
  rcases le_total i M with hiM | hiM
  · rw [indicator_of_mem (show i ∈ Ioc K M from ⟨hi, hiM⟩), Pi.one_apply, mul_one]
    exact (Finset.single_le_sum (f := fun j => entranceMoment (chainKernel p) K q j)
      (fun _ _ => bot_le) (Finset.mem_Ioc.mpr ⟨hi, hiM⟩)).trans le_add_self
  · exact (hM i hiM).trans le_self_add

private lemma momentUpperBound_of_const {q m : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (h : ∀ κ : ℝ, m < κ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ, K < i →
      entranceMoment (chainKernel p) K q i ≤ ENNReal.ofReal (κ * (i : ℝ) ^ (2 * q)) + C) :
    MomentUpperBound p K q m := by
  constructor
  · intro i hi
    obtain ⟨C, hC, hle⟩ := h (m + 1) (lt_add_one m)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hC⟩) (hle i hi)
  · intro κ hκ
    obtain ⟨C, hC, hle⟩ := h ((m + κ) / 2) (by linarith)
    have hgrow : Tendsto (fun n : ℕ => (κ - m) / 2 * (n : ℝ) ^ (2 * q)) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by linarith)
    filter_upwards [hgrow.eventually_ge_atTop C.toReal, eventually_gt_atTop K] with n hn hnK
    calc
      _ ≤ ENNReal.ofReal ((m + κ) / 2 * (n : ℝ) ^ (2 * q)) + C := hle n hnK
      _ ≤ ENNReal.ofReal ((m + κ) / 2 * (n : ℝ) ^ (2 * q)) +
          ENNReal.ofReal ((κ - m) / 2 * (n : ℝ) ^ (2 * q)) := by
        gcongr
        rw [← ENNReal.ofReal_toReal hC]
        exact ENNReal.ofReal_le_ofReal hn
      _ = ENNReal.ofReal (κ * (n : ℝ) ^ (2 * q)) := by
        have h0 : 0 ≤ (m + κ) / 2 := by linarith
        have h1 : 0 ≤ (κ - m) / 2 := by linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The occupation estimate with the sharp constant: for `2 ≤ b ≤ P`, the occupation of
`i ^ (b - 2)` is at most `κ i ^ b`, up to a constant, for every `κ` above the inverse of the limit
`d` of the normalized power drift. -/
theorem exists_occupation_power_le (h : ZeroDrift p c s P)
    (hband : ∀ M : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ, bandTime (chainKernel p) K M i ≤ C)
    {b d κ : ℝ} (hb : 2 ≤ b) (hbP : b ≤ P) (hd : d = -(b * c + b * (b - 1) / 2 * s ^ 2))
    (hd0 : 0 < d) (hκ : 1 / d < κ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ,
      occupation (chainKernel p) K (fun j => ENNReal.ofReal ((j : ℝ) ^ (b - 2))) i ≤
        ENNReal.ofReal (κ * (i : ℝ) ^ b) + C := by
  have hκ0 : 0 < κ := (one_div_pos.mpr hd0).trans hκ
  have hθ : 1 / κ < d := (one_div_lt hd0 hκ0).mp hκ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lintegral_power_add_le h hb hbP (one_div_pos.mpr hκ0).le (hd ▸ hθ))
  let V (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((j : ℝ) ^ b)
  let w (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / κ * (j : ℝ) ^ (b - 2))
  let D : ℝ≥0∞ := ∑ j ∈ Finset.Ioc K (N : ℕ), (∫⁻ z, V z ∂chainKernel p j + w j)
  have hD : D ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun j hj => ENNReal.add_ne_top.mpr ⟨?_, ENNReal.ofReal_ne_top⟩
    have hj0 : 0 < j := (Nat.zero_le K).trans_lt (Finset.mem_Ioc.mp hj).1
    have he := lintegral_chainKernel_power h hb hbP ⟨j, hj0⟩
    exact ne_of_eq_of_ne he ENNReal.ofReal_ne_top
  have hdrift : ∀ j, K < j → ∫⁻ z, V z ∂chainKernel p j + w j ≤
      V j + D * (Ioc K (N : ℕ)).indicator 1 j := by
    intro j hj
    rcases le_total j N with hjN | hjN
    · rw [indicator_of_mem (show j ∈ Ioc K (N : ℕ) from ⟨hj, hjN⟩), Pi.one_apply, mul_one]
      exact (Finset.single_le_sum (f := fun j : ℕ => ∫⁻ z, V z ∂chainKernel p j + w j)
        (fun _ _ => bot_le) (Finset.mem_Ioc.mpr ⟨hj, hjN⟩)).trans le_add_self
    · have hj0 : 0 < j := (Nat.zero_le K).trans_lt hj
      exact (hN ⟨j, hj0⟩ (by exact_mod_cast hjN)).trans le_self_add
  obtain ⟨C, hC, hCle⟩ := hband N
  refine ⟨ENNReal.ofReal κ * (D * C),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hD hC), fun i => ?_⟩
  have he : (fun j : ℕ => ENNReal.ofReal ((j : ℝ) ^ (b - 2))) =
      fun j => ENNReal.ofReal κ * w j + 0 * w j := by
    funext j
    rw [zero_mul, add_zero, ← ENNReal.ofReal_mul hκ0.le]
    congr 1
    field_simp
  rw [he, occupation_const_mul_add, zero_mul, add_zero, ENNReal.ofReal_mul hκ0.le, ← mul_add]
  gcongr
  exact (occupation_le hdrift i).trans (by gcongr; exact hCle i)

/-- The recursion on the order: an upper bound of constant `m` at the order `q - 1` gives an upper
bound of constant `q m / d` at the order `q ≥ 1`, where `d` is the limit of the normalized power
drift of order `2 q`. -/
theorem MomentUpperBound.succ (h : ZeroDrift p c s P)
    (hband : ∀ M : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ, bandTime (chainKernel p) K M i ≤ C)
    {q m d : ℝ} (hq : 1 ≤ q) (hqP : 2 * q ≤ P) (hm : 0 ≤ m)
    (hd : d = -(2 * q * c + 2 * q * (2 * q - 1) / 2 * s ^ 2)) (hd0 : 0 < d)
    (hprev : MomentUpperBound p K (q - 1) m) : MomentUpperBound p K q (q * m / d) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine momentUpperBound_of_const hq0 (by positivity) fun κ hκ => ?_
  have hc : Tendsto (fun ε : ℝ => q * ((m + ε) * (1 / d + ε))) (𝓝[>] 0) (𝓝 (q * m / d)) := by
    have h1 : ContinuousAt (fun ε : ℝ => q * ((m + ε) * (1 / d + ε))) 0 := by fun_prop
    have h2 : q * ((m + 0) * (1 / d + 0)) = q * m / d := by ring
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεκ, hε⟩ :=
    ((hc.eventually (gt_mem_nhds hκ)).and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  have hε0 : 0 < ε := hε
  obtain ⟨M, D, hD, hle⟩ := hprev.exists_band (lt_add_of_pos_right m hε0)
  obtain ⟨C, hC, hocc⟩ := exists_occupation_power_le h hband (by linarith : 2 ≤ 2 * q) hqP hd hd0
    (lt_add_of_pos_right (1 / d) hε0)
  obtain ⟨B, hB, hBle⟩ := hband M
  refine ⟨ENNReal.ofReal q * (ENNReal.ofReal (m + ε) * C + D * B), by finiteness, fun i _ => ?_⟩
  calc
    entranceMoment (chainKernel p) K q i ≤ ENNReal.ofReal q *
        occupation (chainKernel p) K (entranceMoment (chainKernel p) K (q - 1)) i :=
      entranceMoment_le_occupation _ K hq i
    _ ≤ ENNReal.ofReal q * occupation (chainKernel p) K
        (fun j => ENNReal.ofReal (m + ε) * ENNReal.ofReal ((j : ℝ) ^ (2 * q - 2)) +
          D * (Ioc K M).indicator 1 j) i := by
      gcongr
      refine occupation_mono (fun j hj => ?_) i
      rw [← ENNReal.ofReal_mul (by positivity), show 2 * q - 2 = 2 * (q - 1) by ring]
      exact hle j hj
    _ = ENNReal.ofReal q * (ENNReal.ofReal (m + ε) * occupation (chainKernel p) K
        (fun j => ENNReal.ofReal ((j : ℝ) ^ (2 * q - 2))) i +
          D * bandTime (chainKernel p) K M i) := by
      rw [occupation_const_mul_add, occupation_indicator]
    _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (m + ε) *
        (ENNReal.ofReal ((1 / d + ε) * (i : ℝ) ^ (2 * q)) + C) + D * B) := by
      gcongr
      · exact hocc i
      · exact hBle i
    _ = ENNReal.ofReal (q * ((m + ε) * (1 / d + ε)) * (i : ℝ) ^ (2 * q)) +
        ENNReal.ofReal q * (ENNReal.ofReal (m + ε) * C + D * B) := by
      rw [show q * ((m + ε) * (1 / d + ε)) * (i : ℝ) ^ (2 * q) =
        q * ((m + ε) * ((1 / d + ε) * (i : ℝ) ^ (2 * q))) by ring,
        ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_mul (p := m + ε) (by positivity)]
      ring
    _ ≤ _ := by gcongr

/-! ## Moments and convergence in law -/

section Law

variable {ι : Type*} {u : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {W : Measure Ω'} [IsProbabilityMeasure W]
  {Y : ∀ n, Ω n → ℝ≥0∞} {R : Ω' → ℝ}

private noncomputable def truncPow (q : ℝ) (hq : 0 ≤ q) (A : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (|x| ^ q) A)
    ((continuous_abs.rpow_const fun _ => Or.inr hq).min continuous_const) A fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact min_le_right _ _

private lemma truncPow_apply (q : ℝ) (hq : 0 ≤ q) (A : ℝ≥0) (x : ℝ) :
    truncPow q hq A x = min (|x| ^ q) A := rfl

private lemma lintegral_truncPow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) (q : ℝ) (hq : 0 ≤ q) (A : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (truncPow q hq A (f ω)) ∂μ =
      ENNReal.ofReal (∫ ω, truncPow q hq A (f ω) ∂μ) := by
  have hi : Integrable (fun ω => truncPow q hq A (f ω)) μ :=
    Integrable.of_bound
      ((truncPow q hq A).continuous.measurable.comp_aemeasurable hf).aestronglyMeasurable
      ‖truncPow q hq A‖ (ae_of_all _ fun ω => (truncPow q hq A).norm_coe_le_norm _)
  refine (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => ?_)).symm
  simp only [truncPow_apply, Pi.zero_apply]
  positivity

private lemma tendsto_lintegral_truncPow
    (hY : ∀ n, AEMeasurable (fun ω => (Y n ω).toReal) (μ n)) (hR : AEMeasurable R W)
    (hlaw : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ ω, F (Y n ω).toReal ∂μ n) u
      (𝓝 (∫ ω, F (R ω) ∂W))) (q : ℝ) (hq : 0 ≤ q) (A : ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (truncPow q hq A (Y n ω).toReal) ∂μ n) u
      (𝓝 (∫⁻ ω, ENNReal.ofReal (truncPow q hq A (R ω)) ∂W)) := by
  rw [lintegral_truncPow hR]
  simp_rw [lintegral_truncPow (hY _)]
  exact ENNReal.tendsto_ofReal (hlaw _)

/-- Lower bound of the moments from convergence in law: every constant below the moment of order
`q` of the limit is eventually below the moments of order `q`. -/
theorem eventually_lt_lintegral_rpow
    (hY : ∀ n, AEMeasurable (fun ω => (Y n ω).toReal) (μ n)) (hR : AEMeasurable R W)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hlaw : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ ω, F (Y n ω).toReal ∂μ n) u
      (𝓝 (∫ ω, F (R ω) ∂W))) {q : ℝ} (hq : 0 ≤ q) {κ : ℝ≥0∞}
    (hκ : κ < ∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W) :
    ∀ᶠ n in u, κ < ∫⁻ ω, Y n ω ^ q ∂μ n := by
  have hmono : Tendsto (fun A : ℕ => ∫⁻ ω, ENNReal.ofReal (truncPow q hq A (R ω)) ∂W) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun A => ENNReal.measurable_ofReal.comp_aemeasurable
        ((truncPow q hq A).continuous.measurable.comp_aemeasurable hR)
    · refine ae_of_all _ fun ω A B hAB => ENNReal.ofReal_le_ofReal ?_
      simp only [truncPow_apply]
      exact min_le_min_left _ (by exact_mod_cast hAB)
    · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (|R ω| ^ q)
      filter_upwards [eventually_ge_atTop N] with A hA
      have hle : |R ω| ^ q ≤ ((A : ℝ≥0) : ℝ) :=
        hN.trans (by simpa using (Nat.cast_le (α := ℝ)).mpr hA)
      rw [truncPow_apply, min_eq_left hle, abs_of_nonneg (hR0 ω),
        ENNReal.ofReal_rpow_of_nonneg (hR0 ω) hq]
  obtain ⟨A, hA⟩ := (hmono.eventually (lt_mem_nhds hκ)).exists
  filter_upwards [(tendsto_lintegral_truncPow hY hR hlaw q hq A).eventually (lt_mem_nhds hA)]
    with n hn
  refine hn.trans_le (lintegral_mono fun ω => ?_)
  calc
    ENNReal.ofReal (truncPow q hq A (Y n ω).toReal) ≤ ENNReal.ofReal ((Y n ω).toReal ^ q) := by
      apply ENNReal.ofReal_le_ofReal
      rw [truncPow_apply, abs_of_nonneg ENNReal.toReal_nonneg]
      exact min_le_left _ _
    _ = ENNReal.ofReal (Y n ω).toReal ^ q :=
      (ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq).symm
    _ ≤ Y n ω ^ q := ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq

private lemma rpow_le_truncPow_add {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {A : ℝ≥0} (hA : 0 < A)
    {y : ℝ≥0∞} (hy : y ≠ ⊤) : y ^ q ≤
      ENNReal.ofReal (truncPow q hq.le (A ^ q) y.toReal) +
        ENNReal.ofReal ((A : ℝ) ^ (q - 1)) * y := by
  have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have he : y ^ q = ENNReal.ofReal (y.toReal ^ q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hy0 hq.le, ENNReal.ofReal_toReal hy]
  rw [truncPow_apply, abs_of_nonneg hy0, NNReal.coe_rpow]
  rcases le_total y.toReal A with h | h
  · rw [min_eq_left (Real.rpow_le_rpow hy0 h hq.le), he]
    exact le_self_add
  · have hypos : 0 < y.toReal := hAR.trans_le h
    refine le_trans ?_ le_add_self
    rw [he]
    nth_rw 2 [← ENNReal.ofReal_toReal hy]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      y.toReal ^ q = y.toReal ^ (q - 1) * y.toReal := by
        rw [Real.rpow_sub_one hypos.ne', div_mul_cancel₀ _ hypos.ne']
      _ ≤ (A : ℝ) ^ (q - 1) * y.toReal := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hAR h (by linarith : q - 1 ≤ 0)) hy0

/-- Upper bound of the moments of order in `(0, 1)` from convergence in law and a bound of the
means. -/
theorem eventually_lintegral_rpow_lt
    (hY : ∀ n, AEMeasurable (fun ω => (Y n ω).toReal) (μ n)) (hR : AEMeasurable R W)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hlaw : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ ω, F (Y n ω).toReal ∂μ n) u
      (𝓝 (∫ ω, F (R ω) ∂W))) (hfin : ∀ n, ∀ᵐ ω ∂μ n, Y n ω ≠ ⊤)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hmean : ∀ᶠ n in u, ∫⁻ ω, Y n ω ∂μ n ≤ B)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {κ : ℝ≥0∞}
    (hκ : ∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W < κ) :
    ∀ᶠ n in u, ∫⁻ ω, Y n ω ^ q ∂μ n < κ := by
  have hsmall : Tendsto (fun A : ℝ => ∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W +
      ENNReal.ofReal (A ^ (q - 1)) * B) atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W)) := by
    have h1 : Tendsto (fun A : ℝ => A ^ (q - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hq1)
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hB)
    simpa using h2.const_add (∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W)
  obtain ⟨A₀, hA₀, hApos⟩ :=
    ((hsmall.eventually (gt_mem_nhds hκ)).and (eventually_gt_atTop 0)).exists
  let A : ℝ≥0 := ⟨A₀, hApos.le⟩
  have hA : 0 < A := hApos
  have hle : ∫⁻ ω, ENNReal.ofReal (truncPow q hq.le (A ^ q) (R ω)) ∂W ≤
      ∫⁻ ω, ENNReal.ofReal (R ω) ^ q ∂W := by
    refine lintegral_mono fun ω => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hR0 ω) hq.le]
    apply ENNReal.ofReal_le_ofReal
    rw [truncPow_apply, abs_of_nonneg (hR0 ω)]
    exact min_le_left _ _
  have hlim := (tendsto_lintegral_truncPow hY hR hlaw q hq.le (A ^ q)).add_const
    (ENNReal.ofReal (A₀ ^ (q - 1)) * B)
  have hlt : ∫⁻ ω, ENNReal.ofReal (truncPow q hq.le (A ^ q) (R ω)) ∂W +
      ENNReal.ofReal (A₀ ^ (q - 1)) * B < κ := (add_le_add hle le_rfl).trans_lt hA₀
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), hmean] with n hn hnB
  refine lt_of_le_of_lt ?_ hn
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (truncPow q hq.le (A ^ q) (Y n ω).toReal))
      (μ n) := ENNReal.measurable_ofReal.comp_aemeasurable
    ((truncPow q hq.le (A ^ q)).continuous.measurable.comp_aemeasurable (hY n))
  calc
    ∫⁻ ω, Y n ω ^ q ∂μ n ≤ ∫⁻ ω, ENNReal.ofReal (truncPow q hq.le (A ^ q) (Y n ω).toReal) +
        ENNReal.ofReal (A₀ ^ (q - 1)) * Y n ω ∂μ n := by
      apply lintegral_mono_ae
      filter_upwards [hfin n] with ω hω
      exact rpow_le_truncPow_add hq hq1 hA hω
    _ = ∫⁻ ω, ENNReal.ofReal (truncPow q hq.le (A ^ q) (Y n ω).toReal) ∂μ n +
        ENNReal.ofReal (A₀ ^ (q - 1)) * ∫⁻ ω, Y n ω ∂μ n := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

end Law

/-! ## The constants -/

/-- The moment of order `q` of `1 / (2 s ^ 2 g)`, for a gamma variable `g` of parameter
`(1 + r) / 2`, where `r = -2 c / s ^ 2`. -/
@[expose] noncomputable def limitMoment (c s q : ℝ) : ℝ :=
  (1 / (2 * s ^ 2)) ^ q *
    (Real.Gamma ((1 + -2 * c / s ^ 2) / 2 - q) / Real.Gamma ((1 + -2 * c / s ^ 2) / 2))

private lemma limitMoment_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q < (1 + -2 * c / s ^ 2) / 2) :
    0 ≤ limitMoment c s q := by
  have h1 := Real.Gamma_pos_of_pos (sub_pos.mpr hq')
  have h2 := Real.Gamma_pos_of_pos (hq.trans_lt hq')
  unfold limitMoment
  positivity

private lemma limitMoment_zero (h : 0 < (1 + -2 * c / s ^ 2) / 2) : limitMoment c s 0 = 1 := by
  unfold limitMoment
  rw [Real.rpow_zero, one_mul, sub_zero, div_self (Real.Gamma_pos_of_pos h).ne']

private lemma drift_eq (hs : 0 < s) (q : ℝ) :
    -(2 * q * c + 2 * q * (2 * q - 1) / 2 * s ^ 2) =
      2 * s ^ 2 * q * ((1 + -2 * c / s ^ 2) / 2 - q) := by
  field_simp
  ring

private lemma limitMoment_succ (hs : 0 < s) {q : ℝ} (hq : 0 < q)
    (hq' : q < (1 + -2 * c / s ^ 2) / 2) :
    q * limitMoment c s (q - 1) / -(2 * q * c + 2 * q * (2 * q - 1) / 2 * s ^ 2) =
      limitMoment c s q := by
  rw [drift_eq hs]
  unfold limitMoment
  set a := (1 + -2 * c / s ^ 2) / 2
  have haq : 0 < a - q := sub_pos.mpr hq'
  have hG := Real.Gamma_pos_of_pos (hq.trans hq')
  have hs2 : (0 : ℝ) < 1 / (2 * s ^ 2) := by positivity
  rw [show a - (q - 1) = (a - q) + 1 by ring, Real.Gamma_add_one haq.ne',
    Real.rpow_sub_one hs2.ne']
  field_simp

/-! ## Convergence of the moments -/

section Main

variable {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+}

/-- The moments of the normalized absorption time, in normalized form. -/
private lemma lintegral_normalized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Ω → ℝ≥0∞) (n : ℕ+) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω, (T ω / ENNReal.ofReal ((n : ℝ) ^ 2)) ^ q ∂μ =
      (∫⁻ ω, T ω ^ q ∂μ) / ENNReal.ofReal ((n : ℝ) ^ (2 * q)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have he : ENNReal.ofReal ((n : ℝ) ^ 2) ^ q = ENNReal.ofReal ((n : ℝ) ^ (2 * q)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, Real.rpow_mul hn.le]
    norm_num
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hq, he, div_eq_mul_inv]
  exact lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn _)).ne')

private lemma normalized_le_iff {A : ℝ≥0∞} {κ q : ℝ} (n : ℕ+) :
    A / ENNReal.ofReal ((n : ℝ) ^ (2 * q)) ≤ ENNReal.ofReal κ ↔
      A ≤ ENNReal.ofReal (κ * (n : ℝ) ^ (2 * q)) := by
  have hn : (0 : ℝ) < (n : ℝ) ^ (2 * q) := Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul' hn.le]

private lemma entranceMoment_ne_top_of_le_one {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {i : ℕ}
    (h : entranceMoment (chainKernel p) K 1 i ≠ ⊤) :
    entranceMoment (chainKernel p) K q i ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h⟩) ?_
  calc
    entranceMoment (chainKernel p) K q i ≤
        ∫⁻ w, 1 + entrance K w ^ (1 : ℝ)
          ∂BGW.Probability.TimeChange.canonicalChainMeasure (chainKernel p) i := by
      refine lintegral_mono fun w => ?_
      rcases le_total (entrance K w) 1 with h | h
      · exact (ENNReal.rpow_le_one h hq).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h hq1).trans le_add_self
    _ = _ := by
      rw [lintegral_add_left measurable_const]
      simp [entranceMoment]

/-- The upper bound of the moments of every order `q < (1 + r) / 2` with `2 q ≤ P`, with the
constant of the limit. The hypothesis `hfrac` gives the orders in `(0, 1)` from the mean. -/
private theorem momentUpperBound (h : ZeroDrift p c s P) (hr : 1 < -2 * c / s ^ 2)
    (hband : ∀ M : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ, bandTime (chainKernel p) K M i ≤ C)
    (hfrac : MomentUpperBound p K 1 (limitMoment c s 1) → ∀ q, 0 < q → q < 1 →
      MomentUpperBound p K q (limitMoment c s q))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < (1 + -2 * c / s ^ 2) / 2) (hqP : 2 * q ≤ P) :
    MomentUpperBound p K q (limitMoment c s q) := by
  have hs := h.variance_pos
  have hzero : MomentUpperBound p K 0 (limitMoment c s 0) := by
    rw [limitMoment_zero (by linarith)]
    refine ⟨fun i _ => by rw [entranceMoment_zero]; exact ENNReal.one_ne_top, fun κ hκ => ?_⟩
    refine Eventually.of_forall fun n => ?_
    rw [entranceMoment_zero, mul_zero, Real.rpow_zero, mul_one]
    exact ENNReal.one_le_ofReal.mpr hκ.le
  have hstep {q : ℝ} (hq1 : 1 ≤ q) (hq' : q < (1 + -2 * c / s ^ 2) / 2) (hqP : 2 * q ≤ P)
      (hprev : MomentUpperBound p K (q - 1) (limitMoment c s (q - 1))) :
      MomentUpperBound p K q (limitMoment c s q) := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    rw [← limitMoment_succ hs hq0 hq']
    refine hprev.succ h hband hq1 hqP
      (limitMoment_nonneg (sub_nonneg.mpr hq1) (by linarith)) rfl ?_
    rw [drift_eq hs]
    have := sub_pos.mpr hq'
    positivity
  have hmean : MomentUpperBound p K 1 (limitMoment c s 1) :=
    hstep le_rfl (by linarith) (by linarith [h.order]) (by rwa [sub_self])
  have hind (N : ℕ) : ∀ q : ℝ, 0 ≤ q → q < N → q < (1 + -2 * c / s ^ 2) / 2 → 2 * q ≤ P →
      MomentUpperBound p K q (limitMoment c s q) := by
    induction N with
    | zero =>
      intro q hq hqN
      exact absurd hqN (by simpa using hq)
    | succ N ih =>
      intro q hq hqN hq' hqP
      rcases lt_or_ge q 1 with h1 | h1
      · rcases hq.eq_or_lt with rfl | hq0
        · exact hzero
        · exact hfrac hmean q hq0 h1
      · push_cast at hqN
        exact hstep h1 hq' hqP (ih (q - 1) (by linarith) (by linarith) (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt q
  exact hind N q hq hN hq' hqP

/-- **Theorem 5(iii)**: for `r > 1`, convergence of the moments of order `q` of the normalized
absorption time, for `1 ≤ q < (1 + r) / 2` and `2 q ≤ P`, and of its mean. The hypotheses `h3` and
`hband` are Theorem 3(i) for the limiting process and the bound of the time spent in a band. -/
theorem part_iii (h : ZeroDrift p c s P) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (hX : ∀ n, IsChain p n (X n) (μ n)) {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    (h3 : Theorem3i p square 0 (c - s ^ 2 / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)))
    (hband : ∀ K, Accessible p K → ∀ M : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i : ℕ,
      ∑' k : ℕ, BGW.Probability.TimeChange.canonicalChainMeasure (chainKernel p) i
        {w | (k : ℝ≥0∞) < BGW.Probability.TimeChange.extendedAbsorptionTime
          (fun k (w : ℕ → ℕ) => w k) K w ∧ w k ∈ Ioc (K : ℕ) M} ≤ C) :
    let r := -2 * c / s ^ 2
    1 < r → ∀ K, Accessible p K →
      (∀ q, 1 ≤ q → q < (1 + r) / 2 → 2 * q ≤ P →
        Tendsto (fun n : ℕ+ =>
            (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ q ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ (2 * q)))
          atTop (𝓝 (ENNReal.ofReal (1 / (2 * s ^ 2) ^ q *
            (Real.Gamma ((1 + r) / 2 - q) / Real.Gamma ((1 + r) / 2)))))) ∧
      Tendsto (fun n : ℕ+ =>
          (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (1 / (s ^ 2 * (r - 1))))) := by
  intro r hr K hK
  have hs := h.variance_pos
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  set ν := -(1 + -2 * c / s ^ 2) / 2 with hν
  have hνa : ν = -((1 + r) / 2) := by rw [hν]; ring
  have hν0 : ν < 0 := by rw [hνa]; linarith
  have hbe : ν * s ^ 2 = c - s ^ 2 / 2 := by rw [hν]; field_simp; ring
  obtain ⟨hA1, hA2, hA3, -⟩ := proposition5_2 c s P h
  have hset : Setting p square 0 (c - s ^ 2 / 2) s 2 μ X W (brownianLevy s ν) :=
    { scale := ZeroDriftLimit.isScale_square
      levyMeasure := isLevyMeasure_zero
      a1 := hA1
      a2 := by rwa [show c - s ^ 2 / 2 = (2 * c - s ^ 2) / 2 by ring]
      prob := hμ
      chain := hX
      prob_limit := inferInstance
      levy := hbe ▸ isLevy_brownianLevy hs hW }
  obtain ⟨hfin, hfinW, hjoint⟩ := h3 hset ⟨2, zero_lt_two, hA3 2 zero_lt_two h.order.le⟩
    ((driftsToBot_brownianLevy_iff hs hW).mpr hν0) K hK
  let Y (n : ℕ+) (ω : Ω n) : ℝ≥0∞ :=
    (returnTime (X n) K ω : ℝ≥0∞) / ENNReal.ofReal ((n : ℝ) ^ 2)
  let R (w : C(ℝ≥0, ℝ)) : ℝ := (lifetime 2 fun t => brownianLevy s ν t w).toReal
  have hYreal (n : ℕ+) (ω : Ω n) : (Y n ω).toReal =
      (returnTime (X n) K ω : ℝ≥0∞).toReal / square n := by
    simp only [Y, square]
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]
  have hYm (n : ℕ+) : AEMeasurable (fun ω => (Y n ω).toReal) (μ n) := by
    simp_rw [hYreal]
    exact (hjoint.1 n).2
  have hRm : AEMeasurable R W := hjoint.2.1.2
  have hR0 (w : C(ℝ≥0, ℝ)) : 0 ≤ R w := ENNReal.toReal_nonneg
  have hlaw (F : ℝ →ᵇ ℝ) : Tendsto (fun n => ∫ ω, F (Y n ω).toReal ∂μ n) atTop
      (𝓝 (∫ w, F (R w) ∂W)) := by
    simp_rw [hYreal]
    exact hjoint.snd F
  have hYfin (n : ℕ+) : ∀ᵐ ω ∂μ n, Y n ω ≠ ⊤ := by
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    filter_upwards [hfin n] with ω hω
    exact ENNReal.div_ne_top (ENat.toENNReal_ne_top.mpr hω)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hmomR {q : ℝ} (hq : 0 ≤ q) (hq' : q < (1 + r) / 2) :
      ∫⁻ w, ENNReal.ofReal (R w) ^ q ∂W = ENNReal.ofReal (limitMoment c s q) := by
    refine Eq.trans ?_
      (lintegral_scaled_lifetime_drifted_brownian_rpow hW hq hq' (sq_pos_of_pos hs))
    apply lintegral_congr_ae
    filter_upwards [hfinW, lifetime_brownianLevy (ν := ν) hs hW] with w hw he
    simp only [R]
    rw [ENNReal.ofReal_toReal hw, he, hνa]
  have hYmom (n : ℕ+) {q : ℝ} (hq : 0 ≤ q) : ∫⁻ ω, Y n ω ^ q ∂μ n =
      (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ q ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ (2 * q)) :=
    lintegral_normalized _ n hq
  have hcan (n : ℕ+) (hn : K < n) {q : ℝ} (hq : 0 ≤ q) :
      ∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ q ∂μ n = entranceMoment (chainKernel p) K q n := by
    have := hμ n
    exact (hX n).lintegral_returnTime_pow_eq_extended hn hq
  have hupper {q m κ : ℝ} (hq : 0 ≤ q) (H : MomentUpperBound p K q m) (hκ : m < κ) :
      ∀ᶠ n : ℕ+ in atTop, ∫⁻ ω, Y n ω ^ q ∂μ n ≤ ENNReal.ofReal κ := by
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (H.2 κ hκ),
      tendsto_PNat_val_atTop_atTop.eventually (eventually_gt_atTop (K : ℕ))] with n hn hnK
    rw [hYmom n hq, normalized_le_iff, hcan n (by exact_mod_cast hnK) hq]
    exact hn
  have hfrac (H : MomentUpperBound p K 1 (limitMoment c s 1)) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
      MomentUpperBound p K q (limitMoment c s q) := by
    have hq' : q < (1 + r) / 2 := by linarith
    refine ⟨fun i hi => entranceMoment_ne_top_of_le_one hq.le hq1.le (H.1 i hi), fun κ hκ => ?_⟩
    have hmean : ∀ᶠ n in atTop, ∫⁻ ω, Y n ω ∂μ n ≤ ENNReal.ofReal (limitMoment c s 1 + 1) := by
      simpa only [ENNReal.rpow_one] using hupper zero_le_one H (lt_add_one _)
    have hev := eventually_lintegral_rpow_lt hYm hRm hR0 hlaw hYfin ENNReal.ofReal_ne_top hmean
      hq hq1 (κ := ENNReal.ofReal κ) (by
        rw [hmomR hq.le hq']
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (limitMoment_nonneg hq.le hq')).mpr hκ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    filter_upwards [eventually_ge_atTop (N : ℕ), eventually_gt_atTop (K : ℕ)] with n hn hnK
    let n' : ℕ+ := ⟨n, K.pos.trans hnK⟩
    have hle := (hN n' (by exact_mod_cast hn)).le
    rw [hYmom n' hq.le, normalized_le_iff, hcan n' (by exact_mod_cast hnK) hq.le] at hle
    exact hle
  have hconv (q : ℝ) (hq : 1 ≤ q) (hq' : q < (1 + r) / 2) (hqP : 2 * q ≤ P) :
      Tendsto (fun n : ℕ+ =>
          (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ q ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ (2 * q)))
        atTop (𝓝 (ENNReal.ofReal (limitMoment c s q))) := by
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    have H := momentUpperBound h hr (hband K hK) hfrac hq0 hq' hqP
    simp_rw [← hYmom _ hq0]
    refine tendsto_order.mpr ⟨fun κ hκ => ?_, fun κ hκ => ?_⟩
    · exact eventually_lt_lintegral_rpow hYm hRm hR0 hlaw hq0 (by rwa [hmomR hq0 hq'])
    · obtain ⟨κ', -, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hκ
      filter_upwards [hupper hq0 H
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (limitMoment_nonneg hq0 hq')).mp h1)] with n hn
      exact hn.trans_lt h2
  refine ⟨fun q hq hq' hqP => ?_, ?_⟩
  · have hl := hconv q hq hq' hqP
    rwa [limitMoment, Real.div_rpow zero_le_one (by positivity), Real.one_rpow] at hl
  · have hl := hconv 1 le_rfl (by linarith) (by linarith [h.order])
    have hm : limitMoment c s 1 = 1 / (s ^ 2 * (r - 1)) := by
      rw [← limitMoment_succ hs zero_lt_one (by change 1 < (1 + r) / 2; linarith), sub_self,
        limitMoment_zero (by change 0 < (1 + r) / 2; linarith), drift_eq hs]
      change _ = 1 / (s ^ 2 * (-2 * c / s ^ 2 - 1))
      generalize -2 * c / s ^ 2 = x
      congr 1 <;> ring
    rw [hm] at hl
    refine hl.congr fun n => ?_
    simp only [ENNReal.rpow_one, mul_one]
    norm_num

end Main

end SelfSimilarMarkovChains.ZeroDriftMoments
