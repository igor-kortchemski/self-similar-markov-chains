/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.ChainLaw
public import SelfSimilarMarkovChains.Bridges.Moments
public import SelfSimilarMarkovChains.Convergence.Perturbation
public import SelfSimilarMarkovChains.Estimates.BandOccupation
public import SelfSimilarMarkovChains.Estimates.Lifetime
public import SelfSimilarMarkovChains.Proofs.Theorem3_i
public import BGW.Probability.TimeChange.AbsorptionMeanConvergence

/-!
# Helpers for the proof of Remark 4.10

The moments of order `q < β₀ / γ` of the rescaled absorption time converge. The modulated Foster
drift of an exponent `q' ∈ (q, β₀ / γ)` bounds the moments of order `q'`, and the convergence in law
of Theorem 3(i) then passes to the moments of order `q` by uniform integrability.

The bound of the moments down to the given cutoff `K` and Theorem 3(i) are hypotheses of the main
statement `remark4_10_of`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction
open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains.Remark4_10

/-! ## From convergence in law to convergence of extended moments -/

private theorem ofReal_abs_toReal_rpow {x : ℝ≥0∞} (hx : x ≠ ⊤) {q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (|x.toReal| ^ q) = x ^ q := by
  rw [abs_of_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq, ENNReal.ofReal_toReal hx]

private theorem lintegral_rpow_eq_ofReal {Θ : Type*} [MeasurableSpace Θ] {m : Measure Θ}
    {V : Θ → ℝ≥0∞} (hV : AEMeasurable (fun ω => (V ω).toReal) m) (hfin : ∀ᵐ ω ∂m, V ω ≠ ⊤)
    {q : ℝ} (hq : 0 ≤ q)
    (hint : Integrable (fun x : ℝ => |x| ^ q) (m.map fun ω => (V ω).toReal)) :
    ∫⁻ ω, V ω ^ q ∂m =
      ENNReal.ofReal (∫ x : ℝ, |x| ^ q ∂m.map fun ω => (V ω).toReal) := by
  have hF : Measurable fun x : ℝ => ENNReal.ofReal (|x| ^ q) :=
    ((Real.continuous_rpow_const hq).comp continuous_abs).measurable.ennreal_ofReal
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg x) q),
    lintegral_map' hF.aemeasurable hV]
  apply lintegral_congr_ae
  filter_upwards [hfin] with ω hω
  exact (ofReal_abs_toReal_rpow hω hq).symm

/-- Convergence in law of extended nonnegative variables that are almost surely finite, with a
bound of the moments of order `r` for large indices, gives finiteness of the limiting moment and
convergence of the moments of every order `q < r`. -/
theorem tendsto_lintegral_rpow_of_law
    {Θ : ℕ+ → Type*} [∀ n, MeasurableSpace (Θ n)] {m : ∀ n, Measure (Θ n)}
    [∀ n, IsProbabilityMeasure (m n)] {Θ' : Type*} [MeasurableSpace Θ'] {m' : Measure Θ'}
    [IsProbabilityMeasure m'] {U : ∀ n, Θ n → ℝ≥0∞} {R : Θ' → ℝ≥0∞}
    (hU : ∀ n, AEMeasurable (fun ω => (U n ω).toReal) (m n))
    (hR : AEMeasurable (fun ω => (R ω).toReal) m')
    (hUfin : ∀ n, ∀ᵐ ω ∂m n, U n ω ≠ ⊤) (hRfin : ∀ᵐ ω ∂m', R ω ≠ ⊤)
    (hlaw : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ ω, F (U n ω).toReal ∂m n) atTop
      (𝓝 (∫ ω, F (R ω).toReal ∂m')))
    {q r : ℝ} (hq : 0 < q) (hqr : q < r) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmoment : ∀ᶠ n in atTop, ∫⁻ ω, U n ω ^ r ∂m n ≤ C) :
    ∫⁻ ω, R ω ^ q ∂m' < ⊤ ∧
      Tendsto (fun n => ∫⁻ ω, U n ω ^ q ∂m n) atTop (𝓝 (∫⁻ ω, R ω ^ q ∂m')) := by
  have hr : 0 ≤ r := (hq.trans hqr).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmoment
  let e (k : ℕ) : ℕ+ := ⟨N + k, Nat.add_pos_left N.pos k⟩
  have he : Tendsto e atTop atTop := by
    refine tendsto_atTop_atTop.2 fun j => ⟨j, fun k hk => ?_⟩
    change (j : ℕ) ≤ N + k
    omega
  have hNe (k : ℕ) : N ≤ e k := by
    change (N : ℕ) ≤ N + k
    omega
  let P (k : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(m (e k)).map fun ω => (U (e k) ω).toReal, inferInstance⟩
  let Q : ProbabilityMeasure ℝ := ⟨m'.map fun ω => (R ω).toReal, inferInstance⟩
  have hPQ : Tendsto P atTop (𝓝 Q) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    have h := (hlaw F).comp he
    have hQ : ∫ x, F x ∂(Q : Measure ℝ) = ∫ ω, F (R ω).toReal ∂m' :=
      integral_map hR F.continuous.aestronglyMeasurable
    rw [hQ]
    refine h.congr fun k => ?_
    exact (integral_map (hU (e k)) F.continuous.aestronglyMeasurable).symm
  have hbound (k : ℕ) : ∫⁻ x, ‖x‖ₑ ^ r ∂(P k : Measure ℝ) ≤ ENNReal.ofReal C.toReal := by
    rw [ENNReal.ofReal_toReal hC]
    refine le_trans (le_of_eq ?_) (hN (e k) (hNe k))
    refine (lintegral_map' (measurable_enorm.pow_const r).aemeasurable (hU (e k))).trans ?_
    apply lintegral_congr_ae
    filter_upwards [hUfin (e k)] with ω hω
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  obtain ⟨hiP, hiQ, hlim⟩ := tendsto_integral_rpow_of_lintegral_rpow_le P Q hPQ hq hqr hbound
  have hlimit := lintegral_rpow_eq_ofReal hR hRfin hq.le hiQ
  refine ⟨hlimit.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hsub : Tendsto (fun k => ∫⁻ ω, U (e k) ω ^ q ∂m (e k)) atTop
      (𝓝 (∫⁻ ω, R ω ^ q ∂m')) := by
    rw [hlimit]
    refine (ENNReal.tendsto_ofReal hlim).congr fun k => ?_
    exact (lintegral_rpow_eq_ofReal (hU (e k)) (hUfin (e k)) hq.le (hiP k)).symm
  let d (n : ℕ+) : ℕ := n - N
  have hd : Tendsto d atTop atTop := by
    refine tendsto_atTop_atTop.2 fun j => ⟨e j, fun n hn => ?_⟩
    have hn' : (N : ℕ) + j ≤ n := hn
    change j ≤ (n : ℕ) - N
    omega
  refine (hsub.comp hd).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℕ) ≤ n := hn
  have hed : e (d n) = n := PNat.eq (Nat.add_sub_cancel' hn')
  exact congrArg (fun j => ∫⁻ ω, U j ω ^ q ∂m j) hed

/-! ## The moment bound -/

section Main

variable {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {Pi : Measure ℝ} {b σ γ : ℝ}
  {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {X : ∀ n, ℕ → Ω n → ℕ+} {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {ξ : ℝ≥0 → Ω' → ℝ}

/-- Assumption (A4) makes the limiting Lévy process drift to `-∞`. -/
theorem driftsToBot_of_A4 (hset : Setting p a Pi b σ γ μ X ν ξ) {β₀ : ℝ}
    (hA4 : A4 p a Pi b σ γ β₀) : DriftsToBot ξ ν := by
  have := hset.prob_limit
  have hβ₀ : 0 < β₀ := hset.scale.index_pos.trans hA4.index_lt
  exact hset.levy.driftsToBot_of_laplaceExponent_neg hset.levyMeasure hβ₀
    (lintegral_exp_lt_top hset.scale hset.levyMeasure hset.a1 hA4.tail hβ₀) hA4.laplace_neg

/-- Under (A4), a monotone scale equivalent to `a` has a Foster drift of every order
`r ∈ (1, β₀ / γ)` above some level, and its powers of order `r` are integrable for every row above
the cutoff `K`. -/
theorem exists_foster_scale (hset : Setting p a Pi b σ γ μ X ν ξ) {K : ℕ+} {β₀ : ℝ}
    (hA4 : A4 p a Pi b σ γ β₀) (hmom : ∀ n, K < n → HasMoment p n β₀) {r : ℝ} (hr : 1 < r)
    (hrβ : r < β₀ / γ) :
    ∃ v : ℕ → ℝ, EquivalentMonotoneScale (cleanScale a) v ∧
      (∀ i, (K : ℕ) < i → Integrable (fun j => v j ^ r) (chainKernel p i)) ∧
      ∃ M : ℕ, (K : ℕ) ≤ M ∧ FosterDrift (chainKernel p) v M r := by
  have hγ := hset.scale.index_pos
  have hb : γ < γ * r := lt_mul_of_one_lt_right hγ hr
  have hbβ : γ * r < β₀ := by rwa [lt_div_iff₀' hγ] at hrβ
  have hdiv : γ * r / γ = r := mul_div_cancel_left₀ r hγ.ne'
  have hmom' := momentsAboveCutoff_bgw (a := a) (Pi := Pi) (b := b) (σ := σ) hmom
  obtain ⟨v, hv, hrv, M, hKM, hdrift⟩ :=
    foster_modulated_drift (generatorData p (cleanScale a) Pi b σ)
      (valid_generatorData hset.scale hset.levyMeasure) hset.a1.generatorData
      hset.a2.generatorData (hA4.bgw hset.scale hset.levyMeasure hset.a1) hmom'
      hset.scale.cleanScale.regularlyVaryingSeq hset.scale.cleanScale.pos hb hbβ
  rw [hdiv] at hdrift
  refine ⟨v, hv, fun i hi => ?_, M, hKM, hdrift⟩
  have h := FosterEstimates.integrable_scale_power hrv hv.1 hv.2.1 hv.2.2.1 hγ hb hbβ
    (chainKernel_no_zero p i (K.pos.trans hi)) (hmom' i hi)
  rwa [hdiv] at h

/-- A bound of the moments of the absorption time by the powers of an equivalent scale gives a
bound of the rescaled moments for large starting points. -/
theorem eventually_lintegral_rescaled_returnTime_le (hset : Setting p a Pi b σ γ μ X ν ξ)
    {K : ℕ+} {v : ℕ → ℝ} (hv : EquivalentMonotoneScale (cleanScale a) v) {r : ℝ} (hr : 0 ≤ r)
    {C : ℝ≥0∞} (hC : ∀ n : ℕ+, K < n →
      ∫⁻ w, extendedAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K w ^ r
        ∂canonicalChainMeasure (chainKernel p) n ≤ C * ENNReal.ofReal (v n ^ r)) :
    ∀ᶠ n : ℕ+ in atTop,
      ∫⁻ ω, ((returnTime (X n) K ω : ℝ≥0∞) / ENNReal.ofReal (a n)) ^ r ∂μ n ≤
        C * ENNReal.ofReal 2 ^ r := by
  have hratio : Tendsto (fun n : ℕ+ => v n / cleanScale a n) atTop (𝓝 1) :=
    PNat.tendsto_comp_val_iff.mpr hv.2.2.2
  filter_upwards [hratio.eventually (Iio_mem_nhds one_lt_two), eventually_ge_atTop (K + 1)]
    with n hn hKn'
  have hKn : K < n := PNat.add_one_le_iff.mp hKn'
  have := hset.prob n
  have ha : 0 < a n := hset.scale.pos n n.pos
  have hvn : v n ≤ 2 * a n := by
    have h : v n / a n < 2 := by simpa only [cleanScale, PNat.ne_zero, ↓reduceIte] using hn
    exact ((div_lt_iff₀ ha).mp h).le
  have hA0 : ENNReal.ofReal (a n) ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hAr0 : ENNReal.ofReal (a n) ^ r ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ha) ENNReal.ofReal_ne_top).ne'
  have hArt : ENNReal.ofReal (a n) ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top
  calc
    _ = ∫⁻ ω, (ENNReal.ofReal (a n) ^ r)⁻¹ * (returnTime (X n) K ω : ℝ≥0∞) ^ r ∂μ n := by
      apply lintegral_congr
      intro ω
      rw [ENNReal.div_rpow_of_nonneg _ _ hr, div_eq_mul_inv, mul_comm]
    _ = (ENNReal.ofReal (a n) ^ r)⁻¹ * ∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ r ∂μ n :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hAr0)
    _ ≤ (ENNReal.ofReal (a n) ^ r)⁻¹ *
        (C * (ENNReal.ofReal 2 ^ r * ENNReal.ofReal (a n) ^ r)) := by
      gcongr
      rw [(hset.chain n).lintegral_returnTime_pow_eq_extended hKn hr]
      refine (hC n hKn).trans ?_
      gcongr
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hr]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hv.1 n) hvn hr)
    _ = C * ENNReal.ofReal 2 ^ r *
        ((ENNReal.ofReal (a n) ^ r)⁻¹ * ENNReal.ofReal (a n) ^ r) := by ring
    _ = C * ENNReal.ofReal 2 ^ r := by rw [ENNReal.inv_mul_cancel hAr0 hArt, mul_one]

/-! ## The main statement -/

/-- Remark 4.10, from the moment bound down to every accessible cutoff and from Theorem 3(i). -/
theorem remark4_10_of
    (hband : ∀ K : ℕ+, Accessible p K → ∀ (M : ℕ) (q c : ℝ) (v : ℕ → ℝ), (K : ℕ) ≤ M → 1 ≤ q →
      0 < c → (∀ i, 0 ≤ v i) → (∀ i, 1 ≤ i → 0 < v i) → Monotone v →
      (∀ i, (K : ℕ) < i → Integrable (fun j => v j ^ q) (chainKernel p i)) →
      (∀ i, M < i → (∫ j, v j ^ q ∂chainKernel p i) - v i ^ q ≤ -c * v i ^ (q - 1)) →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (n : ℕ+), K < n →
        ∫⁻ w, extendedAbsorptionTime (fun k (w : ℕ → ℕ) => w k) K w ^ q
          ∂canonicalChainMeasure (chainKernel p) n ≤ C * ENNReal.ofReal (v n ^ q))
    (h3 : Theorem3i p a Pi b σ γ μ X ν ξ) : Remark4_10 p a Pi b σ γ μ X ν ξ := by
  intro hset K hK β₀ hA4 hmom q hq hqβ
  have := hset.prob
  have := hset.prob_limit
  have hβ₀ : 0 < β₀ := hset.scale.index_pos.trans hA4.index_lt
  obtain ⟨hTfin, hIfin, hjoint⟩ :=
    h3 hset ⟨β₀, hβ₀, hA4.tail⟩ (driftsToBot_of_A4 hset hA4) K hK
  obtain ⟨r, hqr, hrβ⟩ := exists_between hqβ
  have hr : 1 < r := hq.trans_lt hqr
  obtain ⟨v, hv, hint, M, hKM, c, hc, -, hdrift⟩ := exists_foster_scale hset hA4 hmom hr hrβ
  obtain ⟨C, hC, hCbound⟩ :=
    hband K hK M r c v hKM hr.le hc hv.1 hv.2.1 hv.2.2.1 hint hdrift
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hreal (n : ℕ+) (ω : Ω n) :
      ((returnTime (X n) K ω : ℝ≥0∞) / ENNReal.ofReal (a n)).toReal =
        (returnTime (X n) K ω : ℝ≥0∞).toReal / a n := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (hset.scale.pos n n.pos).le]
  refine tendsto_lintegral_rpow_of_law
    (U := fun n ω => (returnTime (X n) K ω : ℝ≥0∞) / ENNReal.ofReal (a n))
    (R := fun ω => lifetime γ fun t => ξ t ω) (fun n => ?_) hjoint.2.1.2 (fun n => ?_) hIfin
    (fun F => ?_) (zero_lt_one.trans_le hq) hqr
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofReal_ne_top))
    (eventually_lintegral_rescaled_returnTime_le hset hv hr0 hCbound)
  · simpa only [hreal] using (hjoint.1 n).2
  · filter_upwards [hTfin n] with ω hω
    exact ENNReal.div_ne_top (by simpa using hω)
      (ENNReal.ofReal_pos.mpr (hset.scale.pos n n.pos)).ne'
  · simpa only [hreal] using hjoint.snd F

/-- The moments of the normalized absorption time converge. -/
theorem remark4_10_proof : Remark4_10 p a Pi b σ γ μ X ν ξ := by
  refine remark4_10_of (fun K hK M q c v hKM hq hc hv0 hvpos hmono hint hdrift => ?_)
    Theorem3_i.theorem3_i_proof
  obtain ⟨C, hC, h⟩ :=
    exists_absorptionTime_rpow_bound_of_band hKM hK hq hc hv0 hvpos hmono hint hdrift
  exact ⟨C, hC, fun n hn => h n (PNat.coe_lt_coe _ _ |>.mpr hn)⟩

end Main

end SelfSimilarMarkovChains.Remark4_10
