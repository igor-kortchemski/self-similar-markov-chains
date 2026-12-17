/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Applications.BrownianLevy
public import SelfSimilarMarkovChains.Applications.InverseGamma
public import SelfSimilarMarkovChains.Convergence.Perturbation
public import SelfSimilarMarkovChains.Proofs.PowerDrift
public import SelfSimilarMarkovChains.Results.Proposition5_2

/-! # The zero-drift application of the general limit theorems -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace SelfSimilarMarkovChains.ZeroDriftLimit

/-- The quadratic scale `n ↦ n ^ 2` is a scale of index two. -/
theorem isScale_square : IsScale 2 square where
  index_pos := by norm_num
  pos n hn := sq_pos_of_pos (by exact_mod_cast (show 0 < n by omega))
  regularlyVarying x hx := by
    have h := ((tendsto_nat_floor_mul_div_atTop hx.le).comp
      tendsto_natCast_atTop_atTop).pow 2
    simpa only [Function.comp_apply, square, div_pow, ← Real.rpow_natCast,
      Nat.cast_ofNat] using h

private theorem exists_smaller_of_powerDrift_neg {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {γ β : ℝ} (ha : IsScale γ a) (hβ : 0 < β) {n : ℕ+}
    (hn : powerDrift p a n β < 0) : ∃ k : ℕ+, k < n ∧ p n k ≠ 0 := by
  by_contra! h
  have hInt : 0 ≤ ∫ x, (Real.exp (β * x) - 1) ∂jumpLaw p n := by
    rw [jumpLaw, integral_map (measurable_of_countable _).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (β * x) - 1)
        ((p n).toMeasure.map fun k : ℕ+ => Real.log k - Real.log n)),
      ← PMF.restrict_toMeasure_support]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (p n).support_countable.measurableSet] with k hk
    have hnk : n ≤ k := le_of_not_gt fun hkn => hk (h k hkn)
    apply sub_nonneg.mpr
    apply Real.one_le_exp
    exact mul_nonneg hβ.le (sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast hnk)))
  have ha' := ha.pos n n.pos
  exact (not_lt_of_ge (mul_nonneg ha'.le hInt)) hn

/-- Negative power drift eventually forces every large state to charge a strictly smaller state. -/
private theorem eventually_exists_smaller {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {γ β : ℝ} (ha : IsScale γ a) (hβ : 0 < β)
    (hdrift : ∀ᶠ n : ℕ+ in atTop, powerDrift p a n β < 0) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∃ k : ℕ+, k < n ∧ p n k ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdrift
  exact ⟨N, fun n hn => exists_smaller_of_powerDrift_neg ha hβ (hN n hn)⟩

/-- Eventual negative power drift gives a finite low band accessible from every state. -/
theorem exists_accessible_of_eventually_powerDrift_neg {p : ℕ+ → PMF ℕ+}
    {a : ℕ → ℝ} {γ β : ℝ} (ha : IsScale γ a) (hβ : 0 < β)
    (hdrift : ∀ᶠ n : ℕ+ in atTop, powerDrift p a n β < 0) :
    ∃ K : ℕ+, Accessible p K := by
  obtain ⟨N, hN⟩ := eventually_exists_smaller ha hβ hdrift
  refine ⟨N, fun n => ?_⟩
  suffices ∀ m : ℕ, ∀ n : ℕ+, n.val = m →
      ∃ (k : ℕ) (x : ℕ → ℕ+), x 0 = n ∧ x k ≤ N ∧
        ∀ i < k, p (x i) (x (i + 1)) ≠ 0 from this n.val n rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro n rfl
      by_cases hn : n ≤ N
      · exact ⟨0, fun _ => n, rfl, hn, by simp⟩
      obtain ⟨j, hjn, hpj⟩ := hN n (le_of_not_ge hn)
      obtain ⟨k, x, hx0, hxN, hpx⟩ := ih j.val (by exact_mod_cast hjn) j rfl
      refine ⟨k + 1, fun i => if i = 0 then n else x (i - 1), by simp, ?_, ?_⟩
      · simpa using hxN
      intro i hi
      by_cases hi0 : i = 0
      · subst i
        simpa [hx0] using hpj
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hpx l (by omega)

/-- The common Brownian setting for a chain with asymptotically zero drift. -/
theorem setting_of_zeroDrift {p : ℕ+ → PMF ℕ+} {Ω : ℕ+ → Type}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+}
    {c s P : ℝ} (hZD : ZeroDrift p c s P) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hchain : ∀ n, IsChain p n (X n) (μ n)) {W : Measure C(ℝ≥0, ℝ)}
    (hWprob : IsProbabilityMeasure W)
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W) :
    IsScale 2 square ∧ Setting p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)) := by
  obtain ⟨hA1, hA2, htail, _⟩ := proposition5_2 c s P hZD
  refine ⟨isScale_square, isScale_square, isLevyMeasure_zero, hA1, hA2, hprob, hchain,
    hWprob, ?_⟩
  convert isLevy_brownianLevy hZD.variance_pos hW using 1
  field_simp [ne_of_gt hZD.variance_pos]
  ring

private lemma laplaceExponent_zeroDrift_neg {c s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (hβr : β < 1 + -2 * c / s ^ 2) :
    laplaceExponent s ((2 * c - s ^ 2) / 2) 0 β < 0 := by
  rw [laplaceExponent_zero]
  have hid : s ^ 2 * β ^ 2 / 2 + (2 * c - s ^ 2) / 2 * β =
      (s ^ 2 * β / 2) * (β - (1 + -2 * c / s ^ 2)) := by
    field_simp [ne_of_gt hs]
    ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hβr)

/-- The first part of Theorem 5 for a fixed Brownian realization of the Bessel limit. -/
theorem part_i {p : ℕ+ → PMF ℕ+} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+} {c s P : ℝ}
    {W : Measure C(ℝ≥0, ℝ)} {F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)}
    {B : Measure C(ℝ≥0, ℝ)} (hFm : Measurable F) (hB : B = W.map F)
    (hpath : ∀ᵐ w ∂W, ∀ t : ℝ≥0,
      lamperti 2 (fun u => brownianLevy s (-(1 + -2 * c / s ^ 2) / 2) u w) t = s * F w t)
    (hWprob : IsProbabilityMeasure W)
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    (hT1 : Theorem1 p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)))
    (hT4 : Theorem4 p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)))
    (hZD : ZeroDrift p c s P) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hchain : ∀ n, IsChain p n (X n) (μ n)) :
    -2 * c / s ^ 2 ≤ -1 ∨ 1 < -2 * c / s ^ 2 →
      TendstoInLaw atTop μ (fun n => rescaled square n (X n)) B (fun w t => s * w t) := by
  intro hcases
  have hS := (setting_of_zeroDrift hZD hprob hchain hWprob hW).2
  apply tendstoInLaw_lamperti_brownianLevy hFm hB hpath
  rcases hcases with hr | hr
  · apply hT1 hS
    intro hdrift
    have hneg := (driftsToBot_brownianLevy_iff hZD.variance_pos hW).mp hdrift
    linarith
  · let β₀ := (2 + min (1 + -2 * c / s ^ 2) P) / 2
    have hmin : 2 < min (1 + -2 * c / s ^ 2) P := lt_min (by linarith) hZD.order
    have hβ₀ : 2 < β₀ := by dsimp [β₀]; linarith
    have hβ₀r : β₀ < 1 + -2 * c / s ^ 2 := by
      dsimp [β₀]
      linarith [min_le_left (1 + -2 * c / s ^ 2) P]
    have hβ₀P : β₀ ≤ P := by dsimp [β₀]; linarith [min_le_right (1 + -2 * c / s ^ 2) P]
    exact hT4 hS β₀ ((proposition5_2 c s P hZD).2.2.2 hr β₀ hβ₀ hβ₀r hβ₀P)

/-- Some finite low band is accessible when `-1 < r`. -/
theorem exists_accessible_of_zeroDrift {p : ℕ+ → PMF ℕ+} {c s P : ℝ}
    (hZD : ZeroDrift p c s P) (hr : -1 < -2 * c / s ^ 2) : ∃ K : ℕ+, Accessible p K := by
  let r := -2 * c / s ^ 2
  let β₀ := min ((1 + r) / 2) (P / 2)
  have hrpos : 0 < 1 + r := by dsimp [r]; linarith
  have hP : 0 < P := zero_lt_two.trans hZD.order
  have hβ₀ : 0 < β₀ := lt_min (div_pos hrpos zero_lt_two) (half_pos hP)
  have hβ₀r : β₀ < 1 + r := by
    dsimp [β₀]
    linarith [min_le_left ((1 + r) / 2) (P / 2)]
  have hβ₀P : β₀ < P := by
    dsimp [β₀]
    linarith [min_le_right ((1 + r) / 2) (P / 2)]
  have htail := (proposition5_2 c s P hZD).2.2.1 P hP le_rfl
  have hlim := tendsto_powerDrift isScale_square isLevyMeasure_zero
    (proposition5_2 c s P hZD).1 (proposition5_2 c s P hZD).2.1 htail hβ₀ hβ₀P
  exact exists_accessible_of_eventually_powerDrift_neg isScale_square hβ₀
    (hlim.eventually_lt_const (laplaceExponent_zeroDrift_neg hZD.variance_pos hβ₀ hβ₀r))

/-- The second part of Theorem 5 for a fixed Brownian realization of the Bessel limit. -/
theorem part_ii {p : ℕ+ → PMF ℕ+} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+} {c s P : ℝ}
    {W : Measure C(ℝ≥0, ℝ)} {F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)}
    {B : Measure C(ℝ≥0, ℝ)} (hFm : Measurable F) (hB : B = W.map F)
    (hpath : ∀ᵐ w ∂W, ∀ t : ℝ≥0,
      lamperti 2 (fun u => brownianLevy s (-(1 + -2 * c / s ^ 2) / 2) u w) t = s * F w t)
    (hWprob : IsProbabilityMeasure W)
    (hW : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) W)
    (hT3 : Theorem3i p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)))
    (hZD : ZeroDrift p c s P) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hchain : ∀ n, IsChain p n (X n) (μ n)) :
    -1 < -2 * c / s ^ 2 → (∃ K, Accessible p K) ∧ ∀ K, Accessible p K →
      TendstoInLaw atTop μ (fun n => rescaled square n (stoppedChain (X n) K)) B
        (fun w t => s * w t) ∧
      (∀ n, ∀ᵐ ω ∂μ n, returnTime (X n) K ω ≠ ⊤) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        Tendsto (fun n : ℕ+ => ∫ ω, f ((returnTime (X n) K ω : ℝ≥0∞).toReal / n ^ 2) ∂μ n)
          atTop (𝓝 (∫ g, f (1 / (2 * s ^ 2 * g)) ∂gammaMeasure ((1 + -2 * c / s ^ 2) / 2) 1)) := by
  intro hr
  refine ⟨exists_accessible_of_zeroDrift hZD hr, fun K hK => ?_⟩
  have hS := (setting_of_zeroDrift hZD hprob hchain hWprob hW).2
  have hP : 0 < P := zero_lt_two.trans hZD.order
  have htail := (proposition5_2 c s P hZD).2.2.1 P hP le_rfl
  have hA3 : A3 p square := ⟨P, hP, htail⟩
  have hdrift : DriftsToBot (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)) W :=
    (driftsToBot_brownianLevy_iff hZD.variance_pos hW).mpr (by linarith)
  obtain ⟨hfin, _, hjoint⟩ := hT3 hS hA3 hdrift K hK
  refine ⟨tendstoInLaw_lamperti_brownianLevy hFm hB hpath hjoint.fst, hfin, ?_⟩
  intro f hf hfb
  obtain ⟨C, hC⟩ := hfb
  let G : BoundedContinuousFunction ℝ ℝ :=
    { toFun := f
      continuous_toFun := hf
      map_bounded' := ⟨2 * C, fun x y => by
        rw [Real.dist_eq]
        calc
          |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC x) (hC y)
          _ = 2 * C := by ring⟩ }
  have hscalar := hjoint.snd G
  have hlimit : (∫ w, G (lifetime 2 (fun t =>
      brownianLevy s (-(1 + -2 * c / s ^ 2) / 2) t w)).toReal ∂W) =
      ∫ g, f (1 / (2 * s ^ 2 * g)) ∂gammaMeasure ((1 + -2 * c / s ^ 2) / 2) 1 := by
    have heq : (∫ w, G (lifetime 2 (fun t =>
        brownianLevy s (-(1 + -2 * c / s ^ 2) / 2) t w)).toReal ∂W) =
        ∫ w, f ((lifetime 2 (fun u => w u + (-((1 + -2 * c / s ^ 2) / 2)) * u)).toReal /
          s ^ 2) ∂W := by
      apply integral_congr_ae
      filter_upwards [lifetime_brownianLevy hZD.variance_pos hW] with w hw
      change f _ = f _
      have hfun : (fun u : ℝ≥0 => w u + (-(1 + -2 * c / s ^ 2) / 2) * (u : ℝ)) =
          (fun u : ℝ≥0 => w u + (-((1 + -2 * c / s ^ 2) / 2)) * (u : ℝ)) := by
        funext u
        ring
      rw [hw, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg s), hfun]
    rw [heq]
    exact integral_scaled_lifetime_drifted_brownian (by linarith) hW (s ^ 2) hf.measurable
  rw [hlimit] at hscalar
  exact hscalar

/-- The moment conclusions of Theorem 5(iii), packaged without a Bessel realization. -/
@[expose] def ThirdPart {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    (p : ℕ+ → PMF ℕ+) (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → ℕ+) (c s P : ℝ) : Prop :=
  1 < -2 * c / s ^ 2 → ∀ K, Accessible p K →
    (∀ q, 1 ≤ q → q < (1 + -2 * c / s ^ 2) / 2 → 2 * q ≤ P →
      Tendsto (fun n : ℕ+ =>
          (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ^ q ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ (2 * q)))
        atTop (𝓝 (ENNReal.ofReal (1 / (2 * s ^ 2) ^ q *
          (Real.Gamma ((1 + -2 * c / s ^ 2) / 2 - q) /
            Real.Gamma ((1 + -2 * c / s ^ 2) / 2)))))) ∧
    Tendsto (fun n : ℕ+ =>
        (∫⁻ ω, (returnTime (X n) K ω : ℝ≥0∞) ∂μ n) / ENNReal.ofReal ((n : ℝ) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (1 / (s ^ 2 * (-2 * c / s ^ 2 - 1)))))

/-- Exact hypotheses on Theorems 1, 3(i) and 4 used to assemble the zero-drift application. -/
@[expose] def GeneralTheorems {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    (p : ℕ+ → PMF ℕ+) (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℕ → Ω n → ℕ+) : Prop :=
  ∀ (c s : ℝ) (W : Measure C(ℝ≥0, ℝ)),
    Theorem1 p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)) ∧
    Theorem3i p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2)) ∧
    Theorem4 p square 0 ((2 * c - s ^ 2) / 2) s 2 μ X W
      (brownianLevy s (-(1 + -2 * c / s ^ 2) / 2))

/-- Theorem 5, with Theorems 1, 3(i) and 4 and the moment conclusions as explicit hypotheses. -/
theorem theorem5_of_parts {p : ℕ+ → PMF ℕ+} {Ω : ℕ+ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, ℕ → Ω n → ℕ+} (hgeneral : GeneralTheorems p μ X)
    (hthird : ∀ c s P : ℝ, ZeroDrift p c s P → (∀ n, IsProbabilityMeasure (μ n)) →
      (∀ n, IsChain p n (X n) (μ n)) → ThirdPart p μ X c s P) : Theorem5 p μ X := by
  intro c s P hZD hprob hchain
  dsimp only
  obtain ⟨W, F, B, hWprob, hW, hFm, hB, hBessel, hpath⟩ :=
    exists_isStoppedBessel_brownianLevy (ν := -(1 + -2 * c / s ^ 2) / 2) hZD.variance_pos
  obtain ⟨hT1, hT3, hT4⟩ := hgeneral c s W
  exact ⟨B, hBessel,
    part_i hFm hB hpath hWprob hW hT1 hT4 hZD hprob hchain,
    part_ii hFm hB hpath hWprob hW hT3 hZD hprob hchain,
    hthird c s P hZD hprob hchain⟩

end SelfSimilarMarkovChains.ZeroDriftLimit
