/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Rows of the fragmentation-coagulation chain

The coagulation rates are integrals of binomial probabilities. If `J` is a binomial variable of
parameters `n` and `x`, a coagulation takes `n` to `n + 1 - J` when `J ≥ 2`, so the fraction lost is
`(J - 1)₊ / n`, of mean at most `x` and close to `x` in probability. Dominated convergence then
gives the limit of `n E[f(X₁ / n) - f(1)]` for a chain started from `n`. The limit is first proved
for an array of test functions, then for a fixed `f`, bounded or of polynomial growth.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace SelfSimilarMarkovChains

/-! ## Binomial weights -/

/-- The probability that a binomial variable of parameters `n` and `x` equals `j`. -/
@[expose] noncomputable def binomialWeight (n j : ℕ) (x : ℝ) : ℝ :=
  (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)

/-- The binomial weights are the point masses of the binomial law. -/
theorem binomialWeight_eq_binomial (n j : ℕ) (x : unitInterval) :
    binomialWeight n j x = (binomial n x).real {j} := by
  rw [binomial_real_singleton]
  rfl

private theorem binomialWeight_eq_eval (n j : ℕ) (x : ℝ) :
    binomialWeight n j x = (bernsteinPolynomial ℝ n j).eval x := by
  simp [bernsteinPolynomial, binomialWeight]

/-- Binomial weights are nonnegative for a parameter in `[0, 1]`. -/
theorem binomialWeight_nonneg (n j : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ binomialWeight n j x := by
  have := sub_nonneg.2 h1
  unfold binomialWeight
  positivity

/-- Binomial weights are measurable in the parameter. -/
theorem measurable_binomialWeight (n j : ℕ) : Measurable (binomialWeight n j) := by
  unfold binomialWeight
  fun_prop

/-- The binomial weights sum to `1`. -/
theorem sum_binomialWeight (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), binomialWeight n j x = 1 := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  simpa only [Polynomial.eval_finsetSum, ← binomialWeight_eq_eval, Polynomial.eval_one] using h

/-- The mean of the binomial law. -/
theorem sum_mul_binomialWeight (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * binomialWeight n j x = n * x := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  simpa only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X, ← binomialWeight_eq_eval] using h

/-- The variance of the binomial law. -/
theorem sum_sq_mul_binomialWeight (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n * x - j) ^ 2 * binomialWeight n j x = n * x * (1 - x) := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ n)
  simpa only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_natCast, Polynomial.eval_X, ← binomialWeight_eq_eval] using h

/-- The mean of `(J - 1)₊ / n` is at most `x`, for `J` binomial of parameters `n` and `x`. -/
theorem sum_pred_div_mul_binomialWeight_le (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑ j ∈ Finset.range (n + 1), ((j - 1 : ℕ) : ℝ) / n * binomialWeight n j x ≤ x := by
  calc ∑ j ∈ Finset.range (n + 1), ((j - 1 : ℕ) : ℝ) / n * binomialWeight n j x
      ≤ ∑ j ∈ Finset.range (n + 1), (n : ℝ)⁻¹ * ((j : ℝ) * binomialWeight n j x) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hb := binomialWeight_nonneg n j h0 h1
        have hj : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
        rw [← mul_assoc, div_eq_inv_mul]
        gcongr
    _ = (n : ℝ)⁻¹ * (n * x) := by rw [← Finset.mul_sum, sum_mul_binomialWeight]
    _ ≤ x := by
        rcases eq_or_ne (n : ℝ) 0 with hn | hn
        · simpa [hn] using h0
        · rw [inv_mul_cancel_left₀ hn]

/-- Concentration of the binomial law: if `J` is binomial of parameters `s i → ∞` and `x`, then
`E[ψ i J] → c` as soon as the `ψ i` are uniformly bounded and `ψ i j` is close to `c` when `j / s i`
is close to `x`. -/
theorem tendsto_sum_mul_binomialWeight {ι : Type*} {l : Filter ι} {s : ι → ℕ}
    (hs : Tendsto s l atTop) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {ψ : ι → ℕ → ℝ} {c K : ℝ}
    (hK : ∀ᶠ i in l, ∀ j ≤ s i, |ψ i j| ≤ K)
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ j ≤ s i, |(j : ℝ) / s i - x| < δ → |ψ i j - c| < ε) :
    Tendsto (fun i => ∑ j ∈ Finset.range (s i + 1), ψ i j * binomialWeight (s i) j x) l
      (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := hc (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun i => (|K| + |c|) / δ ^ 2 / (s i : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  filter_upwards [hK, hc, hlim.eventually_lt_const (half_pos hε), hs.eventually_gt_atTop 0]
    with i hKi hci hli hn
  have hn' : (0 : ℝ) < s i := by exact_mod_cast hn
  have hw := sum_binomialWeight (s i) x
  have heq : ∑ j ∈ Finset.range (s i + 1), ψ i j * binomialWeight (s i) j x - c =
      ∑ j ∈ Finset.range (s i + 1), (ψ i j - c) * binomialWeight (s i) j x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
  rw [Real.dist_eq, heq]
  calc |∑ j ∈ Finset.range (s i + 1), (ψ i j - c) * binomialWeight (s i) j x|
      ≤ ∑ j ∈ Finset.range (s i + 1), |(ψ i j - c) * binomialWeight (s i) j x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (s i + 1), (ε / 2 * binomialWeight (s i) j x +
          (|K| + |c|) / δ ^ 2 / (s i : ℝ) ^ 2 *
            ((s i * x - j) ^ 2 * binomialWeight (s i) j x)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ s i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hb := binomialWeight_nonneg (s i) j h0 h1
        rw [abs_mul, abs_of_nonneg hb, ← mul_assoc, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hb
        by_cases hd : |(j : ℝ) / s i - x| < δ
        · have h2 := hci j hj' hd
          have h3 : 0 ≤ (|K| + |c|) / δ ^ 2 / (s i : ℝ) ^ 2 * (s i * x - j) ^ 2 := by positivity
          linarith
        · have h2 : |ψ i j - c| ≤ |K| + |c| := by
            have h := norm_sub_le (ψ i j) c
            simp only [Real.norm_eq_abs] at h
            linarith [hKi j hj', le_abs_self K]
          have h3 : δ ^ 2 ≤ ((j : ℝ) / s i - x) ^ 2 := by
            rw [← sq_abs ((j : ℝ) / s i - x)]
            have := not_lt.1 hd
            gcongr
          have h4 : (|K| + |c|) / δ ^ 2 / (s i : ℝ) ^ 2 * (s i * x - j) ^ 2 =
              (|K| + |c|) * (((j : ℝ) / s i - x) ^ 2 / δ ^ 2) := by
            field_simp
            ring
          have h5 : 1 ≤ ((j : ℝ) / s i - x) ^ 2 / δ ^ 2 := (one_le_div (by positivity)).2 h3
          have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ |K| + |c|)
          rw [h4]
          linarith
    _ = ε / 2 + (|K| + |c|) / δ ^ 2 / (s i : ℝ) ^ 2 * (s i * x * (1 - x)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw,
          sum_sq_mul_binomialWeight, mul_one]
    _ ≤ ε / 2 + (|K| + |c|) / δ ^ 2 / s i := by
        have h2 : x * (1 - x) ≤ 1 := by nlinarith
        have h3 : (|K| + |c|) / δ ^ 2 / (s i : ℝ) ^ 2 * (s i * x * (1 - x)) =
            (|K| + |c|) / δ ^ 2 / s i * (x * (1 - x)) := by
          field_simp
        have h4 := mul_le_mul_of_nonneg_left h2
          (by positivity : 0 ≤ (|K| + |c|) / δ ^ 2 / (s i : ℝ))
        rw [h3]
        linarith
    _ < ε := by linarith

private theorem abs_pred_div_sub_le (n j : ℕ) :
    |((j - 1 : ℕ) : ℝ) / n - (j : ℝ) / n| ≤ 1 / n := by
  rw [← sub_div, abs_div, Nat.abs_cast]
  gcongr
  rcases j with - | j
  · simp
  · simp

/-- If `J` is binomial of parameters `n` and `x`, then `(J - 1)₊ / n → x` in probability. -/
theorem tendsto_binomialWeight_pred_div {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ j ∈ (Finset.range (n + 1)).filter
      (fun j => ε ≤ |((j - 1 : ℕ) : ℝ) / n - x|), binomialWeight n j x) atTop (𝓝 0) := by
  have h := tendsto_sum_mul_binomialWeight (s := fun n : ℕ => n) tendsto_id h0 h1 (c := 0) (K := 1)
    (ψ := fun n j => if ε ≤ |((j - 1 : ℕ) : ℝ) / n - x| then 1 else 0)
    (Eventually.of_forall fun n j _ => by split_ifs <;> simp) ?_
  · refine h.congr fun n => ?_
    simp only [Finset.sum_filter, ite_mul, one_mul, zero_mul]
  · intro η hη
    refine ⟨ε / 2, half_pos hε, ?_⟩
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (half_pos hε)] with n hn j _ hj
    have h2 := abs_sub_le (((j - 1 : ℕ) : ℝ) / n) ((j : ℝ) / n) x
    have h3 := abs_pred_div_sub_le n j
    rw [ite_eq_right (by linarith)]
    simpa using hη

/-! ## Coagulation rates -/

section Coagulation

variable {Lam : Measure ℝ}

/-- The binomial representation of the coagulation rates. -/
theorem coagulationRate_eq_integral (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) :
    coagulationRate Lam n k = ∫ x, binomialWeight n (n - k + 1) x * (x ^ 2)⁻¹ ∂Lam := by
  refine integral_congr_ae ?_
  filter_upwards [hL] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hkn
  have e1 : 1 + a + b + 1 - (1 + a) + 1 = b + 2 := by omega
  have e2 : 1 + a + b + 1 - (b + 2) = a := by omega
  have e3 : 1 + a - 1 = a := by omega
  have e4 : 1 + a + b + 1 - (1 + a) - 1 = b := by omega
  have e5 : (1 + a + b + 1).choose (b + 2) = (1 + a + b + 1).choose a :=
    Nat.choose_symm_of_eq_add (by omega)
  simp only [binomialWeight, e1, e2, e3, e4, e5]
  field_simp
  ring

/-- The integrands of the binomial representation are integrable. -/
theorem integrable_binomialWeight_mul [IsFiniteMeasure Lam] (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    Integrable (fun x => binomialWeight n j x * (x ^ 2)⁻¹) Lam := by
  refine Integrable.of_bound ((measurable_binomialWeight n j).mul
    (measurable_id.pow_const 2).inv).aestronglyMeasurable (n.choose j : ℝ) ?_
  filter_upwards [hL] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2.le
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have he : binomialWeight n (2 + i) x * (x ^ 2)⁻¹ =
      n.choose (2 + i) * (x ^ i * (1 - x) ^ (n - (2 + i))) := by
    unfold binomialWeight
    field_simp
    ring
  have h2 : x ^ i ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
  have h3 : (1 - x) ^ (n - (2 + i)) ≤ 1 := pow_le_one₀ h1 (by linarith [hx.1])
  have h4 : 0 ≤ x ^ i := pow_nonneg hx.1.le i
  have h5 : 0 ≤ (1 - x) ^ (n - (2 + i)) := pow_nonneg h1 _
  rw [he, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((mul_le_mul h2 h3 h5 zero_le_one).trans_eq (one_mul 1))

/-- The coagulation rates are nonnegative. -/
theorem coagulationRate_nonneg (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1) (n k : ℕ) :
    0 ≤ coagulationRate Lam n k := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hL] with x hx
  have h0 := hx.1
  have h1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2.le
  change 0 ≤ (n.choose (k - 1) : ℝ) * x ^ (n - k - 1) * (1 - x) ^ (k - 1)
  positivity

/-- The sum of the coagulation rates against a function `g` is the integral against `x⁻² Lam(dx)`
of `E[g(n + 1 - J); J ≥ 2]`, for `J` binomial of parameters `n` and `x`. -/
theorem sum_mul_coagulationRate [IsFiniteMeasure Lam] (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1)
    (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, g k * coagulationRate Lam n k =
      ∫ x, (∑ j ∈ Finset.Icc 2 n, g (n + 1 - j) * binomialWeight n j x) * (x ^ 2)⁻¹ ∂Lam := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun j hj =>
    (integrable_binomialWeight_mul hL n (Finset.mem_Icc.1 hj).1).const_mul _]
  refine Finset.sum_nbij' (fun k => n + 1 - k) (fun j => n + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    have e1 : n + 1 - (n + 1 - k) = k := by omega
    have e2 : n + 1 - k = n - k + 1 := by omega
    rw [e1, integral_const_mul, coagulationRate_eq_integral hL hk.1 hk.2, e2]

/-- The total coagulation rate is the integral of `P(J ≥ 2)` against `x⁻² Lam(dx)`. -/
theorem sum_coagulationRate [IsFiniteMeasure Lam] (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, coagulationRate Lam n k =
      ∫ x, (∑ j ∈ Finset.Icc 2 n, binomialWeight n j x) * (x ^ 2)⁻¹ ∂Lam := by
  simpa only [one_mul] using sum_mul_coagulationRate hL (fun _ => 1) n

/-- A function of the state after a coagulation, as a function of the number of particles
involved. -/
private noncomputable def coagulationTest (n : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 2 ≤ j then g (n + 1 - j) else 0

private theorem sum_coagulationTest (n : ℕ) (g : ℕ → ℝ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 2 n, g (n + 1 - j) * binomialWeight n j x =
      ∑ j ∈ Finset.range (n + 1), coagulationTest n g j * binomialWeight n j x := by
  have he : Finset.Icc 2 n = (Finset.range (n + 1)).filter (fun j => 2 ≤ j) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [he, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coagulationTest
  split_ifs <;> simp

private theorem abs_coagulationTest_le {n : ℕ} {g : ℕ → ℝ} {C : ℝ}
    (hg : ∀ k, 1 ≤ k → k < n → |g k| ≤ C * (1 - (k : ℝ) / n)) {j : ℕ} (hj : j ≤ n) :
    |coagulationTest n g j| ≤ |C| * (((j - 1 : ℕ) : ℝ) / n) := by
  unfold coagulationTest
  split_ifs with h2
  · have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h := hg (n + 1 - j) (by omega) (by omega)
    have he : 1 - ((n + 1 - j : ℕ) : ℝ) / n = ((j - 1 : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [abs_zero]
    positivity

private theorem tendsto_sum_coagulationTest {ι : Type*} {l : Filter ι} {s : ι → ℕ}
    (hs : Tendsto s l atTop) {φ : ι → ℕ → ℝ} {C x c : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hC : ∀ᶠ i in l, ∀ k, 1 ≤ k → k < s i → |φ i k| ≤ C * (1 - (k : ℝ) / s i))
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ k, 1 ≤ k → k < s i →
      |(k : ℝ) / s i - (1 - x)| < δ → |φ i k - c| < ε) :
    Tendsto (fun i => ∑ j ∈ Finset.range (s i + 1),
      coagulationTest (s i) (φ i) j * binomialWeight (s i) j x) l (𝓝 c) := by
  have hs' : Tendsto (fun i => (s i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hs
  refine tendsto_sum_mul_binomialWeight hs hx.1.le hx.2.le (K := |C|) ?_ ?_
  · filter_upwards [hC] with i hi j hj
    refine (abs_coagulationTest_le hi hj).trans (mul_le_of_le_one_right (abs_nonneg C) ?_)
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Nat.sub_le j 1).trans hj
  · intro ε hε
    obtain ⟨δ, hδ, hc⟩ := hc ε hε
    have hx0 := hx.1
    refine ⟨min (δ / 2) (x / 2), by positivity, ?_⟩
    have hlim : Tendsto (fun i => 1 / (s i : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hs'
    filter_upwards [hc, hlim.eventually_lt_const (half_pos hδ), hs.eventually_gt_atTop 0,
      hs'.eventually_ge_atTop (4 / x)] with i hci hli hn hsx j hj hd
    have hn' : (0 : ℝ) < s i := by exact_mod_cast hn
    have hd1 := hd.trans_le (min_le_left _ _)
    have hd2 := hd.trans_le (min_le_right _ _)
    have h2 : 2 ≤ j := by
      have h3 : x / 2 < (j : ℝ) / s i := by linarith [(abs_lt.1 hd2).1]
      have h4 := (lt_div_iff₀ hn').1 h3
      have h5 := (div_le_iff₀ hx0).1 hsx
      have h6 : (2 : ℝ) < j := by linarith
      exact_mod_cast h6.le
    unfold coagulationTest
    rw [ite_eq_left h2]
    refine hci _ (by omega) (by omega) ?_
    have he : ((s i + 1 - j : ℕ) : ℝ) / s i - (1 - x) = -((j : ℝ) / s i - x) + 1 / s i := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (s i : ℝ))]
    linarith

/-- The integrand of `sum_mul_coagulationRate` is dominated by `x⁻¹` up to a constant. -/
private theorem norm_coagulation_integrand_le {n : ℕ} {g : ℕ → ℝ} {C x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hg : ∀ k, 1 ≤ k → k < n → |g k| ≤ C * (1 - (k : ℝ) / n)) :
    ‖(∑ j ∈ Finset.range (n + 1), coagulationTest n g j * binomialWeight n j x) * (x ^ 2)⁻¹‖ ≤
      |C| * x⁻¹ := by
  have hx0 := hx.1
  have h1 : |∑ j ∈ Finset.range (n + 1), coagulationTest n g j * binomialWeight n j x| ≤
      |C| * x := by
    calc |∑ j ∈ Finset.range (n + 1), coagulationTest n g j * binomialWeight n j x|
        ≤ ∑ j ∈ Finset.range (n + 1), |coagulationTest n g j * binomialWeight n j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            |C| * (((j - 1 : ℕ) : ℝ) / n * binomialWeight n j x) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hb := binomialWeight_nonneg n j hx.1.le hx.2.le
          rw [abs_mul, abs_of_nonneg hb, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (abs_coagulationTest_le hg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) hb
      _ ≤ |C| * x := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_pred_div_mul_binomialWeight_le n hx.1.le hx.2.le) (abs_nonneg C)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹)]
  calc _ ≤ |C| * x * (x ^ 2)⁻¹ := by gcongr
    _ = |C| * x⁻¹ := by field_simp

private theorem aestronglyMeasurable_coagulation_integrand (n : ℕ) (g : ℕ → ℝ) :
    AEStronglyMeasurable (fun x => (∑ j ∈ Finset.range (n + 1),
      coagulationTest n g j * binomialWeight n j x) * (x ^ 2)⁻¹) Lam :=
  ((Finset.measurable_fun_sum _ fun j _ => (measurable_binomialWeight n j).const_mul _).mul
    (measurable_id.pow_const 2).inv).aestronglyMeasurable

/-- The limit of the sums of the coagulation rates against an array of functions `φ i`, when
`φ i k` is at most a constant times `1 - k / s i`, and is close to `H x` when `k / s i` is close
to `1 - x`. -/
theorem tendsto_sum_mul_coagulationRate (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1) [IsFiniteMeasure Lam]
    (hinv : Integrable (fun x => x⁻¹) Lam) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {s : ι → ℕ} (hs : Tendsto s l atTop) {φ : ι → ℕ → ℝ} {C : ℝ} {H : ℝ → ℝ}
    (hC : ∀ᶠ i in l, ∀ k, 1 ≤ k → k < s i → |φ i k| ≤ C * (1 - (k : ℝ) / s i))
    (hH : ∀ᵐ x ∂Lam, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ k, 1 ≤ k → k < s i →
      |(k : ℝ) / s i - (1 - x)| < δ → |φ i k - H x| < ε) :
    Tendsto (fun i => ∑ k ∈ Finset.Ico 1 (s i), φ i k * coagulationRate Lam (s i) k) l
      (𝓝 (∫ x, H x * (x ^ 2)⁻¹ ∂Lam)) := by
  simp_rw [sum_mul_coagulationRate hL, sum_coagulationTest]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |C| * x⁻¹)
    (Eventually.of_forall fun i => aestronglyMeasurable_coagulation_integrand _ _) ?_
    (hinv.const_mul _) ?_
  · filter_upwards [hC] with i hi
    filter_upwards [hL] with x hx
    exact norm_coagulation_integrand_le hx hi
  · filter_upwards [hL, hH] with x hx hHx
    exact (tendsto_sum_coagulationTest hs hx hC hHx).mul_const _

/-- The limiting integrand of `tendsto_sum_mul_coagulationRate` is integrable. -/
theorem integrable_coagulation_limit (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1)
    (hinv : Integrable (fun x => x⁻¹) Lam) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] {s : ι → ℕ} (hs : Tendsto s l atTop) {φ : ι → ℕ → ℝ} {C : ℝ} {H : ℝ → ℝ}
    (hC : ∀ᶠ i in l, ∀ k, 1 ≤ k → k < s i → |φ i k| ≤ C * (1 - (k : ℝ) / s i))
    (hH : ∀ᵐ x ∂Lam, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ k, 1 ≤ k → k < s i →
      |(k : ℝ) / s i - (1 - x)| < δ → |φ i k - H x| < ε) :
    Integrable (fun x => H x * (x ^ 2)⁻¹) Lam := by
  have hlim : ∀ᵐ x ∂Lam, Tendsto (fun i => (∑ j ∈ Finset.range (s i + 1),
      coagulationTest (s i) (φ i) j * binomialWeight (s i) j x) * (x ^ 2)⁻¹) l
        (𝓝 (H x * (x ^ 2)⁻¹)) := by
    filter_upwards [hL, hH] with x hx hHx
    exact (tendsto_sum_coagulationTest hs hx hC hHx).mul_const _
  refine (hinv.const_mul |C|).mono' (aestronglyMeasurable_of_tendsto_ae l
    (fun i => aestronglyMeasurable_coagulation_integrand _ _) hlim) ?_
  filter_upwards [hL, hlim] with x hx hlx
  refine le_of_tendsto hlx.norm ?_
  filter_upwards [hC] with i hi
  exact norm_coagulation_integrand_le hx hi

/-- The total coagulation rate from `n` is `o(n)`. -/
theorem tendsto_sum_coagulationRate_div [IsFiniteMeasure Lam]
    (hL : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1) (hinv : Integrable (fun x => x⁻¹) Lam) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Ico 1 n, coagulationRate Lam n k) / n) atTop (𝓝 0) := by
  have h := tendsto_sum_mul_coagulationRate hL hinv (s := fun n : ℕ => n) tendsto_id
    (φ := fun n _ => 1 / (n : ℝ)) (C := 1) (H := fun _ => 0) ?_ ?_
  · simp only [zero_mul, integral_zero] at h
    refine h.congr fun n => ?_
    rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
  · refine Eventually.of_forall fun n k _ hkn => ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    rw [abs_of_pos (by positivity), one_mul, one_sub_div hn.ne']
    gcongr
    linarith
  · refine Eventually.of_forall fun x ε hε => ⟨1, one_pos, ?_⟩
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with n hn k _ _ _
    rwa [sub_zero, abs_of_nonneg (by positivity)]

end Coagulation

/-! ## The rows of the chain -/

/-- The total rate of the transitions from `n`, which normalizes the row of `n`. -/
@[expose] noncomputable def coagulationDenominator (Lam : Measure ℝ) (m : Measure ℕ+) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, coagulationRate Lam n i + n * m.real univ

namespace FragmentationCoagulation

variable {p : ℕ+ → PMF ℕ+} {Lam : Measure ℝ} {m : Measure ℕ+}

/-- The coagulation measure is carried by `(0, 1)`. -/
theorem ae_mem (h : FragmentationCoagulation p Lam m) : ∀ᵐ x ∂Lam, x ∈ Ioo (0 : ℝ) 1 :=
  mem_ae_iff.2 h.support

/-- The total fragmentation rate of a particle is positive. -/
theorem mass_pos (h : FragmentationCoagulation p Lam m) : 0 < m.real univ := by
  have := h.finite_fragmentation
  have : NeZero m := ⟨h.fragmentation_ne_zero⟩
  exact measureReal_univ_pos

/-- The normalizing denominators are positive. -/
theorem denominator_pos (h : FragmentationCoagulation p Lam m) (n : ℕ+) :
    0 < coagulationDenominator Lam m n := by
  have h1 := h.mass_pos
  have h2 : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => coagulationRate_nonneg h.ae_mem _ _) (by positivity)

/-- The normalizing denominator from `n`, divided by `n`, tends to the mass of `m`. -/
theorem tendsto_denominator_div (h : FragmentationCoagulation p Lam m) :
    Tendsto (fun n : ℕ => coagulationDenominator Lam m n / n) atTop (𝓝 (m.real univ)) := by
  have := h.finite_coagulation
  have h1 := (tendsto_sum_coagulationRate_div h.ae_mem h.integrable_inv).add_const (m.real univ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold coagulationDenominator
  rw [add_div, mul_div_cancel_left₀ _ hn']

/-- The row of `n` summed against a function `φ`: the terms are the contributions of the state `n`
itself, of the coagulations and of the fragmentations. -/
theorem hasSum_row (h : FragmentationCoagulation p Lam m) (n : ℕ+) {φ : ℕ+ → ℝ}
    (hφ : Integrable (fun j => φ (n + j)) m) :
    HasSum (fun k => φ k * (p n k).toReal)
      (φ n * (p n n).toReal +
        (∑ k ∈ Finset.Ico 1 (n : ℕ), φ k.toPNat' * coagulationRate Lam n k +
          n * ∫ j, φ (n + j) ∂m) / coagulationDenominator Lam m n) := by
  have := h.finite_fragmentation
  set F : ℕ+ → ℝ := fun k => φ k * (p n k).toReal with hF
  set D := coagulationDenominator Lam m n with hD
  have h1 : HasSum (fun k => if k = n then F k else 0) (φ n * (p n n).toReal) := by
    have h := hasSum_single (f := fun k => if k = n then F k else 0) n fun k hk => ite_eq_right hk
    simpa using h
  have h2 : HasSum (fun k => if k < n then F k else 0)
      (∑ k ∈ Finset.Ico 1 (n : ℕ), φ k.toPNat' * coagulationRate Lam n k / D) := by
    let G : ℕ → ℝ := fun i => if i ∈ Finset.Ico 1 (n : ℕ) then F i.toPNat' else 0
    have hG : HasSum G (∑ i ∈ Finset.Ico 1 (n : ℕ), G i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
    have hG' := (PNat.coe_injective.hasSum_iff (f := G) fun i hi => ite_eq_right fun hi' =>
      hi ⟨⟨i, (Finset.mem_Ico.1 hi').1⟩, rfl⟩).2 hG
    convert hG' using 1
    · funext k
      have hk : (k : ℕ) ∈ Finset.Ico 1 (n : ℕ) ↔ k < n := by
        rw [Finset.mem_Ico, PNat.coe_lt_coe]
        exact and_iff_right k.pos
      simp only [Function.comp_apply, G, hk, PNat.coe_toPNat']
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.1 hi
      have hc : (i.toPNat' : ℕ) = i := PNat.toPNat'_coe hi'.1
      have hlt : i.toPNat' < n := by rw [← PNat.coe_lt_coe, hc]; exact hi'.2
      simp only [G, ite_eq_left hi, hF]
      rw [h.down n _ hlt, hc, mul_div_assoc]
      rfl
  have h3 : HasSum (fun k => if n < k then F k else 0) (n / D * ∫ j, φ (n + j) ∂m) := by
    have hinj : Function.Injective fun j : ℕ+ => n + j := add_right_injective n
    refine (hinj.hasSum_iff fun k hk => ite_eq_right fun hk' =>
      hk ⟨k - n, PNat.add_sub_of_lt hk'⟩).1 ?_
    have hU : (⋃ j : ℕ+, {j}) = (univ : Set ℕ+) := iUnion_of_singleton _
    have hI := hasSum_integral_iUnion (μ := m) (f := fun j => φ (n + j))
      (s := fun j : ℕ+ => {j}) (fun j => measurableSet_singleton j)
      (fun i j hij => by simpa [Function.onFun] using hij) (by rw [hU]; exact hφ.integrableOn)
    rw [hU, setIntegral_univ] at hI
    simp only [integral_singleton, smul_eq_mul] at hI
    refine (hI.mul_left (n / D)).congr_fun fun j => ?_
    have hj : n < n + j := PNat.lt_add_right n j
    simp only [Function.comp_apply, ite_eq_left hj, hF, h.up, hD, coagulationDenominator]
    ring
  convert (h1.add h2).add h3 using 1
  · funext k
    rcases lt_trichotomy k n with hk | hk | hk
    · simp [hk, hk.ne, hk.not_gt]
    · simp [hk]
    · simp [hk, hk.ne', hk.not_gt]
  · rw [← Finset.sum_div]
    ring

/-- The row of `n` is absolutely summable against a function which is integrable for `m` after the
shift by `n`. -/
theorem summable_row (h : FragmentationCoagulation p Lam m) (n : ℕ+) {φ : ℕ+ → ℝ}
    (hφ : Integrable (fun j => φ (n + j)) m) : Summable fun k => φ k * (p n k).toReal :=
  (h.hasSum_row n hφ).summable

/-- The general row limit. The row of `s i` is summed against `φ i`, which vanishes at the state
`s i` itself. Below `s i`, `φ i k` is at most a constant times `1 - k / s i`, and is close to `H x`
when `k / s i` is close to `1 - x`. Above, `s i * φ i (s i + j)` tends to `L j`, with a bound that
is integrable for `m`. -/
theorem tendsto_row (h : FragmentationCoagulation p Lam m) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {s : ι → ℕ+} (hs : Tendsto s l atTop) {φ : ι → ℕ+ → ℝ} {C : ℝ}
    {g L : ℕ+ → ℝ} {H : ℝ → ℝ} (hself : ∀ᶠ i in l, φ i (s i) = 0)
    (hdown : ∀ᶠ i in l, ∀ k < s i, |φ i k| ≤ C * (1 - (k : ℝ) / s i))
    (hH : ∀ᵐ x ∂Lam, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ k < s i,
      |(k : ℝ) / s i - (1 - x)| < δ → |φ i k - H x| < ε)
    (hg : Integrable g m) (hup : ∀ᶠ i in l, ∀ j, s i * |φ i (s i + j)| ≤ g j)
    (hL : ∀ᵐ j ∂m, Tendsto (fun i => s i * φ i (s i + j)) l (𝓝 (L j))) :
    Tendsto (fun i => s i * ∑' k, φ i k * (p (s i) k).toReal) l
      (𝓝 (1 / m.real univ * (∫ j, L j ∂m + ∫ x, H x * (x ^ 2)⁻¹ ∂Lam))) := by
  have := h.finite_coagulation
  have hsN : Tendsto (fun i => (s i : ℕ)) l atTop := tendsto_PNat_val_atTop_atTop.comp hs
  have hlt : ∀ i k, 1 ≤ k → k < (s i : ℕ) → ((k.toPNat' : ℕ) = k ∧ k.toPNat' < s i) := by
    intro i k hk hki
    have hc : (k.toPNat' : ℕ) = k := PNat.toPNat'_coe hk
    exact ⟨hc, by rw [← PNat.coe_lt_coe, hc]; exact hki⟩
  have h1 := tendsto_sum_mul_coagulationRate h.ae_mem h.integrable_inv hsN
    (φ := fun i k => φ i k.toPNat') (C := C) (H := H)
    (by
      filter_upwards [hdown] with i hi k hk hki
      have h2 := hi _ (hlt i k hk hki).2
      rwa [(hlt i k hk hki).1] at h2)
    (by
      filter_upwards [hH] with x hx ε hε
      obtain ⟨δ, hδ, hx⟩ := hx ε hε
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hx] with i hi k hk hki hd
      exact hi _ (hlt i k hk hki).2 (by rwa [(hlt i k hk hki).1]))
  have h2 : Tendsto (fun i => ∫ j, s i * φ i (s i + j) ∂m) l (𝓝 (∫ j, L j ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun i => (measurable_of_countable _).aestronglyMeasurable) ?_ hg hL
    filter_upwards [hup] with i hi
    refine Eventually.of_forall fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact hi j
  have h3 := ((h.tendsto_denominator_div.comp hsN).inv₀ h.mass_pos.ne').mul (h2.add h1)
  rw [← one_div] at h3
  refine h3.congr' ?_
  filter_upwards [hself, hup] with i hi hui
  have hn : (0 : ℝ) < (s i : ℕ) := by exact_mod_cast (s i).pos
  have hint : Integrable (fun j => φ i (s i + j)) m := by
    refine (hg.const_mul ((s i : ℕ) : ℝ)⁻¹).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun j => ?_)
    rw [Real.norm_eq_abs, ← div_eq_inv_mul, le_div_iff₀' hn]
    exact hui j
  rw [(h.hasSum_row (s i) hint).tsum_eq, hi, integral_const_mul]
  simp only [Function.comp_apply, inv_div]
  ring

/-! ## A fixed test function -/

private theorem exists_test_bound_below {f : ℝ → ℝ} {f' B : ℝ} (hf : HasDerivAt f f' 1)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ B) :
    ∃ K, ∀ u ∈ Icc (0 : ℝ) 1, |f u - f 1| ≤ K * (1 - u) := by
  obtain ⟨c, hc⟩ := hf.isBigO_sub.bound
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.1 hc
  simp only [Real.dist_eq, Real.norm_eq_abs] at hc
  have hB1 := hB 1 ⟨zero_le_one, le_rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB1
  have ha : 0 ≤ 2 * B / δ := by positivity
  refine ⟨|c| + 2 * B / δ, fun u hu => ?_⟩
  have hu0 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have habs : |u - 1| = 1 - u := by rw [abs_sub_comm, abs_of_nonneg hu0]
  by_cases hd : 1 - u < δ
  · have h1 := hc (y := u) (by rwa [habs])
    rw [habs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hu0)
    linarith [le_abs_self c]
  · have h1 : 1 ≤ (1 - u) / δ := (one_le_div hδ).2 (not_lt.1 hd)
    have h2 := norm_sub_le (f u) (f 1)
    simp only [Real.norm_eq_abs] at h2
    calc |f u - f 1| ≤ 2 * B * 1 := by linarith [hB u hu]
      _ ≤ 2 * B * ((1 - u) / δ) := by gcongr
      _ = 2 * B / δ * (1 - u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) hu0

private theorem exists_test_bound_above {f : ℝ → ℝ} {f' C β : ℝ} (hβ : 1 ≤ β)
    (hf : HasDerivAt f f' 1) (hC : ∀ u, 1 ≤ u → |f u| ≤ C * (1 + u ^ β)) :
    ∃ K, 0 ≤ K ∧ ∀ v, 0 ≤ v → |f (1 + v) - f 1| ≤ K * (v + v ^ β) := by
  obtain ⟨c, hc⟩ := hf.isBigO_sub.bound
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.1 hc
  simp only [Real.dist_eq, Real.norm_eq_abs] at hc
  have hC1 := hC 1 le_rfl
  rw [Real.one_rpow] at hC1
  have hC0 : 0 ≤ C := by linarith [abs_nonneg (f 1)]
  have htri : ∀ u, |f u - f 1| ≤ |f u| + |f 1| := fun u => by
    simpa only [Real.norm_eq_abs] using norm_sub_le (f u) (f 1)
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hr : 0 ≤ (1 / δ + 1) ^ β := by positivity
  set E := C * (1 / δ + 1) ^ β with hE
  have hE0 : 0 ≤ E := by positivity
  have hb : 0 ≤ 3 * C / δ := by positivity
  have hc0 := abs_nonneg c
  refine ⟨|c| + (3 * C / δ + E), by positivity, fun v hv => ?_⟩
  have hw : 0 ≤ v ^ β := by positivity
  have habs : |1 + v - 1| = v := by rw [add_sub_cancel_left, abs_of_nonneg hv]
  by_cases hd : v < δ
  · have h1 := hc (y := 1 + v) (by rwa [habs])
    rw [habs] at h1
    calc |f (1 + v) - f 1| ≤ c * v := h1
      _ ≤ (|c| + (3 * C / δ + E)) * v :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hv
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · have h1 : 1 ≤ v / δ := (one_le_div hδ).2 (not_lt.1 hd)
    have h2 : (1 + v) ^ β ≤ (1 / δ + 1) ^ β * v ^ β := by
      rw [← Real.mul_rpow (by positivity) hv]
      refine Real.rpow_le_rpow (by linarith) ?_ hβ0
      have : (1 / δ + 1) * v = v / δ + v := by ring
      linarith
    calc |f (1 + v) - f 1| ≤ 3 * C * 1 + C * (1 + v) ^ β := by
          linarith [htri (1 + v), hC (1 + v) (by linarith)]
      _ ≤ 3 * C * (v / δ) + C * ((1 / δ + 1) ^ β * v ^ β) := by gcongr
      _ = 3 * C / δ * v + E * v ^ β := by rw [hE]; ring
      _ ≤ (|c| + (3 * C / δ + E)) * v + (|c| + (3 * C / δ + E)) * v ^ β := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hv)
          (mul_le_mul_of_nonneg_right ?_ hw) <;> linarith
      _ = _ := by ring

private theorem add_coe_div (n j : ℕ+) :
    ((n + j : ℕ+) : ℝ) / n = 1 + (j : ℝ) / n := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  push_cast
  field_simp

private theorem mul_test_le {f : ℝ → ℝ} {K β : ℝ} (hβ : 1 ≤ β) (hK : 0 ≤ K)
    (hf : ∀ v, 0 ≤ v → |f (1 + v) - f 1| ≤ K * (v + v ^ β)) (n j : ℕ+) :
    (n : ℝ) * |f (((n + j : ℕ+) : ℝ) / n) - f 1| ≤ K * ((j : ℝ) + (j : ℝ) ^ β) := by
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hn0 : (0 : ℝ) < (n : ℕ) := one_pos.trans_le hn
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rw [add_coe_div]
  have h1 : (n : ℝ) * ((j : ℝ) / n) ^ β ≤ (j : ℝ) ^ β := by
    rw [Real.div_rpow hj hn0.le, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    exact Real.self_le_rpow_of_one_le hn hβ
  calc (n : ℝ) * |f (1 + (j : ℝ) / n) - f 1|
      ≤ n * (K * ((j : ℝ) / n + ((j : ℝ) / n) ^ β)) := by
        gcongr
        exact hf _ (by positivity)
    _ = K * (j + n * ((j : ℝ) / n) ^ β) := by field_simp
    _ ≤ _ := by gcongr

section Test

variable {f : ℝ → ℝ} {f' B C β : ℝ}

/-- The sums in the row limit for a test function of growth `β` converge absolutely. -/
theorem summable_row_of_growth (h : FragmentationCoagulation p Lam m) (hβ : 1 ≤ β)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) (hf : HasDerivAt f f' 1)
    (hC : ∀ u, 1 ≤ u → |f u| ≤ C * (1 + u ^ β)) (n : ℕ+) :
    Summable fun k : ℕ+ => (f ((k : ℝ) / n) - f 1) * (p n k).toReal := by
  obtain ⟨K, hK0, hK⟩ := exists_test_bound_above hβ hf hC
  refine h.summable_row n (φ := fun k => f ((k : ℝ) / n) - f 1) ?_
  refine ((h.integrable_size.add hm).const_mul K).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun j => ?_)
  refine le_trans ?_ (mul_test_le hβ hK0 hK n j)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast n.pos)

private theorem tendsto_test (hcont : ∀ᵐ x ∂Lam, ContinuousAt f (1 - x)) :
    ∀ᵐ x ∂Lam, ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ+ in atTop, ∀ k < n,
      |(k : ℝ) / n - (1 - x)| < δ → |f ((k : ℝ) / n) - f 1 - (f (1 - x) - f 1)| < ε := by
  filter_upwards [hcont] with x hx ε hε
  obtain ⟨δ, hδ, hx⟩ := Metric.continuousAt_iff.1 hx ε hε
  refine ⟨δ, hδ, Eventually.of_forall fun n k _ hk => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact hx hk

private theorem div_mem_Icc {n k : ℕ+} (hk : k < n) : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) (Nat.cast_nonneg _)⟩

/-- The integrand of the limit in the row limits is integrable. No growth condition on `f` is
needed above `1`. -/
theorem integrable_row_limit (h : FragmentationCoagulation p Lam m) (hf : HasDerivAt f f' 1)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ B) (hcont : ∀ᵐ x ∂Lam, ContinuousAt f (1 - x)) :
    Integrable (fun x => (f (1 - x) - f 1) * (x ^ 2)⁻¹) Lam := by
  obtain ⟨K, hK⟩ := exists_test_bound_below hf hB
  refine integrable_coagulation_limit h.ae_mem h.integrable_inv
    (l := (atTop : Filter ℕ)) (s := fun n => n) tendsto_id
    (φ := fun n k => f ((k : ℝ) / n) - f 1) (C := K)
    (Eventually.of_forall fun n k _ hk => hK _ ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hk.le) (Nat.cast_nonneg _)⟩) ?_
  filter_upwards [hcont] with x hx ε hε
  obtain ⟨δ', hδ', hx⟩ := Metric.continuousAt_iff.1 hx ε hε
  refine ⟨δ', hδ', Eventually.of_forall fun n k _ _ hk => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact hx hk

/-- The row limit for a test function which is bounded on `[0, 1]`, of growth `β` above `1`,
differentiable at `1`, and continuous at `1 - x` for `Lam`-almost every `x`. -/
theorem tendsto_row_of_growth (h : FragmentationCoagulation p Lam m) (hβ : 1 ≤ β)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) (hf : HasDerivAt f f' 1)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ B) (hC : ∀ u, 1 ≤ u → |f u| ≤ C * (1 + u ^ β))
    (hcont : ∀ᵐ x ∂Lam, ContinuousAt f (1 - x)) :
    Tendsto (fun n : ℕ+ => (n : ℝ) * ∑' k : ℕ+, (f ((k : ℝ) / n) - f 1) * (p n k).toReal) atTop
      (𝓝 (1 / m.real univ * ((∫ j : ℕ+, (j : ℝ) ∂m) * f' +
        ∫ x, (f (1 - x) - f 1) * (x ^ 2)⁻¹ ∂Lam))) := by
  obtain ⟨K₁, hK₁⟩ := exists_test_bound_below hf hB
  obtain ⟨K, hK0, hK⟩ := exists_test_bound_above hβ hf hC
  have hcoe : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlim := h.tendsto_row (l := atTop) (s := fun n : ℕ+ => n) tendsto_id
    (φ := fun n k => f ((k : ℝ) / n) - f 1) (C := K₁) (L := fun j => (j : ℝ) * f')
    (H := fun x => f (1 - x) - f 1) (g := fun j => K * ((j : ℝ) + (j : ℝ) ^ β))
    (Eventually.of_forall fun n => by
      have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
      rw [div_self hn, sub_self])
    (Eventually.of_forall fun n k hk => hK₁ _ (div_mem_Icc hk))
    (tendsto_test hcont) ((h.integrable_size.add hm).const_mul K)
    (Eventually.of_forall fun n j => mul_test_le hβ hK0 hK n j)
    (Eventually.of_forall fun j => by
      have h1 := hf.hasFDerivAt.lim (j : ℝ) (c := fun n : ℕ+ => (n : ℝ)) (l := atTop)
        (tendsto_norm_atTop_atTop.comp hcoe)
      refine (h1.congr fun n => ?_).trans (by simp)
      rw [add_coe_div, smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul])
  rwa [integral_mul_const] at hlim

/-- The sums in the row limit for a bounded test function converge absolutely. -/
theorem summable_row_of_bounded (h : FragmentationCoagulation p Lam m) (hf : HasDerivAt f f' 1)
    (hB : ∀ u, 0 ≤ u → |f u| ≤ B) (n : ℕ+) :
    Summable fun k : ℕ+ => (f ((k : ℝ) / n) - f 1) * (p n k).toReal := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  refine h.summable_row_of_growth le_rfl (by simpa using h.integrable_size) hf (C := B)
    (fun u hu => ?_) n
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  exact (hB u hu0).trans (le_mul_of_one_le_right hB0 (by rw [Real.rpow_one]; linarith))

/-- The row limit for a test function which is bounded on `[0, ∞)`, differentiable at `1`, and
continuous at `1 - x` for `Lam`-almost every `x`. -/
theorem tendsto_row_of_bounded (h : FragmentationCoagulation p Lam m) (hf : HasDerivAt f f' 1)
    (hB : ∀ u, 0 ≤ u → |f u| ≤ B) (hcont : ∀ᵐ x ∂Lam, ContinuousAt f (1 - x)) :
    Tendsto (fun n : ℕ+ => (n : ℝ) * ∑' k : ℕ+, (f ((k : ℝ) / n) - f 1) * (p n k).toReal) atTop
      (𝓝 (1 / m.real univ * ((∫ j : ℕ+, (j : ℝ) ∂m) * f' +
        ∫ x, (f (1 - x) - f 1) * (x ^ 2)⁻¹ ∂Lam))) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  refine h.tendsto_row_of_growth le_rfl (by simpa using h.integrable_size) hf
    (fun u hu => hB u hu.1) (C := B) (fun u hu => ?_) hcont
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  exact (hB u hu0).trans (le_mul_of_one_le_right hB0 (by rw [Real.rpow_one]; linarith))

end Test

/-! ## Upward moments -/

/-- If `m` has a finite moment of order `β ≥ 0`, so do all the rows. -/
theorem summable_row_rpow (h : FragmentationCoagulation p Lam m) {β : ℝ} (hβ : 0 ≤ β)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) (n : ℕ+) :
    Summable fun k : ℕ+ => (k : ℝ) ^ β * (p n k).toReal := by
  refine h.summable_row n (φ := fun k => (k : ℝ) ^ β) ?_
  refine (hm.const_mul (((n : ℕ) + 1 : ℝ) ^ β)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun j => ?_)
  have hj : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast j.pos
  have hn : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hβ
  push_cast
  nlinarith

/-- The upward tails of the rows: for `b > 1`, the part of the moment of order `β` of `X₁ / n`
carried by `X₁ ≥ b n` is `o(1 / n)`. -/
theorem tendsto_row_upper_tail (h : FragmentationCoagulation p Lam m) {β b : ℝ} (hβ : 1 ≤ β)
    (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ β) m) (hb : 1 < b) :
    Tendsto (fun n : ℕ+ => (n : ℝ) * ∑' k : ℕ+,
      (if b ≤ (k : ℝ) / n then ((k : ℝ) / n) ^ β else 0) * (p n k).toReal) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun u => if b ≤ u then u ^ β else 0
  have hzero : ∀ u < b, f =ᶠ[𝓝 u] fun _ => 0 := fun u hu => by
    filter_upwards [gt_mem_nhds hu] with v hv
    exact ite_eq_right (not_le.2 hv)
  have hf1 : f 1 = 0 := ite_eq_right (not_le.2 hb)
  have hlim := h.tendsto_row_of_growth (f := f) (f' := 0) (B := 0) (C := 1) hβ hm
    ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hzero 1 hb))
    (fun u hu => by simp [f, not_le.2 (hu.2.trans_lt hb)])
    (fun u hu => by
      have hu0 : 0 ≤ u ^ β := Real.rpow_nonneg (zero_le_one.trans hu) β
      simp only [f]
      split_ifs
      · rw [abs_of_nonneg hu0]
        linarith
      · rw [abs_zero]
        linarith)
    (by
      filter_upwards [h.ae_mem] with x hx
      exact continuousAt_const.congr (hzero (1 - x) (by linarith [hx.1])).symm)
  have hint : ∫ x, (f (1 - x) - f 1) * (x ^ 2)⁻¹ ∂Lam = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h.ae_mem] with x hx
    have hx1 : f (1 - x) = 0 := ite_eq_right (not_le.2 (by linarith [hx.1]))
    simp [hx1, hf1]
  rw [hint, mul_zero, add_zero, mul_zero] at hlim
  refine hlim.congr fun n => ?_
  simp only [hf1, sub_zero, f]

end FragmentationCoagulation

end SelfSimilarMarkovChains
