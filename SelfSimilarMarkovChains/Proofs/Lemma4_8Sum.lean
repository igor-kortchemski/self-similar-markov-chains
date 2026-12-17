/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.GridClock
public import SelfSimilarMarkovChains.Proofs.ChainBasic
public import BGW.Probability.ExponentialResidual
public import Mathlib.Probability.Independence.Integration

/-! # The total clock of an absorbed lattice chain

The integral of the relative rate along a lattice path absorbed after `T` jumps is at most the sum
of the first `T` unit exponential clocks, divided by the scale. The Laplace transform of this sum
is at least the one of `T`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Lemma4_8

open GridClock (state jumpTimes Follows)

/-- The integral of the relative rate along an absorbed path is bounded by the sum of the clocks
used before absorption. -/
theorem lintegral_relativeRate_le_sum {c : ℕ → ℝ} {n : ℕ+} {J : ℕ → ℕ+} {E : ℕ → ℝ}
    {l : ℝ≥0 → EReal} (hE : ∀ i, 0 < E i) (hl : Follows c n J E l) (hn : 0 < c n) {T : ℕ}
    (hpos : ∀ i < T, 0 < c (J i)) (hT : c (J T) = 0) :
    ∫⁻ s in Ioi (0 : ℝ), relativeRate c n (l s.toNNReal) ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range T, E i) / c n) := by
  classical
  let S (k : ℕ) : ℝ≥0∞ := jumpTimes c J E k
  have hS0 : S 0 = 0 := Finset.sum_range_zero _
  have hSsucc (k : ℕ) : S (k + 1) = S k + ENNReal.ofReal (E k) / ENNReal.ofReal (c (J k)) :=
    Finset.sum_range_succ ..
  have hStop : S (T + 1) = ⊤ := by
    rw [hSsucc, hT, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (hE T)).ne',
      add_top]
  let A (i : ℕ) : Set ℝ := Ico (S i).toReal ((S i).toReal + E i / c (J i))
  have hpoint : ∀ s ∈ Ioi (0 : ℝ), relativeRate c n (l s.toNNReal) ≤
      ∑ i ∈ Finset.range T, (A i).indicator (fun _ => ENNReal.ofReal (c (J i) / c n)) s := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hex : ∃ k, ENNReal.ofReal s < S (k + 1) := ⟨T, by rw [hStop]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
    have hlt : ENNReal.ofReal s < S (k + 1) := hk ▸ Nat.find_spec hex
    have hkT : k ≤ T := hk ▸ Nat.find_min' hex (by rw [hStop]; exact ENNReal.ofReal_lt_top)
    have hle : S k ≤ ENNReal.ofReal s := by
      cases k with
      | zero => rw [hS0]; exact bot_le
      | succ j => exact le_of_not_gt (Nat.find_min hex (by omega : j < Nat.find hex))
    rw [(hl s.toNNReal).1 k hle hlt, GridClock.relativeRate_state]
    rcases hkT.eq_or_lt with rfl | hkT
    · rw [hT, zero_div, ENNReal.ofReal_zero]
      exact bot_le
    · have hmem : s ∈ A k := by
        refine ⟨ENNReal.toReal_le_of_le_ofReal hs0 hle, ?_⟩
        have hfin : S k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        have hq : 0 ≤ E k / c (J k) := (div_pos (hE k) (hpos k hkT)).le
        rw [hSsucc, ← ENNReal.ofReal_div_of_pos (hpos k hkT), ← ENNReal.ofReal_toReal hfin,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hq,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0] at hlt
        exact hlt
      calc
        ENNReal.ofReal (c (J k) / c n) =
            (A k).indicator (fun _ => ENNReal.ofReal (c (J k) / c n)) s :=
          (indicator_of_mem hmem (fun _ : ℝ => ENNReal.ofReal (c (J k) / c n))).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun i => (A i).indicator (fun _ => ENNReal.ofReal (c (J i) / c n)) s)
          (fun i _ => bot_le) (Finset.mem_range.mpr hkT)
  calc
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∑ i ∈ Finset.range T,
        (A i).indicator (fun _ => ENNReal.ofReal (c (J i) / c n)) s :=
      setLIntegral_mono' measurableSet_Ioi hpoint
    _ ≤ ∫⁻ s, ∑ i ∈ Finset.range T,
        (A i).indicator (fun _ => ENNReal.ofReal (c (J i) / c n)) s :=
      setLIntegral_le_lintegral _ _
    _ = ∑ i ∈ Finset.range T, ENNReal.ofReal (E i / c n) := by
      rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator measurableSet_Ico]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := hpos i (Finset.mem_range.mp hi)
      rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, add_sub_cancel_left,
        ← ENNReal.ofReal_mul (div_pos hi' hn).le]
      congr 1
      field_simp
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (div_pos (hE i) hn).le, Finset.sum_div]

/-- A finite return time is at least one, the chain is low at this time, and it is high at all
earlier positive times. -/
theorem returnTime_toNat_spec {Ω : Type*} {X : ℕ → Ω → ℕ+} {K : ℕ+} {ω : Ω}
    (h : returnTime X K ω ≠ ⊤) :
    1 ≤ (returnTime X K ω).toNat ∧ X (returnTime X K ω).toNat ω ≤ K ∧
      ∀ i, 1 ≤ i → i < (returnTime X K ω).toNat → K < X i ω := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ X k ω ≤ K := by
    by_contra! hno
    exact h ((ChainBasic.returnTime_eq_top_iff X K ω).mpr fun k hk => hno k hk)
  have heq : returnTime X K ω = (Nat.find hex : ℕ∞) :=
    le_antisymm (iInf₂_le (Nat.find hex) (Nat.find_spec hex))
      (le_iInf₂ fun k hk => Nat.cast_le.mpr (Nat.find_min' hex hk))
  rw [heq, ENat.toNat_natCast]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi hlt => ?_⟩
  exact lt_of_not_ge fun hle => Nat.find_min hex hlt ⟨hi, hle⟩

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℕ → Ω → ℝ}

private theorem lintegral_exp_neg_clock {X : Ω → ℝ} (hX : Measurable X)
    (hlaw : μ.map X = expMeasure 1) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (-x)) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(x * X ω))) ∂μ := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(x * s))) := by fun_prop
  have hx1 : 0 < 1 + x := by linarith
  have hval : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(x * X ω))) ∂μ = ENNReal.ofReal (1 / (1 + x)) := by
    have : IsProbabilityMeasure (expMeasure (1 + x)) := isProbabilityMeasure_expMeasure hx1
    rw [← lintegral_map hm hX, hlaw, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      BGW.Probability.exponential_weighted_law one_pos hx1, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
  rw [hval]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx1 (by linarith [Real.add_one_le_exp x])

private theorem lintegral_exp_neg_sum (hE : ∀ k, Measurable (E k))
    (hlaw : ∀ k, μ.map (E k) = expMeasure 1) (hind : iIndepFun E μ) {x : ℝ} (hx : 0 ≤ x)
    (m : ℕ) :
    ENNReal.ofReal (Real.exp (-(x * m))) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(x * ∑ i ∈ Finset.range m, E i ω))) ∂μ := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-(x * s))) := by fun_prop
  have hprod (ω : Ω) : ENNReal.ofReal (Real.exp (-(x * ∑ i ∈ Finset.range m, E i ω))) =
      ∏ i ∈ Finset.range m, ENNReal.ofReal (Real.exp (-(x * E i ω))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_neg_distrib, Finset.mul_sum]
  have hleft : ENNReal.ofReal (Real.exp (-(x * m))) =
      ∏ _i ∈ Finset.range m, ENNReal.ofReal (Real.exp (-x)) := by
    rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 2
    ring
  simp only [hprod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range m)
    (fun i ω => ENNReal.ofReal (Real.exp (-(x * E i ω))))
    (hind.comp (fun _ s => ENNReal.ofReal (Real.exp (-(x * s)))) fun _ => hm)
    fun i => hm.comp (hE i), hleft]
  exact Finset.prod_le_prod fun i _ => lintegral_exp_neg_clock (hE i) (hlaw i) hx

/-- The Laplace transform of a sum of unit exponential variables, up to an independent random
index, is at least the Laplace transform of this index. -/
theorem integral_exp_neg_index_le [IsProbabilityMeasure μ] (hE : ∀ k, Measurable (E k))
    (hlaw : ∀ k, μ.map (E k) = expMeasure 1) (hind : iIndepFun E μ) {T : Ω → ℕ}
    (hT : Measurable T) (hTE : IndepFun T (fun ω k => E k ω) μ) {y : ℝ} (hy : 0 < y) :
    ∫ ω, Real.exp (-((T ω : ℝ) / y)) ∂μ ≤
      ∫ ω, Real.exp (-((∑ i ∈ Finset.range (T ω), E i ω) / y)) ∂μ := by
  have hx : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
  have hEm : Measurable fun ω k => E k ω := Measurable.of_eval hE
  let F (z : ℕ × (ℕ → ℝ)) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-(y⁻¹ * ∑ i ∈ Finset.range z.1, z.2 i)))
  have hF : Measurable F := measurable_from_prod_countable_right fun m => by
    change Measurable fun e : ℕ → ℝ =>
      ENNReal.ofReal (Real.exp (-(y⁻¹ * ∑ i ∈ Finset.range m, e i)))
    fun_prop
  have hpair : Measurable fun ω => (T ω, fun k => E k ω) := hT.prodMk hEm
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-((T ω : ℝ) / y))) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-((∑ i ∈ Finset.range (T ω), E i ω) / y))) ∂μ := by
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hEm.aemeasurable).mp hTE
    calc
      _ = ∫⁻ m, ENNReal.ofReal (Real.exp (-(y⁻¹ * (m : ℕ)))) ∂μ.map T := by
        rw [lintegral_map (measurable_of_countable _) hT]
        simp only [div_eq_inv_mul]
      _ ≤ ∫⁻ m, ∫⁻ e, F (m, e) ∂(μ.map fun ω k => E k ω) ∂μ.map T := by
        refine lintegral_mono fun m => ?_
        rw [lintegral_map (f := fun e => F (m, e)) (hF.comp measurable_prodMk_left) hEm]
        exact lintegral_exp_neg_sum hE hlaw hind hx m
      _ = ∫⁻ ω, F (T ω, fun k => E k ω) ∂μ := by
        rw [← lintegral_prod _ hF.aemeasurable, ← hmap, lintegral_map hF hpair]
      _ = _ := by simp only [F, div_eq_inv_mul]
  have hTy : Measurable fun ω => Real.exp (-((T ω : ℝ) / y)) :=
    (measurable_of_countable fun m : ℕ => Real.exp (-((m : ℝ) / y))).comp hT
  have hSy : Measurable fun ω => Real.exp (-((∑ i ∈ Finset.range (T ω), E i ω) / y)) := by
    have hG : Measurable fun z : ℕ × (ℕ → ℝ) =>
        Real.exp (-((∑ i ∈ Finset.range z.1, z.2 i) / y)) :=
      measurable_from_prod_countable_right fun m => by
        change Measurable fun e : ℕ → ℝ => Real.exp (-((∑ i ∈ Finset.range m, e i) / y))
        fun_prop
    exact hG.comp hpair
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
      hTy.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
      hSy.aestronglyMeasurable]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) hlint
  have hposE := BGW.Probability.ae_forall_pos_of_exponential μ E (fun _ => 1) hE hlaw
  calc
    _ ≤ ∫⁻ _, 1 ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hposE] with ω hω
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
      exact div_nonneg (Finset.sum_nonneg fun i _ => (hω i).le) hy.le
    _ = 1 := by simp

end Laplace

end SelfSimilarMarkovChains.Lemma4_8
