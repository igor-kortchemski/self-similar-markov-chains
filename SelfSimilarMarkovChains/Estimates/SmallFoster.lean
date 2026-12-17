/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Bridges.Moments
public import BGW.Probability.TimeChange.ChainFosterDriftAuxSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Equivalent monotone scales and small-exponent Foster drift -/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal
open BGW.Analysis.RegularVariation
open BGW.Probability.TimeChange hiding UpwardTailBound
open BGW.Probability.TimeChange.FosterEstimates

namespace SelfSimilarMarkovChains

private theorem smallFoster_log_derivatives (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ 2 ℓ) (α p r : ℝ) :
    let f := fun t : ℝ => α * t + p * ℓ (t / r)
    deriv f = (fun t => α + (p / r) * deriv ℓ (t / r)) ∧
      deriv (deriv f) = fun t => (p / r / r) * deriv (deriv ℓ) (t / r) := by
  dsimp only
  have hℓ₁ := hℓ.differentiable (by norm_num)
  have hℓ₂ := ((contDiff_succ_iff_deriv (n := 1)).mp hℓ).2.2.differentiable (by norm_num)
  have h₁ : deriv (fun t : ℝ => α * t + p * ℓ (t / r)) =
      fun t => α + (p / r) * deriv ℓ (t / r) := by
    funext t
    have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) t :=
      (hasDerivAt_id t).div_const r
    have ht := ((hℓ₁ (t / r)).hasDerivAt.comp t hdiv).const_mul p
    have hd := ((hasDerivAt_id t).const_mul α).add ht
    change HasDerivAt (fun y : ℝ => α * y + p * ℓ (y / r))
      (α * 1 + p * (deriv ℓ (t / r) * (1 / r))) t at hd
    rw [hd.deriv]
    ring
  refine ⟨h₁, ?_⟩
  rw [h₁]
  funext t
  have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) t :=
    (hasDerivAt_id t).div_const r
  have ht := ((hℓ₂ (t / r)).hasDerivAt.comp t hdiv).const_mul (p / r)
  have hd := ht.const_add α
  change HasDerivAt (fun y : ℝ => α + (p / r) * deriv ℓ (y / r))
    ((p / r) * (deriv (deriv ℓ) (t / r) * (1 / r))) t at hd
  rw [hd.deriv]
  ring

private theorem smallFoster_regularlyVarying {a v : ℕ → ℝ} {γ : ℝ}
    (ha : IsScale γ a) (hv : ∀ n, 0 < v n)
    (heq : Tendsto (fun n => v n / a n) atTop (𝓝 1)) : RegularlyVaryingSeq γ v := by
  intro r hr
  have hm := tendsto_nat_floor_mul_atTop r hr
  have h := ((heq.comp hm).mul (ha.regularlyVaryingSeq r hr)).div heq one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn₁ hn₂
  change (v ⌊r * n⌋₊ / a ⌊r * n⌋₊ * (a ⌊r * n⌋₊ / a n)) / (v n / a n) = _
  field_simp [(ha.pos _ hn₁).ne', (ha.pos _ hn₂).ne', (hv n).ne']

private theorem smallFoster_supporting_scale {a : ℕ → ℝ} {γ r b : ℝ}
    (ha : IsScale γ a) (hb : 0 < b) (hbr : b < r) :
    ∃ v : ℕ → ℝ, (∀ n, 0 < v n) ∧ EquivalentMonotoneScale a v ∧
      RegularlyVaryingSeq γ v ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, 0 ≤ s ∧
        (b / r) / 2 * v n ^ (b / γ) ≤ s * (n : ℝ) ^ r ∧
        ∀ k : ℕ, v k ^ (b / γ) - v n ^ (b / γ) ≤
          s * ((k : ℝ) ^ r - (n : ℝ) ^ r) := by
  let q := b / γ
  let α := b / r
  have hr := hb.trans hbr
  have hq : 0 < q := div_pos hb ha.index_pos
  have hα : 0 < α := div_pos hb hr
  have hα' : α < 1 := (div_lt_one hr).mpr hbr
  obtain ⟨ℓ, hℓ, hequiv, hℓ₁, hℓ₂⟩ :=
    exists_smooth_log_equivalent ha.regularlyVaryingSeq ha.pos
  let h (t : ℝ) := α * t + q * ℓ (t / r)
  have hh : ContDiff ℝ 2 h := by
    unfold h
    exact (contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (hℓ.comp (contDiff_id.div_const r)))
  obtain ⟨hh₁, hh₂⟩ := smallFoster_log_derivatives ℓ hℓ α q r
  have hdiv : Tendsto (fun t : ℝ => t / r) atTop atTop := tendsto_id.atTop_div_const hr
  have h₁ : Tendsto (deriv h) atTop (𝓝 α) := by
    change deriv h = _ at hh₁
    rw [hh₁]
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds (x := α)).add ((hℓ₁.comp hdiv).const_mul (q / r))
  have h₂ : Tendsto (deriv (deriv h)) atTop (𝓝 0) := by
    change deriv (deriv h) = _ at hh₂
    rw [hh₂]
    simpa only [Function.comp_def, mul_zero] using (hℓ₂.comp hdiv).const_mul (q / r / r)
  obtain ⟨F, hF, hmono, hFeq, ht⟩ := exists_patched_log_scale h hh hα hα' h₁ h₂
  let S (n : ℕ) : ℝ := (n : ℝ) ^ r
  have hS (n : ℕ) : 0 ≤ S n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hSt : Tendsto S atTop atTop := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  let v (n : ℕ) := F (S n) ^ q⁻¹
  have hv (n : ℕ) : 0 < v n := Real.rpow_pos_of_pos (hF _ (hS _)) _
  have hvmono : Monotone v := by
    intro n m hnm
    apply Real.rpow_le_rpow (hF _ (hS _)).le _ (inv_nonneg.mpr hq.le)
    exact hmono (hS n) (hS m)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hnm) hr.le)
  have hV (n : ℕ) : v n ^ q = F (S n) := by
    dsimp [v]
    rw [← Real.rpow_mul (hF _ (hS _)).le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have hvEq : Tendsto (fun n => v n / a n) atTop (𝓝 1) := by
    apply hequiv.congr'
    filter_upwards [hSt.eventually hFeq, eventually_ge_atTop 1] with n hf hn
    congr 1
    dsimp [v]
    rw [hf, ← Real.exp_mul, show Real.log (S n) = r * Real.log n from
      Real.log_rpow (by exact_mod_cast hn : (0 : ℝ) < n) r]
    have hcancel : r * Real.log n / r = Real.log n := by field_simp
    unfold h
    rw [hcancel]
    congr 1
    dsimp [q, α]
    field_simp [ha.index_pos.ne', hr.ne', hb.ne']
  refine ⟨v, hv, ⟨fun n => (hv n).le, fun n _ => hv n, hvmono, hvEq⟩,
    smallFoster_regularlyVarying ha hv hvEq, ?_⟩
  filter_upwards [hSt.eventually ht] with n hn
  obtain ⟨s, hs, hslo, htan⟩ := hn
  refine ⟨s, hs, ?_, fun k => ?_⟩
  · rw [hV]
    exact hslo
  · rw [hV, hV]
    exact htan (S k) (hS k)

private theorem smallFoster_row (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {a v : ℕ → ℝ} {n : ℕ} {r q α s c : ℝ}
    (hv : ∀ k, 0 < v k) (ha₀ : 0 < a n) (hhalf : 1 / 2 < v n / a n)
    (hc : 0 < c) (hα : 0 < α) (hs : 0 ≤ s)
    (hslo : α / 2 * v n ^ q ≤ s * (n : ℝ) ^ r)
    (htan : ∀ k : ℕ, v k ^ q - v n ^ q ≤ s * ((k : ℝ) ^ r - (n : ℝ) ^ r))
    (hint : Integrable (fun k : ℕ => (k : ℝ) ^ r) (P n))
    (hd : (∫ k, (k : ℝ) ^ r ∂P n) - (n : ℝ) ^ r ≤ -c * (n : ℝ) ^ r / a n) :
    Integrable (fun k => v k ^ q) (P n) ∧
      (∫ k, v k ^ q ∂P n) - v n ^ q ≤ -(c * α / 4) * v n ^ (q - 1) := by
  let S (k : ℕ) := (k : ℝ) ^ r
  let g (k : ℕ) := v n ^ q + s * (S k - S n)
  have hsub : Integrable (fun k => S k - S n) (P n) :=
    hint.sub (integrable_const (S n))
  have hg : Integrable g (P n) := (integrable_const _).add (hsub.const_mul s)
  have hpt (k : ℕ) : v k ^ q ≤ g k := by
    dsimp [g]
    exact (sub_le_iff_le_add.mp (htan k)).trans_eq (add_comm _ _)
  have hi : Integrable (fun k => v k ^ q) (P n) := hg.mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv k).le _)]
      exact hpt k)
  have hI := integral_mono hi hg hpt
  change (∫ k, v k ^ q ∂P n) ≤
    ∫ k, (fun _ : ℕ => v n ^ q) k + (fun j => s * (S j - S n)) k ∂P n at hI
  rw [integral_add (integrable_const (v n ^ q)) (hsub.const_mul s), integral_const_mul] at hI
  change (∫ k, v k ^ q ∂P n) ≤
    (∫ _k, v n ^ q ∂P n) + s * (∫ k, S k - (fun _ : ℕ => S n) k ∂P n) at hI
  rw [integral_sub hint (integrable_const (S n))] at hI
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hI
  have hgain := mul_le_mul_of_nonneg_left hd hs
  have hvsub : v n ^ q = v n ^ (q - 1) * v n := by
    rw [Real.rpow_sub_one (hv n).ne', div_mul_cancel₀ _ (hv n).ne']
  have hbound : α / 4 * v n ^ (q - 1) ≤ s * S n / a n := by
    rw [hvsub] at hslo
    have haV := (lt_div_iff₀ ha₀).mp hhalf
    apply (le_div_iff₀ ha₀).mpr
    have hl := mul_le_mul_of_nonneg_left haV.le
      (mul_nonneg (half_pos hα).le (Real.rpow_pos_of_pos (hv n) (q - 1)).le)
    nlinarith only [hl, hslo]
  refine ⟨hi, ?_⟩
  have hbnd := mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr hc.le)
  rw [show s * (-c * S n / a n) = -c * (s * S n / a n) by ring] at hgain
  linarith only [hI, hgain, hbnd]

/-- Every positive-index scale has a monotone regularly varying equivalent. -/
theorem exists_equivalent_monotone_scale
    {a : ℕ → ℝ} {γ : ℝ} (ha : IsScale γ a) :
    ∃ v : ℕ → ℝ, EquivalentMonotoneScale a v ∧ RegularlyVaryingSeq γ v := by
  obtain ⟨v, _, hveq, hvrv, _⟩ :=
    smallFoster_supporting_scale ha (b := 1) (r := 2) (by norm_num) (by norm_num)
  exact ⟨v, hveq, hvrv⟩

/-- A strict power drift gives a Foster drift with exponent in `(0, 1)`
on a monotone equivalent scale. -/
theorem exists_small_foster_scale
    {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ}
    {γ r c : ℝ} {N : ℕ}
    (ha : IsScale γ a) (hr : 0 < r) (hc : 0 < c)
    (hm : ∀ n : ℕ+, N < (n : ℕ) → HasMoment p n r)
    (hd : ∀ n : ℕ+, N < (n : ℕ) → powerDrift p a n r ≤ -c) :
    ∃ v : ℕ → ℝ, EquivalentMonotoneScale a v ∧ RegularlyVaryingSeq γ v ∧
      ∃ M : ℕ, N ≤ M ∧ ∃ q : ℝ, 0 < q ∧ q < 1 ∧ FosterDrift (chainKernel p) v M q := by
  let b := min r γ / 2
  have hmin : 0 < min r γ := lt_min hr ha.index_pos
  have hb : 0 < b := half_pos hmin
  have hbr : b < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hbγ : b < γ := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hα : 0 < b / r := div_pos hb hr
  obtain ⟨v, hv, hveq, hvrv, hsupport⟩ := smallFoster_supporting_scale ha hb hbr
  have hhalf := hveq.2.2.2.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hsupport.and hhalf)
  let M := max N L
  have hrow (n : ℕ) (hn : M < n) :
      Integrable (fun k => v k ^ (b / γ)) (chainKernel p n) ∧
        (∫ k, v k ^ (b / γ) ∂chainKernel p n) - v n ^ (b / γ) ≤
          -(c * (b / r) / 4) * v n ^ (b / γ - 1) := by
    have hnN := (le_max_left N L).trans_lt hn
    have hn₀ : 0 < n := (Nat.zero_le N).trans_lt hnN
    let i : ℕ+ := ⟨n, hn₀⟩
    have hmoment := hm i hnN
    have hint := hasMoment_iff_integrable.mp hmoment
    have ha₀ := ha.pos n hn₀
    have hnr : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast hn₀) _
    have h := hd i hnN
    rw [powerDrift_eq_row hmoment] at h
    change a n * ((∫ k, (k : ℝ) ^ r ∂chainKernel p n) / (n : ℝ) ^ r - 1) ≤ -c at h
    have hdiv : (∫ k, (k : ℝ) ^ r ∂chainKernel p n) / (n : ℝ) ^ r - 1 ≤ -c / a n :=
      (le_div_iff₀ ha₀).mpr (by rwa [mul_comm])
    have hdr := mul_le_mul_of_nonneg_right hdiv hnr.le
    rw [sub_mul, div_mul_cancel₀ _ hnr.ne', one_mul, div_mul_eq_mul_div] at hdr
    obtain ⟨⟨s, hs, hslo, htan⟩, hratio⟩ := hL n ((le_max_right N L).trans hn.le)
    exact smallFoster_row (chainKernel p) hv ha₀ hratio hc hα hs hslo htan hint hdr
  exact ⟨v, hveq, hvrv, M, le_max_left _ _, b / γ, div_pos hb ha.index_pos,
    (div_lt_one ha.index_pos).mpr hbγ, c * (b / r) / 4, by positivity,
    fun n hn => (hrow n hn).1, fun n hn => (hrow n hn).2⟩

end SelfSimilarMarkovChains
