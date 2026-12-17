/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.Applications.CoagulationRows
public import SelfSimilarMarkovChains.Applications.PowerEmbedding
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Row estimates for the power-embedded fragmentation-coagulation chain

For `d > 1`, the embedded chain jumps from `N` to `powerDestination d N k`, with `k` drawn from
the row of the original chain at `powerIndex d N`. We compare the ratio `powerDestination / N`
with the `d`-th power of `k / powerIndex d N`, and deduce the limit of bounded ratio tests on the
embedded rows (`tendsto_embedded_rows`), finite moments of the embedded rows
(`hasMoment_embedded`), the vanishing of the upper tail (`tendsto_embedded_upper_tail`,
`upwardTailBound_embedded`), and assumption A3 (`a3`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.EmbeddedCharacteristics

variable {p : ℕ+ → PMF ℕ+} {Lam : Measure ℝ} {m : Measure ℕ+} {d : ℝ}

private noncomputable def destRatio (d : ℝ) (N k : ℕ+) : ℝ :=
  (powerDestination d N k : ℝ) / N

private noncomputable def srcRatio (d : ℝ) (N k : ℕ+) : ℝ :=
  (k : ℝ) / powerIndex d N

private lemma tendsto_pnat_real : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private lemma tendsto_index (hd : 1 < d) : Tendsto (powerIndex d) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  have ht := (tendsto_rpow_atTop (show 0 < 1 / d by positivity)).comp tendsto_pnat_real
  have he := ht.eventually_ge_atTop (j : ℝ)
  filter_upwards [he] with N hN
  exact_mod_cast hN.trans (rpow_inv_le_powerIndex hd N)

private lemma powerScale_apply_pnat (N : ℕ+) : powerScale d N = (powerIndex d N : ℝ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero N.ne_zero
  have he : N = Nat.succPNat k := Subtype.ext hk
  rw [he]
  rfl

private lemma tendsto_index_div (hd : 1 < d) :
    Tendsto (fun N : ℕ+ => (powerIndex d N : ℝ) / N) atTop (𝓝 0) := by
  have hθ : 0 < 1 - 1 / d := sub_pos.mpr ((div_lt_one (by linarith)).mpr hd)
  have hc : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (-(1 - 1 / d))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_pnat_real
  have he : Tendsto (fun N : ℕ+ => ((N : ℝ) ^ (1 / d) + 1) / N) atTop (𝓝 0) := by
    have hh := hc.add (tendsto_inv_atTop_zero.comp tendsto_pnat_real)
    simp only [add_zero, Function.comp_apply] at hh
    refine hh.congr (fun N => ?_)
    have hN : (0 : ℝ) < N := by positivity
    rw [add_div, one_div]
    have he := Real.rpow_sub hN (1 / d) 1
    rw [Real.rpow_one, show 1 / d - 1 = -(1 - 1 / d) by ring] at he
    rw [show (N : ℝ) ^ (-(1 - d⁻¹)) = (N : ℝ) ^ d⁻¹ / N by
      simpa only [one_div] using he, one_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (powerIndex_lt_rpow_inv_add_one hd N).le (by positivity))

private lemma ratio_rounding (hd : 1 < d) (N k : ℕ+) :
    |destRatio d N k - srcRatio d N k ^ d| ≤ (2 + srcRatio d N k ^ d) / N := by
  have h₁ := powerDestination_div_bounds hd N k
  have h₂ := powerEmbed_div_sub_rpow_bound hd N k
  have h₃ : (N : ℝ) ≤ powerEmbed d (powerIndex d N) := by
    exact_mod_cast le_powerEmbed_powerIndex hd N
  let A : ℝ := (powerEmbed d k : ℝ) / powerEmbed d (powerIndex d N)
  have he : destRatio d N k - srcRatio d N k ^ d =
      (destRatio d N k - A) + (A - srcRatio d N k ^ d) := by ring
  rw [he]
  calc
    |destRatio d N k - A + (A - srcRatio d N k ^ d)| ≤
        |destRatio d N k - A| + |A - srcRatio d N k ^ d| := abs_add_le _ _
    _ ≤ 1 / (N : ℝ) + 1 / powerEmbed d (powerIndex d N) * (1 + srcRatio d N k ^ d) :=
      add_le_add (by simpa only [abs_of_nonneg h₁.1, destRatio, A] using h₁.2) h₂
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) h₃)
        (show 0 ≤ 1 + srcRatio d N k ^ d by unfold srcRatio; positivity)
      linarith only [hh, show 1 / (N : ℝ) + 1 / N * (1 + srcRatio d N k ^ d) =
        (2 + srcRatio d N k ^ d) / N by ring]

private lemma exists_abs_sub_bound {f : ℝ → ℝ} {a B : ℝ}
    (hf : HasDerivAt f a 1) (hB : ∀ x ∈ Ioc (0 : ℝ) 2, |f x - f 1| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc (0 : ℝ) 2, |f x - f 1| ≤ C * |x - 1| := by
  obtain ⟨c, hc⟩ := hf.isBigO_sub.bound
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨|c| + |B| / δ, by positivity, fun x hx => ?_⟩
  have hC : c ≤ |c| + |B| / δ := by linarith [le_abs_self c, div_nonneg (abs_nonneg B) hδ.le]
  by_cases hh : |x - 1| < δ
  · have H := hc (y := x) (by rwa [Real.dist_eq])
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  · calc
      |f x - f 1| ≤ |B| := (hB x hx).trans (le_abs_self B)
      _ = |B| / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ |B| / δ * |x - 1| := mul_le_mul_of_nonneg_left (le_of_not_gt hh) (by positivity)
      _ ≤ (|c| + |B| / δ) * |x - 1| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)

private lemma hasDerivAt_rpow_one (d : ℝ) : HasDerivAt (fun z : ℝ => z ^ d) d 1 := by
  simpa using Real.hasDerivAt_rpow_const (x := 1) (p := d) (Or.inl one_ne_zero)

private lemma srcRatio_add (N l : ℕ+) :
    srcRatio d N (powerIndex d N + l) = 1 + (l : ℝ) / powerIndex d N := by
  have hj : (powerIndex d N : ℝ) ≠ 0 := by positivity
  unfold srcRatio
  push_cast
  field_simp

private lemma tendsto_srcRatio_add (hd : 1 < d) (l : ℕ+) :
    Tendsto (fun N => srcRatio d N (powerIndex d N + l)) atTop (𝓝 1) := by
  have hh := tendsto_inv_atTop_zero.comp (tendsto_pnat_real.comp (tendsto_index hd))
  simpa only [srcRatio_add, div_eq_mul_inv, mul_zero, add_zero, Function.comp_apply] using
    (hh.const_mul (l : ℝ)).const_add 1

private lemma tendsto_mul_sub_one {a : ℝ} {f : ℝ → ℝ} {r : ℕ+ → ℝ}
    (hf : HasDerivAt f a 1) (hr : Tendsto r atTop (𝓝 1))
    (hrne : ∀ᶠ N in atTop, r N ≠ 1)
    {c : ℝ} (hc : Tendsto (fun N => (powerIndex d N : ℝ) * (r N - 1)) atTop (𝓝 c)) :
    Tendsto (fun N => (powerIndex d N : ℝ) * (f (r N) - f 1)) atTop (𝓝 (c * a)) := by
  have hr' : Tendsto r atTop (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, hrne⟩
  refine (hc.mul (hf.tendsto_slope.comp hr')).congr' ?_
  filter_upwards [hrne] with N hN
  rw [Function.comp_apply, slope_def_field, mul_div_assoc', mul_assoc]
  field_simp [sub_ne_zero.mpr hN]

private lemma tendsto_destRatio_mul_sub (hd : 1 < d) (l : ℕ+) :
    Tendsto (fun N => (powerIndex d N : ℝ) * (destRatio d N (powerIndex d N + l) - 1))
      atTop (𝓝 ((l : ℝ) * d)) := by
  have hs := tendsto_srcRatio_add hd l
  have hne : ∀ᶠ N in atTop, srcRatio d N (powerIndex d N + l) ≠ 1 := by
    filter_upwards with N
    rw [srcRatio_add]
    exact ne_of_gt (lt_add_of_pos_right _ (by positivity))
  have ht := tendsto_mul_sub_one (d := d) (hasDerivAt_rpow_one d) hs hne
    (c := (l : ℝ)) (by
      convert tendsto_const_nhds using 1
      funext N
      rw [srcRatio_add, add_sub_cancel_left]
      field_simp)
  have ht' : Tendsto
      (fun N => (powerIndex d N : ℝ) * (srcRatio d N (powerIndex d N + l) ^ d - 1))
      atTop (𝓝 ((l : ℝ) * d)) := by simpa only [Real.one_rpow] using ht
  have hz : Tendsto (fun N => (powerIndex d N : ℝ) *
      (destRatio d N (powerIndex d N + l) - srcRatio d N (powerIndex d N + l) ^ d))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hp : ContinuousAt (fun z : ℝ => z ^ d) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    have hu := (tendsto_index_div hd).mul ((hp.tendsto.comp hs).const_add 2)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using hu)
    filter_upwards with N
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (powerIndex d N : ℝ))]
    have h := mul_le_mul_of_nonneg_left (ratio_rounding hd N (powerIndex d N + l))
      (show 0 ≤ (powerIndex d N : ℝ) by positivity)
    convert h using 1
    ring
  refine (by simpa only [zero_add] using hz.add ht' : Tendsto _ _ _).congr (fun N => ?_)
  ring

private lemma tendsto_destRatio_add (hd : 1 < d) (l : ℕ+) :
    Tendsto (fun N => destRatio d N (powerIndex d N + l)) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_pnat_real.comp (tendsto_index hd))).mul
    (tendsto_destRatio_mul_sub hd l)
  refine (by simpa only [zero_mul, add_zero] using h.const_add 1 : Tendsto _ _ _).congr
    (fun N => ?_)
  have hj : (powerIndex d N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp
  ring

private lemma tendsto_dest_test {a : ℝ} {f : ℝ → ℝ} (hd : 1 < d) (hf : HasDerivAt f a 1)
    (hzero : f 1 = 0) (l : ℕ+) :
    Tendsto (fun N => (powerIndex d N : ℝ) * f (destRatio d N (powerIndex d N + l))) atTop
      (𝓝 (((l : ℝ) * d) * a)) := by
  have hp : (0 : ℝ) < (l : ℝ) * d := by positivity
  have hne : ∀ᶠ N in atTop, destRatio d N (powerIndex d N + l) ≠ 1 := by
    filter_upwards [(tendsto_destRatio_mul_sub hd l).eventually (lt_mem_nhds hp)] with N hN he
    simp [he] at hN
  simpa only [hzero, sub_zero] using tendsto_mul_sub_one hf (tendsto_destRatio_add hd l) hne
    (tendsto_destRatio_mul_sub hd l)


private lemma srcRatio_pos (N k : ℕ+) : 0 < srcRatio d N k := by unfold srcRatio; positivity

private lemma destRatio_pos (N k : ℕ+) : 0 < destRatio d N k := by unfold destRatio; positivity

private lemma dest_test_bound {a B : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f a 1) (hzero : f 1 = 0)
    (hB : ∀ x > 0, |f x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, |f x| ≤ C * |x - 1| := by
  obtain ⟨C, hC, hc⟩ := exists_abs_sub_bound hf (B := B) (fun x hx => by
    simpa [hzero] using hB x hx.1)
  refine ⟨C + |B|, by positivity, fun x hx => ?_⟩
  by_cases hh : x ≤ 2
  · have H := hc x ⟨hx, hh⟩
    rw [hzero, sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _))
  · have hx' : 1 ≤ |x - 1| := by rw [abs_of_pos (by linarith)]; linarith
    calc
      |f x| ≤ |B| := (hB x hx).trans (le_abs_self B)
      _ ≤ |B| * |x - 1| := le_mul_of_one_le_right (abs_nonneg _) hx'
      _ ≤ (C + |B|) * |x - 1| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (abs_nonneg _)

private lemma rpow_test_bound (hd : 1 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioc (0 : ℝ) 2, |x ^ d - 1| ≤ C * |x - 1| := by
  obtain ⟨C, hC, hh⟩ := exists_abs_sub_bound (hasDerivAt_rpow_one d) (B := 2 ^ d + 1)
    (fun x hx => by
      rw [Real.one_rpow]
      have h := Real.rpow_le_rpow hx.1.le hx.2 (by linarith : 0 ≤ d)
      have h₂ : 0 ≤ (2 : ℝ) ^ d := by positivity
      exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg hx.1.le d], by linarith⟩)
  simpa only [Real.one_rpow] using (show ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ Ioc (0 : ℝ) 2, |x ^ d - 1 ^ d| ≤ C * |x - 1| from ⟨C, hC, hh⟩)

private lemma eventually_index_le (hd : 1 < d) :
    ∀ᶠ N in (atTop : Filter ℕ+), (powerIndex d N : ℝ) ≤ N := by
  filter_upwards [(tendsto_index_div hd).eventually (gt_mem_nhds zero_lt_one)] with N hN
  exact (div_le_one (by positivity)).mp hN.le

private lemma row_down_bound {f : ℝ → ℝ} {C K : ℝ} (hd : 1 < d)
    (hC : 0 ≤ C) (hf : ∀ x > 0, |f x| ≤ C * |x - 1|)
    (hK : ∀ x ∈ Ioc (0 : ℝ) 2, |x ^ d - 1| ≤ K * |x - 1|) :
    ∀ᶠ N in (atTop : Filter ℕ+), ∀ k < powerIndex d N,
      |f (destRatio d N k)| ≤ C * (3 + K) * (1 - (k : ℝ) / powerIndex d N) := by
  filter_upwards [eventually_index_le hd] with N hN k hk
  let j := powerIndex d N
  let z := srcRatio d N k
  have hz0 : 0 < z := srcRatio_pos N k
  have hz1 : z ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)
  have hzpow := Real.rpow_le_one hz0.le hz1 (by linarith : 0 ≤ d)
  have hgap : 1 / (j : ℝ) ≤ 1 - z := by
    have hj : (0 : ℝ) < j := by positivity
    have hgap' : (k : ℝ) + 1 ≤ j := by
      exact_mod_cast (show (k : ℕ) + 1 ≤ j from hk)
    dsimp [z, srcRatio, j] at *
    rw [one_sub_div hj.ne', div_le_div_iff_of_pos_right hj]
    linarith
  have hr : |destRatio d N k - z ^ d| ≤ 3 * (1 - z) := by
    calc
      _ ≤ (2 + z ^ d) / N := ratio_rounding hd N k
      _ ≤ 3 / N := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 3 * (1 / (N : ℝ)) := by ring
      _ ≤ 3 * (1 - z) := by gcongr; exact (one_div_le_one_div_of_le (by positivity) hN).trans hgap
  have hs := hK z ⟨hz0, hz1.trans (by norm_num)⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hz1), neg_sub] at hs
  have he : |destRatio d N k - 1| ≤ (3 + K) * (1 - z) := by
    calc
      _ ≤ |destRatio d N k - z ^ d| + |z ^ d - 1| := by
        simpa using abs_sub_le (destRatio d N k) (z ^ d) (1 : ℝ)
      _ ≤ _ := by linarith
  exact (hf _ (destRatio_pos N k)).trans (by
    simpa only [mul_assoc, z, srcRatio] using mul_le_mul_of_nonneg_left he hC)

private lemma row_up_bound {f : ℝ → ℝ} {B C K : ℝ} (hd : 1 < d)
    (hB : ∀ x > 0, |f x| ≤ B)
    (hC : 0 ≤ C) (hf : ∀ x > 0, |f x| ≤ C * |x - 1|)
    (hK0 : 0 ≤ K) (hK : ∀ x ∈ Ioc (0 : ℝ) 2, |x ^ d - 1| ≤ K * |x - 1|) :
    ∀ᶠ N in (atTop : Filter ℕ+), ∀ l : ℕ+,
      (powerIndex d N : ℝ) * |f (destRatio d N (powerIndex d N + l))| ≤
        (|B| + C * (2 + 2 ^ d + K)) * l := by
  filter_upwards [eventually_index_le hd] with N hN l
  let j := powerIndex d N
  let z := srcRatio d N (j + l)
  have hj : (0 : ℝ) < j := by positivity
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast l.pos
  have hz : z = 1 + (l : ℝ) / j := srcRatio_add N l
  have hz1 : 1 ≤ z := by rw [hz]; exact le_add_of_nonneg_right (by positivity)
  have hp : (0 : ℝ) ≤ 2 + 2 ^ d + K := by positivity
  by_cases H : l ≤ j
  · have hz2 : z ≤ 2 := by
      have hh := (div_le_one hj).mpr (show (l : ℝ) ≤ j by exact_mod_cast H)
      linarith
    have hr : |destRatio d N (j + l) - z ^ d| ≤ (2 + 2 ^ d) * ((l : ℝ) / j) := by
      calc
        _ ≤ (2 + z ^ d) / N := ratio_rounding hd N _
        _ ≤ (2 + 2 ^ d) / N := by gcongr
        _ ≤ (2 + 2 ^ d) / j := div_le_div_of_nonneg_left (by positivity) hj hN
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) hj.le
    have hs := hK z ⟨zero_lt_one.trans_le hz1, hz2⟩
    have hdiff : z - 1 = (l : ℝ) / j := by rw [hz, add_sub_cancel_left]
    rw [abs_of_nonneg (sub_nonneg.mpr hz1), hdiff] at hs
    have he : |destRatio d N (j + l) - 1| ≤ (2 + 2 ^ d + K) * ((l : ℝ) / j) := by
      calc
        _ ≤ |destRatio d N (j + l) - z ^ d| + |z ^ d - 1| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    calc
      _ ≤ (j : ℝ) * (C * ((2 + 2 ^ d + K) * ((l : ℝ) / j))) :=
        mul_le_mul_of_nonneg_left
          ((hf _ (destRatio_pos N _)).trans (mul_le_mul_of_nonneg_left he hC)) hj.le
      _ = C * (2 + 2 ^ d + K) * (l : ℝ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
  · have hjl : (j : ℝ) ≤ l := by exact_mod_cast (le_of_not_ge H)
    calc
      _ ≤ (j : ℝ) * |B| := mul_le_mul_of_nonneg_left
        ((hB _ (destRatio_pos N _)).trans (le_abs_self _)) hj.le
      _ ≤ (l : ℝ) * |B| := mul_le_mul_of_nonneg_right hjl (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm (l : ℝ)]; gcongr; exact le_add_of_nonneg_right (mul_nonneg hC hp)

/-- A bounded ratio test on the embedded rows has the stated fragmentation and coagulation limit. -/
theorem tendsto_embedded_rows (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    {f : ℝ → ℝ} {a B : ℝ} (hf : HasDerivAt f a 1) (hzero : f 1 = 0)
    (hB : ∀ x > 0, |f x| ≤ B)
    (hcont : ∀ᵐ x ∂Lam, ContinuousAt f ((1 - x) ^ d)) :
    Tendsto (fun N : ℕ+ => powerScale d N * ∑' k : ℕ+,
      f ((powerDestination d N k : ℝ) / N) * (p (powerIndex d N) k).toReal) atTop
      (𝓝 ((d * (∫ j : ℕ+, (j : ℝ) ∂m) * a +
        ∫ x, f ((1 - x) ^ d) * (x ^ 2)⁻¹ ∂Lam) / m.real univ)) := by
  obtain ⟨C, hC, hc⟩ := dest_test_bound hf hzero hB
  obtain ⟨K, hK, hk⟩ := rpow_test_bound hd
  let U := |B| + C * (2 + 2 ^ d + K)
  have hl := h.tendsto_row (tendsto_index hd)
    (φ := fun N k => f (destRatio d N k)) (H := fun x => f ((1 - x) ^ d))
    (L := fun l => ((l : ℝ) * d) * a) (g := fun l => U * l)
    (Eventually.of_forall fun N => by
      have hN : (N : ℝ) ≠ 0 := by positivity
      simp only [destRatio, powerDestination_index hd, div_self hN, hzero])
    (row_down_bound hd hC hc hk) ?_ (h.integrable_size.const_mul U)
    (row_up_bound hd hB hC hc hK hk) (Eventually.of_forall (tendsto_dest_test hd hf hzero))
  · simp_rw [powerScale_apply_pnat]
    simp only [destRatio] at hl
    have hL : (∫ l : ℕ+, ((l : ℝ) * d) * a ∂m) =
        d * (∫ l : ℕ+, (l : ℝ) ∂m) * a := by
      rw [integral_mul_const, integral_mul_const, mul_comm d]
    rw [hL] at hl
    simpa only [one_div, div_eq_inv_mul, mul_one] using hl
  · filter_upwards [h.ae_mem, hcont] with x hx hfx ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hfx ε hε
    have hc' : ContinuousAt (fun z : ℝ => z ^ d) (1 - x) :=
      continuousAt_id.rpow_const (Or.inl (sub_ne_zero.mpr hx.2.ne'))
    obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.mp hc' (δ / 2) (by positivity)
    have hN0 : Tendsto (fun N : ℕ+ => (3 : ℝ) / N) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp tendsto_pnat_real).const_mul 3
    refine ⟨η, hη, ?_⟩
    filter_upwards [hN0.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))] with N hN k hkj hηk
    have hz : srcRatio d N k ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hkj.le)
    have hzd := Real.rpow_le_one (srcRatio_pos N k).le hz (by linarith : 0 ≤ d)
    have he := ratio_rounding hd N k
    have h1 : |destRatio d N k - srcRatio d N k ^ d| < δ / 2 := by
      apply lt_of_le_of_lt (he.trans _) hN
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 := hηf (x := srcRatio d N k) (by simpa only [Real.dist_eq, srcRatio] using hηk)
    apply hδf
    rw [Real.dist_eq] at h2 ⊢
    exact (abs_sub_le (destRatio d N k) (srcRatio d N k ^ d) ((1 - x) ^ d)).trans_lt (by linarith)

private lemma ratio_upper (hd : 1 < d) (N k : ℕ+) :
    destRatio d N k ≤ 2 + 2 * srcRatio d N k ^ d := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast N.pos
  have hp : 0 ≤ srcRatio d N k ^ d := Real.rpow_nonneg (srcRatio_pos N k).le _
  have hr := le_abs_self (destRatio d N k - srcRatio d N k ^ d)
  have he := ratio_rounding hd N k
  have hh : (2 + srcRatio d N k ^ d) / N ≤ 2 + srcRatio d N k ^ d :=
    div_le_self (by linarith) hn
  linarith

private lemma dest_pow_le (hd : 1 < d) {v : ℝ} (hv : 0 ≤ v) (N k : ℕ+) :
    (powerDestination d N k : ℝ) ^ (v / d) ≤ (4 * (N : ℝ)) ^ (v / d) * (k : ℝ) ^ v := by
  have hj : (1 : ℝ) ≤ powerIndex d N := by exact_mod_cast (powerIndex d N).pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  have hd0 : 0 < d := by linarith
  have hpow : srcRatio d N k ^ d ≤ (k : ℝ) ^ d :=
    Real.rpow_le_rpow (srcRatio_pos N k).le (div_le_self (by positivity) hj) hd0.le
  have hh := ratio_upper hd N k
  have hkpow : 1 ≤ (k : ℝ) ^ d := Real.one_le_rpow hk hd0.le
  have hR : destRatio d N k ≤ 4 * (k : ℝ) ^ d := by linarith
  have hD : (powerDestination d N k : ℝ) ≤ 4 * (N : ℝ) * (k : ℝ) ^ d := by
    have := (div_le_iff₀ (show (0 : ℝ) < N by positivity)).mp hR
    linarith only [this, show 4 * (k : ℝ) ^ d * N = 4 * (N : ℝ) * (k : ℝ) ^ d by ring]
  refine (Real.rpow_le_rpow (by positivity) hD (div_nonneg hv hd0.le)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
  field_simp

/-- Finite fragmentation moments give finite moments of the corresponding embedded rows. -/
theorem hasMoment_embedded (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    {v : ℝ} (hv : 1 ≤ v) (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ v) m) (N : ℕ+) :
    HasMoment (embeddedPMF d p) N (v / d) := by
  let j := powerIndex d N
  let A := (4 * (N : ℝ)) ^ (v / d)
  have hs := (h.summable_row_rpow (zero_le_one.trans hv) hm j).mul_left A
  have he : (∑' k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ (v / d)) * embeddedPMF d p N k) =
      ∫⁻ k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ (v / d)) ∂(embeddedPMF d p N).toMeasure := by
    rw [lintegral_countable']
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [HasMoment, he, embeddedPMF, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun k => ?_)) hs.tsum_ofReal_lt_top
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [← mul_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, A]
  exact mul_le_mul_of_nonneg_right (dest_pow_le hd (zero_le_one.trans hv) N k) ENNReal.toReal_nonneg

private lemma eventually_large_dest (hd : 1 < d) :
    ∃ b : ℝ, 1 < b ∧ ∀ᶠ N in (atTop : Filter ℕ+), ∀ k : ℕ+,
      Real.exp 1 ≤ destRatio d N k → b ≤ srcRatio d N k := by
  let b := Real.exp (1 / (2 * d))
  have hd0 : 0 < d := by linarith
  have hb : 1 < b := Real.one_lt_exp_iff.mpr (by positivity)
  have hbpow : b ^ d = Real.exp (1 / 2) := by
    dsimp [b]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    field_simp
  have hlim : Tendsto (fun N : ℕ+ => b ^ d + (2 + b ^ d) / N) atTop (𝓝 (b ^ d)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp tendsto_pnat_real).const_mul (2 + b ^ d)).const_add (b ^ d)
  have hbexp : b ^ d < Real.exp 1 := by rw [hbpow, Real.exp_lt_exp]; norm_num
  refine ⟨b, hb, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hbexp)] with N hN k hk
  by_contra! hkb
  have hp := Real.rpow_le_rpow (srcRatio_pos N k).le hkb.le hd0.le
  have he := ratio_rounding hd N k
  have H := (le_abs_self (destRatio d N k - srcRatio d N k ^ d)).trans he
  have H' : (2 + srcRatio d N k ^ d) / N ≤ (2 + b ^ d) / N := by gcongr
  linarith

private lemma lintegral_embedded_upper (N : ℕ+) (w : ℝ) :
    (∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (w * y)) ∂jumpLaw (embeddedPMF d p) N) =
      ∑' k : ℕ+, ENNReal.ofReal (if Real.exp 1 ≤ destRatio d N k then destRatio d N k ^ w else 0)
        * p (powerIndex d N) k := by
  let g : ℝ → ℝ≥0∞ := (Ici 1).indicator (fun y => ENNReal.ofReal (Real.exp (w * y)))
  have hg : Measurable g := ((Real.measurable_exp.comp (measurable_const.mul
    measurable_id)).ennreal_ofReal).indicator measurableSet_Ici
  rw [← lintegral_indicator measurableSet_Ici, jumpLaw, embeddedPMF,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    lintegral_map hg (measurable_of_countable _),
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  congr 1
  funext k
  have he : Real.log (powerDestination d N k : ℝ) - Real.log (N : ℝ) =
      Real.log (destRatio d N k) := (Real.log_div (by positivity) (by positivity)).symm
  have hh : 1 ≤ Real.log (destRatio d N k) ↔ Real.exp 1 ≤ destRatio d N k := by
    rw [← Real.exp_le_exp, Real.exp_log (destRatio_pos N k)]
  rw [he]
  unfold g
  have hm : Real.log (destRatio d N k) ∈ Ici (1 : ℝ) ↔ Real.exp 1 ≤ destRatio d N k := hh
  by_cases hk : Real.exp 1 ≤ destRatio d N k
  · rw [ite_eq_left hk, indicator_of_mem (hm.mpr hk), Real.rpow_def_of_pos (destRatio_pos N k),
      mul_comm w]
  · rw [ite_eq_right hk, indicator_of_notMem (hm.not.mpr hk), ENNReal.ofReal_zero]

/-- At the transported exponent the normalized upper tail tends to zero. -/
theorem tendsto_embedded_upper_tail (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    {v : ℝ} (hv : 1 ≤ v) (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ v) m) :
    Tendsto (fun N : ℕ+ => ENNReal.ofReal (powerScale d N) *
      ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp ((v / d) * y)) ∂jumpLaw (embeddedPMF d p) N)
      atTop (𝓝 0) := by
  obtain ⟨b, hb, he⟩ := eventually_large_dest hd
  let w := v / d
  let A := (4 : ℝ) ^ w
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hd0 : 0 < d := by linarith
  have hw : 0 ≤ w := div_nonneg hv0 hd0.le
  let T (N k : ℕ+) : ℝ := if b ≤ srcRatio d N k then srcRatio d N k ^ v else 0
  have hT (N k : ℕ+) : 0 ≤ T N k := by
    unfold T
    split_ifs
    · exact Real.rpow_nonneg (srcRatio_pos N k).le _
    · exact le_rfl
  have hs (N : ℕ+) : Summable (fun k : ℕ+ => A * T N k * (p (powerIndex d N) k).toReal) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity [hT N k]) ?_
      ((h.summable_row_rpow hv0 hm (powerIndex d N)).mul_left A)
    intro k
    rw [← mul_assoc]
    have hj : (1 : ℝ) ≤ powerIndex d N := by exact_mod_cast (powerIndex d N).pos
    have hh : T N k ≤ (k : ℝ) ^ v := by
      unfold T
      split_ifs
      · exact Real.rpow_le_rpow (srcRatio_pos N k).le (div_le_self (by positivity) hj) hv0
      · positivity
    gcongr
  have hlim := ((h.tendsto_row_upper_tail hv hm hb).comp (tendsto_index hd)).const_mul A
  have hlim' := ENNReal.tendsto_ofReal hlim
  simp only [mul_zero, ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [he] with N hN
  rw [lintegral_embedded_upper N w, powerScale_apply_pnat]
  have hrew : A * ((powerIndex d N : ℝ) *
      ∑' k : ℕ+, T N k * (p (powerIndex d N) k).toReal) =
      (powerIndex d N : ℝ) * ∑' k : ℕ+, A * T N k * (p (powerIndex d N) k).toReal := by
    rw [mul_left_comm A, ← tsum_mul_left]
    simp only [mul_assoc]
  change _ ≤ ENNReal.ofReal (A * ((powerIndex d N : ℝ) *
    ∑' k : ℕ+, T N k * (p (powerIndex d N) k).toReal))
  rw [hrew, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity [hT N k]) (hs N)]
  apply mul_le_mul_right
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [ENNReal.ofReal_mul (by positivity [hT N k]), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  split_ifs with hk
  · have hb' := hN k hk
    have hz : 1 ≤ srcRatio d N k := hb.le.trans hb'
    have hpow : 1 ≤ srcRatio d N k ^ d := Real.one_le_rpow hz hd0.le
    have hle : destRatio d N k ≤ 4 * srcRatio d N k ^ d := by
      linarith [ratio_upper hd N k]
    refine (Real.rpow_le_rpow (destRatio_pos N k).le hle hw).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (srcRatio_pos N k).le]
    have hh : d * w = v := by dsimp [w]; field_simp
    rw [hh]
    simp [A, T, hb']
  · exact mul_nonneg (by positivity) (hT N k)

/-- The upper-tail hypothesis holds at every transported finite fragmentation exponent. -/
theorem upwardTailBound_embedded (h : FragmentationCoagulation p Lam m) (hd : 1 < d)
    {v : ℝ} (hv : 1 ≤ v) (hm : Integrable (fun j : ℕ+ => (j : ℝ) ^ v) m) :
    UpwardTailBound (embeddedPMF d p) (powerScale d) (v / d) := by
  unfold UpwardTailBound
  rw [(tendsto_embedded_upper_tail h hd hv hm).limsup_eq]
  exact ENNReal.zero_lt_top

/-- The embedded chain satisfies A3 from the finite first fragmentation moment. -/
theorem a3 (h : FragmentationCoagulation p Lam m) (hd : 1 < d) :
    A3 (embeddedPMF d p) (powerScale d) :=
  ⟨1 / d, by positivity, upwardTailBound_embedded h hd le_rfl (by simpa using h.integrable_size)⟩

end SelfSimilarMarkovChains.EmbeddedCharacteristics
