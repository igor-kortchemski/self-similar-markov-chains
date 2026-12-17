/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements

/-! # Helpers for the proof of Lemma 4.7 -/

open Filter Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

private noncomputable def extendedPath (f : ℝ≥0 → ℝ) (ℓ : ℝ) (x : ℝ≥0∞) : ℝ :=
  if x = ⊤ then ℓ else f x.toNNReal

private theorem tendsto_toNNReal_nhdsWithin_left (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    Tendsto ENNReal.toNNReal (𝓝[<] x) (𝓝[<] x.toNNReal) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(ENNReal.tendsto_toNNReal hx).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_top_iff_ne_top.mpr hx))] with y hy hyt
  exact ENNReal.toNNReal_strict_mono (b := x) hx hy

private theorem tendsto_toNNReal_nhdsWithin_right (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    Tendsto ENNReal.toNNReal (𝓝[>] x) (𝓝[>] x.toNNReal) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(ENNReal.tendsto_toNNReal hx).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_top_iff_ne_top.mpr hx))] with y hy hyt
  exact ENNReal.toNNReal_strict_mono (b := y) (lt_top_iff_ne_top.mp hyt) hy

private theorem tendsto_toNNReal_nhdsLT_top :
    Tendsto ENNReal.toNNReal (𝓝[<] (⊤ : ℝ≥0∞)) atTop := by
  apply ENNReal.tendsto_coe_nhds_top.mp
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ENNReal.coe_toNNReal hx.ne_top).symm

private theorem isCadlag_extendedPath {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {ℓ : ℝ}
    (hlim : Tendsto f atTop (𝓝 ℓ)) : IsCadlag (extendedPath f ℓ) := by
  classical
  constructor
  · intro x
    by_cases hx : x = ⊤
    · subst x
      simp [ContinuousWithinAt]
    · have hright := Filter.Tendsto.comp (hf.isRightContinuous x.toNNReal)
        (tendsto_toNNReal_nhdsWithin_right x hx)
      have heq : extendedPath f ℓ =ᶠ[𝓝[>] x] fun y => f y.toNNReal := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_top_iff_ne_top.mpr hx))] with y hy hyt
        simp [extendedPath, (show y < ⊤ from hyt).ne]
      change Tendsto (extendedPath f ℓ) (𝓝[>] x) (𝓝 (extendedPath f ℓ x))
      simpa [extendedPath, hx] using hright.congr' heq.symm
  · intro x
    by_cases hx : x = ⊤
    · subst x
      refine ⟨ℓ, ?_⟩
      have htop := hlim.comp tendsto_toNNReal_nhdsLT_top
      have heq : extendedPath f ℓ =ᶠ[𝓝[<] (⊤ : ℝ≥0∞)] fun y => f y.toNNReal := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [extendedPath, (show y < ⊤ from hy).ne]
      exact htop.congr' heq.symm
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT x.toNNReal
      refine ⟨l, ?_⟩
      have hleft := hl.comp (tendsto_toNNReal_nhdsWithin_left x hx)
      have heq : extendedPath f ℓ =ᶠ[𝓝[<] x] fun y => f y.toNNReal := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_top_iff_ne_top.mpr hx))] with y hy hyt
        simp [extendedPath, (show y < ⊤ from hyt).ne]
      exact hleft.congr' heq.symm

private theorem isCadlag_comp_monotone {F : ℝ≥0∞ → ℝ} (hF : IsCadlag F)
    {q : ℝ≥0 → ℝ≥0∞} (hq : Monotone q)
    (hqr : ∀ t, ContinuousWithinAt q (Ici t) t) : IsCadlag (fun t => F (q t)) := by
  constructor
  · intro t
    by_cases hflat : ∃ r, t < r ∧ q r = q t
    · obtain ⟨r, htr, hr⟩ := hflat
      have heq : (fun u => F (q u)) =ᶠ[𝓝[>] t] fun _ => F (q t) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htr)] with u htu hur
        have h₁ : q u ≤ q r := hq hur.le
        have h₂ : q t ≤ q u := hq htu.le
        rw [hr] at h₁
        rw [le_antisymm h₁ h₂]
      exact tendsto_const_nhds.congr' heq.symm
    · apply (hF.isRightContinuous (q t)).comp
        ((hqr t).mono Ioi_subset_Ici_self)
      intro u hu
      have hle : q t ≤ q u := hq hu.le
      exact hle.lt_of_ne fun heq => hflat ⟨u, hu, heq.symm⟩
  · intro t
    let u : ℝ≥0∞ := sSup (q '' Iio t)
    have hu : Tendsto q (𝓝[<] t) (𝓝 u) := hq.tendsto_nhdsLT t
    have hqu : ∀ v < t, q v ≤ u := by
      intro v hvt
      exact le_csSup ⟨⊤, fun _ _ => le_top⟩ ⟨v, hvt, rfl⟩
    by_cases hflat : ∃ v < t, q v = u
    · obtain ⟨v, hvt, hv⟩ := hflat
      refine ⟨F u, ?_⟩
      have heq : (fun w => F (q w)) =ᶠ[𝓝[<] t] fun _ => F u := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvt)] with w hwt hvw
        have h₁ : q v ≤ q w := hq hvw.le
        have h₂ : q w ≤ u := hqu w hwt
        rw [hv] at h₁
        rw [le_antisymm h₂ h₁]
      exact tendsto_const_nhds.congr' heq.symm
    · obtain ⟨l, hl⟩ := hF.tendsto_nhdsLT u
      refine ⟨l, hl.comp ?_⟩
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hu, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hvt
      exact (hqu v hvt).lt_of_ne fun heq => hflat ⟨v, hvt, heq⟩

private theorem uniform_bound_of_limit {ε ℓ : ℝ} {f : ℝ≥0 → ℝ} {s : ℝ≥0 → ℝ≥0∞}
    {T : ℝ≥0} (hε : 0 < ε) (hbound : ∀ t, T ≤ t → |f t - ℓ| < ε) (t : ℝ≥0) :
    |(if s t = ⊤ then ℓ else f (s t).toNNReal) - f (min (s t) T).toNNReal| ≤ 2 * ε := by
  have hT : |f T - ℓ| < ε := hbound T le_rfl
  by_cases htop : s t = ⊤
  · simp only [htop, min_top_left, ENNReal.toNNReal_coe, ite_true]
    calc
      |ℓ - f T| = |f T - ℓ| := abs_sub_comm _ _
      _ ≤ ε := hT.le
      _ ≤ 2 * ε := by linarith
  · by_cases hlt : (s t).toNNReal < T
    · have hmin' : min (s t) (T : ℝ≥0∞) = s t := by
        apply min_eq_left
        rw [← ENNReal.coe_toNNReal htop]
        exact_mod_cast hlt.le
      simp [htop, hmin', hε.le]
    · have hTs : T ≤ (s t).toNNReal := le_of_not_gt hlt
      have hs : |f (s t).toNNReal - ℓ| < ε := hbound _ hTs
      have hmin' : min (s t) (T : ℝ≥0∞) = (T : ℝ≥0∞) := by
        apply min_eq_right
        rw [← ENNReal.coe_toNNReal htop]
        exact_mod_cast hTs
      simp only [htop, hmin', ENNReal.toNNReal_coe, ite_false]
      calc
        |f (s t).toNNReal - f T| =
            |(f (s t).toNNReal - ℓ) - (f T - ℓ)| := by
              congr 1
              ring
        _ ≤ |f (s t).toNNReal - ℓ| + |f T - ℓ| := abs_sub _ _
        _ ≤ 2 * ε := by linarith

private theorem uniform_bound_of_limit_zero_of_nonneg {ε : ℝ} {f : ℝ≥0 → ℝ}
    {s : ℝ≥0 → ℝ≥0∞} {T : ℝ≥0} (hε : 0 < ε)
    (hbound : ∀ t, T ≤ t → |f t| < ε) (hf : ∀ t, 0 ≤ f t) (t : ℝ≥0) :
    |(if s t = ⊤ then 0 else f (s t).toNNReal) - f (min (s t) T).toNNReal| ≤ ε := by
  have hT : |f T| < ε := hbound T le_rfl
  by_cases htop : s t = ⊤
  · simp only [htop, min_top_left, ENNReal.toNNReal_coe, ite_true, zero_sub, abs_neg]
    exact hT.le
  · by_cases hlt : (s t).toNNReal < T
    · have hmin' : min (s t) (T : ℝ≥0∞) = s t := by
        apply min_eq_left
        rw [← ENNReal.coe_toNNReal htop]
        exact_mod_cast hlt.le
      simp [htop, hmin', hε.le]
    · have hTs : T ≤ (s t).toNNReal := le_of_not_gt hlt
      have hs : |f (s t).toNNReal| < ε := hbound _ hTs
      have hmin' : min (s t) (T : ℝ≥0∞) = (T : ℝ≥0∞) := by
        apply min_eq_right
        rw [← ENNReal.coe_toNNReal htop]
        exact_mod_cast hTs
      simp only [htop, hmin', ENNReal.toNNReal_coe, ite_false]
      rw [abs_of_nonneg (hf _)] at hs
      rw [abs_of_nonneg (hf T)] at hT
      exact abs_le.mpr
        ⟨by have hnonneg := hf (s t).toNNReal; linarith,
          by have hnonneg := hf T; linarith⟩

/-- The uniform time-change bound of Lemma 4.7 for a path with an arbitrary finite limit. -/
public theorem lemma4_7_limit_proof (ε ℓ : ℝ) (f : ℝ≥0 → ℝ) (s : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0) :
    0 < ε → IsCadlag f → Tendsto f atTop (𝓝 ℓ) → Monotone s →
    (∀ t, ContinuousWithinAt s (Ici t) t) → (∀ t, T ≤ t → |f t - ℓ| < ε) →
      let g : ℝ≥0 → ℝ := fun t => if s t = ⊤ then ℓ else f (s t).toNNReal
      let h : ℝ≥0 → ℝ := fun t => f (min (s t) T).toNNReal
      IsCadlag g ∧ IsCadlag h ∧ (∀ t, |g t - h t| ≤ 2 * ε) := by
  classical
  intro hε hf hlim hs hsr hbound
  dsimp only
  have hF : IsCadlag (extendedPath f ℓ) := isCadlag_extendedPath hf hlim
  have hg : IsCadlag (fun t => extendedPath f ℓ (s t)) :=
    isCadlag_comp_monotone hF hs hsr
  have hmin : Monotone (fun t => min (s t) (T : ℝ≥0∞)) := by
    intro a b hab
    exact min_le_min (hs hab) le_rfl
  have hminr : ∀ t, ContinuousWithinAt (fun u => min (s u) (T : ℝ≥0∞)) (Ici t) t := by
    intro t
    exact (hsr t).inf continuousWithinAt_const
  have hh : IsCadlag (fun t => extendedPath f ℓ (min (s t) (T : ℝ≥0∞))) :=
    isCadlag_comp_monotone hF hmin hminr
  have hg' : (fun t => extendedPath f ℓ (s t)) =
      fun t => if s t = ⊤ then ℓ else f (s t).toNNReal := by
    funext t
    simp [extendedPath]
  have hh' : (fun t => extendedPath f ℓ (min (s t) (T : ℝ≥0∞))) =
      fun t => f (min (s t) T).toNNReal := by
    funext t
    have ht : min (s t) (T : ℝ≥0∞) ≠ ⊤ := by
      exact ((min_le_right _ _).trans_lt (lt_top_iff_ne_top.mpr ENNReal.coe_ne_top)).ne
    simp [extendedPath, ht]
  rw [hg'] at hg
  rw [hh'] at hh
  exact ⟨hg, hh, fun t => uniform_bound_of_limit hε hbound t⟩

/-- Proof of Lemma 4.7. -/
public theorem lemma4_7_proof : Lemma4_7 := by
  intro ε f s T hε hf hlim hs hsr hbound
  dsimp only
  have hlim' : Tendsto f atTop (𝓝 (0 : ℝ)) := by simpa using hlim
  have hbound' : ∀ t, T ≤ t → |f t - (0 : ℝ)| < ε := by simpa using hbound
  obtain ⟨hg, hh, hbound2⟩ :=
    lemma4_7_limit_proof ε 0 f s T hε hf hlim' hs hsr hbound'
  exact ⟨hg, hh, hbound2, fun hnonneg => uniform_bound_of_limit_zero_of_nonneg hε hbound hnonneg⟩

end SelfSimilarMarkovChains
