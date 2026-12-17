/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import BGW.StableTrees.SupremumPotentialUniqueness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Identification of path laws from conditional Laplace identities

Two probability laws on continuous paths coincide if they have the same initial law and the same
one-step coordinate laws on past events (`besselPathLaw_eq_of_restricted_coordinate`). Finite
measures on the nonnegative half-line of equal mass are equal when they have the same Laplace
transforms against a bounded weight that is positive on the positive half-line
(`besselMeasure_eq_of_weighted_laplace`). Together these show that weighted conditional Laplace
identities with a common kernel identify the law of a solution of the stopped Bessel martingale
problem (`SolvesBesselMartingaleProblem.eq_of_weighted_laplace`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

private abbrev Paths := C(ℝ≥0, ℝ)
private abbrev coord (t : ℝ≥0) (w : Paths) : ℝ := w t
private abbrev history := pathFiltration coord measurable_coordinate

/-- An earlier coordinate is measurable for the history of the path up to a later time. -/
theorem measurable_coord_history {s t : ℝ≥0} (hst : s ≤ t) :
    @Measurable C(ℝ≥0, ℝ) ℝ
      (pathFiltration (fun u (w : C(ℝ≥0, ℝ)) => w u) measurable_coordinate t) _
      (fun w : C(ℝ≥0, ℝ) => w s) := by
  apply measurable_iff_comap_le.mpr
  change _ ≤ ⨆ j ≤ t, MeasurableSpace.comap (coord j) inferInstance
  exact le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (coord j)
    (inferInstance : MeasurableSpace ℝ)) s hst

/-- Laws on continuous paths agree if they give the same one-step coordinate measures
on past events with equal restricted laws at the earlier time. -/
theorem besselPathLaw_eq_of_restricted_coordinate {P Q : Measure C(ℝ≥0, ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h₀ : P.map (fun w => w 0) = Q.map (fun w => w 0))
    (h : ∀ (u t : ℝ≥0), u ≤ t → ∀ (A : Set C(ℝ≥0, ℝ)),
      MeasurableSet[pathFiltration (fun s (w : C(ℝ≥0, ℝ)) => w s) measurable_coordinate u] A →
      (P.restrict A).map (fun w => w u) = (Q.restrict A).map (fun w => w u) →
      (P.restrict A).map (fun w => w t) = (Q.restrict A).map (fun w => w t)) :
    P = Q := by
  classical
  let cylinder (J : Finset ℝ≥0) (B : ℝ≥0 → Set ℝ) : Set Paths :=
    ⋂ j ∈ J, coord j ⁻¹' B j
  have insertCylinder (j : ℝ≥0) (J : Finset ℝ≥0) (B : ℝ≥0 → Set ℝ) :
      cylinder (insert j J) B = cylinder J B ∩ coord j ⁻¹' B j := by
    ext w
    simp [cylinder, and_comm]
  let S : Set (Set Paths) :=
    {A | ∃ J : Finset ℝ≥0, ∃ B : ℝ≥0 → Set ℝ, (∀ j, MeasurableSet (B j)) ∧
      A = cylinder J B}
  apply ext_of_generate_finite S
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply le_antisymm
    · refine iSup_le fun j => ?_
      rw [MeasurableSpace.comap_eq_generateFrom]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨B, hB, rfl⟩
      exact ⟨{j}, fun _ => B, fun _ => hB, by simp [cylinder]⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨J, B, hB, rfl⟩
      exact MeasurableSet.biInter J.countable_toSet fun j _ =>
        le_iSup (fun t => MeasurableSpace.comap (coord t) inferInstance) j _
          (comap_measurable (coord j) (hB j))
  · rintro _ ⟨J, B, hB, rfl⟩ _ ⟨K, D, hD, rfl⟩ _
    refine ⟨J ∪ K, fun j => (if j ∈ J then B j else univ) ∩
      (if j ∈ K then D j else univ), fun j => ?_, ?_⟩
    · dsimp only
      split_ifs <;> first | exact (hB j).inter (hD j) | simp [hB, hD]
    · ext w
      simp only [cylinder, mem_inter_iff, mem_iInter, mem_preimage, Finset.mem_union]
      constructor
      · rintro ⟨h₁, h₂⟩ j _
        exact ⟨by split_ifs with hj <;> simp [*, mem_univ],
          by split_ifs with hj <;> simp [*, mem_univ]⟩
      · intro hh
        constructor
        · intro j hj
          simpa [hj] using (hh j (Or.inl hj)).1
        · intro j hj
          simpa [hj] using (hh j (Or.inr hj)).2
  · suffices ∀ J B, (∀ j, MeasurableSet (B j)) → P (cylinder J B) = Q (cylinder J B) by
      rintro _ ⟨J, B, hB, rfl⟩
      exact this J B hB
    intro J
    induction J using Finset.induction_on_max with
    | empty => intro B _; simp [cylinder]
    | insert j J hJ ih =>
      intro B hB
      let u := J.sup id
      have htu (t : ℝ≥0) (ht : t ∈ J) : t ≤ u := Finset.le_sup (f := id) ht
      have huj : u ≤ j := Finset.sup_le fun t ht => (hJ t ht).le
      have hA : MeasurableSet[history u] (cylinder J B) :=
        MeasurableSet.biInter J.countable_toSet fun t ht =>
          (measurable_coord_history (htu t ht)) (hB t)
      have hm (t : ℝ≥0) (D : Set ℝ) (hD : MeasurableSet D) (η : Measure Paths) :
          (η.restrict (cylinder J B)).map (coord t) D =
            η (cylinder J B ∩ coord t ⁻¹' D) := by
        rw [Measure.map_apply (measurable_coordinate t) hD,
          Measure.restrict_apply ((measurable_coordinate t) hD), inter_comm]
      have hprev : (P.restrict (cylinder J B)).map (coord u) =
          (Q.restrict (cylinder J B)).map (coord u) := by
        by_cases hJ₀ : J.Nonempty
        · have hu : u ∈ J := by
            obtain ⟨m, hmJ, hm⟩ := Finset.exists_max_image J id hJ₀
            have he : u = m := le_antisymm (Finset.sup_le hm) (htu m hmJ)
            exact he ▸ hmJ
          ext D hD
          rw [hm _ _ hD, hm _ _ hD]
          let E (t : ℝ≥0) := if t = u then B t ∩ D else B t
          have hE (t : ℝ≥0) : MeasurableSet (E t) := by
            dsimp [E]
            split_ifs
            · exact (hB t).inter hD
            · exact hB t
          have he : cylinder J E = cylinder J B ∩ coord u ⁻¹' D := by
            ext w
            simp only [cylinder, mem_iInter, mem_inter_iff, mem_preimage]
            constructor
            · intro hw
              refine ⟨fun t ht => ?_, ?_⟩
              · by_cases ht' : t = u
                · exact (show w t ∈ B t ∩ D by simpa [E, ht'] using hw t ht).1
                · simpa [E, ht'] using hw t ht
              · exact (show w u ∈ B u ∩ D by simpa [E] using hw u hu).2
            · rintro ⟨hw, hwD⟩ t ht
              by_cases ht' : t = u
              · subst t
                simpa [E] using And.intro (hw _ ht) hwD
              · simpa [E, ht'] using hw t ht
          rw [← he]
          exact ih E hE
        · have hJ' : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ₀
          subst J
          simpa [u, cylinder] using h₀
      have hh := congrArg (fun μ : Measure ℝ => μ (B j)) (h u j huj (cylinder J B) hA hprev)
      rw [hm _ _ (hB j), hm _ _ (hB j)] at hh
      simpa only [insertCylinder] using hh
  · simp

end SelfSimilarMarkovChains

namespace SelfSimilarMarkovChains

private lemma eq_of_restrict_pos {μ ρ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : μ (Iio 0) = 0) (hρ : ρ (Iio 0) = 0) (hM : μ univ = ρ univ)
    (hpos : μ.restrict (Ioi 0) = ρ.restrict (Ioi 0)) : μ = ρ := by
  have splitMeasure (η : Measure ℝ) (hη : η (Iio 0) = 0) :
      η = η.restrict {0} + η.restrict (Ioi 0) := by
    have hae : ∀ᵐ y ∂η, y ∈ Ici (0 : ℝ) := by
      rw [ae_iff]
      change η (Ici 0)ᶜ = 0
      rwa [compl_Ici]
    have hs : ({0} : Set ℝ) ∪ Ioi 0 = Ici 0 := by
      ext y
      simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h => h.elim (fun h => h.ge) le_of_lt,
        fun h => h.eq_or_lt.imp Eq.symm id⟩
    rw [← Measure.restrict_union _ measurableSet_Ioi, hs, Measure.restrict_eq_self_of_ae_mem hae]
    exact disjoint_singleton_left.mpr (by simp)
  have hp := congrArg (fun η : Measure ℝ => η univ) hpos
  simp only [Measure.restrict_apply_univ] at hp
  have hz : μ {0} = ρ {0} := by
    have hm := congrArg (fun η : Measure ℝ => η univ) (splitMeasure μ hμ)
    have hr := congrArg (fun η : Measure ℝ => η univ) (splitMeasure ρ hρ)
    simp only [Measure.add_apply, Measure.restrict_apply_univ] at hm hr
    apply (ENNReal.add_right_inj (measure_ne_top μ (Ioi 0))).mp
    simpa only [add_comm (μ (Ioi 0))] using
      hm.symm.trans (hM.trans (hr.trans (congrArg (ρ {0} + ·) hp.symm)))
  rw [splitMeasure μ hμ, splitMeasure ρ hρ, hpos]
  congr 1
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  by_cases h : (0 : ℝ) ∈ s
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h), hz]
  · have he : s ∩ {0} = ∅ := by simp [h]
    simp [he]

/-- A bounded nonnegative weight that is positive on the positive half-line gives
Laplace uniqueness for finite measures on the nonnegative half-line of equal mass. -/
theorem besselMeasure_eq_of_weighted_laplace {μ ρ : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : μ (Iio 0) = 0) (hρ : ρ (Iio 0) = 0) (hM : μ univ = ρ univ)
    {g : ℝ → ℝ} (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hgpos : ∀ y > 0, 0 < g y) {C : ℝ} (hC : ∀ y, g y ≤ C)
    (hL : ∀ q : ℝ, 0 < q →
      (∫ y, g y * Real.exp (-q * y) ∂μ) = ∫ y, g y * Real.exp (-q * y) ∂ρ) : μ = ρ := by
  let d : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (g y)
  have hd : Measurable d := hg.ennreal_ofReal
  have hf (η : Measure ℝ) [IsFiniteMeasure η] : IsFiniteMeasure (η.withDensity d) :=
    isFiniteMeasure_withDensity_ofReal
      (Integrable.of_bound (μ := η) hg.aestronglyMeasurable C (ae_of_all _ fun y => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hg₀ y)] using hC y)).2
  have hzero (η : Measure ℝ) (hη : η (Iio 0) = 0) :
      η.withDensity d (Iio 0) = 0 :=
    (withDensity_absolutelyContinuous η d) hη
  have hInt (η : Measure ℝ) (q : ℝ) :
      (∫ y, Real.exp (-q * y) ∂η.withDensity d) = ∫ y, g y * Real.exp (-q * y) ∂η := by
    rw [integral_withDensity_eq_integral_toReal_smul hd]
    · simp only [d, smul_eq_mul, ENNReal.toReal_ofReal (hg₀ _)]
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let := hf μ
  let := hf ρ
  have he : μ.withDensity d = ρ.withDensity d :=
    BGW.StableTrees.finiteMeasure_eq_of_laplace_on_nonneg (hzero μ hμ) (hzero ρ hρ)
      (fun q hq => (hInt μ q).trans ((hL q hq).trans (hInt ρ q).symm))
  have cancelDensity (η : Measure ℝ) :
      ((η.withDensity d).restrict (Ioi 0)).withDensity (fun y => (d y)⁻¹) =
        η.restrict (Ioi 0) := by
    rw [restrict_withDensity measurableSet_Ioi]
    apply withDensity_inv_same hd
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy =>
        (ENNReal.ofReal_pos.mpr (hgpos y hy)).ne')
    · exact ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  exact eq_of_restrict_pos hμ hρ hM (by rw [← cancelDensity μ, he, cancelDensity ρ])

private lemma map_zero_eq {ν x : ℝ} {P : Measure Paths}
    (hP : SolvesBesselMartingaleProblem ν x P) : P.map (coord 0) = Measure.dirac x := by
  let := hP.prob
  rw [Measure.map_congr hP.start, Measure.map_const, measure_univ, one_smul]

private lemma restricted_square_map_Iio (P : Measure Paths) (A : Set Paths) (t : ℝ≥0) :
    ((P.restrict A).map (fun w : Paths => (w t)^2)) (Iio 0) = 0 := by
  rw [Measure.map_apply ((measurable_coordinate t).pow_const 2) measurableSet_Iio]
  have h : (fun w : Paths => (w t)^2) ⁻¹' Iio 0 = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun w hw => (not_lt_of_ge (sq_nonneg (w t))) hw
  rw [h, measure_empty]

/-- Weighted conditional Laplace identities with a common kernel identify a stopped Bessel
path law. The weight acts on the squared coordinate and may vanish at zero. -/
theorem SolvesBesselMartingaleProblem.eq_of_weighted_laplace
    {ν x : ℝ} {P Q : Measure C(ℝ≥0, ℝ)}
    (hP : SolvesBesselMartingaleProblem ν x P) (hQ : SolvesBesselMartingaleProblem ν x Q)
    {g : ℝ → ℝ} (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hgpos : ∀ y > 0, 0 < g y) {C : ℝ} (hC : ∀ y, g y ≤ C)
    (K : ℝ≥0 → ℝ≥0 → ℝ → ℝ → ℝ) (hK : ∀ u t q, Measurable (K u t q))
    (hLaplace : ∀ M ∈ ({P, Q} : Set (Measure C(ℝ≥0, ℝ))),
      ∀ (u t : ℝ≥0), u ≤ t → ∀ (A : Set C(ℝ≥0, ℝ)),
      MeasurableSet[pathFiltration (fun s (w : C(ℝ≥0, ℝ)) => w s) measurable_coordinate u] A →
      ∀ q : ℝ, 0 < q →
      (∫ w in A, g ((w t)^2) * Real.exp (-q * (w t)^2) ∂M) =
        ∫ w in A, K u t q (w u) ∂M) : P = Q := by
  let := hP.prob
  let := hQ.prob
  refine besselPathLaw_eq_of_restricted_coordinate
    ((map_zero_eq hP).trans (map_zero_eq hQ).symm) ?_
  intro u t hut A hA hcur
  let sq (w : Paths) := (w t)^2
  have hsq : Measurable sq := (measurable_coordinate t).pow_const 2
  have hmass (η : Measure Paths) (v : Paths → ℝ) (hv : Measurable v) :
      (η.restrict A).map v univ = η A := by
    rw [Measure.map_apply hv MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hm : P A = Q A := by
    rw [← hmass P _ (measurable_coordinate u), ← hmass Q _ (measurable_coordinate u), hcur]
  have hmap : (P.restrict A).map sq = (Q.restrict A).map sq := by
    have (η : Measure Paths) [IsFiniteMeasure η] : IsFiniteMeasure ((η.restrict A).map sq) :=
      Measure.isFiniteMeasure_map _ _
    apply besselMeasure_eq_of_weighted_laplace (restricted_square_map_Iio P A t)
      (restricted_square_map_Iio Q A t) _ hg hg₀ hgpos hC
    · intro q hq
      have hf : Measurable (fun z : ℝ => g z * Real.exp (-q * z)) :=
        hg.mul (by fun_prop)
      rw [integral_map hsq.aemeasurable hf.aestronglyMeasurable,
        integral_map hsq.aemeasurable hf.aestronglyMeasurable]
      rw [hLaplace P (by simp) u t hut A hA q hq, hLaplace Q (by simp) u t hut A hA q hq,
        ← integral_map (measurable_coordinate u).aemeasurable (hK u t q).aestronglyMeasurable,
        hcur,
        integral_map (measurable_coordinate u).aemeasurable (hK u t q).aestronglyMeasurable]
    · exact (hmass P _ hsq).trans (hm.trans (hmass Q _ hsq).symm)
  have hsqrt (η : Measure Paths) (hn : ∀ᵐ w ∂η, ∀ s, 0 ≤ w s) :
      ((η.restrict A).map sq).map Real.sqrt = (η.restrict A).map (coord t) := by
    rw [Measure.map_map Real.continuous_sqrt.measurable hsq]
    apply Measure.map_congr
    filter_upwards [ae_restrict_of_ae hn (s := A)] with w hw
    exact Real.sqrt_sq (hw t)
  rw [← hsqrt P hP.nonneg, hmap, hsqrt Q hQ.nonneg]

end SelfSimilarMarkovChains
