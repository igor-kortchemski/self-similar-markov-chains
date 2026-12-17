/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import BGW.Probability.TimeChange.ChainFosterDrift
public import BGW.Probability.CompetingClocksAuxLaw
public import BGW.Probability.TimeChange.ChainFosterDriftAuxPower
public import BGW.Probability.TimeChange.ChainFosterDriftAuxRecurrence
public import BGW.Probability.TimeChange.ChainFosterDriftAuxPositivity
public import BGW.Probability.TimeChange.LampertiAssembly
public import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended
public import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-! # Elementary facts about the chains -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal Topology

open BGW.Probability.TimeChange

namespace SelfSimilarMarkovChains.ChainBasic

/-- The Markov kernel on positive naturals attached to a family of transition probabilities. -/
noncomputable def pnatKernel (p : ℕ+ → PMF ℕ+) : Kernel ℕ+ ℕ+ :=
  Kernel.ofFunOfCountable fun n => (p n).toMeasure

instance pnatKernel_isMarkov (p : ℕ+ → PMF ℕ+) : IsMarkovKernel (pnatKernel p) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure (p n).toMeasure
    infer_instance

/-- The extension of a positive-natural transition kernel to `ℕ`, with `0` absorbing. -/
noncomputable def natKernel (p : ℕ+ → PMF ℕ+) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n =>
    if h : 0 < n then (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0

instance natKernel_isMarkov (p : ℕ+ → PMF ℕ+) : IsMarkovKernel (natKernel p) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure (if h : 0 < n then
      (p ⟨n, h⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ)) else Measure.dirac 0)
    split_ifs with h
    · infer_instance
    · infer_instance

/-- At a positive state, the extended kernel is the image of the positive-natural law. -/
theorem natKernel_apply_of_pos (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    natKernel p n = (p ⟨n, hn⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ)) := by
  change (if h : 0 < n then (p ⟨n, hn⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))
    else Measure.dirac 0) = _
  simp only [hn, dite_true]

/-- The extended kernel does not charge zero from a positive state. -/
theorem natKernel_apply_zero (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    natKernel p n {0} = 0 := by
  rw [natKernel_apply_of_pos p hn,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)]
  have hpre : (fun k : ℕ+ => (k : ℕ)) ⁻¹' {0} = ∅ := by
    ext k
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact_mod_cast k.ne_zero
  rw [hpre]
  simp

/-- The one-step kernel that reads only the last state of a finite history. -/
noncomputable def lastKernel {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (k : ℕ) : Kernel (Finset.Iic k → E) E :=
  κ.comap (fun x => x ⟨k, by simp⟩) (measurable_pi_apply _)

instance lastKernel_isMarkov {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (k : ℕ) : IsMarkovKernel (lastKernel κ k) := by
  unfold lastKernel
  infer_instance

private theorem isChain_map_eq_traj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+}
    (hX : IsChain p n X μ) :
    μ.map (fun ω k => X k ω) =
      Kernel.trajMeasure (X := fun _ : ℕ => ℕ+) (Measure.dirac n) (lastKernel (pnatKernel p)) := by
  have hmeas : Measurable (fun ω k => X k ω) :=
    Measurable.of_eval fun k => hX.measurable k
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ
    (fun ω k => X k ω) hmeas n hX.start
  intro k
  apply Measure.ext_of_singleton
  rintro ⟨u, j⟩
  let x : ℕ → ℕ+ := fun i => if h : i ≤ k then u ⟨i, Finset.mem_Iic.mpr h⟩ else j
  have hp : Measurable (fun ω => (frestrictLe k (fun l => X l ω), X (k + 1) ω)) :=
    ((measurable_frestrictLe _).comp hmeas).prodMk (Measurable.eval hmeas)
  have hsucc : (fun ω => (frestrictLe k (fun l => X l ω), X (k + 1) ω)) ⁻¹' {(u, j)} =
      {ω | ∀ i ≤ k + 1, X i ω = x i} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hj⟩ i hi
      by_cases hik : i ≤ k
      · simp only [x, hik, dite_true]
        exact hu ▸ rfl
      · have hik' : i = k + 1 := by omega
        subst i
        simpa [x, hik] using hj
    · intro h
      constructor
      · funext i
        have hi := (Finset.mem_Iic.mp i.property).trans (Nat.le_succ k)
        simpa [x, Finset.mem_Iic.mp i.property] using h i hi
      · simpa [x] using h (k + 1) le_rfl
  have hprefix : (fun ω => frestrictLe k (fun l => X l ω)) ⁻¹' {u} =
      {ω | ∀ i ≤ k, X i ω = x i} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro hu i hi
      simpa [x, hi] using congrFun hu ⟨i, Finset.mem_Iic.mpr hi⟩
    · intro hu
      funext i
      simpa [x, Finset.mem_Iic.mp i.property] using hu i (Finset.mem_Iic.mp i.property)
  have hm : (μ.map (fun ω => frestrictLe k (fun l => X l ω))) {u} =
      μ {ω | ∀ i ≤ k, X i ω = x i} := by
    calc
      _ = μ ((fun ω => frestrictLe k (fun l => X l ω)) ⁻¹' {u}) :=
        Measure.map_apply ((measurable_frestrictLe _).comp hmeas) (measurableSet_singleton _)
      _ = _ := congrArg μ hprefix
  rw [Measure.map_apply hp (measurableSet_singleton _), hsucc, hX.step k x]
  rw [show {(u, j)} = {u} ×ˢ {j} by ext; simp,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, hm]
  have hlast : ((lastKernel (pnatKernel p) k) u) {j} = (p (u ⟨k, by simp⟩)) j := by
    change ((p (u ⟨k, by simp⟩)).toMeasure) {j} = _
    exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  have hxk : x k = u ⟨k, by simp⟩ := by simp only [x, Nat.le_refl, dite_true]
  have hxnext : x (k + 1) = j := by
    simp only [x, Nat.not_succ_le_self, dite_false]
  rw [hlast, hxk, hxnext, mul_comm]

/-- The canonical law of a chain started at `x` has time-zero marginal `δ_x`. -/
theorem map_initialState {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) :
    (Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x)
      (lastKernel κ)).map (fun z => z 0) = Measure.dirac x := by
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastKernel κ)
  let ev (u : Finset.Iic 0 → E) := u ⟨0, by simp⟩
  have hev : Measurable ev := measurable_pi_apply _
  change Q.map (ev ∘ frestrictLe 0) = _
  rw [← Measure.map_map hev (measurable_frestrictLe _)]
  have hprefix : Q.map (frestrictLe 0) =
      (Measure.dirac x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm := by
    dsimp only [Q]
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    simp
  rw [hprefix, Measure.map_map hev (MeasurableEquiv.piUnique _).symm.measurable,
    Measure.map_dirac' (hev.comp (MeasurableEquiv.piUnique _).symm.measurable)]
  congr 1

private theorem map_traj_nat (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    (Kernel.trajMeasure (X := fun _ : ℕ => ℕ+) (Measure.dirac n)
        (lastKernel (pnatKernel p))).map (fun z k => (z k : ℕ)) =
      Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac (n : ℕ))
        (lastKernel (natKernel p)) := by
  let μ := Kernel.trajMeasure (X := fun _ : ℕ => ℕ+) (Measure.dirac n)
    (lastKernel (pnatKernel p))
  let Y (z : ℕ → ℕ+) (k : ℕ) := (z k : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable (fun j : ℕ+ => (j : ℕ))).comp (measurable_pi_apply k)
  have hzero : ∀ᵐ z ∂μ, Y z 0 = (n : ℕ) := by
    have he : μ.map (fun z => z 0) = Measure.dirac n := map_initialState (pnatKernel p) n
    have hc : Measurable (fun j : ℕ+ => (j : ℕ)) := measurable_of_countable _
    have hy : μ.map (fun z => Y z 0) = Measure.dirac (n : ℕ) := by
      calc
        _ = (μ.map (fun z => z 0)).map (fun j : ℕ+ => (j : ℕ)) :=
          (Measure.map_map hc (measurable_pi_apply 0)).symm
        _ = _ := by rw [he, Measure.map_dirac' hc]
    have hid : ∀ᵐ y ∂μ.map (fun z => Y z 0), y = (n : ℕ) := by
      simp [hy]
    exact (ae_map_iff (Measurable.eval hY).aemeasurable
      (measurableSet_singleton _)).mp hid
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ Y hY
    (n : ℕ) hzero
  intro k
  let g (u : Finset.Iic k → ℕ+) (j : Finset.Iic k) := (u j : ℕ)
  have hg : Measurable g := Measurable.of_eval fun j =>
    (measurable_of_countable _).comp (measurable_pi_apply j)
  have hpair : μ.map (fun z => (frestrictLe k z, z (k + 1))) =
      μ.map (frestrictLe k) ⊗ₘ lastKernel (pnatKernel p) k :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hm : Measurable (fun z : ℕ → ℕ+ => (frestrictLe k z, z (k + 1))) :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  change μ.map ((Prod.map g (fun j : ℕ+ => (j : ℕ))) ∘
      fun z => (frestrictLe k z, z (k + 1))) =
    μ.map (g ∘ frestrictLe k) ⊗ₘ lastKernel (natKernel p) k
  rw [← Measure.map_map (hg.prodMap (measurable_of_countable _)) hm, hpair,
    ← Measure.map_map hg (measurable_frestrictLe _)]
  ext s hs
  rw [Measure.map_apply (hg.prodMap (measurable_of_countable _)) hs,
    Measure.compProd_apply ((hg.prodMap (measurable_of_countable _)) hs),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  apply lintegral_congr
  intro u
  change (p (u ⟨k, by simp⟩)).toMeasure
      ((fun j : ℕ+ => (g u, (j : ℕ))) ⁻¹' s) =
    natKernel p (u ⟨k, by simp⟩ : ℕ) (Prod.mk (g u) ⁻¹' s)
  rw [natKernel_apply_of_pos p (u ⟨k, by simp⟩).pos,
    Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs)]
  rfl

/-- The canonical chain law is the trajectory measure of the kernels reading the last state. -/
theorem canonicalChainMeasure_eq_trajMeasure (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ) :
    canonicalChainMeasure P i =
      Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac i) (lastKernel P) := by
  have h := BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    (canonicalChainMeasure P i) (fun x => x) measurable_id i
    (ae_apply_zero_canonicalChainMeasure P i) (lastKernel P) fun k => ?_
  · simpa using h
  apply Measure.ext_of_singleton
  rintro ⟨u, j⟩
  have hp : Measurable (fun x : ℕ → ℕ => (frestrictLe (π := fun _ => ℕ) k x, x (k + 1))) :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  have hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
      (frestrictLe (π := fun _ => ℕ) k ⁻¹' {u}) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact ⟨{u}, measurableSet_singleton _, rfl⟩
  have hB : MeasurableSet ((fun x : ℕ → ℕ => x 1) ⁻¹' {j}) :=
    measurable_pi_apply 1 (measurableSet_singleton j)
  have hset : (fun x : ℕ → ℕ => (frestrictLe (π := fun _ => ℕ) k x, x (k + 1))) ⁻¹' {(u, j)} =
      frestrictLe (π := fun _ => ℕ) k ⁻¹' {u} ∩
        (fun x n => x (k + n)) ⁻¹' ((fun x : ℕ → ℕ => x 1) ⁻¹' {j}) := by
    ext x
    simp
  have hone : canonicalChainMeasure P (u ⟨k, by simp⟩) ((fun x : ℕ → ℕ => x 1) ⁻¹' {j}) =
      P (u ⟨k, by simp⟩) {j} := by
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton j),
      map_one_canonicalChainMeasure]
  rw [Measure.map_apply hp (measurableSet_singleton _), hset,
    Lamperti.canonicalChain_shift_inter_of_measurable i k (u ⟨k, by simp⟩) hs
      (fun x hx => congrFun (show frestrictLe k x = u from hx) ⟨k, by simp⟩) hB, hone,
    show {(u, j)} = {u} ×ˢ {j} by ext; simp,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _),
    mul_comm]
  rfl

/-- The natural-valued image of a chain has the canonical BGW path law. -/
theorem IsChain.map_nat_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+}
    (hX : IsChain p n X μ) :
    μ.map (fun ω k => (X k ω : ℕ)) = canonicalChainMeasure (natKernel p) n := by
  have hmeas : Measurable (fun ω k => X k ω) :=
    Measurable.of_eval fun k => hX.measurable k
  have hcast : Measurable (fun z : ℕ → ℕ+ => fun k => (z k : ℕ)) :=
    Measurable.of_eval fun k => (measurable_of_countable _).comp (measurable_pi_apply k)
  rw [canonicalChainMeasure_eq_trajMeasure]
  change μ.map (fun ω k => (X k ω : ℕ)) =
    Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac (n : ℕ))
      (lastKernel (natKernel p))
  rw [← map_traj_nat p n, ← isChain_map_eq_traj hX, Measure.map_map hcast hmeas]
  rfl

/-- Two chains with the same transitions and initial state have the same path law. -/
theorem IsChain.map_eq_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+} {Y : ℕ → Ω' → ℕ+}
    (hX : IsChain p n X μ) (hY : IsChain p n Y ν) :
    μ.map (fun ω k => X k ω) = ν.map (fun ω k => Y k ω) := by
  rw [isChain_map_eq_traj hX, isChain_map_eq_traj hY]

/-- The project return time is the first hitting time at or after time one. -/
theorem returnTime_eq_hittingAfter {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (ω : Ω) :
    returnTime X K ω = (show ℕ∞ from hittingAfter X (Iic K) 1 ω) := by
  classical
  by_cases h : ∃ k, 1 ≤ k ∧ X k ω ∈ Iic K
  · apply le_antisymm
    · let t := hittingAfter X (Iic K) 1 ω
      have ht : t ≠ ⊤ := by
        simpa only [t, ne_eq, hittingAfter_eq_top_iff, not_forall, not_and, mem_Iic,
          not_not, exists_prop] using h
      change returnTime X K ω ≤ t
      have hlow := le_hittingAfter (u := X) (s := Iic K) (n := 1) ω
      have hmem := hittingAfter_mem_set_of_ne_top ht
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ht
      change (1 : WithTop ℕ) ≤ t at hlow
      change X t.untopA ω ≤ K at hmem
      rw [← hj] at hlow hmem ⊢
      have hj1 : 1 ≤ j := WithTop.coe_le_coe.mp hlow
      simp only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hmem
      exact iInf_le_of_le j (iInf_le_of_le ⟨hj1, hmem⟩ le_rfl)
    · exact le_iInf fun k => le_iInf fun hk => hittingAfter_le_of_mem hk.1 hk.2
  · simp only [hittingAfter, h, ↓reduceIte, returnTime]
    exact iInf_eq_top.mpr fun k => iInf_eq_top.mpr fun hk => (h ⟨k, hk⟩).elim

/-- Non-return is exactly staying strictly above the cutoff at all positive times. -/
theorem returnTime_eq_top_iff {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (ω : Ω) :
    returnTime X K ω = ⊤ ↔ ∀ k ≥ 1, K < X k ω := by
  constructor
  · intro h k hk
    apply lt_of_not_ge
    intro hle
    have hki : returnTime X K ω ≤ (k : ℕ∞) :=
      iInf_le_of_le k (iInf_le_of_le ⟨hk, hle⟩ le_rfl)
    rw [h] at hki
    exact (not_le_of_gt (WithTop.coe_lt_top k)) hki
  · intro h
    rw [returnTime]
    exact iInf_eq_top.mpr fun k => iInf_eq_top.mpr fun hk => ((not_le_of_gt (h k hk.1)) hk.2).elim

/-- The return time agrees with the hitting time of the natural-valued image. -/
theorem returnTime_eq_hittingAfter_nat {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (ω : Ω) :
    returnTime X K ω = (show ℕ∞ from
    hittingAfter (fun k ω => (X k ω : ℕ)) (Iic (K : ℕ)) 1 ω) := by
  rw [returnTime_eq_hittingAfter]
  unfold hittingAfter
  have hmem (k : ℕ) : X k ω ∈ Iic K ↔ (X k ω : ℕ) ∈ Iic (K : ℕ) := Iff.rfl
  by_cases hp : ∃ j, 1 ≤ j ∧ X j ω ∈ Iic K
  · have hq : ∃ j, 1 ≤ j ∧ (X j ω : ℕ) ∈ Iic (K : ℕ) := by
      simpa only [hmem] using hp
    simp only [hp, hq, ↓reduceIte]
    congr 2
  · have hq : ¬ ∃ j, 1 ≤ j ∧ (X j ω : ℕ) ∈ Iic (K : ℕ) := by
      simpa only [hmem] using hp
    simp only [hp, hq, ↓reduceIte]
    rfl

/-- The coordinates are adapted to their generated path filtration. -/
theorem adapted_path {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ+)
    (hX : ∀ k, Measurable (X k)) : Adapted (pathFiltration X hX) X := by
  intro k
  exact (comap_measurable (X k)).mono
    (le_iSup₂ (f := fun s (_ : s ≤ k) => MeasurableSpace.comap (X s) inferInstance)
      k le_rfl) le_rfl

private theorem untopA_coe_nat (j : ℕ) : (j : WithTop ℕ).untopA = j := by
  change (WithTop.some j).untopA = j
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  exact (WithTop.untop_eq_iff WithTop.coe_ne_top).mpr rfl

private theorem toNat_min_eq_untopA_min (k : ℕ) (t : WithTop ℕ) :
    (min (k : ℕ∞) (show ℕ∞ from t)).toNat = (min (k : WithTop ℕ) t).untopA := by
  cases t with
  | top =>
      rw [show (show ℕ∞ from (⊤ : WithTop ℕ)) = (⊤ : ℕ∞) from rfl,
        min_eq_left le_top, min_eq_left le_top, ENat.toNat_natCast, untopA_coe_nat]
  | coe j =>
      change (min (k : ℕ∞) (j : ℕ∞)).toNat = (min (WithTop.some k) (WithTop.some j)).untopA
      by_cases h : k ≤ j
      · rw [min_eq_left (by exact_mod_cast h), min_eq_left (WithTop.coe_le_coe.mpr h),
          ENat.toNat_natCast]
        exact (untopA_coe_nat k).symm
      · have h' : j ≤ k := le_of_not_ge h
        rw [min_eq_right (by exact_mod_cast h'), min_eq_right (WithTop.coe_le_coe.mpr h'),
          ENat.toNat_natCast]
        exact (untopA_coe_nat j).symm

/-- The natural-valued stopped power is the canonical stopped power pulled back to the chain. -/
theorem stoppedPower_eq_comp {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+) (β : ℝ) (k : ℕ) (ω : Ω) :
    ((stoppedChain X K k ω : ℕ) : ℝ) ^ β =
      stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) ^ β)
        (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic (K : ℕ)) 1) k
        (fun l => (X l ω : ℕ)) := by
  let t := hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic (K : ℕ)) 1
    (fun l => (X l ω : ℕ))
  have hret := returnTime_eq_hittingAfter_nat X K ω
  change returnTime X K ω = (show ℕ∞ from t) at hret
  rw [stoppedChain, stoppedProcess, hret]
  change (((X (min (k : ℕ∞) (show ℕ∞ from t)).toNat ω : ℕ+) : ℕ) : ℝ) ^ β =
    (((X (min (k : WithTop ℕ) t).untopA ω : ℕ+) : ℕ) : ℝ) ^ β
  rw [toNat_min_eq_untopA_min]

/-- A power moment is finite exactly when the power is integrable for the transition law. -/
theorem hasMoment_iff_integrable {p : ℕ+ → PMF ℕ+} {n : ℕ+} {β : ℝ} :
    HasMoment p n β ↔ Integrable (fun k : ℕ+ => (k : ℝ) ^ β) (p n).toMeasure := by
  rw [HasMoment]
  have hlin : (∫⁻ k, ENNReal.ofReal ((k : ℝ) ^ β) ∂(p n).toMeasure) =
      ∑' k : ℕ+, ENNReal.ofReal ((k : ℝ) ^ β) * p n k := by
    rw [lintegral_countable']
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [← hlin, lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun k => Real.rpow_nonneg (by positivity) β)]

/-- A finite project power moment gives a finite moment for the extended kernel. -/
theorem integrable_power_natKernel {p : ℕ+ → PMF ℕ+} (n : ℕ+) {β : ℝ}
    (h : HasMoment p n β) : Integrable (fun k : ℕ => (k : ℝ) ^ β) (natKernel p n) := by
  rw [natKernel_apply_of_pos p n.pos]
  apply (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mpr
  exact (hasMoment_iff_integrable.mp h)

/-- The logarithmic jump law of the extended kernel at a positive state is the project jump law. -/
theorem logRatioJumpLaw_natKernel_of_pos (p : ℕ+ → PMF ℕ+) {n : ℕ} (hn : 0 < n) :
    logRatioJumpLaw (natKernel p) n = jumpLaw p ⟨n, hn⟩ := by
  simp only [logRatioJumpLaw, hn.ne', ↓reduceIte]
  rw [natKernel_apply_of_pos p hn]
  change ((p ⟨n, hn⟩).toMeasure.map (fun k : ℕ+ => (k : ℕ))).map
    (fun k : ℕ => Real.log k - Real.log n) =
      (p ⟨n, hn⟩).toMeasure.map (fun k : ℕ+ => Real.log k - Real.log n)
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rfl

/-- Nonpositive normalized power drift gives the one-step power inequality for the extended
kernel. -/
theorem integral_power_natKernel_le {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} (n : ℕ+) {β : ℝ}
    (ha : 0 < a n) (hmoment : HasMoment p n β) (hdrift : powerDrift p a n β ≤ 0) :
    ∫ k, (k : ℝ) ^ β ∂natKernel p n ≤ (n : ℝ) ^ β := by
  apply BGW.Probability.TimeChange.FosterEstimates.integral_rpow_le_of_log_drift
    (natKernel p) n.pos ha (natKernel_apply_zero p n.pos) (integrable_power_natKernel n hmoment)
  have heq : logRatioJumpLaw (natKernel p) n = jumpLaw p n :=
    logRatioJumpLaw_natKernel_of_pos p n.pos
  have hlog : (natKernel p n).map (fun k : ℕ => Real.log k - Real.log n) =
      logRatioJumpLaw (natKernel p) n := by
    simp only [logRatioJumpLaw, n.pos.ne', ↓reduceIte]
  rw [hlog, heq]
  exact hdrift

/-- A permitted finite path has positive probability from its prescribed initial state. -/
theorem IsChain.pos_measure_path {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+}
    (hX : IsChain p n X μ) (k : ℕ) (x : ℕ → ℕ+) (hx0 : x 0 = n)
    (hp : ∀ i < k, p (x i) (x (i + 1)) ≠ 0) :
    0 < μ {ω | ∀ i ≤ k, X i ω = x i} := by
  induction k with
  | zero =>
      have he : {ω | ∀ i ≤ 0, X i ω = x i} = {ω | X 0 ω = n} := by
        ext ω
        simp [hx0]
      rw [he]
      have hone : μ {ω | X 0 ω = n} = 1 :=
        (prob_compl_eq_zero_iff ((hX.measurable 0) (measurableSet_singleton n))).mp
          (mem_ae_iff.mp hX.start)
      rw [hone]
      exact zero_lt_one
  | succ k ih =>
      rw [hX.step k x]
      exact ENNReal.mul_pos (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))).ne'
        (hp k (Nat.lt_succ_self k))

open BGW.Probability.TimeChange in
/-- Accessible finite paths give positive bounded-time hitting probability for the canonical law. -/
theorem IsChain.exists_bounded_access {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {K n : ℕ+} {X : ℕ → Ω → ℕ+}
    (hX : IsChain p n X μ) (haccess : Accessible p K) : ∃ r : ℕ, 0 <
      (canonicalChainMeasure (natKernel p) n).real {x | ∃ k ≤ r, x k ∈ Iic (K : ℕ)} := by
  obtain ⟨r, x, hx0, hxr, hpath⟩ := haccess n
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (natKernel p) n :=
    IsChain.map_nat_eq_canonical hX
  have hpos := IsChain.pos_measure_path hX r x hx0 hpath
  have hsub : {ω | ∀ i ≤ r, X i ω = x i} ⊆
      Y ⁻¹' {z | ∃ k ≤ r, z k ∈ Iic (K : ℕ)} := by
    intro ω hω
    refine ⟨r, le_rfl, ?_⟩
    change (X r ω : ℕ) ≤ (K : ℕ)
    rw [hω r le_rfl]
    exact_mod_cast hxr
  have hset : MeasurableSet {z : ℕ → ℕ | ∃ k ≤ r, z k ∈ Iic (K : ℕ)} := by
    rw [show {z : ℕ → ℕ | ∃ k ≤ r, z k ∈ Iic (K : ℕ)} =
        ⋃ k : Fin (r + 1), (fun z => z k) ⁻¹' Iic (K : ℕ) by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Iic]
      exact ⟨fun ⟨k, hk, hz⟩ => ⟨⟨k, by omega⟩, hz⟩,
        fun ⟨⟨k, hk⟩, hz⟩ => ⟨k, by omega, hz⟩⟩]
    exact MeasurableSet.iUnion fun k => measurable_pi_apply (k : ℕ) measurableSet_Iic
  have hmap : (μ.map Y) {z | ∃ k ≤ r, z k ∈ Iic (K : ℕ)} =
      μ (Y ⁻¹' {z | ∃ k ≤ r, z k ∈ Iic (K : ℕ)}) := Measure.map_apply hY hset
  have hgt : 0 < (canonicalChainMeasure (natKernel p) n)
      {z | ∃ k ≤ r, z k ∈ Iic (K : ℕ)} := by
    rw [← hlaw, hmap]
    exact hpos.trans_le (measure_mono hsub)
  exact ⟨r, ENNReal.toReal_pos hgt.ne' (measure_ne_top _ _)⟩

open BGW.Probability.TimeChange.FosterEstimates in
/-- A chain has almost-sure finite return time under the Foster power-drift conditions. -/
theorem ae_returnTime_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {M K n : ℕ+}
    {X : ℕ → Ω → ℕ+} {β : ℝ} (hX : IsChain p n X μ) (hs : IsScale γ a)
    (hβ : 0 < β) (hKM : K ≤ M)
    (hmoment : ∀ j, M < j → HasMoment p j β)
    (hdrift : ∀ j, M < j → powerDrift p a j β ≤ 0)
    (hacc : ∀ j : ℕ, (K : ℕ) < j → ∃ r : ℕ, 0 <
      (canonicalChainMeasure (natKernel p) j).real {x | ∃ k ≤ r, x k ∈ Iic (K : ℕ)}) :
    ∀ᵐ ω ∂μ, returnTime X K ω ≠ ⊤ := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (natKernel p) n := IsChain.map_nat_eq_canonical hX
  have hsm {j : ℕ} (hj : (M : ℕ) < j) : Supermartingale
      (stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) ^ β)
        (hittingAfter (fun k x => x k) (Iic (M : ℕ)) 0))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure (natKernel p) j) := by
    have hj0 : 0 < j := M.pos.trans hj
    let j' : ℕ+ := ⟨j, hj0⟩
    apply supermartingale_stoppedProcess_rpow_of_kernel (M : ℕ) j
    · intro l hl
      have hl0 : 0 < l := M.pos.trans hl
      exact integrable_power_natKernel ⟨l, hl0⟩ (hmoment ⟨l, hl0⟩ (by exact_mod_cast hl))
    · intro l hl
      have hl0 : 0 < l := M.pos.trans hl
      let l' : ℕ+ := ⟨l, hl0⟩
      apply integral_power_natKernel_le l' (hs.pos l hl0)
        (hmoment l' (by exact_mod_cast hl)) (hdrift l' (by exact_mod_cast hl))
  have hnat : ∀ᵐ z ∂canonicalChainMeasure (natKernel p) n,
      ENat.toENNReal (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic (K : ℕ)) 1 z) ≠ ⊤ :=
    BGW.Probability.TimeChange.FosterEstimates.ae_strict_entrance (by exact_mod_cast hKM)
      hβ (natKernel_apply_zero p n.pos) hacc (fun _ hj => hsm hj)
  have hbset : MeasurableSet {z : ℕ → ℕ | ∀ k ≥ 1, (K : ℕ) < z k} := by
    rw [show {z : ℕ → ℕ | ∀ k ≥ 1, (K : ℕ) < z k} =
        ⋂ k : ℕ, {z | 1 ≤ k → (K : ℕ) < z k} by ext z; simp]
    exact MeasurableSet.iInter fun k => by
      by_cases hk : 1 ≤ k
      · simp only [hk, true_implies]
        change MeasurableSet ((fun z : ℕ → ℕ => z k) ⁻¹' Ioi (K : ℕ))
        exact measurable_pi_apply k measurableSet_Ioi
      · simp [hk]
  have hb : ∀ᵐ z ∂canonicalChainMeasure (natKernel p) n, ¬ ∀ k ≥ 1, (K : ℕ) < z k := by
    filter_upwards [hnat] with z hz hall
    apply hz
    apply ENat.toENNReal_eq_top.mpr
    exact hittingAfter_eq_top_iff.mpr fun k hk => not_le_of_gt (hall k hk)
  have hb' : ∀ᵐ ω ∂μ, ¬ ∀ k ≥ 1, (K : ℕ) < (X k ω : ℕ) := by
    apply (ae_map_iff hY.aemeasurable hbset.compl).mp
    rw [hlaw]
    simpa only [mem_compl_iff, mem_ofPred_eq] using hb
  filter_upwards [hb'] with ω hω hret
  exact hω ((returnTime_eq_top_iff X K ω).mp hret)

/-- The canonical trajectory measure on positive naturals. -/
noncomputable def canonicalPNatMeasure (p : ℕ+ → PMF ℕ+) (n : ℕ+) : Measure (ℕ → ℕ+) :=
  Kernel.trajMeasure (X := fun _ : ℕ => ℕ+) (Measure.dirac n) (lastKernel (pnatKernel p))

instance canonicalPNatMeasure_isProbability (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    IsProbabilityMeasure (canonicalPNatMeasure p n) := by
  unfold canonicalPNatMeasure
  infer_instance

/-- The coordinate process on the canonical positive-natural trajectory space is a chain. -/
theorem isChain_canonicalPNatMeasure (p : ℕ+ → PMF ℕ+) (n : ℕ+) :
    IsChain p n (fun k (x : ℕ → ℕ+) => x k) (canonicalPNatMeasure p n) := by
  let μ := canonicalPNatMeasure p n
  let Y : ℕ → (ℕ → ℕ+) → ℕ+ := fun k x => x k
  have hY : Measurable (fun x k => Y k x) := Measurable.of_eval fun k => measurable_pi_apply k
  have hmeas : ∀ k, Measurable (Y k) := fun k => measurable_pi_apply k
  have hstart : ∀ᵐ x ∂μ, Y 0 x = n := by
    have he : μ.map (fun x => x 0) = Measure.dirac n := by
      simpa only [μ, canonicalPNatMeasure] using map_initialState (pnatKernel p) n
    have hae : ∀ᵐ y ∂μ.map (fun x => x 0), y = n := by simp [he]
    exact (ae_map_iff (Measurable.eval hY).aemeasurable (measurableSet_singleton _)).mp hae
  refine ⟨hmeas, hstart, ?_⟩
  intro k x
  let u : Finset.Iic k → ℕ+ := frestrictLe k x
  let j : ℕ+ := x (k + 1)
  have hpairmeas : Measurable (fun z => (frestrictLe k (fun l => Y l z), Y (k + 1) z)) :=
    ((measurable_frestrictLe _).comp hY).prodMk (Measurable.eval hY)
  have hpair0 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => ℕ+) (μ₀ := Measure.dirac n) (κ := lastKernel (pnatKernel p)) (a := k)
  have hpair : μ.map (fun z => (frestrictLe k (fun l => Y l z), Y (k + 1) z)) =
      μ.map (frestrictLe k ∘ fun x k => Y k x) ⊗ₘ lastKernel (pnatKernel p) k := by
    simpa only [μ, Y, canonicalPNatMeasure, Function.comp_def] using hpair0.symm
  have hsucc : μ {z | ∀ i ≤ k + 1, Y i z = x i} =
      (μ.map (fun z => (frestrictLe k (fun l => Y l z), Y (k + 1) z))) {(u, j)} := by
    rw [Measure.map_apply hpairmeas (measurableSet_singleton _)]
    congr 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      constructor
      · funext i
        exact h i (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))
      · exact h (k + 1) le_rfl
    · rintro ⟨hu, hj⟩ i hi
      by_cases hik : i ≤ k
      · exact congrFun hu ⟨i, Finset.mem_Iic.mpr hik⟩
      · have hik' : i = k + 1 := by omega
        simpa [hik', j] using hj
  have hprefix : (fun z => frestrictLe k (fun l => Y l z)) ⁻¹' {u} =
      {z | ∀ i ≤ k, Y i z = x i} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro hu i hi
      exact congrFun hu ⟨i, Finset.mem_Iic.mpr hi⟩
    · intro hu
      funext i
      exact hu i (Finset.mem_Iic.mp i.property)
  have hm : (μ.map (frestrictLe k ∘ fun x k => Y k x)) {u} =
      μ {z | ∀ i ≤ k, Y i z = x i} := by
    rw [Measure.map_apply ((measurable_frestrictLe _).comp hY) (measurableSet_singleton _)]
    exact congrArg μ hprefix
  calc
    _ = (μ.map (fun z => (frestrictLe k (fun l => Y l z), Y (k + 1) z))) {(u, j)} := hsucc
    _ = (μ.map (frestrictLe k ∘ fun x k => Y k x) ⊗ₘ lastKernel (pnatKernel p) k)
        {(u, j)} := by rw [hpair]
    _ = μ {z | ∀ i ≤ k, Y i z = x i} * p (x k) (x (k + 1)) := by
      rw [show {(u, j)} = {u} ×ˢ {j} by ext; simp,
        Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
        lintegral_singleton, hm]
      change ((p (x k)).toMeasure) {j} * _ = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change (p (x k)) (x (k + 1)) * _ = _
      exact mul_comm _ _

open BGW.Probability.TimeChange.FosterEstimates in
/-- The stopped power at strict first return is a canonical supermartingale from every start
at or above the cutoff. -/
theorem canonical_stoppedPower_supermartingale {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ}
    {M n : ℕ+} {β : ℝ} (hs : IsScale γ a) (hβ : 0 < β) (hMn : M ≤ n)
    (hmoment : ∀ j, M ≤ j → HasMoment p j β)
    (hdrift : ∀ j, M ≤ j → powerDrift p a j β ≤ 0) :
    Supermartingale (stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) ^ β)
      (hittingAfter (fun k x => x k) (Iic (M : ℕ)) 1))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure (natKernel p) n) := by
  have hint : ∀ j : ℕ, (M : ℕ) ≤ j → Integrable (fun k : ℕ => (k : ℝ) ^ β)
      (natKernel p j) := by
    intro j hj
    have hj0 : 0 < j := M.pos.trans_le hj
    exact integrable_power_natKernel ⟨j, hj0⟩ (hmoment ⟨j, hj0⟩ (by exact_mod_cast hj))
  have hstep : ∀ j : ℕ, (M : ℕ) ≤ j →
      ∫ k, (k : ℝ) ^ β ∂natKernel p j ≤ (j : ℝ) ^ β := by
    intro j hj
    have hj0 : 0 < j := M.pos.trans_le hj
    let j' : ℕ+ := ⟨j, hj0⟩
    exact integral_power_natKernel_le j' (hs.pos j hj0)
      (hmoment j' (by exact_mod_cast hj)) (hdrift j' (by exact_mod_cast hj))
  rcases hMn.eq_or_lt with heq | hlt
  · subst n
    exact supermartingale_strictReturn_of_rpow (natKernel p) hβ M M.pos hint hstep
  · have hstop := supermartingale_stoppedProcess_rpow_of_kernel (M : ℕ) (n : ℕ)
      (fun _ hj => hint _ hj.le) (fun _ hj => hstep _ hj.le)
    let Z := stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) ^ β)
      (hittingAfter (fun k x => x k) (Iic (M : ℕ)) 1)
    have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ))
        (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic (M : ℕ)) 1) :=
      AbsorbedConvergenceAux.stronglyAdapted_chain.adapted.isStoppingTime_hittingAfter
        measurableSet_Iic
    have hf : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ))
        (fun k (x : ℕ → ℕ) => (x k : ℝ) ^ β) := by
      intro k
      exact (Real.continuous_rpow_const hβ.le).stronglyMeasurable.comp_measurable
        ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
          (AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable)
    have hZ : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ)) Z :=
      hf.isStronglyProgressive_of_discrete.stronglyAdapted_stoppedProcess hτ
    apply hstop.congr hZ
    intro k
    filter_upwards [ae_hittingAfter_zero_eq_one (natKernel p) (M : ℕ) (n : ℕ)
      (by exact_mod_cast hlt)] with x hx
    simp only [stoppedProcess, Z, hx]

/-- The natural-valued path filtration is generated by each finite history. -/
theorem pathFiltration_nat_eq_comap {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ+) (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    pathFiltration (fun k ω => (X k ω : ℕ))
      (fun k => (measurable_of_countable _).comp (hX k)) k =
    MeasurableSpace.comap
      (frestrictLe k ∘ fun ω k => (X k ω : ℕ)) inferInstance := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  let hY : ∀ k, Measurable (fun ω => Y ω k) :=
    fun k => (measurable_of_countable _).comp (hX k)
  change Filtration.natural (fun k ω => Y ω k) (fun k => (hY k).stronglyMeasurable) k = _
  rw [Filtration.natural_eq_comap]
  have he := congrArg (fun m : MeasurableSpace (ℕ → ℕ) => m.comap Y)
    (Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ => ℕ) k)
  have hr : (fun x : Ω => restrictLe k (Y x)) = (fun ω (j : Set.Iic k) => Y ω j) := by
    funext x j
    rfl
  rw [← hr]
  simpa only [Filtration.piLE, Y, MeasurableSpace.comap_comp,
    Function.comp_def] using he

private theorem comap_pnat_cast :
    MeasurableSpace.comap (fun n : ℕ+ => (n : ℕ)) inferInstance =
      (inferInstance : MeasurableSpace ℕ+) := by
  apply top_unique
  intro s _hs
  refine ⟨(fun n : ℕ+ => (n : ℕ)) '' s, MeasurableSet.of_discrete, ?_⟩
  exact Set.preimage_image_eq s (fun _ _ h => Subtype.ext h)

/-- Casting positive naturals to naturals does not change the generated path filtration. -/
theorem pathFiltration_pnat_eq_nat {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ+) (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    pathFiltration X hX k =
      pathFiltration (fun k ω => (X k ω : ℕ))
        (fun k => (measurable_of_countable _).comp (hX k)) k := by
  change (⨆ j ≤ k, MeasurableSpace.comap (X j) inferInstance) =
    ⨆ j ≤ k, MeasurableSpace.comap (fun ω => (X j ω : ℕ)) inferInstance
  apply iSup_congr
  intro j
  apply iSup_congr
  intro _hj
  rw [← comap_pnat_cast, MeasurableSpace.comap_comp]
  rfl

/-- The project stopped power is a stopped process at the positive-natural hitting time. -/
theorem stoppedPower_eq_pnatStopped {Ω : Type*} (X : ℕ → Ω → ℕ+) (K : ℕ+)
    (β : ℝ) (k : ℕ) (ω : Ω) : ((stoppedChain X K k ω : ℕ) : ℝ) ^ β =
      stoppedProcess (fun k ω => ((X k ω : ℕ) : ℝ) ^ β)
        (hittingAfter X (Iic K) 1) k ω := by
  let t := hittingAfter X (Iic K) 1 ω
  have hret := returnTime_eq_hittingAfter X K ω
  change returnTime X K ω = (show ℕ∞ from t) at hret
  rw [stoppedChain, stoppedProcess, hret]
  change (((X (min (k : ℕ∞) (show ℕ∞ from t)).toNat ω : ℕ+) : ℕ) : ℝ) ^ β =
    (((X (min (k : WithTop ℕ) t).untopA ω : ℕ+) : ℕ) : ℝ) ^ β
  rw [toNat_min_eq_untopA_min]

/-- Stopped powers are strongly adapted to the original path filtration. -/
theorem stronglyAdapted_stoppedPower {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ+) (hX : ∀ k, Measurable (X k)) (K : ℕ+) {β : ℝ} (hβ : 0 < β) :
    StronglyAdapted (pathFiltration X hX)
      (fun k ω => ((stoppedChain X K k ω : ℕ) : ℝ) ^ β) := by
  let u : ℕ → Ω → ℝ := fun k ω => ((X k ω : ℕ) : ℝ) ^ β
  have hu : StronglyAdapted (pathFiltration X hX) u := by
    intro k
    exact (Real.continuous_rpow_const hβ.le).stronglyMeasurable.comp_measurable
      ((measurable_of_countable (fun n : ℕ+ => ((n : ℕ) : ℝ))).comp
        ((adapted_path X hX) k))
  have hτ : IsStoppingTime (pathFiltration X hX) (hittingAfter X (Iic K) 1) :=
    Adapted.isStoppingTime_hittingAfter (u := X) (s := Iic K) (n := 1)
      (adapted_path X hX) MeasurableSet.of_discrete
  have hstop := hu.isStronglyProgressive_of_discrete.stronglyAdapted_stoppedProcess hτ
  simpa only [u, stoppedPower_eq_pnatStopped] using hstop

/-- The stopped power is a supermartingale on the original chain under nonpositive drift. -/
theorem supermartingale_stoppedPower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {M n : ℕ+}
    {X : ℕ → Ω → ℕ+} {β : ℝ} (hX : IsChain p n X μ) (hs : IsScale γ a)
    (hβ : 0 < β) (hMn : M ≤ n) (hmoment : ∀ j, M ≤ j → HasMoment p j β)
    (hdrift : ∀ j, M ≤ j → powerDrift p a j β ≤ 0) :
    Supermartingale (fun k ω => ((stoppedChain X M k ω : ℕ) : ℝ) ^ β)
      (pathFiltration X hX.measurable) μ := by
  let Y : Ω → ℕ → ℕ := fun ω k => (X k ω : ℕ)
  let Z := stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) ^ β)
    (hittingAfter (fun k x => x k) (Iic (M : ℕ)) 1)
  have hY : Measurable Y := Measurable.of_eval fun k =>
    (measurable_of_countable _).comp (hX.measurable k)
  have hlaw : μ.map Y = canonicalChainMeasure (natKernel p) n :=
    IsChain.map_nat_eq_canonical hX
  have hsm : Supermartingale Z (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (canonicalChainMeasure (natKernel p) n) :=
    canonical_stoppedPower_supermartingale hs hβ hMn hmoment hdrift
  have hmapInt (r k : ℕ) {A : Set (Finset.Iic r → ℕ)} (hA : MeasurableSet A) :
      ∫ x in frestrictLe r ⁻¹' A, Z k x ∂(μ.map Y) =
        ∫ ω in (frestrictLe r ∘ Y) ⁻¹' A,
          ((stoppedChain X M k ω : ℕ) : ℝ) ^ β ∂μ := by
    have hApre : MeasurableSet (frestrictLe r ⁻¹' A) :=
      (measurable_frestrictLe (X := fun _ : ℕ => ℕ) r) hA
    have hZk : Integrable (Z k) (μ.map Y) := by
      rw [hlaw]
      exact hsm.integrable k
    have hmap := setIntegral_map hApre hZk.aestronglyMeasurable hY.aemeasurable
    rw [← Set.preimage_comp] at hmap
    simpa only [Z, Y, stoppedPower_eq_comp, Function.comp_def] using hmap
  have hint : ∀ k, Integrable (fun ω => ((stoppedChain X M k ω : ℕ) : ℝ) ^ β) μ := by
    intro k
    have hm : Integrable (Z k) (μ.map Y) := by
      rw [hlaw]
      exact hsm.integrable k
    have hm' := (integrable_map_measure hm.aestronglyMeasurable hY.aemeasurable).mp hm
    simpa only [Z, stoppedPower_eq_comp, Function.comp_def] using hm'
  have had := stronglyAdapted_stoppedPower X hX.measurable M hβ
  suffices Submartingale (fun k ω => -((stoppedChain X M k ω : ℕ) : ℝ) ^ β)
      (pathFiltration X hX.measurable) μ by
    have hneg := this.neg
    exact hneg.congr had (fun k => ae_of_all _ fun ω => by simp)
  apply submartingale_of_setIntegral_le had.neg (fun k => (hint k).neg)
  intro i j hij s hset
  rw [pathFiltration_pnat_eq_nat X hX.measurable,
    pathFiltration_nat_eq_comap X hX.measurable, MeasurableSpace.measurableSet_comap] at hset
  obtain ⟨A, hA, rfl⟩ := hset
  simp only [Pi.neg_apply]
  rw [integral_neg, integral_neg, neg_le_neg_iff]
  have hApre : MeasurableSet (frestrictLe i ⁻¹' A) :=
    (measurable_frestrictLe (X := fun _ : ℕ => ℕ) i) hA
  have hApre' : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) i]
      (frestrictLe i ⁻¹' A) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact ⟨A, hA, rfl⟩
  have hle := hsm.setIntegral_le hij hApre'
  rw [← hlaw, hmapInt i j hA, hmapInt i i hA] at hle
  exact hle

end SelfSimilarMarkovChains.ChainBasic
