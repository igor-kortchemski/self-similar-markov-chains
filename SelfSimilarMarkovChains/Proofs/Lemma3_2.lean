/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.SectionStatements
public import SelfSimilarMarkovChains.Bridges.GridClock
public import SelfSimilarMarkovChains.Bridges.PoissonCounts
public import SelfSimilarMarkovChains.Proofs.ChainBasic

/-!
# Helpers for the proof of Lemma 3.2

The time-changed process is the embedded lattice chain read at the counting process of its unit
exponential clocks. The pair formed by the chain and the counts has the same law on both sides.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains.Lemma3_2

/-- The path `x` read at the indices `k`, divided by `n`. -/
noncomputable def sample {ι : Type*} (n : ℕ+) (q : (ℕ → ℕ+) × (ι → ℕ)) (t : ι) : ℝ :=
  (q.1 (q.2 t) : ℝ) / n

/-- Reading a path at a vector of indices is jointly measurable. -/
theorem measurable_sample {ι : Type*} (n : ℕ+) : Measurable (sample (ι := ι) n) := by
  apply Measurable.of_eval
  intro t
  have heval : Measurable (fun q : (ℕ → ℕ+) × ℕ => q.1 q.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have hpair : Measurable (fun q : (ℕ → ℕ+) × (ι → ℕ) => (q.1, q.2 t)) :=
    measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
  exact (measurable_of_countable (fun j : ℕ+ => (j : ℝ) / n)).comp (heval.comp hpair)

/-- The law of a path read at independent indices depends only on the two marginal laws. -/
theorem map_sample_eq {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ+)
    {X : Ω → ℕ → ℕ+} {K : Ω → ι → ℕ} {Y : Ω' → ℕ → ℕ+} {M : Ω' → ι → ℕ}
    (hX : Measurable X) (hK : Measurable K) (hY : Measurable Y) (hM : Measurable M)
    (hXK : IndepFun X K μ) (hYM : IndepFun Y M ν)
    (hpath : μ.map X = ν.map Y) (hcount : μ.map K = ν.map M) :
    μ.map (fun ω => sample n (X ω, K ω)) = ν.map (fun ω => sample n (Y ω, M ω)) := by
  have hjoint : μ.map (fun ω => (X ω, K ω)) = ν.map (fun ω => (Y ω, M ω)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hK.aemeasurable).mp hXK,
      (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hM.aemeasurable).mp hYM,
      hpath, hcount]
  have h := congrArg (Measure.map (sample n)) hjoint
  rwa [Measure.map_map (measurable_sample n) (hX.prodMk hK),
    Measure.map_map (measurable_sample n) (hY.prodMk hM)] at h

/-- Almost surely, for every time, the time-changed process is finite and its exponential is the
embedded chain read at the exponential count, divided by `n`. -/
theorem ae_timeChange_eq_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} {n : ℕ+} {J : ℕ → Ω → ℕ+} {E : ℕ → Ω → ℝ}
    {L : ℝ≥0 → Ω → EReal} (h : GridClock.Source p a n J E L μ) (ha : IsScale γ a) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      L (timeChange a n (fun s => L s ω) t) ω ≠ ⊤ ∧
      Real.exp (L (timeChange a n (fun s => L s ω) t) ω).toReal =
        (J (expCount (fun k => E k ω) (a n * t)) ω : ℝ) / n := by
  filter_upwards [h.timeChange_exp ha,
    ae_goodGaps h.measurable_clock h.indep_clock h.clock_law] with ω hω hgood t
  have ht : 0 ≤ a n * (t : ℝ) := mul_nonneg (ha.pos n n.pos).le t.2
  obtain ⟨hleft, hright⟩ := (expCount_eq_iff hgood ht _).mp rfl
  exact ⟨(hω t).1, (hω t).2 _ hleft hright⟩

/-- The full statement of Lemma 3.2. -/
theorem lemma3_2_proof {p : ℕ+ → PMF ℕ+} {a : ℕ → ℝ} {γ : ℝ} : Lemma3_2 p a γ := by
  intro ha n Θ Θ' _ _ P P' _ _ X N L hX hN hXN hL
  obtain ⟨J, E, h⟩ := hL.grid_source
  have hJ : IsChain p n J P' := h.chain_of_pos fun j => ha.pos j j.pos
  have hae := ae_timeChange_eq_count h ha
  refine ⟨hae.mono fun ω hω t => (hω t).1, fun I => ?_⟩
  let count (z : ℕ → ℝ) (t : I) : ℕ := expCount z (a n * (t : ℝ≥0))
  have hcount : Measurable count := Measurable.of_eval fun t =>
    measurable_expCount.comp (measurable_id.prodMk measurable_const)
  have hrestrict : Measurable (fun (x : ℝ≥0 → ℕ) (t : I) => x t) :=
    Measurable.of_eval fun t => measurable_pi_apply (t : ℝ≥0)
  have hlaw := map_sample_eq (μ := P) (ν := P') n
    (X := fun ω k => X k ω) (K := fun ω (t : I) => N t ω)
    (Y := fun ω k => J k ω) (M := fun ω => count fun k => E k ω)
    (Measurable.of_eval hX.measurable) (Measurable.of_eval fun t => hN.measurable t)
    (Measurable.of_eval hJ.measurable) (hcount.comp (Measurable.of_eval h.measurable_clock))
    (hXN.comp measurable_id hrestrict) (h.indep.comp measurable_id hcount)
    (ChainBasic.IsChain.map_eq_map hX hJ)
    (map_expCount_eq_of_isPoissonProcess h.measurable_clock h.indep_clock h.clock_law
      (ha.pos n n.pos) hN I).symm
  refine Eq.trans hlaw (Measure.map_congr ?_)
  filter_upwards [hae] with ω hω
  funext t
  exact (hω t).2.symm

end SelfSimilarMarkovChains.Lemma3_2
