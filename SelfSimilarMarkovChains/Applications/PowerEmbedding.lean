/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import SelfSimilarMarkovChains.MainStatements
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.PNat.Find

/-!
# Embedding a positive-integer Markov chain by a power
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace SelfSimilarMarkovChains

/-- The positive-integer part of `j ^ d`, with a positive fallback for arbitrary real `d`. -/
noncomputable def powerEmbed (d : ℝ) (j : ℕ+) : ℕ+ :=
  ⟨max 1 ⌊(j : ℝ) ^ d⌋₊, by simp⟩

/-- The least positive integer whose power embedding is at least `N`, with fallback `1`. -/
noncomputable def powerIndex (d : ℝ) (N : ℕ+) : ℕ+ := by
  classical
  exact if h : ∃ j : ℕ+, N ≤ powerEmbed d j then PNat.find h else 1

/-- The image of `k` used to transport the row indexed by `powerIndex d N` to `N`. -/
noncomputable def powerDestination (d : ℝ) (N k : ℕ+) : ℕ+ :=
  ⟨max 1 ⌈(N : ℝ) * powerEmbed d k / powerEmbed d (powerIndex d N)⌉₊, by simp⟩

/-- The transition kernel transported from `powerIndex d N` by `powerDestination d N`. -/
noncomputable def embeddedPMF (d : ℝ) (p : ℕ+ → PMF ℕ+) (N : ℕ+) : PMF ℕ+ :=
  (p (powerIndex d N)).map (powerDestination d N)

/-- The scale associated with the inverse power embedding, extended by zero at zero. -/
noncomputable def powerScale (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => powerIndex d (Nat.succPNat n)

private lemma powerEmbed_val_eq_floor {d : ℝ} (hd : 1 < d) (j : ℕ+) :
    (powerEmbed d j : ℕ) = ⌊(j : ℝ) ^ d⌋₊ := by
  change max 1 _ = _
  rw [max_eq_right]
  exact (Nat.one_le_floor_iff _).2 (Real.one_le_rpow (by
    have hj : 1 ≤ (j : ℕ) := j.property
    exact_mod_cast hj) (zero_le_one.trans hd.le))



private lemma powerEmbed_cast {d : ℝ} (hd : 1 < d) (j : ℕ+) :
    (powerEmbed d j : ℝ) = ⌊(j : ℝ) ^ d⌋₊ := by
  exact_mod_cast powerEmbed_val_eq_floor hd j

/-- The power embedding of one is one. -/
theorem powerEmbed_one {d : ℝ} (hd : 1 < d) : powerEmbed d 1 = 1 := by
  apply PNat.coe_injective
  rw [powerEmbed_val_eq_floor hd]
  simp

private lemma rpow_succ_gap {d x : ℝ} (hd : 1 < d) (hx : 1 ≤ x) :
    x ^ d + 1 ≤ (x + 1) ^ d := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hdx : 0 ≤ d - 1 := sub_nonneg.mpr hd.le
  have hbern := one_add_mul_self_le_rpow_one_add
    (s := x⁻¹) ((by norm_num : (-1 : ℝ) ≤ 0).trans (inv_nonneg.mpr hx0.le)) (p := d) hd.le
  have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hx0.le d)
  have hident : x ^ d * (1 + d * x⁻¹) = x ^ d + d * x ^ (d - 1) := by
    rw [mul_add, mul_one, Real.rpow_sub_one hx0.ne']
    field_simp
  rw [hident] at hmul
  calc
    x ^ d + 1 ≤ x ^ d + d * x ^ (d - 1) := by
      gcongr
      nth_rewrite 1 [← one_mul (1 : ℝ)]
      exact mul_le_mul hd.le (Real.one_le_rpow hx hdx) (by positivity) (by positivity)
    _ ≤ x ^ d * (1 + x⁻¹) ^ d := hmul
    _ = (x + 1) ^ d := by
      rw [← Real.mul_rpow hx0.le (by positivity)]
      congr 1
      field_simp

/-- The power embedding is strictly increasing for exponents greater than one. -/
theorem powerEmbed_strictMono {d : ℝ} (hd : 1 < d) : StrictMono (powerEmbed d) := by
  intro j k hjk
  rw [← PNat.coe_lt_coe, powerEmbed_val_eq_floor hd, powerEmbed_val_eq_floor hd]
  have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
  have hgap : (j : ℝ) ^ d + 1 ≤ (k : ℝ) ^ d :=
    (rpow_succ_gap hd (by exact_mod_cast (show 1 ≤ (j : ℕ) from j.property))).trans
      (Real.rpow_le_rpow (by positivity) hjk' (zero_le_one.trans hd.le))
  have hfloor : ⌊(j : ℝ) ^ d⌋₊ + 1 ≤ ⌊(k : ℝ) ^ d⌋₊ := by
    apply Nat.le_floor
    calc
      ((⌊(j : ℝ) ^ d⌋₊ + 1 : ℕ) : ℝ) = (⌊(j : ℝ) ^ d⌋₊ : ℝ) + 1 := by
        norm_num
      _ ≤ (j : ℝ) ^ d + 1 := by
        have h := Nat.floor_le (a := (j : ℝ) ^ d) (Real.rpow_nonneg (by positivity) d)
        linarith
      _ ≤ (k : ℝ) ^ d := hgap
  omega

/-- The power embedding is monotone for exponents greater than one. -/
theorem powerEmbed_mono {d : ℝ} (hd : 1 < d) : Monotone (powerEmbed d) :=
  (powerEmbed_strictMono hd).monotone

private lemma self_le_powerEmbed {d : ℝ} (hd : 1 < d) (j : ℕ+) : j ≤ powerEmbed d j := by
  rw [← PNat.coe_le_coe, powerEmbed_val_eq_floor hd]
  apply Nat.le_floor
  calc
    (j : ℝ) = (j : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (j : ℝ) ^ d := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ (j : ℕ) from j.property)) hd.le

private lemma powerIndex_exists {d : ℝ} (hd : 1 < d) (N : ℕ+) :
    ∃ j : ℕ+, N ≤ powerEmbed d j :=
  ⟨N, (self_le_powerEmbed hd N).trans' (le_refl N)⟩

/-- The embedded value at the inverse power index dominates the original state. -/
theorem le_powerEmbed_powerIndex {d : ℝ} (hd : 1 < d) (N : ℕ+) :
    N ≤ powerEmbed d (powerIndex d N) := by
  classical
  rw [powerIndex, dite_eq_left (powerIndex_exists hd N)]
  exact PNat.find_spec (powerIndex_exists hd N)

/-- The inverse power index is the least index satisfying its defining inequality. -/
theorem powerIndex_le {d : ℝ} (hd : 1 < d) {N j : ℕ+}
    (h : N ≤ powerEmbed d j) : powerIndex d N ≤ j := by
  classical
  rw [powerIndex, dite_eq_left (powerIndex_exists hd N)]
  exact PNat.find_min' (powerIndex_exists hd N) h

/-- Applying the inverse power index to an embedded state recovers the index. -/
theorem powerIndex_powerEmbed {d : ℝ} (hd : 1 < d) (j : ℕ+) :
    powerIndex d (powerEmbed d j) = j := by
  apply le_antisymm
  · exact powerIndex_le hd (le_refl _)
  · exact (powerEmbed_strictMono hd).le_iff_le.mp (le_powerEmbed_powerIndex hd _)

/-- The inverse power index is monotone. -/
theorem powerIndex_mono {d : ℝ} (hd : 1 < d) : Monotone (powerIndex d) := by
  intro M N hMN
  exact powerIndex_le hd (hMN.trans (le_powerEmbed_powerIndex hd N))

/-- The inverse power index of one is one. -/
theorem powerIndex_one {d : ℝ} (hd : 1 < d) : powerIndex d 1 = 1 := by
  simpa only [powerEmbed_one hd] using powerIndex_powerEmbed hd 1

private lemma powerDestination_val_eq_ceil (d : ℝ) (N k : ℕ+) :
    (powerDestination d N k : ℕ) =
      ⌈(N : ℝ) * powerEmbed d k / powerEmbed d (powerIndex d N)⌉₊ := by
  change max 1 _ = _
  rw [max_eq_right]
  exact Nat.one_le_ceil_iff.2 (by positivity)

private lemma powerDestination_cast (d : ℝ) (N k : ℕ+) :
    (powerDestination d N k : ℝ) =
      ⌈(N : ℝ) * powerEmbed d k / powerEmbed d (powerIndex d N)⌉₊ := by
  exact_mod_cast powerDestination_val_eq_ceil d N k

/-- Transport from an embedded starting state is just the original power embedding. -/
theorem powerDestination_embed {d : ℝ} (hd : 1 < d) (j k : ℕ+) :
    powerDestination d (powerEmbed d j) k = powerEmbed d k := by
  apply PNat.coe_injective
  rw [powerDestination_val_eq_ceil, powerIndex_powerEmbed hd]
  have hj : (powerEmbed d j : ℝ) ≠ 0 := by positivity
  field_simp
  exact Nat.ceil_natCast _

/-- Transport sends the inverse power index back to the starting state. -/
theorem powerDestination_index {d : ℝ} (_hd : 1 < d) (N : ℕ+) :
    powerDestination d N (powerIndex d N) = N := by
  apply PNat.coe_injective
  rw [powerDestination_val_eq_ceil]
  have hj : (powerEmbed d (powerIndex d N) : ℝ) ≠ 0 := by positivity
  field_simp
  exact Nat.ceil_natCast _

/-- Transport preserves the state one. -/
theorem powerDestination_one {d : ℝ} (hd : 1 < d) (N : ℕ+) :
    powerDestination d N 1 = 1 := by
  apply PNat.coe_injective
  rw [powerDestination_val_eq_ceil, powerEmbed_one hd]
  apply (Nat.ceil_eq_iff one_ne_zero).2
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hj : (0 : ℝ) < powerEmbed d (powerIndex d N) := by positivity
  norm_num only [PNat.val_ofNat, Nat.cast_one, mul_one, Nat.sub_self, Nat.cast_zero]
  exact ⟨div_pos hN hj, (div_le_one hj).2 (by exact_mod_cast le_powerEmbed_powerIndex hd N)⟩

/-- Transport is monotone in its second argument. -/
theorem powerDestination_mono {d : ℝ} (hd : 1 < d) (N : ℕ+) :
    Monotone (powerDestination d N) := by
  intro k l hkl
  rw [← PNat.coe_le_coe, powerDestination_val_eq_ceil, powerDestination_val_eq_ceil]
  apply Nat.ceil_mono
  have h := powerEmbed_mono hd hkl
  have hreal : (powerEmbed d k : ℝ) ≤ powerEmbed d l := by exact_mod_cast h
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ N by positivity)) (by positivity)

/-- The embedded transition row at an embedded state is the image of the original row. -/
theorem embeddedPMF_powerEmbed {d : ℝ} (hd : 1 < d) (p : ℕ+ → PMF ℕ+) (j : ℕ+) :
    embeddedPMF d p (powerEmbed d j) = (p j).map (powerEmbed d) := by
  unfold embeddedPMF
  rw [powerIndex_powerEmbed hd]
  congr 1
  funext k
  exact powerDestination_embed hd j k

/-- Uniform lower and upper bounds for transport, after rescaling by the starting state. -/
theorem powerDestination_div_bounds {d : ℝ} (_hd : 1 < d) (N k : ℕ+) :
    0 ≤ (powerDestination d N k : ℝ) / N -
        powerEmbed d k / powerEmbed d (powerIndex d N) ∧
      (powerDestination d N k : ℝ) / N -
        powerEmbed d k / powerEmbed d (powerIndex d N) ≤ 1 / N := by
  let x : ℝ := (N : ℝ) * powerEmbed d k / powerEmbed d (powerIndex d N)
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hx : 0 ≤ x := by positivity
  have hlo : x ≤ (powerDestination d N k : ℝ) := by
    rw [powerDestination_cast]
    exact Nat.le_ceil x
  have hhi : (powerDestination d N k : ℝ) < x + 1 := by
    rw [powerDestination_cast]
    exact Nat.ceil_lt_add_one hx
  have hxdiv : x / N = powerEmbed d k / powerEmbed d (powerIndex d N) := by
    dsimp [x]
    field_simp
  rw [← hxdiv]
  constructor
  · exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right hN).2 hlo)
  · have h := (div_le_div_iff_of_pos_right hN).2 hhi.le
    have hid : (x + 1) / N = x / N + 1 / N := by ring
    rw [hid] at h
    linarith

private lemma powerEmbed_le_one_iff {d : ℝ} (hd : 1 < d) (j : ℕ+) :
    powerEmbed d j ≤ 1 ↔ j ≤ 1 := by
  rw [le_one_iff_eq_one, le_one_iff_eq_one]
  constructor
  · intro h
    exact (powerEmbed_strictMono hd).injective (h.trans (powerEmbed_one hd).symm)
  · rintro rfl
    exact powerEmbed_one hd

/-- The power embedding preserves the strict return time to level one. -/
theorem returnTime_powerEmbed {Ω : Type*} {d : ℝ} (hd : 1 < d)
    (X : ℕ → Ω → ℕ+) (ω : Ω) :
    returnTime (fun k ω => powerEmbed d (X k ω)) 1 ω = returnTime X 1 ω := by
  unfold returnTime
  simp only [powerEmbed_le_one_iff hd]

/-- Stopping at level one commutes with the power embedding. -/
theorem stoppedChain_powerEmbed {Ω : Type*} {d : ℝ} (hd : 1 < d)
    (X : ℕ → Ω → ℕ+) (k : ℕ) (ω : Ω) :
    stoppedChain (fun k ω => powerEmbed d (X k ω)) 1 k ω =
      powerEmbed d (stoppedChain X 1 k ω) := by
  unfold stoppedChain
  rw [returnTime_powerEmbed hd]

/-- Accessibility at one transports along paths with coherent transported rows. -/
theorem accessible_embedded_at {d : ℝ} (hd : 1 < d) {p : ℕ+ → PMF ℕ+} {N : ℕ+}
    (h : Accessible p 1)
    (hrow : ∀ k, embeddedPMF d p (powerDestination d N k) =
      (p k).map (powerDestination d N)) :
    ∃ (k : ℕ) (x : ℕ → ℕ+), x 0 = N ∧ x k ≤ 1 ∧
      ∀ i < k, embeddedPMF d p (x i) (x (i + 1)) ≠ 0 := by
  obtain ⟨k, x, hx0, hxk, hstep⟩ := h (powerIndex d N)
  refine ⟨k, fun i => powerDestination d N (x i), ?_, ?_, ?_⟩
  · change powerDestination d N (x 0) = N
    rw [hx0]
    exact powerDestination_index hd N
  · rw [le_one_iff_eq_one]
    change powerDestination d N (x k) = 1
    have hxk' : x k = 1 := le_one_iff_eq_one.mp hxk
    rw [hxk']
    exact powerDestination_one hd N
  · intro i hi
    change embeddedPMF d p (powerDestination d N (x i))
      (powerDestination d N (x (i + 1))) ≠ 0
    rw [hrow, PMF.map_apply]
    intro hzero
    have hterm := ENNReal.tsum_eq_zero.mp hzero (x (i + 1))
    rw [ite_eq_left rfl] at hterm
    exact hstep i hi hterm

/-- Accessibility at one holds from every embedded starting state after transport. -/
theorem accessible_embedded_powerEmbed {d : ℝ} (hd : 1 < d) {p : ℕ+ → PMF ℕ+}
    (h : Accessible p 1) (n : ℕ+) :
    ∃ (k : ℕ) (x : ℕ → ℕ+), x 0 = powerEmbed d n ∧ x k ≤ 1 ∧
      ∀ i < k, embeddedPMF d p (x i) (x (i + 1)) ≠ 0 := by
  apply accessible_embedded_at hd h
  intro j
  rw [powerDestination_embed hd, embeddedPMF_powerEmbed hd]
  congr 1
  funext k
  exact (powerDestination_embed hd n k).symm

private lemma embeddedPMF_powerEmbed_apply {d : ℝ} (hd : 1 < d)
    (p : ℕ+ → PMF ℕ+) (j l : ℕ+) :
    embeddedPMF d p (powerEmbed d j) (powerEmbed d l) = p j l := by
  rw [embeddedPMF_powerEmbed hd, PMF.map_apply]
  have hF := (powerEmbed_strictMono hd).injective
  simp only [hF.eq_iff]
  simp

private lemma embeddedPMF_powerEmbed_eq_zero {d : ℝ} (hd : 1 < d)
    (p : ℕ+ → PMF ℕ+) (j M : ℕ+) (hM : ∀ l, powerEmbed d l ≠ M) :
    embeddedPMF d p (powerEmbed d j) M = 0 := by
  rw [embeddedPMF_powerEmbed hd, PMF.map_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro l
  rw [ite_eq_right (hM l).symm]

/-- The image of a Markov chain by the power embedding has the transported transition laws. -/
theorem IsChain.powerEmbed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ+ → PMF ℕ+} {n : ℕ+} {X : ℕ → Ω → ℕ+} {d : ℝ}
    (hd : 1 < d) (hX : IsChain p n X μ) :
    IsChain (embeddedPMF d p) (powerEmbed d n)
      (fun k ω => powerEmbed d (X k ω)) μ := by
  let F : ℕ+ → ℕ+ := SelfSimilarMarkovChains.powerEmbed d
  have hF : Function.Injective F := (powerEmbed_strictMono hd).injective
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (measurable_of_countable F).comp (hX.measurable k)
  · filter_upwards [hX.start] with ω hω
    exact congrArg F hω
  · intro k x
    let z : ℕ → ℕ+ := fun i => powerIndex d (x i)
    have hcylinder_zero {m i : ℕ} (hi : i ≤ m) (hb : F (z i) ≠ x i) :
        μ {ω | ∀ j ≤ m, F (X j ω) = x j} = 0 := by
      have hempty : {ω | ∀ j ≤ m, F (X j ω) = x j} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        apply hb
        calc
          F (z i) = F (X i ω) := congrArg F (by
            dsimp [z]
            rw [← hω i hi, powerIndex_powerEmbed hd])
          _ = x i := hω i hi
      rw [hempty]
      exact measure_empty
    by_cases hfull : ∀ i ≤ k + 1, F (z i) = x i
    · have hpre : ∀ i ≤ k, F (z i) = x i := fun i hi => hfull i (hi.trans (Nat.le_succ k))
      have hsucc : {ω | ∀ i ≤ k + 1, F (X i ω) = x i} =
          {ω | ∀ i ≤ k + 1, X i ω = z i} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h i hi
          apply hF
          rw [hfull i hi]
          exact h i hi
        · intro h i hi
          rw [h i hi, hfull i hi]
      have hprev : {ω | ∀ i ≤ k, F (X i ω) = x i} =
          {ω | ∀ i ≤ k, X i ω = z i} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h i hi
          apply hF
          rw [hpre i hi]
          exact h i hi
        · intro h i hi
          rw [h i hi, hpre i hi]
      change μ {ω | ∀ i ≤ k + 1, F (X i ω) = x i} =
        μ {ω | ∀ i ≤ k, F (X i ω) = x i} * embeddedPMF d p (x k) (x (k + 1))
      rw [hsucc, hprev, hX.step k z, ← hfull k (Nat.le_succ k),
        ← hfull (k + 1) (le_refl (k + 1)), embeddedPMF_powerEmbed_apply hd]
    · by_cases hpre : ∀ i ≤ k, F (z i) = x i
      · have hb : F (z (k + 1)) ≠ x (k + 1) := by
          intro hb
          apply hfull
          intro i hi
          by_cases hik : i ≤ k
          · exact hpre i hik
          · have hik' : i = k + 1 := by omega
            simpa only [hik'] using hb
        have hzero := hcylinder_zero (m := k + 1) (i := k + 1) (le_refl _) hb
        have hprob : embeddedPMF d p (x k) (x (k + 1)) = 0 := by
          rw [← hpre k (le_refl k)]
          apply embeddedPMF_powerEmbed_eq_zero hd
          intro l hl
          apply hb
          dsimp [z]
          rw [← hl, powerIndex_powerEmbed hd]
        change μ {ω | ∀ i ≤ k + 1, F (X i ω) = x i} =
          μ {ω | ∀ i ≤ k, F (X i ω) = x i} * embeddedPMF d p (x k) (x (k + 1))
        rw [hzero, hprob, mul_zero]
      · push Not at hpre
        obtain ⟨i, hi, hb⟩ := hpre
        have hzeroPrev := hcylinder_zero (m := k) hi hb
        have hzeroNext := hcylinder_zero (m := k + 1) (hi.trans (Nat.le_succ k)) hb
        change μ {ω | ∀ i ≤ k + 1, F (X i ω) = x i} =
          μ {ω | ∀ i ≤ k, F (X i ω) = x i} * embeddedPMF d p (x k) (x (k + 1))
        rw [hzeroPrev, hzeroNext, zero_mul]

private lemma powerEmbed_le_rpow {d : ℝ} (hd : 1 < d) (j : ℕ+) :
    (powerEmbed d j : ℝ) ≤ (j : ℝ) ^ d := by
  rw [powerEmbed_cast hd]
  exact Nat.floor_le (Real.rpow_nonneg (by positivity) d)

private lemma rpow_lt_powerEmbed_add_one {d : ℝ} (hd : 1 < d) (j : ℕ+) :
    (j : ℝ) ^ d < (powerEmbed d j : ℝ) + 1 := by
  rw [powerEmbed_cast hd]
  exact Nat.lt_floor_add_one _

private lemma rpow_inv_rpow {x d : ℝ} (hx : 0 ≤ x) (hd : d ≠ 0) :
    (x ^ (1 / d)) ^ d = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hd, Real.rpow_one]

private lemma rpow_rpow_inv {x d : ℝ} (hx : 0 ≤ x) (hd : d ≠ 0) :
    (x ^ d) ^ (1 / d) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hd, Real.rpow_one]

/-- The inverse power index is at least the exact real inverse. -/
theorem rpow_inv_le_powerIndex {d : ℝ} (hd : 1 < d) (N : ℕ+) :
    (N : ℝ) ^ (1 / d) ≤ powerIndex d N := by
  have hN : (N : ℝ) ≤ (powerIndex d N : ℝ) ^ d :=
    (show (N : ℝ) ≤ (powerEmbed d (powerIndex d N) : ℝ) by
      exact_mod_cast le_powerEmbed_powerIndex hd N).trans
      (powerEmbed_le_rpow hd (powerIndex d N))
  calc
    (N : ℝ) ^ (1 / d) ≤ ((powerIndex d N : ℝ) ^ d) ^ (1 / d) :=
      Real.rpow_le_rpow (by positivity) hN (by positivity)
    _ = powerIndex d N := rpow_rpow_inv (by positivity) (by positivity)

/-- The inverse power index exceeds the exact real inverse by less than one. -/
theorem powerIndex_lt_rpow_inv_add_one {d : ℝ} (hd : 1 < d) (N : ℕ+) :
    (powerIndex d N : ℝ) < (N : ℝ) ^ (1 / d) + 1 := by
  by_cases hJ : powerIndex d N = 1
  · have hN : (N : ℝ) ≤ 1 := by
      have h := le_powerEmbed_powerIndex hd N
      rw [hJ, powerEmbed_one hd] at h
      exact_mod_cast h
    have hx : (N : ℝ) ^ (1 / d) ≤ (1 : ℝ) ^ (1 / d) :=
      Real.rpow_le_rpow (by positivity) hN (by positivity)
    rw [Real.one_rpow] at hx
    rw [hJ]
    norm_num only [Nat.cast_one, PNat.val_ofNat]
    have hx0 : 0 < (N : ℝ) ^ (1 / d) := Real.rpow_pos_of_pos (by positivity) _
    linarith
  · let m : ℕ+ := ⟨(powerIndex d N : ℕ) - 1, by
      have h1 : 1 < (powerIndex d N : ℕ) := by
        exact_mod_cast (lt_of_le_of_ne one_le (Ne.symm hJ))
      omega⟩
    have hmJ : (m : ℕ) + 1 = (powerIndex d N : ℕ) := by
      have h1 : 1 < (powerIndex d N : ℕ) := by
        exact_mod_cast (lt_of_le_of_ne one_le (Ne.symm hJ))
      dsimp [m]
      omega
    have hm : m < powerIndex d N := by
      rw [← PNat.coe_lt_coe]
      omega
    have hnot : ¬ N ≤ powerEmbed d m := by
      intro h
      exact (not_le_of_gt hm) (powerIndex_le hd h)
    have hmpow : (m : ℝ) ^ d < (N : ℝ) := by
      by_contra! h
      apply hnot
      rw [← PNat.coe_le_coe, powerEmbed_val_eq_floor hd]
      exact Nat.le_floor h
    have hmx : (m : ℝ) < (N : ℝ) ^ (1 / d) := by
      apply (Real.rpow_lt_rpow_iff (by positivity)
        (Real.rpow_nonneg (by positivity) (1 / d)) (by positivity)).mp
      rw [rpow_inv_rpow (by positivity) (by positivity)]
      exact hmpow
    have hJcoe : (powerIndex d N : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hmJ.symm
    rw [hJcoe]
    linarith

private lemma tendsto_pnat_coe_atTop :
    Tendsto (fun j : ℕ+ => (j : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (Nat.succPNat n)] with j hj
  have hj' : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
  linarith

/-- The integer-part normalization is asymptotic to the exact real power. -/
theorem tendsto_powerEmbed_div_rpow {d : ℝ} (hd : 1 < d) :
    Tendsto (fun j : ℕ+ => (powerEmbed d j : ℝ) / (j : ℝ) ^ d) atTop (𝓝 1) := by
  have hpow : Tendsto (fun j : ℕ+ => (j : ℝ) ^ d) atTop atTop :=
    (tendsto_rpow_atTop (zero_lt_one.trans hd)).comp tendsto_pnat_coe_atTop
  have hinv : Tendsto (fun j : ℕ+ => ((j : ℝ) ^ d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hlo : Tendsto (fun j : ℕ+ => 1 - 1 / (j : ℝ) ^ d) atTop (𝓝 1) := by
    simpa only [one_div, sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards with j
    have hj : 0 < (j : ℝ) ^ d := Real.rpow_pos_of_pos (by positivity) d
    have h := rpow_lt_powerEmbed_add_one hd j
    apply (le_div_iff₀ hj).2
    have hid : (1 - 1 / (j : ℝ) ^ d) * (j : ℝ) ^ d = (j : ℝ) ^ d - 1 := by
      field_simp
    rw [hid]
    linarith
  · filter_upwards with j
    exact (div_le_one (Real.rpow_pos_of_pos (by positivity) d)).2 (powerEmbed_le_rpow hd j)

/-- The inverse power index is asymptotic to the exact real inverse. -/
theorem tendsto_powerIndex_div_rpow {d : ℝ} (hd : 1 < d) :
    Tendsto (fun N : ℕ+ => (powerIndex d N : ℝ) / (N : ℝ) ^ (1 / d)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / d)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_pnat_coe_atTop
  have hinv : Tendsto (fun N : ℕ+ => ((N : ℝ) ^ (1 / d))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hhi : Tendsto (fun N : ℕ+ => 1 + 1 / (N : ℝ) ^ (1 / d)) atTop (𝓝 1) := by
    simpa only [one_div, add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
  · filter_upwards with N
    have hN : 0 < (N : ℝ) ^ (1 / d) := Real.rpow_pos_of_pos (by positivity) (1 / d)
    exact (le_div_iff₀ hN).2 (by simpa using rpow_inv_le_powerIndex hd N)
  · filter_upwards with N
    have hN : 0 < (N : ℝ) ^ (1 / d) := Real.rpow_pos_of_pos (by positivity) (1 / d)
    apply (div_le_iff₀ hN).2
    have h := (powerIndex_lt_rpow_inv_add_one hd N).le
    have hid : (1 + 1 / (N : ℝ) ^ (1 / d)) * (N : ℝ) ^ (1 / d) =
        (N : ℝ) ^ (1 / d) + 1 := by field_simp
    rw [hid]
    exact h

private lemma tendsto_succPNat_atTop : Tendsto Nat.succPNat atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b : ℕ)] with n hn
  rw [← PNat.coe_le_coe]
  change (b : ℕ) ≤ n + 1
  omega

private lemma tendsto_succPNat_pred_atTop :
    Tendsto (fun n : ℕ => Nat.succPNat (n - 1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((b : ℕ) + 1)] with n hn
  rw [← PNat.coe_le_coe]
  change (b : ℕ) ≤ n - 1 + 1
  omega

private lemma tendsto_powerScale_div_rpow {d : ℝ} (hd : 1 < d) :
    Tendsto (fun n : ℕ => powerScale d n / (n : ℝ) ^ (1 / d)) atTop (𝓝 1) := by
  have h := (tendsto_powerIndex_div_rpow hd).comp tendsto_succPNat_pred_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Function.comp_apply, powerScale, Nat.succ_sub_one, Nat.succPNat_coe,
    Nat.cast_succ]

private lemma isScale_rpow {γ : ℝ} (hγ : 0 < γ) :
    IsScale γ (fun n : ℕ => (n : ℝ) ^ γ) := by
  refine ⟨hγ, ?_, ?_⟩
  · intro n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) γ
  · intro x hx
    have hfloor : Tendsto (fun n : ℕ => (⌊x * n⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 x) :=
      (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop
    have hpow := hfloor.rpow (tendsto_const_nhds (x := γ)) (Or.inl hx.ne')
    apply hpow.congr'
    filter_upwards with n
    exact Real.div_rpow (x := (⌊x * n⌋₊ : ℝ)) (y := (n : ℝ))
      (by positivity) (by positivity) γ

private lemma regularlyVarying_of_equivalent {a v : ℕ → ℝ} {γ : ℝ}
    (ha : IsScale γ a) (hv : ∀ n, 1 ≤ n → 0 < v n)
    (heq : Tendsto (fun n => v n / a n) atTop (𝓝 1)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => v ⌊x * n⌋₊ / v n) atTop (𝓝 (x ^ γ)) := by
  intro x hx
  have hm := tendsto_nat_floor_mul_atTop x hx
  have h := ((heq.comp hm).mul (ha.regularlyVarying x hx)).div heq one_ne_zero
  rw [one_mul, div_one] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn₁ hn₂
  change (v ⌊x * n⌋₊ / a ⌊x * n⌋₊ * (a ⌊x * n⌋₊ / a n)) / (v n / a n) = _
  field_simp [(ha.pos _ hn₁).ne', (ha.pos _ hn₂).ne', (hv n hn₂).ne']

/-- The inverse power index defines a scale of index `1 / d`. -/
theorem powerScale_isScale {d : ℝ} (hd : 1 < d) : IsScale (1 / d) (powerScale d) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 0 < (powerIndex d (Nat.succPNat m) : ℝ)
    exact_mod_cast (powerIndex d (Nat.succPNat m)).pos
  · apply regularlyVarying_of_equivalent (isScale_rpow (γ := 1 / d) (by positivity))
      (fun n hn => ?_) (tendsto_powerScale_div_rpow hd)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change 0 < (powerIndex d (Nat.succPNat m) : ℝ)
    exact_mod_cast (powerIndex d (Nat.succPNat m)).pos

/-- Uniform comparison of the rounded power ratio with the exact power ratio, with constant one. -/
theorem powerEmbed_div_sub_rpow_bound {d : ℝ} (hd : 1 < d) (N k : ℕ+) :
    |(powerEmbed d k : ℝ) / powerEmbed d (powerIndex d N) -
        ((k : ℝ) / powerIndex d N) ^ d| ≤
      1 / powerEmbed d (powerIndex d N) * (1 + ((k : ℝ) / powerIndex d N) ^ d) := by
  let j : ℕ+ := powerIndex d N
  let A : ℝ := powerEmbed d k
  let B : ℝ := powerEmbed d j
  let u : ℝ := (k : ℝ) ^ d
  let v : ℝ := (j : ℝ) ^ d
  let q : ℝ := u / v
  have hqpow : ((k : ℝ) / j) ^ d = q := by
    dsimp [q, u, v]
    exact Real.div_rpow (by positivity) (by positivity) d
  rw [hqpow]
  change |A / B - q| ≤ 1 / B * (1 + q)
  have hA0 : A ≤ u := powerEmbed_le_rpow hd k
  have hA1 : u < A + 1 := rpow_lt_powerEmbed_add_one hd k
  have hB0 : B ≤ v := powerEmbed_le_rpow hd j
  have hB1 : v < B + 1 := rpow_lt_powerEmbed_add_one hd j
  have hB : 0 < B := by dsimp [B]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hq : 0 ≤ q := div_nonneg hu hv.le
  have huq : u / v ≤ u / B := by
    apply (div_le_div_iff₀ hv hB).2
    exact mul_le_mul_of_nonneg_left hB0 hu
  have hlo : q - 1 / B ≤ A / B := by
    have h : (u - 1) / B ≤ A / B :=
      (div_le_div_iff_of_pos_right hB).2 (by linarith)
    have hid : (u - 1) / B = u / B - 1 / B := by ring
    rw [hid] at h
    dsimp [q] at *
    linarith
  have hhi : A / B - q ≤ q / B := by
    have hupper : A / B ≤ u / B := (div_le_div_iff_of_pos_right hB).2 hA0
    have hterm : q * (v - B) / B ≤ q / B := by
      apply (div_le_div_iff_of_pos_right hB).2
      have hmul : q * (v - B) ≤ q * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hq
      simpa using hmul
    have hid : u / B - q = q * (v - B) / B := by
      dsimp [q]
      field_simp
    linarith
  have hqB : 0 ≤ q / B := div_nonneg hq hB.le
  have h1B : 0 ≤ 1 / B := by positivity
  have habs : |A / B - q| ≤ 1 / B + q / B := abs_le.2 ⟨by linarith, by linarith⟩
  calc
    |A / B - q| ≤ 1 / B + q / B := habs
    _ = 1 / B * (1 + q) := by ring

end SelfSimilarMarkovChains
