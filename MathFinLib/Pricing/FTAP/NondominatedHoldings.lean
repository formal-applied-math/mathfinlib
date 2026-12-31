/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedSemistatic

/-!
# Universally measurable one-step holdings

For Borel continuation values, Borel cash and uniformly bounded Borel gains, a fixed candidate
holding fails at a history if some prior gives positive mass to its Borel violation section.
With an analytic prior graph that failure set is analytic. Cash slack allows the holdings to be
chosen from a countable dense sequence, so one can take the first feasible candidate in the
universal completion of the history σ-algebra.

## Main results

* `Nondominated.exists_universallyMeasurable_holding`: selects a holding with cash slack when an
  exact hedge exists in every fibre.
* `Nondominated.exists_universallyMeasurable_holding_of_upperExpectation_le`: obtains the same
  selection from the local dual threshold for a bounded Borel continuation.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §§3–4.
* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
  Case*][BertsekasShreve1978], §7.5.

## Tags

nondominated priors, superhedging, quasi-sure, measurable selection, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MathFinLib.Nondominated

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {𝒟 : Set (X × ProbabilityMeasure Ω)} {Y : X × Ω → F} {f : X × Ω → ℝ} {c : X → ℝ}

/-- If each history admits a holding that superhedges at its Borel cash level, then adding any
positive cash slack permits one universally measurable choice of holding. The holding depends only
on the history, and at each history the inequality holds almost surely under every allowed prior. -/
theorem exists_universallyMeasurable_holding
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : Measurable f) (hc : Measurable c)
    {M : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M)
    (hexact : ∀ a, Superhedges {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)) (fun ω ↦ f (a, ω)) (c a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq F
  let good (a : X) (n : ℕ) : Prop :=
    ∀ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 →
      ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (u n) (Y (a, ω))
  have hgood (n : ℕ) : MeasurableSet[universalCompletion X] {a | good a n} := by
    let B : Set (X × Ω) := {p | c p.1 + ε + inner ℝ (u n) (Y p) < f p}
    have hB : MeasurableSet B :=
      measurableSet_lt (((hc.comp measurable_fst).add measurable_const).add
        (hY.const_inner (𝕜 := ℝ))) hf
    let mass (p : X × ProbabilityMeasure Ω) : ℝ≥0∞ :=
      (p.2 : Measure Ω) {ω | (p.1, ω) ∈ B}
    have hmass : Measurable mass := by
      have hI : Measurable (B.indicator (1 : X × Ω → ℝ≥0∞)) := measurable_one.indicator hB
      have hEq (p : X × ProbabilityMeasure Ω) :
          (∫⁻ ω, B.indicator (1 : X × Ω → ℝ≥0∞) (p.1, ω) ∂(p.2 : Measure Ω)) = mass p := by
        change (∫⁻ ω, {ω | (p.1, ω) ∈ B}.indicator 1 ω ∂(p.2 : Measure Ω)) = _
        exact lintegral_indicator_one (measurable_prodMk_left hB)
      simpa only [hEq] using hI.lintegral_probabilityMeasure
    have hbad : IsMeasurableAnalytic {a | ∃ P : ProbabilityMeasure Ω,
        (a, P) ∈ 𝒟 ∧ 0 < mass (a, P)} :=
      (h𝒟.inter (measurableSet_lt measurable_const hmass).isMeasurableAnalytic).setOf_exists
    have hzero (a : X) (P : ProbabilityMeasure Ω) :
        (∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (u n) (Y (a, ω))) ↔
          mass (a, P) = 0 := by
      simp only [ae_iff, mass, B, mem_ofPred_eq, not_le]
    have heq : {a | good a n} =
        {a | ∃ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 ∧ 0 < mass (a, P)}ᶜ := by
      ext a
      change good a n ↔ ¬ ∃ P : ProbabilityMeasure Ω, (a, P) ∈ 𝒟 ∧ 0 < mass (a, P)
      constructor
      · rintro ha ⟨P, hP, hpos⟩
        exact (ne_of_gt hpos) ((hzero a P).1 (ha P hP))
      · intro ha P hP
        exact (hzero a P).2 (nonpos_iff_eq_zero.1 (not_lt.1 fun hpos ↦ ha ⟨P, hP, hpos⟩))
    rw [heq]
    exact hbad.measurableSet_universalCompletion.compl
  have hsome (a : X) : ∃ n, good a n := by
    obtain ⟨θ, hθ⟩ := hexact a
    let K := max M 1
    have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
    have hYK (p : X × Ω) : ‖Y p‖ ≤ K := (hM p).trans (le_max_left _ _)
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 hu θ (ε / K) (div_pos hε hK)
    have hd : ‖θ - u n‖ * K < ε :=
      (lt_div_iff₀ hK).mp (by simpa only [dist_eq_norm] using hn)
    refine ⟨n, fun P hP ↦ ?_⟩
    filter_upwards [hθ P hP] with ω hω
    have hi : inner ℝ (θ - u n) (Y (a, ω)) < ε := calc
      inner ℝ (θ - u n) (Y (a, ω)) ≤ ‖θ - u n‖ * ‖Y (a, ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖θ - u n‖ * K := mul_le_mul_of_nonneg_left (hYK _) (norm_nonneg _)
      _ < ε := hd
    rw [inner_sub_left] at hi
    linarith only [hω, hi]
  have hindex : Measurable[universalCompletion X] fun a ↦ Nat.find (hsome a) :=
    @measurable_find X (universalCompletion X) good _ hsome hgood
  exact ⟨fun a ↦ u (Nat.find (hsome a)), (measurable_of_countable u).comp hindex,
    fun a ↦ Nat.find_spec (hsome a)⟩

/-- In nonempty, directed, arbitrage-free fibres, the upper expectation bound at a Borel cash
level supplies an exact fibrewise hedge for a bounded Borel continuation. Adding positive slack
then gives a universally measurable holding for all histories at once. -/
theorem exists_universallyMeasurable_holding_of_upperExpectation_le
    (h𝒟 : IsMeasurableAnalytic 𝒟) (hY : Measurable Y) (hf : Measurable f) (hc : Measurable c)
    {M C : ℝ} (hM : ∀ p, ‖Y p‖ ≤ M) (hC : ∀ p, |f p| ≤ C)
    (hne : ∀ a, ({P | (a, P) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {P | (a, P) ∈ 𝒟})
    (hNA : ∀ a, NoArbitrage {P | (a, P) ∈ 𝒟} (fun ω ↦ Y (a, ω)))
    (hvalue : ∀ a,
      upperExpectation (localPricingGraph 𝒟 Y) (fun p ↦ (f p : EReal)) a ≤ (c a : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → F, Measurable[universalCompletion X] H ∧
      ∀ a P, (a, P) ∈ 𝒟 →
        ∀ᵐ ω ∂(P : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y (a, ω)) :=
  exists_universallyMeasurable_holding h𝒟 hY hf hc hM (fun a ↦
    (superhedges_section_iff_upperExpectation_le hY hf a (hne a) (hdir a) (hNA a)
      (fun ω ↦ hC (a, ω))).2 (hvalue a)) hε

end MathFinLib.Nondominated
