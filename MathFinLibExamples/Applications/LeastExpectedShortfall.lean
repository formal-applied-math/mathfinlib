/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The least expected shortfall below a target

A fund has the capital `x` and wants the wealth `K` at the horizon, both in units of cash. It trades
finitely many assets at finitely many dates, in an arbitrage-free market on any probability space.
Which strategy has the least expected shortfall `E[(K - V)⁺]` of the terminal wealth `V`?

`exists_least_expected_shortfall` says that there is such a strategy, among all predictable ones,
those with an infinite expected shortfall included. The least value is positive exactly when
`x < K`: a fund that starts below its target cannot be sure to reach it.

The criterion is the utility `y ↦ min (y - K) 0`. It is concave and bounded above, but it is not
strictly increasing and has a kink at the target, so the strictly increasing utilities of the
one-period theorem and first-order conditions do not cover it. The theorem gives no formula for the
strategy, and it puts no lower bound on the wealth: the fund may run up a large debt in a few
states.

## What the library supplies

* `exists_isOptimalStrategy` for the existence of the strategy.
* `isOptimalStrategy_iff_lintegral` for the comparison with every predictable strategy.
* `predictablySuperhedges_const_iff_forall_integral_le`: a constant claim `K` is superhedged only
  from a capital of at least `K`.

## Source

The problem is illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.LeastExpectedShortfall

open MathFinLib MeasureTheory

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {S : ℕ → Ω → F} {T : ℕ}

/-- The expected shortfall below the target `K`, in `[0, ∞]`, of the capital `x` and the strategy
`φ`. -/
noncomputable def expectedShortfallBelow (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ) (K x : ℝ)
    (φ : ℕ → Ω → F) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (K - (x + martingaleTransform φ S T ω)) ∂P

/-- **Some strategy has the least expected shortfall below a target**, and the least value is
positive exactly when the capital is below the target. -/
theorem exists_least_expected_shortfall (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) (K x : ℝ) :
    ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      (∀ ψ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))) →
        expectedShortfallBelow P S T K x φ ≤ expectedShortfallBelow P S T K x ψ) ∧
      (0 < expectedShortfallBelow P S T K x φ ↔ x < K) := by
  have hu : ConcaveOn ℝ Set.univ fun y : ℝ ↦ min (y - K) 0 :=
    (((concaveOn_id convex_univ).add_const (-K)).inf (concaveOn_const 0 convex_univ)).congr
      fun y _ ↦ by simp [sub_eq_add_neg]
  have hB (y : ℝ) : min (y - K) 0 ≤ 0 := min_le_right _ _
  have hloss (y : ℝ) : ENNReal.ofReal (0 - min (y - K) 0) = ENNReal.ofReal (K - y) := by
    rcases le_total y K with h | h
    · rw [min_eq_left (sub_nonpos.2 h), zero_sub, neg_sub]
    · rw [min_eq_right (sub_nonneg.2 h), sub_zero, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (sub_nonpos.2 h)]
  obtain ⟨φ, hopt⟩ := exists_isOptimalStrategy hS hNA hu ⟨0, Set.forall_mem_range.2 hB⟩ x
  have hle := (isOptimalStrategy_iff_lintegral hS
    ((measurable_id.sub_const K).min measurable_const) hB hopt.predictable).1 hopt
  simp only [hloss] at hle
  refine ⟨φ, hopt.predictable, hle, pos_iff_ne_zero.trans ⟨fun h0 ↦ ?_, fun hx h0 ↦ ?_⟩⟩
  · by_contra! hx
    refine h0 (le_zero_iff.1 ((hle 0 fun _ _ ↦ stronglyMeasurable_zero).trans_eq ?_))
    simp [martingaleTransform, hx]
  · have hm : Measurable fun ω ↦ ENNReal.ofReal (K - (x + martingaleTransform φ S T ω)) :=
      (measurable_const.sub (measurable_const.add ((stronglyMeasurable_martingaleTransform hS
        hopt.predictable T le_rfl).mono (𝓕.le T)).measurable)).ennreal_ofReal
    have hhedge : PredictablySuperhedges 𝓕 P S T (fun _ ↦ K) fun _ ↦ x :=
      ⟨φ, hopt.predictable, by
        filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with ω hω
        exact sub_nonpos.1 (ENNReal.ofReal_eq_zero.1 hω)⟩
    obtain ⟨Q, hQ, -⟩ := exists_isEMM_le_smul_of_noArbitrage hS hNA
    have := hQ.isProb
    have h := (predictablySuperhedges_const_iff_forall_integral_le hS hNA measurable_const).1
      hhedge Q hQ (integrable_const K)
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h.not_gt hx

end MathFinLib.Examples.LeastExpectedShortfall
