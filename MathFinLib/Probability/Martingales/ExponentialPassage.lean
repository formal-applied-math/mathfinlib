/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import BrownianMotion.StochasticIntegral.OptionalSampling
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.HittingTime
import MathFinLib.Probability.Martingales.ContinuousExit
import MathFinLib.Probability.Martingales.RobustSnell.MartingaleLaws
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# An exponential martingale at the first passage below zero

Let a process `X` start at `u` and have right-continuous paths, let `e^{−γX}` be a martingale for
some `γ > 0`, and let `X` tend to infinity on almost every path that stays nonnegative. Let `τ` be
the infimum of the times `t` with `X_t < 0`. Then `𝔼[e^{−γ X_τ}; τ < ∞] = e^{−γu}`. If `X` is the
surplus of an insurer, `{τ < ∞}` is ruin, and this identity is the exact ruin probability
`ℙ(τ < ∞) = e^{−γu} / 𝔼[e^{−γ X_τ} ∣ τ < ∞]`.

The proof stops the martingale at `τ ∧ n`. On `{τ > n}`, `X_n ≥ 0` and so `e^{−γX_n} ≤ 1`, and the
mean over this event vanishes as `n → ∞`: if `τ < ∞` the path leaves the event, and if `τ = ∞` then
`X_n` tends to infinity. On `{τ ≤ n}` the stopped value is `e^{−γX_τ}`, and its mean over the event
increases to the mean over `{τ < ∞}`. At the passage `X_τ ≤ 0`, so the conditional mean is at least
`1`.

## Main results

* `MathFinLib.setIntegral_exp_hittingAfter_Iio`: the identity for a general set of times.
* `MathFinLib.setIntegral_exp_neg_passage`: the identity in continuous time. The filtration need
  not be right-continuous.
* `MathFinLib.measureReal_exists_neg_eq_div`: the exact ruin probability in continuous time.
* `MathFinLib.measureReal_pos_and_eq_div_integral_cond`: the probability of an event from
  an integral over it and a conditional mean.
* `MathFinLib.stoppedValue_hittingAfter_Iio_nonpos`: `X_τ ≤ 0`.

## References

* [J. Spielmann, *Classification of the bounds on the probability of ruin for Lévy processes with
  light-tailed jumps*][Spielmann2017], Proposition 4, for Lévy processes. There
  ruin is a surplus of at most zero; here it is a negative surplus.
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], for the model of ruin

## Tags

ruin probability, first passage, exponential martingale, optional stopping, time of ruin,
MSC 60G40, MSC 60G44, MSC 91G05
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal MeasureTheory.Filtration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If the integral of `f` over an event is `c ≠ 0`, the event has positive probability, and this
probability is `c` divided by the conditional mean of `f`. -/
theorem measureReal_pos_and_eq_div_integral_cond {A : Set Ω} {f : Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∫ ω in A, f ω ∂P = c) : 0 < P.real A ∧ P.real A = c / ∫ ω, f ω ∂P[|A] := by
  have hA : P.real A ≠ 0 := fun h0 ↦ hc <| by
    rw [← h, Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0),
      integral_zero_measure]
  refine ⟨measureReal_nonneg.lt_of_ne' hA, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, h, ENNReal.toReal_inv, smul_eq_mul]
  change _ = c / ((P.real A)⁻¹ * c)
  field_simp

section Exact

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {γ u : ℝ}

/-- **The exponential martingale at the first passage below zero, for a general set of times.** Let
`X` start at `u`, with right-continuous paths, let `e^{−γX}` be a martingale for some `γ > 0`, and
let `X` tend to infinity on almost every path that stays nonnegative. Let the first passage `τ` of
`X` below zero be a stopping time, and let a monotone sequence of times tend to infinity. Then
`𝔼[e^{−γ X_τ}; τ < ∞] = e^{−γu}`. -/
theorem setIntegral_exp_hittingAfter_Iio [approx : Approximable 𝓕 P] (hγ : 0 < γ)
    (h0 : ∀ᵐ ω ∂P, X ⊥ ω = u)
    (hX : Martingale (fun t ω ↦ Real.exp (-γ * X t ω)) 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 (hittingAfter X (Iio 0) ⊥))
    {s : ℕ → ι} (hs : Monotone s) (hs' : Tendsto s atTop atTop)
    (htop : ∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) → Tendsto (X · ω) atTop atTop) :
    ∫ ω in {ω | ∃ t, X t ω < 0},
      Real.exp (-γ * stoppedValue X (hittingAfter X (Iio 0) ⊥) ω) ∂P = Real.exp (-γ * u) := by
  set τ := hittingAfter X (Iio 0) ⊥ with hτ_def
  set M : ι → Ω → ℝ := fun t ω ↦ Real.exp (-γ * X t ω) with hM
  have hMc (ω : Ω) : IsRightContinuous (M · ω) :=
    (hc ω).continuous_comp (by fun_prop : Continuous fun x ↦ Real.exp (-γ * x))
  have hst := hX.stoppedProcess hMc hτ
  have hruin_eq : {ω | ∃ t, X t ω < 0} = {ω | τ ω ≠ ⊤} := by
    ext ω
    simp [hτ_def, hittingAfter_eq_top_iff]
  have hA (n : ℕ) : MeasurableSet {ω | τ ω ≤ s n} := 𝓕.le _ _ (hτ (s n))
  have hmean (n : ℕ) : ∫ ω, stoppedProcess M τ (s n) ω ∂P = Real.exp (-γ * u) := by
    have h := hst.setIntegral_eq (bot_le (a := s n)) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [← h, integral_congr_ae (g := fun _ ↦ Real.exp (-γ * u)), integral_const, probReal_univ,
      one_smul]
    filter_upwards [h0] with ω hω
    rw [stoppedProcess_eq_of_le bot_le, hM]
    simp only [hω]
  -- before ruin the exponential is at most one
  have hle {n : ℕ} {ω : Ω} (h : ¬ τ ω ≤ s n) : M (s n) ω ≤ 1 :=
    Real.exp_le_one_iff.2 <| by
      have := not_lt.1 (notMem_of_lt_hittingAfter (not_le.1 h) bot_le)
      nlinarith
  -- what is left of the martingale off the ruin event vanishes
  have hrest : Tendsto (fun n ↦ ∫ ω, {ω | τ ω ≤ s n}ᶜ.indicator (M (s n)) ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hX.integrable (s n)).indicator (hA n).compl).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · by_cases h : τ ω ≤ s n
      · simp [h]
      · rw [indicator_of_mem (by exact h), Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle h
    · filter_upwards [htop] with ω hω
      by_cases h : τ ω = ⊤
      · have hpos (t : ι) : 0 ≤ X t ω := not_lt.1 (hittingAfter_eq_top_iff.1 h t bot_le)
        refine (Real.tendsto_exp_atBot.comp
          (((hω hpos).comp hs').const_mul_atTop_of_neg (neg_neg_of_pos hγ))).congr fun n ↦ ?_
        rw [indicator_of_mem (by simp [h])]
        rfl
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs'.eventually_ge_atTop t] with n hn
        rw [indicator_of_notMem]
        simpa [← ht] using hn
  have hsplit (n : ℕ) : stoppedProcess M τ (s n)
      = {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) + {ω | τ ω ≤ s n}ᶜ.indicator (M (s n)) := by
    ext ω
    by_cases h : τ ω ≤ s n
    · simp [h, stoppedProcess_eq_of_ge h, stoppedValue]
    · simp [h, stoppedProcess_eq_of_le (not_le.1 h).le]
  have hi (n : ℕ) : Integrable ({ω | τ ω ≤ s n}.indicator (stoppedValue M τ)) P := by
    have h := (hst.integrable (s n)).sub ((hX.integrable (s n)).indicator (hA n).compl)
    rwa [hsplit, add_sub_cancel_right] at h
  have hlim : Tendsto (fun n ↦ ∫ ω, {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω ∂P) atTop
      (𝓝 (Real.exp (-γ * u))) := by
    refine (sub_zero (Real.exp (-γ * u)) ▸ hrest.const_sub _).congr fun n ↦ ?_
    rw [← hmean n, hsplit, integral_add' (hi n) ((hX.integrable _).indicator (hA n).compl),
      add_sub_cancel_right]
  have hpt (ω : Ω) : Tendsto (fun n ↦ {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω) atTop
      (𝓝 ({ω | ∃ t, X t ω < 0}.indicator (stoppedValue M τ) ω)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [hruin_eq]
    by_cases h : τ ω = ⊤
    · filter_upwards with n
      simp [h]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
      filter_upwards [hs'.eventually_ge_atTop t] with n hn
      rw [indicator_of_mem (by exact h), indicator_of_mem]
      simpa [← ht] using hn
  have hnn (ω : Ω) : 0 ≤ stoppedValue M τ ω := (Real.exp_pos _).le
  have hmono : ∀ ω, Monotone fun n ↦ {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω :=
    fun ω m n hmn ↦ indicator_le_indicator_of_subset
      (show {ω | τ ω ≤ s m} ⊆ {ω | τ ω ≤ s n} from
        fun _ h ↦ le_trans h (WithTop.coe_le_coe.2 (hs hmn))) hnn ω
  have hint : Integrable ({ω | ∃ t, X t ω < 0}.indicator (stoppedValue M τ)) P := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).1) (ae_of_all _ hpt),
      ((lintegral_congr fun ω ↦ (hpt ω).eNorm.liminf_eq.symm).trans_le
        (lintegral_liminf_le' fun n ↦ (hi n).1.eNorm)).trans_lt ?_⟩
    have h : Tendsto (fun n ↦ ∫⁻ ω, ‖{ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω‖ₑ ∂P) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-γ * u)))) := by
      refine ((ENNReal.continuous_ofReal.tendsto _).comp hlim).congr fun n ↦ ?_
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦
        (Real.norm_of_nonneg (indicator_nonneg (fun ω _ ↦ hnn ω) ω)).symm))
    rw [h.liminf_eq]
    exact ENNReal.ofReal_lt_top
  have hruin : MeasurableSet {ω | ∃ t, X t ω < 0} := by
    have : {ω | ∃ t, X t ω < 0} = ⋃ n, {ω | τ ω ≤ s n} := by
      ext ω
      rw [hruin_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hn⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
      obtain ⟨n, hn⟩ := (hs'.eventually_ge_atTop t).exists
      exact ⟨n, by simpa [← ht] using hn⟩
    rw [this]
    exact MeasurableSet.iUnion hA
  refine Eq.trans ?_ (tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hi hint
    (ae_of_all _ hmono) (ae_of_all _ hpt)) hlim)
  rw [integral_indicator hruin]
  rfl

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
/-- **The value at the first passage below zero is at most zero** for a right-continuous path. In
discrete time it is negative; in continuous time a path can reach zero continuously and then go
below. -/
theorem stoppedValue_hittingAfter_Iio_nonpos {ω : Ω} (hc : IsRightContinuous (X · ω))
    (h : ∃ t, X t ω < 0) : stoppedValue X (hittingAfter X (Iio 0) ⊥) ω ≤ 0 := by
  obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1
    (by simpa [hittingAfter_eq_top_iff] using h : hittingAfter X (Iio 0) ⊥ ω ≠ ⊤)
  rw [stoppedValue, ← hσ]
  change X σ ω ≤ 0
  by_contra! hpos
  obtain ⟨t, ht⟩ := h
  have hσt : σ < t := by
    refine (WithTop.coe_le_coe.1 (hσ ▸ hittingAfter_le_of_mem bot_le ht)).lt_of_ne ?_
    rintro rfl
    exact hpos.not_gt ht
  obtain ⟨b, hb, hbs⟩ := (nhdsGT_basis_of_exists_gt ⟨t, hσt⟩).eventually_iff.1
    ((hc σ).eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr, hr0⟩ := hittingAfter_lt_iff.1 (hσ ▸ WithTop.coe_lt_coe.2 hb)
  have hσr : σ ≤ r := WithTop.coe_le_coe.1 (hσ ▸ hittingAfter_le_of_mem bot_le hr0)
  rcases hσr.eq_or_lt with rfl | hσr
  · exact hpos.not_gt hr0
  · exact (hbs ⟨hσr, hr.2⟩).not_gt hr0

end Exact

section Process

variable {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {γ u : ℝ}

/-- **The exponential martingale at the first passage below zero.** Let `X` start at `u` and have
right-continuous paths, let `e^{−γX}` be a martingale for some `γ > 0`, and let `X` tend to infinity
on almost every path that stays nonnegative. With `τ` the infimum of the times `t` with `X_t < 0`,
`𝔼[e^{−γ X_τ}; τ < ∞] = e^{−γu}`. The filtration need not be right-continuous, and the increments
need not be independent. -/
theorem setIntegral_exp_neg_passage (hγ : 0 < γ) (h0 : ∀ᵐ ω ∂P, X 0 ω = u)
    (hX : Martingale (fun t ω ↦ Real.exp (-γ * X t ω)) 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (htop : ∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) → Tendsto (X · ω) atTop atTop) :
    ∫ ω in {ω | ∃ t, X t ω < 0},
      Real.exp (-γ * stoppedValue X (hittingAfter X (Iio 0) 0) ω) ∂P = Real.exp (-γ * u) := by
  have hX' := hX.rightCont fun ω ↦
    (hc ω).continuous_comp (by fun_prop : Continuous fun x ↦ Real.exp (-γ * x))
  have ha : Adapted 𝓕₊ X := fun t ↦ by
    have := ((hX'.stronglyAdapted t).measurable.log).const_mul (-γ)⁻¹
    simpa [Real.log_exp, hγ.ne'] using this
  exact setIntegral_exp_hittingAfter_Iio (approx := NNReal.approximable) hγ h0 hX' hc
    (isStoppingTime_hittingAfter_of_open ha hc isOpen_Iio ⊥) Nat.mono_cast
    tendsto_natCast_atTop_atTop htop

/-- **The exact ruin probability.** Under the hypotheses of `setIntegral_exp_neg_passage`, `X` goes
below zero (ruin) with the positive probability
`ℙ(τ < ∞) = e^{−γu} / 𝔼[e^{−γ X_τ} ∣ τ < ∞]`. -/
theorem measureReal_exists_neg_eq_div (hγ : 0 < γ) (h0 : ∀ᵐ ω ∂P, X 0 ω = u)
    (hX : Martingale (fun t ω ↦ Real.exp (-γ * X t ω)) 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (htop : ∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) → Tendsto (X · ω) atTop atTop) :
    0 < P.real {ω | ∃ t, X t ω < 0} ∧
      P.real {ω | ∃ t, X t ω < 0} = Real.exp (-γ * u) /
        ∫ ω, Real.exp (-γ * stoppedValue X (hittingAfter X (Iio 0) 0) ω)
          ∂P[|{ω | ∃ t, X t ω < 0}] :=
  measureReal_pos_and_eq_div_integral_cond (Real.exp_pos _).ne'
    (setIntegral_exp_neg_passage hγ h0 hX hc htop)

end Process

end MathFinLib
