/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.Lundberg
public import MathFinLib.Probability.Martingales.ExponentialPassage
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import MathFinLib.Probability.Laws.FirstStepEquation
import MathFinLib.Probability.Laws.ProductShift
import Mathlib.Probability.StrongLaw

/-!
# The exact ruin probability of a random walk, and when ruin is certain

The surplus of an insurer after `n` periods is `Uₙ = u + ∑_{k<n} Yₖ`, where `u` is the initial
capital and the period results `Yₖ` are i.i.d. and integrable. Ruin is the event that `Uₙ < 0` for
some `n`, and `τ` is the first such `n`. Let `Y₀` be not almost surely zero.

**The exact value.** Let `R > 0` satisfy `𝔼[e^{−R Y₀}] = 1`. Lundberg's bound `ℙ(τ < ∞) ≤ e^{−Ru}`
(`Insurance/Lundberg.lean`) has the exact form `ℙ(τ < ∞) = e^{−Ru} / 𝔼[e^{−R U_τ} ∣ τ < ∞]`. It is
the identity for an exponential martingale at its first passage below zero
(`Probability/Martingales/ExponentialPassage.lean`, which also has the version in continuous time).
That identity needs the surplus to tend to infinity where there is no ruin; this holds because
`𝔼 Y₀ > 0`, by the law of large numbers.

**Certain ruin.** Let `𝔼 Y₀ ≤ 0`. Then ruin is almost sure for every `u`. The mean may be zero, and
no moment beyond the first is assumed. The survival probability as a function of `u` solves the
first-step equation, whose only such solution is zero (`Probability/Laws/FirstStepEquation.lean`). A
process with independent stationary increments contains such a walk.

## Main results

* `MathFinLib.tendsto_surplus_atTop`: at an adjustment coefficient the surplus tends to infinity.
* `MathFinLib.setIntegral_exp_neg_ruin_surplus`, `MathFinLib.measureReal_ruin_surplus_eq_div`: the
  identity at the time of ruin, and the exact ruin probability.
* `MathFinLib.ae_exists_surplus_neg`: certain ruin of a random walk.
* `MathFinLib.ae_exists_add_sub_neg`: certain ruin of a process with independent stationary
  increments.

## References

* [J. Spielmann, *Classification of the bounds on the probability of ruin for Lévy processes with
  light-tailed jumps*][Spielmann2017], Proposition 4 for the exact value and Theorem 1 (A) for
  certain ruin, both for Lévy processes
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], for the model

## Tags

ruin probability, certain ruin, time of ruin, adjustment coefficient, random walk, first-step
analysis, collective risk theory, MSC 91G05, MSC 60G50, MSC 60G40, JEL G22
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The exact probability -/

section Walk

variable {Y : ℕ → Ω → ℝ} {R u : ℝ}

/-- **At an adjustment coefficient the surplus tends to infinity.** If the period results are i.i.d.
and integrable, not almost surely zero, and `𝔼[e^{−R Y₀}] = 1` for some `R > 0`, then `𝔼 Y₀ > 0`,
because `e^{−Ry} > 1 − Ry` for `y ≠ 0`, and the strong law of large numbers applies. -/
theorem tendsto_surplus_atTop (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hne : ¬ Y 0 =ᵐ[P] 0) (hR : 0 < R) (hadj : mgf (Y 0) P (-R) = 1) (u : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ surplus u Y n ω) atTop atTop := by
  have hexp : Integrable (fun ω ↦ Real.exp (-R * Y 0 ω)) P :=
    Integrable.of_integral_ne_zero (by change mgf (Y 0) P (-R) ≠ 0; simp [hadj])
  have hnn (ω : Ω) : 0 ≤ Real.exp (-R * Y 0 ω) - 1 + R * Y 0 ω := by
    linarith [Real.add_one_le_exp (-R * Y 0 ω)]
  have hi := (hexp.sub (integrable_const 1)).add (hint.const_mul R)
  have hval : ∫ ω, (Real.exp (-R * Y 0 ω) - 1 + R * Y 0 ω) ∂P = R * ∫ ω, Y 0 ω ∂P := by
    rw [integral_add (f := fun ω ↦ Real.exp (-R * Y 0 ω) - 1) (hexp.sub (integrable_const 1))
        (hint.const_mul R),
      integral_sub hexp (integrable_const 1), integral_const_mul]
    change mgf (Y 0) P (-R) - _ + _ = _
    simp [hadj]
  have hmean : 0 < ∫ ω, Y 0 ω ∂P := by
    refine pos_of_mul_pos_right ((hval ▸ integral_nonneg hnn).lt_of_ne fun h ↦ hne ?_) hR.le
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).1 (hval.trans h.symm)] with ω hω
    by_contra hy
    have := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.2 hR.ne') hy)
    have hω' : Real.exp (-R * Y 0 ω) - 1 + R * Y 0 ω = 0 := hω
    linarith
  filter_upwards [strong_law_ae_real Y hint (fun i j hij ↦ hindep.indepFun hij) hident] with ω hω
  refine tendsto_atTop_add_const_left _ u
    ((Tendsto.pos_mul_atTop hmean hω tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-- **The exponential martingale at the time of ruin of a random walk.** Let the period results `Yₖ`
be i.i.d., let `R > 0` satisfy `𝔼[e^{−R Y₀}] = 1`, and let the surplus `Uₙ = u + ∑_{k<n} Yₖ` tend to
infinity on almost every path without ruin. With `τ` the time of ruin,
`𝔼[e^{−R U_τ}; τ < ∞] = e^{−Ru}`. -/
theorem setIntegral_exp_neg_ruin_surplus (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hR : 0 < R) (hadj : mgf (Y 0) P (-R) = 1)
    (htop : ∀ᵐ ω ∂P, (∀ n, 0 ≤ surplus u Y n ω) → Tendsto (surplus u Y · ω) atTop atTop) :
    ∫ ω in {ω | ∃ n, surplus u Y n ω < 0},
      Real.exp (-R * stoppedValue (surplus u Y) (hittingAfter (surplus u Y) (Iio 0) 0) ω) ∂P
        = Real.exp (-R * u) := by
  have ha : Adapted (incrementFiltration Y hY) (surplus u Y) := fun n ↦
    (adapted_sum_incrementFiltration hY n).const_add u
  exact setIntegral_exp_hittingAfter_Iio hR (ae_of_all _ fun ω ↦ by simp [surplus])
    (lundbergExp_martingale u hY hindep hident hadj)
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous)
    (ha.isStoppingTime_hittingAfter measurableSet_Iio) monotone_id tendsto_id htop

/-- **The exact ruin probability of a random walk.** Under the hypotheses of
`setIntegral_exp_neg_ruin_surplus`, ruin has the positive probability
`ℙ(τ < ∞) = e^{−Ru} / 𝔼[e^{−R U_τ} ∣ τ < ∞]`. For integrable results that are not almost surely
zero, the surplus tends to infinity by `tendsto_surplus_atTop`. -/
theorem measureReal_ruin_surplus_eq_div (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hR : 0 < R) (hadj : mgf (Y 0) P (-R) = 1)
    (htop : ∀ᵐ ω ∂P, (∀ n, 0 ≤ surplus u Y n ω) → Tendsto (surplus u Y · ω) atTop atTop) :
    P.real {ω | ∃ n, surplus u Y n ω < 0} = Real.exp (-R * u) /
      ∫ ω, Real.exp (-R * stoppedValue (surplus u Y) (hittingAfter (surplus u Y) (Iio 0) 0) ω)
        ∂P[|{ω | ∃ n, surplus u Y n ω < 0}] := by
  have h := setIntegral_exp_neg_ruin_surplus hY hindep hident hR hadj htop
  rw [setIntegral_eq_measureReal_mul_integral_cond] at h
  exact (eq_div_iff (right_ne_zero_of_mul (h ▸ (Real.exp_pos _).ne'))).2 h

end Walk

/-! ### Certain ruin -/

section Certain

variable {Y : ℕ → Ω → ℝ}

/-- **Ruin is certain for a random walk whose gains have mean at most zero.** Let the period results
`Yₖ` be i.i.d. and integrable with `𝔼 Y₀ ≤ 0`, and not almost surely zero. Then for every initial
capital `u` the surplus `u + ∑_{k<n} Yₖ` is almost surely negative at some time. -/
theorem ae_exists_surplus_neg (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hmean : ∫ ω, Y 0 ω ∂P ≤ 0) (hne : ¬ Y 0 =ᵐ[P] 0) (u : ℝ) :
    ∀ᵐ ω ∂P, ∃ n, surplus u Y n ω < 0 := by
  set η := P.map (Y 0) with hη
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  set A : ℝ → Set (ℕ → ℝ) := fun v ↦ {y | ∀ n, 0 ≤ v + ∑ k ∈ Finset.range n, y k} with hA
  have hAm (v : ℝ) : MeasurableSet (A v) := by
    simp only [hA, ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (by fun_prop)
  have hlaw : P.map (fun ω k ↦ Y k ω) = Measure.infinitePi fun _ : ℕ ↦ η := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hY).1 hindep]
    exact congrArg _ (funext fun k ↦ (hident k).map_eq)
  have h : (Measure.infinitePi fun _ : ℕ ↦ η).real (A u) = 0 := by
    refine eq_zero_of_firstStep (η := η) (h := fun v ↦ (Measure.infinitePi fun _ ↦ η).real (A v))
      ?_ ?_ ?_ (fun a b hab ↦ measureReal_mono fun y hy n ↦ (hy n).trans (by gcongr))
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one) (fun v hv ↦ ?_)
      (fun v hv ↦ infinitePi_real_forall_nonneg_step η hv) u
    · exact (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).2 hint
    · rwa [hη, integral_map (f := fun x : ℝ ↦ x) (hY 0).aemeasurable
        measurable_id.aestronglyMeasurable]
    · rwa [hη, ae_map_iff (hY 0).aemeasurable (measurableSet_singleton 0)]
    · have : A v = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hv.not_ge (by simpa using hy 0)
      simp only [this, measureReal_empty]
  rw [← hlaw, map_measureReal_apply (measurable_pi_iff.2 hY) (hAm u),
    measureReal_eq_zero_iff] at h
  exact measure_mono_null (show {ω | ∃ n, surplus u Y n ω < 0}ᶜ ⊆ (fun ω k ↦ Y k ω) ⁻¹' A u from
    fun ω hω n ↦ not_lt.1 fun hn ↦ hω ⟨n, hn⟩) h

/-- **Ruin is certain for a process with independent stationary increments whose gains have mean at
most zero.** Let `S` have independent increments, and for one time `t` let the increments over the
periods `[kt, (k+1)t]` have the law of `S_t − S_0`, which is integrable with mean at most zero and
not almost surely zero. Then for every `u` the surplus `u + S − S_0` is almost surely negative at
some time. No regularity of the paths is used. -/
theorem ae_exists_add_sub_neg {S : ℝ≥0 → Ω → ℝ} (hS : ∀ t, Measurable (S t))
    (hindep : HasIndepIncrements S P) (t : ℝ≥0)
    (hstat : ∀ k : ℕ, IdentDistrib (S ((k + 1) * t) - S (k * t)) (S t - S 0) P P)
    (hint : Integrable (S t - S 0) P) (hmean : ∫ ω, (S t ω - S 0 ω) ∂P ≤ 0)
    (hne : ¬ S t =ᵐ[P] S 0) (u : ℝ) :
    ∀ᵐ ω ∂P, ∃ s, u + (S s ω - S 0 ω) < 0 := by
  have hm : Monotone fun k : ℕ ↦ (k : ℝ≥0) * t := fun a b hab ↦ by dsimp only; gcongr
  set Y : ℕ → Ω → ℝ := fun k ω ↦ S ((k + 1 : ℕ) * t) ω - S (k * t) ω with hY
  have hY0 : Y 0 = S t - S 0 := by ext ω; simp [hY]
  have hYk (k : ℕ) : Y k = S ((k + 1) * t) - S (k * t) := by ext ω; simp [hY]
  have h := ae_exists_surplus_neg (Y := Y) (fun k ↦ (hS _).sub (hS _)) (hindep.nat hm)
    (fun k ↦ by rw [hYk, hY0]; exact hstat k) (hY0 ▸ hint) (by rw [hY0]; exact hmean)
    (by rw [hY0]; exact fun h ↦ hne (h.mono fun ω hω ↦ sub_eq_zero.1 hω)) u
  filter_upwards [h] with ω ⟨n, hω⟩
  have hsum : ∑ k ∈ Finset.range n, Y k ω = S (n * t) ω - S 0 ω :=
    (Finset.sum_range_sub (fun k : ℕ ↦ S (k * t) ω) n).trans (by simp)
  exact ⟨n * t, by rwa [surplus, hsum] at hω⟩

end Certain

end MathFinLib
