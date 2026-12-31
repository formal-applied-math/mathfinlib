/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalKernelResolvent

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The first-kind fractional resolvent as a measure

For `0 < α < 1` the complementary fractional kernel is a density for a resolvent measure.
This establishes the positive, locally finite mass, the first-kind identity against the measure,
and decreasing mass in right-shifted windows. These are kernel conditions for the boundary
argument, not existence of a nonnegative Volterra solution.

## Main definitions

* `fractionalResolventMeasure`: the time measure with complementary fractional density.

## Main results

* `fractionalResolventMeasure_Icc_lt_top`: the resolvent has finite mass on bounded intervals.
* `fractionalResolventMeasure_antitone_window`: a fixed window loses mass when shifted right.
* `integral_fractionalKernel_resolventMeasure`: convolution against this measure is integrable
  and gives `1` at positive times.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  condition (3.4), Theorem 3.6 and Example 3.7.

## Tags

fractional kernel, resolvent of the first kind, convolution, MSC 45D05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure measurePreserving_add_left_timeMeasure)
open scoped ENNReal NNReal

/-- The time measure with density given by the complementary fractional kernel. -/
def fractionalResolventMeasure (α : ℝ) : Measure ℝ≥0 :=
  timeMeasure.withDensity fun r ↦ ENNReal.ofReal (fractionalKernel (1 - α) r)

/-- The complementary density has finite mass up to any finite time, including time zero. -/
theorem fractionalResolventMeasure_Icc_lt_top {α : ℝ} (hα₁ : α < 1) (T : ℝ≥0) :
    fractionalResolventMeasure α (Icc 0 T) < ∞ := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  rw [fractionalResolventMeasure, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := timeMeasure)).symm]
  have he (r : ℝ≥0) :
      ‖fractionalKernel (1 - α) r‖ₑ = ENNReal.ofReal (fractionalKernel (1 - α) r) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (fractionalKernel_nonneg hβ r)]
  simpa only [he] using (integrableOn_fractionalKernel hβ T).lintegral_lt_top

/-- The mass of `[s, s + h]` decreases with `s`. The density decreases away from zero, and
atomlessness permits translation using the corresponding half-open time intervals. -/
theorem fractionalResolventMeasure_antitone_window {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (h : ℝ≥0) : Antitone fun s : ℝ≥0 ↦ fractionalResolventMeasure α (Icc s (s + h)) := by
  let f := fun r ↦ ENNReal.ofReal (fractionalKernel (1 - α) r)
  have hfm : Measurable f := (measurable_fractionalKernel _).ennreal_ofReal
  have hmove (s : ℝ≥0) : fractionalResolventMeasure α (Icc s (s + h)) =
      ∫⁻ r in Ioc 0 h, f (s + r) ∂timeMeasure := by
    rw [fractionalResolventMeasure, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := timeMeasure)).symm]
    exact ((measurePreserving_add_left_timeMeasure s h).lintegral_comp hfm).symm
  intro s t hst
  change fractionalResolventMeasure α (Icc t (t + h)) ≤
    fractionalResolventMeasure α (Icc s (s + h))
  rw [hmove t, hmove s]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
  have hs : 0 < s + r := hr.1.trans_le le_add_self
  have hst' : s + r ≤ t + r := add_le_add hst le_rfl
  exact fractionalKernel_antitoneOn (sub_pos.mpr hα₁) (by linarith) hs (hs.trans_le hst') hst'

/-- Convolution of the fractional kernel against its first-kind resolvent measure has value
`1` at each positive time, and the integral is finite. -/
theorem integral_fractionalKernel_resolventMeasure {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {t : ℝ≥0} (ht : 0 < t) :
    IntegrableOn (fun r ↦ fractionalKernel α (t - r)) (Ioc 0 t)
        (fractionalResolventMeasure α) ∧
      (∫ r in Ioc 0 t, fractionalKernel α (t - r) ∂fractionalResolventMeasure α) = 1 := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα₁
  have hreal (r : ℝ≥0) :
      (ENNReal.ofReal (fractionalKernel (1 - α) r)).toReal = fractionalKernel (1 - α) r :=
    ENNReal.toReal_ofReal (fractionalKernel_nonneg hβ r)
  have hm : Measurable (fun r ↦ ENNReal.ofReal (fractionalKernel (1 - α) r)) :=
    (measurable_fractionalKernel _).ennreal_ofReal
  have hfinite : ∀ᵐ r ∂timeMeasure.restrict (Ioc 0 t),
      ENNReal.ofReal (fractionalKernel (1 - α) r) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  constructor
  · rw [fractionalResolventMeasure, IntegrableOn, restrict_withDensity measurableSet_Ioc,
      integrable_withDensity_iff_integrable_smul' hm hfinite]
    simpa only [IntegrableOn, hreal, smul_eq_mul, mul_comm] using
      integrableOn_fractionalKernel_convolution hα hβ t
  · rw [fractionalResolventMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
      hm hfinite _ measurableSet_Ioc]
    simpa only [hreal, smul_eq_mul, mul_comm] using
      (integral_fractionalKernel_complement hα hα₁ ht).1

end MathFinLib.FilteredIto
