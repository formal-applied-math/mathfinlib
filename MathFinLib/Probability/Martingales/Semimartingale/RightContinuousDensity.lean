/-
Copyright (c) 2027 Félix Alfonso Camacho Moya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Félix Alfonso Camacho Moya
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
public import MathFinLib.Probability.Martingales.Semimartingale.RightContinuousFiltration

/-!
# Density processes on the right-continuous filtration

An event known just after time `t` is known at every later time. The nonnegative density
remains a supermartingale when the filtration is made right-continuous. Its total mass
is constant, so the inequalities for the event and its complement are both equalities.

## Main results

* `IsDensityProcess.rightCont` keeps the same density process and both measures when
  passing from a filtration to its right-continuous modification.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter III

## Tags

density process, right-continuous filtration, change of measure, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory.Filtration

/-- A càdlàg density for two finite measures is still their density on the
right-continuous filtration. No completeness or global absolute continuity is needed. -/
theorem IsDensityProcess.rightCont {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z) : IsDensityProcess 𝓕₊ P Q Z := by
  have hM := hZ.martingale
  have hS := hM.supermartingale.rightCont (fun ω ↦ (hZ.cadlag ω).isRightContinuous) hZ.nonneg
  refine isDensityProcess_of_setIntegral_eq hS.stronglyAdapted hZ.cadlag hZ.nonneg
    hM.integrable fun t A hA ↦ ?_
  have ht := lt_add_one t
  have ha : MeasurableSet[𝓕 (t + 1)] A := rightCont_le_of_lt 𝓕 ht A hA
  have hmass := hM.setIntegral_eq ht.le MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hmass
  have hm := 𝓕₊.le t A hA
  rw [← integral_add_compl hm (hM.integrable t),
    ← integral_add_compl hm (hM.integrable (t + 1))] at hmass
  have he : (∫ ω in A, Z t ω ∂P) = ∫ ω in A, Z (t + 1) ω ∂P := by
    refine le_antisymm ?_ (hS.setIntegral_le ht.le hA)
    exact le_of_add_le_add_right (hmass.le.trans
      (add_le_add le_rfl (hS.setIntegral_le ht.le hA.compl)))
  rw [he]
  simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one] using
    (hZ.setIntegral_eq (f := fun _ ↦ 1) stronglyMeasurable_const ha).symm

end MathFinLib
