/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedIntegralOperator
public import MathFinLib.Probability.Brownian.Ito.StochasticFubini
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Stochastic Fubini for the compensated-Poisson integral

The Itô–Lévy compensated-Poisson integral `itoLevyIntegralL2 N` is an `L²` isometry out of
`levyClosure N`, the `L²(dP ⊗ dν̂)` closure of the marked simple integrands. The abstract
interchange `stochFubini_ofCLM` needs a continuous linear map out of the *whole* `L²` of a
σ-finite measure space, so the compensated integral is passed through it by precomposing with
the orthogonal projection onto `levyClosure N` (an inner-product subspace of
`Lp ℝ 2 (P.prod (referenceIntensity ν))`): the projection fixes the closure pointwise, and the
parameter integral of a family staying in a closed subspace stays in it, being a continuous
linear image of a Bochner integral, so the projection drops out of the identity.

The σ-finiteness of the ambient measure is what `referenceIntensity ν` provides (it is
σ-finite, not finite); the generalisation of `stochFubini_ofCLM` and `coeFn_integral_ae_eq`
from a finite to a σ-finite measure space is part of this delivery, in `StochasticFubini.lean`.

## Main results

* `stochFubini_levy`: `∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N g` for a
  Bochner-integrable family `φ : A → levyClosure N` with jointly integrable representatives
  `ψ` and any `g ∈ levyClosure N` representing the integrated integrand
  `p ↦ ∫ a, ψ a p ∂μ`.
* `stochFubini_levy_integral`: the parameter-integral form,
  `∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N (∫ a, φ a ∂μ)`, the parameter
  integral on the right taken in `levyClosure N`.

## References

* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2
* [Applebaum (2009)][Applebaum2009], Thm 4.2.3

## Tags

stochastic Fubini theorem, compensated Poisson integral, Itô–Lévy integral, MSC 60H05,
MSC 60G51
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib
namespace StochasticFubini

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]

omit [SFinite μ] in
/-- The family in the ambient `L²(dP ⊗ dν̂)` is Bochner integrable: the inclusion is
continuous linear (`ContinuousLinearMap.integrable_comp`). -/
private lemma integrable_coe_levyClosure (N : PoissonRandomMeasure P ν)
    (φ : A → levyClosure N) (hφ : Integrable φ μ) :
    Integrable (fun a ↦ ((φ a : levyClosure N) :
      Lp ℝ 2 (P.prod (referenceIntensity ν)))) μ :=
  (levyClosure N).subtypeL.integrable_comp hφ

/-- The composite of the compensated integral with the orthogonal projection onto
`levyClosure N` fixes every element of the closure: the projection is the identity there. -/
private lemma comp_projection_itoLevyIntegralL2_apply (N : PoissonRandomMeasure P ν)
    (x : levyClosure N) :
    (itoLevyIntegralL2 N).comp (levyClosure N).orthogonalProjectionOnto
        ((x : levyClosure N) : Lp ℝ 2 (P.prod (referenceIntensity ν)))
      = itoLevyIntegralL2 N x := by
  rw [ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- **Stochastic Fubini for the compensated-Poisson integral.** If `φ : A → levyClosure N` is
Bochner integrable, `ψ` is a jointly integrable family of representatives of `φ` on the product
`μ ⊗ (P.prod (referenceIntensity ν))`, and `g ∈ levyClosure N` represents the integrated
integrand `p ↦ ∫ a, ψ a p ∂μ`, then `∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N g`:
the parameter integral of the compensated integrals is the compensated integral of the
parameter integral. The route: `stochFubini_ofCLM` for the composite of `itoLevyIntegralL2 N`
with the orthogonal projection onto `levyClosure N`, which fixes the closure pointwise. -/
theorem stochFubini_levy (N : PoissonRandomMeasure P ν)
    (φ : A → levyClosure N) (hφ : Integrable φ μ)
    (ψ : A → Ω × (ℝ × E) → ℝ)
    (hψ : JointIntegrable ψ μ (P.prod (referenceIntensity ν)))
    (hφψ : ∀ᵐ a ∂μ, ⇑(φ a).1 =ᵐ[P.prod (referenceIntensity ν)] ψ a)
    (g : levyClosure N) (hg : ⇑g.1 =ᵐ[P.prod (referenceIntensity ν)]
      fun p ↦ ∫ a, ψ a p ∂μ) :
    ∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N g := by
  have hφamb := integrable_coe_levyClosure N φ hφ
  calc ∫ a, itoLevyIntegralL2 N (φ a) ∂μ
      = ∫ a, (itoLevyIntegralL2 N).comp (levyClosure N).orthogonalProjectionOnto
          ((φ a : levyClosure N) : Lp ℝ 2 (P.prod (referenceIntensity ν))) ∂μ :=
        integral_congr_ae
          (Filter.Eventually.of_forall fun a ↦ (comp_projection_itoLevyIntegralL2_apply N
            (φ a)).symm)
    _ = (itoLevyIntegralL2 N).comp (levyClosure N).orthogonalProjectionOnto
          ((g : levyClosure N) : Lp ℝ 2 (P.prod (referenceIntensity ν))) :=
        stochFubini_ofCLM
          ((itoLevyIntegralL2 N).comp (levyClosure N).orthogonalProjectionOnto)
          (fun a ↦ ((φ a : levyClosure N) : Lp ℝ 2 (P.prod (referenceIntensity ν))))
          hφamb ψ hψ hφψ _ hg
    _ = itoLevyIntegralL2 N g := comp_projection_itoLevyIntegralL2_apply N g

/-- **The parameter-integral form.** The parameter integral of the compensated integrals is
the compensated integral of the parameter integral, the latter taken in `levyClosure N`
(equivalently in the ambient `L²(dP ⊗ dν̂)`, by continuity of the inclusion): the Bochner
integral of a family staying in a closed subspace stays in the subspace, and the
σ-finite representative lemma identifies it with the pointwise parameter integral of the
representatives. -/
theorem stochFubini_levy_integral (N : PoissonRandomMeasure P ν)
    (φ : A → levyClosure N) (hφ : Integrable φ μ)
    (ψ : A → Ω × (ℝ × E) → ℝ)
    (hψ : JointIntegrable ψ μ (P.prod (referenceIntensity ν)))
    (hφψ : ∀ᵐ a ∂μ, ⇑(φ a).1 =ᵐ[P.prod (referenceIntensity ν)] ψ a) :
    ∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N (∫ a, φ a ∂μ) := by
  have hintamb : (∫ a, ((φ a : levyClosure N) :
        Lp ℝ 2 (P.prod (referenceIntensity ν))) ∂μ)
      = ((∫ a, φ a ∂μ : levyClosure N) :
        Lp ℝ 2 (P.prod (referenceIntensity ν))) :=
    (levyClosure N).subtypeL.integral_comp_comm hφ

  have hg : ⇑((∫ a, φ a ∂μ : levyClosure N) :
        Lp ℝ 2 (P.prod (referenceIntensity ν)))
      =ᵐ[P.prod (referenceIntensity ν)] fun p ↦ ∫ a, ψ a p ∂μ := by
    rw [← hintamb]
    exact coeFn_integral_ae_eq (fun a ↦ ((φ a : levyClosure N) :
      Lp ℝ 2 (P.prod (referenceIntensity ν))))
      (integrable_coe_levyClosure N φ hφ) ψ hψ hφψ
  exact stochFubini_levy N φ hφ ψ hψ hφψ _ hg

end StochasticFubini
end MathFinLib
