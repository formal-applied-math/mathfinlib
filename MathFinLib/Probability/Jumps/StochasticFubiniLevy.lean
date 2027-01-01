/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedIntegralOperator
public import MathFinLib.Probability.Brownian.Ito.StochasticFubini

/-!
# Stochastic Fubini for the compensated-Poisson integral

The Itô–Lévy compensated-Poisson integral `itoLevyIntegralL2 N` is an `L²` isometry out of
`levyClosure N`, the closure in `L²(dP ⊗ dν̂)` of the marked simple integrands. This module
interchanges it with an integral over a parameter.

The closure is a complete space, so the Bochner integral of a family in it exists there and a
continuous linear map commutes with it. What has to be proved is that this Bochner integral is the
class of the pointwise parameter integral `p ↦ ∫ a, ψ a p ∂μ` of the representatives. That is
`coeFn_integral_ae_eq`, which holds for the σ-finite measure `dP ⊗ dν̂`. The representatives need
only be jointly measurable: joint integrability would exclude integrands that are square integrable
but not integrable, such as small jumps of infinite variation.

## Main results

* `coeFn_integral_levyClosure_ae_eq`: the Bochner integral `∫ a, φ a ∂μ`, taken in
  `levyClosure N`, is represented by `p ↦ ∫ a, ψ a p ∂μ`.
* `stochFubini_levy`: `∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N g` for every
  `g ∈ levyClosure N` representing `p ↦ ∫ a, ψ a p ∂μ`. By the first result such a `g` exists.

## References

* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2, for
  continuous semimartingales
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

/-- The Bochner integral of a family in `levyClosure N` is represented by the pointwise parameter
integral of jointly a.e. strongly measurable representatives. In particular the integrated integrand
`p ↦ ∫ a, ψ a p ∂μ` is represented by an element of the closure, where the compensated integral is
defined. -/
theorem coeFn_integral_levyClosure_ae_eq (N : PoissonRandomMeasure P ν)
    (φ : A → levyClosure N) (hφ : Integrable φ μ)
    (ψ : A → Ω × (ℝ × E) → ℝ)
    (hψ : AEStronglyMeasurable (Function.uncurry ψ) (μ.prod (P.prod (referenceIntensity ν))))
    (hφψ : ∀ᵐ a ∂μ, ⇑(φ a).1 =ᵐ[P.prod (referenceIntensity ν)] ψ a) :
    ⇑(∫ a, φ a ∂μ).1 =ᵐ[P.prod (referenceIntensity ν)] fun p ↦ ∫ a, ψ a p ∂μ := by
  have hcoe : ∫ a, (φ a).1 ∂μ = (∫ a, φ a ∂μ).1 :=
    (levyClosure N).subtypeL.integral_comp_comm hφ
  rw [← hcoe]
  exact coeFn_integral_ae_eq _ ((levyClosure N).subtypeL.integrable_comp hφ) ψ hψ hφψ

/-- **Stochastic Fubini for the compensated-Poisson integral.** Let `φ : A → levyClosure N` be
Bochner integrable, let `ψ` be representatives of `φ` that are jointly a.e. strongly measurable for
`μ ⊗ (P.prod (referenceIntensity ν))`, and let `g ∈ levyClosure N` represent the integrated
integrand `p ↦ ∫ a, ψ a p ∂μ`. Then the parameter integral of the compensated integrals is the
compensated integral of `g`, as an equality in `L²(P)`. -/
theorem stochFubini_levy (N : PoissonRandomMeasure P ν)
    (φ : A → levyClosure N) (hφ : Integrable φ μ)
    (ψ : A → Ω × (ℝ × E) → ℝ)
    (hψ : AEStronglyMeasurable (Function.uncurry ψ) (μ.prod (P.prod (referenceIntensity ν))))
    (hφψ : ∀ᵐ a ∂μ, ⇑(φ a).1 =ᵐ[P.prod (referenceIntensity ν)] ψ a)
    (g : levyClosure N) (hg : ⇑g.1 =ᵐ[P.prod (referenceIntensity ν)]
      fun p ↦ ∫ a, ψ a p ∂μ) :
    ∫ a, itoLevyIntegralL2 N (φ a) ∂μ = itoLevyIntegralL2 N g := by
  have hgφ : g = ∫ a, φ a ∂μ :=
    Subtype.ext (Lp.ext (hg.trans (coeFn_integral_levyClosure_ae_eq N φ hφ ψ hψ hφψ).symm))
  rw [hgφ]
  exact (itoLevyIntegralL2 N).integral_comp_comm hφ

end StochasticFubini
end MathFinLib
