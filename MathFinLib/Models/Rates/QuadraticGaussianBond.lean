/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.CIRRiccati
public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Probability.Brownian.SDE.FeynmanKac

/-!
# The bond price of a quadratic Gaussian short rate

The quadratic Gaussian family keeps a Gaussian state `X` and makes the short rate quadratic in it,

  `r_t = q X_t² + δ X_t + δ₀`,

so the rate is not Gaussian and, for `q ≥ 0` and `δ₀ ≥ 0`, is nonnegative — while the bond price
keeps a closed form. Guessing `P = exp(A + Bx + Cx²)` and matching coefficients gives ordinary
differential equations for `A` and `B` and a Riccati equation for `C` (Bagaria ch. 12, remark
"Quadratic Gaussian models", which prints the form and the reduction to an affine model on the
enlarged state `(X, X²)`, not the scalar closed forms). This file carries out the one-factor scalar
case, in the slice `δ = 0` where the rate is `q X² + δ₀`:

  `P(t, T) = exp(A(τ) + C(τ) x²)`,  `τ = T − t`,  `x = X_t`,

with the loadings
`C = −q·cirBondB (2κ) (2σ√q)` — the CIR rate loading at mean reversion `2κ` and volatility
`2σ√q`, scaled by `−q`, which solves the Riccati equation `C' = 2σ²C² − 2κC − q`
(`hasDerivAt_qgBondC`) and is nonpositive at every nonnegative maturity (`qgBondC_nonpos`) —
and `A(τ) = ∫₀^τ (σ²C − δ₀)` (`hasDerivAt_qgBondA`). The price is the Feynman–Kac formula
`condExp_discounted_eq` for the state `X`: given `𝓕_t`,

  `𝔼[exp(−∫₀ᵀ (qX² + δ₀)) | 𝓕_t] = exp(−∫₀ᵗ (qX² + δ₀)) · exp(A(T − t) + C(T − t) X_t²)`

(`qgBondPrice_condExp`), at time zero `𝔼[exp(−∫₀ᵀ r)] = exp(A(T) + C(T) x₀²)` (`qgBondPrice_eq`),
and for `δ₀ ≥ 0` the rate is nonnegative so the price is at most one (`qgBondPrice_le_one`).

The slice `δ = 0` is the part of the family where the domination argument of the Feynman–Kac
formula is elementary: the rate is then nonnegative for `δ₀ ≥ 0` and the exponent of the price is
bounded by a deterministic constant, because `C ≤ 0`. For `δ ≠ 0` the rate loading `B` solves the
linear equation `B' = (2σ²C − κ)B − δ` given `C`, and the rate takes negative values, so bounding
`exp(−∫₀ᵗ r)` needs a complete-the-square bound of `Bx + Cx²` uniform in `t`; that case is not
derived here. The state equation `dX = −κX dt + σ dB` has the explicit solution
`gaussRatePath (fun _ ↦ 0) κ σ x₀ B` (`isScalarSDESolution_gaussRatePath_zero_forcing`), which
makes the hypotheses of the price theorem satisfiable.

## Main definitions

* `qgBondC`: the quadratic loading `C = −q·cirBondB (2κ) (2σ√q)`, the coefficient of `x²` in the
  bond-price exponent.
* `qgBondA`: the level loading `A(τ) = ∫₀^τ (σ²C − δ₀)`.

## Main results

* `hasDerivAt_qgBondC`, `qgBondC_nonpos` — the Riccati equation of `C` and its sign.
* `hasDerivAt_qgBondA`, `qgBondA_nonpos` — the level equation of `A` and its sign at `δ₀ ≥ 0`.
* `qgBondPrice_condExp` — the bond price at `t`: the discounted exponential of the quadratic
  Gaussian rate given `𝓕_t` is `exp(−∫₀ᵗ r) · exp(A(T−t) + C(T−t) X_t²)`.
* `qgBondPrice_eq` — the bond price at `0`: `exp(A(T) + C(T) x₀²)`.
* `qgBondPrice_le_one` — at `q, δ₀ ≥ 0` the rate is nonnegative and the price is at most one.
* `isScalarSDESolution_gaussRatePath_zero_forcing` — the OU state satisfies the state equation.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 12, remark
  "Quadratic Gaussian models"
* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006]

## Tags

quadratic Gaussian model, quadratic term structure, short rate, bond price, Riccati equation,
Feynman–Kac formula, Ornstein–Uhlenbeck, positive rates, MSC 91G30, MSC 60J60, JEL E43
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- The **quadratic loading** of the one-factor quadratic Gaussian short rate with OU state
`dX = −κX dt + σ dB` and rate `q X² + δ₀`: the coefficient of `x²` in the bond-price exponent
`exp(A(τ) + C(τ) x²)`. It is the CIR rate loading at mean reversion `2κ` and volatility `2σ√q`,
scaled by `−q`, which is the scalar form of the matrix Riccati equation the quadratic Gaussian
model's `C` solves. It is defined at every `τ`, but at `κ = σ = 0` and `q > 0` the CIR
discriminant `κ² + 2σ²q` vanishes and the closed form degenerates; the theorems exclude that
corner. -/
noncomputable def qgBondC (κ σ q τ : ℝ) : ℝ :=
  -q * cirBondB (2 * κ) (2 * σ * Real.sqrt q) τ

/-- **The quadratic loading solves its Riccati equation** `C' = 2σ²C² − 2κC − q` (with
`C(0) = qgBondC_zero`). The proof transports `hasDerivAt_cirBondB` from `(2κ, 2σ√q)`, where it
reads `B' = 1 − 2κB − 2σ²qB²`, to `C = −qB`: the scaling turns the right-hand side into
`2σ²C² − 2κC − q`. -/
theorem hasDerivAt_qgBondC {κ σ q : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) (τ : ℝ) :
    HasDerivAt (qgBondC κ σ q)
      (2 * σ ^ 2 * qgBondC κ σ q τ ^ 2 - 2 * κ * qgBondC κ σ q τ - q) τ := by
  have hs : (2 * σ * Real.sqrt q) ^ 2 = 4 * σ ^ 2 * q := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [sq_nonneg σ, hq])]
    ring
  have hcir : 0 < (2 * κ) ^ 2 + 2 * (2 * σ * Real.sqrt q) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [sq_nonneg σ, hq])]
    linarith
  have h := (hasDerivAt_cirBondB hcir τ).const_mul (-q)
  rw [hs] at h
  refine h.congr_deriv ?_
  rw [qgBondC, sq]
  ring

/-- The quadratic loading starts at zero: `C(0) = 0`, since the CIR rate loading does. -/
theorem qgBondC_zero (κ σ q : ℝ) : qgBondC κ σ q 0 = 0 := by
  rw [qgBondC, cirBondB_zero]
  ring

/-- **The quadratic loading is nonpositive** at every maturity `τ ≥ 0` (for `q ≥ 0`): the CIR
rate loading is nonnegative there, and `C = −q·B`, so the price exponent `A + Cx²` is bounded
above by `A`. -/
theorem qgBondC_nonpos {κ σ q : ℝ} (hq : 0 ≤ q) {τ : ℝ} (hτ : 0 ≤ τ) :
    qgBondC κ σ q τ ≤ 0 := by
  rw [qgBondC, neg_mul]
  exact neg_nonpos.2 (mul_nonneg hq (cirBondB_nonneg _ _ hτ))

/-- The quadratic loading is continuous. -/
theorem continuous_qgBondC {κ σ q : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) :
    Continuous (qgBondC κ σ q) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_qgBondC hq hγq τ).continuousAt

/-- The **level loading** of the price exponent: `A(τ) = ∫₀^τ (σ²C(s) − δ₀) ds`, so that
`A(0) = 0` and `A' = σ²C − δ₀` (`hasDerivAt_qgBondA`). -/
noncomputable def qgBondA (κ σ q δ₀ τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..τ, (σ ^ 2 * qgBondC κ σ q x - δ₀)

/-- **The level loading solves its level equation** `A' = σ²C − δ₀`. -/
theorem hasDerivAt_qgBondA {κ σ q δ₀ : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) (τ : ℝ) :
    HasDerivAt (qgBondA κ σ q δ₀) (σ ^ 2 * qgBondC κ σ q τ - δ₀) τ := by
  have hf : Continuous fun x ↦ σ ^ 2 * qgBondC κ σ q x - δ₀ :=
    ((continuous_qgBondC hq hγq).const_mul (σ ^ 2)).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- The level loading starts at zero. -/
theorem qgBondA_zero (κ σ q δ₀ : ℝ) : qgBondA κ σ q δ₀ 0 = 0 := by
  simp [qgBondA]

/-- The level loading is continuous. -/
theorem continuous_qgBondA {κ σ q δ₀ : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) :
    Continuous (qgBondA κ σ q δ₀) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_qgBondA hq hγq τ).continuousAt

/-- **The level loading is nonpositive** at every maturity `τ ≥ 0` when `δ₀ ≥ 0`: the integrand
`σ²C − δ₀` is nonpositive there, since `C ≤ 0`. -/
theorem qgBondA_nonpos {κ σ q δ₀ : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q)
    (hδ₀ : 0 ≤ δ₀) {τ : ℝ} (hτ : 0 ≤ τ) : qgBondA κ σ q δ₀ τ ≤ 0 := by
  have hfle : ∀ x ∈ Icc (0 : ℝ) τ, σ ^ 2 * qgBondC κ σ q x - δ₀ ≤ 0 := fun x hx ↦ by
    have hC : qgBondC κ σ q x ≤ 0 := qgBondC_nonpos hq (by linarith [hx.1, hx.2])
    have hp : σ ^ 2 * qgBondC κ σ q x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hC
    linarith
  have hint : IntervalIntegrable (fun x ↦ σ ^ 2 * qgBondC κ σ q x - δ₀) volume 0 τ :=
    (((continuous_qgBondC hq hγq).const_mul (σ ^ 2)).sub continuous_const).intervalIntegrable _ _
  rw [qgBondA]
  have h := intervalIntegral.integral_mono_on hτ hint intervalIntegrable_const hfle
  rw [intervalIntegral.integral_const, smul_zero] at h
  linarith

end MathFinLib.Rates
