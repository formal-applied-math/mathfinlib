/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Rates.CIRRiccati
public import MathFinLib.Models.Rates.GaussianShortRateSDE
public import MathFinLib.Models.Rates.ShortRateMarket
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Brownian.SDE.FeynmanKac

/-!
# The bond price of a quadratic Gaussian short rate

The quadratic Gaussian family keeps a Gaussian state `X` and makes the short rate quadratic in it,

  `r_t = q X_t² + δ X_t + δ₀`,

so the rate is not Gaussian in general, and for `q > 0` it is bounded below, while the bond price is
still the exponential of a polynomial in the state. Guessing `P = exp(A + Bx + Cx²)` and matching
coefficients gives ordinary differential equations for `A` and `B` and a Riccati equation for `C`
(Bagaria ch. 12, remark "Quadratic Gaussian models", which states the form and the reduction to an
affine model on the enlarged state `(X, X²)`, and does not print the equations). This file carries
out the one-factor scalar case, in the slice `δ = 0` where the rate is `q X² + δ₀`, for `q ≥ 0` and
`κ² + 2σ²q > 0`:

  `P(t, T) = exp(A(τ) + C(τ) x²)`,  `τ = T − t`,  `x = X_t`,

with the loadings
`C = −q·cirBondB (2κ) (2σ√q)` — the CIR rate loading at mean reversion `2κ` and volatility
`2σ√q`, scaled by `−q`, which solves the Riccati equation `C' = 2σ²C² − 2κC − q`
(`hasDerivAt_qgBondC`) and is nonpositive at every nonnegative maturity (`qgBondC_nonpos`) —
and `A(τ) = ∫₀^τ (σ²C − δ₀)` (`hasDerivAt_qgBondA`), which for `κ, σ ≠ 0` and
`q > 0` is a CIR level loading less `δ₀τ` (`qgBondA_eq_cirBondA`). The price is the Feynman–Kac
formula `condExp_discounted_eq` for the state `X`: given `𝓕_t`,

  `𝔼[exp(−∫₀ᵀ (qX² + δ₀)) | 𝓕_t] = exp(−∫₀ᵗ (qX² + δ₀)) · exp(A(T − t) + C(T − t) X_t²)`

(`qgBondPrice_condExp`), at time zero `𝔼[exp(−∫₀ᵀ r)] = exp(A(T) + C(T) x₀²)` (`qgBondPrice_eq`),
and for `δ₀ ≥ 0` the rate is nonnegative so the price is at most one (`qgBondPrice_le_one`).

In the slice `δ = 0` the domination that the Feynman–Kac formula asks for is elementary: the rate is
at least `δ₀`, and the exponent `A + Cx²` is at most `A`, because `C ≤ 0`. For `δ ≠ 0` there is also
a linear loading `B`, which solves `B' = (2σ²C − κ)B − δ`, and the exponent `A + Bx + Cx²` is no
longer at most `A`. A state that reverts to a nonzero level brings in such a loading too. These
cases, and `q < 0`, are not derived here.

The state equation `dX = −κX dt + σ dB` has the explicit solution
`gaussRatePath (fun _ ↦ 0) κ σ x₀ B` (`isScalarSDESolution_gaussRatePath_zero_forcing`), which
shows that the hypotheses of the price theorem can be met.

## Main definitions

* `qgBondC`: the quadratic loading `C = −q·cirBondB (2κ) (2σ√q)`, the coefficient of `x²` in the
  bond-price exponent.
* `qgBondA`: the level loading `A(τ) = ∫₀^τ (σ²C − δ₀)`.

## Main results

The equations, the continuity of the loadings and the prices assume `q ≥ 0` and `κ² + 2σ²q > 0`.

* `hasDerivAt_qgBondC`, `qgBondC_nonpos` — the Riccati equation of `C`, and `C ≤ 0` for `τ ≥ 0`.
* `hasDerivAt_qgBondA`, `qgBondA_nonpos` — the level equation of `A`, and `A ≤ 0` for `τ, δ₀ ≥ 0`.
* `qgBondC_zero`, `qgBondA_zero`, `continuous_qgBondC`, `continuous_qgBondA` — the loadings vanish
  at zero maturity and are continuous.
* `qgBondA_eq_cirBondA` — `A` in closed form, through the CIR level loading, for `κ, σ ≠ 0` and
  `q > 0`.
* `qgBondPrice_condExp` — the bond price at `t`: the discounted exponential of the quadratic
  Gaussian rate given `𝓕_t` is `exp(−∫₀ᵗ r) · exp(A(T−t) + C(T−t) X_t²)`.
* `qgBondPrice_eq` — the bond price at `0`: `exp(A(T) + C(T) x₀²)`.
* `qgBondPrice_le_one` — at `q, δ₀ ≥ 0` the rate is nonnegative and the price is at most one.
* `isScalarSDESolution_gaussRatePath_zero_forcing` — the OU state satisfies the state equation.
* `price_zeroCouponBond_qg` — the zero-coupon bond is a market price: in the market of the
  quadratic Gaussian short rate, the bond of maturity `T' ≤ T` is worth `exp(A(T') + C(T') x₀²)`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 12, remark
  "Quadratic Gaussian models"

## Tags

quadratic Gaussian model, quadratic term structure, short rate, bond price, Riccati equation,
Feynman–Kac formula, Ornstein–Uhlenbeck, positive rates, MSC 91G30, MSC 60J60, JEL E43
-/

@[expose] public section

namespace MathFinLib.Rates

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.Contracts
open scoped NNReal
open MathFinLib.FilteredIto
open MathFinLib.AdaptedDrift (driftPath driftPath_zero driftPath_const
  driftPath_add_of_integrableOn driftPath_nonneg)
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc integrableOn_Ioc_of_continuousOn)

/-- The **quadratic loading** of the one-factor quadratic Gaussian short rate with OU state
`dX = −κX dt + σ dB` and rate `q X² + δ₀`: the coefficient of `x²` in the bond-price exponent
`exp(A(τ) + C(τ) x²)`. It is the CIR rate loading at mean reversion `2κ` and volatility `2σ√q`,
scaled by `−q`. It is meaningful for `q ≥ 0` and `κ² + 2σ²q > 0`, which the price theorems assume:
for `q < 0` Lean's `√q` is `0`, and where `κ² + 2σ²q = 0` the closed form divides by zero. -/
noncomputable def qgBondC (κ σ q τ : ℝ) : ℝ :=
  -q * cirBondB (2 * κ) (2 * σ * Real.sqrt q) τ

/-- **The quadratic loading solves its Riccati equation** `C' = 2σ²C² − 2κC − q`, for
`q ≥ 0` and `κ² + 2σ²q > 0`; its initial value is `qgBondC_zero`. The proof transports
`hasDerivAt_cirBondB` from `(2κ, 2σ√q)`, where it reads `B' = 1 − 2κB − 2σ²qB²`, to `C = −qB`. -/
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

/-- The quadratic loading is continuous, for `q ≥ 0` and `κ² + 2σ²q > 0`. -/
theorem continuous_qgBondC {κ σ q : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) :
    Continuous (qgBondC κ σ q) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_qgBondC hq hγq τ).continuousAt

/-- The **level loading** of the price exponent: `A(τ) = ∫₀^τ (σ²C(s) − δ₀) ds`, so that
`A(0) = 0` (`qgBondA_zero`) and, for `q ≥ 0` and `κ² + 2σ²q > 0`, `A' = σ²C − δ₀`
(`hasDerivAt_qgBondA`). -/
noncomputable def qgBondA (κ σ q δ₀ τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..τ, (σ ^ 2 * qgBondC κ σ q x - δ₀)

/-- **The level loading solves its level equation** `A' = σ²C − δ₀`, for `q ≥ 0` and
`κ² + 2σ²q > 0`. -/
theorem hasDerivAt_qgBondA {κ σ q δ₀ : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) (τ : ℝ) :
    HasDerivAt (qgBondA κ σ q δ₀) (σ ^ 2 * qgBondC κ σ q τ - δ₀) τ := by
  have hf : Continuous fun x ↦ σ ^ 2 * qgBondC κ σ q x - δ₀ :=
    ((continuous_qgBondC hq hγq).const_mul (σ ^ 2)).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- The level loading starts at zero. -/
theorem qgBondA_zero (κ σ q δ₀ : ℝ) : qgBondA κ σ q δ₀ 0 = 0 := by
  simp [qgBondA]

/-- The level loading is continuous, for `q ≥ 0` and `κ² + 2σ²q > 0`. -/
theorem continuous_qgBondA {κ σ q δ₀ : ℝ} (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) :
    Continuous (qgBondA κ σ q δ₀) :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_qgBondA hq hγq τ).continuousAt

/-- **The level loading in closed form**: for `κ, σ ≠ 0` and `q > 0` it is the CIR level loading at
mean reversion `2κ`, mean level `σ²q/(2κ)` and volatility `2σ√q`, less `δ₀τ`. -/
theorem qgBondA_eq_cirBondA {κ σ q : ℝ} (hκ : κ ≠ 0) (hσ : σ ≠ 0) (hq : 0 < q) (δ₀ τ : ℝ) :
    qgBondA κ σ q δ₀ τ
      = cirBondA (2 * κ) (σ ^ 2 * q / (2 * κ)) (2 * σ * Real.sqrt q) τ - δ₀ * τ := by
  have hs : 2 * σ * Real.sqrt q ≠ 0 := mul_ne_zero (by simpa using hσ) (Real.sqrt_pos.2 hq).ne'
  have h (t : ℝ) : HasDerivAt
      (fun u ↦ cirBondA (2 * κ) (σ ^ 2 * q / (2 * κ)) (2 * σ * Real.sqrt q) u - δ₀ * u)
      (σ ^ 2 * qgBondC κ σ q t - δ₀) t :=
    ((hasDerivAt_cirBondA (2 * κ) (σ ^ 2 * q / (2 * κ)) hs t).sub
      ((hasDerivAt_id' t).const_mul δ₀)).congr_deriv (by
        rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hκ), qgBondC]
        ring)
  have hc : Continuous fun t ↦ σ ^ 2 * qgBondC κ σ q t - δ₀ :=
    ((continuous_qgBondC hq.le (by positivity)).const_mul _).sub continuous_const
  rw [qgBondA, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t)
    (hc.intervalIntegrable _ _), cirBondA_zero]
  ring

/-- **The level loading is nonpositive** at every maturity `τ ≥ 0`, for `q, δ₀ ≥ 0` and
`κ² + 2σ²q > 0`: the integrand `σ²C − δ₀` is nonpositive there, since `C ≤ 0`. -/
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

/-! ### The price as the Feynman–Kac formula -/

/-- The exponent of the quadratic Gaussian bond price at `(t, x)` for maturity `T`:
`A(T − t) + C(T − t)·x²`. -/
private noncomputable def qgExponent (κ σ q δ₀ T : ℝ) (p : ℝ × (Unit → ℝ)) : ℝ :=
  qgBondA κ σ q δ₀ (T - p.1) + qgBondC κ σ q (T - p.1) * p.2 () ^ 2

/-- The candidate price function `u(t, x) = exp(A(T − t) + C(T − t)·x²)` of the quadratic
Gaussian model: it pays one at maturity, where `A(0) = C(0) = 0`. -/
private noncomputable def qgPriceFun (κ σ q δ₀ T : ℝ) (p : ℝ × (Unit → ℝ)) : ℝ :=
  Real.exp (qgExponent κ σ q δ₀ T p)

/-- Its derivative in time: `u·(−A′ − C′·x²)`. -/
private noncomputable def qgPriceFunT (κ σ q δ₀ T : ℝ) (p : ℝ × (Unit → ℝ)) : ℝ :=
  qgPriceFun κ σ q δ₀ T p
    * (-(σ ^ 2 * qgBondC κ σ q (T - p.1) - δ₀)
      - (2 * σ ^ 2 * qgBondC κ σ q (T - p.1) ^ 2 - 2 * κ * qgBondC κ σ q (T - p.1) - q)
        * p.2 () ^ 2)

/-- Its derivative in the state: `u·2Cx`. -/
private noncomputable def qgPriceFunX (κ σ q δ₀ T : ℝ) (_ : Unit) (p : ℝ × (Unit → ℝ)) : ℝ :=
  qgPriceFun κ σ q δ₀ T p * (2 * qgBondC κ σ q (T - p.1) * p.2 ())

/-- Its second derivative in the state: `u·(2C + 4C²x²)`. -/
private noncomputable def qgPriceFunXX (κ σ q δ₀ T : ℝ) (_ _ : Unit) (p : ℝ × (Unit → ℝ)) : ℝ :=
  qgPriceFun κ σ q δ₀ T p
    * (2 * qgBondC κ σ q (T - p.1) + 4 * qgBondC κ σ q (T - p.1) ^ 2 * p.2 () ^ 2)

private lemma hasDerivAt_qgExponent_time {κ σ q δ₀ T x : ℝ}
    (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ qgExponent κ σ q δ₀ T (t + s, fun _ ↦ x))
      (-(σ ^ 2 * qgBondC κ σ q (T - t) - δ₀)
        - (2 * σ ^ 2 * qgBondC κ σ q (T - t) ^ 2 - 2 * κ * qgBondC κ σ q (T - t)
              - q) * x ^ 2) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ qgBondA κ σ q δ₀ ((T - t) - s))
      (-(σ ^ 2 * qgBondC κ σ q (T - t) - δ₀)) 0 :=
    HasDerivAt.comp_const_sub (T - t) 0
      (by rw [sub_zero]; exact hasDerivAt_qgBondA hq hγq (T - t))
  have h2 : HasDerivAt (fun s : ℝ ↦ qgBondC κ σ q ((T - t) - s))
      (-(2 * σ ^ 2 * qgBondC κ σ q (T - t) ^ 2 - 2 * κ * qgBondC κ σ q (T - t) - q)) 0 :=
    HasDerivAt.comp_const_sub (T - t) 0
      (by rw [sub_zero]; exact hasDerivAt_qgBondC hq hγq (T - t))
  have h3 := h1.add (h2.mul_const (x ^ 2))
  have hsub : ∀ s : ℝ, T - (t + s) = T - t - s := fun s ↦ by ring
  refine h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv (by ring)
  simp only [Pi.add_apply, qgExponent, hsub]

private lemma hasC12On_qgPriceFun {κ σ q δ₀ T : ℝ} (hq : 0 ≤ q)
    (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) :
    HasC12On (qgPriceFun κ σ q δ₀ T) (qgPriceFunT κ σ q δ₀ T) (qgPriceFunX κ σ q δ₀ T)
      (qgPriceFunXX κ σ q δ₀ T) univ := by
  have hTsub : Continuous fun p : (ℝ × (Unit → ℝ)) ↦ (T - p.1 : ℝ) := by fun_prop
  have hx : Continuous fun p : ℝ × (Unit → ℝ) ↦ (p.2 () : ℝ) := by fun_prop
  have hx2 : Continuous fun p : ℝ × (Unit → ℝ) ↦ (p.2 () : ℝ) ^ 2 := by fun_prop
  have hAt : Continuous fun p : ℝ × (Unit → ℝ) ↦ qgBondA κ σ q δ₀ (T - p.1) :=
    (continuous_qgBondA hq hγq).comp hTsub
  have hCt : Continuous fun p : ℝ × (Unit → ℝ) ↦ qgBondC κ σ q (T - p.1) :=
    (continuous_qgBondC hq hγq).comp hTsub
  have hCt2 : Continuous fun p : ℝ × (Unit → ℝ) ↦ (qgBondC κ σ q (T - p.1)) ^ 2 := hCt.pow 2
  have hU : Continuous (qgPriceFun κ σ q δ₀ T) := by
    unfold qgPriceFun qgExponent
    fun_prop
  have hUt : Continuous (qgPriceFunT κ σ q δ₀ T) := by
    unfold qgPriceFunT qgPriceFun qgExponent
    fun_prop
  have hUx : ∀ i : Unit, Continuous (qgPriceFunX κ σ q δ₀ T i) := by
    intro i
    unfold qgPriceFunX qgPriceFun qgExponent
    fun_prop
  have hUxx : ∀ i k : Unit, Continuous (qgPriceFunXX κ σ q δ₀ T i k) := by
    intro i k
    unfold qgPriceFunXX qgPriceFun qgExponent
    fun_prop
  refine
    { time p _ := by
        rw [HasLineDerivAt]
        have h := (@hasDerivAt_qgExponent_time κ σ q δ₀ T (p.2 ()) hq hγq p.1).exp
        have hval : Real.exp (qgExponent κ σ q δ₀ T (p.1 + 0, fun _ ↦ p.2 ()))
            = qgPriceFun κ σ q δ₀ T p := by
          simp only [add_zero, qgPriceFun, qgExponent]
        exact (h.congr_deriv (by rw [hval, qgPriceFunT])).congr_of_eventuallyEq
          (.of_forall fun s ↦ by
            have hp : p + s • (1, 0) = (p.1 + s, fun _ ↦ p.2 ()) := by
              apply Prod.ext
              · simp
              · funext u
                rw [show u = () from Subsingleton.elim _ _]
                simp
            simp only [hp]
            rfl)
      space i p _ := by
        rw [HasLineDerivAt]
        have hE : HasDerivAt
            (fun s : ℝ ↦ qgExponent κ σ q δ₀ T (p.1, fun _ ↦ p.2 () + s))
            (qgBondC κ σ q (T - p.1) * 2 * p.2 ()) 0 :=
          (HasDerivAt.const_add (qgBondA κ σ q δ₀ (T - p.1))
            (HasDerivAt.const_mul (qgBondC κ σ q (T - p.1))
              (HasDerivAt.pow ((hasDerivAt_id' (0 : ℝ)).const_add (p.2 ())) 2))).congr_deriv
            (by ring) |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
        have hval : Real.exp (qgExponent κ σ q δ₀ T (p.1, fun _ ↦ p.2 ()))
            * (qgBondC κ σ q (T - p.1) * 2 * p.2 ())
            = qgPriceFunX κ σ q δ₀ T i p := by
          simp only [qgPriceFunX, qgPriceFun, qgExponent]
          ring
        exact (hE.exp.congr_deriv (by rw [add_zero]; exact hval)).congr_of_eventuallyEq
          (.of_forall fun s ↦ by
            have hp : p + s • (0, Pi.single i 1) = (p.1, fun _ ↦ p.2 () + s) := by
              apply Prod.ext
              · simp
              · funext u
                simp
            simp only [hp]
            rfl)
      space_space i k p _ := by
        rw [HasLineDerivAt]
        have hE : HasDerivAt
            (fun s : ℝ ↦ qgExponent κ σ q δ₀ T (p.1, fun _ ↦ p.2 () + s))
            (qgBondC κ σ q (T - p.1) * 2 * p.2 ()) 0 :=
          (HasDerivAt.const_add (qgBondA κ σ q δ₀ (T - p.1))
            (HasDerivAt.const_mul (qgBondC κ σ q (T - p.1))
              (HasDerivAt.pow ((hasDerivAt_id' (0 : ℝ)).const_add (p.2 ())) 2))).congr_deriv
            (by ring) |>.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
        have he1 := hE.exp
        have he2 : HasDerivAt
            (fun s : ℝ ↦ 2 * qgBondC κ σ q (T - p.1) * (p.2 () + s))
            (2 * qgBondC κ σ q (T - p.1)) 0 :=
          (HasDerivAt.const_mul (2 * qgBondC κ σ q (T - p.1))
            ((hasDerivAt_id' (0 : ℝ)).const_add (p.2 ()))).congr_deriv (by ring)
        have h := he1.mul he2
        refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
        · have hp : ∀ j : Unit, p + s • (0, Pi.single j 1) = (p.1, fun _ ↦ p.2 () + s) := by
            intro j
            apply Prod.ext
            · simp
            · funext u
              simp
          simp only [hp, qgPriceFunX]
          rfl
        · simp only [add_zero, qgPriceFunXX, qgPriceFun, qgExponent]
          ring
      continuousOn := hU.continuousOn
      continuousOn_time := hUt.continuousOn
      continuousOn_space i := (hUx i).continuousOn
      continuousOn_space_space i k := (hUxx i k).continuousOn }

/-! ### The bond price -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {κ σ q δ₀ x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- **The bond price of the quadratic Gaussian short rate** (the `δ = 0` slice: the rate is
`q X² + δ₀`). Let the state `X` solve `dX = −κX dt + σ dB` on `[0, T]` from `x₀` for a Brownian
motion `B` of `ℱ` with continuous paths, with `q ≥ 0` and `κ² + 2σ²q > 0`. For `t ≤ T`,

  `𝔼[exp(−∫₀ᵀ (qX² + δ₀)) | ℱ_t] = exp(−∫₀ᵗ (qX² + δ₀)) · exp(A(T − t) + C(T − t) X_t²)`

almost surely: the price at `t` of one unit paid at `T` is
`exp(qgBondA κ σ q δ₀ (T − t) + qgBondC κ σ q (T − t) X_t²)`, with the loadings of this file.
The measure is read as the pricing measure. The proof is the Feynman–Kac formula
`condExp_discounted_eq` for `u(t, x) = exp(A(T − t) + C(T − t) x²)`. Its differential equation is
the pair of loading equations `A' = σ²C − δ₀` and `C' = 2σ²C² − 2κC − q`, and the domination uses
`q ≥ 0`, `C ≤ 0` and the bound of `A` on `[0, T]`. -/
theorem qgBondPrice_condExp
    (hBc : ∀ j ω, Continuous fun s ↦ B j s ω)
    (hX : IsScalarSDESolution hB (fun _ r ↦ -κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ x₀) X)
    (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) {t : ℝ≥0} (ht : t ≤ T) :
    μ[fun ω ↦ Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T ω) | ℱ t]
      =ᵐ[μ] fun ω ↦ Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) t ω)
        * Real.exp (qgBondA κ σ q δ₀ ↑(T - t) + qgBondC κ σ q ↑(T - t) * X t ω ^ 2) := by
  classical
  have hb : Measurable (Function.uncurry fun (s : ℝ≥0) (r : ℝ) ↦ -κ * r) := by fun_prop
  have hXd : HasItoDifferential hB T X (fun s ω ↦ -κ * X s ω) fun _ _ _ ↦ σ :=
    hX.hasItoDifferential hBc hb
  have hadapt : StronglyAdapted ℱ (fun s ω ↦ q * X s ω ^ 2 + δ₀) := fun s ↦
    ((((hX.adapted s).measurable.pow_const 2).const_mul q).add
      measurable_const).stronglyMeasurable
  have hρpred : IsStronglyPredictable ℱ (fun s ω ↦ q * X s ω ^ 2 + δ₀) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hadapt fun ω _ ↦
      ((((hX.continuous ω).pow 2).const_mul q).add continuous_const).continuousWithinAt
  have hρi : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ q * X s ω ^ 2 + δ₀) (Ioc 0 T) timeMeasure :=
    ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn
      (((((hX.continuous ω).pow 2).const_mul q).add continuous_const)).continuousOn
  have hpathC : Continuous fun s : ℝ≥0 ↦ qgBondC κ σ q (↑T - ↑s) :=
    (continuous_qgBondC hq hγq).comp (continuous_const.sub NNReal.continuous_coe)
  have hpathA : Continuous fun s : ℝ≥0 ↦ qgBondA κ σ q δ₀ (↑T - ↑s) :=
    (continuous_qgBondA hq hγq).comp (continuous_const.sub NNReal.continuous_coe)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun s : ℝ≥0 ↦ qgPriceFun κ σ q δ₀ T (↑s, fun _ ↦ X s ω))
      (𝓝[<] T) (𝓝 (qgPriceFun κ σ q δ₀ T (↑T, fun _ ↦ X T ω))) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hXω : Continuous fun s : ℝ≥0 ↦ X s ω := hX.continuous ω
    have hc : Continuous fun s : ℝ≥0 ↦ qgPriceFun κ σ q δ₀ T (↑s, fun _ ↦ X s ω) := by
      unfold qgPriceFun qgExponent
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm : ∀ s ≤ T, StronglyMeasurable[ℱ s]
      fun ω ↦ qgPriceFun κ σ q δ₀ T (↑s, fun _ ↦ X s ω) := by
    intro s _
    simp only [qgPriceFun, qgExponent]
    exact (Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul (continuous_pow 2)))).comp_stronglyMeasurable
      (hX.adapted s)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).exists_bound_of_continuousOn
    (continuous_qgBondA hq hγq).continuousOn
  have hVG : ∀ᵐ ω ∂μ, ∀ u ≤ T,
      |Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) u ω)
        * qgPriceFun κ σ q δ₀ T (↑u, fun _ ↦ X u ω)| ≤ Real.exp (K + |δ₀| * ↑T) := by
    refine ae_of_all _ fun ω u hu ↦ ?_
    have hadd : driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) u ω
        = driftPath (fun s ω ↦ q * X s ω ^ 2) u ω + driftPath (fun _ _ ↦ δ₀) u ω :=
      driftPath_add_of_integrableOn
        (integrableOn_Ioc_of_continuousOn
          ((((hX.continuous ω).pow 2).const_mul q)).continuousOn)
        (integrableOn_Ioc_of_continuousOn continuousOn_const)
    have hnonneg : 0 ≤ driftPath (fun s ω ↦ q * X s ω ^ 2) u ω :=
      driftPath_nonneg (b := fun s ω ↦ q * X s ω ^ 2) (ω := ω)
        (fun s ↦ mul_nonneg hq (sq_nonneg (X s ω))) u
    have hconst : driftPath (fun _ _ ↦ δ₀) u ω = ↑u * δ₀ := driftPath_const δ₀ u ω
    have hTu : (0 : ℝ) ≤ ↑T - ↑u := sub_nonneg.2 (NNReal.coe_le_coe.2 hu)
    have hAub : qgBondA κ σ q δ₀ (↑T - ↑u) ≤ K := by
      have hmem : ((T : ℝ) - (u : ℝ)) ∈ Icc (0 : ℝ) (T : ℝ) :=
        ⟨hTu, by linarith [NNReal.coe_nonneg u]⟩
      exact le_trans (le_abs_self _) (hK _ hmem)
    have hCub : qgBondC κ σ q (↑T - ↑u) * X u ω ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (qgBondC_nonpos hq hTu) (sq_nonneg (X u ω))
    have htime : |↑u * δ₀| ≤ |δ₀| * ↑T := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg u), mul_comm ↑u |δ₀|]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hu) (abs_nonneg δ₀)
    have huδ₀lo : -(|δ₀| * ↑T) ≤ ↑u * δ₀ := (abs_le.1 htime).1
    have huδ₀hi : ↑u * δ₀ ≤ |δ₀| * ↑T := (abs_le.1 htime).2
    have hpf : 0 ≤ qgPriceFun κ σ q δ₀ ↑T (↑u, fun _ ↦ X u ω) := by
      simp only [qgPriceFun, qgExponent]
      positivity
    have hed : 0 ≤ Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) u ω) :=
      Real.exp_nonneg _
    rw [abs_of_nonneg (mul_nonneg hed hpf), hadd, hconst]
    simp only [qgPriceFun, qgExponent]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  have hG : Integrable (fun _ ↦ Real.exp (K + |δ₀| * ↑T)) μ := integrable_const _
  have hXU : ∀ᵐ ω ∂μ, ∀ s < T, (↑s, fun _ : Unit ↦ X s ω) ∈ (univ : Set (ℝ × (Unit → ℝ))) :=
    ae_of_all _ fun _ _ _ ↦ mem_univ _
  have hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, s < T →
      itoDriftND (ι := Unit) (J := Unit)
        (qgPriceFunT κ σ q δ₀ T) (qgPriceFunX κ σ q δ₀ T) (qgPriceFunXX κ σ q δ₀ T)
        (↑s, fun _ ↦ X s ω) (fun _ ↦ -κ * X s ω) (fun _ _ ↦ σ)
        = (q * X s ω ^ 2 + δ₀) * qgPriceFun κ σ q δ₀ T (↑s, fun _ ↦ X s ω) := by
    refine ae_of_all _ fun ω ↦ ae_of_all _ fun s _ ↦ ?_
    simp only [itoDriftND, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
      qgPriceFunT, qgPriceFunX, qgPriceFunXX, qgPriceFun, qgExponent]
    ring
  have hFK := HasItoDifferential.condExp_discounted_eq (ι := Unit) (J := Unit) (U := univ)
    (X := fun _ s ω ↦ X s ω) (a := fun _ s ω ↦ -κ * X s ω) (σ := fun _ _ _ _ ↦ σ)
    (ρ := fun s ω ↦ q * X s ω ^ 2 + δ₀) (u := qgPriceFun κ σ q δ₀ T)
    (u_t := qgPriceFunT κ σ q δ₀ T) (u_x := qgPriceFunX κ σ q δ₀ T)
    (u_xx := qgPriceFunXX κ σ q δ₀ T) (G := fun _ ↦ Real.exp (K + |δ₀| * ↑T))
    hBc (fun _ ↦ hXd) hρpred hρi isOpen_univ (hasC12On_qgPriceFun hq hγq) hXU hpde hlim hm hG
    hVG ht
  simpa only [qgPriceFun, qgExponent, sub_self, qgBondA_zero, qgBondC_zero, zero_add, zero_mul,
    Real.exp_zero, mul_one, NNReal.coe_sub ht] using hFK

/-- **The bond price at time zero**: `𝔼[exp(−∫₀ᵀ (qX² + δ₀))] = exp(A(T) + C(T) x₀²)`, under
the hypotheses of `qgBondPrice_condExp`. -/
theorem qgBondPrice_eq
    (hBc : ∀ j ω, Continuous fun s ↦ B j s ω)
    (hX : IsScalarSDESolution hB (fun _ r ↦ -κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ x₀) X)
    (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) :
    ∫ ω, Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T ω) ∂μ
      = Real.exp (qgBondA κ σ q δ₀ ↑T + qgBondC κ σ q ↑T * x₀ ^ 2) := by
  have h : μ[fun ω ↦ Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T ω) | ℱ 0]
      =ᵐ[μ] fun _ ↦ Real.exp (qgBondA κ σ q δ₀ ↑T + qgBondC κ σ q ↑T * x₀ ^ 2) := by
    filter_upwards [qgBondPrice_condExp hBc hX hq hγq (zero_le : (0 : ℝ≥0) ≤ T),
      hX.zero_ae hBc] with ω h1 h2
    rw [h1, driftPath_zero, neg_zero, Real.exp_zero, one_mul, h2, tsub_zero]
  exact integral_eq_of_condExp_ae_eq_const (ℱ.le 0) h

/-- **The bond price is at most one** if `δ₀ ≥ 0`, under the hypotheses of `qgBondPrice_condExp`.
Then the rate is nonnegative. In the exponent, `C ≤ 0` because `q ≥ 0`, and `A ≤ 0` because
`C ≤ 0` and `δ₀ ≥ 0`. -/
theorem qgBondPrice_le_one
    (hBc : ∀ j ω, Continuous fun s ↦ B j s ω)
    (hX : IsScalarSDESolution hB (fun _ r ↦ -κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ x₀) X)
    (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) (hδ₀ : 0 ≤ δ₀) :
    ∫ ω, Real.exp (-driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T ω) ∂μ ≤ 1 := by
  rw [qgBondPrice_eq hBc hX hq hγq, ← Real.exp_zero]
  exact Real.exp_le_exp.2
    (add_nonpos (qgBondA_nonpos hq hγq hδ₀ T.coe_nonneg)
      (mul_nonpos_of_nonpos_of_nonneg (qgBondC_nonpos hq T.coe_nonneg) (sq_nonneg x₀)))

/-- **The state equation has a solution**: the Ornstein–Uhlenbeck path, which is the Gaussian short
rate with zero forcing, solves `dX = −κX dt + σ dB` from `x₀` on every `[0, T]`, for a Brownian
motion `B` of `ℱ` with continuous paths. So the hypotheses of the price formula can be met. -/
theorem isScalarSDESolution_gaussRatePath_zero_forcing {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun s ↦ B s ω)
    (T : ℝ≥0) :
    IsScalarSDESolution (.singleton hB) (fun _ r ↦ -κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ x₀)
      (gaussRatePath (fun _ ↦ 0) κ σ x₀ B) := by
  rw [show (fun _ r ↦ -κ * r) = (fun t r ↦ (fun _ ↦ 0) t - κ * r) from by
    funext t r; simp [zero_sub]]
  exact isScalarSDESolution_gaussRatePath hB hBc continuous_const κ σ x₀ T

/-! ### The market of the quadratic Gaussian short rate -/

/-- The integral `∫₀ᵗ (qX² + δ₀) ds` has a finite mean: the maximum of a solution with Lipschitz
coefficients has a second moment. -/
private theorem integrable_driftPath_qgRate (hBc : ∀ j ω, Continuous fun s ↦ B j s ω)
    (hX : IsScalarSDESolution hB (fun _ r ↦ -κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ x₀) X)
    (hm : AEStronglyMeasurable (driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T) μ) :
    Integrable (driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T) μ := by
  have hL : IsLipschitzCoeff (fun _ (x : Unit → ℝ) (_ : Unit) ↦ -κ * x ())
      (fun _ _ (_ _ : Unit) ↦ σ) :=
    isLipschitzCoeff_scalar (lipschitzWith_smul (-κ)) fun _ ↦ LipschitzWith.const σ
  obtain ⟨K, hK⟩ := hL T
  have h1 := hX.lintegral_iSup_sq_le hBc hK
  refine ⟨hm, ?_⟩
  have h2 (ω : Ω) : ‖driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T ω‖ₑ
      ≤ (‖q‖ₑ * runningSup (fun s ↦ X s ω) T ^ 2 + ‖δ₀‖ₑ) * T := by
    calc ‖driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀) T ω‖ₑ
        ≤ ∫⁻ s in Ioc 0 T, ‖q * X s ω ^ 2 + δ₀‖ₑ ∂timeMeasure :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in Ioc 0 T, (‖q‖ₑ * runningSup (fun s ↦ X s ω) T ^ 2 + ‖δ₀‖ₑ) ∂timeMeasure :=
          setLIntegral_mono measurable_const fun s hs ↦ by
            refine (eNorm_add_le _ _).trans ?_
            rw [eNorm_mul, eNorm_pow]
            gcongr
            exact enorm_le_runningSup (fun s ↦ X s ω) hs.2
      _ = _ := by
          rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.ofReal_coe_nnreal]
  refine (lintegral_mono h2).trans_lt ?_
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ eNorm_ne_top, lintegral_const, measure_univ, mul_one]
  refine ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top eNorm_lt_top
    (h1.trans_lt ?_), eNorm_lt_top⟩) ENNReal.coe_lt_top
  simp [ENNReal.mul_lt_top_iff, ENNReal.pow_lt_top_iff]

/-- **The zero-coupon bond is a market price**: in the market of the quadratic Gaussian short rate
`qX² + δ₀`, whose numéraire is the bank account and whose assets are zero-coupon bonds, the bond of
maturity `T' ≤ T` is worth `exp(A(T') + C(T') x₀²)`, under the hypotheses of `qgBondPrice_condExp`.
The reference measure is the pricing measure (`Market.isPricingMeasure_ofShortRate`). -/
theorem price_zeroCouponBond_qg {ι : Type*} (τ : ι → ℝ≥0)
    (hBc : ∀ j ω, Continuous fun s ↦ B j s ω)
    (hX : IsScalarSDESolution hB (fun _ r ↦ -κ * r) (fun _ _ _ ↦ σ) T (fun _ ↦ x₀) X)
    (hq : 0 ≤ q) (hγq : 0 < κ ^ 2 + 2 * σ ^ 2 * q) {T' : ℝ≥0} (hT' : T' ≤ T) :
    (Market.ofShortRate μ ℱ (driftPath (fun s ω ↦ q * X s ω ^ 2 + δ₀)) τ).price μ
        (zeroCouponBond T')
      = Real.exp (qgBondA κ σ q δ₀ ↑T' + qgBondC κ σ q ↑T' * x₀ ^ 2) := by
  have hρ : IsStronglyPredictable ℱ (fun s ω ↦ q * X s ω ^ 2 + δ₀) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun s ↦ (((hX.adapted s).measurable.pow_const 2).const_mul q |>.add
        measurable_const).stronglyMeasurable)
      fun ω _ ↦ ((((hX.continuous ω).pow 2).const_mul q).add continuous_const).continuousWithinAt
  have hRa := AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyProgressive
    hρ.isStronglyProgressive
  have hc {s : ℝ≥0} (hs : s ≤ T) := condExp_of_stronglyMeasurable (ℱ.le s) (hRa s)
    (integrable_driftPath_qgRate hBc (hX.mono_horizon hBc hs)
      ((hRa s).mono (ℱ.le s)).aestronglyMeasurable)
  rw [Market.price_zeroCouponBond, ← qgBondPrice_eq hBc (hX.mono_horizon hBc hT') hq hγq]
  simp [Market.deflator, Market.ofShortRate, hc hT', hc (zero_le : (0 : ℝ≥0) ≤ T), driftPath_zero,
    Real.exp_neg]

end MathFinLib.Rates
