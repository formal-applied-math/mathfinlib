/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Models.Rates.GSRPiecewiseVol
public import MathFinLib.Models.Rates.VasicekBondPriceAt
public import MathFinLib.Pricing.WienerIntegralForwardMeasure

/-!
# The GSR bond price at a time `t > 0`

`Models/Rates/GSRPiecewiseVol.lean` prices the zero-coupon bond at time `0` for a bounded measurable
volatility `σ(t)`. This file prices it at a later time `t ≤ T`, given the information
`𝓕_t = σ(B_s : s ≤ t)` of the driving Brownian motion:

  `𝔼[exp(−∫₀ᵀ r) | 𝓕_t] = exp(−∫₀ᵗ r)·A(t, T)·exp(−B(T − t)·r_t)`   almost surely, for `κ ≠ 0`,

with the Vasicek coefficient `B`, the short rate `r_t = m_t + ∫₀ᵗ σ(u) e^{−κ(t−u)} dB_u`
(`gsrShortRate`) and `A(t, T) = exp(−θ(τ − B(τ)) + Var_{(t,T]}/2)`, `τ = T − t`, where the
variance is that of the remainder `∫_t^T σ(u) g_T(u) dB_u` (`gsrBondV κ σ t T`). Unlike the Vasicek
coefficient, `A` depends on `t` and `T` separately and not only on `T − t`, because the volatility
depends on time.

It is the instance of `condExp_exp_neg_wienerIntegralLp` (`Models/Rates/VasicekBondPriceAt.lean`) at
the GSR kernel: the Vasicek mean identity is unchanged, and the kernel seen from `t` splits as
`σ(u) g_T(u) = σ(u) g_t(u) + B(T − t)·σ(u) e^{−κ(t−u)}` on `(0, t]`.

## Main definitions

* `gsrShortKernel`, `gsrShortKernelLp`: the GSR short-rate kernel `u ↦ σ(u)·e^{−κ(t−u)}`, and
  the same kernel as an element of `L²((0, t])`.
* `gsrShortRate`: the GSR short rate `r_t = m_t + ∫₀ᵗ σ(u) e^{−κ(t−u)} dB_u` in its Wiener
  representation.
* `gsrBondA`: the GSR affine coefficient `A(t, T)`.
* `gsrShortRateV`: the variance `∫ σ(u)² e^{−2κ(t−u)} du` of the short rate over a window `(a, t]`.

## Main results

* `kernelRestrict_gsrKernelLp`: the GSR kernel seen from `t`.
* `gsrBondPrice_condExp`: the conditional discount factor, affine in `r_t`.
* `gsrShortRateV_steps`: the variance in closed form, for a volatility constant on pieces.
* `gsrShortRateV_pos_iff`, `gsrShortRateV_pos`, `gsrShortRateV_steps_pos`: the variance is positive
  exactly when the volatility does not vanish almost everywhere on the window. Two sufficient
  conditions follow: on a nonempty window, a volatility that never vanishes; on `(0, t]` with
  `t > 0`, positive breakpoints and a first piece that is not zero.
* `gsrShortRateV_eq_vasicek`: at a constant volatility it is the Vasicek variance.
* `gsrShortRate_hasLaw_gaussian`, `gsrShortRate_hasLaw_forwardMeasure`: the law of `r_t`, under
  the pricing measure and under the `t`-forward measure (the same variance, the mean shifted by
  minus the covariance with `∫₀ᵗ r`), which is the input of the bond put
  (`Models/Rates/Jamshidian.lean`).

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3.1
* [J. Hull and A. White, *Pricing interest-rate-derivative securities*][HullWhite1990]
* [The QuantLib contributors, *QuantLib*][QuantLib], Gsr model

## Tags

Gaussian short rate, GSR model, conditional bond price, time-dependent volatility,
piecewise volatility, affine bond price, forward measure, MSC 91G30, MSC 60G15, JEL E43
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open WienerIntegralL2
open scoped InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### The short-rate kernel -/

/-- The **GSR short-rate kernel** `u ↦ σ(u)·e^{−κ(t−u)}`: the Vasicek kernel weighted by the
volatility, the integrand of the diffusion part of the short rate `r_t`. -/
noncomputable def gsrShortKernel (σ : GsrVol) (κ t : ℝ) : ℝ → ℝ :=
  fun u ↦ σ u * ouKernel κ t u

/-- The GSR short-rate kernel is in `L²((0, t])`. -/
lemma gsrShortKernel_memLp (σ : GsrVol) (κ : ℝ) (t : ℝ≥0) :
    MemLp (gsrShortKernel σ κ t) 2 (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
  σ.memLp_mul (continuous_ouKernel κ t) 0 t

/-- The GSR short-rate kernel as an element of `L²((0, t])`. -/
noncomputable def gsrShortKernelLp (σ : GsrVol) (κ : ℝ) (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
  (gsrShortKernel_memLp σ κ t).toLp _

/-- **The GSR short rate** `r_t = m_t + ∫₀ᵗ σ(u) e^{−κ(t−u)} dB_u`, in its Wiener representation:
the Vasicek mean plus the Wiener integral of `gsrShortKernel`. That it is the solution of the GSR
short-rate SDE, and that `gsrIntegratedRate` is its integral when `κ ≠ 0`, is the modelling bridge,
cited, not derived (as for `vasicekIntegratedRate`). -/
noncomputable def gsrShortRate (hB : IsPreBrownianReal B μ) (r₀ θ κ : ℝ) (σ : GsrVol)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekSDEMean r₀ θ κ t + wienerIntegralLp B hB t (gsrShortKernelLp σ κ t) ω

/-! ### The kernel seen from `t` -/

lemma gsrShortKernelLp_coeFn (σ : GsrVol) (κ : ℝ) (t : ℝ≥0) :
    gsrShortKernelLp σ κ t =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)] gsrShortKernel σ κ t :=
  (gsrShortKernel_memLp σ κ t).coeFn_toLp

/-- **The horizon-`T` GSR kernel seen from time `t`.** On `(0, t]`,
`σ(u) g_T(u) = σ(u) g_t(u) + B(T − t)·σ(u) e^{−κ(t−u)}`: the Vasicek splitting
(`kernelRestrict_vasicekIntegratedKernelLp`) weighted by the volatility. Here `κ ≠ 0` and `t ≤ T`.
-/
lemma kernelRestrict_gsrKernelLp {κ : ℝ} (hκ : κ ≠ 0) (σ : GsrVol) {t T : ℝ≥0} (htT : t ≤ T) :
    kernelRestrict htT (gsrKernelLp σ κ T)
      = gsrKernelLp σ κ t + vasicekBondB κ ((T - t : ℝ≥0) : ℝ) • gsrShortKernelLp σ κ t := by
  refine Lp.ext ?_
  filter_upwards [kernelRestrict_coeFn htT (gsrKernelLp σ κ T),
    (gsrKernelLp_coeFn σ κ T).filter_mono (ae_mono (volume_restrict_Ioc_mono htT)),
    Lp.coeFn_add (gsrKernelLp σ κ t)
      (vasicekBondB κ ((T - t : ℝ≥0) : ℝ) • gsrShortKernelLp σ κ t),
    Lp.coeFn_smul (vasicekBondB κ ((T - t : ℝ≥0) : ℝ)) (gsrShortKernelLp σ κ t),
    gsrKernelLp_coeFn σ κ t, gsrShortKernelLp_coeFn σ κ t]
    with u h1 h2 h3 h4 h5 h6
  rw [h3, Pi.add_apply, h1, h4, Pi.smul_apply, h5, h6, h2]
  simp only [gsrKernel, gsrShortKernel, vasicekIntegratedKernel, ouKernel, vasicekBondB,
    smul_eq_mul, NNReal.coe_sub htT]
  have : Real.exp (-(κ * ((T : ℝ) - u)))
      = Real.exp (-(κ * ((t : ℝ) - u))) * Real.exp (-(κ * ((T : ℝ) - t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  field_simp
  ring

/-- **The variance of the remainder**: `∫_t^T (σ g_T)(u)² du = gsrBondV κ σ t T`, for the `L²`
representative of the kernel and `κ ≠ 0`. -/
lemma integral_sq_gsrKernelLp_Ioc (σ : GsrVol) {κ : ℝ} (hκ : κ ≠ 0) (t T : ℝ≥0) :
    ∫ s in Set.Ioc (t : ℝ) T, gsrKernelLp σ κ T s ^ 2 = gsrBondV κ σ t T := by
  rw [gsrBondV_eq_integral_gsrKernel_sq hκ]
  exact integral_congr_ae <| ((gsrKernelLp_coeFn σ κ T).filter_mono (ae_mono
    (Measure.restrict_mono (Set.Ioc_subset_Ioc_left t.coe_nonneg) le_rfl))).mono
      fun _ hu ↦ congrArg (· ^ 2) hu

/-! ### The bond price at `t` -/

/-- The GSR affine coefficient at `t` for maturity `T`:
`A(t, T) = exp(−θ(τ − B(τ)) + Var_{(t,T]}/2)`, `τ = T − t`. Read it for `κ ≠ 0`: at `κ = 0` the
division in `B` gives `0`. -/
noncomputable def gsrBondA (θ κ : ℝ) (σ : GsrVol) (t T : ℝ) : ℝ :=
  Real.exp (-(θ * ((T - t) - vasicekBondB κ (T - t))) + gsrBondV κ σ t T / 2)

/-- **The GSR bond price at time `t`**, for `κ ≠ 0` and `t ≤ T`. Given the information `𝓕_t` of the
driving Brownian motion, the discount factor `exp(−∫₀ᵀ r)` along the GSR integrated rate has
conditional mean

  `𝔼[exp(−∫₀ᵀ r) | 𝓕_t] = exp(−∫₀ᵗ r)·A(t, T)·exp(−B(T − t)·r_t)`

almost surely, with `r_t` the GSR short rate in its Wiener representation (`gsrShortRate`), `B`
Vasicek's coefficient and `A` as in `gsrBondA`. Dividing by the discount factor known at `t`, the
price at `t` of one unit paid at `T` is `A(t, T)·exp(−B(T − t)·r_t)`. The measure is read as the
pricing measure; mean reversion and the level `θ` are constant, only the volatility depends on
time. -/
theorem gsrBondPrice_condExp [IsProbabilityMeasure μ] (hB : IsMeasurablePathPreBrownian B μ)
    (r₀ θ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (σ : GsrVol) {t T : ℝ≥0} (htT : t ≤ T) :
    μ[fun ω ↦ Real.exp (-gsrIntegratedRate hB.toIsPreBrownianReal r₀ θ κ σ T ω)
        | Filtration.natural B (fun s ↦ (hB.measurable s).stronglyMeasurable) t]
      =ᵐ[μ] fun ω ↦ Real.exp (-gsrIntegratedRate hB.toIsPreBrownianReal r₀ θ κ σ t ω)
        * (gsrBondA θ κ σ t T * Real.exp (-(vasicekBondB κ ((T : ℝ) - t)
            * gsrShortRate hB.toIsPreBrownianReal r₀ θ κ σ t ω))) := by
  have key := condExp_exp_neg_wienerIntegralLp hB htT (gsrKernelLp σ κ T)
    (gsrKernelLp σ κ t) (gsrShortKernelLp σ κ t) (kernelRestrict_gsrKernelLp hκ σ htT)
    (integral_sq_gsrKernelLp_Ioc σ hκ t T) (vasicekIntegratedMean_sub r₀ θ hκ htT)
  rw [NNReal.coe_sub htT] at key
  simp only [gsrIntegratedRate, gsrShortRate, gsrBondA]
  exact key

/-! ### The variance of the short rate -/

/-- **The GSR short-rate variance over a window `(a, t]`**: `∫ₐᵗ σ(u)² e^{−2κ(t−u)} du`. From
`a = 0` it is the variance of `r_t`. -/
noncomputable def gsrShortRateV (κ : ℝ) (σ : GsrVol) (a t : ℝ) : ℝ :=
  ∫ u in Set.Ioc a t, gsrShortKernel σ κ t u ^ 2

/-- **The short-rate variance in closed form, for a volatility constant on pieces**: `stepVariance`
at the antiderivative `ouKernelSqAntideriv κ t` of `e^{−2κ(t−u)}`, for `κ ≠ 0` and a window with
`a ≤ t`. -/
theorem gsrShortRateV_steps {κ : ℝ} (hκ : κ ≠ 0) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    {a t : ℝ} (hat : a ≤ t) : gsrShortRateV κ (.steps σ ts) a t
      = stepVariance (ouKernelSqAntideriv κ t) t a σ ts :=
  integral_sq_gsrSigma_mul (continuous_ouKernel κ t)
    (fun x y ↦ integral_ouKernel_sq_eq_sub κ t x y hκ) hspec.len hat

/-- **The short-rate variance is positive exactly when the volatility does not vanish almost
everywhere on the window.** -/
theorem gsrShortRateV_pos_iff (κ : ℝ) (σ : GsrVol) (a t : ℝ) :
    0 < gsrShortRateV κ σ a t ↔ 0 < volume (Function.support σ ∩ Set.Ioc a t) := by
  have h : (Function.support fun u ↦ gsrShortKernel σ κ t u ^ 2) = Function.support σ := by
    ext u
    simp [gsrShortKernel, ouKernel, Real.exp_ne_zero]
  have hi : IntegrableOn (fun u ↦ gsrShortKernel σ κ t u ^ 2) (Set.Ioc a t) :=
    σ.integrableOn_sq_mul (continuous_ouKernel κ t) a t
  rw [gsrShortRateV, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hi,
    h]

/-- The short-rate variance is positive on a nonempty window when the volatility never vanishes. -/
lemma gsrShortRateV_pos (κ : ℝ) {σ : GsrVol} (hσ : ∀ u, σ u ≠ 0) {a t : ℝ} (hat : a < t) :
    0 < gsrShortRateV κ σ a t := by
  rw [gsrShortRateV_pos_iff, Function.support_eq_univ hσ, Set.univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hat)

/-- For a volatility constant on pieces, the variance of `r_t` is positive at a time `t > 0` when
the breakpoints are positive and the first piece is not zero: the first piece acts on a part of
`(0, t]` of positive length. The later pieces may vanish. -/
lemma gsrShortRateV_steps_pos (κ : ℝ) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts)
    (hpos : ∀ u ∈ ts, 0 < u) (hσ : σ.headD 0 ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < gsrShortRateV κ (.steps σ ts) 0 t := by
  have hlen := hspec.len
  obtain ⟨m, hm, hsub⟩ : ∃ m, 0 < m ∧ ∀ u ≤ m, gsrSigma σ ts u ≠ 0 := by
    match σ, ts with
    | [], _ => simp at hlen
    | [x], [] => exact ⟨1, one_pos, fun u _ ↦ by simpa [gsrSigma] using hσ⟩
    | _ :: _ :: _, [] => simp at hlen
    | x :: xs, s :: ss =>
      exact ⟨s, hpos s (by simp), fun u hu ↦ by simpa [gsrSigma, hu] using hσ⟩
  rw [gsrShortRateV_pos_iff]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc 0 (min m t)) fun u hu ↦
    ⟨hsub u (hu.2.trans (min_le_left _ _)), hu.1, hu.2.trans (min_le_right _ _)⟩)
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 (lt_min hm ht))

/-- **GSR at a constant volatility is Vasicek**: when `κ ≠ 0` and `σ ≡ s`, the variance of `r_t` is
the Vasicek variance `s²(1 − e^{−2κt})/(2κ)`. -/
lemma gsrShortRateV_eq_vasicek {κ : ℝ} (hκ : κ ≠ 0) {σ : GsrVol} {s : ℝ} (hσ : ∀ u, σ u = s)
    (t : ℝ≥0) : gsrShortRateV κ σ 0 t = vasicekSDEVariance s κ t := by
  simp only [gsrShortRateV, gsrShortKernel, hσ, mul_pow, integral_const_mul,
    ouKernel_integral_sq κ hκ, vasicekSDEVariance]
  ring

/-! ### The law of the short rate -/

/-- **The GSR short rate is Gaussian**: `r_t ~ N(m_t, ∫₀ᵗ σ(u)² e^{−2κ(t−u)} du)`, with `m_t` the
Vasicek mean. -/
theorem gsrShortRate_hasLaw_gaussian [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (r₀ θ κ : ℝ) (σ : GsrVol) (t : ℝ≥0) :
    HasLaw (gsrShortRate hB r₀ θ κ σ t)
      (gaussianReal (vasicekSDEMean r₀ θ κ t) (gsrShortRateV κ σ 0 t).toNNReal) μ := by
  have h := gaussianReal_const_add (wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB t
    (gsrShortKernelLp σ κ t) (gsrShortKernel_memLp σ κ t).integral_sq_toLp)
    (vasicekSDEMean r₀ θ κ t)
  rwa [zero_add] at h

/-- The covariance of the short rate `r_t` with its integral `∫₀ᵗ r`, as an integral. -/
private lemma inner_gsrShortKernelLp_gsrKernelLp {κ : ℝ} (hκ : κ ≠ 0) (σ : GsrVol) (t : ℝ≥0) :
    ⟪gsrShortKernelLp σ κ t, gsrKernelLp σ κ t⟫_ℝ = ∫ u in Set.Ioc (0 : ℝ) t,
      σ u ^ 2 * Real.exp (-(κ * (t - u))) * ∫ s in (0 : ℝ)..t - u, Real.exp (-(κ * s)) := by
  rw [inner_eq_integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [gsrShortKernelLp_coeFn σ κ t, gsrKernelLp_coeFn σ κ t] with u h₁ h₂
  rw [h₁, h₂, gsrShortKernel, gsrKernel, vasicekIntegratedKernel, ouKernel,
    intervalIntegral_exp_neg_mul hκ]
  ring

/-- **The GSR short rate under the `t`-forward measure**, for `κ ≠ 0`. With the forward measure of
the bank account `exp(∫₀ᵗ r)` (`gsrIntegratedRate`), `r_t` stays Gaussian with the same variance
`gsrShortRateV κ σ 0 t`, and its mean moves by minus the covariance of `r_t` with `∫₀ᵗ r`, which is
`∫₀ᵗ σ(u)² e^{−κ(t−u)} g_t(u) du` (`hasLaw_forwardMeasure_wienerIntegralLp`). -/
theorem gsrShortRate_hasLaw_forwardMeasure [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (r₀ θ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (σ : GsrVol) (t : ℝ≥0) :
    HasLaw (gsrShortRate hB r₀ θ κ σ t)
      (gaussianReal (vasicekSDEMean r₀ θ κ t - ∫ u in Set.Ioc (0 : ℝ) t,
          σ u ^ 2 * Real.exp (-(κ * (t - u))) * ∫ s in (0 : ℝ)..t - u, Real.exp (-(κ * s)))
        (gsrShortRateV κ σ 0 t).toNNReal)
      (forwardMeasure μ fun ω ↦ Real.exp (gsrIntegratedRate hB r₀ θ κ σ t ω)) := by
  have h := hasLaw_forwardMeasure_wienerIntegralLp hB t (vasicekSDEMean r₀ θ κ t)
    (vasicekIntegratedMean r₀ θ κ t) 1 1 (vasicekSDEMean r₀ θ κ t)
    (gsrShortKernelLp σ κ t) (gsrKernelLp σ κ t)
    (by simp only [one_mul]; exact gsrShortRate_hasLaw_gaussian hB r₀ θ κ σ t)
  simp only [one_mul, mul_one, inner_gsrShortKernelLp_gsrKernelLp hκ] at h
  exact h

end MathFinLib
