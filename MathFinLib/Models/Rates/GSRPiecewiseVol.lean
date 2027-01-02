/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralGaussian
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralExpMoment
public import MathFinLib.Models.Rates.VasicekBondPrice
public import MathFinLib.Probability.Analysis.ExponentialDiscount

/-!
# The Gaussian short rate with a time-dependent volatility (GSR)

The **GSR model** (QuantLib's `GsrProcess` and one-factor `Gsr` model) is the Vasicek model with a
volatility `σ(t)` that depends on time. In calibration to caps and swaptions `σ` is constant on
pieces, one per expiry bucket. Mean reversion `κ` and the level `θ` are constant here, and the
time-dependent level is `Models/Rates/HullWhiteCalibration.lean`.

The model is stated once, for a bounded measurable volatility (`GsrVol`). The diffusion part of the
integrated short rate is the Wiener integral `∫₀ᵀ σ(u) g_T(u) dB_u` of a deterministic kernel, with
`g_T` the Vasicek integrated kernel, so for `κ ≠ 0` the integrated rate is Gaussian with
variance `∫₀ᵀ (σ g_T)²` (`gsrBondV`) and the bond price is its exponential moment.

Only the closed forms use the pieces. For `n` pieces separated by `n − 1` breakpoints
(`GsrVol.steps`), the integral of `(σ g)²` over a window is `stepVariance`, for every continuous `g`
with a known antiderivative of `g²` (`integral_sq_gsrSigma_mul`), by one induction over the
breakpoints. The breakpoints may lie beyond the maturity, so one volatility curve prices the bonds
of every maturity.

As in `VasicekBondPrice`, the integrated short rate is *defined* by its Wiener representation
(`gsrIntegratedRate`). That it is the integral of the solution of the short-rate SDE is cited, not
derived here. Everything downstream of the representation is derived.

## Main definitions

* `GsrVol`: a bounded measurable volatility curve.
* `GsrVolSpec`, `gsrSigma`, `GsrVol.steps`: the lists of pieces and breakpoints, the volatility
  constant on the pieces, and the same volatility as a `GsrVol`.
* `stepVariance`: the closed form of the integral of `(σ g)²` over a window.
* `gsrKernel`, `gsrKernelLp`: the Vasicek integrated kernel weighted by the volatility, and the same
  kernel as an element of `L²((0, T])`.
* `gsrBondV`: the variance `∫ (σ g_T)²` over a window `(a, T]`.
* `gsrIntegratedRate`: the integrated short rate, defined by its Wiener representation.

## Main results

* `integral_sq_gsrSigma_mul`: the integral of `(σ g)²` over a window, by induction over the
  breakpoints, and `gsrBondV_steps`, its instance for the integrated rate.
* `gsrIntegratedRate_hasLaw_gaussian`: the integrated short rate is Gaussian with variance
  `gsrBondV κ σ 0 T`, for `κ ≠ 0`.
* `gsrBondPrice_eq`: the exponential moment `𝔼_μ[exp(−∫₀ᵀ r_s ds)]`, the zero-coupon bond price when
  `μ` is read as the pricing measure.
* `gsrBondV_eq_vasicek`, `gsrIntegratedRate_ae_eq_vasicek`: **a constant volatility gives the
  Vasicek model**, for `κ ≠ 0` and `κ > 0` respectively. By `gsrSigma_mem`
  this covers any number of equal pieces.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  section 3.3
* [The QuantLib contributors, *QuantLib*][QuantLib], Gsr model

## Tags

Gaussian short rate, GSR model, time-dependent volatility, piecewise-constant volatility,
term structure of volatility, Hull–White, Vasicek model, bond price, Wiener integral, MSC 91G30,
MSC 60H05, JEL E43
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open WienerIntegralL2

/-! ### The volatility curve -/

/-- A **volatility curve of the GSR model**: a bounded measurable function of time. -/
structure GsrVol where
  /-- the volatility at each time -/
  toFun : ℝ → ℝ
  /-- the curve is measurable -/
  measurable : Measurable toFun
  /-- the curve is bounded -/
  bounded : ∃ C, ∀ u, |toFun u| ≤ C

instance : CoeFun GsrVol fun _ ↦ ℝ → ℝ := ⟨GsrVol.toFun⟩

/-- A continuous kernel weighted by the volatility is in `L²` of every bounded window. -/
lemma GsrVol.memLp_mul (σ : GsrVol) {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    MemLp (fun u ↦ σ u * g u) 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := σ.bounded
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hg.continuousOn
  refine MemLp.of_bound (σ.measurable.mul hg.measurable).aestronglyMeasurable (C * D) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hC u) (hD u (Set.Ioc_subset_Icc_self hu)) (norm_nonneg _)
    ((abs_nonneg _).trans (hC u))

/-- The square of a continuous kernel weighted by the volatility is integrable on a window. -/
lemma GsrVol.integrableOn_sq_mul (σ : GsrVol) {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn (fun u ↦ (σ u * g u) ^ 2) (Set.Ioc a b) :=
  (σ.memLp_mul hg a b).integrable_sq

/-! ### A volatility constant on pieces -/

/-- A **piecewise-constant volatility specification**: `σ.length` volatility pieces separated by
`σ.length − 1` strictly increasing breakpoints. -/
structure GsrVolSpec (σ ts : List ℝ) : Prop where
  /-- the pieces pair with the breakpoints -/
  len : σ.length = ts.length + 1
  /-- the breakpoints strictly increase: the ordering is part of what a breakpoint specification
  means; the proofs do not need it -/
  incr : ts.Pairwise (· < ·)

/-- **The `n`-piece piecewise-constant volatility**: `σᵢ` on `(tsᵢ₋₁, tsᵢ]` with `ts₀ = −∞` and
`tsₙ = ∞`, the pieces consumed one breakpoint at a time. One piece with no breakpoints is the
constant volatility. When the lengths do not pair the value is junk (the theorems assume
`GsrVolSpec`): the first piece whose breakpoint is at or above `u` is still read, so
`gsrSigma [1] [5] 0 = 1`, and past every breakpoint that has a piece the value is `0`. -/
noncomputable def gsrSigma : List ℝ → List ℝ → ℝ → ℝ
  | σ :: σs, t :: ts, u => if u ≤ t then σ else gsrSigma σs ts u
  | [σ], [], _ => σ
  | _, _, _ => 0

@[simp] private lemma gsrSigma_nil (ts : List ℝ) (u : ℝ) : gsrSigma [] ts u = 0 := by
  cases ts <;> simp [gsrSigma]

@[simp] private lemma gsrSigma_cons_nil (a b : ℝ) (σs : List ℝ) (u : ℝ) :
    gsrSigma (a :: b :: σs) [] u = 0 := by
  simp [gsrSigma]

@[simp] private lemma gsrSigma_single (σ u : ℝ) : gsrSigma [σ] [] u = σ := by
  simp [gsrSigma]

@[simp] private lemma gsrSigma_cons_cons (σ : ℝ) (σs ts : List ℝ) (t u : ℝ) :
    gsrSigma (σ :: σs) (t :: ts) u = if u ≤ t then σ else gsrSigma σs ts u := by
  simp [gsrSigma]

/-- `gsrSigma` is measurable: at each step an `ite` on `{u | u ≤ t}` whose then-branch is
constant and whose else-branch is the measurable tail. -/
lemma gsrSigma_measurable (σ ts : List ℝ) : Measurable (gsrSigma σ ts) := by
  induction ts generalizing σ with
  | nil =>
    cases σ with
    | nil => exact measurable_const
    | cons a σs =>
      cases σs with
      | nil => exact measurable_const
      | cons b _ => exact measurable_const
  | cons t ts ih =>
    cases σ with
    | nil => exact measurable_const
    | cons a σs =>
      have h : gsrSigma (a :: σs) (t :: ts) = fun u => if u ≤ t then (a:ℝ)
          else gsrSigma σs ts u := by
        funext u; simp [gsrSigma]
      rw [h]
      exact Measurable.ite measurableSet_Iic measurable_const (ih σs)

/-- The `n`-piece volatility is bounded by the largest absolute piece value, whatever the
breakpoints and the point. -/
lemma abs_gsrSigma_le (σ ts : List ℝ) (u : ℝ) :
    |gsrSigma σ ts u| ≤ (σ.map abs).foldr max 0 := by
  induction ts generalizing σ with
  | nil =>
    cases σ with
    | nil => simp
    | cons a σs =>
      cases σs with
      | nil => simp
      | cons b _ => simp
  | cons t ts ih =>
    cases σ with
    | nil => simp
    | cons a σs =>
      simp only [gsrSigma_cons_cons]
      split
      · exact le_max_left _ _
      · exact le_trans (ih σs) (le_max_right _ _)

/-- With one piece more than breakpoints, every value of the volatility is one of its pieces. So
equal pieces give a constant volatility, and nonzero pieces a volatility that never vanishes. -/
lemma gsrSigma_mem {σ ts : List ℝ} (hlen : σ.length = ts.length + 1) (u : ℝ) :
    gsrSigma σ ts u ∈ σ := by
  induction ts generalizing σ with
  | nil =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
    simp
  | cons t ts ih =>
    cases σ with
    | nil => simp at hlen
    | cons x xs =>
      rw [gsrSigma_cons_cons]
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by simpa using hlen))

/-- **The volatility constant on pieces**, as a bounded measurable curve. -/
noncomputable def GsrVol.steps (σ ts : List ℝ) : GsrVol where
  toFun := gsrSigma σ ts
  measurable := gsrSigma_measurable σ ts
  bounded := ⟨_, abs_gsrSigma_le σ ts⟩

/-! ### The variance of a kernel weighted by the volatility -/

/-- **The integral of `(σ g)²` over a window `(a, b]` in closed form**, for `G` an antiderivative
of `g²`: the sum over the volatility pieces of `σᵢ²·(G(mᵢ) − G(mᵢ₋₁))`, the left end of the window
sliding over `max a (min t b)` at each breakpoint `t`. A piece left of `a` or beyond `b` contributes
nothing. Read the value only under `a ≤ b`: on an empty window it can be negative. -/
noncomputable def stepVariance (G : ℝ → ℝ) (b : ℝ) : ℝ → List ℝ → List ℝ → ℝ
  | a, [σ], [] => σ ^ 2 * (G b - G a)
  | a, σ :: σs, t :: ts => σ ^ 2 * (G (max a (min t b)) - G a)
      + stepVariance G b (max a (min t b)) σs ts
  | _, _, _ => 0

@[simp] private lemma stepVariance_single (G : ℝ → ℝ) (a b σ : ℝ) :
    stepVariance G b a [σ] [] = σ ^ 2 * (G b - G a) := by
  simp [stepVariance]

@[simp] private lemma stepVariance_cons_cons (G : ℝ → ℝ) (a b σ : ℝ) (σs : List ℝ) (t : ℝ)
    (ts : List ℝ) : stepVariance G b a (σ :: σs) (t :: ts)
      = σ ^ 2 * (G (max a (min t b)) - G a) + stepVariance G b (max a (min t b)) σs ts := by
  simp [stepVariance]

/-- **The variance integral, by induction over the breakpoints.** Let `g` be continuous and `G` an
antiderivative of `g²`. For `a ≤ b` and one piece more than breakpoints, the integral of `(σ g)²`
over `(a, b]` is `stepVariance G b a σ ts`. The breakpoints may lie anywhere, inside or outside the
window. -/
theorem integral_sq_gsrSigma_mul {g G : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ x y, ∫ u in x..y, g u ^ 2 = G y - G x) {σ ts : List ℝ}
    (hlen : σ.length = ts.length + 1) {a b : ℝ} (ha : a ≤ b) :
    ∫ u in Set.Ioc a b, (gsrSigma σ ts u * g u) ^ 2 = stepVariance G b a σ ts := by
  induction ts generalizing σ a with
  | nil =>
    cases σ with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [gsrSigma_single, mul_pow, stepVariance_single]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ha, hG]
      | cons y ys => exact absurd hlen (by simp)
  | cons t ts ih =>
    cases σ with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      have hi {c d : ℝ} (σ ts : List ℝ) :
          IntegrableOn (fun u ↦ (gsrSigma σ ts u * g u) ^ 2) (Set.Ioc c d) :=
        (GsrVol.steps σ ts).integrableOn_sq_mul hg c d
      have ham : a ≤ max a (min t b) := le_max_left _ _
      have hmb : max a (min t b) ≤ b := max_le ha (min_le_right t b)
      -- before the breakpoint the volatility is the first piece, after it that of the tail
      have h1 : Set.EqOn (fun u ↦ (gsrSigma (x :: xs) (t :: ts) u * g u) ^ 2)
          (fun u ↦ x ^ 2 * g u ^ 2) (Set.Ioc a (max a (min t b))) := fun u hu ↦ by
        have hut : u ≤ t :=
          ((le_max_iff.1 hu.2).resolve_left (not_le.2 hu.1)).trans (min_le_left t b)
        simp only [gsrSigma_cons_cons, ite_eq_left hut, mul_pow]
      have h2 : Set.EqOn (fun u ↦ (gsrSigma (x :: xs) (t :: ts) u * g u) ^ 2)
          (fun u ↦ (gsrSigma xs ts u * g u) ^ 2) (Set.Ioc (max a (min t b)) b) := fun u hu ↦ by
        have hut : t < u := (min_lt_iff.1 ((le_max_right a _).trans_lt hu.1)).resolve_right
          (not_lt.2 hu.2)
        simp only [gsrSigma_cons_cons, ite_eq_right (not_le.2 hut)]
      rw [← Set.Ioc_union_Ioc_eq_Ioc ham hmb, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi _ _) (hi _ _),
        setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioc h2,
        ih (by simpa using hlen) hmb, integral_const_mul, ← intervalIntegral.integral_of_le ham, hG,
        stepVariance_cons_cons]

/-! ### The kernel of the integrated rate and its variance -/

/-- The **GSR kernel**: the Vasicek integrated kernel `g_T` weighted by the volatility, the
deterministic integrand of the diffusion part `∫₀ᵀ σ(u) g_T(u) dB_u`. At `κ = 0` it is a division by
zero, so `0`. -/
noncomputable def gsrKernel (σ : GsrVol) (κ T : ℝ) : ℝ → ℝ :=
  fun u ↦ σ u * vasicekIntegratedKernel κ T u

private lemma continuous_vasicekIntegratedKernel (κ T : ℝ) :
    Continuous (vasicekIntegratedKernel κ T) := by
  unfold vasicekIntegratedKernel
  fun_prop

/-- The GSR kernel is in `L²((0, T])`. -/
lemma gsrKernel_memLp (σ : GsrVol) (κ : ℝ) (T : ℝ≥0) :
    MemLp (gsrKernel σ κ T) 2 (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
  σ.memLp_mul (continuous_vasicekIntegratedKernel κ T) 0 T

/-- The GSR kernel as an element of `L²((0, T])`. -/
noncomputable def gsrKernelLp (σ : GsrVol) (κ : ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  (gsrKernel_memLp σ κ T).toLp _

lemma gsrKernelLp_coeFn (σ : GsrVol) (κ : ℝ) (T : ℝ≥0) :
    gsrKernelLp σ κ T =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] gsrKernel σ κ T :=
  (gsrKernel_memLp σ κ T).coeFn_toLp

/-- **The variance of the integrated rate over a window `(a, T]`**: `∫ₐᵀ (σ(u) g_T(u))² du`, with
`g_T(u) = ∫₀^{T−u} e^{−κs} ds` written without a division by `κ`. From `a = 0` it is the variance of
`∫₀ᵀ r`, and from `a = t` that of the part of it not known at `t`. -/
noncomputable def gsrBondV (κ : ℝ) (σ : GsrVol) (a T : ℝ) : ℝ :=
  ∫ u in Set.Ioc a T, (σ u * ∫ s in (0 : ℝ)..T - u, Real.exp (-(κ * s))) ^ 2

/-- For `κ ≠ 0` the variance of the integrated rate is the integral of the squared GSR kernel. -/
lemma gsrBondV_eq_integral_gsrKernel_sq {κ : ℝ} (hκ : κ ≠ 0) (σ : GsrVol) (a T : ℝ) :
    gsrBondV κ σ a T = ∫ u in Set.Ioc a T, gsrKernel σ κ T u ^ 2 := by
  simp only [gsrBondV, gsrKernel, vasicekIntegratedKernel, intervalIntegral_exp_neg_mul hκ]

/-- **The variance of the integrated rate in closed form, for a volatility constant on pieces**:
`stepVariance` at the antiderivative `vasicekIntegratedKernelSqAntideriv κ T` of `g_T²`, for `κ ≠ 0`
and a window with `a ≤ T`. -/
theorem gsrBondV_steps {κ : ℝ} (hκ : κ ≠ 0) {σ ts : List ℝ} (hspec : GsrVolSpec σ ts) {a T : ℝ}
    (haT : a ≤ T) : gsrBondV κ (.steps σ ts) a T
      = stepVariance (vasicekIntegratedKernelSqAntideriv κ T) T a σ ts :=
  (gsrBondV_eq_integral_gsrKernel_sq hκ _ a T).trans <|
    integral_sq_gsrSigma_mul (continuous_vasicekIntegratedKernel κ T)
      (fun x y ↦ integral_vasicekIntegratedKernel_sq_eq_sub κ T x y hκ) hspec.len haT

/-! ### The integrated short rate and the bond price -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The GSR integrated short rate**, *defined* by its Wiener representation: the Vasicek mean,
which the volatility does not change, plus the Wiener integral of the GSR kernel. That this is
`∫₀ᵀ r_s ds` for the solution of the short-rate SDE is the modelling bridge, cited, not derived, as
for `vasicekIntegratedRate`. Read it for `κ ≠ 0`. -/
noncomputable def gsrIntegratedRate (hB : IsPreBrownianReal B μ) (r₀ θ κ : ℝ) (σ : GsrVol)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  vasicekIntegratedMean r₀ θ κ T + wienerIntegralLp B hB T (gsrKernelLp σ κ T) ω

/-- **The GSR integrated short rate is Gaussian**, for `κ ≠ 0`: `N(M(T), ∫₀ᵀ (σ g_T)²)`, with `M`
the Vasicek mean. At `κ = 0` the kernel of `gsrIntegratedRate` is a division by zero. -/
theorem gsrIntegratedRate_hasLaw_gaussian [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (r₀ θ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (σ : GsrVol) (T : ℝ≥0) :
    HasLaw (gsrIntegratedRate hB r₀ θ κ σ T)
      (gaussianReal (vasicekIntegratedMean r₀ θ κ T) (gsrBondV κ σ 0 T).toNNReal) μ := by
  have h := gaussianReal_const_add (wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB T
    (gsrKernelLp σ κ T) (gsrKernel_memLp σ κ T).integral_sq_toLp) (vasicekIntegratedMean r₀ θ κ T)
  rwa [zero_add, ← gsrBondV_eq_integral_gsrKernel_sq hκ] at h

/-- **The GSR zero-coupon bond price**, for `κ ≠ 0`: the exponential moment
`𝔼_μ[exp(−∫₀ᵀ r_s ds)] = exp(−M(T) + ∫₀ᵀ (σ g_T)² / 2)`, which is `P(0, T)` when `μ` is read as the
pricing measure. It is the Wiener bond-price lemma `integral_exp_neg_add_mul_wienerIntegralLp` at
the GSR kernel. -/
theorem gsrBondPrice_eq [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : κ ≠ 0) (σ : GsrVol) (T : ℝ≥0) :
    ∫ ω, Real.exp (-gsrIntegratedRate hB r₀ θ κ σ T ω) ∂μ
      = Real.exp (-vasicekIntegratedMean r₀ θ κ T + gsrBondV κ σ 0 T / 2) := by
  have h := integral_exp_neg_add_mul_wienerIntegralLp hB T (vasicekIntegratedMean r₀ θ κ T) 1
    (gsrKernelLp σ κ T)
  simp only [one_mul, one_pow] at h
  rwa [gsrKernelLp, (gsrKernel_memLp σ κ T).integral_sq_toLp,
    ← gsrBondV_eq_integral_gsrKernel_sq hκ] at h

/-! ### A constant volatility: GSR is Vasicek -/

/-- **The variance at a constant volatility is Vasicek's**: `gsrBondV κ σ 0 T = s²·vasicekBondV κ T`
when `κ ≠ 0` and `σ ≡ s`. -/
theorem gsrBondV_eq_vasicek {κ : ℝ} (hκ : κ ≠ 0) {σ : GsrVol} {s : ℝ} (hσ : ∀ u, σ u = s)
    (T : ℝ≥0) : gsrBondV κ σ 0 T = s ^ 2 * vasicekBondV κ T := by
  simp only [gsrBondV_eq_integral_gsrKernel_sq hκ, gsrKernel, hσ, mul_pow, integral_const_mul,
    vasicekIntegratedKernel_integral_sq hκ]

/-- **GSR at a constant volatility is Vasicek**: when `κ > 0` and `σ ≡ s`, the GSR kernel is `s`
times the Vasicek integrated kernel, so by linearity of the Wiener integral the integrated GSR rate
is almost surely the integrated Vasicek rate `vasicekIntegratedRate`. -/
theorem gsrIntegratedRate_ae_eq_vasicek (hB : IsPreBrownianReal B μ) (r₀ θ : ℝ) {κ : ℝ}
    (hκ : 0 < κ) {σ : GsrVol} {s : ℝ} (hσ : ∀ u, σ u = s) (T : ℝ≥0) :
    gsrIntegratedRate hB r₀ θ κ σ T =ᵐ[μ] vasicekIntegratedRate hB r₀ θ s hκ T := by
  have hk : gsrKernelLp σ κ T = s • vasicekIntegratedKernelLp hκ T := by
    refine Lp.ext ?_
    filter_upwards [gsrKernelLp_coeFn σ κ T, Lp.coeFn_smul s (vasicekIntegratedKernelLp hκ T),
      (vasicekIntegratedKernel_memLp hκ T).coeFn_toLp] with u h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, vasicekIntegratedKernelLp, h₃, gsrKernel, hσ, smul_eq_mul]
  filter_upwards [wienerIntegralLp_smul_ae hB T s (vasicekIntegratedKernelLp hκ T)] with ω hω
  rw [gsrIntegratedRate, vasicekIntegratedRate, hk, hω]

end MathFinLib
