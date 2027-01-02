/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Portfolio.MertonPortfolio
public import MathFinLib.Choice.Utility.ConstrainedExponentialUtility
public import MathFinLib.Probability.Brownian.SDE.LinearEquation

/-!
# Portfolio constraints through auxiliary markets

An investor in a Brownian market with the rate `ρ`, the stock drifts `b` and the volatility `S`
holds the fractions `π` of wealth in the stocks, without consumption. The wealth solves
`dX = X ((ρ + ∑ᵢ πᵢ (bᵢ - ρ)) dt + πS dB)`. The fractions must lie in a set `K`. For a process `v`
let `δ(v) = sup_{p ∈ K} (-⟪p, v⟫)` be finite. The *auxiliary market* has the rate `ρ + δ(v)`, the
drifts `b + v + δ(v)` and the same volatility, and no constraint.

**The comparison.** The wealth of the same fractions in the auxiliary market is their wealth in the
original market times `exp(∫ (δ(v) + ⟪π, v⟫) ds)`. The integrand is nonnegative for fractions in
`K`, so the auxiliary wealth is the greater one.

**The transfer.** Let `π₀` be optimal in the auxiliary market. If it takes values in `K` and
`δ(v) + ⟪π₀, v⟫ = 0`, its wealth is the same in both markets, and it is optimal for the constrained
problem in the original market.

In the paper of Cvitanić and Karatzas there are as many stocks as Brownian motions, the investor may
consume, and `K` is closed and convex. Nothing here uses the shape of `K`. Three things are not
proved here: that a suitable `v` exists; that, for the logarithm, the minimiser of
`2 δ(v) + |σ⁻¹(b - ρ + v)|²` is one; and the paper's inequalities between optimal values, by which a
suitable `v` gives the smallest optimal expected utility among the auxiliary markets.

## Main definitions

* `ConstrainedAuxiliaryMarket.constraintSupport`: `δ(v)`.
* `ConstrainedAuxiliaryMarket.IsFractionWealth`: the wealth of fractions of wealth in `K`.
* `ConstrainedAuxiliaryMarket.IsOptimalFraction`: fractions in `K` with the greatest expected
  utility of terminal wealth.
* `ConstrainedAuxiliaryMarket.auxiliaryRate`, `ConstrainedAuxiliaryMarket.auxiliaryDrift`: the
  coefficients of the auxiliary market.

## Main results

* `ConstrainedAuxiliaryMarket.exists_isFractionWealth`: the wealth equation has a solution.
* `ConstrainedAuxiliaryMarket.isFractionWealth_merton`: for one stock with constant coefficients and
  a constant fraction it is the geometric Brownian motion `MertonPortfolio.fractionWealth`.
* `ConstrainedAuxiliaryMarket.IsFractionWealth.ae_forall_auxiliary_eq`: the comparison, as an
  identity.
* `ConstrainedAuxiliaryMarket.IsFractionWealth.ae_forall_le_auxiliary`: constrained fractions have
  at most their auxiliary wealth.
* `ConstrainedAuxiliaryMarket.isFractionWealth_auxiliary_iff`: fractions with
  `δ(v) + ⟪π, v⟫ = 0` have the same wealth in both markets.
* `ConstrainedAuxiliaryMarket.IsOptimalFraction.of_auxiliary`: the transfer.

## References

* [J. Cvitanić and I. Karatzas, *Convex duality in constrained portfolio
  optimization*][CvitanicKaratzas1992], equation (4.1), Remark 8.1 and Proposition 8.3

## Tags

portfolio constraint, auxiliary market, support function, expected utility, MSC 91G10, MSC 93E20,
JEL G11
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal RealInnerProductSpace

namespace MathFinLib.ConstrainedAuxiliaryMarket

variable {ι : Type*} [Fintype ι]

/-! ### Two markets -/

/-- `δ(v) = sup_{p ∈ K} (-⟪p, v⟫)`, the support function of `-K`. The value is `0`, and has no
meaning, where the supremum is infinite: the theorems that use it as a bound assume that it is
finite. -/
def constraintSupport (K : Set (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) : ℝ :=
  ⨆ p : K, -⟪(p : EuclideanSpace ℝ ι), v⟫

/-- The expected return of the fractions `p` of wealth in stocks with the drifts `m`, the rest
earning the rate `r`: `r + ∑ᵢ pᵢ (mᵢ - r)`. -/
def fractionReturn (r : ℝ) (m p : EuclideanSpace ℝ ι) : ℝ := r + ∑ i, p i * (m i - r)

/-- The rate `r + δ(v)` of the auxiliary market. -/
def auxiliaryRate (K : Set (EuclideanSpace ℝ ι)) (r : ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  r + constraintSupport K v

/-- The drifts `mᵢ + vᵢ + δ(v)` of the auxiliary market. -/
def auxiliaryDrift (K : Set (EuclideanSpace ℝ ι)) (m v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ m i + v i + constraintSupport K v

private theorem inner_eq_sum (p v : EuclideanSpace ℝ ι) : ⟪p, v⟫ = ∑ i, p i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- In the auxiliary market the fractions `p` return `δ(v) + ⟪p, v⟫` more. -/
theorem fractionReturn_auxiliary (K : Set (EuclideanSpace ℝ ι)) (r : ℝ)
    (m v p : EuclideanSpace ℝ ι) :
    fractionReturn (auxiliaryRate K r v) (auxiliaryDrift K m v) p
      = fractionReturn r m p + (constraintSupport K v + ⟪p, v⟫) := by
  have h : ∑ i, p i * (m i + v i + constraintSupport K v - (r + constraintSupport K v))
      = ∑ i, p i * (m i - r) + ∑ i, p i * v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [fractionReturn, auxiliaryRate, auxiliaryDrift, h, inner_eq_sum]
  ring

/-! ### Wealth -/

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0} {ρ : ℝ≥0 → Ω → ℝ} {b π π₀ v : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
  {S : ℝ≥0 → Ω → Matrix ι J ℝ} {K K' : Set (EuclideanSpace ℝ ι)} {x : ℝ} {X X₀ Y : ℝ≥0 → Ω → ℝ}

/-- **The wealth of fractions of wealth in `K`**: `X` starts at `x` and satisfies
`dX = X ((ρ + ∑ᵢ πᵢ (bᵢ - ρ)) dt + πS dB)` on `[0, T]`. The fractions `π` are held in the stocks and
the rest of the wealth earns the rate `ρ`. They are predictable, square integrable in time and in
`K`. Without a constraint, `K` is the whole space. -/
structure IsFractionWealth (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (ρ : ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (S : ℝ≥0 → Ω → Matrix ι J ℝ)
    (K : Set (EuclideanSpace ℝ ι)) (x : ℝ) (π : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The fractions are predictable and square integrable in time. -/
  fractions : ∀ i, PredictableMemLp ℱ μ T 2 fun s ω ↦ π s ω i
  /-- The fractions satisfy the constraint. -/
  mem : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, π s ω ∈ K
  /-- The wealth equation. -/
  equation : HasItoDifferential hB T X
    (fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω) * X s ω)
    fun j s ω ↦ noiseExposure (S s ω) (π s ω) j * X s ω
  /-- The initial wealth. -/
  initial : ∀ᵐ ω ∂μ, X 0 ω = x

/-- **Optimal fractions**: among the fractions of wealth in `K` from the initial wealth `x`, the
fractions `π₀` with the wealth `X₀` have the greatest expected utility of terminal wealth, and it is
finite. The competitors are all those whose utility has an integrable negative part. Their utility
is then integrable, so none has an infinite expected utility. -/
structure IsOptimalFraction (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (ρ : ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (S : ℝ≥0 → Ω → Matrix ι J ℝ)
    (K : Set (EuclideanSpace ℝ ι)) (x : ℝ) (U : ℝ → ℝ) (π₀ : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (X₀ : ℝ≥0 → Ω → ℝ) : Prop where
  /-- `X₀` is the wealth of `π₀`. -/
  wealth : IsFractionWealth hB T ρ b S K x π₀ X₀
  /-- The utility of the terminal wealth is integrable. -/
  integrable : Integrable (fun ω ↦ U (X₀ T ω)) μ
  /-- No competitor has a greater expected utility. -/
  le : ∀ π X, IsFractionWealth hB T ρ b S K x π X → Integrable (fun ω ↦ min (U (X T ω)) 0) μ →
    Integrable (fun ω ↦ U (X T ω)) μ ∧ ∫ ω, U (X T ω) ∂μ ≤ ∫ ω, U (X₀ T ω) ∂μ

/-- **The Black–Scholes market**: for one stock with the constant return `m` and volatility `σ`, the
wealth of a constant fraction `p` is `MertonPortfolio.fractionWealth`. -/
theorem isFractionWealth_merton {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W ℱ μ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (r m σ p : ℝ) (hx : 0 < x) :
    IsFractionWealth (.singleton hW) T (fun _ _ ↦ r) (fun _ _ ↦ WithLp.toLp 2 fun _ : Unit ↦ m)
      (fun _ _ ↦ Matrix.of fun _ _ ↦ σ) univ x (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ p)
      (MertonPortfolio.fractionWealth r m σ 0 x W p) where
  fractions _ := .const p
  mem := ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _
  equation := ((MertonPortfolio.isWealth_fractionWealth hW hWc hx p).hasItoDifferential hWc).congr
    (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp [fractionReturn]; ring)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp [noiseExposure_apply]; ring
  initial := ae_of_all _ fun _ ↦ by simp [MertonPortfolio.fractionWealth]

/-- **Fractions with `δ(v) + ⟪π, v⟫ = 0` have the same wealth in both markets.** -/
theorem isFractionWealth_auxiliary_iff
    (hπ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, constraintSupport K (v s ω) + ⟪π s ω, v s ω⟫ = 0) :
    IsFractionWealth hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
        (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S K' x π X
      ↔ IsFractionWealth hB T ρ b S K' x π X := by
  have h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      fractionReturn (auxiliaryRate K (ρ s ω) (v s ω)) (auxiliaryDrift K (b s ω) (v s ω)) (π s ω)
        * X s ω = fractionReturn (ρ s ω) (b s ω) (π s ω) * X s ω := by
    filter_upwards [hπ] with ω h1
    filter_upwards [h1] with s h2
    rw [fractionReturn_auxiliary, h2, add_zero]
  exact ⟨fun hX ↦ ⟨hX.fractions, hX.mem, hX.equation.congr (ae_of_all _ fun _ _ _ ↦ rfl) h
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, hX.initial⟩,
    fun hX ↦ ⟨hX.fractions, hX.mem, hX.equation.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (h.mono fun _ h1 ↦ h1.mono fun _ ↦ Eq.symm)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, hX.initial⟩⟩

section Market

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hρ : PredictableMemLp ℱ μ T 1 ρ)
  (hb : ∀ i, PredictableMemLp ℱ μ T 2 fun s ω ↦ b s ω i - ρ s ω)
  (hS : ∀ i j, PredictableMemLp ℱ μ T ∞ fun s ω ↦ S s ω i j)

include hρ hb in
omit [IsProbabilityMeasure μ] in
private theorem predictableMemLp_fractionReturn
    (hπ : ∀ i, PredictableMemLp ℱ μ T 2 fun s ω ↦ π s ω i) :
    PredictableMemLp ℱ μ T 1 fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω) :=
  hρ.add (.sum Finset.univ fun i ↦ (hπ i).mul (hb i))

include hS in
omit [IsProbabilityMeasure μ] [Fintype J] in
private theorem predictableMemLp_noiseExposure [Finite J]
    (hπ : ∀ i, PredictableMemLp ℱ μ T 2 fun s ω ↦ π s ω i) (j : J) :
    PredictableMemLp ℱ μ T 2 fun s ω ↦ noiseExposure (S s ω) (π s ω) j :=
  (PredictableMemLp.sum Finset.univ fun i ↦ (hS i j).mul (hπ i)).congr
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp only [noiseExposure_apply, mul_comm])

include hBc hρ hb hS

/-- **The wealth equation has a solution** from every `x`, for fractions in `K` that are predictable
and square integrable in time. The rate is predictable and integrable in time, the excess returns
`bᵢ - ρ` are predictable and square integrable in time, the volatility is predictable and bounded on
each path, the Brownian paths are continuous, and the null events are known at time zero. -/
theorem exists_isFractionWealth (hB : IsBrownianFamily B ℱ μ) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hπ : ∀ i, PredictableMemLp ℱ μ T 2 fun s ω ↦ π s ω i)
    (hK : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, π s ω ∈ K) (x : ℝ) :
    ∃ X, IsFractionWealth hB T ρ b S K x π X := by
  obtain ⟨L, -, -, hL0, -, hX⟩ := HasItoDifferential.exists_linear hB hBc h0
    (predictableMemLp_fractionReturn hρ hb hπ) (predictableMemLp_noiseExposure hS hπ)
    (ξ := fun _ ↦ x) measurable_const
  exact ⟨_, hπ, hK, hX, hL0.mono fun ω h ↦ by simp [h]⟩

/-- The wealth is the initial wealth times an exponential, whose exponent has an Itô differential
once the null events are known at time zero. -/
private theorem IsFractionWealth.exists_exponent (hX : IsFractionWealth hB T ρ b S K x π X) :
    ∃ L : ℝ≥0 → Ω → ℝ,
      HasItoDifferential hB.nullAugmentation T L (fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω)
        - 1 / 2 * ∑ j, noiseExposure (S s ω) (π s ω) j ^ 2)
        (fun j s ω ↦ noiseExposure (S s ω) (π s ω) j) ∧
      ∀ᵐ ω ∂μ, L 0 ω = 0 ∧ ∀ t ≤ T, X t ω = x * Real.exp (L t ω) := by
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  obtain ⟨L, -, -, hL0, hL, -⟩ := HasItoDifferential.exists_linear hB.nullAugmentation hBc
    le_sup_right ((predictableMemLp_fractionReturn hρ hb hX.fractions).imp
      fun _ h ↦ h.imp_left (predictable_mono hle))
    (fun j ↦ (predictableMemLp_noiseExposure hS hX.fractions j).imp
      fun _ h ↦ h.imp_left (predictable_mono hle)) (ξ := fun _ ↦ 0) measurable_const
  refine ⟨L, hL, ?_⟩
  filter_upwards [hL0, hX.initial,
    (hX.equation.nullAugmentation hBc).ae_forall_eq_mul_exp hBc hL] with ω h1 h2 h3
  exact ⟨h1, fun t ht ↦ by rw [h3 t ht, h1, h2, sub_zero]⟩

variable (hv : ∀ i, PredictableMemLp ℱ μ T 2 fun s ω ↦ v s ω i)
  (hδ : PredictableMemLp ℱ μ T 1 fun s ω ↦ constraintSupport K (v s ω))
include hv hδ

/-- **The comparison of Cvitanić and Karatzas.** Almost surely, at all times `t ≤ T`, the wealth of
the fractions `π` in the auxiliary market is their wealth in the original market times
`exp(∫₀ᵗ (δ(v) + ⟪π, v⟫) ds)`. The rate and `δ(v)` are predictable and integrable in time. The
excess returns `bᵢ - ρ` and `v` are predictable and square integrable in time. The volatility is
predictable and bounded on each path, and the Brownian paths are continuous. -/
theorem IsFractionWealth.ae_forall_auxiliary_eq (hX : IsFractionWealth hB T ρ b S K x π X)
    (hY : IsFractionWealth hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
      (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S K' x π Y) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω
      * Real.exp (driftPath (fun s ω ↦ constraintSupport K (v s ω) + ⟪π s ω, v s ω⟫) t ω) := by
  obtain ⟨L, hL, hXL⟩ := hX.exists_exponent hBc hρ hb hS
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  have hs : PredictableMemLp ℱ μ T 1 fun s ω ↦ constraintSupport K (v s ω) + ⟪π s ω, v s ω⟫ := by
    simp only [inner_eq_sum]
    exact hδ.add (.sum _ fun i ↦ (hX.fractions i).mul (hv i))
  have hD := HasItoDifferential.of_driftPath hB.nullAugmentation hBc (x := fun _ ↦ 0)
    measurable_const (hs.imp fun _ h ↦ h.imp_left (predictable_mono hle))
    (ae_of_all _ fun _ _ _ ↦ (zero_add _).symm)
  have hLD := (hL.add hD hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (b := fun s ω ↦ fractionReturn (auxiliaryRate K (ρ s ω) (v s ω))
      (auxiliaryDrift K (b s ω) (v s ω)) (π s ω)
      - 1 / 2 * ∑ j, noiseExposure (S s ω) (π s ω) j ^ 2)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by rw [fractionReturn_auxiliary]; ring)
    (τ := fun j s ω ↦ noiseExposure (S s ω) (π s ω) j)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ add_zero _
  filter_upwards [hXL, hY.initial,
    (hY.equation.nullAugmentation hBc).ae_forall_eq_mul_exp hBc hLD] with ω h1 h2 h3 t ht
  rw [h3 t ht, h1.2 t ht, h1.1, h2, mul_assoc, ← Real.exp_add]
  simp [driftPath]

variable (hfin : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
  BddAbove (range fun p : K ↦ -⟪(p : EuclideanSpace ℝ ι), v s ω⟫))
include hfin

/-- **Constrained fractions have at most their auxiliary wealth.** From an initial wealth `x ≥ 0`,
the wealth of fractions in `K` is almost surely at most the wealth of the same fractions in the
auxiliary market, at all times `t ≤ T`. The supremum `δ(v)` is finite, and the coefficients are as
in `ae_forall_auxiliary_eq`. -/
theorem IsFractionWealth.ae_forall_le_auxiliary (hX : IsFractionWealth hB T ρ b S K x π X)
    (hY : IsFractionWealth hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
      (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S K' x π Y) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ Y t ω := by
  obtain ⟨L, -, hXL⟩ := hX.exists_exponent hBc hρ hb hS
  filter_upwards [hX.ae_forall_auxiliary_eq hBc hρ hb hS hv hδ hY, hXL, hX.mem, hfin]
    with ω h1 h2 h3 h4 t ht
  rw [h1 t ht]
  refine le_mul_of_one_le_right (by rw [h2.2 t ht]; positivity) (Real.one_le_exp ?_)
  refine integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right ht) ?_)
  filter_upwards [h3, h4] with s h5 h6
  exact neg_le_iff_add_nonneg.1 (le_ciSup h6 ⟨π s ω, h5⟩)

omit [Fintype ι] [IsProbabilityMeasure μ] hBc hρ hb hS hv hδ hfin in
/-- A nondecreasing function is measurable along a positive random variable. -/
private theorem aestronglyMeasurable_utility {U : ℝ → ℝ} (hU : MonotoneOn U (Ioi 0)) {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z μ) (hZ0 : ∀ᵐ ω ∂μ, 0 < Z ω) :
    AEStronglyMeasurable (fun ω ↦ U (Z ω)) μ := by
  have h1 : Monotone fun z ↦ U (Real.exp z) := fun _ _ h ↦
    hU (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.2 h)
  refine ((h1.measurable.comp Real.measurable_log).comp_aemeasurable
    hZ.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [hZ0] with ω h
  simp only [Function.comp_apply, Real.exp_log h]

/-- **An optimum of the auxiliary market solves the constrained problem.** Let `U` be nondecreasing
on `(0, ∞)`, and let `π₀` be optimal in the auxiliary market, without a constraint, from `x > 0`. If
`π₀` takes values in `K` and `δ(v) + ⟪π₀, v⟫ = 0`, then `π₀` is optimal in the original market among
the fractions in `K`, with the same wealth. The coefficients are as in `exists_isFractionWealth` and
`IsFractionWealth.ae_forall_auxiliary_eq`, and `δ(v)` is finite. -/
theorem IsOptimalFraction.of_auxiliary (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hx : 0 < x) {U : ℝ → ℝ}
    (hU : MonotoneOn U (Ioi 0))
    (hX₀ : IsOptimalFraction hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
      (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S univ x U π₀ X₀)
    (hK : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, π₀ s ω ∈ K)
    (hπ₀ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      constraintSupport K (v s ω) + ⟪π₀ s ω, v s ω⟫ = 0) :
    IsOptimalFraction hB T ρ b S K x U π₀ X₀ := by
  have hw := (isFractionWealth_auxiliary_iff hπ₀).1 hX₀.wealth
  refine ⟨⟨hw.fractions, hK, hw.equation, hw.initial⟩, hX₀.integrable, fun π X hX hUX ↦ ?_⟩
  -- the auxiliary wealth of the same fractions
  obtain ⟨Y, hY⟩ := exists_isFractionWealth (K := univ) hBc (hρ.add hδ)
    (b := fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω))
    (fun i ↦ ((hb i).add (hv i)).congr (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by
      simp only [auxiliaryDrift]; ring)) hS hB h0 hX.fractions
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _) x
  obtain ⟨M, -, hXM⟩ := hX.exists_exponent hBc hρ hb hS
  have hXY := hX.ae_forall_le_auxiliary hBc hρ hb hS hv hδ hfin hY hx.le
  have hX0 : ∀ᵐ ω ∂μ, 0 < X T ω := hXM.mono fun ω h ↦ by rw [h.2 T le_rfl]; positivity
  have hY0 : ∀ᵐ ω ∂μ, 0 < Y T ω := by
    filter_upwards [hX0, hXY] with ω h1 h2 using h1.trans_le (h2 T le_rfl)
  have hle : ∀ᵐ ω ∂μ, U (X T ω) ≤ U (Y T ω) := by
    filter_upwards [hX0, hY0, hXY] with ω h1 h2 h3 using hU h1 h2 (h3 T le_rfl)
  have hmX := aestronglyMeasurable_utility hU (hX.equation.aestronglyMeasurable hBc le_rfl) hX0
  have hmY := aestronglyMeasurable_utility hU (hY.equation.aestronglyMeasurable hBc le_rfl) hY0
  obtain ⟨hUY, hle₀⟩ := hX₀.le π Y hY <| hUX.mono (hmY.inf aestronglyMeasurable_const) <| by
    filter_upwards [hle] with ω h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _),
      abs_of_nonpos (min_le_right _ _)]
    exact neg_le_neg (min_le_min_right 0 h)
  have hUX' : Integrable (fun ω ↦ U (X T ω)) μ := by
    refine (hUX.abs.add hUY.abs).mono' hmX ?_
    filter_upwards [hle] with ω h
    rw [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (U (X T ω)) with h1 | h1
    · rw [abs_of_nonneg h1]
      exact (h.trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))
    · rw [min_eq_left h1]
      exact le_add_of_nonneg_right (abs_nonneg _)
  exact ⟨hUX', (integral_mono_ae hUX' hUY hle).trans hle₀⟩

end Market

end MathFinLib.ConstrainedAuxiliaryMarket
