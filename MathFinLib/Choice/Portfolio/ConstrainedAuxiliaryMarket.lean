/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Utility.ConstrainedExponentialUtility
public import MathFinLib.Probability.Brownian.SDE.LinearEquation

/-!
# Portfolio constraints through auxiliary markets

An investor in a Brownian market with the rate `ρ`, the stock drifts `b` and the volatility `S`
holds the fractions `π` of wealth in the stocks, without consumption. The wealth solves
`dX = X ((ρ + ∑ᵢ πᵢ (bᵢ - ρ)) dt + πS dB)`. The fractions must lie in a set `K`. For a process `v`
let `δ(v) = sup_{p ∈ K} (-⟪p, v⟫)`. The *auxiliary market* has the rate `ρ + δ(v)`, the drifts
`b + v + δ(v)` and the same volatility.

**The comparison.** The wealth of the same fractions in the auxiliary market is their wealth in the
original market times `exp(∫ (δ(v) + ⟪π, v⟫) ds)`. The integrand is nonnegative for fractions in
`K`, so the auxiliary wealth is the greater one.

**The transfer.** Let `π₀` satisfy `δ(v) + ⟪π₀, v⟫ = 0`. Its wealth is the same in both markets. So
if it has at least the expected utility of `π` in the auxiliary market, for fractions `π` in `K`, it
has at least that of `π` in the original market. An optimum of the auxiliary market with values in
`K` that satisfies this equation is therefore optimal under the constraint, among the fractions
whose utilities in both markets are integrable.

The paper of Cvitanić and Karatzas has as many stocks as Brownian motions, consumption, and a closed
convex `K`. Nothing here uses the shape of `K`. It is not proved here that a suitable `v` exists,
nor, for the logarithm, that the minimiser of `2 δ(v) + |σ⁻¹(b - ρ + v)|²` is one.

## Main definitions

* `ConstrainedAuxiliaryMarket.supportGap`: `δ(v)`, with values in `[0, ∞]`.
* `ConstrainedAuxiliaryMarket.IsFractionWealth`: the wealth equation for fractions of wealth.
* `ConstrainedAuxiliaryMarket.auxiliaryRate`, `ConstrainedAuxiliaryMarket.auxiliaryDrift`: the
  coefficients of the auxiliary market.

## Main results

* `ConstrainedAuxiliaryMarket.exists_isFractionWealth`: the wealth equation has a solution.
* `ConstrainedAuxiliaryMarket.IsFractionWealth.ae_forall_auxiliary_eq`: the comparison, as an
  identity.
* `ConstrainedAuxiliaryMarket.IsFractionWealth.ae_forall_le_auxiliary`: constrained fractions have
  at most their auxiliary wealth.
* `ConstrainedAuxiliaryMarket.isFractionWealth_auxiliary_iff`: fractions with
  `δ(v) + ⟪π, v⟫ = 0` have the same wealth in both markets.
* `ConstrainedAuxiliaryMarket.IsFractionWealth.integral_utility_le_of_auxiliary`: the transfer.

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
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal RealInnerProductSpace

namespace MathFinLib.ConstrainedAuxiliaryMarket

variable {ι : Type*} [Fintype ι]

/-! ### The support function of the constraint -/

/-- `δ(v) = sup_{p ∈ K} max(-⟪p, v⟫, 0)`, in `[0, ∞]`. If `0 ∈ K` this is the support function
`sup_{p ∈ K} (-⟪p, v⟫)` of `-K`; for any other `K` it is the positive part of that function. -/
def supportGap (K : Set (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ⨆ p ∈ K, ENNReal.ofReal (-⟪p, v⟫)

variable {K : Set (EuclideanSpace ℝ ι)} {v w p : EuclideanSpace ℝ ι}

/-- `δ(c v) = c δ(v)` for `c ≥ 0`. -/
theorem supportGap_smul {c : ℝ} (hc : 0 ≤ c) :
    supportGap K (c • v) = ENNReal.ofReal c * supportGap K v := by
  simp only [supportGap, ENNReal.mul_iSup, real_inner_smul_right, ← mul_neg, ENNReal.ofReal_mul hc]

/-- `δ(v + w) ≤ δ(v) + δ(w)`. -/
theorem supportGap_add_le : supportGap K (v + w) ≤ supportGap K v + supportGap K w := by
  refine iSup₂_le fun p hp ↦ ?_
  rw [inner_add_right, neg_add]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup₂ (f := fun p (_ : p ∈ K) ↦ ENNReal.ofReal (-⟪p, v⟫)) p hp)
    (le_iSup₂ (f := fun p (_ : p ∈ K) ↦ ENNReal.ofReal (-⟪p, w⟫)) p hp))

/-- `δ(v) + ⟪p, v⟫ ≥ 0` for `p ∈ K`, where `δ(v)` is finite. -/
theorem supportGap_add_inner_nonneg (hp : p ∈ K) (hv : supportGap K v ≠ ∞) :
    0 ≤ (supportGap K v).toReal + ⟪p, v⟫ := by
  have h := (ENNReal.ofReal_le_iff_le_toReal hv).1
    (le_iSup₂ (f := fun p (_ : p ∈ K) ↦ ENNReal.ofReal (-⟪p, v⟫)) p hp)
  linarith

/-! ### Two markets -/

/-- The expected return of the fractions `p` of wealth in stocks with the drifts `m`, the rest
earning the rate `r`: `r + ∑ᵢ pᵢ (mᵢ - r)`. -/
def fractionReturn (r : ℝ) (m p : EuclideanSpace ℝ ι) : ℝ := r + ∑ i, p i * (m i - r)

/-- The rate `r + δ(v)` of the auxiliary market. -/
def auxiliaryRate (K : Set (EuclideanSpace ℝ ι)) (r : ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  r + (supportGap K v).toReal

/-- The drifts `mᵢ + vᵢ + δ(v)` of the auxiliary market. -/
def auxiliaryDrift (K : Set (EuclideanSpace ℝ ι)) (m v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ m i + v i + (supportGap K v).toReal

/-- In the auxiliary market the fractions `p` return `δ(v) + ⟪p, v⟫` more. -/
theorem fractionReturn_auxiliary (r : ℝ) (m v p : EuclideanSpace ℝ ι) :
    fractionReturn (auxiliaryRate K r v) (auxiliaryDrift K m v) p
      = fractionReturn r m p + ((supportGap K v).toReal + ⟪p, v⟫) := by
  have h : ∑ i, p i * (m i + v i + (supportGap K v).toReal - (r + (supportGap K v).toReal))
      = ∑ i, p i * (m i - r) + ∑ i, v i * p i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [fractionReturn, auxiliaryRate, auxiliaryDrift, h, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  ring

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {T : ℝ≥0} {ρ : ℝ≥0 → Ω → ℝ} {b π π₀ v : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
  {S : ℝ≥0 → Ω → Matrix ι J ℝ} {x : ℝ} {X X₀ Y : ℝ≥0 → Ω → ℝ}

/-- **The wealth of fractions of wealth**: `X` starts at `x` and satisfies
`dX = X ((ρ + ∑ᵢ πᵢ (bᵢ - ρ)) dt + πS dB)` on `[0, T]`. The fractions `π` are held in the stocks
and the rest of the wealth earns the rate `ρ`. -/
structure IsFractionWealth (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (ρ : ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (S : ℝ≥0 → Ω → Matrix ι J ℝ)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The wealth equation. -/
  equation : HasItoDifferential hB T X
    (fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω) * X s ω)
    fun j s ω ↦ noiseExposure (S s ω) (π s ω) j * X s ω
  /-- The initial wealth. -/
  initial : ∀ᵐ ω ∂μ, X 0 ω = x

/-- **The wealth equation has a solution** from every `x`, if the return of the fractions is
predictable and integrable in time and their exposure is predictable and square integrable in time.
The Brownian paths are continuous and the null events are known at time zero. -/
theorem exists_isFractionWealth (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (ha : PredictableMemLp ℱ μ T 1 fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω))
    (hσ : ∀ j, PredictableMemLp ℱ μ T 2 fun s ω ↦ noiseExposure (S s ω) (π s ω) j) (x : ℝ) :
    ∃ X, IsFractionWealth hB T ρ b S π x X := by
  obtain ⟨L, -, -, hL0, -, hX⟩ := HasItoDifferential.exists_linear hB hBc h0 ha hσ
    (ξ := fun _ ↦ x) measurable_const
  exact ⟨_, hX, hL0.mono fun ω h ↦ by simp [h]⟩

/-- **Fractions with `δ(v) + ⟪π, v⟫ = 0` have the same wealth in both markets.** -/
theorem isFractionWealth_auxiliary_iff
    (hπ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, (supportGap K (v s ω)).toReal + ⟪π s ω, v s ω⟫ = 0) :
    IsFractionWealth hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
        (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S π x X
      ↔ IsFractionWealth hB T ρ b S π x X := by
  have h : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      fractionReturn (auxiliaryRate K (ρ s ω) (v s ω)) (auxiliaryDrift K (b s ω) (v s ω)) (π s ω)
        * X s ω = fractionReturn (ρ s ω) (b s ω) (π s ω) * X s ω := by
    filter_upwards [hπ] with ω h1
    filter_upwards [h1] with s h2
    rw [fractionReturn_auxiliary, h2, add_zero]
  exact ⟨fun hX ↦ ⟨hX.equation.congr (ae_of_all _ fun _ _ _ ↦ rfl) h
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, hX.initial⟩,
    fun hX ↦ ⟨hX.equation.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (h.mono fun _ h1 ↦ h1.mono fun _ ↦ Eq.symm)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl, hX.initial⟩⟩

namespace IsFractionWealth

section Comparison

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : IsFractionWealth hB T ρ b S π x X)
  (ha : PredictableMemLp ℱ μ T 1 fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω))
  (hσ : ∀ j, PredictableMemLp ℱ μ T 2 fun s ω ↦ noiseExposure (S s ω) (π s ω) j)
include hBc hX ha hσ

/-- The wealth is the initial wealth times an exponential, whose exponent has an Itô differential
once the null events are known at time zero. -/
private theorem exists_exponent : ∃ L : ℝ≥0 → Ω → ℝ,
    HasItoDifferential hB.nullAugmentation T L (fun s ω ↦ fractionReturn (ρ s ω) (b s ω) (π s ω)
      - 1 / 2 * ∑ j, noiseExposure (S s ω) (π s ω) j ^ 2)
      (fun j s ω ↦ noiseExposure (S s ω) (π s ω) j) ∧
    ∀ᵐ ω ∂μ, L 0 ω = 0 ∧ ∀ t ≤ T, X t ω = x * Real.exp (L t ω) := by
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  obtain ⟨L, -, -, hL0, hL, -⟩ := HasItoDifferential.exists_linear hB.nullAugmentation hBc
    le_sup_right (ha.imp fun _ h ↦ h.imp_left (predictable_mono hle))
    (fun j ↦ (hσ j).imp fun _ h ↦ h.imp_left (predictable_mono hle)) (ξ := fun _ ↦ 0)
    measurable_const
  refine ⟨L, hL, ?_⟩
  filter_upwards [hL0, hX.initial,
    (hX.equation.nullAugmentation hBc).ae_forall_eq_mul_exp hBc hL] with ω h1 h2 h3
  exact ⟨h1, fun t ht ↦ by rw [h3 t ht, h1, h2, sub_zero]⟩

variable (hY : IsFractionWealth hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
    (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S π x Y)
  (hv : PredictableMemLp ℱ μ T 1 fun s ω ↦ (supportGap K (v s ω)).toReal + ⟪π s ω, v s ω⟫)
include hY hv

/-- **The comparison of Cvitanić and Karatzas.** Almost surely, at all times `t ≤ T`, the wealth of
the fractions `π` in the auxiliary market is their wealth in the original market times
`exp(∫₀ᵗ (δ(v) + ⟪π, v⟫) ds)`. The return of the fractions and `δ(v) + ⟪π, v⟫` are predictable and
integrable in time, the exposure is predictable and square integrable in time, and the Brownian
paths are continuous. -/
theorem ae_forall_auxiliary_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X t ω
    * Real.exp (driftPath (fun s ω ↦ (supportGap K (v s ω)).toReal + ⟪π s ω, v s ω⟫) t ω) := by
  obtain ⟨L, hL, hXL⟩ := hX.exists_exponent hBc ha hσ
  have hle (t : ℝ≥0) : ℱ t ≤ ItoLocalMartingale.nullAugmentation ℱ μ t := le_sup_left
  have hD := HasItoDifferential.of_driftPath hB.nullAugmentation hBc (x := fun _ ↦ 0)
    measurable_const (hv.imp fun _ h ↦ h.imp_left (predictable_mono hle))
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

variable (hK : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, π s ω ∈ K)
  (hδ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, supportGap K (v s ω) ≠ ∞)
include hK hδ

/-- **Constrained fractions have at most their auxiliary wealth.** Let the fractions lie in `K` and
`δ(v)` be finite, for almost every path at almost every time. From an initial wealth `x ≥ 0`, the
wealth in the original market is almost surely at most the wealth in the auxiliary market, at all
times `t ≤ T`. The integrability is that of `ae_forall_auxiliary_eq`. -/
theorem ae_forall_le_auxiliary (hx : 0 ≤ x) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω ≤ Y t ω := by
  obtain ⟨L, -, hXL⟩ := hX.exists_exponent hBc ha hσ
  filter_upwards [hX.ae_forall_auxiliary_eq hBc ha hσ hY hv, hXL, hK, hδ] with ω h1 h2 h3 h4 t ht
  rw [h1 t ht]
  refine le_mul_of_one_le_right (by rw [h2.2 t ht]; positivity) (Real.one_le_exp ?_)
  refine integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right ht) ?_)
  filter_upwards [h3, h4] with s h5 h6 using supportGap_add_inner_nonneg h5 h6

/-- **Optimality passes from the auxiliary market to the constrained problem.** Let `X₀` be the
auxiliary wealth of fractions `π₀` with `δ(v) + ⟪π₀, v⟫ = 0`, and let `U` be nondecreasing on
`(0, ∞)`. Let `π` have values in `K`, with the wealth `X` in the original market and `Y` in the
auxiliary one, from the same `x > 0`. If the expected utility of `Y_T` is at most that of `X₀_T`,
then `X₀` is also the wealth of `π₀` in the original market, and the expected utility of `X_T` is at
most that of `X₀_T`. The utilities of `X_T` and `Y_T` are integrable.

So if `π₀` has values in `K` and is optimal in the auxiliary market, it is optimal among these
constrained fractions. -/
theorem integral_utility_le_of_auxiliary (hx : 0 < x) {U : ℝ → ℝ} (hU : MonotoneOn U (Ioi 0))
    (hX₀ : IsFractionWealth hB T (fun s ω ↦ auxiliaryRate K (ρ s ω) (v s ω))
      (fun s ω ↦ auxiliaryDrift K (b s ω) (v s ω)) S π₀ x X₀)
    (hπ₀ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      (supportGap K (v s ω)).toReal + ⟪π₀ s ω, v s ω⟫ = 0)
    (hUX : Integrable (fun ω ↦ U (X T ω)) μ) (hUY : Integrable (fun ω ↦ U (Y T ω)) μ)
    (hopt : ∫ ω, U (Y T ω) ∂μ ≤ ∫ ω, U (X₀ T ω) ∂μ) :
    IsFractionWealth hB T ρ b S π₀ x X₀ ∧ ∫ ω, U (X T ω) ∂μ ≤ ∫ ω, U (X₀ T ω) ∂μ := by
  refine ⟨(isFractionWealth_auxiliary_iff hπ₀).1 hX₀, (integral_mono_ae hUX hUY ?_).trans hopt⟩
  obtain ⟨L, -, hXL⟩ := hX.exists_exponent hBc ha hσ
  filter_upwards [hX.ae_forall_le_auxiliary hBc ha hσ hY hv hK hδ hx.le, hXL] with ω h1 h2
  have h3 : 0 < X T ω := by rw [h2.2 T le_rfl]; positivity
  exact hU h3 (h3.trans_le (h1 T le_rfl)) (h1 T le_rfl)

end Comparison

end IsFractionWealth

end MathFinLib.ConstrainedAuxiliaryMarket
