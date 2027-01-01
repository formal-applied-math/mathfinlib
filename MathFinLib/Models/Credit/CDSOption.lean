/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.CoxConstruction
public import MathFinLib.Models.Credit.DefaultTime
public import MathFinLib.Models.Forwards.Black76
public import MathFinLib.Models.BlackScholes.Forward
public import MathFinLib.Pricing.Numeraire
public import MathFinLib.Probability.Martingales.ChangeOfMeasure
public import MathFinLib.Probability.Martingales.DensityConditionalExpectation

/-!
# The option on a credit default swap that knocks out at default

A payer option gives the right, at the option date `T = t 0`, to buy protection on the periods
`t 0 < t 1 < ⋯ < t n` at a spread `K` fixed today. If the name defaults by `T` the option is
void. The short rate and the default intensity are random: `R` is the integrated short rate, `Λ` the
cumulative hazard, both known in the market information `𝓕`, and `τ` is the first time `Λ` reaches
a unit exponential clock independent of the market (`defaultTime`).

* **The forward CDS.** At any date `u ≤ T`, given the market and the default history, the CDS bought
  at spread `K` is worth `1{τ > u} A_u (s_u − K)` (`condExp_discountedCDS`, discounted to time `0`).
  `A` is the pre-default risky annuity and `s` the forward spread.
* **The annuity measure.** `A` discounted at the short rate plus the intensity is a martingale, and
  positive, so it defines a probability measure equivalent to the pricing measure, and `s` is a
  martingale under it up to `T`.
* **The option.** It pays `1{τ > T} A_T (s_T − K)⁺` and is worth `A₀ 𝔼^A[(s_T − K)⁺]`
  (`value_knockOutPayer`). If `s_T` is lognormal under the annuity measure, and the strike,
  the volatility and `T` are positive, this is Black's formula (`value_knockOutPayer_black`).
* **Parity.** The payer less the receiver is `A₀ (s₀ − K)`, the value of the CDS that starts at `T`.

`A₀` and `s₀` are numbers: `A₀` is the mean of `pathAnnuity`, and `s₀` is `1 − ρ` times the ratio
of the means of `pathLosses` and `pathAnnuity` (`initialCDSSpread`), with no conditioning on `𝓕_0`.

## The numéraire that can vanish

The annuity that trades is `1{τ > u} A_u`. It is zero after default, so it is not a numéraire. The
pre-default annuity `A` is positive almost surely, and it is the numéraire here. The
default time leaves the problem first: `IsHazardProcess.value_defaultable` turns a claim paid on
survival into the same claim discounted at `R + Λ`, and the change of numéraire is made in the
market. This uses the knock-out clause. An option that survives a default, such as an index option
with front-end protection, is not treated here.

## What the hypotheses say

* Protection is paid at the end of the period in which default falls, and no accrued premium is
  paid at default. This is the convention of `cdsBuyer`.
* The value of the options needs a clock independent of the market at `T`. That `A` and `s` are the
  annuity and the fair spread of the CDS needs a clock independent of the market at the last payment
  date, and so do the statements about the CDS.
* The rate may be negative; the discount factors of the payment dates are assumed integrable.
* With an intensity `h` and a short rate `r`, take `Λ = driftPath h`
  (`IsIntensity.isHazardProcess`) and `R = driftPath r`.
* The lognormal law of `s_T` under the annuity measure is a hypothesis of Black's formula. It is not
  derived from a model of the intensity.

## Main definitions

* `pathSurvival`, `pathAnnuity`, `pathLosses`: the survival curve, and the legs of `cdsAnnuityGrid`
  and `cdsLossesGrid`, along an outcome of the market.
* `riskyAnnuityAt`, `forwardCDSSpread`, `initialCDSSpread`, `riskyAnnuityMeasure`.
* `discountedCDS`: the discounted cash flows of the CDS.
* `annuitySettled`, `knockOutPayer`, `knockOutReceiver`, `cdsUnderlyings`: a claim settled in the
  annuity, the two options as claims subject to default, and their underlyings.

## Main results

* `condExp_discountedCDS`, `value_cdsBuyer_forward`: the value of the forward CDS.
* `martingale_discounted_riskyAnnuityAt`, `isEquivProbMeasure_riskyAnnuityMeasure`,
  `integral_pathAnnuity_mul_integral`, `martingale_forwardCDSSpread`, `integral_forwardCDSSpread`:
  the annuity measure, the change of numéraire and the mean of the spread.
* `initialCDSSpread_eq_cdsParSpreadGrid`: for a deterministic rate and hazard `s₀` is the par spread
  `cdsParSpreadGrid`.
* `value_defaultable_annuitySettled`: the value of a knock-out claim settled in the annuity.
* `value_knockOutPayer`, `value_knockOutReceiver`, `value_knockOutPayer_eq_integral_max`: the value
  of the options, and the payer as the right to enter the CDS.
* `value_knockOutPayer_sub_value_knockOutReceiver`: parity.
* `value_knockOutPayer_black`, `value_knockOutReceiver_black`: Black's formula.

## References

* [R. J. Martin, *A CDS Option Miscellany*][Martin2011], §2.1. The survival measure there has the
  density of the traded annuity and gives default before `T` probability zero. The measure here has
  the density of the pre-default annuity. The two agree on the market information `𝓕_T`, a remark
  that is not formalized.
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], §16.5 and §16.8
* [D. Lando, *On Cox processes and credit risky bonds*][Lando1994], Lemma 3.1

## Tags

credit default swap option, credit default swaption, risky annuity, survival measure, knock-out at
default, change of numéraire, Black's formula, Cox process, MSC 91G40, MSC 91G20, JEL G12, JEL G13
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Real Set Filter MathFinLib Contracts
open scoped NNReal ENNReal

/-! ### The legs on a path of the market -/

section Legs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {R Λ : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0} {n : ℕ}

/-- The survival curve `s ↦ e^{−Λ_s}` along an outcome of the market. -/
noncomputable def pathSurvival (Λ : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ :=
  rexp (-Λ s.toNNReal ω)

/-- The grid annuity `cdsAnnuityGrid` along an outcome of the market, with the discount factor
`e^{−R}` and the survival curve `e^{−Λ}` of that outcome:
`∑ (tᵢ₊₁ − tᵢ) e^{−(R + Λ)(tᵢ₊₁)}`. -/
noncomputable def pathAnnuity (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  cdsAnnuityGrid (fun s ↦ shortRateDiscount R s ω) (pathSurvival Λ ω) t n

/-- The grid losses `cdsLossesGrid` along an outcome of the market:
`∑ e^{−R(tᵢ₊₁)} (e^{−Λ(tᵢ)} − e^{−Λ(tᵢ₊₁)})`. -/
noncomputable def pathLosses (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  cdsLossesGrid (fun s ↦ shortRateDiscount R s ω) (pathSurvival Λ ω) t n

/-- The **pre-default risky annuity** at `u`, `A_u = e^{R_u + Λ_u} 𝔼[pathAnnuity | 𝓕_u]`. For
`u ≤ t 0` and a clock independent of `𝓕 (t n)` it is what the premium leg of unit spread is worth at
`u` while the name is alive (`condExp_discountedCDS`). At a later date it still counts the premiums
already paid. It is known in the market information `𝓕_u`, and `condExp_pathAnnuity_pos` gives
conditions for it to be positive almost surely. The traded annuity is `1{τ > u} A_u`, which is zero
after default. If `pathAnnuity` is not integrable the value is `0` by convention. -/
noncomputable def riskyAnnuityAt (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (R Λ : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  rexp (R u ω + Λ u ω) * (μ[pathAnnuity R Λ t n | 𝓕 u]) ω

/-- The **forward CDS spread** at `u` with recovery `ρ`, `(1 − ρ) 𝔼[pathLosses | 𝓕_u] /
𝔼[pathAnnuity | 𝓕_u]`. For `u ≤ t 0` and a clock independent of `𝓕 (t n)` it is the spread at which
the two legs are worth the same at `u` while the name is alive (`condExp_discountedCDS`). It
needs integrable legs and at least one period; otherwise it is `0` by convention. -/
noncomputable def forwardCDSSpread (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (R Λ : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ρ : ℝ) (n : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  (1 - ρ) * (μ[pathLosses R Λ t n | 𝓕 u]) ω / (μ[pathAnnuity R Λ t n | 𝓕 u]) ω

/-- The forward CDS spread seen from time `0`, `(1 − ρ) 𝔼[pathLosses] / 𝔼[pathAnnuity]`. It
needs integrable legs and at least one period; otherwise it is `0` by convention. -/
noncomputable def initialCDSSpread (μ : Measure Ω) (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (ρ : ℝ)
    (n : ℕ) : ℝ :=
  (1 - ρ) * (∫ ω, pathLosses R Λ t n ω ∂μ) / ∫ ω, pathAnnuity R Λ t n ω ∂μ

/-- For a deterministic integrated rate `r` and a deterministic cumulative hazard `h`, the forward
spread seen from time `0` is the par spread `cdsParSpreadGrid` of the discount curve `e^{−r}`
and the survival curve `e^{−h}`. -/
theorem initialCDSSpread_eq_cdsParSpreadGrid (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r h : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (ρ : ℝ) (n : ℕ) :
    initialCDSSpread μ (fun s _ ↦ r s) (fun s _ ↦ h s) t ρ n
      = cdsParSpreadGrid (fun s ↦ rexp (-r s)) (fun s ↦ rexp (-h s.toNNReal)) t ρ n := by
  have e (ω : Ω) : pathSurvival (fun s _ ↦ h s) ω = fun s ↦ rexp (-h s.toNNReal) := rfl
  simp only [initialCDSSpread, pathLosses, pathAnnuity, e, shortRateDiscount, integral_const,
    probReal_univ, one_smul, cdsParSpreadGrid]

/-- The **risky annuity measure** for the option date `t 0`: the numéraire measure of the
pre-default annuity against the account `e^{R + Λ}`, which earns the short rate plus the intensity.
Its density is `e^{−(R + Λ)(t₀)} A_{t₀} / A₀` with `A₀ = 𝔼[pathAnnuity]`. If `pathAnnuity`
is not integrable, or there is no period, it is the zero measure. -/
noncomputable def riskyAnnuityMeasure (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) : Measure Ω :=
  numeraireMeasure μ (fun ω ↦ rexp (R (t 0) ω + Λ (t 0) ω)) (riskyAnnuityAt μ 𝓕 R Λ t n (t 0)) 1
    (∫ ω, pathAnnuity R Λ t n ω ∂μ)

theorem pathAnnuity_eq_sum (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    pathAnnuity R Λ t n ω = ∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) *
      (rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω) := by
  simp only [pathAnnuity, cdsAnnuityGrid, pathSurvival, Real.toNNReal_coe]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem pathLosses_eq_sum (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    pathLosses R Λ t n ω = ∑ i ∈ Finset.range n,
      (rexp (-Λ (t i) ω) * shortRateDiscount R (t (i + 1)) ω
        - rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω) := by
  simp only [pathLosses, cdsLossesGrid, pathSurvival, Real.toNNReal_coe]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- With at least one period, the annuity is positive along every outcome. -/
theorem pathAnnuity_pos (ht : StrictMono t) (hn : 0 < n) (ω : Ω) : 0 < pathAnnuity R Λ t n ω := by
  rw [pathAnnuity_eq_sum]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (sub_pos.2 (NNReal.coe_lt_coe.2 (ht i.lt_succ_self)))
    (mul_pos (exp_pos _) (exp_pos _))) (Finset.nonempty_range_iff.2 hn.ne')

variable (hΛ : IsHazardProcess μ 𝓕 Λ)
  (hD : ∀ i < n, Integrable (shortRateDiscount R (t (i + 1))) μ)
include hΛ hD

/-- A discount factor of the grid stays integrable when multiplied by a survival probability. -/
private theorem integrable_survival_mul_discount {i : ℕ} (hi : i < n) (v : ℝ≥0) :
    Integrable (fun ω ↦ rexp (-Λ v ω) * shortRateDiscount R (t (i + 1)) ω) μ := by
  refine (hD i hi).bdd_mul (c := 1) (hΛ.measurable v).neg.exp.aestronglyMeasurable
    (hΛ.nonneg.mono fun ω h ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.2 (neg_nonpos.2 (h v))

theorem integrable_pathAnnuity : Integrable (pathAnnuity R Λ t n) μ := by
  rw [funext (pathAnnuity_eq_sum R Λ t n)]
  exact integrable_finsetSum _ fun i hi ↦
    (integrable_survival_mul_discount hΛ hD (Finset.mem_range.1 hi) _).const_mul _

theorem integrable_pathLosses : Integrable (pathLosses R Λ t n) μ := by
  rw [funext (pathLosses_eq_sum R Λ t n)]
  exact integrable_finsetSum _ fun i hi ↦
    (integrable_survival_mul_discount hΛ hD (Finset.mem_range.1 hi) _).sub
      (integrable_survival_mul_discount hΛ hD (Finset.mem_range.1 hi) _)

variable [IsProbabilityMeasure μ]

/-- The conditional annuity is positive almost surely. -/
theorem condExp_pathAnnuity_pos (ht : StrictMono t) (hn : 0 < n) (u : ℝ≥0) :
    ∀ᵐ ω ∂μ, 0 < (μ[pathAnnuity R Λ t n | 𝓕 u]) ω :=
  condExp_pos_of_ae_pos (𝓕.le u) (integrable_pathAnnuity hΛ hD)
    (ae_of_all _ (pathAnnuity_pos ht hn))

end Legs

/-! ### The forward CDS before the option date -/

section Forward

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {R Λ : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0} {n : ℕ} {ξ : Ω → ℝ}
  {τ : Ω → WithTop ℝ≥0}

/-- The discounted cash flows of the CDS bought at spread `K`, for the default time `τ`. -/
noncomputable def discountedCDS (R : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℕ → ℝ≥0) (K ρ : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (cdsBuyer t K ρ n).pathPV (fun s ↦ shortRateDiscount R s ω)
    (scenarioAt (fun _ ↦ defaultProcess τ) ω)

omit mΩ in
private theorem one_sub_defaultProcess (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (Y : Ω → ℝ) (ω : Ω) :
    {ω | (v : WithTop ℝ≥0) < τ ω}.indicator Y ω = (1 - defaultProcess τ v ω) * Y ω := by
  rcases le_or_gt (τ ω) v with h | h
  · rw [defaultProcess_of_le h, indicator_of_notMem (not_lt.2 h)]
    ring
  · rw [defaultProcess_of_lt h, indicator_of_mem (show ω ∈ {ω | (v : WithTop ℝ≥0) < τ ω} from h)]
    ring

omit mΩ in
private theorem discountedCDS_eq_sum (R : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℕ → ℝ≥0)
    (K ρ : ℝ) (n : ℕ) :
    discountedCDS R τ t K ρ n = ∑ i ∈ Finset.range n,
      ((1 - ρ) • {ω | (t i : WithTop ℝ≥0) < τ ω}.indicator (shortRateDiscount R (t (i + 1)))
        - (1 - ρ + K * ((t (i + 1) : ℝ) - t i)) •
          {ω | (t (i + 1) : WithTop ℝ≥0) < τ ω}.indicator (shortRateDiscount R (t (i + 1)))) := by
  ext ω
  simp only [discountedCDS, cdsBuyer, Contract.pathPV_both, Contract.pathPV_scale,
    pathPV_cdsPremiumLeg, pathPV_cdsProtectionLeg, scenarioAt, Finset.sum_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, one_sub_defaultProcess, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

variable (hΛ : IsHazardProcess μ 𝓕 Λ) (hR : StronglyAdapted 𝓕 R)
  (hD : ∀ i < n, Integrable (shortRateDiscount R (t (i + 1))) μ) (ht : StrictMono t) (hn : 0 < n)
  (hξ : HasLaw ξ (expMeasure 1) μ)
  (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 (t n)) μ)
  (hτ : Measurable τ) (hτξ : τ =ᵐ[μ] defaultTime Λ ξ)
include hΛ hR hD ht hn hξ hi hτξ

/-- **The forward CDS is worth the annuity times the spread difference, until default.** At any
date `u` up to the option date `t 0`, given the market and the default history, the discounted cash
flows of the CDS bought at spread `K` are worth `1{τ > u} e^{−R_u} A_u (s_u − K)`. After default the
annuity is gone and so is the contract. -/
theorem condExp_discountedCDS (K ρ : ℝ) {u : ℝ≥0} (hu : u ≤ t 0) :
    μ[discountedCDS R τ t K ρ n | 𝓕 u ⊔ defaultHistory τ hτ u]
      =ᵐ[μ] {ω | (u : WithTop ℝ≥0) < τ ω}.indicator fun ω ↦ shortRateDiscount R u ω *
        (riskyAnnuityAt μ 𝓕 R Λ t n u ω * (forwardCDSSpread μ 𝓕 R Λ t ρ n u ω - K)) := by
  have hYm {i : ℕ} (hin : i < n) : Measurable[𝓕 (t n)] (shortRateDiscount R (t (i + 1))) :=
    ((hR _).mono (𝓕.mono (ht.monotone hin))).measurable.neg.exp
  have hint {i : ℕ} (hin : i < n) (v : ℝ≥0) := integrable_survival_mul_discount hΛ hD hin v
  have hsurv {i j : ℕ} (hin : i < n) (hjn : j ≤ n) :=
    hΛ.condExp_survival_sup_defaultHistory_of_le hξ hτ hτξ (le_refl u)
      (hu.trans (ht.monotone j.zero_le)) (hu.trans (ht.monotone n.zero_le))
      (ht.monotone hjn) hi (hYm hin) (hint hin (t j))
  have hind {i j : ℕ} (hin : i < n) : Integrable
      ({ω | (t j : WithTop ℝ≥0) < τ ω}.indicator (shortRateDiscount R (t (i + 1)))) μ :=
    (hD i hin).indicator (hτ measurableSet_Ioi)
  have hL : μ[pathLosses R Λ t n | 𝓕 u] =ᵐ[μ] fun ω ↦ ∑ i ∈ Finset.range n,
      ((μ[fun ω ↦ rexp (-Λ (t i) ω) * shortRateDiscount R (t (i + 1)) ω | 𝓕 u]) ω
        - (μ[fun ω ↦ rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω | 𝓕 u]) ω) := by
    have e : pathLosses R Λ t n = ∑ i ∈ Finset.range n,
        ((fun ω ↦ rexp (-Λ (t i) ω) * shortRateDiscount R (t (i + 1)) ω)
          - fun ω ↦ rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω) := by
      ext ω
      simp only [pathLosses_eq_sum, Finset.sum_apply, Pi.sub_apply]
    rw [e]
    refine (condExp_finsetSum (fun i hi' ↦ (hint (Finset.mem_range.1 hi') _).sub
      (hint (Finset.mem_range.1 hi') _)) _).trans ?_
    filter_upwards [(eventually_all_finset _).2 fun i (hi' : i ∈ Finset.range n) ↦ condExp_sub
      (hint (Finset.mem_range.1 hi') (t i)) (hint (Finset.mem_range.1 hi') (t (i + 1))) (𝓕 u)]
      with ω h
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi' ↦ h i hi'
  have hA : μ[pathAnnuity R Λ t n | 𝓕 u] =ᵐ[μ] fun ω ↦ ∑ i ∈ Finset.range n,
      ((t (i + 1) : ℝ) - t i) *
        (μ[fun ω ↦ rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω | 𝓕 u]) ω := by
    have e : pathAnnuity R Λ t n = ∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) •
        fun ω ↦ rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω := by
      ext ω
      simp only [pathAnnuity_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    refine (condExp_finsetSum (fun i hi' ↦ (hint (Finset.mem_range.1 hi') _).smul _) _).trans ?_
    filter_upwards [(eventually_all_finset _).2 fun i (_ : i ∈ Finset.range n) ↦ condExp_smul
      (μ := μ) ((t (i + 1) : ℝ) - t i)
      (fun ω ↦ rexp (-Λ (t (i + 1)) ω) * shortRateDiscount R (t (i + 1)) ω) (𝓕 u)] with ω h
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi' ↦ h i hi'
  rw [discountedCDS_eq_sum]
  refine (condExp_finsetSum (fun i hi' ↦ ((hind (Finset.mem_range.1 hi')).smul _).sub
    ((hind (Finset.mem_range.1 hi')).smul _)) _).trans ?_
  filter_upwards [hL, hA, condExp_pathAnnuity_pos hΛ hD ht hn u,
    (eventually_all_finset _).2 fun i (hi' : i ∈ Finset.range n) ↦ condExp_sub
      ((hind (j := i) (Finset.mem_range.1 hi')).smul (1 - ρ))
      ((hind (j := i + 1) (Finset.mem_range.1 hi')).smul (1 - ρ + K * ((t (i + 1) : ℝ) - t i)))
      (𝓕 u ⊔ defaultHistory τ hτ u),
    (eventually_all_finset _).2 fun i (_ : i ∈ Finset.range n) ↦ condExp_smul (μ := μ) (1 - ρ)
      ({ω | (t i : WithTop ℝ≥0) < τ ω}.indicator (shortRateDiscount R (t (i + 1))))
      (𝓕 u ⊔ defaultHistory τ hτ u),
    (eventually_all_finset _).2 fun i (_ : i ∈ Finset.range n) ↦ condExp_smul (μ := μ)
      (1 - ρ + K * ((t (i + 1) : ℝ) - t i))
      ({ω | (t (i + 1) : WithTop ℝ≥0) < τ ω}.indicator (shortRateDiscount R (t (i + 1))))
      (𝓕 u ⊔ defaultHistory τ hτ u),
    (eventually_all_finset _).2 fun i (hi' : i ∈ Finset.range n) ↦
      hsurv (j := i) (Finset.mem_range.1 hi') (Finset.mem_range.1 hi').le,
    (eventually_all_finset _).2 fun i (hi' : i ∈ Finset.range n) ↦
      hsurv (j := i + 1) (Finset.mem_range.1 hi') (Finset.mem_range.1 hi')]
    with ω hLω hAω hpos h1 h2 h3 h4 h5
  have hexp : shortRateDiscount R u ω * rexp (R u ω + Λ u ω) = rexp (Λ u ω) := by
    rw [shortRateDiscount, ← Real.exp_add, neg_add_cancel_left]
  have hfin : shortRateDiscount R u ω *
      (riskyAnnuityAt μ 𝓕 R Λ t n u ω * (forwardCDSSpread μ 𝓕 R Λ t ρ n u ω - K))
      = rexp (Λ u ω) * ((1 - ρ) * (μ[pathLosses R Λ t n | 𝓕 u]) ω
        - K * (μ[pathAnnuity R Λ t n | 𝓕 u]) ω) := by
    rw [riskyAnnuityAt, forwardCDSSpread, ← hexp]
    field_simp
  rw [Finset.sum_apply]
  by_cases hω : ω ∈ {ω | (u : WithTop ℝ≥0) < τ ω}
  · rw [indicator_of_mem hω, hfin, hLω, hAω]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [h1 i hi', Pi.sub_apply, h2 i hi', h3 i hi', Pi.smul_apply, Pi.smul_apply, h4 i hi',
      h5 i hi', indicator_of_mem hω, indicator_of_mem hω, smul_eq_mul, smul_eq_mul]
    ring
  · rw [indicator_of_notMem hω]
    refine Finset.sum_eq_zero fun i hi' ↦ ?_
    rw [h1 i hi', Pi.sub_apply, h2 i hi', h3 i hi', Pi.smul_apply, Pi.smul_apply, h4 i hi',
      h5 i hi', indicator_of_notMem hω, indicator_of_notMem hω, smul_zero, smul_zero, sub_zero]

end Forward

/-! ### The risky annuity measure -/

section AnnuityMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {R Λ : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0} {n : ℕ}

/-- **The discounted pre-default annuity is a martingale** of the market filtration, when the
discount factor is `e^{−(R + Λ)}`. If `pathAnnuity` is not integrable it is the zero process. -/
theorem martingale_discounted_riskyAnnuityAt [IsFiniteMeasure μ] (𝓕 : Filtration ℝ≥0 mΩ)
    (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    Martingale (fun u ω ↦ shortRateDiscount (fun u ω ↦ R u ω + Λ u ω) u ω *
      riskyAnnuityAt μ 𝓕 R Λ t n u ω) 𝓕 μ := by
  convert martingale_condExp (pathAnnuity R Λ t n) 𝓕 μ using 1
  funext u ω
  rw [shortRateDiscount, riskyAnnuityAt, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- The density of the risky annuity measure is the conditional annuity over its mean. -/
theorem riskyAnnuityMeasure_eq_withDensity (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (R Λ : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    riskyAnnuityMeasure μ 𝓕 R Λ t n = μ.withDensity fun ω ↦ ENNReal.ofReal
      ((μ[pathAnnuity R Λ t n | 𝓕 (t 0)]) ω / ∫ ω, pathAnnuity R Λ t n ω ∂μ) := by
  rw [riskyAnnuityMeasure, numeraireMeasure]
  congr 1
  funext ω
  rw [numeraireDensity, riskyAnnuityAt, mul_one, mul_comm (∫ ω, _ ∂μ),
    mul_div_mul_left _ _ (exp_pos _).ne']

variable [IsProbabilityMeasure μ] (hΛ : IsHazardProcess μ 𝓕 Λ)
  (hD : ∀ i < n, Integrable (shortRateDiscount R (t (i + 1))) μ) (ht : StrictMono t) (hn : 0 < n)
include hΛ hD ht hn

theorem integral_pathAnnuity_pos : 0 < ∫ ω, pathAnnuity R Λ t n ω ∂μ := by
  have hpos := pathAnnuity_pos (R := R) (Λ := Λ) ht hn
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) (integrable_pathAnnuity hΛ hD),
    Function.support_eq_univ fun ω ↦ (hpos ω).ne', measure_univ]
  exact zero_lt_one

/-- **The risky annuity measure is a probability measure equivalent to the pricing measure.** The
pre-default annuity is positive almost surely on all of `Ω`, so the event of default before the
option date is null under one measure only if it is null under the other. -/
theorem isEquivProbMeasure_riskyAnnuityMeasure :
    IsEquivProbMeasure μ (riskyAnnuityMeasure μ 𝓕 R Λ t n) := by
  have hA := integral_pathAnnuity_pos hΛ hD ht hn
  have hpos := condExp_pathAnnuity_pos hΛ hD ht hn (t 0)
  rw [riskyAnnuityMeasure_eq_withDensity]
  refine isEquivProbMeasure_withDensity_of_isProbabilityMeasure μ
    (integrable_condExp.div_const _).aemeasurable (hpos.mono fun ω h ↦ div_pos h hA) ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_condExp.div_const _)
      (hpos.mono fun ω h ↦ (div_pos h hA).le),
    integral_div, integral_condExp (𝓕.le _), div_self hA.ne', ENNReal.ofReal_one]

/-- **The change of numéraire**: `A₀ 𝔼^A[X] = 𝔼[𝔼[pathAnnuity | 𝓕_{t₀}] X]`, integrable or not.
`changeOfNumeraire` does not apply: it asks for a numéraire positive at every outcome, and the
conditional annuity is positive almost surely. -/
theorem integral_pathAnnuity_mul_integral (X : Ω → ℝ) :
    (∫ ω, pathAnnuity R Λ t n ω ∂μ) * ∫ ω, X ω ∂(riskyAnnuityMeasure μ 𝓕 R Λ t n)
      = ∫ ω, (μ[pathAnnuity R Λ t n | 𝓕 (t 0)]) ω * X ω ∂μ := by
  have hA := integral_pathAnnuity_pos hΛ hD ht hn
  rw [riskyAnnuityMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    ((stronglyMeasurable_condExp.mono (𝓕.le _)).measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae ((condExp_pathAnnuity_pos hΛ hD ht hn (t 0)).mono fun ω h ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (div_pos h hA).le, smul_eq_mul]
  field_simp

/-- **The forward CDS spread is a martingale under the risky annuity measure**, up to the option
date. -/
theorem martingale_forwardCDSSpread (ρ : ℝ) :
    Martingale (fun u ↦ forwardCDSSpread μ 𝓕 R Λ t ρ n (min u (t 0))) 𝓕
      (riskyAnnuityMeasure μ 𝓕 R Λ t n) := by
  have hA := integral_pathAnnuity_pos hΛ hD ht hn
  set A₀ := ∫ ω, pathAnnuity R Λ t n ω ∂μ with hA₀
  -- the density process, made nonnegative everywhere
  let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ max ((μ[pathAnnuity R Λ t n | 𝓕 u]) ω) 0 / A₀
  have hZe (u : ℝ≥0) : Z u =ᵐ[μ] A₀⁻¹ • μ[pathAnnuity R Λ t n | 𝓕 u] :=
    (condExp_pathAnnuity_pos hΛ hD ht hn u).mono fun ω h ↦ by
      simp only [Z, max_eq_left h.le, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hm := (martingale_condExp (pathAnnuity R Λ t n) 𝓕 μ).smul A₀⁻¹
  have hZa (u : ℝ≥0) : StronglyMeasurable[𝓕 u] (Z u) :=
    ((stronglyMeasurable_condExp.measurable.max measurable_const).div_const _).stronglyMeasurable
  have hZ : Martingale Z 𝓕 μ := ⟨hZa, fun s u hsu ↦
    (condExp_congr_ae (hZe u)).trans ((hm.condExp_ae_eq hsu).trans (hZe s).symm)⟩
  have hZ0 (u : ℝ≥0) (ω : Ω) : 0 ≤ Z u ω := div_nonneg (le_max_right _ _) hA.le
  have hQ : riskyAnnuityMeasure μ 𝓕 R Λ t n
      = μ.withDensity fun ω ↦ ENNReal.ofReal (Z (t 0) ω) := by
    rw [riskyAnnuityMeasure_eq_withDensity, ← hA₀]
    refine withDensity_congr_ae ((hZe (t 0)).mono fun ω h ↦ ?_)
    beta_reduce
    rw [h, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hS (u : ℝ≥0) : StronglyMeasurable[𝓕 u] (forwardCDSSpread μ 𝓕 R Λ t ρ n u) :=
    ((stronglyMeasurable_condExp.measurable.const_mul _).div
      stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have hM := (martingale_condExp (pathLosses R Λ t n) 𝓕 μ).smul ((1 - ρ) / A₀)
  have hZS (u : ℝ≥0) : (fun ω ↦ Z u ω * forwardCDSSpread μ 𝓕 R Λ t ρ n u ω)
      =ᵐ[μ] (((1 - ρ) / A₀) • fun u ↦ μ[pathLosses R Λ t n | 𝓕 u]) u := by
    filter_upwards [hZe u, condExp_pathAnnuity_pos hΛ hD ht hn u] with ω h h'
    rw [h, forwardCDSSpread, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
  have hint {u : ℝ≥0} {v : ℝ≥0} : Integrable (forwardCDSSpread μ 𝓕 R Λ t ρ n u)
      (μ.withDensity fun ω ↦ ENNReal.ofReal (Z v ω))
        ↔ Integrable (fun ω ↦ forwardCDSSpread μ 𝓕 R Λ t ρ n u ω * Z v ω) μ := by
    rw [integrable_withDensity_iff ((hZa v).mono (𝓕.le v)).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hZ0 v _)]
  rw [hQ]
  refine martingale_min_withDensity_of_ae_martingale (t 0) ((hZa _).mono (𝓕.le _)).measurable
    (hZ0 _) hS hZ hM (fun u _ ↦ hZS u) fun u hu ↦ hint.1 ?_
  have h1 : Integrable (forwardCDSSpread μ 𝓕 R Λ t ρ n u)
      (μ.withDensity fun ω ↦ ENNReal.ofReal (Z u ω)) :=
    hint.2 (((hM.integrable u).congr (hZS u).symm).congr (ae_of_all _ fun ω ↦ mul_comm _ _))
  exact integrable_of_integrable_trim (𝓕.le u)
    (trim_withDensity_ofReal_of_martingale hZ hu (hZ0 u) (hZ0 _) ▸ h1.trim (𝓕.le u) (hS u))

/-- The forward CDS spread at the option date is integrable under the risky annuity measure. -/
theorem integrable_forwardCDSSpread (ρ : ℝ) :
    Integrable (forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0)) (riskyAnnuityMeasure μ 𝓕 R Λ t n) := by
  simpa only [min_self] using (martingale_forwardCDSSpread hΛ hD ht hn ρ).integrable (t 0)

/-- **The mean of the forward CDS spread under the risky annuity measure is `s₀`**, the spread seen
from time `0` (`initialCDSSpread`). -/
theorem integral_forwardCDSSpread (ρ : ℝ) :
    ∫ ω, forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω ∂(riskyAnnuityMeasure μ 𝓕 R Λ t n)
      = initialCDSSpread μ R Λ t ρ n := by
  rw [initialCDSSpread, eq_div_iff (integral_pathAnnuity_pos hΛ hD ht hn).ne', mul_comm,
    integral_pathAnnuity_mul_integral hΛ hD ht hn,
    ← integral_condExp (f := pathLosses R Λ t n) (𝓕.le (t 0)), ← integral_const_mul]
  refine integral_congr_ae ((condExp_pathAnnuity_pos hΛ hD ht hn (t 0)).mono fun ω h ↦ ?_)
  beta_reduce
  rw [forwardCDSSpread, mul_div_cancel₀ _ h.ne']

end AnnuityMeasure

/-! ### The option that knocks out -/

section Option

/-- A claim settled in the annuity: it pays `A · g(s)` at `T`, where the two underlyings are the
annuity `A` (index `0`) and the spread `s` (index `1`). -/
def annuitySettled (T : ℝ≥0) (g : ℝ → ℝ) (hg : Measurable g) : TerminalClaim (Fin 2) :=
  ⟨T, fun x ↦ x 0 * g (x 1), (measurable_pi_apply 0).mul (hg.comp (measurable_pi_apply 1))⟩

/-- The **payer option** on a CDS that knocks out at default: at `T` it pays
`1{τ > T} A_T (s_T − K)⁺`. -/
def knockOutPayer (T : ℝ≥0) (K : ℝ) : TerminalClaim (Option (Fin 2)) :=
  defaultable (annuitySettled T (fun s ↦ max (s - K) 0) (by fun_prop))

/-- The **receiver option** on a CDS that knocks out at default: at `T` it pays
`1{τ > T} A_T (K − s_T)⁺`. -/
def knockOutReceiver (T : ℝ≥0) (K : ℝ) : TerminalClaim (Option (Fin 2)) :=
  defaultable (annuitySettled T (fun s ↦ max (K - s) 0) (by fun_prop))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {R Λ : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0} {n : ℕ} {ξ : Ω → ℝ}

/-- The pre-default annuity and the forward spread of a CDS, as the underlyings of its options. -/
noncomputable def cdsUnderlyings (μ : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (R Λ : ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ρ : ℝ) (n : ℕ) : Fin 2 → ℝ≥0 → Ω → ℝ :=
  ![riskyAnnuityAt μ 𝓕 R Λ t n, forwardCDSSpread μ 𝓕 R Λ t ρ n]

variable [IsProbabilityMeasure μ] (hΛ : IsHazardProcess μ 𝓕 Λ) (hR : StronglyAdapted 𝓕 R)
  (hD : ∀ i < n, Integrable (shortRateDiscount R (t (i + 1))) μ) (ht : StrictMono t) (hn : 0 < n)
  (hξ : HasLaw ξ (expMeasure 1) μ)
  (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 (t 0)) μ)
include hΛ hR hD ht hn hξ hi

/-- **A knock-out claim settled in the annuity is an expectation under the annuity measure**: the
claim paying `1{τ > T} A_T g(s_T)` at the option date `T = t 0` is worth `A₀ 𝔼^A[g(s_T)]`. The
default time leaves through `IsHazardProcess.value_defaultable`, which adds the hazard to the
rate; what remains is a change of numéraire in the market. The value is a price when `g(s_T)` is
integrable under the annuity measure; otherwise both sides are `0` by convention. -/
theorem value_defaultable_annuitySettled (ρ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n))
        (defaultable (annuitySettled (t 0) g hg))
      = (∫ ω, pathAnnuity R Λ t n ω ∂μ) * ∫ ω, g (forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω)
          ∂(riskyAnnuityMeasure μ 𝓕 R Λ t n) := by
  have hX (i : Fin 2) : Measurable[𝓕 (t 0)] (cdsUnderlyings μ 𝓕 R Λ t ρ n i (t 0)) := by
    fin_cases i
    · exact ((hR _).measurable.add (hΛ.adapted _).measurable).exp.mul
        stronglyMeasurable_condExp.measurable
    · exact (stronglyMeasurable_condExp.measurable.const_mul _).div
        stronglyMeasurable_condExp.measurable
  rw [hΛ.value_defaultable hξ (annuitySettled (t 0) g hg) hi (hR _).measurable hX,
    integral_pathAnnuity_mul_integral hΛ hD ht hn]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [TerminalClaim.pathPV_eq, annuitySettled, scenarioAt, cdsUnderlyings,
    Matrix.cons_val_zero, Matrix.cons_val_one, shortRateDiscount, riskyAnnuityAt]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **The payer option that knocks out is `A₀` times an annuity-measure call on the spread**:
`A₀ 𝔼^A[(s_T − K)⁺]`, at the option date `T = t 0`. -/
theorem value_knockOutPayer (ρ K : ℝ) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutPayer (t 0) K)
      = (∫ ω, pathAnnuity R Λ t n ω ∂μ) * ∫ ω, max (forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω - K) 0
          ∂(riskyAnnuityMeasure μ 𝓕 R Λ t n) :=
  value_defaultable_annuitySettled hΛ hR hD ht hn hξ hi ρ _

/-- **The receiver option that knocks out is `A₀` times an annuity-measure put on the spread.** -/
theorem value_knockOutReceiver (ρ K : ℝ) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutReceiver (t 0) K)
      = (∫ ω, pathAnnuity R Λ t n ω ∂μ) * ∫ ω, max (K - forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω) 0
          ∂(riskyAnnuityMeasure μ 𝓕 R Λ t n) :=
  value_defaultable_annuitySettled hΛ hR hD ht hn hξ hi ρ _

/-- **Payer–receiver parity**: the payer minus the receiver is `A₀ (s₀ − K)`. No law of the spread
is assumed. -/
theorem value_knockOutPayer_sub_value_knockOutReceiver (ρ K : ℝ) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutPayer (t 0) K)
      - HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutReceiver (t 0) K)
      = (∫ ω, pathAnnuity R Λ t n ω ∂μ) * (initialCDSSpread μ R Λ t ρ n - K) := by
  have := (isEquivProbMeasure_riskyAnnuityMeasure hΛ hD ht hn).isProb
  have hs := integrable_forwardCDSSpread hΛ hD ht hn ρ
  rw [value_knockOutPayer hΛ hR hD ht hn hξ hi, value_knockOutReceiver hΛ hR hD ht hn hξ hi,
    ← mul_sub, ← integral_forwardCDSSpread hΛ hD ht hn ρ]
  congr 1
  refine (integral_sub (hs.sub (integrable_const K)).pos_part
    ((integrable_const K).sub hs).pos_part).symm.trans ?_
  calc _ = ∫ ω, (forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω - K)
        ∂(riskyAnnuityMeasure μ 𝓕 R Λ t n) := integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp only [Pi.sub_apply]
          rw [← neg_sub (forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω) K,
            max_zero_sub_max_neg_zero_eq_self])
    _ = _ := by rw [integral_sub hs (integrable_const K), integral_const, probReal_univ, one_smul]

/-- **Black's formula for the payer option that knocks out.** If the forward spread at the option
date is lognormal under the risky annuity measure, `s_T = bsTerminal F 0 σ T Z` with `Z` standard
normal there, and `K`, `σ` and `T` are positive (`BSCallHyp`), the option is worth
`A₀ [s₀ Φ(d₁) − K Φ(d₂)]` (`blackPayerSwaption`). The centre `F` is then the forward spread `s₀`,
the mean under that measure. The lognormal law is a hypothesis; it is not derived from a model of
the intensity. -/
theorem value_knockOutPayer_black (ρ : ℝ) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : Q = riskyAnnuityMeasure μ 𝓕 R Λ t n) {F K σ : ℝ} {Z : Ω → ℝ}
    (hZ : BSCallHyp Q F K 0 σ (t 0) Z)
    (hs : forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) =ᵐ[Q] fun ω ↦ bsTerminal F 0 σ (t 0) (Z ω)) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutPayer (t 0) K)
      = blackPayerSwaption (∫ ω, pathAnnuity R Λ t n ω ∂μ) (initialCDSSpread μ R Λ t ρ n) K σ
          (t 0) := by
  have hF : initialCDSSpread μ R Λ t ρ n = F := by
    rw [← integral_forwardCDSSpread hΛ hD ht hn ρ, ← hQ, integral_congr_ae hs]
    simpa using discounted_terminal_eq_S0 hZ
  rw [value_knockOutPayer hΛ hR hD ht hn hξ hi, ← hQ, hF, blackPayerSwaption,
    integral_congr_ae (hs.mono fun ω h ↦ by beta_reduce; rw [h] :
      (fun ω ↦ max (forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) ω - K) 0)
        =ᵐ[Q] fun ω ↦ max (bsTerminal F 0 σ (t 0) (Z ω) - K) 0)]
  simpa using congrArg ((∫ ω, pathAnnuity R Λ t n ω ∂μ) * ·) (black_futures_formula hZ 0)

/-- **Black's formula for the receiver option that knocks out**, by parity and under the hypotheses
of `value_knockOutPayer_black`. -/
theorem value_knockOutReceiver_black (ρ : ℝ) {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQ : Q = riskyAnnuityMeasure μ 𝓕 R Λ t n) {F K σ : ℝ} {Z : Ω → ℝ}
    (hZ : BSCallHyp Q F K 0 σ (t 0) Z)
    (hs : forwardCDSSpread μ 𝓕 R Λ t ρ n (t 0) =ᵐ[Q] fun ω ↦ bsTerminal F 0 σ (t 0) (Z ω)) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutReceiver (t 0) K)
      = blackReceiverSwaption (∫ ω, pathAnnuity R Λ t n ω ∂μ) (initialCDSSpread μ R Λ t ρ n) K σ
          (t 0) := by
  linarith [value_knockOutPayer_sub_value_knockOutReceiver hΛ hR hD ht hn hξ hi ρ K,
    value_knockOutPayer_black hΛ hR hD ht hn hξ hi ρ hQ hZ hs,
    swaption_payer_receiver_parity (∫ ω, pathAnnuity R Λ t n ω ∂μ) (initialCDSSpread μ R Λ t ρ n)
      K σ (t 0)]

end Option

/-! ### The option is the right to enter the forward CDS -/

section Exercise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {R Λ : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0} {n : ℕ} {ξ : Ω → ℝ}
  {τ : Ω → WithTop ℝ≥0} (hΛ : IsHazardProcess μ 𝓕 Λ) (hR : StronglyAdapted 𝓕 R)
  (hD : ∀ i < n, Integrable (shortRateDiscount R (t (i + 1))) μ) (ht : StrictMono t) (hn : 0 < n)
  (hξ : HasLaw ξ (expMeasure 1) μ)
  (hi : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 (t n)) μ)
  (hτ : Measurable τ) (hτξ : τ =ᵐ[μ] defaultTime Λ ξ)
include hΛ hR hD ht hn hξ hi hτξ

/-- **The payer option is the right to buy protection at `K`.** Its value is the mean of the
positive part of the discounted value, at the option date and given the market and the default
history, of the CDS bought at spread `K` on the periods after that date. -/
theorem value_knockOutPayer_eq_integral_max (K ρ : ℝ) :
    HasCashflows.value μ (shortRateDiscount R)
        (withDefault (defaultTime Λ ξ) (cdsUnderlyings μ 𝓕 R Λ t ρ n)) (knockOutPayer (t 0) K)
      = ∫ ω, max ((μ[discountedCDS R τ t K ρ n | 𝓕 (t 0) ⊔ defaultHistory τ hτ (t 0)]) ω) 0 ∂μ := by
  rw [HasCashflows.value, HasCashflows.valueOf, knockOutPayer, pathPV_defaultable]
  refine integral_congr_ae ?_
  filter_upwards [condExp_discountedCDS hΛ hR hD ht hn hξ hi hτ hτξ K ρ le_rfl, hτξ,
    condExp_pathAnnuity_pos hΛ hD ht hn (t 0)] with ω h h' hpos
  have hA : 0 < shortRateDiscount R (t 0) ω * riskyAnnuityAt μ 𝓕 R Λ t n (t 0) ω :=
    mul_pos (exp_pos _) (mul_pos (exp_pos _) hpos)
  rw [h]
  simp only [indicator, mem_ofPred_eq, h', TerminalClaim.pathPV_eq, annuitySettled, scenarioAt,
    cdsUnderlyings, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs
  · rw [← mul_assoc, ← mul_assoc, ← mul_zero (shortRateDiscount R (t 0) ω * _),
      ← mul_max_of_nonneg _ _ hA.le, mul_zero]
  · exact (max_self 0).symm

include hτ in
/-- **The CDS that starts at `t 0`, bought today at spread `K`, is worth `A₀ (s₀ − K)`.** The
periods begin at the option date, so a default by that date leaves no cash flow: the contract
knocks out. By `value_knockOutPayer_sub_value_knockOutReceiver`, a payer less a receiver has the
same value. -/
theorem value_cdsBuyer_forward (K ρ : ℝ) :
    (cdsBuyer t K ρ n).value μ (shortRateDiscount R) (fun _ ↦ defaultProcess τ)
      = (∫ ω, pathAnnuity R Λ t n ω ∂μ) * (initialCDSSpread μ R Λ t ρ n - K) := by
  have hm : 𝓕 (t 0) ⊔ defaultHistory τ hτ (t 0) ≤ mΩ := sup_le (𝓕.le _) ((defaultHistory τ hτ).le _)
  have hi0 : Indep (MeasurableSpace.comap ξ inferInstance) (𝓕 (t 0)) μ :=
    indep_of_indep_of_le_right hi (𝓕.mono (ht.monotone n.zero_le))
  have h := value_defaultable_annuitySettled hΛ hR hD ht hn hξ hi0 ρ
    (g := fun s ↦ s - K) (by fun_prop)
  have := (isEquivProbMeasure_riskyAnnuityMeasure hΛ hD ht hn).isProb
  rw [integral_sub (integrable_forwardCDSSpread hΛ hD ht hn ρ) (integrable_const K),
    integral_forwardCDSSpread hΛ hD ht hn ρ, integral_const, probReal_univ, one_smul] at h
  rw [← h, Contract.value_eq_integral, HasCashflows.value, HasCashflows.valueOf,
    pathPV_defaultable, ← integral_condExp hm]
  refine integral_congr_ae ?_
  filter_upwards [condExp_discountedCDS hΛ hR hD ht hn hξ hi hτ hτξ K ρ le_rfl, hτξ] with ω h h'
  refine h.trans ?_
  simp only [indicator, mem_ofPred_eq, h', TerminalClaim.pathPV_eq, annuitySettled, scenarioAt,
    cdsUnderlyings, Matrix.cons_val_zero, Matrix.cons_val_one]

end Exercise

end MathFinLib.Cox
