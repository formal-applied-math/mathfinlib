/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Utility.UtilityDuality
public import MathFinLib.Pricing.SelfFinancingNumeraire
public import MathFinLib.Probability.Analysis.MeasurableCluster
public import MathFinLib.Probability.Analysis.SemianalyticIntegral
public import MathFinLib.Probability.Brownian.LocalMartingaleRepresentation

/-!
# The martingale method: optimal terminal wealth in a complete market

An investor with an Inada utility `U` and the capital `x > 0` trades a bank account and as many
stocks as there are Brownian motions, and wants the largest expected utility of the wealth at `T`.
The prices are Itô processes without zeros on the Brownian filtration with the null sets added, the
volatility matrix is invertible, and the prices, the volatilities and the market price of risk are
predictable. Let `H` be the state-price density and `I` the inverse of `U'`. The martingale method
turns the choice of a strategy into the choice of a terminal wealth:

* every self-financing wealth `V ≥ 0` from `x` satisfies `E[H_T V_T] ≤ x`, since `H V` is a
  supermartingale;
* among the wealths with that cost, `I(y H_T)` has the largest expected utility, where `y > 0` is
  the one solution of `E[H_T I(y H_T)] = x`;
* some self-financing strategy from `x` has the terminal wealth `I(y H_T)`, since the martingale
  `E[H_T I(y H_T) | ℱ_t]` is a stochastic integral.

Everything is done under the physical measure: no equivalent martingale measure is used, and the
state-price density need not come from one. Its reciprocal is the process `N` of
`LogOptimalNumeraire.exists_numeraire` (`IsStatePriceDensity.hasItoDifferential_inv`), and `H V` is
the wealth in units of `N`. The coefficients need not be bounded, as long as `H` exists, which
`exists_isStatePriceDensity` gives for a predictable rate integrable in time and a predictable
market price of risk square integrable in time. Two hypotheses join `U` and `H_T`: `H_T I(y H_T)`
and `U(I(y H_T))` are integrable for every `y > 0`. The first is the usual assumption (Jin, Xu and
Zhou, (2.2)), and without it the budget equation can fail to have a solution (Section 2 there). The
second keeps the expected utility of the optimal wealth finite; Jin, Xu and Zhou ask it only at the
solution `y`.

Throughout, the Brownian motions have continuous paths and the filtration contains the null sets.

## Main definitions

* `MartingaleMethod.IsStatePriceDensity`
* `MartingaleMethod.IsNonnegativePortfolio`

## Main results

* `MartingaleMethod.existsUnique_integral_mul_inverseMarginal_eq`: the budget equation has exactly
  one solution.
* `MartingaleMethod.erealIntegral_extendedUtility_le`: no nonnegative wealth with a finite
  cost of at most that of `I(yZ)` has a larger expected utility, when the latter is finite.
* `MartingaleMethod.exists_isStatePriceDensity`: the state-price density exists, as an exponential.
* `MartingaleMethod.IsStatePriceDensity.hasItoDifferential_inv`: its reciprocal is the numéraire of
  the market price of risk.
* `MartingaleMethod.IsNonnegativePortfolio.integral_mul_le`: the budget constraint.
* `MartingaleMethod.exists_isNonnegativePortfolio_of_integrable`: replication of a nonnegative claim
  from its cost under the state-price density.
* `MartingaleMethod.exists_optimal_terminal_wealth`: the martingale method.

## References

* [I. Karatzas, J. P. Lehoczky and S. E. Shreve, *Optimal portfolio and consumption decisions for a
  "small investor" on a finite horizon*][KaratzasLehoczkyShreve1987]
* [J. C. Cox and C.-F. Huang, *Optimal consumption and portfolio policies when asset prices follow a
  diffusion process*][CoxHuang1989]
* [H. Jin, Z. Q. Xu and X. Y. Zhou, *A convex stochastic optimization problem arising from portfolio
  selection*][JinXuZhou2008], Theorem 1.1 and Lemma 2.1 for the static problem

The first two papers were not opened for this module. The static steps were checked against the
third, which takes `U` twice differentiable with `U(0) = 0` and wealths of cost exactly `x`. Here
`U(0+)` may be `-∞`, as for the logarithm, and a wealth may cost less.

## Tags

martingale method, expected utility, complete market, state-price density, optimal terminal wealth,
MSC 91G10, MSC 91G80, MSC 60H30, JEL G11
-/

@[expose] public section

noncomputable section

namespace MathFinLib.MartingaleMethod

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFinLib.FilteredIto MathFinLib.ContinuousMarket
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open scoped NNReal ENNReal

/-! ### The budget equation and the bound on expected utility -/

section Static

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {U : ℝ → ℝ} {Z X : Ω → ℝ} {x y : ℝ}

/-- **The budget equation has one solution.** On a nonzero measure, let `U` be an Inada utility with
inverse marginal utility `I`, and let `Z` be almost surely positive with `Z I(yZ)` integrable for
every `y > 0`. For every `x > 0` there is exactly one `y > 0` with `E[Z I(yZ)] = x`. -/
theorem existsUnique_integral_mul_inverseMarginal_eq [NeZero μ] (hU : IsInadaUtility U)
    (hZ : ∀ᵐ ω ∂μ, 0 < Z ω)
    (hI : ∀ y, 0 < y → Integrable (fun ω ↦ Z ω * inverseMarginal U (y * Z ω)) μ) (hx : 0 < x) :
    ∃! y, 0 < y ∧ ∫ ω, Z ω * inverseMarginal U (y * Z ω) ∂μ = x := by
  let f (y : ℝ) : ℝ := ∫ ω, Z ω * inverseMarginal U (y * Z ω) ∂μ
  have hanti : StrictAntiOn f (Ioi 0) := by
    intro a ha b hb hab
    have h : ∀ᵐ ω ∂μ, Z ω * inverseMarginal U (b * Z ω) < Z ω * inverseMarginal U (a * Z ω) := by
      filter_upwards [hZ] with ω hω
      exact mul_lt_mul_of_pos_left (hU.strictAntiOn_inverseMarginal (mul_pos ha hω)
        (mul_pos hb hω) (mul_lt_mul_of_pos_right hab hω)) hω
    have hle := h.mono fun _ h ↦ h.le
    refine (integral_mono_ae (hI b hb) (hI a ha) hle).lt_of_ne fun he ↦ ?_
    obtain ⟨ω, h1, h2⟩ :=
      (h.and ((integral_eq_iff_of_ae_le (hI b hb) (hI a ha) hle).1 he)).exists
    exact h1.ne h2
  have hdom {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) : ∀ᵐ ω ∂μ,
      ‖Z ω * inverseMarginal U (y * Z ω)‖ ≤ Z ω * inverseMarginal U (a * Z ω) := by
    filter_upwards [hZ] with ω hω
    have hy := ha.trans_le hay
    rw [Real.norm_of_nonneg (mul_pos hω (hU.inverseMarginal_pos (mul_pos hy hω))).le]
    exact mul_le_mul_of_nonneg_left (hU.strictAntiOn_inverseMarginal.antitoneOn (mul_pos ha hω)
      (mul_pos hy hω) (mul_le_mul_of_nonneg_right hay hω.le)) hω.le
  have hcont : ContinuousOn f (Ioi 0) := by
    intro y hy
    have hy2 : 0 < y / 2 := half_pos hy
    refine ContinuousAt.continuousWithinAt (tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ Z ω * inverseMarginal U (y / 2 * Z ω)) ?_ ?_ (hI _ hy2) ?_)
    · filter_upwards [lt_mem_nhds hy] with z hz using (hI z hz).1
    · filter_upwards [lt_mem_nhds (half_lt_self hy)] with z hz using hdom hy2 hz.le
    · filter_upwards [hZ] with ω hω
      have h := hU.continuousOn_inverseMarginal.continuousAt (Ioi_mem_nhds (mul_pos hy hω))
      exact (h.tendsto.comp ((continuous_mul_const (Z ω)).tendsto y)).const_mul (Z ω)
  have hlarge : ∃ b, 0 < b ∧ f b ≤ x := by
    have h : Tendsto f atTop (𝓝 (∫ _, 0 ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω ↦ Z ω * inverseMarginal U (1 * Z ω)) ?_ ?_ (hI 1 one_pos) ?_
      · filter_upwards [eventually_gt_atTop 0] with z hz using (hI z hz).1
      · filter_upwards [eventually_ge_atTop 1] with z hz using hdom one_pos hz
      · filter_upwards [hZ] with ω hω
        simpa using (((hU.tendsto_inverseMarginal_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_id.atTop_mul_const hω)).const_mul (Z ω))
    rw [integral_zero] at h
    obtain ⟨b, h1, h2⟩ := ((h.eventually (ge_mem_nhds hx)).and (eventually_gt_atTop 0)).exists
    exact ⟨b, h2, h1⟩
  have hsmall : ∃ a, 0 < a ∧ x ≤ f a := by
    by_contra! h
    have h1 : ∫⁻ ω, liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Z ω * inverseMarginal U (((k : ℝ) + 1)⁻¹ * Z ω))) atTop ∂μ ≤ ENNReal.ofReal x := by
      refine (lintegral_liminf_le' fun k ↦
        (hI _ (by positivity)).1.aemeasurable.ennreal_ofReal).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_))
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal (hI _ hk) (by
        filter_upwards [hZ] with ω hω
        exact (mul_pos hω (hU.inverseMarginal_pos (mul_pos hk hω))).le)]
      exact ENNReal.ofReal_le_ofReal (h _ hk).le
    have h2 : (fun ω ↦ liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Z ω * inverseMarginal U (((k : ℝ) + 1)⁻¹ * Z ω))) atTop) =ᵐ[μ] fun _ ↦ ∞ := by
      filter_upwards [hZ] with ω hω
      refine (ENNReal.tendsto_ofReal_atTop.comp ((hU.tendsto_inverseMarginal_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ ?_⟩)).const_mul_atTop hω)).liminf_eq
      · simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Z ω)
      · exact mul_pos (by positivity) hω
    rw [lintegral_congr_ae h2, lintegral_const, ENNReal.top_mul (NeZero.ne _)] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  obtain ⟨a, ha, hxa⟩ := hsmall
  obtain ⟨b, hb, hbx⟩ := hlarge
  obtain ⟨y, hy, hyx⟩ := (isPreconnected_Ioi.intermediate_value (mem_Ioi.2 hb) (mem_Ioi.2 ha) hcont)
    ⟨hbx, hxa⟩
  exact ⟨y, ⟨hy, hyx⟩, fun z ⟨hz, hzx⟩ ↦ hanti.injOn hz hy (hzx.trans hyx.symm)⟩

/-- **No affordable wealth has a greater expected utility than `I(yZ)`.** Let `U` be an Inada
utility with inverse marginal utility `I`, let `Z` be almost surely positive and `y > 0`, and let
`Z I(yZ)` and `U(I(yZ))` be integrable. Let `X ≥ 0` almost surely, with `Z X` integrable, cost at
most as much as `I(yZ)`: `E[Z X] ≤ E[Z I(yZ)]`. Then `E[U(X)] ≤ E[U(I(yZ))]`. Where `X = 0` the
utility is its limit `U(0+)`, which may be `-∞`, and so may be the expected utility of `X`. -/
theorem erealIntegral_extendedUtility_le (hU : IsInadaUtility U) (hy : 0 < y)
    (hZ : ∀ᵐ ω ∂μ, 0 < Z ω) (hI : Integrable (fun ω ↦ Z ω * inverseMarginal U (y * Z ω)) μ)
    (hUI : Integrable (fun ω ↦ U (inverseMarginal U (y * Z ω))) μ)
    (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hXi : Integrable (fun ω ↦ Z ω * X ω) μ)
    (hcost : ∫ ω, Z ω * X ω ∂μ ≤ ∫ ω, Z ω * inverseMarginal U (y * Z ω) ∂μ) :
    erealIntegral μ (fun ω ↦ extendedUtility U (X ω))
      ≤ ((∫ ω, U (inverseMarginal U (y * Z ω)) ∂μ : ℝ) : EReal) := by
  have hi : Integrable (fun ω ↦ U (inverseMarginal U (y * Z ω))
      + y * (Z ω * X ω - Z ω * inverseMarginal U (y * Z ω))) μ := hUI.add ((hXi.sub hI).const_mul y)
  refine (erealIntegral_mono (g := fun ω ↦ ((U (inverseMarginal U (y * Z ω))
    + y * (Z ω * X ω - Z ω * inverseMarginal U (y * Z ω)) : ℝ) : EReal)) ?_).trans ?_
  · filter_upwards [hZ, hX] with ω h1 h2
    have h3 := extendedUtility_le_add (U := U) h2 (y * Z ω)
    rw [hU.utilityConjugate_eq (mul_pos hy h1), ← EReal.coe_add] at h3
    exact h3.trans_eq (by congr 1; ring)
  · rw [erealIntegral_coe hi, EReal.coe_le_coe_iff]
    have h := integral_add hUI ((hXi.sub hI).const_mul y)
    simp only [Pi.sub_apply, integral_const_mul, integral_sub hXi hI] at h
    rw [h]
    nlinarith

end Static

/-! ### The state-price density and the portfolios -/

section Market

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- `H` is the **state-price density** on `[0, T]` of a market with the short rate `ρ` and the
market price of risk `θ`: a positive process from `1` with `dH = -H (ρ dt + ∑ⱼ θʲ dBʲ)`. In closed
form `H_t = exp(-∫₀ᵗ ρ ds - ∑ⱼ ∫₀ᵗ θʲ dBʲ - ½ ∫₀ᵗ ∑ⱼ (θʲ)² ds)`. -/
structure IsStatePriceDensity (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (ρ : ℝ≥0 → Ω → ℝ)
    (θ : J → ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) : Prop where
  pos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < H t ω
  initial : ∀ᵐ ω ∂μ, H 0 ω = 1
  equation : HasItoDifferential hB T H (fun s ω ↦ -ρ s ω * H s ω) fun j s ω ↦ -θ j s ω * H s ω

/-- `φ` is a **self-financing portfolio with nonnegative wealth** on `[0, T]`, in assets with the
prices `S`, from the initial capital `x`. -/
structure IsNonnegativePortfolio {ι : Type*} [Fintype ι] (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (S : ι → ℝ≥0 → Ω → ℝ) (x : ℝ) (φ : ι → ℝ≥0 → Ω → ℝ) : Prop
    extends IsSelfFinancingPortfolio hB T S φ where
  initial : ∀ᵐ ω ∂μ, ∑ i, φ i 0 ω * S i 0 ω = x
  nonneg : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ ∑ i, φ i t ω * S i t ω

variable {hB : IsBrownianFamily B ℱ μ} {ρ H β : ℝ≥0 → Ω → ℝ} {θ : J → ℝ≥0 → Ω → ℝ}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0)
include hBc h0

/-- **The state-price density exists**, for Brownian motions with continuous paths on a filtration
that contains the null sets, for a predictable rate that is integrable in time and a predictable
market price of risk that is square integrable in time, bounded predictable processes for example
(`PredictableMemLp.of_ae_abs_le`). It has the form `H = e^L` with
`dL = -(ρ + ½ ∑ⱼ (θʲ)²) dt - ∑ⱼ θʲ dBʲ` and `L₀ = 0`. -/
theorem exists_isStatePriceDensity (hB : IsBrownianFamily B ℱ μ) (hρ : PredictableMemLp ℱ μ T 1 ρ)
    (hθ : ∀ j, PredictableMemLp ℱ μ T 2 (θ j)) :
    ∃ L : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ L ∧ (∀ ω, Continuous fun t ↦ L t ω) ∧
      (∀ᵐ ω ∂μ, L 0 ω = 0) ∧
      HasItoDifferential hB T L (fun s ω ↦ -ρ s ω - 1 / 2 * ∑ j, θ j s ω ^ 2)
        (fun j s ω ↦ -θ j s ω) ∧
      IsStatePriceDensity hB T ρ θ fun t ω ↦ Real.exp (L t ω) := by
  obtain ⟨L, hLa, hLc, hL0, hL, hX⟩ := HasItoDifferential.exists_linear hB hBc h0
    (a := fun s ω ↦ -ρ s ω) (σ := fun j s ω ↦ -θ j s ω)
    (by simpa using hρ.const_mul (-1)) (fun j ↦ by simpa using (hθ j).const_mul (-1))
    (ξ := fun _ ↦ 1) measurable_const
  simp only [one_mul, neg_sq] at hL hX
  exact ⟨L, hLa, hLc, hL0, hL, ae_of_all _ fun _ _ _ ↦ Real.exp_pos _,
    hL0.mono fun ω h ↦ by rw [h, Real.exp_zero], hX⟩

/-- **The reciprocal of the state-price density is the numéraire of the market price of risk**:
`N = 1 / H` satisfies `dN = N ((ρ + ∑ⱼ (θʲ)²) dt + ∑ⱼ θʲ dBʲ)`, the equation of
`LogOptimalNumeraire.exists_numeraire`. The Brownian motions have continuous paths and the
filtration contains the null sets. -/
theorem IsStatePriceDensity.hasItoDifferential_inv (hH : IsStatePriceDensity hB T ρ θ H) :
    HasItoDifferential hB T (fun t ω ↦ (H t ω)⁻¹)
      (fun s ω ↦ (H s ω)⁻¹ * (ρ s ω + ∑ j, θ j s ω ^ 2)) fun j s ω ↦ (H s ω)⁻¹ * θ j s ω := by
  refine (hH.equation.inv hBc h0 (hH.pos.mono fun ω h t ht ↦ (h t ht).ne')).congr
    (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_
  · filter_upwards [hH.pos] with ω h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs := (h s hs.2).ne'
    have e : ∑ j, -θ j s ω * H s ω * (-θ j s ω * H s ω) = H s ω ^ 2 * ∑ j, θ j s ω ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    field_simp
  · filter_upwards [hH.pos] with ω h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs := (h s hs.2).ne'
    field_simp

variable {S a : J → ℝ≥0 → Ω → ℝ} {σ : J → J → ℝ≥0 → Ω → ℝ} {x : ℝ} {φ : Option J → ℝ≥0 → Ω → ℝ}
  (hβ : HasItoDifferential hB T β (fun s ω ↦ ρ s ω * β s ω) fun _ _ _ ↦ 0)
  (hS : ∀ i, HasItoDifferential hB T (S i) (fun s ω ↦ S i s ω * a i s ω)
    fun j s ω ↦ S i s ω * σ i j s ω)
  (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
  (hH : IsStatePriceDensity hB T ρ θ H)
include hβ hS hθ hH

/-- **The budget constraint.** Let the Brownian motions have continuous paths and let the filtration
contain the null sets. Let the bank account satisfy `dβ = ρβ dt`, the stocks
`dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, let `θ` solve `∑ⱼ σⁱʲ θʲ = aⁱ - ρ`, and let `H` be the state-price
density of `ρ` and `θ`. The terminal wealth `V_T` of a self-financing portfolio with nonnegative
wealth from `x` satisfies `E[H_T V_T] ≤ x`: the process `H V` is a supermartingale. -/
theorem IsNonnegativePortfolio.integral_mul_le
    (hφ : IsNonnegativePortfolio hB T (fun k : Option J ↦ k.elim β S) x φ) :
    Integrable (fun ω ↦ H T ω * ∑ k, φ k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω) μ ∧
      ∫ ω, H T ω * ∑ k, φ k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω ∂μ ≤ x := by
  have h1 : (fun ω ↦ (∑ k, φ k 0 ω * (k.elim β S : ℝ≥0 → Ω → ℝ) 0 ω) / (H 0 ω)⁻¹)
      =ᵐ[μ] fun _ ↦ x := by
    filter_upwards [hφ.initial, hH.initial] with ω h2 h3
    rw [h2, h3, inv_one, div_one]
  obtain ⟨Y, -, hY, -, he⟩ := exists_supermartingale_wealth_div (S := fun k : Option J ↦ k.elim β S)
    (a := fun k ↦ k.elim ρ a) (σ := fun k j ↦ k.elim (fun _ _ ↦ 0) fun i ↦ σ i j) hBc h0
    (hH.hasItoDifferential_inv hBc h0) (Option.forall.2 ⟨hβ.congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ mul_comm _ _)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ (mul_zero _).symm, hS⟩)
    (Option.forall.2 ⟨ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp, hθ⟩)
    hφ.toIsSelfFinancingPortfolio (hH.pos.mono fun ω h t ht ↦ inv_pos.2 (h t ht)) hφ.nonneg
    ((integrable_congr h1).2 (integrable_const x))
  have hT : Y T =ᵐ[μ] fun ω ↦ H T ω * ∑ k, φ k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω := by
    filter_upwards [he] with ω h
    rw [← h T, min_self, div_inv_eq_mul, mul_comm]
  have hY0 : Y 0 =ᵐ[μ] fun _ ↦ x := by
    filter_upwards [he, h1] with ω h2 h3
    rw [← h2 0, min_eq_left zero_le, h3]
  refine ⟨(hY.integrable T).congr hT, ?_⟩
  have h := hY.setIntegral_le (zero_le : 0 ≤ T) MeasurableSet.univ
  simpa [setIntegral_univ, integral_congr_ae hY0, integral_congr_ae hT] using h

end Market

/-! ### Replication and the optimal wealth -/

section Complete

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype J] [DecidableEq J] {B : J → ℝ≥0 → Ω → ℝ} {hBm : ∀ j t, Measurable (B j t)} {T : ℝ≥0}
  (hB : IsBrownianFamily B (jointNatFiltration hBm) μ)
  {ρ H β : ℝ≥0 → Ω → ℝ} {θ S a : J → ℝ≥0 → Ω → ℝ} {σ : J → J → ℝ≥0 → Ω → ℝ} {x : ℝ}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
  (hβ : HasItoDifferential hB.nullAugmentation T β (fun s ω ↦ ρ s ω * β s ω) fun _ _ _ ↦ 0)
  (hβp : IsStronglyPredictable (nullAugmentation (jointNatFiltration hBm) μ) β)
  (hβ0 : ∀ t ω, β t ω ≠ 0)
  (hS : ∀ i, HasItoDifferential hB.nullAugmentation T (S i) (fun s ω ↦ S i s ω * a i s ω)
    fun j s ω ↦ S i s ω * σ i j s ω)
  (hSp : ∀ i, IsStronglyPredictable (nullAugmentation (jointNatFiltration hBm) μ) (S i))
  (hS0 : ∀ i t ω, S i t ω ≠ 0)
  (hσp : ∀ i j, IsStronglyPredictable (nullAugmentation (jointNatFiltration hBm) μ) (σ i j))
  (hdet : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, (Matrix.of fun i j ↦ σ i j s ω).det ≠ 0)
  (hθp : ∀ j, IsStronglyPredictable (nullAugmentation (jointNatFiltration hBm) μ) (θ j))
  (hθ : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, σ i j s ω * θ j s ω = a i s ω - ρ s ω)
  (hH : IsStatePriceDensity hB.nullAugmentation T ρ θ H)
include hBc hβ hβp hβ0 hS hSp hS0 hσp hdet hθp hθ hH

/-- **Replication from the cost under the state-price density.** Let the bank account satisfy
`dβ = ρβ dt` and the stocks `dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, all without zeros, with a volatility
matrix that is invertible at almost every time and path. Let `θ` solve `∑ⱼ σⁱʲ θʲ = aⁱ - ρ`, and let
`H` be the state-price density of `ρ` and `θ`. Let the prices, `σ` and `θ` be predictable for the
filtration of the Brownian motions, which have continuous paths, with the null sets added. Every
claim `F ≥ 0` known at `T` with `H_T F` integrable is the terminal wealth of a self-financing
portfolio with nonnegative wealth from `E[H_T F]`. At every `t ≤ T` its wealth `V` satisfies
`H_t V_t = E[H_T F | ℱ_t]`. -/
theorem exists_isNonnegativePortfolio_of_integrable {F : Ω → ℝ} (hF0 : ∀ᵐ ω ∂μ, 0 ≤ F ω)
    (hFm : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ)
    (hF : Integrable (fun ω ↦ H T ω * F ω) μ) :
    ∃ φ, IsNonnegativePortfolio hB.nullAugmentation T (fun k : Option J ↦ k.elim β S)
        (∫ ω, H T ω * F ω ∂μ) φ ∧
      (∀ t ≤ T, (fun ω ↦ H t ω * ∑ k, φ k t ω * (k.elim β S : ℝ≥0 → Ω → ℝ) t ω)
        =ᵐ[μ] μ[fun ω ↦ H T ω * F ω | nullAugmentation (jointNatFiltration hBm) μ t]) ∧
      (fun ω ↦ ∑ k, φ k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω) =ᵐ[μ] F := by
  let ℱ := nullAugmentation (jointNatFiltration hBm) μ
  have h0 : nullsAlg mΩ μ ≤ ℱ 0 := le_sup_right
  have hrep (T) := (hasPredictableRepresentation_jointNatFiltration hB hBc T).nullAugmentation
  obtain ⟨Z, hZa, hZc, hZ⟩ := hH.equation.exists_version hBc h0
  have hGm : AEStronglyMeasurable[ℱ T] (fun ω ↦ H T ω * F ω) μ :=
    AEStronglyMeasurable.mul ⟨Z T, hZa T, (hZ.mono fun ω h ↦ (h T le_rfl).symm)⟩ hFm
  obtain ⟨N, hN, hNc, hNe⟩ := HasPredictableRepresentation.exists_continuous_martingale_forall
    hrep h0 hBc (martingale_condExp (fun ω ↦ H T ω * F ω) ℱ μ)
  obtain ⟨ψ, hψ, hNd⟩ := HasPredictableRepresentation.exists_hasItoDifferential hrep h0 hBc
    (Locally.of_prop ⟨hN, fun ω ↦ (hNc ω).isCadlag⟩)
  have hNT : N T =ᵐ[μ] fun ω ↦ H T ω * F ω :=
    (hNe T).trans (condExp_of_aestronglyMeasurable' (ℱ.le T) hGm hF)
  have hN0 : ∀ᵐ ω ∂μ, ∀ t ∈ Iic T, 0 ≤ N t ω := by
    refine ae_forall_mem_le_of_isRightContinuousOn (X := fun _ _ ↦ 0)
      (ae_of_all _ fun _ _ _ ↦ continuousWithinAt_const)
      (ae_of_all _ fun ω t _ ↦ (hNc ω).continuousWithinAt) fun t _ ↦ ?_
    have h1 : 0 ≤ᵐ[μ] fun ω ↦ H T ω * F ω := by
      filter_upwards [hH.pos, hF0] with ω h2 h3 using mul_nonneg (h2 T le_rfl).le h3
    filter_upwards [hNe t, condExp_nonneg (m := ℱ t) h1] with ω h2 h3
    rw [h2]
    exact h3
  have hNi : ∀ᵐ ω ∂μ, N 0 ω = ∫ ω, H T ω * F ω ∂μ := by
    obtain ⟨y, hy⟩ := exists_ae_eq_const_of_measurable_zero hB (hN.stronglyAdapted 0)
    have h1 := hN.setIntegral_eq (zero_le : 0 ≤ T) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae hNT, integral_congr_ae hy] at h1
    filter_upwards [hy] with ω h
    rw [h, ← h1]
    simp
  let V (t : ℝ≥0) (ω : Ω) : ℝ := N t ω * (Z t ω)⁻¹
  let e (j : J) (s : ℝ≥0) (ω : Ω) : ℝ := V s ω * θ j s ω + (Z s ω)⁻¹ * ψ j s ω
  have hZp : IsStronglyPredictable ℱ Z :=
    hZa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hZc ω).continuousWithinAt
  have hVp : IsStronglyPredictable ℱ V :=
    (hN.stronglyAdapted.isStronglyPredictable_of_leftContinuous fun ω _ ↦
      (hNc ω).continuousWithinAt).mul (StronglyMeasurable.inv₀ hZp)
  have hep (j : J) : IsStronglyPredictable ℱ (e j) :=
    (hVp.mul (hθp j)).add (StronglyMeasurable.mul (StronglyMeasurable.inv₀ hZp) (hψ j))
  have hVd : HasItoDifferential hB.nullAugmentation T V
      (fun s ω ↦ ρ s ω * V s ω + ∑ j, e j s ω * θ j s ω) e := by
    refine ((hNd T).mul hBc h0 (hH.hasItoDifferential_inv hBc h0)).congr
      (hZ.mono fun ω h t ht ↦ by simp only [V, h t ht]) ?_ fun j ↦ ?_
    · filter_upwards [hZ] with ω h
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [e, V, h s hs.2, mul_zero, add_zero, mul_add, add_mul, Finset.mul_sum,
        Finset.sum_add_distrib]
      rw [add_assoc]
      congr 1
      · ring
      · congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    · filter_upwards [hZ] with ω h
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [e, V, h s hs.2]
      ring
  obtain ⟨Δ', hΔm, hΔ⟩ :=
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exists_measurable_sum_mul_eq_iff (A := fun z : ℝ≥0 × Ω ↦ Matrix.of fun i j ↦ σ i j z.1 z.2)
      (b := fun j z ↦ e j z.1 z.2) (fun i j ↦ (hσp i j).measurable) fun j ↦ (hep j).measurable
  let amount (i : J) (s : ℝ≥0) (ω : Ω) : ℝ := Δ' i (s, ω)
  have hamount (i : J) : IsStronglyPredictable ℱ (amount i) := (hΔm i).stronglyMeasurable
  have hπ : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∀ j, ∑ i, amount i s ω * σ i j s ω = e j s ω :=
    hdet.mono fun ω h1 ↦ h1.mono fun s hs ↦ (hΔ (s, ω) hs fun i ↦ amount i s ω).2 fun _ ↦ rfl
  let Δ (i : J) (s : ℝ≥0) (ω : Ω) : ℝ := amount i s ω / S i s ω
  have hΔp (i : J) : IsStronglyPredictable ℱ (Δ i) := (hamount i).div (hSp i)
  have hΔS (i : J) (s : ℝ≥0) (ω : Ω) : Δ i s ω * S i s ω = amount i s ω :=
    div_mul_cancel₀ _ (hS0 i s ω)
  let φ : Option J → ℝ≥0 → Ω → ℝ :=
    fun k ↦ k.elim (fun t ω ↦ (V t ω - ∑ i, Δ i t ω * S i t ω) / β t ω) Δ
  have hval (t : ℝ≥0) (ω : Ω) : ∑ k, φ k t ω * (k.elim β S : ℝ≥0 → Ω → ℝ) t ω = V t ω := by
    simp only [Fintype.sum_option, φ, Option.elim_none, Option.elim_some,
      div_mul_cancel₀ _ (hβ0 t ω), sub_add_cancel]
  have hφ : IsSelfFinancingPortfolio hB.nullAugmentation T (fun k : Option J ↦ k.elim β S) φ := by
    refine (isSelfFinancingPortfolio_residual_iff hBc hβ hβ0 hS).2 ⟨⟨?_, hΔp⟩, hVd.congr
      (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_⟩
    · exact (StronglyMeasurable.sub hVp
        (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hΔp i).mul (hSp i))).div hβp
    · filter_upwards [hπ, ae_all_iff.2 hθ] with ω h1 h2
      filter_upwards [h1, ae_all_iff.2 h2] with s h3 h4
      have h5 : ∑ j, e j s ω * θ j s ω = ∑ i, amount i s ω * (a i s ω - ρ s ω) := by
        simp only [← h3, ← h4, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [h5, ← mul_assoc, hΔS, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    · filter_upwards [hπ] with ω h1
      filter_upwards [h1] with s h2
      simp only [← mul_assoc, hΔS, h2 j]
  refine ⟨φ, ⟨hφ, ?_, ?_⟩, fun t ht ↦ ?_, ?_⟩
  · filter_upwards [hNi, hZ, hH.initial] with ω h1 h2 h3
    rw [hval]
    simp only [V, h1, h2 0 zero_le, h3, inv_one, mul_one]
  · filter_upwards [hN0, hZ, hH.pos] with ω h1 h2 h3 t ht
    rw [hval]
    simp only [V, h2 t ht]
    exact mul_nonneg (h1 t ht) (inv_pos.2 (h3 t ht)).le
  · filter_upwards [hNe t, hZ, hH.pos] with ω h1 h2 h3
    rw [hval, ← h1]
    simp only [V, h2 t ht]
    have := (h3 t ht).ne'
    field_simp
  · filter_upwards [hNT, hZ, hH.pos] with ω h1 h2 h3
    rw [hval]
    simp only [V, h1, h2 T le_rfl]
    have := (h3 T le_rfl).ne'
    field_simp

/-- **The martingale method in a complete market.** The bank account `β` has the rate `ρ`. There are
as many stocks as Brownian motions, which have continuous paths, with
`dSⁱ = Sⁱ (aⁱ dt + ∑ⱼ σⁱʲ dBʲ)`, a volatility matrix that is invertible at almost every time and
path, and the market price of risk `θ`, which solves `∑ⱼ σⁱʲ θʲ = aⁱ - ρ`. Information is the
filtration of the Brownian motions with the null sets added; the bank account and the prices have no
zeros, and these, `σ` and `θ` are predictable. Let `H` be the state-price density and let `U` be an
Inada utility with inverse marginal utility `I`, such that `H_T I(yH_T)` and `U(I(yH_T))` are
integrable for every `y > 0`. For every capital `x > 0`:

* exactly one `y > 0` satisfies `E[H_T I(yH_T)] = x`;
* some self-financing portfolio from `x` with nonnegative wealth has the terminal wealth `I(yH_T)`,
  and its expected utility is `E[U(I(yH_T))]`;
* no self-financing portfolio from `x` with nonnegative wealth has a larger expected utility. -/
theorem exists_optimal_terminal_wealth {U : ℝ → ℝ} (hU : IsInadaUtility U)
    (hI : ∀ y, 0 < y → Integrable (fun ω ↦ H T ω * inverseMarginal U (y * H T ω)) μ)
    (hUI : ∀ y, 0 < y → Integrable (fun ω ↦ U (inverseMarginal U (y * H T ω))) μ)
    (hx : 0 < x) :
    ∃ y, 0 < y ∧ ∫ ω, H T ω * inverseMarginal U (y * H T ω) ∂μ = x ∧
      (∀ z, 0 < z → ∫ ω, H T ω * inverseMarginal U (z * H T ω) ∂μ = x → z = y) ∧
      ∃ φ, IsNonnegativePortfolio hB.nullAugmentation T (fun k : Option J ↦ k.elim β S) x φ ∧
        (fun ω ↦ ∑ k, φ k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω)
          =ᵐ[μ] (fun ω ↦ inverseMarginal U (y * H T ω)) ∧
        erealIntegral μ (fun ω ↦
            extendedUtility U (∑ k, φ k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω))
          = ((∫ ω, U (inverseMarginal U (y * H T ω)) ∂μ : ℝ) : EReal) ∧
        ∀ φ', IsNonnegativePortfolio hB.nullAugmentation T (fun k : Option J ↦ k.elim β S) x φ' →
          erealIntegral μ (fun ω ↦
              extendedUtility U (∑ k, φ' k T ω * (k.elim β S : ℝ≥0 → Ω → ℝ) T ω))
            ≤ ((∫ ω, U (inverseMarginal U (y * H T ω)) ∂μ : ℝ) : EReal) := by
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation (jointNatFiltration hBm) μ 0 := le_sup_right
  have hHT : ∀ᵐ ω ∂μ, 0 < H T ω := hH.pos.mono fun ω h ↦ h T le_rfl
  obtain ⟨Z, hZa, -, hZ⟩ := hH.equation.exists_version hBc h0
  have hZT : H T =ᵐ[μ] Z T := hZ.mono fun ω h ↦ (h T le_rfl).symm
  obtain ⟨y, ⟨hy, hyx⟩, huniq⟩ := existsUnique_integral_mul_inverseMarginal_eq hU
    hHT hI hx
  have hIpos : ∀ᵐ ω ∂μ, 0 < inverseMarginal U (y * H T ω) :=
    hHT.mono fun ω h ↦ hU.inverseMarginal_pos (mul_pos hy h)
  have hle := (nullAugmentation (jointNatFiltration hBm) μ).le T
  have hYm := (hZa T).measurable.const_mul y
  have hY : ∀ᵐ ω ∂μ.trim hle, 0 < y * Z T ω := by
    refine ae_iff.2 ((trim_measurableSet_eq hle
      (measurableSet_lt measurable_const hYm).compl).trans (ae_iff.1 ?_))
    filter_upwards [hHT, hZT] with ω h1 h2 using mul_pos hy (h2 ▸ h1)
  obtain ⟨g, hg, hgY⟩ := hU.aemeasurable_inverseMarginal hYm.aemeasurable hY
  have hFm : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T]
      (fun ω ↦ inverseMarginal U (y * H T ω)) μ :=
    ⟨g, hg.stronglyMeasurable, (hZT.fun_comp fun h ↦ inverseMarginal U (y * h)).trans
      (ae_eq_of_ae_eq_trim hgY)⟩
  obtain ⟨φ, hφ, -, hφT⟩ := exists_isNonnegativePortfolio_of_integrable hB hBc hβ hβp hβ0 hS hSp
    hS0 hσp hdet hθp hθ hH (hIpos.mono fun _ h ↦ h.le) hFm (hI y hy)
  refine ⟨y, hy, hyx, fun z hz h ↦ huniq z ⟨hz, h⟩, φ, hyx ▸ hφ, hφT, ?_, fun φ' hφ' ↦ ?_⟩
  · rw [← erealIntegral_coe (hUI y hy)]
    refine erealIntegral_congr ?_
    filter_upwards [hφT, hIpos] with ω h1 h2
    rw [h1, extendedUtility_of_pos U h2]
  · obtain ⟨h1, h2⟩ := hφ'.integral_mul_le hBc h0 hβ hS hθ hH
    exact erealIntegral_extendedUtility_le hU hy hHT (hI y hy) (hUI y hy)
      (hφ'.nonneg.mono fun ω h ↦ h T le_rfl) h1 (h2.trans_eq hyx.symm)

end Complete

end MathFinLib.MartingaleMethod
