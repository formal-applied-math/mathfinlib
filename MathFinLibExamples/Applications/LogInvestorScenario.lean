/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# The best expected log utility in a Black–Scholes market

An investor with the capital `x` and the utility `log` trades one stock and a bank account up to
time `T`, in any way that keeps the wealth nonnegative. How well can the investor do? With the
market price of risk `θ = (m - r) / σ` the best expected utility is `log x + (r + θ² / 2) T`, and a
self-financing portfolio attains it.

This is the martingale method (`MartingaleMethod.exists_optimal_terminal_wealth`) in a case
where everything is explicit. The state-price density is `H_T = exp(-(r + θ² / 2) T - θ W_T)`, the
inverse marginal utility of `log` is `1 / y`, so the budget equation reads `1 / y = x` and the
optimal terminal wealth is `x / H_T`.

`MertonPortfolio.isGreatest_integral_log` has the same value, attained by the constant fraction
`θ / σ`, among the strategies whose terminal wealth is positive with an integrable logarithm. Here
the competitors are all holdings with nonnegative wealth, those with the expected utility `-∞`
included.

**Inputs.** Constant coefficients with `σ ≠ 0`, a stock price `S₀ ≠ 0`, the capital `x > 0`, and a
Brownian motion with continuous paths whose filtration, with the null sets added, is the information
of the investor. **Limits.** Trading is continuous and free of cost, and only terminal wealth has
utility.

## Main results

* `MathFinLib.Examples.LogInvestorScenario.isGreatest_expected_log_wealth`

## References

* [I. Karatzas, J. P. Lehoczky and S. E. Shreve, *Optimal portfolio and consumption decisions for a
  "small investor" on a finite horizon*][KaratzasLehoczkyShreve1987]

## Tags

expected utility, logarithmic utility, martingale method, Black–Scholes model, MSC 91G10, JEL G11
-/

@[expose] public section

open MathFinLib MathFinLib.ContinuousMarket MathFinLib.Contracts.BlackScholes
open MathFinLib.FilteredIto MathFinLib.MartingaleMethod
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathFinLib.Examples.LogInvestorScenario

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {r m σ S₀ x : ℝ}

/-- **The best expected log utility is `log x + (r + θ² / 2) T`** with `θ = (m - r) / σ`, among the
self-financing portfolios in the bank account and the stock with nonnegative wealth from the capital
`x`, and it is attained. A portfolio whose terminal wealth is zero with positive probability has the
expected utility `-∞`. Here `σ ≠ 0`, `S₀ ≠ 0` and `x > 0`, the Brownian motion has continuous paths,
and information is its filtration with the null sets added. -/
theorem isGreatest_expected_log_wealth (hW : IsFilteredPreBrownian W ℱ μ)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hσ : σ ≠ 0) (hS₀ : S₀ ≠ 0)
    (hx : 0 < x) (T : ℝ≥0) :
    let S : Option Unit → ℝ≥0 → Ω → ℝ :=
      fun k ↦ k.elim (fun t _ ↦ Real.exp (r * t)) (pathAssets S₀ m σ W)
    IsGreatest {u : EReal | ∃ φ, IsNonnegativePortfolio
        ((IsBrownianFamily.singleton hW).jointNatFiltration fun _ ↦ hWm).nullAugmentation T S x φ ∧
        u = erealIntegral μ fun ω ↦ extendedUtility Real.log (∑ k, φ k T ω * S k T ω)}
      ((Real.log x + (r + ((m - r) / σ) ^ 2 / 2) * T : ℝ) : EReal) := by
  intro S
  set θ : ℝ := (m - r) / σ with hθ
  have hB := (IsBrownianFamily.singleton hW).jointNatFiltration fun _ ↦ hWm
  have hBc (_ : Unit) := hWc
  have hS (s₀ b c : ℝ) : HasItoDifferential hB.nullAugmentation T (pathAssets s₀ b c W ())
      (fun s ω ↦ b * pathAssets s₀ b c W () s ω) fun _ s ω ↦ c * pathAssets s₀ b c W () s ω :=
    (hasItoDifferential_pathAssets (hB.filtered ()) hWc T s₀ b c).nullAugmentation hBc
  have hc (c : ℝ) : IsStronglyPredictable
      (ItoLocalMartingale.nullAugmentation (jointNatFiltration fun _ : Unit ↦ hWm) μ)
      fun _ _ ↦ c := stronglyMeasurable_const
  let H := pathAssets 1 (-r) (-θ) W ()
  have hH : IsStatePriceDensity hB.nullAugmentation T (fun _ _ ↦ r) (fun _ _ _ ↦ θ) H := by
    refine ⟨ae_of_all _ fun ω t _ ↦ by simp only [H, pathAssets]; positivity, ?_, hS 1 (-r) (-θ)⟩
    filter_upwards [hB.ae_zero_eq_zero] with ω hω
    simp [H, pathAssets, hω ()]
  have hHT (ω : Ω) : 0 < H T ω := by simp only [H, pathAssets]; positivity
  have hI (y : ℝ) (hy : 0 < y) (ω : Ω) : inverseMarginal Real.log (y * H T ω) = (y * H T ω)⁻¹ :=
    inverseMarginal_log (mul_pos hy (hHT ω))
  have hcost (y : ℝ) (hy : 0 < y) :
      (fun ω ↦ H T ω * inverseMarginal Real.log (y * H T ω)) = fun _ ↦ y⁻¹ := by
    funext ω
    have := (hHT ω).ne'
    rw [hI y hy]
    field_simp
  have hlog (y : ℝ) (hy : 0 < y) : (fun ω ↦ Real.log (inverseMarginal Real.log (y * H T ω)))
      = fun ω ↦ -Real.log y + (r + θ ^ 2 / 2) * T + θ * W T ω := by
    funext ω
    rw [hI y hy, Real.log_inv, Real.log_mul hy.ne' (hHT ω).ne']
    simp only [H, pathAssets, one_mul, Real.log_exp]
    ring
  have hWi := (hW.integrable_eval T).const_mul θ
  obtain ⟨y, hy, hyx, -, φ, hφ, -, hφu, hmax⟩ := exists_optimal_terminal_wealth hB hBc
    (β := fun t _ ↦ Real.exp (r * t)) (S := pathAssets S₀ m σ W) (a := fun _ _ _ ↦ m)
    (σ := fun _ _ _ _ ↦ σ)
    ((HasItoDifferential.exp_mul hB hBc T r).nullAugmentation hBc)
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun _ ↦ stronglyMeasurable_const)
      fun _ _ ↦ (by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (r * t)).continuousWithinAt)
    (fun _ _ ↦ (Real.exp_pos _).ne') (fun _ ↦ by simpa only [mul_comm] using hS S₀ m σ)
    (fun _ ↦ (isStronglyPredictable_pathAssets (hB.filtered ()).stronglyAdapted hWc S₀ m σ).mono
      (predictable_le fun _ ↦ le_sup_left))
    (fun _ _ _ ↦ mul_ne_zero hS₀ (Real.exp_pos _).ne') (fun _ _ ↦ hc σ)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simpa using hσ) (fun _ ↦ hc θ)
    (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp [hθ, mul_div_cancel₀ _ hσ]) hH
    isInadaUtility_log (fun y hy ↦ by rw [hcost y hy]; exact integrable_const _)
    (fun y hy ↦ by rw [hlog y hy]; exact (integrable_const _).add hWi) hx
  have hv : ∫ ω, Real.log (inverseMarginal Real.log (y * H T ω)) ∂μ
      = Real.log x + (r + θ ^ 2 / 2) * T := by
    rw [hcost y hy, integral_const, probReal_univ, one_smul] at hyx
    rw [hlog y hy, integral_add (integrable_const _) hWi, integral_const_mul, hW.integral_eval,
      integral_const, probReal_univ, one_smul, ← hyx, Real.log_inv]
    ring
  rw [hv] at hφu hmax
  refine ⟨⟨φ, hφ, hφu.symm⟩, ?_⟩
  rintro u ⟨φ', hφ', rfl⟩
  exact hmax φ' hφ'

end MathFinLib.Examples.LogInvestorScenario
