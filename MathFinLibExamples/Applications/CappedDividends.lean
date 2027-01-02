/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib

/-!
# How fast should a firm with a capped dividend pay out?

A firm earns `m` a year with the volatility `σ`, and is closed when its surplus is used up. The
owners discount at the rate `δ > 0` and may take out dividends at any rate between `0` and `K`, for
example because a covenant or a supervisor caps the rate. A dividend now is worth more than a
dividend later, but it brings the end closer. How should they decide?

**The answer when the business is risky.** If

`2 m K ≤ δ σ²`,

the owners should always take the full rate `K`, however small the surplus is
(`isGreatest_dividends`). The condition holds for every business without a profit on average. No
policy that uses the past is better, and every other policy is worse, unless it differs from the
full rate before the closure only on a null set of times and paths (`dividend_ae_eq_full`). Their
claim is worth `(K / δ) (1 - exp (-β x))` at the surplus `x`, where `β > 0` solves
`σ² β² / 2 = (m - K) β + δ`. This is the value of the dividend for ever, `K / δ`, less what is
expected to be lost by the end of the firm.

**Every constant rate** `a` has the value `(a / δ) (1 - exp (-β x))`, where `β > 0` solves
`σ² β² / 2 = (m - a) β + δ` (`expectedReward_const`). This needs no condition on `m` and `K`. If
`m ≥ 0`, no policy is worth more than `x + m / δ`, the surplus and the earnings for ever, whatever
the cap is (`expectedReward_le_add`).

**When the full rate is wrong** (`five_better_than_eleven`). A firm earns 4 a year with the
volatility 10 and may pay out 11 a year; the discount rate is 7.5%. Here `2 m K = 88` is larger than
`δ σ² = 7.5`. From every surplus up to 25 the constant rate 5 is worth more than the full rate 11:
the full rate closes the firm too early.

**A promise never to cut the dividend can be free** (`isGreatest_promise`). A firm earns 1 a year
with the volatility 10 and may pay out at most 1 a year; the discount rate is 8%. The owners pay at
least 0.5 a year and promise that the rate will never fall. The condition reads `2 ≤ 8`, so the best
policy is the full rate at once. This rate keeps the promise, and the claim is worth
`12.5 (1 - exp (-0.04 x))` with the promise and without it.

**Example** (`isGreatest_example`). With earnings of 1 a year, a volatility of 10, a cap of 2 a year
and a discount rate of 7.5% the condition reads `4 ≤ 7.5`. The firm pays out twice its earnings, and
the claim is worth `(80/3) (1 - exp (-0.03 x))`.

**The proof.** The problem has an infinite horizon and ends at a random time, the first time without
a surplus. The value solves the stationary Hamilton-Jacobi-Bellman equation, and what a rate `a`
falls short of the maximum is `(K - a) (1 - (K β / δ) exp (-β y))` at the surplus `y`
(`sub_hamiltonian_value`). This is nonnegative for all `y > 0` exactly if `K β ≤ δ`, which is the
condition above (`mul_decayRate_le_iff`).

## What the library supplies

* `CappedDividends`: the problem of the firm, the value of every constant rate, the best policy
  under the condition, and the same with a rate that may never fall.
* `StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_bounded`: verification
  for a discounted problem on an infinite horizon with a bounded value function.
* `StochasticControl.ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq`: an optimal control
  attains the maximum in the equation at almost all times.
* `StochasticControl.ControlProblem.IsPerpetualControl.expectedReward_discount_eq`: the value of a
  given control, optimal or not.
* `StochasticControl.ControlProblem.IsStationarySupersolution.expectedReward_le_of_nonneg`: an upper
  bound by a nonnegative function, which may be unbounded.

## What it does not supply

The best policy in the case `2 m K > δ σ²`. If the rate may fall, it is known to pay nothing while
the surplus is below a threshold and the full rate above it. If the rate may never fall and
`0 < K ≤ m`, the best rate is a nondecreasing function of the running maximum of the surplus (Guan
and Xu, Theorem 3.5). Neither is shown here. The dividends have a rate, so a payment of a lump sum
is not a policy here, and the owners cannot put money in. The mean and the volatility of the
earnings are constant.

The numbers are illustrative.

## References

* [S. Asmussen and M. Taksar, *Controlled diffusion models for optimal dividend
  pay-out*][AsmussenTaksar1997], for the subject; the paper was not read.
* [C. Guan and Z. Q. Xu, *Optimal ratcheting of dividend payout under Brownian motion
  surplus*][GuanXu2023], for the promise never to cut the dividend

## Tags

dividend policy, ruin, surplus, stochastic control, Hamilton-Jacobi-Bellman equation, infinite
horizon, JEL G32, MSC 93E20, MSC 91G50
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.CappedDividends

open MathFinLib MathFinLib.CappedDividends MathFinLib.StochasticControl MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {m σ K δ x : ℝ}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **A bound for every cap.** If the earnings `m` are not negative, no dividend policy is worth
more than the surplus and the earnings for ever, `x + m / δ`. This function of the surplus is
unbounded, but it is nonnegative, and that is enough for the theorem. -/
theorem expectedReward_le_add (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hδ : 0 < δ) (hm : 0 ≤ m) (hx : 0 < x)
    {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    (ha : (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) a X) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X ≤ ((x + m / δ : ℝ) : EReal) := by
  have hl (y : Unit → ℝ) (i : Unit) :
      HasLineDerivAt ℝ (fun y : Unit → ℝ ↦ y () + m / δ) 1 y (Pi.single i 1) := by
    simpa [HasLineDerivAt] using ((hasDerivAt_id (0 : ℝ)).const_add (y ())).add_const (m / δ)
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_hasLineDerivAt (g := fun y : Unit → ℝ ↦ y () + m / δ)
    (g' := fun _ _ ↦ 1) (g'' := fun _ _ _ ↦ 0) (dividendProblem m σ K).isOpen_domain
    (fun i y _ ↦ hl y i) (fun _ ↦ continuousOn_const)
    (fun _ i y _ ↦ by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    fun _ _ ↦ continuousOn_const
  have h4 (y) (hy : y ∈ (dividendProblem m σ K).domain) : pd (fun y ↦ y () + m / δ) () y = 1 :=
    h2 () y hy
  have h5 (y) (hy : y ∈ (dividendProblem m σ K).domain) : pd2 (fun y ↦ y () + m / δ) () () y = 0 :=
    h3 () () y hy
  have hv : (dividendProblem m σ K).IsStationarySupersolution δ fun y ↦ y () + m / δ :=
    { contDiffOn := h1
      continuousOn := by fun_prop
      hamiltonian_le := fun t y hy a ↦ by
        simp only [ControlProblem.hamiltonian, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton, h4 y hy, h5 y hy]
        have h6 : 0 < δ * y () := mul_pos hδ hy
        have h7 : δ * (m / δ) = m := mul_div_cancel₀ m hδ.ne'
        simp only [dividendProblem]
        linarith
      payoff_le := fun _ y hy _ ↦ add_nonneg hy (by positivity) }
  exact hv.expectedReward_le_of_nonneg ha (fun _ ↦ hBc) hx fun y hy ↦ add_nonneg hy (by positivity)

/-- **The full rate is not always the best.** With earnings of 4 a year, the volatility 10,
dividends of at most 11 a year and the discount rate 7.5%, the constant rate 5 is worth more than
the full rate 11 from every surplus up to 25. -/
theorem five_better_than_eleven (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x) (hx' : x ≤ 25) :
    ((dividendProblem 4 10 11).discount 0.075).expectedReward μ 0
        (fun _ _ ↦ ⟨11, by norm_num⟩) (rateSurplus 4 10 11 x B)
      < ((dividendProblem 4 10 11).discount 0.075).expectedReward μ 0
        (fun _ _ ↦ ⟨5, by norm_num⟩) (rateSurplus 4 10 5 x B) := by
  have h1 : decayRate 4 10 11 0.075 = 0.01 :=
    (eq_decayRate 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have h2 : decayRate 4 10 5 0.075 = 0.03 :=
    (eq_decayRate 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have h3 := expectedReward_const (m := 4) (σ := 10) (K := 11) (δ := 0.075) hB hBc (by norm_num)
    (by norm_num) ⟨11, by norm_num⟩ hx
  have h4 := expectedReward_const (m := 4) (σ := 10) (K := 11) (δ := 0.075) hB hBc (by norm_num)
    (by norm_num) ⟨5, by norm_num⟩ hx
  simp only [h1, h2] at h3 h4
  rw [h3, h4, EReal.coe_lt_coe_iff, show -(0.03 * x) = (3 : ℕ) * -(0.01 * x) by push_cast; ring,
    Real.exp_nat_mul]
  have h5 : 0.75 ≤ Real.exp (-(0.01 * x)) := by linarith [Real.add_one_le_exp (-(0.01 * x))]
  have h6 : Real.exp (-(0.01 * x)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  generalize Real.exp (-(0.01 * x)) = q at h5 h6
  -- `5 (1 - q³) - 11 (1 - q) = (1 - q) (5 q² + 5 q - 6)`
  have h7 : 0 < (1 - q) * (5 * q ^ 2 + 5 * q - 6) := mul_pos (by linarith) (by nlinarith)
  have h8 : 5 / 0.075 * (1 - q ^ 3) - 11 / 0.075 * (1 - q)
      = (1 - q) * (5 * q ^ 2 + 5 * q - 6) / 0.075 := by ring
  linarith [div_pos h7 (by norm_num : (0 : ℝ) < 0.075)]

/-- **The example**: earnings of 1 a year with the volatility 10, dividends of at most 2 a year, and
the discount rate 7.5%. The firm pays out twice its earnings, and from every surplus `x > 0` the
owners' claim is worth `(80/3) (1 - exp (-0.03 x))`. -/
theorem isGreatest_example (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x) :
    IsGreatest {r | ∃ a X, (dividendProblem 1 10 2).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ r = ((dividendProblem 1 10 2).discount 0.075).expectedReward μ 0 a X}
      ((80 / 3 * (1 - Real.exp (-(0.03 * x))) : ℝ) : EReal) := by
  have h1 : decayRate 1 10 2 0.075 = 0.03 :=
    (eq_decayRate 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have h2 := isGreatest_dividends (m := 1) (σ := 10) (K := 2) (δ := 0.075) hB hBc (by norm_num)
    (by norm_num) (by norm_num) hx (by norm_num)
  rwa [h1, show (2 : ℝ) / 0.075 = 80 / 3 by norm_num] at h2

/-- **A promise never to cut the dividend can be free.** Earnings of 1 a year with the volatility
10, dividends of at most 1 a year, and the discount rate 8%. Whether or not the owners promise to
pay at least 0.5 a year and never to cut the rate, the best policy is worth
`12.5 (1 - exp (-0.04 x))` from every surplus `x > 0`. -/
theorem isGreatest_promise (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x) :
    IsGreatest {r | ∃ a X, (dividendProblem 1 10 1).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ (∀ t ω, 0.5 ≤ (a t ω : ℝ)) ∧ (∀ᵐ ω ∂μ, Monotone fun t ↦ a t ω) ∧
        r = ((dividendProblem 1 10 1).discount 0.08).expectedReward μ 0 a X}
      ((12.5 * (1 - Real.exp (-(0.04 * x))) : ℝ) : EReal) ∧
    IsGreatest {r | ∃ a X, (dividendProblem 1 10 1).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ r = ((dividendProblem 1 10 1).discount 0.08).expectedReward μ 0 a X}
      ((12.5 * (1 - Real.exp (-(0.04 * x))) : ℝ) : EReal) := by
  have h1 := isGreatest_dividends_of_monotone (m := 1) (σ := 10) (K := 1) (δ := 0.08) (c := 0.5)
    (γ := 0.04) hB hBc (by norm_num) (by norm_num) one_pos hx (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := isGreatest_dividends (m := 1) (σ := 10) (K := 1) (δ := 0.08) hB hBc (by norm_num)
    (by norm_num) one_pos hx (by norm_num)
  rw [← eq_decayRate 1 1 (γ := 0.04) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h2
  rw [show (1 : ℝ) / 0.08 = 12.5 by norm_num] at h1 h2
  exact ⟨h1.2, h2⟩

end MathFinLib.Examples.CappedDividends
