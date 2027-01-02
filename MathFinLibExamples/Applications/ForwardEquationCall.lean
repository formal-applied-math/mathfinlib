/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# What is a call worth if only the forward equation of the log-price is known?

A calibration desk has no process, only the laws `ρ_t` of the log-price under the pricing measure.
They start at the spot `log S₀` and solve the weak forward equation with constant drift
`r - σ²/2` and variance `σ²`. What is the discounted mean of a call payoff?

The equation has one solution from that start, `ρ_t = N(log S₀ + (r - σ²/2)t, σ²t)`, so the answer
is the Black–Scholes value (`discounted_call_eq`), whatever model produced the laws. Such a flow
exists for every spot (`exists_logPrice_flow`).

**Assumed.** `S₀, K, σ, T > 0`, a constant rate, no dividends, and that the laws given are those
under the pricing measure. Calls of maturity `T` see only `ρ_T`; nothing is said about
path-dependent claims, for which the laws at single times are not enough.

## Main results

* `discounted_call_eq`: the discounted mean of the call payoff under `ρ_T`.
* `exists_logPrice_flow`: a flow from the spot exists.

The library supplies `IsWeakForwardFlow.eq_conv_gaussianReal`, its converse
`isWeakForwardFlow_conv_gaussianReal`, `bsLogReturn_hasLaw` and
`integral_bsCall_payoff_eq_bsCallFormula`.

## References

* [Black and Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]

## Tags

Fokker–Planck equation, Black–Scholes formula, marginal laws, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.ForwardEquationCall

open MeasureTheory ProbabilityTheory

variable {S₀ K r σ T : ℝ}

/-- **The forward equation prices the call.** If the laws `ρ_t` of the log-price start at `log S₀`
and solve the forward equation with drift `r - σ²/2` and variance `σ²` on `[0, T]`, then the
discounted mean of `(e^y - K)⁺` under `ρ_T` is the Black–Scholes value
`S₀ Φ(d₁) - K e^{-rT} Φ(d₂)`. -/
theorem discounted_call_eq (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    {ρ : ℝ → Measure ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ r - σ ^ 2 / 2) (fun _ _ ↦ σ ^ 2) T ρ)
    (h0 : ρ 0 = Measure.dirac (Real.log S₀)) :
    ∫ y, Real.exp (-r * T) * max (Real.exp y - K) 0 ∂(ρ T)
      = bsCallFormula K r σ S₀ T := by
  have hyp : BSCallHyp (gaussianReal 0 1) S₀ K r σ T id := ⟨⟨hS, hσ, hT, HasLaw.id⟩, hK⟩
  rw [hρ.eq_conv_gaussianReal (sq_nonneg σ) T ⟨hT, le_rfl⟩, h0, Measure.dirac_conv,
    ← (bsLogReturn_hasLaw hyp).map_eq, integral_map (by fun_prop) (by fun_prop),
    integral_map (by unfold bsLogReturn; fun_prop) (by fun_prop),
    ← integral_bsCall_payoff_eq_bsCallFormula hyp]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [bsTerminal, bsLogReturn, id, Real.exp_add, Real.exp_log hS]

/-- **The laws assumed above exist**: for every spot there is a flow that starts at `log S₀` and
solves the forward equation of the log-price. -/
theorem exists_logPrice_flow (S₀ r σ T : ℝ) :
    ∃ ρ : ℝ → Measure ℝ, ρ 0 = Measure.dirac (Real.log S₀) ∧
      IsWeakForwardFlow (fun _ _ ↦ r - σ ^ 2 / 2) (fun _ _ ↦ σ ^ 2) T ρ := by
  obtain ⟨h, h0⟩ := isWeakForwardFlow_conv_gaussianReal (μ := Measure.dirac (Real.log S₀))
    (integrable_dirac (by simp)) (r - σ ^ 2 / 2) (sq_nonneg σ) T
  exact ⟨_, h0, h⟩

end MathFinLib.Examples.ForwardEquationCall
