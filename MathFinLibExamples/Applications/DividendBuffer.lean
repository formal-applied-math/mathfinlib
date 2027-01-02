/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Provenance

/-!
# How much capital should a company keep before it pays a dividend?

A company has 100 million of capital. It earns 2 million a year on average, with a standard
deviation of 20 million, and its owners discount at 4%. It cannot raise new capital and is closed
when its capital is used up. Capital kept in the company earns nothing, but it puts off the end.
How much should be paid out today, and what is the company worth to its owners?

**The answer.** Keep `100 · (log 4)/3`, about 46.2 million, and pay out the rest, about 53.8
million, today. From then on pay exactly what keeps the capital at or below 46.2 million. The
company is then worth `100 · (3/2 - (log 4)/3)`, about 103.8 million. No policy is worth more,
even if it uses the whole past of the Brownian motion (`policy_optimal`, `payment_today`).

The amount to keep does not depend on the capital the company has today. With 46.2 million of
capital the company is worth 50 million, as much as its average earnings paid for ever, `2/0.04`.

The unit in the code is 100 million. The quadratic `σ²r²/2 + μr = α` then has the roots `1` and
`-2`. The model has no taxes on dividends, no cost of ruin to others, and no supervisor who asks
for more capital.

## References

* [K. Lindensjö and F. Lindskog, *Optimal dividends and capital injection under dividend
  restrictions*][LindensjoLindskog2020], Theorem 3.1

## Tags

optimal dividends, capital buffer, de Finetti's problem, ruin, JEL G22, MSC 91G05
-/

@[expose] public section

namespace MathFinLib.Examples.DividendBuffer

open MeasureTheory ProbabilityTheory Set BlackScholes.AmericanPut.Stopping

/-- The figures and what they leave out. -/
def sheet : Provenance String where
  sources := ["illustrative figures, not calibrated to a company"]
  unmodelled := ["new capital", "taxes on dividends", "capital requirements",
    "interest on the capital"]

/-- The company, in units of 100 million. -/
noncomputable def company : BrownianDividendModel where
  drift := 1 / 50
  vol := 1 / 5
  discount := 1 / 25
  drift_pos := by norm_num
  vol_pos := by norm_num
  discount_pos := by norm_num

theorem roots_company : company.posRoot = 1 ∧ company.negRoot = -2 := by
  have h : √((2 * (1 / 50) / (1 / 5) ^ 2 : ℝ) ^ 2 + 4 * (2 * (1 / 25) / (1 / 5) ^ 2)) = 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [BrownianDividendModel.posRoot, positiveRoot, company, h]; norm_num
  · rw [BrownianDividendModel.negRoot, negativeRoot, company, h]; norm_num

/-- The capital to keep. -/
theorem barrier_company : company.barrier = Real.log 4 / 3 := by
  rw [BrownianDividendModel.barrier, roots_company.1, roots_company.2]
  norm_num

/-- The capital to keep is between 46.2 and 46.3 million. -/
theorem barrier_mem_Ioo : company.barrier ∈ Ioo 0.462 0.463 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [barrier_company, h]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The barrier strategy of the company: keep `barrier_company`, pay out the rest. -/
noncomputable def policy : company.Strategy brownianFiltration brownian 1 :=
  company.barrierStrategy zero_le_one brownian_filtered.stronglyAdapted continuous_brownian

/-- **The best policy and its value.** Policies may use the whole past of the Brownian motion. -/
theorem policy_optimal : policy.value gaussianLimit = ENNReal.ofReal (3 / 2 - Real.log 4 / 3) ∧
    ∀ L : company.Strategy brownianFiltration brownian 1,
      L.value gaussianLimit ≤ policy.value gaussianLimit := by
  have hv : company.barrierValue 1 = 3 / 2 - Real.log 4 / 3 := by
    rw [BrownianDividendModel.barrierValue,
      ite_eq_right (not_le.2 (barrier_mem_Ioo.2.trans (by norm_num))), barrier_company, company]
    ring
  rw [← hv]
  exact BrownianDividendModel.barrierStrategy_optimal zero_le_one continuous_brownian
    brownian_filtered

/-- **What the best policy pays today**: the capital above the barrier, at least 53.7 million. The
path starts at `0`, as almost every path does. -/
theorem payment_today {ω : NNReal → ℝ} (h0 : brownian 0 ω = 0) :
    policy.pay ω 0 = 1 - Real.log 4 / 3 ∧ 0.537 < 1 - Real.log 4 / 3 := by
  have h := barrier_mem_Ioo.2
  rw [← NNReal.coe_zero, policy, BrownianDividendModel.barrierStrategy_pay,
    stoppedProcess_eq_of_le (zero_le : (0 : WithTop NNReal) ≤ _),
    BrownianDividendModel.excess_zero (continuous_brownian ω) h0, max_eq_left (by linarith),
    barrier_company]
  rw [barrier_company] at h
  exact ⟨rfl, by linarith⟩

end MathFinLib.Examples.DividendBuffer
