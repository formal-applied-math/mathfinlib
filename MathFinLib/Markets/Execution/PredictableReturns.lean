/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.DCF.DiscountedGains
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Dependence.IndependentPairs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.Order.Chebyshev

/-!
# Trading on predictable returns with quadratic costs

An investor in several assets earns excess returns `r (t+1) = B f t + u (t+1)`, where the factors
`f` revert to zero, `f (t+1) - f t = -Φ f t + ε (t+1)`. Each date `t ≥ 0` she chooses a position
`x t` from what she knows, and pays `(λ/2) Δx' Σ Δx` for the trade `Δx = x t - x (t-1)`. She
maximises

  `E ∑ₜ [(1-ρ)^(t+1) (x t · r (t+1) - (γ/2) (x t)' Σ (x t)) - (1-ρ)^t (λ/2) Δx' Σ Δx]`

over adapted positions with `E ∑ₜ (1-ρ)^t |x t|² < ∞`. Gârleanu and Pedersen's optimal policy trades
the same fraction `a/λ` of the way to an aim portfolio at every date, and the aim portfolio
`(γΣ)⁻¹ B (I + (a/γ)Φ)⁻¹ f t` scales the factors down by their mean reversion `Φ`. Here it is proved
that this policy is admissible and optimal, and that every optimum equals it almost surely at every
date. The assumptions are `0 < ρ < 1`, `γ, λ > 0`, `(I - Φ)ⁿ → 0`, a positive definite constant
covariance `Σ` of the noise `u`, and square-integrable shocks with conditional mean zero, where the
factor shocks `ε` are observed and have bounded second moments.

The proof uses no value function. At the policy the marginal value of the position is a combination
of the shocks of the next date, which no adapted deviation can predict. So the objective falls short
of its value at the policy by two sums of squares of the deviation
(`IsShocks.objective_sub_objective`), and they vanish only when the deviation does.

The paper does not state the square-summability condition on the positions. Here it is part of
admissibility: it makes the objective an integrable sum. The condition `(I - Φ)ⁿ → 0` excludes a
factor that never reverts, such as the constant factor that the paper allows for a mean return.

## Main definitions

* `PredictableReturns`: the matrices, scalars and initial values of the problem.
* `PredictableReturns.factor`, `PredictableReturns.excessReturn`: the factors and the returns.
* `PredictableReturns.IsShocks`, `PredictableReturns.IsAdmissible`: the assumptions on the shocks
  and the admissible positions.
* `PredictableReturns.previous`, `PredictableReturns.gain`, `PredictableReturns.objective`,
  `PredictableReturns.payment`: the position before a trade, the term of a date, the objective and
  the dated payments.
* `PredictableReturns.a`, `PredictableReturns.aim`, `PredictableReturns.aimPosition`: the scalar
  `a`, the aim portfolio and the policy.

## Main results

* `PredictableReturns.a_mem_Ioo`: `0 < a < λ`.
* `PredictableReturns.isUnit_one_add_smul`: `I + (a/γ)Φ` is invertible.
* `PredictableReturns.aimPosition_eq`: the policy as `x t = x (t-1) + (a/λ)(aim t - x (t-1))`.
* `PredictableReturns.IsShocks.isAdmissible_aimPosition`: the policy is admissible.
* `PredictableReturns.IsShocks.hasSum_integral_gain`: at an admissible position the sum over the
  dates converges almost surely and is integrable, and the objective is the sum of the expectations.
* `PredictableReturns.IsShocks.objective_sub_objective`: the exact cost of a deviation.
* `PredictableReturns.IsShocks.isMaxOn_objective_iff`: the policy is the unique optimum.
* `PredictableReturns.IsShocks.tendsto_integral_discountedPayments`: the objective is the limit
  of the expected discounted payments, net of the risk penalty, at the riskless rate `ρ/(1-ρ)`.
* `PredictableReturns.isShocks_natural`: independent and identically distributed shocks with mean
  zero, finite variances and noise covariance `Σ`, with `u` independent of `ε`, satisfy the
  assumptions.

## References

* [Gârleanu and Pedersen, *Dynamic Trading with Predictable Returns and Transaction
  Costs*][GarleanuPedersen2013], §II, Assumption 1, and §III, the formula of
  Proposition 2(ii) with the scalar `a`, and Proposition 4(i), read in the accepted manuscript

## Tags

predictable returns, transaction costs, aim portfolio, dynamic trading, linear-quadratic control,
MSC 91G10, MSC 93E20, JEL G11
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset
open scoped Topology

namespace MathFinLib

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The data of the trading problem for assets `ι` and return-predicting factors `κ`, with the
conditions assumed on them. The factors revert by `Φ` and the powers of `I - Φ` tend to zero,
which is the stability of the factor recursion. Trading costs are `lam` times the risk `S`. -/
structure PredictableReturns (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] where
  /-- The factor loadings of the expected excess returns. -/
  B : Matrix ι κ ℝ
  /-- The mean-reversion coefficients of the factors. -/
  Φ : Matrix κ κ ℝ
  /-- The covariance matrix `Σ` of the return noise. -/
  S : Matrix ι ι ℝ
  /-- The discount rate per period. -/
  ρ : ℝ
  /-- The risk aversion. -/
  γ : ℝ
  /-- The trading cost per unit of risk, `λ`. -/
  lam : ℝ
  /-- The position `x₋₁` held before the first trade. -/
  xPrev : ι → ℝ
  /-- The factors at date zero. -/
  f₀ : κ → ℝ
  posDef : S.PosDef
  stable : Tendsto (fun n : ℕ ↦ (1 - Φ) ^ n) atTop (𝓝 0)
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  γ_pos : 0 < γ
  lam_pos : 0 < lam

namespace PredictableReturns

variable (m : PredictableReturns ι κ)

/-- The factors, `f (t+1) = f t - Φ f t + ε (t+1)` from `f 0 = f₀`. -/
def factor (ε : ℕ → Ω → κ → ℝ) : ℕ → Ω → κ → ℝ
  | 0 => fun _ ↦ m.f₀
  | t + 1 => fun ω ↦ factor ε t ω - m.Φ *ᵥ factor ε t ω + ε (t + 1) ω

/-- The excess returns `r (t+1) = B f t + u (t+1)` earned between dates `t` and `t + 1`. -/
def excessReturn (u : ℕ → Ω → ι → ℝ) (ε : ℕ → Ω → κ → ℝ) (t : ℕ) (ω : Ω) : ι → ℝ :=
  m.B *ᵥ m.factor ε t ω + u (t + 1) ω

/-- The position held before the trade of date `t`: `xPrev` at date zero, then `x (t-1)`. -/
def previous (x : ℕ → Ω → ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => fun _ ↦ m.xPrev
  | t + 1 => x t

/-- The term of date `t` in the objective: the discounted return of the position net of the risk
penalty, minus the discounted cost of the trade that led to it. -/
noncomputable def gain (u : ℕ → Ω → ι → ℝ) (ε : ℕ → Ω → κ → ℝ) (x : ℕ → Ω → ι → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  (1 - m.ρ) ^ (t + 1) *
      (x t ω ⬝ᵥ m.excessReturn u ε t ω - m.γ / 2 * (x t ω ⬝ᵥ (m.S *ᵥ x t ω))) -
    (1 - m.ρ) ^ t * (m.lam / 2) *
      ((x t ω - m.previous x t ω) ⬝ᵥ (m.S *ᵥ (x t ω - m.previous x t ω)))

/-- The objective: the expected sum over all dates of `gain`. For admissible positions and shocks
that satisfy `IsShocks` the sum converges almost surely and is integrable
(`IsShocks.hasSum_integral_gain`). -/
noncomputable def objective [MeasurableSpace Ω] (P : Measure Ω) (u : ℕ → Ω → ι → ℝ)
    (ε : ℕ → Ω → κ → ℝ) (x : ℕ → Ω → ι → ℝ) : ℝ :=
  ∫ ω, ∑' t, m.gain u ε x t ω ∂P

/-- The payment of each date, net of the risk penalty: the return of the position held since the
previous date, less its risk penalty, less the cost of the trade of this date. -/
noncomputable def payment (u : ℕ → Ω → ι → ℝ) (ε : ℕ → Ω → κ → ℝ) (x : ℕ → Ω → ι → ℝ) :
    ℕ → Ω → ℝ
  | 0 => fun ω ↦ -(m.lam / 2 * ((x 0 ω - m.xPrev) ⬝ᵥ (m.S *ᵥ (x 0 ω - m.xPrev))))
  | t + 1 => fun ω ↦ x t ω ⬝ᵥ m.excessReturn u ε t ω - m.γ / 2 * (x t ω ⬝ᵥ (m.S *ᵥ x t ω)) -
      m.lam / 2 * ((x (t + 1) ω - x t ω) ⬝ᵥ (m.S *ᵥ (x (t + 1) ω - x t ω)))

/-- The scalar `a` of the optimal policy; the fraction `a / λ` of the gap to the aim portfolio is
traded at each date. -/
noncomputable def a : ℝ :=
  (-(m.γ * (1 - m.ρ) + m.lam * m.ρ) +
    √((m.γ * (1 - m.ρ) + m.lam * m.ρ) ^ 2 + 4 * m.γ * m.lam * (1 - m.ρ) ^ 2)) / (2 * (1 - m.ρ))

variable [DecidableEq ι]

/-- The aim portfolio `(γΣ)⁻¹ B (I + (a/γ)Φ)⁻¹ f`. -/
noncomputable def aim (ε : ℕ → Ω → κ → ℝ) (t : ℕ) (ω : Ω) : ι → ℝ :=
  ((m.γ • m.S)⁻¹ * m.B * (1 + (m.a / m.γ) • m.Φ)⁻¹) *ᵥ m.factor ε t ω

/-- The policy that trades the fraction `a / λ` of the way to the aim portfolio at each date. -/
noncomputable def aimPosition (ε : ℕ → Ω → κ → ℝ) : ℕ → Ω → ι → ℝ
  | 0 => fun ω ↦ m.xPrev + (m.a / m.lam) • (m.aim ε 0 ω - m.xPrev)
  | t + 1 => fun ω ↦
      aimPosition ε t ω + (m.a / m.lam) • (m.aim ε (t + 1) ω - aimPosition ε t ω)

/-- The policy in the form `x t = x (t-1) + (a/λ)(aim t - x (t-1))`, at every date. -/
theorem aimPosition_eq (ε : ℕ → Ω → κ → ℝ) (t : ℕ) (ω : Ω) :
    m.aimPosition ε t ω = m.previous (m.aimPosition ε) t ω +
      (m.a / m.lam) • (m.aim ε t ω - m.previous (m.aimPosition ε) t ω) := by
  cases t <;> rfl

variable {mΩ : MeasurableSpace Ω}

/-- The assumptions on the shocks relative to the information `ℱ`: square integrable, with
conditional mean zero, noise covariance `Σ`, and factor shocks that are observed and have bounded
second moments. The factor shocks and the noise of one date may be correlated. -/
structure IsShocks (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (u : ℕ → Ω → ι → ℝ)
    (ε : ℕ → Ω → κ → ℝ) : Prop where
  memLp_noise : ∀ t i, MemLp (fun ω ↦ u (t + 1) ω i) 2 P
  condExp_noise : ∀ t i, P[fun ω ↦ u (t + 1) ω i | ℱ t] =ᵐ[P] 0
  covariance_noise : ∀ t i j, cov[fun ω ↦ u (t + 1) ω i, fun ω ↦ u (t + 1) ω j; P] = m.S i j
  measurable_factorShock : ∀ t, Measurable[ℱ (t + 1)] (ε (t + 1))
  memLp_factorShock : ∀ t j, MemLp (fun ω ↦ ε (t + 1) ω j) 2 P
  condExp_factorShock : ∀ t j, P[fun ω ↦ ε (t + 1) ω j | ℱ t] =ᵐ[P] 0
  bounded_factorShock : ∃ K, ∀ t j, ∫ ω, ε (t + 1) ω j ^ 2 ∂P ≤ K

/-- Admissible positions: adapted, with `E Σ (1-ρ)ᵗ |x t|² < ∞`. -/
structure IsAdmissible (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (x : ℕ → Ω → ι → ℝ) : Prop where
  adapted : ∀ t, Measurable[ℱ t] (x t)
  lintegral_ne_top :
    ∫⁻ ω, ∑' t, ENNReal.ofReal ((1 - m.ρ) ^ t * (x t ω ⬝ᵥ x t ω)) ∂P ≠ ⊤

/-! ### The trading rate -/

omit [DecidableEq ι] in
private lemma one_sub_pos : 0 < 1 - m.ρ := sub_pos.2 m.ρ_lt_one

omit [DecidableEq ι] in
/-- `a` solves `(1-ρ) a² + (γ(1-ρ) + λρ) a = γλ(1-ρ)`, written as `aλ = (1-ρ)(γ+a)(λ-a)`. -/
private lemma a_eq : m.a * m.lam = (1 - m.ρ) * (m.γ + m.a) * (m.lam - m.a) := by
  have hb := m.one_sub_pos
  set k := m.γ * (1 - m.ρ) + m.lam * m.ρ with hk
  have hs : √(k ^ 2 + 4 * m.γ * m.lam * (1 - m.ρ) ^ 2) = 2 * (1 - m.ρ) * m.a + k := by
    rw [a, ← hk]; field_simp; ring
  have hD : 0 ≤ k ^ 2 + 4 * m.γ * m.lam * (1 - m.ρ) ^ 2 := by
    have := m.γ_pos; have := m.lam_pos; positivity
  have h := Real.sq_sqrt hD
  rw [hs] at h
  have : 4 * (1 - m.ρ) * ((1 - m.ρ) * m.a ^ 2 + k * m.a - m.γ * m.lam * (1 - m.ρ)) = 0 := by
    linear_combination h
  have h0 := (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [hk] at h0
  linear_combination h0

omit [DecidableEq ι] in
/-- `0 < a < λ`: each trade goes part of the way to the aim portfolio. -/
theorem a_mem_Ioo : m.a ∈ Set.Ioo 0 m.lam := by
  have hb := m.one_sub_pos
  have hγ := m.γ_pos
  have hl := m.lam_pos
  have ha : 0 < m.a := by
    refine div_pos ?_ (by positivity)
    rw [neg_add_eq_sub, sub_pos]
    exact Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
  refine ⟨ha, ?_⟩
  by_contra! h
  have h1 : (1 - m.ρ) * (m.γ + m.a) * (m.lam - m.a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have := m.a_eq
  nlinarith [mul_pos ha hl]

omit [DecidableEq ι] in
/-- The matrix inverted in the aim portfolio is invertible. A vector `v` of its kernel satisfies
`v = θ (I - Φ) v` with `θ = (a/γ) / (1 + a/γ) < 1`, so `v = θⁿ (I - Φ)ⁿ v` for every `n`. -/
theorem isUnit_one_add_smul : IsUnit (1 + (m.a / m.γ) • m.Φ) := by
  have hc : 0 < m.a / m.γ := div_pos m.a_mem_Ioo.1 m.γ_pos
  set c := m.a / m.γ
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero
    (mulVecLin (1 + c • m.Φ))).2 fun v hv ↦ ?_)
  have hv' : v = (c / (1 + c)) • ((1 - m.Φ) *ᵥ v) := by
    have h : v + c • (m.Φ *ᵥ v) = 0 := by simpa [add_mulVec, smul_mulVec] using hv
    rw [sub_mulVec, one_mulVec]
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hi ⊢
    field_simp
    linear_combination hi
  have hpow (n : ℕ) : v = (c / (1 + c)) ^ n • ((1 - m.Φ) ^ n *ᵥ v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      nth_rw 1 [ih, hv']
      rw [mulVec_smul, smul_smul, ← pow_succ, mulVec_mulVec, ← pow_succ]
  have hlim : Tendsto (fun n : ℕ ↦ (c / (1 + c)) ^ n • ((1 - m.Φ) ^ n *ᵥ v)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := c / (1 + c)) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))
    have h2 : Tendsto (fun n : ℕ ↦ (1 - m.Φ) ^ n *ᵥ v) atTop (𝓝 (0 *ᵥ v)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp m.stable
    simpa using h1.smul h2
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hpow) hlim

/-! ### Discounted second moments -/

/-- Square integrable at every date, with summable discounted second moments. -/
private def DiscountedL2 (b : ℝ) (P : Measure Ω) (g : ℕ → Ω → ℝ) : Prop :=
  (∀ t, MemLp (g t) 2 P) ∧ Summable fun t ↦ b ^ t * ∫ ω, g t ω ^ 2 ∂P

/-- Integrable at every date, with summable discounted first absolute moments. -/
private def DiscountedL1 (b : ℝ) (P : Measure Ω) (g : ℕ → Ω → ℝ) : Prop :=
  (∀ t, Integrable (g t) P) ∧ Summable fun t ↦ b ^ t * ∫ ω, |g t ω| ∂P

section Moments

variable {P : Measure Ω} {b : ℝ} {g h : ℕ → Ω → ℝ}

private lemma DiscountedL2.add (hb : 0 ≤ b) (hg : DiscountedL2 b P g) (hh : DiscountedL2 b P h) :
    DiscountedL2 b P fun t ω ↦ g t ω + h t ω := by
  refine ⟨fun t ↦ (hg.1 t).add (hh.1 t), ((hg.2.mul_left 2).add (hh.2.mul_left 2)).of_nonneg_of_le
    (fun t ↦ by positivity) fun t ↦ ?_⟩
  have hi := ((hg.1 t).integrable_sq.const_mul 2).add ((hh.1 t).integrable_sq.const_mul 2)
  calc b ^ t * ∫ ω, (g t ω + h t ω) ^ 2 ∂P
      ≤ b ^ t * ∫ ω, 2 * g t ω ^ 2 + 2 * h t ω ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono ((hg.1 t).add (hh.1 t)).integrable_sq hi
          fun ω ↦ by nlinarith [sq_nonneg (g t ω - h t ω)]) (by positivity)
    _ = _ := by
        rw [integral_add ((hg.1 t).integrable_sq.const_mul 2) ((hh.1 t).integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        ring

private lemma DiscountedL2.const_mul (c : ℝ) (hg : DiscountedL2 b P g) :
    DiscountedL2 b P fun t ω ↦ c * g t ω := by
  refine ⟨fun t ↦ (hg.1 t).const_mul c, (hg.2.mul_left (c ^ 2)).congr fun t ↦ ?_⟩
  simp only [mul_pow, integral_const_mul]
  ring

private lemma DiscountedL2.sub (hb : 0 ≤ b) (hg : DiscountedL2 b P g) (hh : DiscountedL2 b P h) :
    DiscountedL2 b P fun t ω ↦ g t ω - h t ω := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hg.add hb (hh.const_mul (-1))

private lemma DiscountedL2.mulVec {n n' : Type*} [Fintype n'] (hb : 0 ≤ b) (A : Matrix n n' ℝ)
    {v : ℕ → Ω → n' → ℝ} (hv : ∀ j, DiscountedL2 b P fun t ω ↦ v t ω j) (i : n) :
    DiscountedL2 b P fun t ω ↦ (A *ᵥ v t ω) i := by
  classical
  have key (s : Finset n') : DiscountedL2 b P fun t ω ↦ ∑ j ∈ s, A i j * v t ω j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun t ↦ by simp, by simp⟩
    | insert j s hj ih => simpa only [sum_insert hj] using ((hv j).const_mul (A i j)).add hb ih
  exact key univ

private lemma DiscountedL1.add (hb : 0 ≤ b) (hg : DiscountedL1 b P g) (hh : DiscountedL1 b P h) :
    DiscountedL1 b P fun t ω ↦ g t ω + h t ω := by
  refine ⟨fun t ↦ (hg.1 t).add (hh.1 t), (hg.2.add hh.2).of_nonneg_of_le
    (fun t ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ abs_nonneg _)) fun t ↦ ?_⟩
  rw [← mul_add, ← integral_add (hg.1 t).abs (hh.1 t).abs]
  exact mul_le_mul_of_nonneg_left (integral_mono ((hg.1 t).add (hh.1 t)).abs
    ((hg.1 t).abs.add (hh.1 t).abs) fun ω ↦ abs_add_le _ _) (by positivity)

private lemma DiscountedL1.const_mul (c : ℝ) (hg : DiscountedL1 b P g) :
    DiscountedL1 b P fun t ω ↦ c * g t ω := by
  refine ⟨fun t ↦ (hg.1 t).const_mul c, (hg.2.mul_left |c|).congr fun t ↦ ?_⟩
  simp only [abs_mul, integral_const_mul]
  ring

private lemma DiscountedL1.sub (hb : 0 ≤ b) (hg : DiscountedL1 b P g) (hh : DiscountedL1 b P h) :
    DiscountedL1 b P fun t ω ↦ g t ω - h t ω := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hg.add hb (hh.const_mul (-1))

private lemma DiscountedL2.mul (hb : 0 ≤ b) (hg : DiscountedL2 b P g) (hh : DiscountedL2 b P h) :
    DiscountedL1 b P fun t ω ↦ g t ω * h t ω := by
  refine ⟨fun t ↦ (hg.1 t).integrable_mul (hh.1 t), (hg.2.add hh.2).of_nonneg_of_le
    (fun t ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ abs_nonneg _)) fun t ↦ ?_⟩
  rw [← mul_add, ← integral_add (hg.1 t).integrable_sq (hh.1 t).integrable_sq]
  refine mul_le_mul_of_nonneg_left (integral_mono ((hg.1 t).integrable_mul (hh.1 t)).abs
    ((hg.1 t).integrable_sq.add (hh.1 t).integrable_sq) fun ω ↦ ?_) (by positivity)
  change |g t ω * h t ω| ≤ g t ω ^ 2 + h t ω ^ 2
  rw [abs_mul]
  nlinarith [sq_nonneg (|g t ω| - |h t ω|), sq_abs (g t ω), sq_abs (h t ω),
    abs_nonneg (g t ω), abs_nonneg (h t ω)]

private lemma DiscountedL2.dotProduct {n : Type*} [Fintype n] (hb : 0 ≤ b)
    {v w : ℕ → Ω → n → ℝ} (hv : ∀ i, DiscountedL2 b P fun t ω ↦ v t ω i)
    (hw : ∀ i, DiscountedL2 b P fun t ω ↦ w t ω i) :
    DiscountedL1 b P fun t ω ↦ v t ω ⬝ᵥ w t ω := by
  classical
  have key (s : Finset n) : DiscountedL1 b P fun t ω ↦ ∑ j ∈ s, v t ω j * w t ω j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun t ↦ by simp, by simp⟩
    | insert j s hj ih => simpa only [sum_insert hj] using ((hv j).mul hb (hw j)).add hb ih
  exact key univ

private lemma DiscountedL1.summable_integral (hb : 0 ≤ b) (hg : DiscountedL1 b P g) :
    Summable fun t ↦ b ^ t * ∫ ω, g t ω ∂P :=
  hg.2.of_norm_bounded fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb t)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)

/-- The discounted sum converges almost surely and is integrable, and its expectation is the sum of
the expectations. -/
private lemma DiscountedL1.hasSum_integral (hb : 0 ≤ b) (hg : DiscountedL1 b P g) :
    HasSum (fun t ↦ ∫ ω, b ^ t * g t ω ∂P) (∫ ω, ∑' t, b ^ t * g t ω ∂P) ∧
      (∀ᵐ ω ∂P, Summable fun t ↦ b ^ t * g t ω) ∧
        Integrable (fun ω ↦ ∑' t, b ^ t * g t ω) P := by
  have hi (t : ℕ) : Integrable (fun ω ↦ b ^ t * g t ω) P := (hg.1 t).const_mul _
  have hs : Summable fun t ↦ ∫ ω, ‖b ^ t * g t ω‖ ∂P := hg.2.congr fun t ↦ by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb t), integral_const_mul]
  have hlin : ∫⁻ ω, ∑' t, ‖b ^ t * g t ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun t ↦ (hi t).1.eNorm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
    exact hs.tsum_ofReal_ne_top
  have hae : ∀ᵐ ω ∂P, Summable fun t ↦ b ^ t * g t ω := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun t ↦ (hi t).1.eNorm) hlin] with ω hω
    exact .of_eNorm hω.ne
  refine ⟨hasSum_integral_of_summable_integral_norm hi hs, hae,
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (integrable_finsetSum (range n) fun t _ ↦ hi t).1)
      (hae.mono fun ω h ↦ h.hasSum.tendsto_sum_nat),
    (lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm).trans_lt hlin.lt_top⟩

/-- Second moments that grow at most quadratically in the date are summable after discounting. -/
private lemma DiscountedL2.of_growth (hb : 0 ≤ b) (hb1 : b < 1) (hg : ∀ t, MemLp (g t) 2 P)
    {K : ℝ} (hK : ∀ t : ℕ, ∫ ω, g t ω ^ 2 ∂P ≤ K * (t + 1) ^ 2) : DiscountedL2 b P g := by
  refine ⟨hg, ?_⟩
  have hs (k : ℕ) : Summable fun t : ℕ ↦ (t : ℝ) ^ k * b ^ t :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hb])
  refine ((((hs 2).add ((hs 1).mul_left 2)).add (hs 0)).mul_left K).of_nonneg_of_le
    (fun t ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)) fun t ↦ ?_
  calc b ^ t * ∫ ω, g t ω ^ 2 ∂P ≤ b ^ t * (K * (t + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (hK t) (by positivity)
    _ = _ := by ring

end Moments

/-! ### Square integrability of the factors and of the policy -/

section Integrability

variable {m} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {u : ℕ → Ω → ι → ℝ}
  {ε : ℕ → Ω → κ → ℝ} {x : ℕ → Ω → ι → ℝ}

omit [DecidableEq ι] [IsProbabilityMeasure P] in
/-- The factors unrolled: each past shock has decayed by the power of `I - Φ` since its date. -/
private lemma factor_eq_sum (t : ℕ) (ω : Ω) :
    m.factor ε t ω = ∑ s ∈ range (t + 1),
      (1 - m.Φ) ^ (t - s) *ᵥ (if s = 0 then m.f₀ else ε s ω) := by
  induction t with
  | zero => simp [factor]
  | succ t ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mulVec, ite_eq_right (Nat.succ_ne_zero t)]
    have h : ∑ s ∈ range (t + 1), (1 - m.Φ) ^ (t + 1 - s) *ᵥ (if s = 0 then m.f₀ else ε s ω) =
        (1 - m.Φ) *ᵥ m.factor ε t ω := by
      rw [ih, mulVec_sum]
      refine sum_congr rfl fun s hs ↦ ?_
      rw [mulVec_mulVec, ← pow_succ', Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hs))]
    rw [h, sub_mulVec, one_mulVec, factor]

omit [DecidableEq ι] in
private lemma IsShocks.discountedL2_factor (h : m.IsShocks P ℱ u ε) (j : κ) :
    DiscountedL2 (1 - m.ρ) P fun t ω ↦ m.factor ε t ω j := by
  obtain ⟨K, hK⟩ := h.bounded_factorShock
  have hent (i j : κ) : ∃ c, ∀ n : ℕ, |((1 - m.Φ) ^ n) i j| ≤ c := by
    have ht : Tendsto (fun n : ℕ ↦ ((1 - m.Φ) ^ n) i j) atTop (𝓝 0) :=
      ((continuous_id.matrix_elem i j).tendsto 0).comp m.stable
    obtain ⟨c, hc⟩ := ht.abs.bddAbove_range
    exact ⟨c, fun n ↦ hc ⟨n, rfl⟩⟩
  choose c hc using hent
  let e : ℕ → Ω → κ → ℝ := fun s ω ↦ if s = 0 then m.f₀ else ε s ω
  have he (s : ℕ) (l : κ) : MemLp (fun ω ↦ e s ω l) 2 P := by
    cases s with
    | zero => simpa [e] using memLp_const (m.f₀ l)
    | succ s => simpa [e] using h.memLp_factorShock s l
  have heK (s : ℕ) (l : κ) : ∫ ω, e s ω l ^ 2 ∂P ≤ |K| + m.f₀ l ^ 2 := by
    cases s with
    | zero => simp [e]
    | succ s =>
      have h1 := hK s l
      have h2 : ∫ ω, e (s + 1) ω l ^ 2 ∂P = ∫ ω, ε (s + 1) ω l ^ 2 ∂P := by simp [e]
      rw [h2]
      nlinarith [le_abs_self K, sq_nonneg (m.f₀ l)]
  have hcoord (t : ℕ) (ω : Ω) : m.factor ε t ω j =
      ∑ p ∈ range (t + 1) ×ˢ (univ : Finset κ), ((1 - m.Φ) ^ (t - p.1)) j p.2 * e p.1 ω p.2 := by
    rw [factor_eq_sum, Finset.sum_apply, sum_product]
    rfl
  have hmem (t : ℕ) : MemLp (fun ω ↦ m.factor ε t ω j) 2 P := by
    simp_rw [hcoord]
    exact memLp_finsetSum _ fun p _ ↦ (he p.1 p.2).const_mul _
  refine .of_growth m.one_sub_pos.le (sub_lt_self _ m.ρ_pos) hmem
    (K := Fintype.card κ * ∑ l, c j l ^ 2 * (|K| + m.f₀ l ^ 2)) fun t ↦ ?_
  calc ∫ ω, m.factor ε t ω j ^ 2 ∂P
      ≤ ∫ ω, ((t + 1) * Fintype.card κ : ℝ) * ∑ p ∈ range (t + 1) ×ˢ (univ : Finset κ),
          c j p.2 ^ 2 * e p.1 ω p.2 ^ 2 ∂P := by
        refine integral_mono (hmem t).integrable_sq ((integrable_finsetSum _ fun p _ ↦
          (he p.1 p.2).integrable_sq.const_mul _).const_mul _) fun ω ↦ ?_
        change m.factor ε t ω j ^ 2 ≤ _
        rw [hcoord]
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        rw [card_product, card_range, card_univ, Nat.cast_mul, Nat.cast_succ]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ ?_) (by positivity)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hc j p.2 _).trans (le_abs_self _)))
          (sq_nonneg _)
    _ = ((t + 1) * Fintype.card κ : ℝ) * ∑ p ∈ range (t + 1) ×ˢ (univ : Finset κ),
          c j p.2 ^ 2 * ∫ ω, e p.1 ω p.2 ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
          (he p.1 p.2).integrable_sq.const_mul _]
        simp only [integral_const_mul]
    _ ≤ ((t + 1) * Fintype.card κ : ℝ) * ∑ p ∈ range (t + 1) ×ˢ (univ : Finset κ),
          c j p.2 ^ 2 * (|K| + m.f₀ p.2 ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (heK p.1 p.2) (sq_nonneg _)) (by positivity)
    _ = _ := by
        simp only [sum_product, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

omit [DecidableEq ι] in
/-- The second moments of the noise are the variances `Σᵢᵢ`, the same at every date. -/
private lemma IsShocks.discountedL2_noise (h : m.IsShocks P ℱ u ε) (i : ι) :
    DiscountedL2 (1 - m.ρ) P fun t ω ↦ u (t + 1) ω i := by
  refine .of_growth m.one_sub_pos.le (sub_lt_self _ m.ρ_pos) (h.memLp_noise · i)
    (K := m.S i i) fun t ↦ ?_
  have h0 : ∫ ω, u (t + 1) ω i ∂P = 0 := by
    rw [← integral_condExp (ℱ.le t), integral_congr_ae (h.condExp_noise t i)]
    simp
  have h1 := h.covariance_noise t i i
  rw [covariance, h0] at h1
  simp only [sub_zero, ← sq] at h1
  rw [h1]
  have hS : 0 ≤ m.S i i := h1 ▸ integral_nonneg fun ω ↦ sq_nonneg _
  exact le_mul_of_one_le_right hS (one_le_pow₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]))

omit [DecidableEq ι] [IsProbabilityMeasure P] in
private lemma IsShocks.discountedL2_factorShock (h : m.IsShocks P ℱ u ε) (j : κ) :
    DiscountedL2 (1 - m.ρ) P fun t ω ↦ ε (t + 1) ω j := by
  obtain ⟨K, hK⟩ := h.bounded_factorShock
  refine .of_growth m.one_sub_pos.le (sub_lt_self _ m.ρ_pos) (h.memLp_factorShock · j)
    (K := |K|) fun t ↦ ((hK t j).trans (le_abs_self K)).trans ?_
  exact le_mul_of_one_le_right (abs_nonneg K)
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]))

omit [DecidableEq ι] in
private lemma discountedL2_previous (hx : ∀ i, DiscountedL2 (1 - m.ρ) P fun t ω ↦ x t ω i) (i : ι) :
    DiscountedL2 (1 - m.ρ) P fun t ω ↦ m.previous x t ω i := by
  refine ⟨fun t ↦ ?_, (summable_nat_add_iff 1).1 (((hx i).2.mul_left (1 - m.ρ)).congr fun t ↦ ?_)⟩
  · cases t with
    | zero => exact memLp_const (m.xPrev i)
    | succ t => exact (hx i).1 t
  · simp only [previous]
    ring

private lemma IsShocks.discountedL2_aimPosition (h : m.IsShocks P ℱ u ε) (i : ι) :
    DiscountedL2 (1 - m.ρ) P fun t ω ↦ m.aimPosition ε t ω i := by
  have hb := m.one_sub_pos
  have haim : DiscountedL2 (1 - m.ρ) P fun t ω ↦ m.aim ε t ω i :=
    DiscountedL2.mulVec hb.le _ h.discountedL2_factor i
  set q := m.a / m.lam with hq
  have hq0 : 0 < q := div_pos m.a_mem_Ioo.1 m.lam_pos
  have hq1 : q < 1 := (div_lt_one m.lam_pos).2 m.a_mem_Ioo.2
  let y : ℕ → Ω → ℝ := fun t ω ↦ m.previous (m.aimPosition ε) t ω i
  have hstep (t : ℕ) (ω : Ω) : m.aimPosition ε t ω i = y t ω + q * (m.aim ε t ω i - y t ω) := by
    rw [aimPosition_eq]
    rfl
  have hmem (t : ℕ) : MemLp (y t) 2 P ∧ MemLp (fun ω ↦ m.aimPosition ε t ω i) 2 P := by
    induction t with
    | zero =>
      have h0 : MemLp (y 0) 2 P := memLp_const (m.xPrev i)
      refine ⟨h0, ?_⟩
      simp_rw [hstep]
      exact h0.add (((haim.1 0).sub h0).const_mul q)
    | succ t ih =>
      have h0 : MemLp (y (t + 1)) 2 P := ih.2
      refine ⟨h0, ?_⟩
      simp_rw [hstep]
      exact h0.add (((haim.1 (t + 1)).sub h0).const_mul q)
  refine ⟨fun t ↦ (hmem t).2, ?_⟩
  set A : ℕ → ℝ := fun t ↦ (1 - m.ρ) ^ t * ∫ ω, m.aimPosition ε t ω i ^ 2 ∂P with hA
  set G : ℕ → ℝ := fun t ↦ (1 - m.ρ) ^ t * ∫ ω, m.aim ε t ω i ^ 2 ∂P with hG
  have hA0 (t : ℕ) : 0 ≤ A t := mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hG0 (t : ℕ) : 0 ≤ G t := mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hconv (t : ℕ) : A t ≤ (1 - q) * ((1 - m.ρ) ^ t * ∫ ω, y t ω ^ 2 ∂P) + q * G t := by
    have hint : ∫ ω, m.aimPosition ε t ω i ^ 2 ∂P ≤
        (1 - q) * ∫ ω, y t ω ^ 2 ∂P + q * ∫ ω, m.aim ε t ω i ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hmem t).1.integrable_sq.const_mul _) ((haim.1 t).integrable_sq.const_mul _)]
      refine integral_mono (hmem t).2.integrable_sq (((hmem t).1.integrable_sq.const_mul _).add
        ((haim.1 t).integrable_sq.const_mul _)) fun ω ↦ ?_
      change m.aimPosition ε t ω i ^ 2 ≤ (1 - q) * y t ω ^ 2 + q * m.aim ε t ω i ^ 2
      rw [hstep]
      nlinarith [mul_nonneg (mul_nonneg hq0.le (sub_nonneg.2 hq1.le))
        (sq_nonneg (y t ω - m.aim ε t ω i))]
    calc A t ≤ (1 - m.ρ) ^ t * _ := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by rw [hG]; ring
  have hy0 : ∫ ω, y 0 ω ^ 2 ∂P = m.xPrev i ^ 2 := by simp [y, previous]
  have hysucc (t : ℕ) : (1 - m.ρ) ^ (t + 1) * ∫ ω, y (t + 1) ω ^ 2 ∂P = (1 - m.ρ) * A t := by
    simp only [y, previous, hA]
    ring
  set C := ((1 - q) * m.xPrev i ^ 2 + q * ∑' t, G t) / q with hC
  have hC0 : 0 ≤ C := div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hq1.le) (sq_nonneg _))
    (mul_nonneg hq0.le (tsum_nonneg hG0))) hq0.le
  refine summable_of_sum_range_le (c := C) hA0 fun n ↦ ?_
  induction n with
  | zero => simpa using hC0
  | succ n ih =>
    have h1 : ∑ t ∈ range (n + 1), A t ≤
        (1 - q) * (m.xPrev i ^ 2 + (1 - m.ρ) * ∑ t ∈ range n, A t) +
        q * ∑ t ∈ range (n + 1), G t := by
      refine (sum_le_sum fun t _ ↦ hconv t).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_succ' (fun t ↦ _ * ∫ ω, y t ω ^ 2 ∂P)]
      simp only [hysucc, pow_zero, one_mul, hy0, ← mul_sum]
      ring
    have h2 : ∑ t ∈ range (n + 1), G t ≤ ∑' t, G t := haim.2.sum_le_tsum _ fun t _ ↦ hG0 t
    have h3 : q * C = (1 - q) * m.xPrev i ^ 2 + q * ∑' t, G t := mul_div_cancel₀ _ hq0.ne'
    have h4 : (1 - m.ρ) * ∑ t ∈ range n, A t ≤ C :=
      (mul_le_of_le_one_left (sum_nonneg fun t _ ↦ hA0 t) (sub_le_self _ m.ρ_pos.le)).trans ih
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hq1.le),
      mul_le_mul_of_nonneg_left h2 hq0.le]

omit [DecidableEq ι] [IsProbabilityMeasure P] in
private lemma IsAdmissible.discountedL2 (hx : m.IsAdmissible P ℱ x) (i : ι) :
    DiscountedL2 (1 - m.ρ) P fun t ω ↦ x t ω i := by
  have hb := m.one_sub_pos
  have hmeas (t : ℕ) : Measurable (x t) := (hx.adapted t).mono (ℱ.le t) le_rfl
  have hcoord (t : ℕ) (i : ι) : Measurable fun ω ↦ x t ω i := (measurable_pi_apply i).comp (hmeas t)
  have hq (t : ℕ) : Measurable fun ω ↦ (1 - m.ρ) ^ t * (x t ω ⬝ᵥ x t ω) :=
    (Finset.measurable_sum _ fun i _ ↦ (hcoord t i).mul (hcoord t i)).const_mul _
  have h0 (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hnn (t : ℕ) (ω : Ω) : 0 ≤ (1 - m.ρ) ^ t * (x t ω ⬝ᵥ x t ω) :=
    mul_nonneg (by positivity) (h0 _)
  have hle (t : ℕ) (ω : Ω) : (1 - m.ρ) ^ t * x t ω i ^ 2 ≤ (1 - m.ρ) ^ t * (x t ω ⬝ᵥ x t ω) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq]
    exact single_le_sum (f := fun i ↦ x t ω i * x t ω i) (fun i _ ↦ mul_self_nonneg _) (mem_univ i)
  have hsum := hx.lintegral_ne_top
  rw [lintegral_tsum fun t ↦ (hq t).ennreal_ofReal.aemeasurable] at hsum
  have hint (t : ℕ) : Integrable (fun ω ↦ (1 - m.ρ) ^ t * (x t ω ⬝ᵥ x t ω)) P :=
    ⟨(hq t).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall (hnn t))).2
      (ne_top_of_tsum_ne_top hsum t).lt_top⟩
  have hi2 (t : ℕ) : Integrable (fun ω ↦ (1 - m.ρ) ^ t * x t ω i ^ 2) P :=
    (hint t).mono' (((hcoord t i).pow_const 2).const_mul _).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle t ω)
  refine ⟨fun t ↦ (memLp_two_iff_integrable_sq (hcoord t i).aestronglyMeasurable).2 ?_,
    (ENNReal.summable_toReal hsum).of_nonneg_of_le
      (fun t ↦ mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)) fun t ↦ ?_⟩
  · simpa [← mul_assoc, (pow_pos hb t).ne'] using (hi2 t).const_mul ((1 - m.ρ) ^ t)⁻¹
  · rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall (hnn t)) (hq t).aestronglyMeasurable,
      ← integral_const_mul]
    exact integral_mono (hi2 t) (hint t) (hle t)

/-- The policy is admissible when the shocks satisfy `IsShocks`: it is adapted, and its discounted
second moments are summable. -/
theorem IsShocks.isAdmissible_aimPosition (h : m.IsShocks P ℱ u ε) :
    m.IsAdmissible P ℱ (m.aimPosition ε) := by
  have hb := m.one_sub_pos
  have hf (t : ℕ) : Measurable[ℱ t] (m.factor ε t) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have ih' := ih.mono (ℱ.mono t.le_succ) le_rfl
      exact (ih'.sub ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
        ih')).add (h.measurable_factorShock t)
  have haim (t : ℕ) : Measurable[ℱ t] (m.aim ε t) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp (hf t)
  have had (t : ℕ) : Measurable[ℱ t] (m.aimPosition ε t) := by
    induction t with
    | zero => exact (((haim 0).sub_const m.xPrev).const_smul (m.a / m.lam)).const_add m.xPrev
    | succ t ih =>
      have ih' := ih.mono (ℱ.mono t.le_succ) le_rfl
      exact ih'.add (((haim (t + 1)).sub ih').const_smul (m.a / m.lam))
  refine ⟨had, ?_⟩
  have hL : DiscountedL1 (1 - m.ρ) P fun t ω ↦ m.aimPosition ε t ω ⬝ᵥ m.aimPosition ε t ω :=
    DiscountedL2.dotProduct hb.le h.discountedL2_aimPosition h.discountedL2_aimPosition
  have hnn (t : ℕ) (ω : Ω) :
      0 ≤ (1 - m.ρ) ^ t * (m.aimPosition ε t ω ⬝ᵥ m.aimPosition ε t ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ mul_self_nonneg _)
  rw [lintegral_tsum fun t ↦ ((hL.1 t).const_mul _).aemeasurable.ennreal_ofReal]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal ((hL.1 _).const_mul _) (.of_forall (hnn _)),
    integral_const_mul]
  exact (hL.summable_integral hb.le).tsum_ofReal_ne_top

omit [DecidableEq ι] in
/-- **The objective is well defined** at an admissible position, for shocks that satisfy `IsShocks`:
each term is integrable, the sum over the dates converges almost surely and is integrable, and the
expected terms sum to the objective. -/
theorem IsShocks.hasSum_integral_gain (h : m.IsShocks P ℱ u ε) (hx : m.IsAdmissible P ℱ x) :
    HasSum (fun t ↦ ∫ ω, m.gain u ε x t ω ∂P) (m.objective P u ε x) ∧
      (∀ t, Integrable (m.gain u ε x t) P) ∧
      (∀ᵐ ω ∂P, Summable fun t ↦ m.gain u ε x t ω) ∧
        Integrable (fun ω ↦ ∑' t, m.gain u ε x t ω) P := by
  have hb := m.one_sub_pos.le
  have hx' := hx.discountedL2
  have hΔ (i : ι) := (hx' i).sub hb (discountedL2_previous hx' i)
  have hr (i : ι) : DiscountedL2 (1 - m.ρ) P fun t ω ↦ m.excessReturn u ε t ω i :=
    (DiscountedL2.mulVec hb m.B h.discountedL2_factor i).add hb (h.discountedL2_noise i)
  have hG := ((((DiscountedL2.dotProduct hb hx' hr).sub hb ((DiscountedL2.dotProduct hb hx'
    (DiscountedL2.mulVec hb m.S hx')).const_mul (m.γ / 2))).const_mul (1 - m.ρ)).sub hb
    ((DiscountedL2.dotProduct hb hΔ (DiscountedL2.mulVec hb m.S hΔ)).const_mul (m.lam / 2)))
  have heq (t : ℕ) (ω : Ω) : m.gain u ε x t ω = (1 - m.ρ) ^ t * ((1 - m.ρ) *
      (x t ω ⬝ᵥ m.excessReturn u ε t ω - m.γ / 2 * (x t ω ⬝ᵥ (m.S *ᵥ x t ω))) -
      m.lam / 2 * ((x t ω - m.previous x t ω) ⬝ᵥ (m.S *ᵥ (x t ω - m.previous x t ω)))) := by
    rw [gain]
    ring
  obtain ⟨hsum, hae, hint⟩ := hG.hasSum_integral hb
  simp only [objective, heq]
  refine ⟨hsum, fun t ↦ ?_, hae, hint⟩
  rw [funext (heq t)]
  exact (hG.1 t).const_mul _

/-! ### The gap to the optimal policy -/

/-- The marginal value of position at the policy is pure noise: the marginal gain of date `t` plus
the trading cost saved at date `t + 1` is a combination of the shocks of date `t + 1`. -/
private lemma marginal_eq (t : ℕ) (ω : Ω) :
    (1 - m.ρ) • (m.excessReturn u ε t ω - m.γ • (m.S *ᵥ m.aimPosition ε t ω)) -
        m.lam • (m.S *ᵥ (m.aimPosition ε t ω - m.previous (m.aimPosition ε) t ω)) +
        ((1 - m.ρ) * m.lam) • (m.S *ᵥ (m.aimPosition ε (t + 1) ω - m.aimPosition ε t ω)) =
      (1 - m.ρ) • (u (t + 1) ω + (m.a • (m.S * ((m.γ • m.S)⁻¹ * m.B *
        (1 + (m.a / m.γ) • m.Φ)⁻¹))) *ᵥ ε (t + 1) ω) := by
  have hl := m.lam_pos.ne'
  have hγ := m.γ_pos.ne'
  have hal : m.lam - m.a ≠ 0 := (sub_pos.2 m.a_mem_Ioo.2).ne'
  set G := (m.γ • m.S)⁻¹ * m.B * (1 + (m.a / m.γ) • m.Φ)⁻¹ with hG
  set f := m.factor ε t ω
  have hS : IsUnit (m.γ • m.S).det := (isUnit_iff_isUnit_det _).1 (m.posDef.smul m.γ_pos).isUnit
  have hK : IsUnit (1 + (m.a / m.γ) • m.Φ).det := (isUnit_iff_isUnit_det _).1 m.isUnit_one_add_smul
  have hGB : m.γ • (m.S * G) + m.a • (m.S * G * m.Φ) = m.B := by
    have h1 : (m.γ • m.S) * G * (1 + (m.a / m.γ) • m.Φ) = m.B := by
      rw [hG, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.mul_one,
        ← Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.one_mul]
    rw [← h1, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, div_mul_cancel₀ _ hγ]
  have hB : m.B *ᵥ f = m.γ • (m.S *ᵥ (G *ᵥ f)) + m.a • (m.S *ᵥ (G *ᵥ (m.Φ *ᵥ f))) := by
    nth_rw 1 [← hGB]
    simp only [add_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hnow : m.lam • (m.aimPosition ε t ω - m.previous (m.aimPosition ε) t ω) =
      ((1 - m.ρ) * (m.γ + m.a)) • (G *ᵥ f - m.aimPosition ε t ω) := by
    have hx := m.aimPosition_eq ε t ω
    have haim : m.aim ε t ω = G *ᵥ f := rfl
    rw [haim] at hx
    ext i
    have hi := congrFun hx i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp at hi
    refine mul_left_cancel₀ hal ?_
    linear_combination m.lam * hi + ((G *ᵥ f) i - m.aimPosition ε t ω i) * m.a_eq
  have hnext : m.lam • (m.aimPosition ε (t + 1) ω - m.aimPosition ε t ω) =
      m.a • (G *ᵥ f - G *ᵥ (m.Φ *ᵥ f) + G *ᵥ ε (t + 1) ω - m.aimPosition ε t ω) := by
    have haim : m.aim ε (t + 1) ω = G *ᵥ (f - m.Φ *ᵥ f + ε (t + 1) ω) := rfl
    rw [← mulVec_sub, ← mulVec_add, ← haim]
    simp only [aimPosition, add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hl]
  have hnow' := congrArg (m.S *ᵥ ·) hnow
  have hnext' := congrArg (m.S *ᵥ ·) hnext
  simp only [mulVec_smul, mulVec_sub, mulVec_add] at hnow' hnext'
  rw [excessReturn, hB, smul_mulVec, ← mulVec_mulVec (ε (t + 1) ω) m.S G]
  ext i
  have h1 := congrFun hnow' i
  have h2 := congrFun hnext' i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_sub] at h1 h2 ⊢
  linear_combination (1 - m.ρ) * h2 - h1

/-- The gain of date `t` at any position against the gain of the policy, path by path: two squares
of the deviation, a telescoping term, and the deviation times the shocks of date `t + 1`. -/
private lemma gain_sub_gain (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) :
    m.gain u ε x t ω - m.gain u ε (m.aimPosition ε) t ω =
      -((1 - m.ρ) ^ t * ((1 - m.ρ) * (m.γ / 2) * ((x t ω - m.aimPosition ε t ω) ⬝ᵥ
          (m.S *ᵥ (x t ω - m.aimPosition ε t ω))) + m.lam / 2 *
        (((x t ω - m.aimPosition ε t ω) -
            (m.previous x t ω - m.previous (m.aimPosition ε) t ω)) ⬝ᵥ
          (m.S *ᵥ ((x t ω - m.aimPosition ε t ω) -
            (m.previous x t ω - m.previous (m.aimPosition ε) t ω)))))) +
      ((1 - m.ρ) ^ t * (m.lam * ((m.previous x t ω - m.previous (m.aimPosition ε) t ω) ⬝ᵥ
          (m.S *ᵥ (m.aimPosition ε t ω - m.previous (m.aimPosition ε) t ω)))) -
        (1 - m.ρ) ^ (t + 1) * (m.lam * ((x t ω - m.aimPosition ε t ω) ⬝ᵥ
          (m.S *ᵥ (m.aimPosition ε (t + 1) ω - m.aimPosition ε t ω))))) +
      (1 - m.ρ) ^ t * ((1 - m.ρ) * ((x t ω - m.aimPosition ε t ω) ⬝ᵥ (u (t + 1) ω +
        (m.a • (m.S * ((m.γ • m.S)⁻¹ * m.B * (1 + (m.a / m.γ) • m.Φ)⁻¹))) *ᵥ ε (t + 1) ω))) := by
  have hmarg := congrArg ((x t ω - m.aimPosition ε t ω) ⬝ᵥ ·)
    (marginal_eq (m := m) (u := u) (ε := ε) t ω)
  have hsymm : m.S.IsSymm := isHermitian_iff_isSymm.1 m.posDef.isHermitian
  have hc (v w : ι → ℝ) : v ⬝ᵥ (m.S *ᵥ w) = w ⬝ᵥ (m.S *ᵥ v) := hsymm.dotProduct_mulVec_comm
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_dotProduct,
    mulVec_sub] at hmarg
  simp only [gain, dotProduct_add, dotProduct_sub, sub_dotProduct, mulVec_sub]
  rw [hc (m.aimPosition ε t ω) (x t ω), hc (m.previous x t ω) (x t ω),
    hc (m.previous (m.aimPosition ε) t ω) (x t ω),
    hc (m.previous x t ω) (m.aimPosition ε t ω),
    hc (m.previous (m.aimPosition ε) t ω) (m.aimPosition ε t ω),
    hc (m.previous (m.aimPosition ε) t ω) (m.previous x t ω)] at *
  linear_combination (1 - m.ρ) ^ t * hmarg

omit [DecidableEq ι] in
/-- The difference of two admissible positions is uncorrelated with a linear combination of shocks
whose conditional mean is zero. -/
private lemma IsAdmissible.integral_sub_dotProduct_mulVec_eq_zero {y : ℕ → Ω → ι → ℝ}
    (hx : m.IsAdmissible P ℱ x) (hy : m.IsAdmissible P ℱ y) {n : Type*} [Fintype n] {t : ℕ}
    {e : Ω → n → ℝ} (A : Matrix ι n ℝ) (he : ∀ j, MemLp (fun ω ↦ e ω j) 2 P)
    (h0 : ∀ j, P[fun ω ↦ e ω j | ℱ t] =ᵐ[P] 0) :
    ∫ ω, (x t ω - y t ω) ⬝ᵥ (A *ᵥ e ω) ∂P = 0 := by
  set d : Ω → ι → ℝ := fun ω ↦ x t ω - y t ω
  have hdm : Measurable[ℱ t] d := (hx.adapted t).sub (hy.adapted t)
  have hd (i : ι) : MemLp (fun ω ↦ d ω i) 2 P :=
    ((hx.discountedL2 i).1 t).sub ((hy.discountedL2 i).1 t)
  have hz (i : ι) (j : n) : ∫ ω, d ω i * e ω j ∂P = 0 := by
    rw [← integral_mul_condExp_of_integrable (W := fun ω ↦ d ω i) (ℱ.le t)
      ((he j).integrable one_le_two)
      ((measurable_pi_apply i).comp hdm) ((hd i).integrable_mul (he j))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0 j] with ω hω
    simp [hω]
  have hi (i : ι) (j : n) : Integrable (fun ω ↦ d ω i * (A i j * e ω j)) P :=
    (hd i).integrable_mul ((he j).const_mul _)
  change ∫ ω, d ω ⬝ᵥ (A *ᵥ e ω) ∂P = 0
  simp only [dotProduct, mulVec, mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  refine sum_eq_zero fun j _ ↦ ?_
  simp_rw [mul_left_comm _ (A i j), integral_const_mul, hz, mul_zero]

omit [DecidableEq ι] in
/-- The risk of the difference of two admissible positions, and of its trades, has summable
discounted first moments. -/
private lemma IsAdmissible.discountedL1_loss {y : ℕ → Ω → ι → ℝ} (hx : m.IsAdmissible P ℱ x)
    (hy : m.IsAdmissible P ℱ y) :
    DiscountedL1 (1 - m.ρ) P fun t ω ↦ (1 - m.ρ) * (m.γ / 2) *
        ((x t ω - y t ω) ⬝ᵥ (m.S *ᵥ (x t ω - y t ω))) + m.lam / 2 *
        (((x t ω - y t ω) - (m.previous x t ω - m.previous y t ω)) ⬝ᵥ
          (m.S *ᵥ ((x t ω - y t ω) - (m.previous x t ω - m.previous y t ω)))) := by
  have hb := m.one_sub_pos.le
  have hd (i : ι) : DiscountedL2 (1 - m.ρ) P fun t ω ↦ (x t ω - y t ω) i :=
    (hx.discountedL2 i).sub hb (hy.discountedL2 i)
  have hde (i : ι) := (hd i).sub hb
    ((discountedL2_previous hx.discountedL2 i).sub hb (discountedL2_previous hy.discountedL2 i))
  exact ((DiscountedL2.dotProduct hb hd (DiscountedL2.mulVec hb m.S hd)).const_mul _).add hb
    ((DiscountedL2.dotProduct hb hde (DiscountedL2.mulVec hb m.S hde)).const_mul _)

/-- **The cost of deviating from the policy**, for shocks that satisfy `IsShocks`: an admissible
position `x` falls short of the policy by the discounted expected risk of its deviation `d` from the
policy, weighted by `(1-ρ) γ/2`, and of the trades `d t - d (t-1)`, weighted by `λ/2`. -/
theorem IsShocks.objective_sub_objective (h : m.IsShocks P ℱ u ε) (hx : m.IsAdmissible P ℱ x) :
    HasSum (fun t ↦ (1 - m.ρ) ^ t * ∫ ω, (1 - m.ρ) * (m.γ / 2) *
        ((x t ω - m.aimPosition ε t ω) ⬝ᵥ (m.S *ᵥ (x t ω - m.aimPosition ε t ω))) + m.lam / 2 *
        (((x t ω - m.aimPosition ε t ω) -
            (m.previous x t ω - m.previous (m.aimPosition ε) t ω)) ⬝ᵥ
          (m.S *ᵥ ((x t ω - m.aimPosition ε t ω) -
            (m.previous x t ω - m.previous (m.aimPosition ε) t ω)))) ∂P)
      (m.objective P u ε (m.aimPosition ε) - m.objective P u ε x) := by
  have hb := m.one_sub_pos.le
  have hopt := h.isAdmissible_aimPosition
  have hd (i : ι) : DiscountedL2 (1 - m.ρ) P fun t ω ↦ (x t ω - m.aimPosition ε t ω) i :=
    (hx.discountedL2 i).sub hb (hopt.discountedL2 i)
  have he (i : ι) : DiscountedL2 (1 - m.ρ) P fun t ω ↦
      (m.previous x t ω - m.previous (m.aimPosition ε) t ω) i :=
    (discountedL2_previous hx.discountedL2 i).sub hb (discountedL2_previous hopt.discountedL2 i)
  have hC : DiscountedL1 (1 - m.ρ) P fun t ω ↦ m.lam *
      ((m.previous x t ω - m.previous (m.aimPosition ε) t ω) ⬝ᵥ
        (m.S *ᵥ (m.aimPosition ε t ω - m.previous (m.aimPosition ε) t ω))) :=
    (DiscountedL2.dotProduct hb he (DiscountedL2.mulVec hb m.S fun i ↦
      (hopt.discountedL2 i).sub hb (discountedL2_previous hopt.discountedL2 i))).const_mul m.lam
  set W := m.a • (m.S * ((m.γ • m.S)⁻¹ * m.B * (1 + (m.a / m.γ) • m.Φ)⁻¹)) with hW
  have hZ (t : ℕ) : Integrable (fun ω ↦ (x t ω - m.aimPosition ε t ω) ⬝ᵥ
      (u (t + 1) ω + W *ᵥ ε (t + 1) ω)) P :=
    (DiscountedL2.dotProduct hb hd fun i ↦ (h.discountedL2_noise i).add hb
      (DiscountedL2.mulVec hb W h.discountedL2_factorShock i)).1 t
  have hZ0 (t : ℕ) : ∫ ω, (x t ω - m.aimPosition ε t ω) ⬝ᵥ
      (u (t + 1) ω + W *ᵥ ε (t + 1) ω) ∂P = 0 := by
    have h1 := hx.integral_sub_dotProduct_mulVec_eq_zero hopt (1 : Matrix ι ι ℝ)
      (h.memLp_noise t) (h.condExp_noise t)
    have h2 := hx.integral_sub_dotProduct_mulVec_eq_zero hopt W
      (h.memLp_factorShock t) (h.condExp_factorShock t)
    simp only [one_mulVec] at h1
    simp only [dotProduct_add]
    rw [integral_add ((DiscountedL2.dotProduct hb hd h.discountedL2_noise).1 t)
      ((DiscountedL2.dotProduct hb hd (DiscountedL2.mulVec hb W h.discountedL2_factorShock)).1 t),
      h1, h2, add_zero]
  have hCs := hC.summable_integral hb
  have htel := hCs.hasSum.sub ((hasSum_nat_add_iff' 1).2 hCs.hasSum)
  have hC0 : ∫ ω, m.lam * ((m.previous x 0 ω - m.previous (m.aimPosition ε) 0 ω) ⬝ᵥ
      (m.S *ᵥ (m.aimPosition ε 0 ω - m.previous (m.aimPosition ε) 0 ω))) ∂P = 0 := by
    simp [previous]
  rw [sum_range_one, hC0, mul_zero, sub_zero, sub_self] at htel
  have hgap := ((h.hasSum_integral_gain hopt).1.sub (h.hasSum_integral_gain hx).1).add htel
  rw [add_zero] at hgap
  refine hgap.congr_fun fun t ↦ ?_
  let H (s : ℕ) (ω : Ω) : ℝ := (1 - m.ρ) * (m.γ / 2) *
      ((x s ω - m.aimPosition ε s ω) ⬝ᵥ (m.S *ᵥ (x s ω - m.aimPosition ε s ω))) + m.lam / 2 *
      (((x s ω - m.aimPosition ε s ω) -
          (m.previous x s ω - m.previous (m.aimPosition ε) s ω)) ⬝ᵥ
        (m.S *ᵥ ((x s ω - m.aimPosition ε s ω) -
          (m.previous x s ω - m.previous (m.aimPosition ε) s ω))))
  let C (s : ℕ) (ω : Ω) : ℝ := m.lam *
      ((m.previous x s ω - m.previous (m.aimPosition ε) s ω) ⬝ᵥ
        (m.S *ᵥ (m.aimPosition ε s ω - m.previous (m.aimPosition ε) s ω)))
  have hH' : Integrable (H t) P := (hx.discountedL1_loss hopt).1 t
  have hC' (s : ℕ) : Integrable (C s) P := hC.1 s
  have hint : ∫ ω, m.gain u ε x t ω - m.gain u ε (m.aimPosition ε) t ω ∂P =
      ∫ ω, -((1 - m.ρ) ^ t * H t ω) +
        ((1 - m.ρ) ^ t * C t ω - (1 - m.ρ) ^ (t + 1) * C (t + 1) ω) +
        (1 - m.ρ) ^ t * ((1 - m.ρ) * ((x t ω - m.aimPosition ε t ω) ⬝ᵥ
          (u (t + 1) ω + W *ᵥ ε (t + 1) ω))) ∂P :=
    integral_congr_ae (.of_forall (gain_sub_gain x t))
  have hH₁ : Integrable (fun ω ↦ -((1 - m.ρ) ^ t * H t ω)) P := (hH'.const_mul _).neg
  have hC₁ : Integrable (fun ω ↦ (1 - m.ρ) ^ t * C t ω - (1 - m.ρ) ^ (t + 1) * C (t + 1) ω) P :=
    ((hC' t).const_mul _).sub ((hC' (t + 1)).const_mul _)
  have hHC : Integrable (fun ω ↦ -((1 - m.ρ) ^ t * H t ω) +
      ((1 - m.ρ) ^ t * C t ω - (1 - m.ρ) ^ (t + 1) * C (t + 1) ω)) P := hH₁.add hC₁
  rw [integral_sub ((h.hasSum_integral_gain hx).2.1 t) ((h.hasSum_integral_gain hopt).2.1 t),
    integral_add hHC (((hZ t).const_mul _).const_mul _), integral_add hH₁ hC₁, integral_neg,
    integral_sub ((hC' t).const_mul _) ((hC' (t + 1)).const_mul _)] at hint
  simp only [integral_const_mul, hZ0, mul_zero] at hint
  change (1 - m.ρ) ^ t * ∫ ω, H t ω ∂P = _ - _ +
    ((1 - m.ρ) ^ t * ∫ ω, C t ω ∂P - (1 - m.ρ) ^ (t + 1) * ∫ ω, C (t + 1) ω ∂P)
  linear_combination hint

/-- **Gârleanu and Pedersen's optimal policy.** With shocks that satisfy `IsShocks`, the policy
that starts from `xPrev` and trades the fraction `a/λ` of the way to the aim portfolio
`(γΣ)⁻¹ B (I + (a/γ)Φ)⁻¹ f t` at every date is admissible, and an admissible position maximises the
objective over the admissible positions if and only if it is this policy, almost surely at every
date. So the policy is optimal and it is the only optimum. -/
theorem IsShocks.isMaxOn_objective_iff (h : m.IsShocks P ℱ u ε) :
    m.IsAdmissible P ℱ (m.aimPosition ε) ∧ ∀ x, m.IsAdmissible P ℱ x →
      (IsMaxOn (m.objective P u ε) {y | m.IsAdmissible P ℱ y} x ↔
        ∀ t, x t =ᵐ[P] m.aimPosition ε t) := by
  have hb := m.one_sub_pos
  have hγ := m.γ_pos
  have hl := m.lam_pos
  have hopt := h.isAdmissible_aimPosition
  have hnn (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (m.S *ᵥ v) := by
    simpa only [star_trivial] using m.posDef.posSemidef.dotProduct_mulVec_nonneg v
  have hterm (x : ℕ → Ω → ι → ℝ) (t : ℕ) (ω : Ω) : 0 ≤ (1 - m.ρ) * (m.γ / 2) *
      ((x t ω - m.aimPosition ε t ω) ⬝ᵥ (m.S *ᵥ (x t ω - m.aimPosition ε t ω))) + m.lam / 2 *
      (((x t ω - m.aimPosition ε t ω) -
          (m.previous x t ω - m.previous (m.aimPosition ε) t ω)) ⬝ᵥ
        (m.S *ᵥ ((x t ω - m.aimPosition ε t ω) -
          (m.previous x t ω - m.previous (m.aimPosition ε) t ω)))) :=
    add_nonneg (mul_nonneg (by positivity) (hnn _)) (mul_nonneg (by positivity) (hnn _))
  have hle {x : ℕ → Ω → ι → ℝ} (hx : m.IsAdmissible P ℱ x) :
      m.objective P u ε x ≤ m.objective P u ε (m.aimPosition ε) :=
    sub_nonneg.1 ((h.objective_sub_objective hx).nonneg fun t ↦
      mul_nonneg (by positivity) (integral_nonneg (hterm x t)))
  refine ⟨hopt, fun x hx ↦ ⟨fun hmax t ↦ ?_, fun heq y hy ↦ ?_⟩⟩
  · have hgap := h.objective_sub_objective hx
    rw [sub_eq_zero.2 (le_antisymm (hmax hopt) (hle hx))] at hgap
    have h0 := congrFun ((hasSum_zero_iff_of_nonneg fun t ↦
      mul_nonneg (by positivity) (integral_nonneg (hterm x t))).1 hgap) t
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (hterm x t)
        ((hx.discountedL1_loss hopt).1 t)).1 h1] with ω hω
    by_contra hne
    have hpos : 0 < (x t ω - m.aimPosition ε t ω) ⬝ᵥ (m.S *ᵥ (x t ω - m.aimPosition ε t ω)) := by
      simpa only [star_trivial] using m.posDef.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    exact (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hpos)
      (mul_nonneg (by positivity) (hnn _))).ne' hω
  · have hae : m.objective P u ε x = m.objective P u ε (m.aimPosition ε) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 heq] with ω hω
      refine tsum_congr fun t ↦ ?_
      cases t <;> simp only [gain, previous, hω]
    exact (hle hy).trans_eq hae.symm

/-! ### The objective as a present value -/

omit [DecidableEq ι] in
/-- **The objective is a present value.** Let the shocks satisfy `IsShocks` and let the position be
admissible. If the riskless rate `r` satisfies `(1 + r)(1 - ρ) = 1`, the objective is the limit of
the expected discounted sum of the dated payments: each date pays the return of the position held
since the previous date, net of its risk penalty, minus the cost of the trade of that date. -/
theorem IsShocks.tendsto_integral_discountedPayments (h : m.IsShocks P ℱ u ε)
    (hx : m.IsAdmissible P ℱ x) :
    Tendsto (fun T ↦ ∫ ω, DCF.discountedPayments (fun _ ↦ m.ρ / (1 - m.ρ)) (m.payment u ε x) T ω ∂P)
      atTop (𝓝 (m.objective P u ε x)) := by
  have hb := m.one_sub_pos
  have hdisc (s : ℕ) : (DCF.discountDenom (fun _ ↦ m.ρ / (1 - m.ρ)) 0 s)⁻¹ = (1 - m.ρ) ^ s := by
    rw [DCF.discountDenom_zero_eq_pow fun _ _ ↦ rfl, ← inv_pow]
    congr 1
    field_simp
    ring
  have hsum (T : ℕ) (ω : Ω) :
      DCF.discountedPayments (fun _ ↦ m.ρ / (1 - m.ρ)) (m.payment u ε x) T ω =
        ∑ t ∈ range T, m.gain u ε x t ω - (1 - m.ρ) ^ T * (m.lam / 2 *
          ((x T ω - m.previous x T ω) ⬝ᵥ (m.S *ᵥ (x T ω - m.previous x T ω)))) := by
    simp only [DCF.discountedPayments, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdisc]
    induction T with
    | zero => simp [payment, previous]
    | succ T ih =>
      rw [sum_range_succ, ih, sum_range_succ, gain, payment]
      simp only [previous]
      ring
  have hΔ (i : ι) := (hx.discountedL2 i).sub hb.le (discountedL2_previous hx.discountedL2 i)
  have hcost : DiscountedL1 (1 - m.ρ) P fun t ω ↦ m.lam / 2 *
      ((x t ω - m.previous x t ω) ⬝ᵥ (m.S *ᵥ (x t ω - m.previous x t ω))) :=
    (DiscountedL2.dotProduct hb.le hΔ (DiscountedL2.mulVec hb.le m.S hΔ)).const_mul (m.lam / 2)
  have hgain := h.hasSum_integral_gain hx
  have hlim := hgain.1.tendsto_sum_nat.sub (hcost.summable_integral hb.le).tendsto_atTop_zero
  rw [sub_zero] at hlim
  refine hlim.congr fun T ↦ ?_
  simp_rw [hsum]
  rw [integral_sub (integrable_finsetSum _ fun t _ ↦ hgain.2.1 t) ((hcost.1 T).const_mul _),
    integral_finsetSum _ fun t _ ↦ hgain.2.1 t]
  simp only [integral_const_mul]

end Integrability

/-! ### Independent, identically distributed shocks -/

omit [DecidableEq ι] in
/-- **Independent and identically distributed shocks satisfy the assumptions**, with the information
generated by both sequences: `u` and `ε` are independent of each other, each is an independent,
identically distributed sequence with mean zero and finite variances, and the noise has the
covariance matrix `Σ`. -/
theorem isShocks_natural {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ι → ℝ}
    {ε : ℕ → Ω → κ → ℝ} (hu : ∀ t, Measurable (u t)) (hε : ∀ t, Measurable (ε t))
    (hu_indep : iIndepFun u P) (hε_indep : iIndepFun ε P)
    (huε : IndepFun (fun ω t ↦ u t ω) (fun ω t ↦ ε t ω) P)
    (hu_law : ∀ t, IdentDistrib (u t) (u 0) P P) (hε_law : ∀ t, IdentDistrib (ε t) (ε 0) P P)
    (hu_sq : ∀ i, MemLp (fun ω ↦ u 0 ω i) 2 P) (hε_sq : ∀ j, MemLp (fun ω ↦ ε 0 ω j) 2 P)
    (hu_mean : ∀ i, ∫ ω, u 0 ω i ∂P = 0) (hε_mean : ∀ j, ∫ ω, ε 0 ω j ∂P = 0)
    (hu_cov : ∀ i j, cov[fun ω ↦ u 0 ω i, fun ω ↦ u 0 ω j; P] = m.S i j) :
    m.IsShocks P (Filtration.natural (fun t ω ↦ (u t ω, ε t ω))
      fun t ↦ ((hu t).prodMk (hε t)).stronglyMeasurable) u ε := by
  have hw (t : ℕ) : StronglyMeasurable fun ω ↦ (u t ω, ε t ω) :=
    ((hu t).prodMk (hε t)).stronglyMeasurable
  have hind := iIndepFun_pairs hu hε hu_indep hε_indep huε
  have hui (t : ℕ) (i : ι) := (hu_law t).comp (measurable_pi_apply i)
  have hεi (t : ℕ) (j : κ) := (hε_law t).comp (measurable_pi_apply j)
  have hcond (t : ℕ) {φ : (ι → ℝ) × (κ → ℝ) → ℝ} (hφ : Measurable φ)
      (h0 : ∫ ω, φ (u (t + 1) ω, ε (t + 1) ω) ∂P = 0) :
      P[fun ω ↦ φ (u (t + 1) ω, ε (t + 1) ω) | Filtration.natural _ hw t] =ᵐ[P] 0 := by
    have h1 := condExp_indep_eq (hw (t + 1)).measurable.comap_le (Filtration.le _ t)
      (hφ.comp (comap_measurable _)).stronglyMeasurable
      (hind.indep_comap_natural_of_lt hw t.lt_succ_self)
    refine h1.trans (.of_forall fun ω ↦ ?_)
    exact h0
  refine ⟨fun t i ↦ (hui (t + 1) i).memLp_iff.2 (hu_sq i),
    fun t i ↦ hcond t ((measurable_pi_apply i).comp measurable_fst)
      ((hui (t + 1) i).integral_eq.trans (hu_mean i)), fun t i j ↦ ?_, fun t ↦ ?_,
    fun t j ↦ (hεi (t + 1) j).memLp_iff.2 (hε_sq j),
    fun t j ↦ hcond t ((measurable_pi_apply j).comp measurable_snd)
      ((hεi (t + 1) j).integral_eq.trans (hε_mean j)),
    ⟨∑ j, ∫ ω, ε 0 ω j ^ 2 ∂P, fun t j ↦ ?_⟩⟩
  · have hmean (i : ι) : ∫ ω, u (t + 1) ω i ∂P = ∫ ω, u 0 ω i ∂P := (hui (t + 1) i).integral_eq
    rw [← hu_cov i j, covariance, covariance, hmean i, hmean j]
    exact ((hu_law (t + 1)).comp (((measurable_pi_apply i).sub_const _).mul
      ((measurable_pi_apply j).sub_const _))).integral_eq
  · exact measurable_snd.comp
      ((Filtration.stronglyAdapted_natural hw (t + 1)).measurable)
  · refine (((hεi (t + 1) j).comp (measurable_id.pow_const 2)).integral_eq).trans_le ?_
    exact single_le_sum (f := fun j ↦ ∫ ω, ε 0 ω j ^ 2 ∂P)
      (fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _) (mem_univ j)

end PredictableReturns

end MathFinLib
