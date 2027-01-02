/-
Copyright (c) 2026 axknxla, Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.ClockFinancing
public import MathFinLib.Probability.Analysis.QuadraticRoots
public import MathFinLib.Probability.Brownian.SDE.HJBVerificationDiscounted

/-!
# Dividends at a capped rate, and dividends that may never be cut

A firm has the surplus `dX = (m - a) dt + σ dB` with `σ ≠ 0`, and pays dividends at the rate `a`,
with `0 ≤ a ≤ K`. It is closed when the surplus is used up. The owners discount at the rate `δ > 0`
and maximise the mean of the discounted dividends up to the closure.

If `2 m K ≤ δ σ²`, the full rate `K > 0` is optimal from every surplus `x > 0`, and the value is
`(K / δ) (1 - exp (-β x))`, where `β > 0` solves `σ² β² / 2 = (m - K) β + δ`. The condition says
that the derivative of this function at zero, `K β / δ`, is at most one: a small unit of surplus is
then never worth more inside the firm than as a dividend.

Shareholders dislike a dividend cut. Suppose that the rate may only go up, from a rate of at least
`c` (Guan and Xu, Section 2). Under the same condition the value is the same: the full rate never
falls, so it keeps the promise, and no rate without the promise is better.

Guan and Xu ask for `0 ≤ c ≤ K ≤ m` and `m > 0`. Here `K > 0` may exceed `m`, and `m` may have any
sign. Their rates are adapted to the Brownian filtration. Here the rates are predictable, for any
filtration in which `B` is a Brownian motion, and `x = 0`, where the firm is closed at once, is left
out.

The dividends are consumption that the firm finances, in the sense of `FinancesConsumption`: in a
complete filtration, for every admissible rate and every finite horizon, the surplus at the start
and the gains of some predictable strategy in the earnings of the firm almost surely cover the
dividends paid so far at every time up to the horizon.

Not proved: the optimal rate if `2 m K > δ σ²`. In the source it is then a nondecreasing function of
the running maximum of the surplus if the rate may not fall (Theorem 3.5).

## Main definitions

* `CappedDividends.dividendProblem`: the control problem of the firm.
* `CappedDividends.decayRate`: the positive root `β`.
* `CappedDividends.value`: the value of a constant rate as a function of the surplus, if its
  argument `β` is the decay rate.
* `CappedDividends.rateSurplus`: the surplus under a constant rate.

## Main results

* `CappedDividends.isGreatest_dividends_of_monotone`: the full rate is optimal if the rate may never
  fall, with its value.
* `CappedDividends.isGreatest_dividends`: the value without this constraint.
* `CappedDividends.dividend_ae_eq_full`: if `2 m K ≤ δ σ²`, every optimal rate is `K` at almost all
  times before the closure.
* `CappedDividends.expectedReward_const`: the value of any constant rate in `[0, K]`, without the
  condition `2 m K ≤ δ σ²`.
* `CappedDividends.financesConsumption_dividends`: the surplus and the earnings finance the
  dividends of every admissible rate.
* `CappedDividends.mul_decayRate_le_iff`: `K β ≤ δ` if and only if `2 m K ≤ δ σ²`.
* `CappedDividends.eq_decayRate`: `β` is the only positive root.

## References

* [C. Guan and Z. Q. Xu, *Optimal ratcheting of dividend payout under Brownian motion
  surplus*][GuanXu2023], Section 2, Lemma 2.1 and Theorem 2.2
* [H. Albrecher, P. Azcue and N. Muler, *Optimal ratcheting of dividends in a Brownian risk
  model*][AlbrecherAzcueMuler2020], for the problem
* [S. Asmussen and M. Taksar, *Controlled diffusion models for optimal dividend
  pay-out*][AsmussenTaksar1997], for the problem in which the rate may fall; the paper was not read

## Tags

dividend policy, ratcheting, ruin, stochastic control, Hamilton-Jacobi-Bellman equation, infinite
horizon, MSC 93E20, MSC 91G50, JEL G32
-/

@[expose] public section

noncomputable section

namespace MathFinLib.CappedDividends

open MathFinLib.StochasticControl MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The problem of the firm: the surplus `y` has the differential `(m - a) dt + σ dB` if dividends
are paid at the rate `a ∈ [0, K]`, the reward is the dividend, and the firm is closed when the
surplus is `0`. -/
def dividendProblem (m σ K : ℝ) : ControlProblem Unit Unit (Icc (0 : ℝ) K) where
  drift _ _ _ a := m - a
  noise _ _ _ _ _ := σ
  running _ _ a := a
  payoff _ _ := 0
  domain := {y | 0 < y ()}
  states := {y | 0 ≤ y ()}
  horizon := 0
  isOpen_domain := isOpen_lt continuous_const (continuous_apply ())
  domain_subset y hy := show (0 : ℝ) ≤ y () from le_of_lt hy
  measurable_drift _ := by fun_prop
  measurable_noise _ _ := measurable_const
  measurable_running := by fun_prop
  measurable_payoff := measurable_const

/-- The rate `β > 0` with `σ²β²/2 = (m - K) β + δ` at which the value approaches `K / δ`, if `σ ≠ 0`
and `δ > 0`. For `σ = 0` it is `0` and has no meaning. -/
def decayRate (m σ K δ : ℝ) : ℝ := positiveRoot (-(2 * (m - K) / σ ^ 2)) (2 * δ / σ ^ 2)

theorem decayRate_pos (m K : ℝ) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ) : 0 < decayRate m σ K δ :=
  (roots_signs (by positivity)).1

theorem decayRate_eq (m K : ℝ) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ) :
    σ ^ 2 / 2 * decayRate m σ K δ ^ 2 = (m - K) * decayRate m σ K δ + δ := by
  have h := (roots_equations (β := -(2 * (m - K) / σ ^ 2))
    (show 0 ≤ 2 * δ / σ ^ 2 by positivity)).1
  rw [← decayRate] at h
  field_simp at h
  linear_combination h / 2

/-- For `σ ≠ 0` and `δ > 0` the equation has only one positive root. -/
theorem eq_decayRate (m K : ℝ) {σ δ γ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ) (hγ : 0 < γ)
    (h : σ ^ 2 / 2 * γ ^ 2 = (m - K) * γ + δ) : γ = decayRate m σ K δ := by
  have hβ := decayRate_pos m K hσ hδ
  have h1 := decayRate_eq m K hσ hδ
  set β := decayRate m σ K δ
  have h2 : (γ - β) * (σ ^ 2 / 2 * (γ * β) + δ) = 0 := by linear_combination β * h - γ * h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by positivity))

/-- For `σ ≠ 0`, `K > 0` and `δ > 0`, the dividend limit times the decay rate is at most the
discount rate if and only if `2 m K ≤ δ σ²`. -/
theorem mul_decayRate_le_iff (m : ℝ) {σ K δ : ℝ} (hσ : σ ≠ 0) (hK : 0 < K) (hδ : 0 < δ) :
    K * decayRate m σ K δ ≤ δ ↔ 2 * m * K ≤ δ * σ ^ 2 := by
  have hβ := decayRate_pos m K hσ hδ
  have h := decayRate_eq m K hσ hδ
  have hs : 0 < σ ^ 2 := by positivity
  set β := decayRate m σ K δ
  have e : δ * (δ * σ ^ 2 - 2 * m * K)
      = (δ - K * β) * (σ ^ 2 * (δ + K * β) - 2 * K * (m - K)) := by
    linear_combination (2 * K ^ 2) * h
  have hp : 0 < σ ^ 2 * (δ + K * β) - 2 * K * (m - K) := by
    have h1 : β * (σ ^ 2 * β - 2 * (m - K)) = 2 * δ := by linear_combination 2 * h
    have h2 : 0 < σ ^ 2 * β - 2 * (m - K) := pos_of_mul_pos_right (h1 ▸ by positivity) hβ.le
    nlinarith [mul_pos hK h2, mul_pos hs hδ]
  constructor
  · intro h1
    have h2 := e ▸ mul_nonneg (sub_nonneg.2 h1) hp.le
    linarith [nonneg_of_mul_nonneg_right h2 hδ]
  · intro h1
    have h2 := e ▸ mul_nonneg hδ.le (sub_nonneg.2 h1)
    linarith [nonneg_of_mul_nonneg_left h2 hp]

/-- The function `(K / δ) (1 - exp (-β y))` of the surplus `y`. If `σ ≠ 0`, `δ > 0`, `K ≥ 0`,
`y > 0` and `β` is the decay rate that belongs to `K`, it is the mean of the discounted dividends if
they are paid at the constant rate `K` until the firm is closed (`expectedReward_const`). For
`K > 0` and another `β` it is not this mean. -/
def value (δ K β : ℝ) (y : Unit → ℝ) : ℝ := K / δ * (1 - Real.exp (-(β * y ())))

/-- The value function, with its derivatives. -/
theorem value_derivatives (δ K β : ℝ) (D : Set (Unit → ℝ)) (hD : IsOpen D) :
    ContDiffOn ℝ 2 (value δ K β) D ∧
      (∀ y ∈ D, pd (value δ K β) () y = K / δ * β * Real.exp (-(β * y ()))) ∧
      ∀ y ∈ D, pd2 (value δ K β) () () y = -(K / δ * β ^ 2 * Real.exp (-(β * y ()))) := by
  have hline {g : ℝ → ℝ} {g' : ℝ} (y : Unit → ℝ) (h : HasDerivAt g g' (y ())) (i : Unit) :
      HasLineDerivAt ℝ (fun y : Unit → ℝ ↦ g (y ())) g' y (Pi.single i 1) := by
    have h1 : HasDerivAt (fun s ↦ g (y () + s)) g' 0 :=
      HasDerivAt.comp_const_add (y ()) 0 (by rwa [add_zero])
    simpa [HasLineDerivAt] using h1
  have he (z : ℝ) : HasDerivAt (fun z ↦ Real.exp (-(β * z))) (Real.exp (-(β * z)) * -(β * 1)) z :=
    ((hasDerivAt_id z).const_mul β).neg.exp
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_hasLineDerivAt (g := value δ K β)
    (g' := fun _ y ↦ K / δ * β * Real.exp (-(β * y ())))
    (g'' := fun _ _ y ↦ -(K / δ * β ^ 2 * Real.exp (-(β * y ())))) hD
    (fun i y _ ↦ hline y (g := fun z ↦ K / δ * (1 - Real.exp (-(β * z))))
      ((((he (y ())).const_sub 1).const_mul (K / δ)).congr_deriv (by ring)) i)
    (fun _ ↦ by fun_prop)
    (fun _ i y _ ↦ hline y (g := fun z ↦ K / δ * β * Real.exp (-(β * z)))
      (((he (y ())).const_mul (K / δ * β)).congr_deriv (by ring)) i) fun _ _ ↦ by fun_prop
  exact ⟨h1, fun y hy ↦ h2 () y hy, fun y hy ↦ h3 () () y hy⟩

variable {m σ K δ x b : ℝ}

/-- What a dividend rate `a` falls short of the reward in the stationary equation for the value of
the constant rate `b`, for `σ ≠ 0` and `δ > 0`. There is no condition on `K` and `b`. -/
theorem sub_hamiltonian_value (hσ : σ ≠ 0) (hδ : 0 < δ) (b : ℝ) (t : ℝ≥0) {y : Unit → ℝ}
    (hy : y ∈ (dividendProblem m σ K).domain) (a : Icc (0 : ℝ) K) :
    δ * value δ b (decayRate m σ b δ) y
      - (dividendProblem m σ K).hamiltonian (fun i p ↦ pd (value δ b (decayRate m σ b δ)) i p.2)
        (fun i k p ↦ pd2 (value δ b (decayRate m σ b δ)) i k p.2) t y a
      = (b - a) * (1 - b * decayRate m σ b δ / δ * Real.exp (-(decayRate m σ b δ * y ()))) := by
  obtain ⟨-, h1, h2⟩ := value_derivatives δ b (decayRate m σ b δ) (dividendProblem m σ K).domain
    (dividendProblem m σ K).isOpen_domain
  have h := decayRate_eq m b hσ hδ
  simp only [ControlProblem.hamiltonian, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, h1 y hy, h2 y hy]
  simp only [dividendProblem, value]
  field_simp
  linear_combination b * Real.exp (-(decayRate m σ b δ * y ())) * 2 * h

private theorem one_sub_pos (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (h : 2 * m * K ≤ δ * σ ^ 2)
    {z : ℝ} (hz : 0 < z) :
    0 < 1 - K * decayRate m σ K δ / δ * Real.exp (-(decayRate m σ K δ * z)) := by
  have h1 : K * decayRate m σ K δ / δ ≤ 1 :=
    (div_le_one hδ).2 ((mul_decayRate_le_iff m hσ hK hδ).2 h)
  have h2 : Real.exp (-(decayRate m σ K δ * z)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (decayRate_pos m K hσ hδ) hz))
  linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(decayRate m σ K δ * z))).le]

/-- The value is a supersolution of the stationary equation, if `σ ≠ 0`, `δ > 0`, `K > 0` and
`2 m K ≤ δ σ²`. -/
theorem isStationarySupersolution_value (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K)
    (h : 2 * m * K ≤ δ * σ ^ 2) :
    (dividendProblem m σ K).IsStationarySupersolution δ (value δ K (decayRate m σ K δ)) where
  contDiffOn := (value_derivatives δ K _ _ (dividendProblem m σ K).isOpen_domain).1
  continuousOn := by unfold value; fun_prop
  hamiltonian_le t y hy a := by
    rw [← sub_nonneg, sub_hamiltonian_value hσ hδ K t hy a]
    exact mul_nonneg (sub_nonneg.2 a.2.2) (one_sub_pos hσ hδ hK h hy).le
  payoff_le t y (hy : 0 ≤ y ()) (hy' : ¬0 < y ()) := by
    simp [dividendProblem, value, le_antisymm (not_lt.1 hy') hy]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The surplus if dividends are paid at the constant rate `K`. -/
def rateSurplus (m σ K x : ℝ) (B : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + (m - K) * t + σ * (B t ω - B 0 ω)

/-- Paying at a constant rate in `[0, K]` is an admissible control from every surplus `x ≥ 0`. -/
theorem isPerpetualControl_const (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (a : Icc (0 : ℝ) K) (hx : 0 ≤ x) :
    (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x)
      (fun _ _ ↦ a) (rateSurplus m σ a x B) := by
  have hc (i : Unit) (ω : Ω) : Continuous fun t ↦ rateSurplus m σ a x B i t ω := by
    have := hBc ω
    unfold rateSurplus
    fun_prop
  refine .of_hasItoDifferential measurable_const (fun _ t ↦ ?_) hc (fun _ _ ↦ by
    simp [rateSurplus]) (ae_of_all _ fun ω T ↦ ?_) (ae_of_all _ fun ω T ↦ ?_) fun T _ ↦ ?_
  · exact stronglyMeasurable_const.add (((hB.stronglyAdapted t).sub
      ((hB.stronglyAdapted 0).mono (ℱ.mono zero_le))).const_mul σ)
  · refine mem_of_le_exitCap (X := fun t ω i ↦ rateSurplus m σ a x B i t ω)
      (K := {y : Unit → ℝ | 0 ≤ y ()}) (continuous_pi fun i ↦ hc i ω)
      (isClosed_le continuous_const (continuous_apply ()))
      (dividendProblem m σ K).domain_subset ?_ le_rfl
    simpa [rateSurplus] using hx
  · exact integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  · have h1 := (HasItoDifferential.const (T := T) (IsBrownianFamily.singleton hB) (fun _ ↦ hBc)
      x).add (HasItoDifferential.drift_add_brownian (.singleton hB) (fun _ ↦ hBc) T (m - a)
        fun _ ↦ σ) fun _ ↦ hBc
    refine h1.congr ?_ ?_ ?_
    · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0 t _
      simp [rateSurplus, h0, add_assoc]
    · exact ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [dividendProblem]
    · exact fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [dividendProblem]

private theorem abs_value_le (hσ : σ ≠ 0) (hδ : 0 < δ) (hb : 0 ≤ b) :
    ∀ y ∈ (dividendProblem m σ K).states, |value δ b (decayRate m σ b δ) y| ≤ b / δ := fun y hy ↦ by
  have h1 : Real.exp (-(decayRate m σ b δ * y ())) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (decayRate_pos m b hσ hδ).le hy))
  have h2 := Real.exp_pos (-(decayRate m σ b δ * y ()))
  have h3 : 0 ≤ b / δ := by positivity
  rw [value, abs_of_nonneg (mul_nonneg h3 (sub_nonneg.2 h1))]
  exact mul_le_of_le_one_right h3 (by linarith)

/-- Along the surplus of a constant rate its value solves the equation of this rate. -/
private theorem hamiltonian_const (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (a : Icc (0 : ℝ) K)
    (hx : 0 ≤ x) :
    ∀ᵐ p ∂(timeMeasure.prod μ).restrict
        ((dividendProblem m σ K).activeSet 0 (rateSurplus m σ a x B)),
      (dividendProblem m σ K).hamiltonian (fun i p ↦ pd (value δ a (decayRate m σ a δ)) i p.2)
        (fun i k p ↦ pd2 (value δ a (decayRate m σ a δ)) i k p.2) p.1
        (fun k ↦ rateSurplus m σ a x B k p.1 p.2) a
      = δ * value δ a (decayRate m σ a δ) fun k ↦ rateSurplus m σ a x B k p.1 p.2 := by
  filter_upwards [ae_restrict_mem
    (isPerpetualControl_const hB hBc a hx).measurableSet_activeSet] with p hp
  have h1 := sub_hamiltonian_value (m := m) hσ hδ a p.1
    (ControlProblem.mem_domain_of_mem_activeSet hp) a
  rw [sub_self, zero_mul] at h1
  exact (sub_eq_zero.1 h1).symm

/-- When the firm is closed, the value of a constant rate is zero. -/
private theorem value_exit (β : ℝ) {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ}
    (h : (dividendProblem m σ K).IsPerpetualControl hB 0 (fun _ ↦ x) a X) :
    ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, (dividendProblem m σ K).lifetime X ω = τ →
      (dividendProblem m σ K).payoff τ (fun k ↦ X k τ ω) = value δ b β fun k ↦ X k τ ω := by
  filter_upwards [ControlProblem.exit_mem_states h] with ω hω τ hτ
  obtain ⟨h1, h2⟩ := hω τ hτ
  have h3 : X () τ ω = 0 := le_antisymm (not_lt.1 h2) h1
  simp [value, h3, dividendProblem]

omit [IsProbabilityMeasure μ] in
private theorem expectedReward_ne_bot (a : ℝ≥0 → Ω → Icc (0 : ℝ) K) (X : Unit → ℝ≥0 → Ω → ℝ) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (ControlProblem.expectedReward_nonneg
    (fun t y a ↦ mul_nonneg (Real.exp_pos _).le a.2.1) fun t y ↦ by
      simp [ControlProblem.discount, dividendProblem])

/-- **The value of a constant rate.** Let `σ ≠ 0`, `δ > 0` and `0 ≤ a ≤ K`, and let the surplus be
`x > 0` at the start. If the dividends are paid at the constant rate `a` until the firm is closed,
their discounted mean is `(a / δ) (1 - exp (-β x))` with the decay rate `β` that belongs to `a`. The
rate need not be the best one. -/
theorem expectedReward_const (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (a : Icc (0 : ℝ) K)
    (hx : 0 < x) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 (fun _ _ ↦ a) (rateSurplus m σ a x B)
      = ((a / δ * (1 - Real.exp (-(decayRate m σ a δ * x))) : ℝ) : EReal) := by
  have hu := isPerpetualControl_const (m := m) (σ := σ) hB hBc a hx.le
  have hc : ContinuousOn (value δ a (decayRate m σ a δ)) (dividendProblem m σ K).states := by
    unfold value; fun_prop
  have hT := hu.isTransversal_discount hx hδ hc (abs_value_le hσ hδ a.2.1)
  exact hu.expectedReward_discount_eq (fun _ ↦ hBc) hx
    (value_derivatives δ a _ _ (dividendProblem m σ K).isOpen_domain).1 hc
    (hamiltonian_const hB hBc hσ hδ a hx.le) (value_exit _ hu) hT.1 hT.2 (expectedReward_ne_bot _ _)

/-- **Pay at the full rate until the firm is closed.** Let `σ ≠ 0`, `δ > 0`, `K > 0` and
`2 m K ≤ δ σ²`. Among all predictable dividend rates between `0` and `K`, with the surplus `x > 0`
at the start, the greatest mean of the discounted dividends up to the closure is
`(K / δ) (1 - exp (-β x))`. -/
theorem isGreatest_dividends (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (hx : 0 < x)
    (h : 2 * m * K ≤ δ * σ ^ 2) :
    IsGreatest {r | ∃ a X, (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ r = ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X}
      ((K / δ * (1 - Real.exp (-(decayRate m σ K δ * x))) : ℝ) : EReal) := by
  let a : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩
  have hu := isPerpetualControl_const (m := m) (σ := σ) hB hBc a hx.le
  exact (isStationarySupersolution_value hσ hδ hK h).isGreatest_of_bounded (x := fun _ ↦ x) hδ
    (fun _ ↦ hBc) hx (abs_value_le hσ hδ hK.le) hu (hamiltonian_const hB hBc hσ hδ a hx.le)
    ((value_exit _ hu).mono fun _ hω τ hτ ↦ (hω τ hτ).ge) (expectedReward_ne_bot _ _)

/-- **No other policy is as good.** Let `σ ≠ 0`, `δ > 0`, `K > 0`, `2 m K ≤ δ σ²` and `x > 0`. An
admissible dividend rate that reaches the greatest mean `(K / δ) (1 - exp (-β x))` is `K` at almost
all times before the firm is closed. -/
theorem dividend_ae_eq_full (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (hx : 0 < x)
    (h : 2 * m * K ≤ δ * σ ^ 2) {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    (ha : (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) a X)
    (hopt : ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X
      = (K / δ * (1 - Real.exp (-(decayRate m σ K δ * x))) : ℝ)) :
    ∀ᵐ p ∂(timeMeasure.prod μ).restrict ((dividendProblem m σ K).activeSet 0 X),
      (a p.1 p.2 : ℝ) = K := by
  have hv := isStationarySupersolution_value hσ hδ hK h
  filter_upwards [hv.hamiltonian_ae_eq ha (fun _ ↦ hBc) hx
    (ha.isTransversal_discount hx hδ hv.continuousOn (abs_value_le hσ hδ hK.le)).1 hopt,
    ae_restrict_mem ha.measurableSet_activeSet] with p h1 hp
  have hy := ControlProblem.mem_domain_of_mem_activeSet hp
  have h2 := sub_hamiltonian_value (m := m) hσ hδ K p.1 hy (a p.1 p.2)
  rw [h1, sub_self] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_right (one_sub_pos hσ hδ hK h hy).ne'
  linarith

/-- **Dividends that may never be cut.** The owners promise that the dividend rate never falls. It
is between `0` and `K > 0`, and at least `c ≤ K`. Let `σ ≠ 0`, `δ > 0` and `2 m K ≤ δ σ²`, and let
the surplus be `x > 0` at the start. Paying `K` from the start is worth
`(K / δ) (1 - exp (-γ x))`, where `γ > 0` solves `σ² γ² / 2 = (m - K) γ + δ`. This is the greatest
mean of the discounted dividends up to the closure among all such predictable rates that almost
surely never decrease. It does not depend on `c`. -/
theorem isGreatest_dividends_of_monotone (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (hx : 0 < x)
    (h : 2 * m * K ≤ δ * σ ^ 2) {c γ : ℝ} (hc : c ≤ K) (hγ : 0 < γ)
    (hγ' : σ ^ 2 / 2 * γ ^ 2 = (m - K) * γ + δ) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 (fun _ _ ↦ ⟨K, hK.le, le_rfl⟩)
        (rateSurplus m σ K x B) = ((K / δ * (1 - Real.exp (-(γ * x))) : ℝ) : EReal) ∧
      IsGreatest {r | ∃ a X, (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ (∀ t ω, c ≤ a t ω) ∧ (∀ᵐ ω ∂μ, Monotone fun t ↦ a t ω) ∧
        r = ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X}
      ((K / δ * (1 - Real.exp (-(γ * x))) : ℝ) : EReal) := by
  rw [eq_decayRate m K hσ hδ hγ hγ']
  have hJ := expectedReward_const (m := m) hB hBc hσ hδ ⟨K, hK.le, le_rfl⟩ hx
  exact ⟨hJ, ⟨_, _, isPerpetualControl_const hB hBc _ hx.le, fun _ _ ↦ hc,
      ae_of_all _ fun _ ↦ monotone_const, hJ.symm⟩,
    fun _ ⟨a, X, ha, _, _, hr⟩ ↦ (isGreatest_dividends hB hBc hσ hδ hK hx h).2 ⟨a, X, ha, hr⟩⟩

/-- **The dividends are financed by the firm.** Let the filtration be complete. Under every
admissible dividend rate there is a predictable trading strategy in the earnings `m t + σ B_t` of
the firm such that, almost surely, at each time `t ≤ T` the dividends paid so far and before the
closure are at most the surplus `x` at the start plus its gains. In the proof the strategy holds the
earnings until the firm is closed. -/
theorem financesConsumption_dividends [ℱ.IsComplete μ] (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    (ha : (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) a X) (T : ℝ≥0) :
    FinancesConsumption ℱ μ (fun (_ : Unit) t ω ↦ m * t + σ * B t ω) T x fun t ω ↦
      ∫ s in Ioc 0 t, (dividendProblem m σ K).runningReward 0 a X (s, ω) ∂timeMeasure := by
  have hT := ha T
  set P := (dividendProblem m σ K).withHorizon T
  have hτ : IsStop ℱ (P.exit X) := hT.isStop_exit
  obtain ⟨b, hb, hbσ, hX⟩ := hT.equation
  have h1 : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hσ := h1.const_mul σ
  refine ⟨_, _, (isVectorIntegral_single
    (fun _ ↦ isIntegrator_drift_brownian hB hBc m σ) ()).stoppedProcess hτ.isStoppingTime, ?_⟩
  -- up to the closure the loading `b` is `σ`, so its integral is `σ (B - B₀)`
  have hcut : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      stopFactor (P.exit X) (s, ω) * (σ * 1) = stopFactor (P.exit X) (s, ω) * b () () s ω := by
    filter_upwards [hbσ] with ω h
    rw [ae_restrict_iff' measurableSet_Ioc] at h
    refine (ae_restrict_iff' measurableSet_Ioc).2 (h.mono fun s h hs ↦ ?_)
    rw [stopFactor_apply]
    split_ifs with hse
    · rw [h ⟨hs.1, hse⟩ () (), mul_one]
      rfl
    · simp
  filter_upwards [hX, hT.mem_states, hT.integrableOn_running,
    localItoMod_stop hB hBc (hb () ()) (hσ.stopFactor_mul hτ) hτ hcut,
    localItoMod_stop hB hBc hσ (hσ.stopFactor_mul hτ) hτ (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦
      rfl), localItoMod_const_mul hB hBc σ h1 hσ, localItoMod_one hB hBc h1]
    with ω hX hmem hint hI hJ hc h1 t ht
  set u := min t (P.exit X ω) with hu
  have hut : u ≤ T := (min_le_left _ _).trans ht
  have hIto {s : ℝ≥0} (hs : s ≤ T) (hse : s ≤ P.exit X ω) :
      localItoMod hB (hb () ()) s ω = σ * (B s ω - B 0 ω) := by
    have h2 := (hI s hs).symm.trans (hJ s hs)
    rwa [min_eq_left hse, hc s hs, h1 s hs] at h2
  have h0 : 0 ≤ X () u ω := by
    rcases (min_le_right t (P.exit X ω)).lt_or_eq with h | h
    · exact (ControlProblem.mem_domain_of_lt_exit h : 0 < X () u ω).le
    · rw [hu, h]
      exact hmem
  have hai : IntegrableOn (fun s ↦ (a s ω : ℝ)) (Ioc 0 u) timeMeasure :=
    hint.mono_set (Ioc_subset_Ioc_right (min_le_right _ _))
  have hXu := hX u zero_le (min_le_right _ _) ()
  rw [Fintype.sum_unique, PUnit.default_eq_unit, hIto hut (min_le_right _ _),
    hIto zero_le zero_le] at hXu
  have hdr : ∫ s in Ioc 0 u, P.drift () s (fun k ↦ X k s ω) (a s ω) ∂timeMeasure
      = m * u - ∫ s in Ioc 0 u, (a s ω : ℝ) ∂timeMeasure := by
    change ∫ s in Ioc 0 u, (m - a s ω) ∂timeMeasure = _
    rw [integral_sub (integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
      hai, setIntegral_const, measureReal_def, timeMeasure_Ioc]
    simp [mul_comm]
  have hle : ∫ s in Ioc 0 t, (dividendProblem m σ K).runningReward 0 a X (s, ω) ∂timeMeasure
      ≤ ∫ s in Ioc 0 u, (a s ω : ℝ) ∂timeMeasure := by
    have e : Ioc 0 t ∩ Ioc 0 u = Ioc 0 u :=
      inter_eq_right.2 (Ioc_subset_Ioc_right (min_le_left _ _))
    rw [← e, ← setIntegral_indicator measurableSet_Ioc]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun s ↦ indicator_nonneg (fun p _ ↦ (a p.1 p.2).2.1) _)
      (((integrable_indicator_iff measurableSet_Ioc).2 hai).integrableOn)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    by_cases hp : (s, ω) ∈ (dividendProblem m σ K).activeSet 0 X
    · have hsu : s ∈ Ioc 0 u := by
        refine ⟨hs.1, le_min hs.2 (WithTop.coe_le_coe.1 ?_)⟩
        rw [ControlProblem.exit, coe_exitCap]
        exact le_min (WithTop.coe_le_coe.2 (hs.2.trans ht)) hp.2.le
      simp only [ControlProblem.runningReward, indicator_of_mem hp, indicator_of_mem hsu]
      exact le_rfl
    · simp only [ControlProblem.runningReward, indicator_of_notMem hp]
      exact indicator_nonneg (fun s _ ↦ (a s ω).2.1) _
  rw [stoppedProcess_coe]
  simp only [NNReal.coe_zero, mul_zero, zero_add]
  rw [← hu]
  linarith

end MathFinLib.CappedDividends
