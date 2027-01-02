/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Process.Adapted

/-!
# De Finetti's dividend problem for a Brownian surplus

The surplus of a company is `x + μt + σW_t - D_t`, where `D` are the dividends paid so far.
Dividends are paid until ruin, the first time the surplus is negative, and discounted at the rate
`α > 0`. How should they be paid, if their expected discounted sum is to be as large as possible?

This module defines the problem and the formula of its answer. That the formula is the value, and
that a barrier strategy attains it, is proved in
`MathFinLib.Insurance.OptimalDividends.BrownianBarrier`.

* A strategy is the cumulated payment `D`: adapted, nondecreasing, right-continuous, zero before
  time `0`. A lump at time `0` is `D_0 > 0`, and lumps at later times are allowed.
* No payment exceeds the surplus, and nothing is paid after ruin. A company with the surplus `0` may
  still pay out the gains of the next moment. This is worth nothing for a Brownian surplus.
* The formula has the barrier `b* = log(r₂²/r₁²)/(r₁ - r₂) > 0`, where `r₂ < 0 < r₁` are the roots
  of `σ²r²/2 + μr = α`. Up to `b*` the value is the multiple `F` of `e^{r₁x} - e^{r₂x}` with slope
  `1` at `b*`, and above it grows at the rate `1`. Three facts about it are used for the
  optimality: `F' ≥ 1` everywhere, `F` is a combination of `e^{r₁x}` and `e^{r₂x}` above `b*` too,
  and `F(b*) = μ/α`.

## Main definitions

* `BrownianDividendModel`: the drift, the volatility and the discount rate.
* `BrownianDividendModel.Strategy`: dividend strategies adapted to a filtration.
* `BrownianDividendModel.Strategy.value`: the expected discounted dividends of a strategy.
* `BrownianDividendModel.value`: the supremum over all strategies.
* `BrownianDividendModel.barrier`, `BrownianDividendModel.barrierValue`: the barrier and the closed
  form of the value.

## Main results

* `BrownianDividendModel.barrier_pos`: the barrier is positive.
* `BrownianDividendModel.one_le_innerSlope`: the slope of `F` is at least `1`.
* `BrownianDividendModel.innerValue_barrier`: the value at the barrier is `μ/α`, the
  discounted drift for ever.
* `BrownianDividendModel.sub_le_barrierValue_sub`: one more unit of surplus is worth at least one.

## References

* [K. Lindensjö and F. Lindskog, *Optimal dividends and capital injection under dividend
  restrictions*][LindensjoLindskog2020], Theorem 3.1 and (2.5), (3.2), (3.3), without a restriction
  on the payments
* [M. Jeanblanc-Picqué and A. N. Shiryaev, *Optimization of the flow of
  dividends*][JeanblancShiryaev1995]
* [S. E. Shreve, J. P. Lehoczky and D. P. Gaver, *Optimal consumption for general diffusions with
  absorbing and reflecting barriers*][ShreveLehoczkyGaver1984]

## Tags

optimal dividends, de Finetti's problem, singular control, dividend barrier, ruin, MSC 91G05,
MSC 93E20, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace MathFinLib

/-- The data of de Finetti's problem for a Brownian surplus. -/
structure BrownianDividendModel where
  /-- The drift `μ` of the surplus. -/
  drift : ℝ
  /-- The volatility `σ` of the surplus. -/
  vol : ℝ
  /-- The discount rate `α`. -/
  discount : ℝ
  drift_pos : 0 < drift
  vol_pos : 0 < vol
  discount_pos : 0 < discount

namespace BrownianDividendModel

variable (M : BrownianDividendModel)

/-! ### The barrier and the value -/

/-- The positive root `r₁` of `σ²r²/2 + μr = α`. -/
noncomputable def posRoot : ℝ :=
  -(M.drift / M.vol ^ 2) + √(M.drift ^ 2 / M.vol ^ 4 + 2 * M.discount / M.vol ^ 2)

/-- The negative root `r₂` of `σ²r²/2 + μr = α`. -/
noncomputable def negRoot : ℝ :=
  -(M.drift / M.vol ^ 2) - √(M.drift ^ 2 / M.vol ^ 4 + 2 * M.discount / M.vol ^ 2)

private lemma abs_drift_lt_sqrt : M.drift / M.vol ^ 2
    < √(M.drift ^ 2 / M.vol ^ 4 + 2 * M.discount / M.vol ^ 2) := by
  have hσ := M.vol_pos
  have hα := M.discount_pos
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [div_pow, ← pow_mul]
  exact lt_add_of_pos_right _ (by positivity)

lemma posRoot_pos : 0 < M.posRoot := by
  have := M.abs_drift_lt_sqrt
  unfold posRoot; linarith

lemma negRoot_neg : M.negRoot < 0 := by
  have h := div_pos M.drift_pos (pow_pos M.vol_pos 2)
  have := M.abs_drift_lt_sqrt
  unfold negRoot; linarith

private lemma sq_sqrt_root : √(M.drift ^ 2 / M.vol ^ 4 + 2 * M.discount / M.vol ^ 2) ^ 2
    = M.drift ^ 2 / M.vol ^ 4 + 2 * M.discount / M.vol ^ 2 := by
  have hσ := M.vol_pos
  have hα := M.discount_pos
  exact Real.sq_sqrt (by positivity)

lemma posRoot_eq : M.vol ^ 2 * M.posRoot ^ 2 / 2 + M.drift * M.posRoot = M.discount := by
  have hσ := M.vol_pos.ne'
  have h := M.sq_sqrt_root
  unfold posRoot
  generalize √_ = q at h ⊢
  rw [show M.vol ^ 2 * (-(M.drift / M.vol ^ 2) + q) ^ 2 / 2
      + M.drift * (-(M.drift / M.vol ^ 2) + q)
    = M.vol ^ 2 * q ^ 2 / 2 - M.drift ^ 2 / (2 * M.vol ^ 2) by field_simp; ring, h]
  field_simp
  ring

lemma negRoot_eq : M.vol ^ 2 * M.negRoot ^ 2 / 2 + M.drift * M.negRoot = M.discount := by
  have hσ := M.vol_pos.ne'
  have h := M.sq_sqrt_root
  unfold negRoot
  generalize √_ = q at h ⊢
  rw [show M.vol ^ 2 * (-(M.drift / M.vol ^ 2) - q) ^ 2 / 2
      + M.drift * (-(M.drift / M.vol ^ 2) - q)
    = M.vol ^ 2 * q ^ 2 / 2 - M.drift ^ 2 / (2 * M.vol ^ 2) by field_simp; ring, h]
  field_simp
  ring

/-- The barrier `b* = log(r₂²/r₁²) / (r₁ - r₂)`. -/
noncomputable def barrier : ℝ :=
  Real.log (M.negRoot ^ 2 / M.posRoot ^ 2) / (M.posRoot - M.negRoot)

lemma sub_root_pos : 0 < M.posRoot - M.negRoot := by
  linarith [M.posRoot_pos, M.negRoot_neg]

/-- **The barrier is positive**, because the drift is. -/
theorem barrier_pos : 0 < M.barrier := by
  have h1 := M.posRoot_pos
  have h2 := div_pos M.drift_pos (pow_pos M.vol_pos 2)
  refine div_pos (Real.log_pos ?_) M.sub_root_pos
  rw [one_lt_div (by positivity)]
  have : M.posRoot + M.negRoot = -(2 * (M.drift / M.vol ^ 2)) := by unfold posRoot negRoot; ring
  nlinarith

/-- The function `F(x) = (e^{r₁x} - e^{r₂x}) / (r₁e^{r₁b*} - r₂e^{r₂b*})`, which is the value below
the barrier. -/
noncomputable def innerValue (x : ℝ) : ℝ :=
  (Real.exp (M.posRoot * x) - Real.exp (M.negRoot * x))
    / (M.posRoot * Real.exp (M.posRoot * M.barrier) - M.negRoot * Real.exp (M.negRoot * M.barrier))

/-- The closed form of the value: `(e^{r₁x} - e^{r₂x}) / (r₁e^{r₁b*} - r₂e^{r₂b*})` up to the
barrier `b*`, and `μ/α + x - b*` above it. -/
noncomputable def barrierValue (x : ℝ) : ℝ :=
  if x ≤ M.barrier then M.innerValue x else M.drift / M.discount + x - M.barrier

/-- The denominator `r₁e^{r₁b*} - r₂e^{r₂b*}`. -/
noncomputable def innerDenom : ℝ :=
  M.posRoot * Real.exp (M.posRoot * M.barrier) - M.negRoot * Real.exp (M.negRoot * M.barrier)

lemma innerDenom_pos : 0 < M.innerDenom := by
  have h1 := mul_pos M.posRoot_pos (Real.exp_pos (M.posRoot * M.barrier))
  have h2 := mul_neg_of_neg_of_pos M.negRoot_neg (Real.exp_pos (M.negRoot * M.barrier))
  unfold innerDenom; linarith

/-- The second derivative of `F` vanishes at the barrier. -/
private lemma sq_root_mul_exp_barrier : M.posRoot ^ 2 * Real.exp (M.posRoot * M.barrier)
    = M.negRoot ^ 2 * Real.exp (M.negRoot * M.barrier) := by
  have h1 := M.posRoot_pos
  have h2 := M.negRoot_neg
  have h : Real.exp ((M.posRoot - M.negRoot) * M.barrier) = M.negRoot ^ 2 / M.posRoot ^ 2 := by
    rw [barrier, mul_div_cancel₀ _ M.sub_root_pos.ne', Real.exp_log]
    have := sq_pos_of_neg h2
    positivity
  rw [show M.posRoot * M.barrier = (M.posRoot - M.negRoot) * M.barrier + M.negRoot * M.barrier by
    ring, Real.exp_add, h]
  field_simp

lemma innerValue_zero : M.innerValue 0 = 0 := by simp [innerValue]

/-- At the barrier the value is the value `μ/α` of the drift paid for ever. -/
lemma innerValue_barrier : M.innerValue M.barrier = M.drift / M.discount := by
  have hd := M.innerDenom_pos
  have h := M.sq_root_mul_exp_barrier
  have h1 := M.posRoot_eq
  have h2 := M.negRoot_eq
  rw [innerValue, ← innerDenom, div_eq_div_iff hd.ne' M.discount_pos.ne', innerDenom]
  generalize Real.exp (M.posRoot * M.barrier) = E₁ at h ⊢
  generalize Real.exp (M.negRoot * M.barrier) = E₂ at h ⊢
  linear_combination (-E₁) * h1 + E₂ * h2 + M.vol ^ 2 / 2 * h

/-- The derivative of `F`. -/
noncomputable def innerSlope (x : ℝ) : ℝ :=
  (M.posRoot * Real.exp (M.posRoot * x) - M.negRoot * Real.exp (M.negRoot * x)) / M.innerDenom

lemma hasDerivAt_innerValue (x : ℝ) : HasDerivAt M.innerValue (M.innerSlope x) x := by
  have h (r : ℝ) : HasDerivAt (fun x ↦ Real.exp (r * x)) (r * Real.exp (r * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul r).exp
  exact ((h _).sub (h _)).div_const _

/-- The derivative of `F` is at least `1` everywhere. -/
lemma one_le_innerSlope (x : ℝ) : 1 ≤ M.innerSlope x := by
  rw [innerSlope, one_le_div M.innerDenom_pos, innerDenom]
  have h := M.sq_root_mul_exp_barrier
  have e (r : ℝ) : Real.exp (r * x)
      = Real.exp (r * M.barrier) * Real.exp (r * (x - M.barrier)) := by
    rw [← Real.exp_add]; ring_nf
  have a1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M.posRoot * (x - M.barrier)))
    (mul_pos M.posRoot_pos (Real.exp_pos (M.posRoot * M.barrier))).le
  have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M.negRoot * (x - M.barrier)))
    (mul_pos (neg_pos.2 M.negRoot_neg) (Real.exp_pos (M.negRoot * M.barrier))).le
  rw [e, e]
  linear_combination a1 + a2 - (x - M.barrier) * h

private lemma sub_le_innerValue_sub {u a : ℝ} (hua : u ≤ a) :
    a - u ≤ M.innerValue a - M.innerValue u := by
  have h := (convex_Icc u a).mul_sub_le_image_sub_of_le_deriv (f := M.innerValue) (C := 1)
    (fun x _ ↦ (M.hasDerivAt_innerValue x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (M.hasDerivAt_innerValue x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by rw [(M.hasDerivAt_innerValue x).deriv]; exact M.one_le_innerSlope x)
    u (left_mem_Icc.2 hua) a (right_mem_Icc.2 hua) hua
  linarith

lemma monotone_innerValue : Monotone M.innerValue := fun _ _ h ↦ by
  linarith [M.sub_le_innerValue_sub h]

lemma barrierValue_le_innerValue (x : ℝ) : M.barrierValue x ≤ M.innerValue x := by
  unfold barrierValue
  split_ifs with h
  · rfl
  · linarith [M.sub_le_innerValue_sub (not_le.1 h).le, M.innerValue_barrier]

lemma barrierValue_le_line (x : ℝ) :
    M.barrierValue x ≤ M.drift / M.discount + x - M.barrier := by
  unfold barrierValue
  split_ifs with h
  · linarith [M.sub_le_innerValue_sub h, M.innerValue_barrier]
  · rfl

/-- **One more unit of surplus is worth at least one.** -/
lemma sub_le_barrierValue_sub {u a : ℝ} (hua : u ≤ a) :
    a - u ≤ M.barrierValue a - M.barrierValue u := by
  by_cases ha : a ≤ M.barrier
  · rw [barrierValue, barrierValue, ite_eq_left ha, ite_eq_left (hua.trans ha)]
    exact M.sub_le_innerValue_sub hua
  · rw [barrierValue, ite_eq_right ha]
    linarith [M.barrierValue_le_line u]

lemma barrierValue_zero : M.barrierValue 0 = 0 := by
  rw [barrierValue, ite_eq_left M.barrier_pos.le, innerValue_zero]

lemma barrierValue_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.barrierValue x := by
  linarith [M.sub_le_barrierValue_sub hx, M.barrierValue_zero]

/-- Above the barrier the value is that of a lump payment down to the barrier. -/
lemma barrierValue_eq (x : ℝ) :
    M.barrierValue x = max (x - M.barrier) 0 + M.innerValue (x - max (x - M.barrier) 0) := by
  unfold barrierValue
  split_ifs with h
  · rw [max_eq_right (sub_nonpos.2 h)]; simp
  · rw [max_eq_left (sub_nonneg.2 (not_le.1 h).le), sub_sub_cancel, M.innerValue_barrier]; ring

lemma measurable_innerValue : Measurable M.innerValue := by unfold innerValue; fun_prop

lemma measurable_barrierValue : Measurable M.barrierValue :=
  Measurable.ite measurableSet_Iic M.measurable_innerValue (by fun_prop)

/-! ### Paths -/

/-- The surplus without dividends along the path `w`, `x + μt + σw_t`. -/
noncomputable def freeSurplus (x : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  x + M.drift * t + M.vol * w t

/-- The cumulated dividends `D` are admissible for the surplus `y` without dividends. Ruin is the
first time at which `y - D` is negative. -/
structure IsAdmissiblePath (y : ℝ≥0 → ℝ) (D : StieltjesFunction ℝ) : Prop where
  /-- No payment exceeds the surplus: as long as the surplus was not negative before time `t`, it is
  not negative at time `t`. -/
  covered : ∀ t : ℝ≥0, (∀ s < t, 0 ≤ y s - D s) → 0 ≤ y t - D t
  /-- Nothing is paid after ruin. -/
  frozen : ∀ s t : ℝ≥0, s ≤ t → y s - D s < 0 → D t = D s

/-! ### Strategies -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {x : ℝ}

/-- A dividend strategy for the surplus `x + μt + σW_t`, adapted to `𝓕`. -/
structure Strategy (M : BrownianDividendModel) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (x : ℝ) where
  /-- The dividends paid up to and including time `t`. They are nondecreasing and
  right-continuous. -/
  pay : Ω → StieltjesFunction ℝ
  /-- Nothing is paid before time `0`. A lump at time `0` is `pay ω 0 > 0`. -/
  pay_of_neg : ∀ ω, ∀ t < 0, pay ω t = 0
  /-- Payments depend only on the past. -/
  adapted : Adapted 𝓕 fun (t : ℝ≥0) ω ↦ pay ω t
  /-- No payment exceeds the surplus, and nothing is paid after ruin. This is asked where `W` starts
  at `0`, which is almost everywhere for a Brownian motion. -/
  admissible : ∀ ω, W 0 ω = 0 → IsAdmissiblePath (M.freeSurplus x (W · ω)) (pay ω)

variable {M}

/-- The expected discounted dividends of a strategy, `𝔼 ∫_{[0, ∞)} e^{-αs} dD_s`. As nothing is paid
after ruin, these are the dividends until ruin. -/
noncomputable def Strategy.value (L : M.Strategy 𝓕 W x) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure ∂P

variable (M) in
/-- The value of de Finetti's problem: the supremum of the expected discounted dividends. -/
noncomputable def value (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ) :
    ℝ≥0∞ := ⨆ L : M.Strategy 𝓕 W x, L.value P

/-- The surplus after dividends. -/
noncomputable def Strategy.surplus (L : M.Strategy 𝓕 W x) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.freeSurplus x (W · ω) t - L.pay ω t

end BrownianDividendModel

end MathFinLib
