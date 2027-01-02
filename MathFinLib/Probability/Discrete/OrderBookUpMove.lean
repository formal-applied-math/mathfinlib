/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Laws.ProductShift
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The walk of the two best queues of an order book

Let the numbers of orders at the best bid and at the best ask move by one order at a time, each of
the four moves having probability `1/4`. So the pair of queues is the simple random walk on `ℤ²`.
The walk starts from `(n, p)`, and the next price move is up if the ask queue, the second
coordinate, is empty before the bid queue is. This module proves that the probability of this is
`(1/π) ∫₀^π (2 - cos t - √((2 - cos t)² - 1))^p sin(nt) cos(t/2) / sin(t/2) dt`.

Both sides are harmonic for the walk at `n, p ≥ 1`, are `1` at `p = 0`, `n ≥ 1` and `0` at `n = 0`,
`p ≥ 1`. The probability is harmonic by the decomposition at the first step. For the integral, the
base `ρ` of the power satisfies `ρ² + 1 = (4 - 2 cos t) ρ`, and
`sin((n+1)t) + sin((n-1)t) = 2 cos t sin(nt)`. The probability is at most `1`, and the integral is
at most a constant times `√n`. A harmonic function which vanishes on both axes and grows no faster
than this is `0`: the function `ε n p` is harmonic too, and is larger on the far sides of a large
square, so by the maximum principle it is larger inside the square, for every `ε > 0`.

`Probability/Jumps/OrderBookQueues` proves that the probability is the same for orders which arrive
in continuous time as four independent Poisson processes of one rate.

## Main definitions

* `MathFinLib.orderBookStepLaw`: the uniform law on the four moves of the two queues.
* `MathFinLib.orderBookWalk`: the two queues after `k` moves.
* `MathFinLib.orderBookUpEvent`: the ask queue is empty before the bid queue is.
* `MathFinLib.orderBookUpProb`: the probability of this event for independent moves.
* `MathFinLib.orderBookUpIntegral`: the integral.

## Main results

* `MathFinLib.orderBookUpProb_harmonic`: the decomposition at the first step.
* `MathFinLib.orderBookUpIntegral_harmonic`: the integral satisfies the same equation.
* `MathFinLib.nonpos_of_harmonic_quarterPlane`: the maximum principle which gives uniqueness.
* `MathFinLib.orderBookUpProb_eq_integral`: the probability is the integral.

## References

* [R. Cont and A. de Larrard,
  *Price dynamics in a Markovian limit order market*][ContDeLarrard2013], Proposition 2

## Tags

limit order book, random walk, quarter plane, discrete harmonic function, Dirichlet problem,
maximum principle, MSC 60G50, MSC 91G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open Real (sin cos pi_pos)
open scoped ENNReal Real

/-! ### The walk -/

/-- The uniform law on the four moves of the two queues: one order more or one order less, at the
bid (the first coordinate) or at the ask (the second). -/
noncomputable def orderBookStepLaw : Measure (ℤ × ℤ) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (1, 0) + Measure.dirac (-1, 0)
    + Measure.dirac (0, 1) + Measure.dirac (0, -1))

instance : IsProbabilityMeasure orderBookStepLaw where
  measure_univ := by
    simp only [orderBookStepLaw, smul_apply, add_apply, measure_univ, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The two queues after the first `k` of the moves `y`, started from `s`. -/
def orderBookWalk (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  s + ∑ j ∈ Finset.range k, y j

lemma orderBookWalk_zero (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : orderBookWalk s y 0 = s := by
  simp [orderBookWalk]

lemma orderBookWalk_succ (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) :
    orderBookWalk s y (k + 1) = orderBookWalk s y k + y k := by
  simp only [orderBookWalk, Finset.sum_range_succ, add_assoc]

private lemma orderBookWalk_shift (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) :
    orderBookWalk (s + y 0) (fun m ↦ y (m + 1)) k = orderBookWalk s y (k + 1) := by
  simp only [orderBookWalk, Finset.sum_range_succ', add_assoc, add_comm (y 0)]

/-- **The price moves up**: at some step the ask queue is empty, and before that step neither queue
was empty. A move changes one queue only, so the two queues are not empty at the same step unless
they start so. -/
def orderBookUpEvent (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : Prop :=
  ∃ k, (orderBookWalk s y k).2 = 0
    ∧ ∀ j < k, (orderBookWalk s y j).1 ≠ 0 ∧ (orderBookWalk s y j).2 ≠ 0

private lemma measurableSet_orderBookUpEvent_prod :
    MeasurableSet {z : (ℤ × ℤ) × (ℕ → ℤ × ℤ) | orderBookUpEvent z.1 z.2} := by
  have hw (k : ℕ) : Measurable fun z : (ℤ × ℤ) × (ℕ → ℤ × ℤ) ↦ orderBookWalk z.1 z.2 k := by
    unfold orderBookWalk
    fun_prop
  simp only [orderBookUpEvent, ofPred_exists, ofPred_and, ofPred_forall]
  exact .iUnion fun k ↦ ((hw k).snd (measurableSet_singleton 0)).inter <| .iInter fun j ↦
    .iInter fun _ ↦ ((hw j).fst (measurableSet_singleton 0).compl).inter
      ((hw j).snd (measurableSet_singleton 0).compl)

/-- The event that the price moves up is measurable. -/
lemma measurableSet_orderBookUpEvent (s : ℤ × ℤ) : MeasurableSet {y | orderBookUpEvent s y} :=
  measurable_prodMk_left measurableSet_orderBookUpEvent_prod

private lemma orderBookUpEvent_shift {s : ℤ × ℤ} (h1 : s.1 ≠ 0) (h2 : s.2 ≠ 0)
    (y : ℕ → ℤ × ℤ) :
    orderBookUpEvent s y ↔ orderBookUpEvent (s + y 0) fun m ↦ y (m + 1) := by
  simp only [orderBookUpEvent, orderBookWalk_shift]
  constructor
  · rintro ⟨_ | k, hk, h⟩
    · exact absurd (by rwa [orderBookWalk_zero] at hk) h2
    · exact ⟨k, hk, fun j hj ↦ h (j + 1) (by lia)⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨k + 1, hk, fun j hj ↦ ?_⟩
    cases j with
    | zero => rw [orderBookWalk_zero]; exact ⟨h1, h2⟩
    | succ j => exact h j (by lia)

/-- The probability that the price moves up when the queues start from `s` and the moves are
independent with the law `orderBookStepLaw`. -/
noncomputable def orderBookUpProb (s : ℤ × ℤ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ orderBookStepLaw).real {y | orderBookUpEvent s y}

/-- If the ask queue is empty at the start the event has happened. -/
lemma orderBookUpProb_ask_zero (n : ℤ) : orderBookUpProb (n, 0) = 1 := by
  have h : {y | orderBookUpEvent (n, 0) y} = univ :=
    eq_univ_of_forall fun y ↦ ⟨0, by simp [orderBookWalk_zero]⟩
  simp [orderBookUpProb, h]

/-- If only the bid queue is empty at the start the event cannot happen. -/
lemma orderBookUpProb_bid_zero {p : ℤ} (hp : p ≠ 0) : orderBookUpProb (0, p) = 0 := by
  have h : {y | orderBookUpEvent (0, p) y} = ∅ := by
    refine eq_empty_of_forall_notMem fun y ↦ ?_
    rintro ⟨_ | k, hk, h⟩
    · exact hp (by simpa [orderBookWalk_zero] using hk)
    · exact (h 0 (by lia)).1 (by simp [orderBookWalk_zero])
  simp [orderBookUpProb, h]

/-- **The first step**: from two queues which are not empty, the probability that the price moves up
is the mean of the probabilities from the four neighbours. -/
theorem orderBookUpProb_harmonic {n p : ℤ} (hn : n ≠ 0) (hp : p ≠ 0) :
    orderBookUpProb (n + 1, p) + orderBookUpProb (n - 1, p) + orderBookUpProb (n, p + 1)
      + orderBookUpProb (n, p - 1) = 4 * orderBookUpProb (n, p) := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ orderBookStepLaw with hQ
  set S : Set ((ℤ × ℤ) × (ℕ → ℤ × ℤ)) := {z | orderBookUpEvent ((n, p) + z.1) z.2}
  have hS : MeasurableSet S := by
    have h : Measurable fun z : (ℤ × ℤ) × (ℕ → ℤ × ℤ) ↦ ((n, p) + z.1, z.2) := by fun_prop
    exact h measurableSet_orderBookUpEvent_prod
  have hpre : {y | orderBookUpEvent (n, p) y} = (fun y ↦ (y 0, fun m ↦ y (m + 1))) ⁻¹' S :=
    ext fun y ↦ orderBookUpEvent_shift hn hp y
  have hint (a : ℤ × ℤ) : Integrable (fun a ↦ orderBookUpProb ((n, p) + a)) (Measure.dirac a) :=
    integrable_dirac (by simp)
  have key : orderBookUpProb (n, p) = ∫ a, orderBookUpProb ((n, p) + a) ∂orderBookStepLaw := by
    rw [orderBookUpProb, measureReal_def, hpre, ← Measure.map_apply (by fun_prop) hS,
      infinitePi_map_head_tail, Measure.prod_apply hS, ← integral_toReal
        (measurable_measure_prodMk_left hS).aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]
    rfl
  rw [key, orderBookStepLaw, integral_smul_measure, integral_add_measure
    (((hint _).add_measure (hint _)).add_measure (hint _)) (hint _), integral_add_measure
    ((hint _).add_measure (hint _)) (hint _), integral_add_measure (hint _) (hint _)]
  simp [sub_eq_add_neg]

/-! ### The integral -/

/-- The base of the power in the integral, `2 - cos t - √((2 - cos t)² - 1)`. -/
private noncomputable def upBase (t : ℝ) : ℝ := 2 - cos t - √((2 - cos t) ^ 2 - 1)

/-- The trigonometric factor `sin(nt) cos(t/2) / sin(t/2)`. -/
private noncomputable def upKernel (n : ℕ) (t : ℝ) : ℝ := sin (n * t) * cos (t / 2) / sin (t / 2)

/-- **The integral of Cont and de Larrard**,
`(1/π) ∫₀^π (2 - cos t - √((2 - cos t)² - 1))^p sin(nt) cos(t/2) / sin(t/2) dt`. -/
noncomputable def orderBookUpIntegral (n p : ℕ) : ℝ :=
  1 / π * ∫ t in (0 : ℝ)..π,
    (2 - cos t - √((2 - cos t) ^ 2 - 1)) ^ p * (sin (n * t) * cos (t / 2) / sin (t / 2))

private lemma orderBookUpIntegral_eq (n p : ℕ) :
    orderBookUpIntegral n p = 1 / π * ∫ t in (0 : ℝ)..π, upBase t ^ p * upKernel n t := rfl

private lemma upBase_sq_add_one (t : ℝ) : upBase t ^ 2 + 1 = (4 - 2 * cos t) * upBase t := by
  have h : 0 ≤ (2 - cos t) ^ 2 - 1 := by nlinarith [Real.cos_le_one t]
  rw [upBase]
  linear_combination Real.sq_sqrt h

private lemma upBase_mem_Icc (t : ℝ) : upBase t ∈ Icc 0 1 := by
  have h1 := Real.cos_le_one t
  constructor
  · refine sub_nonneg.2 (Real.sqrt_le_iff.2 ⟨by linarith, by linarith⟩)
  · have : 1 - cos t ≤ √((2 - cos t) ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [upBase]
    linarith

private lemma continuous_upBase : Continuous upBase := by
  unfold upBase
  fun_prop

private lemma upKernel_zero : upKernel 0 = 0 := by
  ext t
  simp [upKernel]

private lemma upKernel_succ (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    upKernel (n + 1) t = upKernel n t + (cos ((n + 1 : ℕ) * t) + cos (n * t)) := by
  have h : sin (t / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.1, ht.2])).ne'
  have h2 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← Real.sin_two_mul]; ring_nf
  have h3 : cos t = 2 * cos (t / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have h4 := Real.sin_sq_add_cos_sq (t / 2)
  rw [upKernel, upKernel, div_eq_iff h, add_mul, div_mul_cancel₀ _ h]
  push_cast
  rw [add_mul, one_mul, Real.sin_add, Real.cos_add, h2, h3]
  linear_combination 2 * sin (n * t) * cos (t / 2) * h4

private lemma intervalIntegrable_upKernel (n : ℕ) :
    IntervalIntegrable (upKernel n) volume 0 π := by
  induction n with
  | zero =>
    rw [upKernel_zero]
    exact intervalIntegrable_const
  | succ n ih =>
    refine (intervalIntegrable_congr fun t ht ↦ ?_).2 (ih.add
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦
        cos ((n + 1 : ℕ) * t) + cos (n * t)) 0 π))
    exact upKernel_succ n (by rwa [uIoc_of_le pi_pos.le] at ht)

private lemma integral_upKernel (n : ℕ) : ∫ t in (0 : ℝ)..π, upKernel (n + 1) t = π := by
  have hc (k : ℕ) : IntervalIntegrable (fun t ↦ cos (k * t)) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) 0 π
  have h0 (k : ℕ) : ∫ t in (0 : ℝ)..π, cos ((k + 1 : ℕ) * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ cos t) (Nat.cast_ne_zero.2 k.succ_ne_zero),
      integral_cos, Real.sin_nat_mul_pi]
    simp
  have h (n : ℕ) : ∫ t in (0 : ℝ)..π, upKernel (n + 1) t
      = (∫ t in (0 : ℝ)..π, upKernel n t) + ∫ t in (0 : ℝ)..π, cos (n * t) := by
    rw [intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦
        upKernel_succ n (by rwa [uIoc_of_le pi_pos.le] at ht)),
      intervalIntegral.integral_add (intervalIntegrable_upKernel n) ((hc _).add (hc _)),
      intervalIntegral.integral_add (hc _) (hc _), h0, zero_add]
  induction n with
  | zero => simp [h, upKernel_zero]
  | succ n ih => rw [h, ih, h0, add_zero]

/-- With an empty ask queue the integral is `1`. -/
lemma orderBookUpIntegral_ask_zero (n : ℕ) : orderBookUpIntegral (n + 1) 0 = 1 := by
  simp only [orderBookUpIntegral_eq, pow_zero, one_mul, integral_upKernel]
  field_simp

/-- With an empty bid queue the integral is `0`. -/
lemma orderBookUpIntegral_bid_zero (p : ℕ) : orderBookUpIntegral 0 p = 0 := by
  simp [orderBookUpIntegral]

/-- **The integral is harmonic** for the walk of the two queues. -/
theorem orderBookUpIntegral_harmonic (n p : ℕ) :
    orderBookUpIntegral (n + 2) (p + 1) + orderBookUpIntegral n (p + 1)
      + orderBookUpIntegral (n + 1) (p + 2) + orderBookUpIntegral (n + 1) p
      = 4 * orderBookUpIntegral (n + 1) (p + 1) := by
  have hi (n p : ℕ) : IntervalIntegrable (fun t ↦ upBase t ^ p * upKernel n t) volume 0 π :=
    (intervalIntegrable_upKernel n).continuousOn_mul (continuous_upBase.pow p).continuousOn
  simp only [orderBookUpIntegral_eq]
  rw [← mul_add, ← mul_add, ← mul_add, ← intervalIntegral.integral_add (hi _ _) (hi _ _),
    ← intervalIntegral.integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    ← intervalIntegral.integral_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _),
    mul_left_comm, ← intervalIntegral.integral_const_mul 4]
  refine congrArg (1 / π * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hsin : sin ((n + 2 : ℕ) * t) + sin (n * t) = 2 * cos t * sin ((n + 1 : ℕ) * t) := by
    have h1 : ((n + 2 : ℕ) : ℝ) * t = (n + 1 : ℕ) * t + t := by push_cast; ring
    have h2 : (n : ℝ) * t = (n + 1 : ℕ) * t - t := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  simp only [upKernel]
  linear_combination upBase t ^ (p + 1) * (cos (t / 2) / sin (t / 2)) * hsin
    + upBase t ^ p * (sin ((n + 1 : ℕ) * t) * cos (t / 2) / sin (t / 2)) * upBase_sq_add_one t

private lemma abs_upKernel_le (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    |upKernel n t| ≤ √n * (π * t ^ (-(1 / 2) : ℝ)) := by
  have hs : 0 < sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.1, ht.2])
  have h1 : |sin (n * t)| ≤ √n * √t := by
    rw [← Real.sqrt_mul n.cast_nonneg]
    refine Real.abs_le_sqrt ?_
    have h0 : (0 : ℝ) ≤ n * t := mul_nonneg n.cast_nonneg ht.1.le
    calc sin (n * t) ^ 2 = |sin (n * t)| * |sin (n * t)| := by rw [← sq, sq_abs]
      _ ≤ |n * t| * 1 := mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _) (abs_nonneg _)
          (abs_nonneg _)
      _ = n * t := by rw [mul_one, abs_of_nonneg h0]
  have h2 : cos (t / 2) / sin (t / 2) ≤ π / t := by
    rw [div_le_div_iff₀ hs ht.1]
    have h := Real.mul_le_sin (x := t / 2) (by linarith [ht.1]) (by linarith [ht.2])
    have h3 : t ≤ π * sin (t / 2) := by
      calc t = π * (2 / π * (t / 2)) := by field_simp
        _ ≤ π * sin (t / 2) := by gcongr
    nlinarith [Real.cos_le_one (t / 2), ht.1]
  have h3 : 0 ≤ cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  have h4 : t ^ (-(1 / 2) : ℝ) = √t / t := by
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, Real.sqrt_div_self', one_div]
  rw [upKernel, mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg h3 hs.le), h4]
  calc |sin (n * t)| * (cos (t / 2) / sin (t / 2)) ≤ √n * √t * (π / t) := by gcongr
    _ = √n * (π * (√t / t)) := by ring

/-- The integral grows at most like the root of the bid queue. -/
private lemma exists_abs_orderBookUpIntegral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n p : ℕ, |orderBookUpIntegral n p| ≤ C * √n := by
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..π, π * t ^ (-(1 / 2) : ℝ) :=
    intervalIntegral.integral_nonneg pi_pos.le fun t ht ↦
      mul_nonneg pi_pos.le (Real.rpow_nonneg ht.1 _)
  refine ⟨1 / π * ∫ t in (0 : ℝ)..π, π * t ^ (-(1 / 2) : ℝ), by positivity, fun n p ↦ ?_⟩
  have hg : IntervalIntegrable (fun t : ℝ ↦ √n * (π * t ^ (-(1 / 2) : ℝ))) volume 0 π :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).const_mul _
  have h := intervalIntegral.norm_integral_le_of_norm_le pi_pos.le
    (f := fun t ↦ upBase t ^ p * upKernel n t) (.of_forall fun t ht ↦ ?_) hg
  · rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h
    rw [orderBookUpIntegral_eq, abs_mul, abs_of_pos (by positivity), mul_assoc, mul_comm _ (√_)]
    gcongr
  · obtain ⟨h0, h1⟩ := upBase_mem_Icc t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans (abs_upKernel_le n ht)

/-! ### Uniqueness -/

/-- **A maximum principle in the quarter plane**: a function which is harmonic for the simple random
walk inside the quarter plane, vanishes on the two axes and is at most `C (1 + √n)` at `(n, p)` is
nowhere positive. -/
theorem nonpos_of_harmonic_quarterPlane {D : ℕ → ℕ → ℝ} {C : ℝ}
    (harm : ∀ n p, D (n + 2) (p + 1) + D n (p + 1) + D (n + 1) (p + 2) + D (n + 1) p
      = 4 * D (n + 1) (p + 1))
    (h1 : ∀ p, D 0 p = 0) (h2 : ∀ n, D n 0 = 0) (hD : ∀ n p, D n p ≤ C * (1 + √n)) (n p : ℕ) :
    D n p ≤ 0 := by
  have hC : 0 ≤ C := by simpa [h1] using hD 0 0
  by_contra! hpos
  -- below the value at `(n, p)` there is a multiple of the harmonic function `n p`
  set ε := D n p / (n * p + 1)
  have hε : 0 < ε := by positivity
  set S : ℕ × ℕ → ℝ := fun x ↦ D x.1 x.2 - ε * (x.1 * x.2)
  have hS : 0 < S (n, p) := by
    have h : ε * (n * p + 1) = D n p := div_mul_cancel₀ _ (by positivity)
    simp only [S]
    linarith
  -- a square with the side `m ^ 2`, on whose far sides the multiple is larger
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max n p) (max 1 (2 * C / ε)) : ℝ)
  simp only [max_le_iff] at hm
  obtain ⟨⟨hnm, hpm⟩, h1m, hCm⟩ := hm
  have hside {k : ℕ} (hk : k ≤ m ^ 2) : C * (1 + √k) ≤ ε * m ^ 2 := by
    have h3 : √k ≤ m := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast hk⟩
    have h4 : 2 * C ≤ m * ε := (div_le_iff₀ hε).1 hCm
    calc C * (1 + √k) ≤ C * (m + m) := by gcongr
      _ = 2 * C * m := by ring
      _ ≤ m * ε * m := by gcongr
      _ = ε * m ^ 2 := by ring
  set B : Finset (ℕ × ℕ) := Finset.range (m ^ 2 + 1) ×ˢ Finset.range (m ^ 2 + 1)
  have hB {x : ℕ × ℕ} : x ∈ B ↔ x.1 ≤ m ^ 2 ∧ x.2 ≤ m ^ 2 := by
    simp [B]
  have hmm {k : ℕ} (hk : (k : ℝ) ≤ m) : k ≤ m ^ 2 :=
    (Nat.cast_le.1 hk).trans (Nat.le_self_pow two_ne_zero m)
  have hnpB : (n, p) ∈ B := hB.2 ⟨hmm hnm, hmm hpm⟩
  -- among the points of the square with the largest value take one with the smallest `n`
  obtain ⟨q, hqB, hq⟩ := B.exists_max_image S ⟨_, hnpB⟩
  obtain ⟨⟨a, b⟩, habB, hab⟩ := (B.filter (S · = S q)).exists_min_image Prod.fst
    ⟨q, Finset.mem_filter.2 ⟨hqB, rfl⟩⟩
  rw [Finset.mem_filter] at habB
  obtain ⟨habB, habq⟩ := habB
  have hmax : ∀ x ∈ B, S x ≤ S (a, b) := fun x hx ↦ (hq x hx).trans_eq habq.symm
  have habpos : 0 < S (a, b) := hS.trans_le (hmax _ hnpB)
  obtain ⟨ha, hb⟩ := hB.1 habB
  dsimp only at ha hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [S, h2] at habpos
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [S, h1] at habpos
  have h1a : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (Nat.pos_of_ne_zero ha0)
  have h1b : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hb0)
  have hfar (h : a = m ^ 2 ∨ b = m ^ 2) : False := by
    have h3 : ε * m ^ 2 ≤ ε * (a * b) := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      rcases h with h | h
      · calc (m : ℝ) ^ 2 = a := by exact_mod_cast h.symm
          _ ≤ a * b := le_mul_of_one_le_right (by positivity) h1b
      · calc (m : ℝ) ^ 2 = b := by exact_mod_cast h.symm
          _ ≤ a * b := le_mul_of_one_le_left (by positivity) h1a
    exact absurd habpos (not_lt.2 (sub_nonpos.2 (((hD a b).trans (hside ha)).trans h3)))
  -- the point is inside the square, and its left neighbour has a smaller value
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
  have hi : i + 2 ≤ m ^ 2 := by
    have : i + 1 ≠ m ^ 2 := fun h ↦ hfar (.inl h)
    lia
  have hj : j + 2 ≤ m ^ 2 := by
    have : j + 1 ≠ m ^ 2 := fun h ↦ hfar (.inr h)
    lia
  have hleft : S (i, j + 1) < S (i + 1, j + 1) := by
    have hmem : (i, j + 1) ∈ B := hB.2 ⟨by dsimp only; lia, by dsimp only; lia⟩
    refine (hmax _ hmem).lt_of_ne fun h ↦ ?_
    have := hab _ (Finset.mem_filter.2 ⟨hmem, h.trans habq⟩)
    dsimp only at this
    lia
  have hright := hmax (i + 2, j + 1) (hB.2 ⟨hi, by dsimp only; lia⟩)
  have hup := hmax (i + 1, j + 2) (hB.2 ⟨by dsimp only; lia, hj⟩)
  have hdown := hmax (i + 1, j) (hB.2 ⟨by dsimp only; lia, by dsimp only; lia⟩)
  have h := harm i j
  simp only [S, Nat.succ_eq_add_one] at hleft hright hup hdown
  push_cast at hleft hright hup hdown
  linarith

/-- **The probability that the next price move is up** is the integral of Cont and de Larrard, when
the walk of the two queues starts from `n ≥ 1` orders at the bid and `p` orders at the ask. -/
theorem orderBookUpProb_eq_integral {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    orderBookUpProb (n, p) = orderBookUpIntegral n p := by
  obtain ⟨C, hC, hCle⟩ := exists_abs_orderBookUpIntegral_le
  -- at the corner `(0, 0)`, which no step reaches, the difference is set to `0`
  set D : ℕ → ℕ → ℝ := fun n p ↦
    if n = 0 then 0 else orderBookUpProb (n, p) - orderBookUpIntegral n p
  have hD0 (p : ℕ) : D 0 p = 0 := by simp [D]
  have hDs (n p : ℕ) :
      D (n + 1) p = orderBookUpProb ((n + 1 : ℕ), p) - orderBookUpIntegral (n + 1) p := by simp [D]
  have hDp (n p : ℕ) :
      D n (p + 1) = orderBookUpProb (n, (p + 1 : ℕ)) - orderBookUpIntegral n (p + 1) := by
    cases n with
    | zero =>
      rw [hD0, orderBookUpIntegral_bid_zero, Nat.cast_zero, orderBookUpProb_bid_zero (by lia),
        sub_zero]
    | succ n => exact hDs n _
  have hax (n : ℕ) : D n 0 = 0 := by
    cases n with
    | zero => exact hD0 0
    | succ n =>
      rw [hDs, Nat.cast_zero, orderBookUpProb_ask_zero, orderBookUpIntegral_ask_zero, sub_self]
  have harm (n p : ℕ) : D (n + 2) (p + 1) + D n (p + 1) + D (n + 1) (p + 2) + D (n + 1) p
      = 4 * D (n + 1) (p + 1) := by
    have h1 := orderBookUpProb_harmonic (n := (n + 1 : ℕ)) (p := (p + 1 : ℕ)) (by lia) (by lia)
    have h2 := orderBookUpIntegral_harmonic n p
    rw [hDs (n + 1), hDp n, hDs n, hDs n, hDs n]
    have e1 : ((n + 1 : ℕ) : ℤ) + 1 = (n + 1 + 1 : ℕ) := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    have e3 : ((p + 1 : ℕ) : ℤ) + 1 = (p + 2 : ℕ) := by push_cast; ring
    have e4 : ((p + 1 : ℕ) : ℤ) - 1 = p := by push_cast; ring
    rw [e1, e2, e3, e4] at h1
    linarith
  have hbound (n p : ℕ) : |D n p| ≤ (1 + C) * (1 + √n) := by
    have h0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    cases n with
    | zero => rw [hD0, abs_zero]; positivity
    | succ n =>
      have h1 : |orderBookUpProb ((n + 1 : ℕ), p)| ≤ 1 := by
        rw [orderBookUpProb, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      rw [hDs]
      refine (abs_sub _ _).trans ?_
      nlinarith [hCle (n + 1) p, mul_nonneg hC h0]
  have hle := nonpos_of_harmonic_quarterPlane harm hD0 hax
    (fun n p ↦ (le_abs_self _).trans (hbound n p)) n p
  have hge := nonpos_of_harmonic_quarterPlane (D := fun n p ↦ -D n p)
    (fun n p ↦ by linarith [harm n p]) (fun p ↦ by simp [hD0]) (fun n ↦ by simp [hax])
    (fun n p ↦ (neg_le_abs _).trans (hbound n p)) n p
  simp only [D, ite_eq_right hn] at hle hge
  linarith

end MathFinLib
