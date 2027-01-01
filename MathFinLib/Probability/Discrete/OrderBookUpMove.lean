/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Laws.ProductShift
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Finset.Max

/-!
# The probability that the next order-book price move is up

In the balanced limit order book of Cont and de Larrard the best bid and ask queues are
independent birth and death chains: limit orders arrive at rate λ on each side, and market
orders together with cancellations remove orders at the same rate. The queues then jump one
step at a time, each of the four moves with probability 1/4, so between price changes the
book is the symmetric random walk on ℤ² started at `(n, p)`, the numbers of orders at the
bid and at the ask. The price moves up when the ask queue empties before the bid queue.

The probability of that event is the harmonic function
`φ(n, p) = (1/π) * ∫ (0..π) (2 - cos t - sqrt((2 - cos t)^2 - 1))^p * sin(n*t) * cos(t/2) / sin(t/2) dt`,
and this module proves it: the walk probability `orderBookUpProb` equals the integral
`orderBookUpProbForm`. The proof identifies both sides as solutions of the same boundary
problem and closes uniqueness with a discrete maximum principle: a bounded solution is
pinned down by its boundary values, because `v(n, p) = (n*p)^a` for `0 < a < 1` is positive,
superharmonic, and grows polynomially, so it dominates any solution of sub-polynomial growth
at infinity.

## Main definitions

* `MathFinLib.upMoveRho`: the base `2 - cos t - sqrt((2 - cos t)^2 - 1)` of the power in the
  integral.
* `MathFinLib.upMoveG`: the kernel `sin(n*t) * cos(t/2) / sin(t/2)`.
* `MathFinLib.orderBookUpProbForm n p`: the integral φ(n, p).
* `MathFinLib.orderBookStepLaw`: the uniform law on the four one-step moves of the two
  queues.
* `MathFinLib.orderBookUpProb n p`: the probability that the ask queue empties first, for the
  walk started at `(n, p)` with i.i.d. steps of law `orderBookStepLaw`.

## Main results

* `MathFinLib.upMoveRho_add_inv`: the base satisfies `r + r⁻¹ = 4 - 2 * cos t`, which makes
  `orderBookUpProbForm` harmonic.
* `MathFinLib.upMoveG_eq`: the kernel is the trigonometric polynomial
  `1 + ∑ cos(k*t) + ∑ cos(k*t)`; this evaluates its integral and bounds its size.
* `MathFinLib.orderBookUpProbForm_harmonic`: the integral is harmonic for the walk on the
  interior, with boundary values 1 on the bid axis and 0 on the ask axis.
* `MathFinLib.orderBookUpProb_harmonic`: the same for the walk probability, by the first-step
  decomposition.
* `MathFinLib.orderBookUpMove`: the probability of an up move is the integral.

## References

* [R. Cont, A. de Larrard, *Price dynamics in a Markovian limit order market*][ContDeLarrard2013],
  Prop. 2

## Tags

order book, limit order book, random walk, hitting probability, market microstructure,
MSC 60G50, MSC 91G80
-/

@[expose] public section

namespace MathFinLib

open Real MeasureTheory Measure ProbabilityTheory Set Filter
open scoped ENNReal

/-- The base of the power in the up-move integral: `2 - cos t - sqrt((2 - cos t)^2 - 1)`. -/
noncomputable def upMoveRho (t : ℝ) : ℝ := 2 - cos t - sqrt ((2 - cos t) ^ 2 - 1)

/-- The kernel of the up-move integral: `sin(n*t) * cos(t/2) / sin(t/2)`. -/
noncomputable def upMoveG (n : ℕ) (t : ℝ) : ℝ := sin (n * t) * cos (t / 2) / sin (t / 2)

lemma one_le_two_sub_cos (t : ℝ) : 1 ≤ 2 - cos t := by linarith [Real.cos_le_one t]

lemma two_sub_cos_sq_sub_ge_zero (t : ℝ) : 0 ≤ (2 - cos t) ^ 2 - 1 := by
  have h := one_le_two_sub_cos t
  nlinarith

/-- The base multiplies its algebraic conjugate to one. -/
lemma upMoveRho_mul_conj (t : ℝ) :
    upMoveRho t * (2 - cos t + sqrt ((2 - cos t) ^ 2 - 1)) = 1 := by
  unfold upMoveRho
  have : (2 - cos t - sqrt ((2 - cos t) ^ 2 - 1)) * (2 - cos t + sqrt ((2 - cos t) ^ 2 - 1))
      = (2 - cos t) ^ 2 - sqrt ((2 - cos t) ^ 2 - 1) ^ 2 := by ring
  rw [this, Real.sq_sqrt (two_sub_cos_sq_sub_ge_zero t)]
  ring

/-- The base is positive. -/
lemma upMoveRho_pos (t : ℝ) : 0 < upMoveRho t := by
  have hx : 0 < 2 - cos t + sqrt ((2 - cos t) ^ 2 - 1) := by
    have h1 := one_le_two_sub_cos t
    have h2 : 0 ≤ sqrt ((2 - cos t) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hr : upMoveRho t = 1 / (2 - cos t + sqrt ((2 - cos t) ^ 2 - 1)) :=
    (eq_div_iff hx.ne').2 (upMoveRho_mul_conj t)
  rw [hr]
  exact div_pos one_pos hx

/-- The base is at most one. -/
lemma upMoveRho_le_one (t : ℝ) : upMoveRho t ≤ 1 := by
  have hx : 0 < 2 - cos t + sqrt ((2 - cos t) ^ 2 - 1) := by
    have h1 := one_le_two_sub_cos t
    have h2 : 0 ≤ sqrt ((2 - cos t) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hr : upMoveRho t = 1 / (2 - cos t + sqrt ((2 - cos t) ^ 2 - 1)) :=
    (eq_div_iff hx.ne').2 (upMoveRho_mul_conj t)
  rw [hr]
  refine (div_le_one hx).2 ?_
  have h1 := one_le_two_sub_cos t
  have h2 : 0 ≤ sqrt ((2 - cos t) ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

/-- The base plus its inverse is `4 - 2 * cos t`. -/
lemma upMoveRho_add_inv (t : ℝ) : upMoveRho t + (upMoveRho t)⁻¹ = 4 - 2 * cos t := by
  unfold upMoveRho
  have hx : 2 - cos t - sqrt ((2 - cos t) ^ 2 - 1) ≠ 0 := (upMoveRho_pos t).ne'
  have key : (2 - cos t - sqrt ((2 - cos t) ^ 2 - 1))⁻¹
      = 2 - cos t + sqrt ((2 - cos t) ^ 2 - 1) :=
    (eq_inv_of_mul_eq_one_left
      (by rw [mul_comm]; exact upMoveRho_mul_conj t)).symm
  rw [key]
  ring

/-- `sin a * cos b` is the half-sum of the shifted sines. -/
private lemma sin_mul_cos (a b : ℝ) : sin a * cos b = (sin (a + b) + sin (a - b)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- The product-to-sum step in the Dirichlet-kernel identity. -/
private lemma upMoveG_step (n : ℕ) (t : ℝ) :
    sin ((n + 1) * t) * cos (t / 2) + sin (t / 2) * cos ((n + 2) * t)
      + sin (t / 2) * cos ((n + 1) * t)
      = sin ((n + 2) * t) * cos (t / 2) := by
  have e1 : sin ((n + 1) * t) * cos (t / 2)
      = (sin ((n + 1) * t + t / 2) + sin ((n + 1) * t - t / 2)) / 2 := sin_mul_cos _ _
  have e2 : sin (t / 2) * cos ((n + 2) * t)
      = (sin ((n + 1) * t + 3 * (t / 2)) - sin ((n + 1) * t + t / 2)) / 2 := by
    rw [sin_mul_cos, show t / 2 - (n + 2) * t = -((n + 2) * t - t / 2) by ring, Real.sin_neg]
    ring_nf
  have e3 : sin (t / 2) * cos ((n + 1) * t)
      = (sin ((n + 1) * t + t / 2) - sin ((n + 1) * t - t / 2)) / 2 := by
    rw [sin_mul_cos, show t / 2 - (n + 1) * t = -((n + 1) * t - t / 2) by ring, Real.sin_neg]
    ring_nf
  have e4 : sin ((n + 2) * t) * cos (t / 2)
      = (sin ((n + 1) * t + 3 * (t / 2)) + sin ((n + 1) * t + t / 2)) / 2 := by
    rw [sin_mul_cos]
    ring_nf
  rw [e1, e2, e3, e4]
  ring

/-- The kernel times the half-angle sine is the Dirichlet combination of cosines. -/
private lemma upMoveG_sum_mul_sin_half (n : ℕ) (t : ℝ) :
    sin (t / 2) * (1 + ∑ k ∈ Finset.range (n + 1), cos ((k + 1) * t)
        + ∑ k ∈ Finset.range n, cos ((k + 1) * t))
      = sin ((n + 1) * t) * cos (t / 2) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_zero]
    norm_num
    rw [mul_add, mul_one, sin_mul_cos (t / 2) t, sin_mul_cos t (t / 2),
      show t / 2 - t = -(t / 2) by ring, Real.sin_neg]
    ring_nf
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => cos (((k : ℝ) + 1) * t)) n,
      Finset.sum_range_succ (fun k => cos (((k : ℝ) + 1) * t)) (n + 1)]
    have hsplit : sin (t / 2) * (1 + (∑ k ∈ Finset.range (n + 1), cos ((k + 1) * t)
          + cos ((((n + 1 : ℕ) : ℝ) + 1) * t)) + (∑ k ∈ Finset.range n, cos ((k + 1) * t)
          + cos ((((n : ℕ) : ℝ) + 1) * t)))
        = sin (t / 2) * (1 + ∑ k ∈ Finset.range (n + 1), cos ((k + 1) * t)
            + ∑ k ∈ Finset.range n, cos ((k + 1) * t))
          + sin (t / 2) * cos ((((n + 1 : ℕ) : ℝ) + 1) * t)
          + sin (t / 2) * cos ((((n : ℕ) : ℝ) + 1) * t) := by ring
    rw [hsplit, ih,
      show ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℕ) : ℝ) + 2 from by push_cast; ring]
    exact upMoveG_step n t

/-- The kernel is a trigonometric polynomial, in the multiplied form. -/
private lemma upMoveG_sum_mul_sin_half' (n : ℕ) (t : ℝ) :
    sin ((n + 1) * t) * cos (t / 2)
      = (1 + ∑ k ∈ Finset.range (n + 1), cos ((k + 1) * t)
          + ∑ k ∈ Finset.range n, cos ((k + 1) * t)) * sin (t / 2) :=
  (upMoveG_sum_mul_sin_half n t).symm.trans (mul_comm _ _)

lemma upMoveG_zero (t : ℝ) : upMoveG 0 t = 0 := by
  unfold upMoveG
  simp

/-- The kernel is a trigonometric polynomial. -/
theorem upMoveG_eq_succ {m : ℕ} {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    upMoveG (m + 1) t
      = 1 + ∑ k ∈ Finset.range (m + 1), cos (((k : ℝ) + 1) * t)
        + ∑ k ∈ Finset.range m, cos (((k : ℝ) + 1) * t) := by
  unfold upMoveG
  rw [div_eq_iff ht, show ((m + 1 : ℕ) : ℝ) = ((m : ℕ) : ℝ) + 1 from by push_cast; ring]
  exact upMoveG_sum_mul_sin_half' m t

/-- The kernel is a trigonometric polynomial. -/
theorem upMoveG_eq {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    upMoveG n t
      = 1 + ∑ k ∈ Finset.range n, cos (((k : ℝ) + 1) * t)
        + ∑ k ∈ Finset.range (n - 1), cos (((k : ℝ) + 1) * t) := by
  have h := upMoveG_eq_succ (t := t) (m := n - 1) ht
  rw [show n - 1 + 1 = n from by omega] at h
  exact h

/-- The scaled cosine integral over `[0, π]` vanishes for a positive integer scale. -/
private lemma integral_cos_const_mul {k : ℕ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..π, cos ((k : ℝ) * t) = 0 := by
  have hc : ((k : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  simp only [mul_comm]
  rw [intervalIntegral.integral_comp_mul_right (fun t => Real.cos t) hc, integral_cos,
    mul_comm Real.pi ((k : ℝ)), Real.sin_nat_mul_pi, zero_mul, Real.sin_zero, sub_zero,
    smul_zero]

/-- The scaled cosine sum integrates to zero over `[0, π]`. -/
private lemma interval_integral_cos_range (m : ℕ) :
    ∫ t in (0 : ℝ)..π, ∑ k ∈ Finset.range m, cos (((k : ℝ) + 1) * t) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∫ t in (0 : ℝ)..π, ∑ k ∈ Finset.range (m + 1), cos (((k : ℝ) + 1) * t)
        = ∫ t in (0 : ℝ)..π, ∑ k ∈ Finset.range m, cos (((k : ℝ) + 1) * t)
          + cos (((m : ℝ) + 1) * t) := by
      simp only [Finset.sum_range_succ]
    have hsum : Continuous (fun t : ℝ => ∑ k ∈ Finset.range m, cos (((k : ℝ) + 1) * t)) :=
      continuous_multiset_sum (Finset.range m).val (fun k _ =>
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hcos : Continuous (fun t : ℝ => cos (((m : ℝ) + 1) * t)) := by fun_prop
    rw [hsplit, intervalIntegral.integral_add
      (hsum.intervalIntegrable 0 Real.pi)
      (hcos.intervalIntegrable 0 Real.pi),
      show ((m : ℝ) + 1) = (((m + 1 : ℕ) : ℝ)) from by push_cast; ring,
      ih, zero_add]
    exact integral_cos_const_mul (by omega : 0 < m + 1)

/-- The kernel integrates to π over `[0, π]`. -/
lemma integral_upMoveG {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..π, upMoveG n t = π := by
  have hcont : ∀ k : ℕ, Continuous (fun t : ℝ => cos (((k : ℝ) + 1) * t)) := fun k => by fun_prop
  have hsum : ∀ m : ℕ, Continuous (fun t : ℝ => ∑ k ∈ Finset.range m, cos (((k : ℝ) + 1) * t)) :=
    fun m => continuous_multiset_sum (Finset.range m).val (fun k _ => hcont k)
  have key : ∫ t in (0 : ℝ)..π, upMoveG n t
      = ∫ t in (0 : ℝ)..π,
        1 + ∑ k ∈ Finset.range n, cos (((k : ℝ) + 1) * t)
          + ∑ k ∈ Finset.range (n - 1), cos (((k : ℝ) + 1) * t) := by
    rw [intervalIntegral.integral_of_le (le_of_lt Real.pi_pos),
      intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht.1
    have htp : t ≤ π := ht.2
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hsin : 0 < sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h := upMoveG_eq_succ (t := t) (m := n - 1) (ne_of_gt hsin)
    rw [show n - 1 + 1 = n from by omega] at h
    exact h
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 π := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range n, cos (((k : ℝ) + 1) * t))
      volume 0 π := (hsum n).intervalIntegrable 0 Real.pi
  have h3 : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range (n - 1), cos (((k : ℝ) + 1) * t))
      volume 0 π := (hsum (n - 1)).intervalIntegrable 0 Real.pi
  rw [key, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, interval_integral_cos_range n,
    interval_integral_cos_range (n - 1)]
  simp


/-- The uniform law on the four one-step moves of the two queues: one limit order or one
market order together with one cancellation, at either quote. -/
noncomputable def orderBookStepLaw : Measure (ℤ × ℤ) :=
  ((1 / 4 : ℝ≥0∞)) • (Measure.dirac (1, 0) + Measure.dirac (-1, 0)
    + Measure.dirac (0, 1) + Measure.dirac (0, -1))

instance : IsProbabilityMeasure orderBookStepLaw := by
  have h : orderBookStepLaw Set.univ = 1 := by
    unfold orderBookStepLaw
    rw [smul_apply, add_apply, add_apply, add_apply]
    simp only [dirac_apply, Set.mem_univ, Set.indicator_of_mem]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  exact ⟨h⟩

/-- The position of the walk started at `s` after `k` i.i.d. steps of law
`orderBookStepLaw`. -/
def orderBookWalk (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  s + ∑ j ∈ Finset.range k, y j

private lemma orderBookWalk_succ (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) :
    orderBookWalk s y (k + 1) = orderBookWalk s y k + y k := by
  simp only [orderBookWalk, Finset.sum_range_succ, add_assoc]

private lemma orderBookWalk_shift (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ) :
    orderBookWalk (s + y 0) (fun m : ℕ => y (m + 1)) k = orderBookWalk s y (k + 1) := by
  induction k with
  | zero => simp [orderBookWalk]
  | succ k ih =>
    rw [orderBookWalk_succ, ih, orderBookWalk_succ s y (k + 1)]

private lemma measurable_orderBookWalk (s : ℤ × ℤ) (k : ℕ) :
    Measurable (fun y : ℕ → ℤ × ℤ => orderBookWalk s y k) := by
  induction k with
  | zero =>
    have : (fun y : ℕ → ℤ × ℤ => orderBookWalk s y 0) = fun _ => s := by
      funext y; simp [orderBookWalk]
    rw [this]
    exact measurable_const
  | succ k ih =>
    have h : (fun y : ℕ → ℤ × ℤ => orderBookWalk s y (k + 1))
        = fun y : ℕ → ℤ × ℤ => orderBookWalk s y k + y k := by
      funext y
      exact orderBookWalk_succ s y k
    rw [h]
    exact ih.add (measurable_pi_apply k)

/-- The event that the second coordinate of the walk reaches `0` while both coordinates have
been nonzero at every earlier date: the ask queue empties before the bid queue, so the price
moves up. -/
def orderBookUpEvent (s : ℤ × ℤ) (y : ℕ → ℤ × ℤ) : Prop :=
  ∃ k, (orderBookWalk s y k).2 = 0
    ∧ ∀ j < k, (orderBookWalk s y j).1 ≠ 0 ∧ (orderBookWalk s y j).2 ≠ 0

/-- The up-move event, pulled back along measurable data, is measurable. -/
private theorem measurableSet_orderBookUpEvent' {β : Type*} [MeasurableSpace β]
    (f : β → ℤ × ℤ) (g : β → ℕ → ℤ × ℤ) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : β | orderBookUpEvent (f x) (g x)} := by
  have hw : ∀ k : ℕ, Measurable (fun x : β => orderBookWalk (f x) (g x) k) := by
    intro k
    induction k with
    | zero =>
      have : (fun x : β => orderBookWalk (f x) (g x) 0) = fun x : β => f x + 0 := by
        funext x; simp [orderBookWalk]
      rw [this]
      exact hf.add measurable_const
    | succ k ih =>
      have h : (fun x : β => orderBookWalk (f x) (g x) (k + 1))
          = fun x : β => orderBookWalk (f x) (g x) k + g x k := by
        funext x
        exact orderBookWalk_succ _ _ k
      have hgk : Measurable (fun x : β => g x k) := by fun_prop
      rw [h]
      exact ih.add hgk
  have hposM : MeasurableSet {a : ℤ × ℤ | a.1 ≠ 0 ∧ a.2 ≠ 0} := by
    have h : {a : ℤ × ℤ | a.1 ≠ 0 ∧ a.2 ≠ 0}
        = Prod.snd ⁻¹' ({(0 : ℤ)}ᶜ) ∩ Prod.fst ⁻¹' ({(0 : ℤ)}ᶜ) := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact and_comm
    rw [h]
    exact (measurableSet_preimage measurable_snd (measurableSet_singleton (0 : ℤ)).compl).inter
      (measurableSet_preimage measurable_fst (measurableSet_singleton (0 : ℤ)).compl)
  have hmeas : ∀ k : ℕ, MeasurableSet
      {x : β | (orderBookWalk (f x) (g x) k).2 = 0
        ∧ ∀ j < k, (orderBookWalk (f x) (g x) j).1 ≠ 0 ∧ (orderBookWalk (f x) (g x) j).2 ≠ 0} := by
    intro k
    have hsplit : {x : β | (orderBookWalk (f x) (g x) k).2 = 0
        ∧ ∀ j < k, (orderBookWalk (f x) (g x) j).1 ≠ 0 ∧ (orderBookWalk (f x) (g x) j).2 ≠ 0}
        = (fun x : β => (orderBookWalk (f x) (g x) k).2) ⁻¹' {(0 : ℤ)}
          ∩ ⋂ j ∈ Finset.range k,
            (fun x : β => orderBookWalk (f x) (g x) j) ⁻¹' {a : ℤ × ℤ | a.1 ≠ 0 ∧ a.2 ≠ 0} := by
      ext x
      simp [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Finset.mem_range]
    rw [hsplit]
    exact (measurableSet_preimage (Measurable.comp measurable_snd (hw k))
      (measurableSet_singleton (0 : ℤ))).inter
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.range k)) fun j _ =>
        measurableSet_preimage (hw j) hposM)
  rw [show {x : β | orderBookUpEvent (f x) (g x)}
      = ⋃ k, {x : β | (orderBookWalk (f x) (g x) k).2 = 0
        ∧ ∀ j < k, (orderBookWalk (f x) (g x) j).1 ≠ 0 ∧ (orderBookWalk (f x) (g x) j).2 ≠ 0} by
    ext x
    simp [orderBookUpEvent, Set.mem_iUnion]]
  exact MeasurableSet.iUnion hmeas

/-- The up-move event is measurable. -/
theorem measurableSet_orderBookUpEvent (s : ℤ × ℤ) :
    MeasurableSet {y : ℕ → ℤ × ℤ | orderBookUpEvent s y} :=
  measurableSet_orderBookUpEvent' (β := (ℕ → ℤ × ℤ)) (fun _ => s) id measurable_const
    measurable_id

/-- The up-move event is invariant under shifting the first step into the starting point,
while the starting point is healthy: from the shifted walk the earlier healthiness of the
starting point is not checked. -/
private theorem orderBookUpEvent_shift {s : ℤ × ℤ} (hs1 : s.1 ≠ 0) (hs2 : s.2 ≠ 0)
    (y : ℕ → ℤ × ℤ) :
    orderBookUpEvent s y ↔ orderBookUpEvent (s + y 0) (fun m : ℕ => y (m + 1)) := by
  unfold orderBookUpEvent
  constructor
  · rintro ⟨k, hk, hne⟩
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      simp only [orderBookWalk, Finset.sum_range_zero, add_zero] at hk
      exact hs2 hk
    cases k with
    | zero => exact absurd rfl hk0
    | succ i =>
      refine ⟨i, ?_, fun j hj => ?_⟩
      · rw [orderBookWalk_shift]
        exact hk
      · rw [orderBookWalk_shift]
        exact hne (j + 1) (by omega)
  · rintro ⟨k, hk, hne⟩
    rw [orderBookWalk_shift] at hk
    refine ⟨k + 1, hk, fun j hj => ?_⟩
    match j with
    | 0 => simp only [orderBookWalk, Finset.sum_range_zero, add_zero]; exact ⟨hs1, hs2⟩
    | j + 1 =>
      have h := hne j (by omega : j < k)
      rw [orderBookWalk_shift] at h
      exact h

/-- The probability that the ask queue empties first, for the walk started at `s` with
i.i.d. steps of law `orderBookStepLaw`. -/
noncomputable def orderBookUpProb (s : ℤ × ℤ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => orderBookStepLaw).real
    {y : ℕ → ℤ × ℤ | orderBookUpEvent s y}

/-- The walk probability is bounded: it is a probability. -/
lemma orderBookUpProb_le_one (s : ℤ × ℤ) : orderBookUpProb s ≤ 1 := by
  have huniv : (Measure.infinitePi fun _ : ℕ => orderBookStepLaw) Set.univ = 1 :=
    (by infer_instance : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ => orderBookStepLaw)).measure_univ
  unfold orderBookUpProb
  rw [measureReal_def]
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (show (1 : ℝ≥0∞) ≠ ∞ from ENNReal.one_ne_top)).2 ?_
  exact le_trans (measure_mono (Set.subset_univ _)) (le_of_eq huniv)

lemma orderBookUpProb_nonneg (s : ℤ × ℤ) : 0 ≤ orderBookUpProb s := by
  unfold orderBookUpProb
  rw [measureReal_def]
  exact ENNReal.toReal_nonneg

/-- Boundary value: from `(n, 0)` the ask queue is already empty, so the price moves up. -/
lemma orderBookUpProb_bid_pos {n : ℤ} : orderBookUpProb (n, 0) = 1 := by
  have h : {y : ℕ → ℤ × ℤ | orderBookUpEvent (n, 0) y}
      = (Set.univ : Set (ℕ → ℤ × ℤ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨0, ?_, ?_⟩
    · simp [orderBookWalk]
    · intro j hj
      exact absurd hj (Nat.not_lt_zero j)
  unfold orderBookUpProb
  rw [h, measureReal_def]
  simp

/-- Boundary value: from `(0, p)` the bid queue is already empty, so the price never moves
up. -/
lemma orderBookUpProb_ask_pos {p : ℤ} (hp : 1 ≤ p) : orderBookUpProb (0, p) = 0 := by
  have h : {y : ℕ → ℤ × ℤ | orderBookUpEvent (0, p) y} = (∅ : Set (ℕ → ℤ × ℤ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, hk, hne⟩
    match k with
    | 0 => simp [orderBookWalk] at hk; omega
    | k + 1 =>
      have h0 := hne 0 (Nat.succ_le_succ (Nat.zero_le k))
      simp [orderBookWalk] at h0
  unfold orderBookUpProb
  rw [h, measureReal_def]
  simp

/-- Integration against the step law averages over the four moves. -/
private lemma integral_orderBookStepLaw {f : ℤ × ℤ → ℝ} (_hf : Measurable f) :
    ∫ a, f a ∂orderBookStepLaw
      = (1 / 4 : ℝ) * (f (1, 0) + f (-1, 0) + f (0, 1) + f (0, -1)) := by
  have hint : ∀ a : ℤ × ℤ, Integrable f (Measure.dirac a) :=
    fun a => integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (1, 0) + Measure.dirac (-1, 0)) :=
    Integrable.add_measure (hint _) (hint _)
  have h3 : Integrable f (Measure.dirac (1, 0) + Measure.dirac (-1, 0)
      + Measure.dirac (0, 1)) := Integrable.add_measure h2 (hint _)
  unfold orderBookStepLaw
  rw [MeasureTheory.integral_smul_measure f ((1 / 4 : ℝ≥0∞)),
    integral_add_measure h3 (hint (0, -1)), integral_add_measure h2 (hint (0, 1)),
    integral_add_measure (hint (1, 0)) (hint (-1, 0))]
  simp only [integral_dirac, smul_eq_mul]
  simp

/-- The first-step decomposition: from an interior state the probability is the average of
the probabilities from the four neighbors. -/
theorem orderBookUpProb_harmonic {n p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    orderBookUpProb (n, p)
      = (1 / 4 : ℝ) * (orderBookUpProb (n + 1, p) + orderBookUpProb (n - 1, p)
        + orderBookUpProb (n, p + 1) + orderBookUpProb (n, p - 1)) := by
  set S : Set ((ℤ × ℤ) × (ℕ → ℤ × ℤ)) :=
    {pr | orderBookUpEvent ((n, p) + pr.1) pr.2} with hS
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_orderBookUpEvent' (β := ((ℤ × ℤ) × (ℕ → ℤ × ℤ)))
      (fun pr => (n, p) + pr.1) (fun pr => pr.2)
      (Measurable.add measurable_const measurable_fst) measurable_snd
  have hsne : (n, p).1 ≠ 0 ∧ (n, p).2 ≠ 0 := by
    show n ≠ 0 ∧ p ≠ 0
    exact ⟨by omega, by omega⟩
  have hpre : {y : ℕ → ℤ × ℤ | orderBookUpEvent (n, p) y}
      = (fun y : ℕ → ℤ × ℤ => (y 0, fun m : ℕ => y (m + 1))) ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [orderBookUpEvent_shift hsne.1 hsne.2 y]
    rfl
  have hmeas : Measurable (fun a : ℤ × ℤ => orderBookUpProb ((n, p) + a)) := by
    unfold orderBookUpProb
    exact Measurable.ennreal_toReal (measurable_measure_prodMk_left hSm)
  have e1p : ((n, p) + (1, 0)) = (n + 1, p) := by simp
  have e1m : ((n, p) + (-1, 0)) = (n - 1, p) := by simp [sub_eq_add_neg]
  have e2p : ((n, p) + (0, 1)) = (n, p + 1) := by simp
  have e2m : ((n, p) + (0, -1)) = (n, p - 1) := by simp [sub_eq_add_neg]
  have key : orderBookUpProb (n, p)
      = ∫ a : ℤ × ℤ, orderBookUpProb ((n, p) + a) ∂orderBookStepLaw := by
    conv_lhs => unfold orderBookUpProb
    rw [measureReal_def]
    rw [hpre, ← Measure.map_apply (by fun_prop) hSm,
      infinitePi_map_head_tail orderBookStepLaw, Measure.prod_apply hSm,
      ← integral_toReal (measurable_measure_prodMk_left hSm).aemeasurable
        (Filter.Eventually.of_forall fun a => measure_lt_top _ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => rfl)

  rw [key, integral_orderBookStepLaw hmeas, e1p, e1m, e2p, e2m]

/-! ### The price that the next move is up -/

/-- The rho base is continuous. -/
private lemma continuous_upMoveRho : Continuous upMoveRho := by
  unfold upMoveRho
  fun_prop

/-- The rho base raised to a fixed exponent is continuous. -/
private lemma continuous_upMoveRho_rpow {p : ℝ} : Continuous fun t => (upMoveRho t) ^ p := by
  have h : (fun t => (upMoveRho t) ^ p)
      = fun t => Real.exp (Real.log (upMoveRho t) * p) := by
    funext t
    rw [Real.rpow_def_of_pos (upMoveRho_pos t)]
  have hlogrho : ContinuousOn (fun t => Real.log (upMoveRho t)) Set.univ := by
    refine Real.continuousOn_log.comp continuous_upMoveRho.continuousOn ?_
    intro t _
    exact (Set.mem_compl_singleton_iff).2 (ne_of_gt (upMoveRho_pos t))
  have hprod : ContinuousOn (fun t => Real.log (upMoveRho t) * p) Set.univ :=
    hlogrho.mul continuous_const.continuousOn
  have hexp : ContinuousOn (fun t => Real.exp (Real.log (upMoveRho t) * p)) Set.univ :=
    Real.continuous_exp.continuousOn.comp hprod (fun t _ => Set.mem_univ _)
  rw [h]
  exact continuousOn_univ.1 hexp

/-- The Dirichlet-type kernel is measurable. -/
private lemma measurable_upMoveG (n : ℕ) : Measurable (upMoveG n) := by
  have hsin1 : Measurable (fun t : ℝ => Real.sin ((n:ℝ) * t)) := by fun_prop
  have hcos : Measurable (fun t : ℝ => Real.cos (t / 2)) := by fun_prop
  have hdiv : Measurable (fun t : ℝ => (Real.sin (t / 2))⁻¹) := by fun_prop
  have hprod : Measurable fun t : ℝ =>
      Real.sin ((n:ℝ) * t) * (Real.cos (t / 2) * (Real.sin (t / 2))⁻¹) :=
    hsin1.mul (hcos.mul hdiv)
  unfold upMoveG
  have h : (fun t : ℝ => Real.sin ((n:ℝ) * t) * Real.cos (t / 2) / Real.sin (t / 2))
      = fun t : ℝ => Real.sin ((n:ℝ) * t) * (Real.cos (t / 2) * (Real.sin (t / 2))⁻¹) := by
    funext t
    rw [div_eq_mul_inv]; ring
  rw [h]
  exact hprod

/-- The Dirichlet-type kernel is bounded by `π * n` in absolute value on the
interval. -/
private lemma abs_upMoveG_le (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) π) :
    |upMoveG n t| ≤ π * (n : ℝ) := by
  rcases ht with ⟨ht0, htπ⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0
  · simp [upMoveG]
    exact mul_nonneg Real.pi_nonneg (Nat.cast_nonneg _)
  · have hsinpos : 0 < sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos : 0 ≤ cos (t / 2) := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith)
    have hj : (t:ℝ) / π ≤ sin (t / 2) := by
      have h := Real.mul_le_sin (by linarith) (by linarith : t / 2 ≤ π / 2)
      rw [show (2:ℝ) / π * (t / 2) = t / π by ring] at h
      exact h
    have htsin : t ≤ π * sin (t / 2) := by
      have h := (div_le_iff₀ (by positivity : (0:ℝ) < π)).1 hj
      rw [mul_comm] at h
      exact h
    rw [upMoveG, abs_div, abs_mul, abs_of_nonneg hcos,
      abs_of_pos hsinpos]
    have hs1 : |sin ((n:ℝ) * t)| ≤ (n:ℝ) * t := by
      have h := Real.abs_sin_le_abs (x := (n:ℝ) * t)
      rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) * t)] at h
    have hsinle : cos (t / 2) * t ≤ π * sin (t / 2) := by
      calc cos (t / 2) * t ≤ 1 * t :=
        mul_le_mul_of_nonneg_right (Real.cos_le_one (t / 2)) (by linarith)
        _ = t := one_mul t
        _ ≤ π * sin (t / 2) := htsin
    have habs : 0 ≤ |sin ((n:ℝ) * t)| := abs_nonneg _
    have hstep2 : |sin ((n:ℝ) * t)| * cos (t / 2) / sin (t / 2)
        ≤ |sin ((n:ℝ) * t)| * (π / t) := by
      rw [← mul_div_assoc']
      refine mul_le_mul_of_nonneg_left ?_ habs
      rw [div_le_iff₀ hsinpos, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < t)]
      exact hsinle
    have hstep3 : |sin ((n:ℝ) * t)| * (π / t) ≤ π * (n : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right hs1 (by positivity)) ?_
      rw [show ((n:ℝ) * t) * (π / t) = π * (n:ℝ) by field_simp]
    calc |sin ((n:ℝ) * t)| * cos (t / 2) / sin (t / 2)
        ≤ |sin ((n:ℝ) * t)| * (π / t) := hstep2
      _ ≤ π * (n:ℝ) := hstep3

/-- A function on the interval whose absolute value is bounded is integrable
there. -/
private lemma intervalIntegrable_of_le_abs {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Measurable f) (hb : ∀ t ∈ Set.Icc (0 : ℝ) π, |f t| ≤ C) :
    IntervalIntegrable f volume (0 : ℝ) π := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le (le_of_lt Real.pi_pos)]
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc (0:ℝ) π) volume := by
    rw [← Set.uIoc_of_le (le_of_lt Real.pi_pos), ← intervalIntegrable_iff]
    exact continuous_const.intervalIntegrable _ _
  have hmem : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0:ℝ) π)),
      t ∈ Set.Icc (0 : ℝ) π := by
    filter_upwards
      [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) π))] with t ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  exact Integrable.mono hconst hf.aestronglyMeasurable
    (hmem.mono fun t ht => by
      show ‖f t‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
      exact hb t ht)

/-- The absolute value of a bounded function on the interval is integrable. -/
private lemma intervalIntegrable_abs_of_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Measurable f) (hb : ∀ t ∈ Set.Icc (0 : ℝ) π, |f t| ≤ C) :
    IntervalIntegrable (fun t => |f t|) volume (0 : ℝ) π :=
  intervalIntegrable_of_le_abs (hC := hC) (continuous_abs.measurable.comp hf)
    (fun t ht => by rw [abs_abs]; exact hb t ht)

/-- The kernel is integrable on the interval. -/
private lemma intervalIntegrable_upMoveG (n : ℕ) :
    IntervalIntegrable (upMoveG n) volume (0 : ℝ) π :=
  intervalIntegrable_of_le_abs (C := π * (n:ℝ)) (by positivity) (measurable_upMoveG n)
    (fun _t ht => abs_upMoveG_le n ht)

/-- The absolute value of the kernel is integrable on the interval. -/
private lemma intervalIntegrable_abs_upMoveG (n : ℕ) :
    IntervalIntegrable (fun t => |upMoveG n t|) volume (0 : ℝ) π :=
  intervalIntegrable_abs_of_le (C := π * (n:ℝ)) (by positivity) (measurable_upMoveG n)
    (fun _t ht => abs_upMoveG_le n ht)

/-- One factor of the base times the Dirichlet-type kernel: the integrand of the
price-to-move-up formula. -/
noncomputable def upMoveK (n : ℕ) (p : ℝ) (t : ℝ) : ℝ :=
  (upMoveRho t) ^ p * upMoveG n t

/-- Cont and de Larrard's value of the probability that the next move of the
zero-intelligence order book is up: `(1/π) ∫₀^π ρ(t)^p g_n(t) dt`. -/
noncomputable def orderBookUpH (n : ℕ) (p : ℕ) : ℝ :=
  (1 / π) * ∫ t in (0 : ℝ)..π, upMoveK n (p : ℝ) t

/-- The kernel integrand is measurable. -/
private lemma measurable_upMoveK {n : ℕ} (p : ℝ) : Measurable (upMoveK n p) := by
  unfold upMoveK
  exact continuous_upMoveRho_rpow.measurable.mul (measurable_upMoveG n)

/-- The kernel integrand is bounded by `π * n` in absolute value on the
interval. -/
private lemma abs_upMoveK_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) π) : |upMoveK n p t| ≤ π * (n : ℝ) := by
  rw [upMoveK, abs_mul, abs_of_nonneg (Real.rpow_nonneg (upMoveRho_pos t).le p)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_one (upMoveRho_pos t).le (upMoveRho_le_one t) hp) (abs_nonneg _)) ?_
  rw [one_mul]
  exact abs_upMoveG_le n ht

/-- The kernel integrand is integrable on the interval. -/
private lemma intervalIntegrable_upMoveK {n : ℕ} (p : ℝ) (hp : 0 ≤ p) :
    IntervalIntegrable (upMoveK n p) volume (0 : ℝ) π :=
  intervalIntegrable_of_le_abs (C := π * (n:ℝ)) (by positivity) (measurable_upMoveK p)
    (fun _t ht => abs_upMoveK_le hp ht)

/-- The absolute value of the kernel integrand is integrable on the interval. -/
private lemma intervalIntegrable_abs_upMoveK {n : ℕ} (p : ℝ) (hp : 0 ≤ p) :
    IntervalIntegrable (fun t => |upMoveK n p t|) volume (0 : ℝ) π :=
  intervalIntegrable_abs_of_le (C := π * (n:ℝ)) (by positivity) (measurable_upMoveK p)
    (fun _t ht => abs_upMoveK_le hp ht)

/-- The kernel satisfies the three-term recurrence of the embedded walk. -/
private lemma upMoveG_recurrence {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    upMoveG (n + 1) t + upMoveG (n - 1) t = 2 * cos t * upMoveG n t := by
  have hsum : sin (((n:ℝ) + 1) * t) + sin (↑(n - 1) * t)
      = 2 * sin ((n:ℝ) * t) * cos t := by
    rw [show ((n:ℝ) + 1) * t = (n:ℝ) * t + t from by ring,
        show ↑(n - 1) * t = (n:ℝ) * t - t from by
          rw [Nat.cast_sub (by omega : (1:ℕ) ≤ n)]; ring,
        Real.sin_add, Real.sin_sub]
    ring
  refine mul_right_cancel₀ ht ?_
  unfold upMoveG
  push_cast
  rw [add_mul, div_mul_cancel₀ _ ht, div_mul_cancel₀ _ ht,
    show sin ((↑n + 1) * t) * cos (t / 2) + sin (↑(n - 1) * t) * cos (t / 2)
      = (sin ((↑n + 1) * t) + sin (↑(n - 1) * t)) * cos (t / 2) from by ring, hsum,
    mul_div_assoc', div_mul_cancel₀ _ ht]
  ring

end MathFinLib
