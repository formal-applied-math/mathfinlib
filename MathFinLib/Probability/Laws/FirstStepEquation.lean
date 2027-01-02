/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.StrongLaw

/-!
# The drift of a random walk, and its first-step equation

A random walk with i.i.d. integrable steps of positive mean tends to infinity almost surely. The
rest of this file is for a mean step of at most zero.

Let `h v` be the probability that a random walk started at `v` never goes below zero, and let `η` be
the law of a step. Then `h` is nondecreasing, is zero on the negative half-line, and satisfies the
first-step equation `h v = ∫ h(v + a) dη(a)` for `v ≥ 0`. This file proves that such a bounded
function is zero if `η` has a mean, the mean is at most zero, and `η` is not the point mass at zero.
No variance is needed.

Let `L` be the limit of `h` at infinity. Integrating the equation over `v ∈ [0, n]` and letting
`n → ∞` gives `∫ (∫₀^a h) dη(a) = L ∫ a dη(a) ≤ 0`. The left side is nonnegative, because `h` is
zero on the negative half-line. So `L = 0`, or the mean is zero and `∫₀^a h = 0` for almost every
step `a`. In the second case `h 0 = 0`, and the equation carries the zeros to infinity.

## Main results

* `MathFinLib.tendsto_sum_range_atTop`: a walk with positive mean step tends to infinity.
* `MathFinLib.eq_zero_of_firstStep`: for a mean step of at most zero, the solution is zero.

## Tags

random walk, first-step analysis, renewal equation, harmonic function, MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- **A random walk with positive mean step tends to infinity**, by the strong law of large numbers.
Pairwise independence of the steps is enough. -/
theorem tendsto_sum_range_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hmean : 0 < ∫ ω, Y 0 ω ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Y k ω) atTop atTop := by
  filter_upwards [strong_law_ae_real Y hint hindep hident] with ω hω
  refine (Tendsto.pos_mul_atTop hmean hω tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-- **The first-step equation has no bounded nondecreasing solution except zero** when the mean step
is at most zero. Let the step law `η` have a mean, at most zero, and not be the point mass at zero.
If `h : ℝ → [0, 1]` is nondecreasing, is zero on the negative half-line, and satisfies
`h v = ∫ h(v + a) dη(a)` for `v ≥ 0`, then `h = 0`. -/
theorem eq_zero_of_firstStep {η : Measure ℝ} [IsProbabilityMeasure η]
    (hi : Integrable (fun x ↦ x) η) (hmean : ∫ x, x ∂η ≤ 0) (hne : ¬ ∀ᵐ x ∂η, x = 0) {h : ℝ → ℝ}
    (hmono : Monotone h) (h0 : ∀ v, 0 ≤ h v) (h1 : ∀ v, h v ≤ 1) (hneg : ∀ v < 0, h v = 0)
    (hstep : ∀ v, 0 ≤ v → h v = ∫ a, h (v + a) ∂η) (v : ℝ) : h v = 0 := by
  have hn (v : ℝ) : ‖h v‖ ≤ 1 := by rw [Real.norm_of_nonneg (h0 v)]; exact h1 v
  have hii (a b : ℝ) : IntervalIntegrable h volume a b := hmono.intervalIntegrable
  have hhi (v : ℝ) : Integrable (fun a ↦ h (v + a)) η :=
    .of_bound (hmono.measurable.comp (measurable_const_add v)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ hn _)
  have hbdd : BddAbove (range h) := ⟨1, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  set L := ⨆ v, h v
  have hL : Tendsto h atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hbound (c a : ℝ) : ‖∫ v in (0 : ℝ)..a, h (c + v)‖ ≤ |a| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (f := fun v ↦ h (c + v)) fun v _ ↦ hn (c + v)
  have hprim (c : ℝ) : Integrable (fun a ↦ ∫ v in (0 : ℝ)..a, h (c + v)) η :=
    hi.abs.mono' (intervalIntegral.continuous_primitive
      (fun a b ↦ (hmono.comp (monotone_id.const_add c)).intervalIntegrable) 0).aestronglyMeasurable
      (ae_of_all _ (hbound c))
  -- integrate the first-step equation over the starting point
  have hF (n : ℕ) : ∫ a, (∫ v in (0 : ℝ)..a, h (n + v)) ∂η = ∫ a, (∫ v in (0 : ℝ)..a, h v) ∂η := by
    have hswap : ∫ a, (∫ v in (0 : ℝ)..n, h (v + a)) ∂η = ∫ v in (0 : ℝ)..n, h v := by
      rw [← intervalIntegral_integral_swap]
      · refine intervalIntegral.integral_congr fun v hv ↦ (hstep v ?_).symm
        rw [uIcc_of_le n.cast_nonneg] at hv
        exact hv.1
      · have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) n)) :=
          ⟨by simp⟩
        exact .of_bound (hmono.measurable.comp measurable_add).aestronglyMeasurable 1
          (ae_of_all _ fun _ ↦ hn _)
    have hpt (a : ℝ) : ∫ v in (0 : ℝ)..a, h (n + v)
        = (∫ v in (0 : ℝ)..n, h (v + a)) - (∫ v in (0 : ℝ)..n, h v) + ∫ v in (0 : ℝ)..a, h v := by
      rw [intervalIntegral.integral_comp_add_left h, intervalIntegral.integral_comp_add_right h,
        add_zero, zero_add]
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 n) (hii n (n + a))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a (n + a))
      linarith
    have hi1 : Integrable (fun a ↦ ∫ v in (0 : ℝ)..n, h (v + a)) η := by
      have := ((hprim n).sub (hprim 0)).add (integrable_const (∫ v in (0 : ℝ)..n, h v))
      refine this.congr (ae_of_all _ fun a ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply, hpt, zero_add]
      ring
    have hi0 := hprim 0
    simp only [zero_add] at hi0
    simp_rw [hpt]
    rw [integral_add (f := fun a ↦ (∫ v in (0 : ℝ)..n, h (v + a)) - ∫ v in (0 : ℝ)..n, h v)
        (hi1.sub (integrable_const _)) hi0, integral_sub hi1 (integrable_const _),
      hswap, integral_const, probReal_univ, one_smul, sub_self, zero_add]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ a, (∫ v in (0 : ℝ)..a, h (n + v)) ∂η) atTop
      (𝓝 (∫ a, a * L ∂η)) := by
    refine tendsto_integral_of_dominated_convergence (fun a ↦ |a|)
      (fun n ↦ (hprim n).aestronglyMeasurable) hi.abs (fun n ↦ ae_of_all _ (hbound n))
      (ae_of_all _ fun a ↦ ?_)
    rw [← sub_zero a, ← smul_eq_mul, ← intervalIntegral.integral_const, sub_zero]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (.of_forall fun n ↦ (hmono.measurable.comp (measurable_const_add _)).aestronglyMeasurable)
      (.of_forall fun n ↦ ae_of_all _ fun _ _ ↦ hn _) intervalIntegrable_const
      (ae_of_all _ fun v _ ↦ hL.comp (tendsto_atTop_add_const_right _ v
        tendsto_natCast_atTop_atTop))
  have hF0 : ∫ a, (∫ v in (0 : ℝ)..a, h v) ∂η = L * ∫ a, a ∂η := by
    rw [tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hF n).symm) hlim,
      integral_mul_const, mul_comm]
  have hFneg (a : ℝ) (ha : a ≤ 0) : ∫ v in (0 : ℝ)..a, h v = 0 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ha,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero fun v (hv : v ∈ Ioo a 0) ↦
        hneg v hv.2,
      neg_zero]
  have hFnn (a : ℝ) : 0 ≤ ∫ v in (0 : ℝ)..a, h v := by
    rcases le_total a 0 with ha | ha
    · rw [hFneg a ha]
    · exact intervalIntegral.integral_nonneg ha fun _ _ ↦ h0 _
  have hL0 : 0 ≤ L := (h0 0).trans (le_ciSup hbdd 0)
  rcases hL0.eq_or_lt with hL0 | hL0
  · exact le_antisymm ((le_ciSup hbdd v).trans_eq hL0.symm) (h0 v)
  have hE : ∫ x, x ∂η = 0 :=
    hmean.antisymm (nonneg_of_mul_nonneg_right (hF0 ▸ integral_nonneg hFnn) hL0)
  have hFae : ∀ᵐ a ∂η, ∫ v in (0 : ℝ)..a, h v = 0 := by
    have hi0 := hprim 0
    simp only [zero_add] at hi0
    exact (integral_eq_zero_iff_of_nonneg hFnn hi0).1 (by rw [hF0, hE, mul_zero])
  -- the steps exceed some `δ > 0` with positive probability
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᵐ x ∂η, δ < x := by
    by_contra! hcon
    refine hne ?_
    have hle : ∀ᵐ x ∂η, x ≤ 0 := by
      have := ae_all_iff.2 fun n : ℕ ↦ hcon (1 / ((n : ℝ) + 1)) (by positivity)
      filter_upwards [this] with x hx
      exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hx
    have h2 := (integral_eq_zero_iff_of_nonneg_ae (f := fun x : ℝ ↦ -x)
      (hle.mono fun x hx ↦ neg_nonneg.2 hx) hi.neg).1 (by rw [integral_neg, hE, neg_zero])
    exact h2.mono fun x hx ↦ neg_eq_zero.1 hx
  -- so the zeros of `h` spread from `0` in steps of `δ`
  have hz (n : ℕ) : h (n * δ) = 0 := by
    induction n with
    | zero =>
      obtain ⟨a, ha, hFa⟩ := (hfreq.and_eventually hFae).exists
      have h2 : a * h 0 ≤ ∫ v in (0 : ℝ)..a, h v := by
        have := intervalIntegral.integral_mono_on (hδ.trans ha).le
          (intervalIntegrable_const (c := h 0)) (hii 0 a) fun v hv ↦ hmono hv.1
        simpa using this
      rw [Nat.cast_zero, zero_mul]
      exact le_antisymm (nonpos_of_mul_nonpos_right (h2.trans_eq hFa) (hδ.trans ha)) (h0 0)
    | succ n ih =>
      have h2 : ∀ᵐ a ∂η, h (n * δ + a) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ h0 _) (hhi _)).1
          (by rw [← hstep _ (by positivity), ih])
      obtain ⟨a, ha, hha⟩ := (hfreq.and_eventually h2).exists
      refine le_antisymm (hha ▸ hmono ?_) (h0 _)
      push_cast
      linarith
  obtain ⟨n, hn'⟩ := exists_nat_ge (v / δ)
  exact le_antisymm (hz n ▸ hmono ((div_le_iff₀ hδ).1 hn')) (h0 v)

end MathFinLib
