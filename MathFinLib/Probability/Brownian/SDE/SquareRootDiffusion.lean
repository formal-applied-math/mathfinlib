/-
Copyright (c) 2026 Granville Gu, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu, axknxla, Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.SDE.HolderSolution
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoSecondMoment
public import MathFinLib.Probability.Brownian.SDE.ItoExpectation

/-!
# The square-root diffusion

`dV = κ (θ - V) dt + √V ∑ⱼ βⱼ dBʲ`, the process of Feller that Cox, Ingersoll and Ross use for the
short rate and Heston for the variance. With one Brownian motion and `β = ξ` it is
`dV = κ (θ - V) dt + ξ √V dB`. With several, the vector `β` records how `V` is correlated with other
processes driven by the same family. In the Heston model `β = (ξ, 0)`.

The square root is not Lipschitz at zero, but `(√x - √y)² ≤ |x - y|`, so the equation is one of
those of `HolderSolution.lean`: on a filtration that contains the null sets at time zero there is
exactly one solution on `[0, ∞)` from every start that is known at time zero. It is nonnegative when
`κ θ ≥ 0` and the start is. The Feller condition `2 κ θ ≥ ∑ⱼ βⱼ²`, under which `V` does not reach
zero from a positive start (not proved here), is not needed for any of this.

## Main definitions

* `IsSquareRootDiffusion hB κ θ β T y V`: `V` solves the equation on `[0, T]` from the start `y`.

## Main results

* `sq_sqrt_sub_sqrt_le`: `(√x - √y)² ≤ |x - y|` for all real `x` and `y`.
* `not_lipschitzWith_mul_sqrt`: `x ↦ β √x` is not Lipschitz for `β ≠ 0`.
* `exists_isSquareRootDiffusion`: one process that solves the equation on every `[0, T]`.
* `IsSquareRootDiffusion.ae_forall_eq`: two solutions from one start agree.
* `IsSquareRootDiffusion.ae_forall_nonneg`: the solution is nonnegative.
* `IsSquareRootDiffusion.integrable_driftPath`: the integral of the solution over time has a finite
  mean, for a square-integrable start.

## References

* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]
* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Proposition 5.2.13

## Tags

square-root diffusion, CIR process, Feller diffusion, Cox–Ingersoll–Ross, Heston variance,
strong solution, pathwise uniqueness, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

/-! ### The coefficients -/

/-- **The modulus of continuity of the square root**: `(√x - √y)² ≤ |x - y|`. -/
theorem sq_sqrt_sub_sqrt_le (x y : ℝ) : (√x - √y) ^ 2 ≤ |x - y| := by
  have h1 : |√x - √y| ≤ |√x + √y| :=
    (abs_le.2 ⟨by linarith [Real.sqrt_nonneg x], by linarith [Real.sqrt_nonneg y]⟩).trans
      (le_abs_self _)
  calc (√x - √y) ^ 2 = |√x - √y| * |√x - √y| := by rw [← sq, sq_abs]
    _ ≤ |√x + √y| * |√x - √y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |max x 0 - max y 0| := by
      rw [← abs_mul, ← sq_sub_sq, Real.sq_sqrt', Real.sq_sqrt']
    _ ≤ |x - y| := abs_max_sub_max_le_abs x y 0

/-- The diffusion coefficient `v ↦ β √v` is not Lipschitz, so the theory of Lipschitz equations does
not apply to it. -/
theorem not_lipschitzWith_mul_sqrt {β : ℝ} (hβ : β ≠ 0) (L : ℝ≥0) :
    ¬ LipschitzWith L fun v ↦ β * √v := fun h ↦ by
  set c : ℝ := |β| / (L + 1)
  have hc : 0 < c := by positivity
  have h1 := h.dist_le_mul (c ^ 2) 0
  rw [Real.dist_eq, Real.dist_eq, Real.sqrt_sq hc.le, Real.sqrt_zero, mul_zero, sub_zero, sub_zero,
    abs_mul, abs_of_pos hc, abs_of_pos (by positivity : 0 < c ^ 2),
    ← div_mul_cancel₀ |β| (by positivity : (L : ℝ) + 1 ≠ 0)] at h1
  nlinarith [pow_pos hc 2]

variable {J : Type*} [Fintype J]

/-- The coefficients of the square-root diffusion are Lipschitz and Hölder. -/
theorem holderCoeff_squareRoot (κ θ : ℝ) (β : J → ℝ) (T : ℝ≥0) :
    HolderCoeff (fun _ v ↦ κ * (θ - v)) (fun _ v j ↦ β j * √v) T (‖κ‖₊ + ‖κ * θ‖₊)
      (∑ j, ‖β j‖₊ ^ 2) where
  measurable_drift := measurable_const.mul (measurable_const.sub measurable_snd)
  measurable_diffusion := measurable_pi_iff.2 fun j ↦ measurable_snd.sqrt.const_mul (β j)
  lipschitz_drift _ _ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show κ * (θ - x) - κ * (θ - y) = -κ * (x - y) by ring, abs_mul,
      abs_neg, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (NNReal.coe_nonneg _)) (abs_nonneg _)
  sum_sq_sub_le _ _ x y := by
    have h (j : J) : (β j * √x - β j * √y) ^ 2 = β j ^ 2 * (√x - √y) ^ 2 := by ring
    simp only [h, ← Finset.sum_mul, NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs,
      sq_abs]
    exact mul_le_mul_of_nonneg_left
      ((sq_sqrt_sub_sqrt_le x y).trans (le_add_of_nonneg_right (sq_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  abs_drift_zero_le _ _ := by
    rw [sub_zero, NNReal.coe_add, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (abs_nonneg _)
  sum_sq_zero_le _ _ := by
    simp only [Real.sqrt_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact NNReal.coe_nonneg _

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {κ θ : ℝ} {β : J → ℝ} {T : ℝ≥0}
  {y : Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}

/-! ### The process -/

/-- **`V` is a square-root diffusion on `[0, T]`** with speed `κ`, level `θ` and volatility vector
`β`: it solves `dV = κ (θ - V) dt + √V ∑ⱼ βⱼ dBʲ`, `V₀ = y`, for the Brownian family `B`. -/
def IsSquareRootDiffusion (hB : IsBrownianFamily B ℱ μ) (κ θ : ℝ) (β : J → ℝ) (T : ℝ≥0)
    (y : Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsScalarSDESolution hB (fun _ v ↦ κ * (θ - v)) (fun _ v j ↦ β j * √v) T y V

/-- **Existence.** On a filtration that contains the null sets at time zero, from every start that
is known at time zero, there is one process that solves the equation on every `[0, T]`. -/
theorem exists_isSquareRootDiffusion (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (κ θ : ℝ) (β : J → ℝ) (hy : Measurable[ℱ 0] y) :
    ∃ V, ∀ T, IsSquareRootDiffusion hB κ θ β T y V :=
  IsHolderCoeff.exists_isScalarSDESolution (fun T ↦ ⟨_, _, holderCoeff_squareRoot κ θ β T⟩) h0 hB
    hBc hy

namespace IsSquareRootDiffusion

variable {hB : IsBrownianFamily B ℱ μ}

/-- A solution on `[0, T]` is one on each shorter interval. -/
theorem mono_horizon (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) {t : ℝ≥0} (ht : t ≤ T) :
    IsSquareRootDiffusion hB κ θ β t y V :=
  IsScalarSDESolution.mono_horizon hBc h ht

/-- `dV = κ (θ - V) dt + ∑ⱼ βⱼ √V dBʲ`. -/
theorem hasItoDifferential (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) :
    HasItoDifferential hB T V (fun s ω ↦ κ * (θ - V s ω)) fun j s ω ↦ β j * √(V s ω) :=
  IsScalarSDESolution.hasItoDifferential hBc (holderCoeff_squareRoot κ θ β T).measurable_drift h

/-- **Uniqueness**: two solutions from one start agree on `[0, T]`, almost surely. -/
theorem ae_forall_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) {y' : Ω → ℝ} {V' : ℝ≥0 → Ω → ℝ}
    (h' : IsSquareRootDiffusion hB κ θ β T y' V') (hy : y =ᵐ[μ] y') :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, V t ω = V' t ω :=
  (holderCoeff_squareRoot κ θ β T).ae_forall_eq hBc h h' hy

/-- **The square-root diffusion is nonnegative** if its start is and `κ θ ≥ 0`. It may reach
zero. -/
theorem ae_forall_nonneg (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hκθ : 0 ≤ κ * θ) (hy : ∀ᵐ ω ∂μ, 0 ≤ y ω) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ V t ω :=
  (holderCoeff_squareRoot κ θ β T).ae_forall_nonneg hBc
    (fun _ _ ↦ by rwa [sub_zero]) (fun _ _ _ ↦ by rw [Real.sqrt_zero, mul_zero]) h hy

/-- The integral `∫₀ᵗ V ds` has a finite mean, for a square-integrable start. The second moment is a
convenience: it bounds the maximum of `V`, and with it the integral. -/
theorem integrable_driftPath (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (driftPath V t) μ := by
  have h1 := (holderCoeff_squareRoot κ θ β T).lintegral_runningSup_sq_ne_top hBc h hy
  refine ⟨((stronglyAdapted_driftPath_of_isStronglyProgressive
    h.isStronglyPredictable.isStronglyProgressive t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
  have h2 (ω : Ω) : ‖driftPath V t ω‖ₑ ≤ T * (1 + runningSup (fun s ↦ V s ω) T ^ 2) := by
    calc ‖driftPath V t ω‖ₑ ≤ ∫⁻ s in Ioc 0 t, ‖V s ω‖ₑ ∂timeMeasure :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in Ioc 0 t, runningSup (fun s ↦ V s ω) T ∂timeMeasure :=
          setLIntegral_mono measurable_const fun s hs ↦
            enorm_le_runningSup (fun s ↦ V s ω) (hs.2.trans ht)
      _ = t * runningSup (fun s ↦ V s ω) T := by
          rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.ofReal_coe_nnreal, mul_comm]
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.coe_le_coe.2 ht) ?_
          rcases le_total (runningSup (fun s ↦ V s ω) T) 1 with h3 | h3
          · exact h3.trans le_self_add
          · exact (le_self_pow₀ h3 two_ne_zero).trans le_add_self
  refine (lintegral_mono h2).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    lt_top_iff_ne_top.2 h1⟩)

/-- The integral `∫₀ᵗ V ds` is known at time `t`. -/
theorem condExp_driftPath (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {t : ℝ≥0} (ht : t ≤ T) :
    μ[driftPath V t | ℱ t] = driftPath V t :=
  condExp_of_stronglyMeasurable (ℱ.le t) (stronglyAdapted_driftPath_of_isStronglyProgressive
    h.isStronglyPredictable.isStronglyProgressive t) (h.integrable_driftPath hBc hy ht)

/-! ### The mean and the second moment

The generator's polynomial action `L p = κ (θ - x) p' + ½ (∑ⱼ βⱼ²) x p''` sends the powers into
themselves, so the moments of `V` solve a closed linear system. The first two rungs follow from
Itô's formula for `(t, x) ↦ (x - θ) e^{κt}`, whose drift vanishes on this diffusion: the shifted
process `(V - θ) e^{κt}` is a pure stochastic integral, so its mean is its start and its second
moment is the integral of the noise. -/

/-- The running maximum of the solution has a finite mean, from its finite second moment. -/
private lemma lintegral_runningSup_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) :
    ∫⁻ ω, runningSup (fun s ↦ V s ω) T ∂μ ≠ ∞ := by
  have h2 := (holderCoeff_squareRoot κ θ β T).lintegral_runningSup_sq_ne_top hBc h hy
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (1 + runningSup (fun s ↦ V s ω) T ^ 2) ∂μ) ?_ ?_
  · have h1 : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) μ := aemeasurable_const
    rw [lintegral_add_left' h1, lintegral_const, measure_univ, one_mul]
    exact ENNReal.add_ne_top.2 ⟨by simp, h2⟩
  · exact lintegral_mono fun ω ↦ by
      rcases le_total (runningSup (fun s ↦ V s ω) T) 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right (by simp))
      · exact (le_self_pow₀ h1 two_ne_zero).trans (le_add_of_nonneg_left (by simp))

/-- The square of the noise of the shifted process does not integrate to infinity in time and
probability: `(e^{κs} βⱼ √V_s)² ≤ βⱼ² e^{2|κ|T} |V_s|` pointwise, and the running maximum has a
finite mean. -/
private lemma lintegral_noise_sq_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) (j : J) :
    ∫⁻ ω, ∫⁻ s in Ioc 0 T,
      ENNReal.ofReal ((Real.exp (κ * (s : ℝ)) * (β j * √(V s ω))) ^ 2) ∂timeMeasure ∂μ ≠ ∞ := by
  have hsup := lintegral_runningSup_ne_top hBc h hy
  have hpt : ∀ (s : ℝ≥0), s ≤ T → ∀ (ω : Ω),
      ENNReal.ofReal ((Real.exp (κ * (s : ℝ)) * (β j * √(V s ω))) ^ 2)
        ≤ ENNReal.ofReal ((β j) ^ 2) * ENNReal.ofReal (Real.exp (2 * |κ| * (T : ℝ)))
          * ‖V s ω‖ₑ := by
    intro s hs ω
    have hsqrtsq : (√(V s ω)) ^ 2 ≤ |V s ω| := by
      rcases le_total 0 (V s ω) with h1 | h1
      · rw [Real.sq_sqrt h1]; exact le_abs_self _
      · rw [Real.sqrt_eq_zero_of_nonpos h1, zero_pow two_ne_zero]; exact abs_nonneg _
    have hexp : Real.exp (κ * (s : ℝ)) ^ 2 ≤ Real.exp (2 * |κ| * (T : ℝ)) := by
      have h1 : κ * (s : ℝ) ≤ |κ| * (T : ℝ) := by
        have h0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
        have hst : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.2 hs
        calc κ * (s : ℝ) ≤ |κ| * (s : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self κ) h0
          _ ≤ |κ| * (T : ℝ) := mul_le_mul_of_nonneg_left hst (abs_nonneg κ)
      rw [pow_two, ← Real.exp_add, ← two_mul]
      exact Real.exp_le_exp_of_le (by nlinarith [h1])
    have hre : (Real.exp (κ * (s : ℝ)) * (β j * √(V s ω))) ^ 2
        ≤ Real.exp (2 * |κ| * (T : ℝ)) * ((β j) ^ 2 * |V s ω|) := by
      have hstep1 : Real.exp (κ * (s : ℝ)) ^ 2 * ((β j) ^ 2 * (√(V s ω)) ^ 2)
          ≤ Real.exp (2 * |κ| * (T : ℝ)) * ((β j) ^ 2 * (√(V s ω)) ^ 2) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
      have hstep2 : Real.exp (2 * |κ| * (T : ℝ)) * ((β j) ^ 2 * (√(V s ω)) ^ 2)
          ≤ Real.exp (2 * |κ| * (T : ℝ)) * ((β j) ^ 2 * |V s ω|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtsq (sq_nonneg (β j)))
          (Real.exp_nonneg _)
      rw [mul_pow, mul_pow]
      calc (Real.exp (κ * (s : ℝ))) ^ 2 * ((β j) ^ 2 * (√(V s ω)) ^ 2)
          ≤ Real.exp (2 * |κ| * (T : ℝ)) * ((β j) ^ 2 * (√(V s ω)) ^ 2) := hstep1
        _ ≤ Real.exp (2 * |κ| * (T : ℝ)) * ((β j) ^ 2 * |V s ω|) := hstep2
    refine le_trans (ENNReal.ofReal_le_ofReal hre) ?_
    rw [Real.eNorm_eq_ofReal_abs (V s ω), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← mul_assoc (Real.exp (2 * |κ| * (T : ℝ))) ((β j) ^ 2) |V s ω|,
        mul_comm (Real.exp (2 * |κ| * (T : ℝ))) ((β j) ^ 2)])
  have hint (ω : Ω) : ∫⁻ s in Ioc 0 T,
      ENNReal.ofReal ((Real.exp (κ * (s : ℝ)) * (β j * √(V s ω))) ^ 2) ∂timeMeasure
      ≤ ENNReal.ofReal ((β j) ^ 2) * ENNReal.ofReal (Real.exp (2 * |κ| * (T : ℝ)))
        * ((T : ℝ≥0∞) * runningSup (fun s ↦ V s ω) T) := by
    calc ∫⁻ s in Ioc 0 T,
        ENNReal.ofReal ((Real.exp (κ * (s : ℝ)) * (β j * √(V s ω))) ^ 2) ∂timeMeasure
        ≤ ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((β j) ^ 2)
            * ENNReal.ofReal (Real.exp (2 * |κ| * (T : ℝ))) * ‖V s ω‖ₑ ∂timeMeasure := by
          refine setLIntegral_mono' measurableSet_Ioc ?_
          intro s hs
          exact hpt s hs.2 ω
      _ = ENNReal.ofReal ((β j) ^ 2) * ENNReal.ofReal (Real.exp (2 * |κ| * (T : ℝ)))
            * ∫⁻ s in Ioc 0 T, ENNReal.ofReal |V s ω| ∂timeMeasure := by
          rw [lintegral_congr (fun s ↦ by rw [Real.eNorm_eq_ofReal_abs (V s ω)])]
          exact lintegral_const_mul _ ((ENNReal.continuous_ofReal.comp
            ((h.continuous ω).abs)).measurable)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by simp)
          calc ∫⁻ s in Ioc 0 T, ENNReal.ofReal |V s ω| ∂timeMeasure
              ≤ ∫⁻ s in Ioc 0 T, runningSup (fun s ↦ V s ω) T ∂timeMeasure :=
                setLIntegral_mono' measurableSet_Ioc fun s hs ↦ by
                  rw [← Real.eNorm_eq_ofReal_abs (V s ω)]
                  exact enorm_le_runningSup (fun s ↦ V s ω) hs.2
            _ = (T : ℝ≥0∞) * runningSup (fun s ↦ V s ω) T := by
                rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
                  ENNReal.ofReal_coe_nnreal, mul_comm]
  have hmeasS : AEMeasurable (fun ω ↦ runningSup (fun s ↦ V s ω) T) μ :=
    aemeasurable_runningSup (fun s ↦ ((h.adapted s).mono (ℱ.le s)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ (h.continuous ω).continuousOn)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((β j) ^ 2)
      * ENNReal.ofReal (Real.exp (2 * |κ| * (T : ℝ)))
      * ((T : ℝ≥0∞) * ∫⁻ ω, runningSup (fun s ↦ V s ω) T ∂μ))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hsup)) ?_
  · refine (lintegral_mono hint).trans_eq ?_
    rw [lintegral_const_mul'' _ (hmeasS.const_mul (T : ℝ≥0∞)),
      lintegral_const_mul'' (T : ℝ≥0∞) hmeasS]

/-- The shifted process `(V - θ) e^{κt}` minus its start is a pure stochastic integral with
square-integrable noise. -/
private lemma exists_shifted_pureNoise (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) :
    ∃ (σ' : J → ℝ≥0 → Ω → ℝ) (hσ' : ∀ j, PathwiseSquareIntegrable ℱ T (σ' j)),
      (∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((σ' j s ω) ^ 2) ∂timeMeasure ∂μ < ∞) ∧
      (∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ, (V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)
        = ∫ s in Ioc 0 t, (0 : ℝ≥0 → Ω → ℝ) s ω ∂timeMeasure
          + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω) ∧
      ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
        σ' j s ω = Real.exp (κ * (s : ℝ)) * (β j * √(V s ω)) := by
  have hVd := h.hasItoDifferential hBc
  have hft : ∀ t x : ℝ, HasDerivAt (fun s : ℝ ↦ (x - θ) * Real.exp (κ * s))
      ((x - θ) * (Real.exp (κ * t) * κ)) t := by
    intro t x
    have h1 : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using HasDerivAt.const_mul κ (hasDerivAt_id t)
    have h2 : HasDerivAt Real.exp (Real.exp (κ * t)) (κ * t) := Real.hasDerivAt_exp (κ * t)
    have h3 : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := h1
    simpa [Function.comp] using HasDerivAt.const_mul (x - θ)
      (HasDerivAt.comp (h₂ := Real.exp) (h := fun s : ℝ ↦ κ * s) (x := t) h2 h3)
  have hfx : ∀ t x : ℝ, HasDerivAt (fun u : ℝ ↦ (u - θ) * Real.exp (κ * t)) (Real.exp (κ * t)) x := by
    intro t x
    simpa using HasDerivAt.mul_const (HasDerivAt.sub_const θ (hasDerivAt_id x))
      (Real.exp (κ * t))
  have hfxx : ∀ t x : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (κ * t)) 0 x := by
    intro t x
    exact hasDerivAt_const x (Real.exp (κ * t))
  obtain ⟨x, a', σ', hσ', hx0, ha'p, hai, hae, hσe, he⟩ :=
    hVd.comp_time hBc h0 hft hfx hfxx (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  -- the drift of the shifted process vanishes along almost every path
  have hzero : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ, driftPath a' t ω = 0 := by
    intro t htω
    filter_upwards [hae] with ω hω
    have h1 : ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 T → a' s ω = 0 := by
      have h0 := (ae_restrict_iff' measurableSet_Ioc).mp hω
      filter_upwards [h0] with s hs0
      intro hsI
      rw [hs0 hsI]
      ring
    have h2 : ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t → a' s ω = 0 := by
      filter_upwards [h1] with s hs1
      intro hsI
      exact hs1 (Set.Ioc_subset_Ioc_right htω hsI)
    rw [driftPath, setIntegral_congr_ae measurableSet_Ioc h2]
    simp
  -- the start of the shifted process is `y - θ`
  have hV0 : V 0 =ᵐ[μ] y := IsScalarSDESolution.zero_ae hBc h
  have hx : x =ᵐ[μ] fun ω ↦ y ω - θ := by
    filter_upwards [he, hV0, ae_all_iff.2 fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)] with ω h1 h2 h3
    have hd0 : driftPath a' 0 ω = 0 := by
      rw [driftPath, Set.Ioc_self, setIntegral_empty]
    have hexp0 : Real.exp (κ * ((0 : ℝ≥0) : ℝ)) = 1 := by simp
    have heq := h1 0 zero_le
    have hsum0 : ∑ j, localItoMod (hB.filtered j) (hσ' j) 0 ω = 0 :=
      Finset.sum_eq_zero fun j _ ↦ h3 j
    rw [hd0, hsum0, hexp0, mul_one, h2] at heq
    simp only [add_zero] at heq
    rw [heq]
  refine ⟨σ', hσ', ?_, ?_, hσe⟩
  · intro j
    refine lt_top_iff_ne_top.2 ?_
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, ∫⁻ s in Ioc 0 T,
      ENNReal.ofReal ((Real.exp (κ * (s : ℝ)) * (β j * √(V s ω))) ^ 2) ∂timeMeasure ∂μ)
      (lintegral_noise_sq_ne_top hBc h hy j) ?_
    refine le_of_eq ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hσe j] with ω'' hω''
    have hω' : (fun s : ℝ≥0 ↦ σ' j s ω'') =ᵐ[timeMeasureT T]
        fun s : ℝ≥0 ↦ Real.exp (κ * (s : ℝ)) * (β j * √(V s ω'')) := hω''
    exact lintegral_congr_ae (hω'.fun_comp fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
  · intro t htω
    filter_upwards [he, hzero t htω, hx] with ω h1 h2 h3
    have h1' : (V t ω - θ) * Real.exp (κ * (t : ℝ))
        = x ω + driftPath a' t ω + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω :=
      h1 t htω
    rw [h3, h2] at h1'
    rw [h1']
    simp

/-- **The mean of the square-root diffusion** is the first rung of Bagaria's moment ladder
(ch. 14, Calculation 14.4): `E V_t = θ + (E y − θ) e^{−κt}`. The shifted process
`(V − θ) e^{κt}` is a pure stochastic integral (`exists_shifted_pureNoise`), so its mean vanishes
by the isometry and the mean solves `m' = κ (θ − m)` from `m(0) = E y`. -/
theorem integral_mean_eq (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, V t ω ∂μ = θ + (∫ ω, y ω ∂μ - θ) * Real.exp (-(κ * (t : ℝ))) := by
  obtain ⟨σ', hσ', hσ2', hshift, -⟩ := exists_shifted_pureNoise h0 hBc h hy
  have hαm0 : Measurable fun p : ℝ≥0 × Ω ↦ (0 : ℝ≥0 → Ω → ℝ) p.1 p.2 := measurable_const
  have hα20 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((0 : ℝ≥0 → Ω → ℝ) s ω ^ 2) ∂timeMeasure ∂μ
      < ∞ := by simp
  have hw : ∀ᵐ ω ∂μ, (V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)
      = 0 + ∫ s in Ioc 0 t, (0 : ℝ≥0 → Ω → ℝ) s ω ∂timeMeasure
        + ∑ j, localItoMod (hB.filtered j) (hσ' j) t ω := by
    filter_upwards [hshift t ht] with ω hω
    rw [zero_add]
    exact hω
  have hwl : MemLp (fun ω ↦ (V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)) 2 μ :=
    memLp_itoProcess (B := B) (P := μ) (γ := σ')
      (α := fun s ω ↦ (0 : ℝ≥0 → Ω → ℝ) s ω) (c := 0)
      (w := fun t' ω' ↦ (V t' ω' - θ) * Real.exp (κ * (t' : ℝ)) - (y ω' - θ))
      hB hBc hσ' hσ2' hαm0 hα20 ht hw
  have hwint : Integrable (fun ω ↦ (V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)) μ :=
    hwl.integrable one_le_two
  have hnoise : ∫ ω, (V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ) ∂μ = 0 := by
    rw [integral_itoProcess (B := B) (P := μ) (γ := σ')
      (α := fun s ω ↦ (0 : ℝ≥0 → Ω → ℝ) s ω) (c := 0)
      (w := fun t' ω' ↦ (V t' ω' - θ) * Real.exp (κ * (t' : ℝ)) - (y ω' - θ))
      hB hBc hσ' hσ2' hαm0 hα20 ht hw]
    simp
  have hzint : Integrable (fun ω ↦ y ω - θ) μ :=
    (hy.integrable one_le_two).sub (integrable_const θ)
  have hW : Integrable (fun ω ↦ (V t ω - θ) * Real.exp (κ * (t : ℝ))) μ := by
    rw [show (fun ω ↦ (V t ω - θ) * Real.exp (κ * (t : ℝ)))
      = fun ω ↦ ((V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)) + (y ω - θ) from by
        funext ω; ring]
    exact hwint.add hzint
  have hexp1 : Real.exp (-(κ * (t : ℝ))) * Real.exp (κ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpt : ∀ ω : Ω, V t ω
      = θ + Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) := by
    intro ω
    rw [← mul_assoc (Real.exp (-(κ * (t : ℝ)))) (V t ω - θ) (Real.exp (κ * (t : ℝ))),
      mul_comm (Real.exp (-(κ * (t : ℝ)))) (V t ω - θ),
      mul_assoc (V t ω - θ) (Real.exp (-(κ * (t : ℝ)))) (Real.exp (κ * (t : ℝ))), hexp1,
      mul_one]
    ring
  have hcongr : ∫ ω, V t ω ∂μ
      = ∫ ω, θ + Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) ∂μ :=
    integral_congr_ae (ae_of_all μ hpt)
  have hca : Integrable
      (fun ω ↦ Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ)))) μ :=
    hW.const_mul _
  have hiadd : ∫ ω, θ + Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) ∂μ
      = ∫ ω, θ ∂μ
        + ∫ ω, Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) ∂μ :=
    integral_add (integrable_const θ) hca
  have hiconst : ∫ ω, θ ∂μ = θ := by
    rw [integral_const, probReal_univ, one_smul]
  have hcmul : ∫ ω, Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) ∂μ
      = Real.exp (-(κ * (t : ℝ))) * ∫ ω, (V t ω - θ) * Real.exp (κ * (t : ℝ)) ∂μ :=
    integral_const_mul (Real.exp (-(κ * (t : ℝ))))
      (fun ω ↦ (V t ω - θ) * Real.exp (κ * (t : ℝ)))
  have hsplit : ∫ ω, (V t ω - θ) * Real.exp (κ * (t : ℝ)) ∂μ
      = ∫ ω, ((V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)) + (y ω - θ) ∂μ :=
    integral_congr_ae (ae_of_all μ fun ω ↦ by
      show (V t ω - θ) * Real.exp (κ * (t : ℝ))
        = ((V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)) + (y ω - θ)
      ring)
  have hsadd : ∫ ω, ((V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ)) + (y ω - θ) ∂μ
      = ∫ ω, (V t ω - θ) * Real.exp (κ * (t : ℝ)) - (y ω - θ) ∂μ + ∫ ω, y ω - θ ∂μ :=
    integral_add hwint hzint
  have hzsub : ∫ ω, y ω - θ ∂μ = ∫ ω, y ω ∂μ - θ := by
    have h0 : ∫ ω, y ω - θ ∂μ = ∫ ω, y ω ∂μ - ∫ ω, θ ∂μ :=
      integral_sub (hy.integrable one_le_two) (integrable_const θ)
    rw [h0, integral_const, probReal_univ, one_smul]
  calc ∫ ω, V t ω ∂μ
      = ∫ ω, θ + Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) ∂μ := hcongr
    _ = ∫ ω, θ ∂μ
        + ∫ ω, Real.exp (-(κ * (t : ℝ))) * ((V t ω - θ) * Real.exp (κ * (t : ℝ))) ∂μ := hiadd
    _ = θ + Real.exp (-(κ * (t : ℝ))) * ∫ ω, (V t ω - θ) * Real.exp (κ * (t : ℝ)) ∂μ := by
        rw [hiconst, hcmul]
    _ = θ + Real.exp (-(κ * (t : ℝ))) * (∫ ω, (V t ω - θ) * Real.exp (κ * (t : ℝ))
          - (y ω - θ) ∂μ + ∫ ω, y ω - θ ∂μ) := by rw [hsplit, hsadd]
    _ = θ + Real.exp (-(κ * (t : ℝ))) * (0 + (∫ ω, y ω ∂μ - θ)) := by rw [hnoise, hzsub]
    _ = θ + (∫ ω, y ω ∂μ - θ) * Real.exp (-(κ * (t : ℝ))) := by ring

/-- A sum of Itô integrals is orthogonal to every variable known at time zero that is square
integrable: the noise starts at zero and stays a martingale, so the conditional expectation of the
product on `ℱ 0` vanishes. -/
private lemma integral_mul_sum_localItoMod_eq_zero (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {σ : J → ℝ≥0 → Ω → ℝ} (hσ : ∀ j, PathwiseSquareIntegrable ℱ T (σ j))
    (hσ2 : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (σ j s ω ^ 2) ∂timeMeasure ∂μ < ∞)
    {z : Ω → ℝ} (hz : StronglyMeasurable[ℱ 0] z) (hz2 : MemLp z 2 μ)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, z ω * (∑ j, localItoMod (hB.filtered j) (hσ j) t ω) ∂μ = 0 := by
  -- the norm-form energy for the martingale lemma
  have hnorm : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs, pow_two, ← ENNReal.ofReal_mul (by positivity), ← pow_two,
      sq_abs]
  have hσ2n : ∀ j, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖σ j s ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
    intro j
    refine ne_top_of_le_ne_top (b := ∫⁻ ω, ∫⁻ s in Ioc 0 T,
      ENNReal.ofReal (σ j s ω ^ 2) ∂timeMeasure ∂μ) (lt_top_iff_ne_top.1 (hσ2 j)) ?_
    refine lintegral_mono fun ω ↦ ?_
    refine lintegral_mono fun s ↦ ?_
    rw [hnorm (σ j s ω)]
  obtain ⟨M, hMc, hMa, hMe⟩ := exists_martingale_sum_localItoMod h0 hB hBc hσ hσ2n
  -- `M t` is the sum, a.e., and is in `L²`
  have hαm0 : Measurable fun p : ℝ≥0 × Ω ↦ (0 : ℝ≥0 → Ω → ℝ) p.1 p.2 := measurable_const
  have hα20 : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((0 : ℝ≥0 → Ω → ℝ) s ω ^ 2) ∂timeMeasure ∂μ
      < ∞ := by simp
  have hwM : ∀ᵐ ω ∂μ, M t ω = 0 + ∫ s in Ioc 0 t, (0 : ℝ≥0 → Ω → ℝ) s ω ∂timeMeasure
      + ∑ j, localItoMod (hB.filtered j) (hσ j) t ω := by
    filter_upwards [hMe] with ω hω
    rw [hω t, min_eq_left ht]
    simp
  have hM2 : MemLp (fun ω ↦ M t ω) 2 μ :=
    memLp_itoProcess (B := B) (P := μ) (γ := σ) (α := fun s ω ↦ (0 : ℝ≥0 → Ω → ℝ) s ω) (c := 0)
      (w := M) hB hBc hσ hσ2 hαm0 hα20 ht hwM
  have hzM : Integrable (M t) μ := hM2.integrable one_le_two
  have hzprod : Integrable (fun ω ↦ z ω * M t ω) μ := hz2.integrable_mul hM2
  -- `M t` is the sum a.e.
  have hMt : (fun ω ↦ M t ω) =ᵐ[μ] fun ω ↦ ∑ j, localItoMod (hB.filtered j) (hσ j) t ω := by
    filter_upwards [hMe] with ω hω
    show M t ω = ∑ j, localItoMod (hB.filtered j) (hσ j) t ω
    rw [hω t, min_eq_left ht]
  -- the chain through the conditional expectation on `ℱ 0`
  have h1 : ∫ ω, z ω * M t ω ∂μ = ∫ ω, μ[fun ω' ↦ z ω' * M t ω' | ℱ 0] ω ∂μ :=
    (integral_condExp (ℱ.le 0)).symm
  have h2 : ∫ ω, μ[fun ω' ↦ z ω' * M t ω' | ℱ 0] ω ∂μ
      = ∫ ω, z ω * μ[M t | ℱ 0] ω ∂μ :=
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hz hzprod hzM)
  have h3 : ∫ ω, z ω * μ[M t | ℱ 0] ω ∂μ = ∫ ω, z ω * M 0 ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hMa.2 0 t (by positivity : (0 : ℝ≥0) ≤ t)] with ω hω
    show z ω * μ[M t | ℱ 0] ω = z ω * M 0 ω
    rw [hω]
  have hM0 : (M 0) =ᵐ[μ] 0 := by
    filter_upwards [hMe, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ j)]
      with ω h1 h2
    show M 0 ω = 0
    rw [h1 0, min_eq_left (by positivity : (0 : ℝ≥0) ≤ T)]
    exact Finset.sum_eq_zero fun j _ ↦ h2 j
  have h4 : ∫ ω, z ω * M 0 ω ∂μ = 0 := by
    have h5 : ∫ ω, z ω * M 0 ω ∂μ = ∫ ω, 0 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hM0] with ω hω
      show z ω * M 0 ω = 0
      rw [hω]
      simp
    rw [h5, integral_zero]
  have hfinal : ∫ ω, z ω * (∑ j, localItoMod (hB.filtered j) (hσ j) t ω) ∂μ
      = ∫ ω, z ω * M t ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hMt] with ω hω
    show z ω * (∑ j, localItoMod (hB.filtered j) (hσ j) t ω) = z ω * M t ω
    rw [← hω]
  rw [hfinal, h1, h2, h3, h4]

end IsSquareRootDiffusion

end MathFinLib
