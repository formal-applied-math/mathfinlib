/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import MathFinLib.Probability.Brownian.SDE.LpEstimate
public import MathFinLib.Probability.Brownian.SDE.SquareRootDiffusion
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Moments of a diffusion with affine drift and quadratic squared volatility

Let `X` solve `dX = b(t, X) dt + ∑ⱼ σⱼ(t, X) dBʲ` on `[0, T]` and suppose that along its path
`b = b₀ + b₁ X` and `∑ⱼ σⱼ² = c₀ + c₁ X + c₂ X²`. Then every integer moment of order `p ≥ 2` of
the start passes to the whole path. The generator
`L p = (b₀ + b₁ x) p' + ½ (c₀ + c₁ x + c₂ x²) p''` does not raise the degree of a polynomial, and
the moments up to order `n` solve the linear system `m' = M m`, where `M` is the matrix of `L` on
the monomials. Hence `m t = exp (t M) (m 0)`: no density is needed. Ornstein–Uhlenbeck,
square-root, geometric Brownian and Jacobi-type equations are all of this form.

## Main definitions

* `diffusionGenerator`: `L` on real polynomials.
* `momentMatrix`: the matrix of `L` on `1, x, …, xⁿ`.

## Main results

* `forall_exists_natDegree_le_iff_affine_quadratic`: `μ f' + ½ s f''` maps each polynomial to one
  of no larger degree exactly when `μ` is affine and `s` is at most quadratic.
* `IsScalarSDESolution.lintegral_runningSup_pow_ne_top`: the path has the start's moments of
  order `p ≥ 2`.
* `IsScalarSDESolution.integral_eval_eq`: `E p(X t) = E p(X 0) + ∫₀ᵗ E (L p)(X s) ds`.
* `IsScalarSDESolution.integral_pow_eq_exp`: the moment vector is `exp (t M)` applied to its start.
* `IsSquareRootDiffusion.integral_eq`, `IsSquareRootDiffusion.variance_eq`: the mean and the
  variance of the square-root diffusion.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 14, Calculation 14.4
  and eq. (14.1), (14.2): the Ornstein–Uhlenbeck case (the matrix printed there is the transpose of
  `momentMatrix`); Calculation 14.9: which drifts and volatilities preserve polynomials
* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A Theory of the Term Structure of Interest
  Rates*][CoxIngersollRoss1985]: the variance of the square-root rate from a constant start

## Tags

polynomial diffusion, polynomial process, moments, infinitesimal generator, matrix exponential,
square-root diffusion, Ornstein–Uhlenbeck process, mean reversion, MSC 60H10, MSC 60J60
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.FilteredIto
open scoped NNReal ENNReal Matrix

namespace MathFinLib

/-- The generator `p ↦ (b₀ + b₁ x) p' + ½ (c₀ + c₁ x + c₂ x²) p''` on real polynomials. -/
def diffusionGenerator (b₀ b₁ c₀ c₁ c₂ : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (C b₀ + C b₁ * X) * derivative p
    + C (1 / 2) * (C c₀ + C c₁ * X + C c₂ * X ^ 2) * derivative (derivative p)

theorem eval_diffusionGenerator (b₀ b₁ c₀ c₁ c₂ : ℝ) (p : ℝ[X]) (x : ℝ) :
    (diffusionGenerator b₀ b₁ c₀ c₁ c₂ p).eval x = (b₀ + b₁ * x) * (derivative p).eval x
      + 1 / 2 * (c₀ + c₁ * x + c₂ * x ^ 2) * (derivative (derivative p)).eval x := by
  simp [diffusionGenerator]

/-- **A diffusion generator raises the degree of no polynomial exactly when its drift `μ` is
affine and its squared volatility `s` is at most quadratic.** Neither function is assumed to be a
polynomial, or even measurable. -/
theorem forall_exists_natDegree_le_iff_affine_quadratic (μ s : ℝ → ℝ) :
    (∀ p : ℝ[X], ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ ∀ x,
        μ x * (derivative p).eval x + s x / 2 * (derivative (derivative p)).eval x = q.eval x) ↔
      ∃ m v : ℝ[X], m.natDegree ≤ 1 ∧ v.natDegree ≤ 2 ∧ μ = (m.eval ·) ∧ s = (v.eval ·) := by
  constructor
  · intro h
    obtain ⟨m, hm, hm'⟩ := h X
    obtain ⟨q, hq, hq'⟩ := h (X ^ 2)
    rw [natDegree_X] at hm
    rw [natDegree_X_pow] at hq
    have hμ (x : ℝ) : μ x = m.eval x := by simpa using hm' x
    refine ⟨m, q - C 2 * X * m, hm, ?_, funext hμ, funext fun x ↦ ?_⟩
    · refine natDegree_sub_le_of_le hq (natDegree_mul_le_of_le (m := 1) (n := 1) ?_ hm)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · have h2 := hq' x
      simp [hμ] at h2
      simp
      linear_combination h2
  · rintro ⟨m, v, hm, hv, rfl, rfl⟩ p
    refine ⟨m * derivative p + C (1 / 2) * v * derivative (derivative p), ?_, fun x ↦ by
      simp only [eval_add, eval_mul, eval_C]; ring⟩
    refine natDegree_add_le_of_degree_le ?_ ?_
    · by_cases h : p.natDegree = 0
      · rw [derivative_of_natDegree_zero h]; simp
      exact natDegree_mul_le.trans (by have := natDegree_derivative_le p; omega)
    · by_cases h : (derivative p).natDegree = 0
      · rw [derivative_of_natDegree_zero h]; simp
      refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le p
      have := natDegree_derivative_le (derivative p)
      have := (natDegree_C_mul_le (1 / 2 : ℝ) v).trans hv
      omega

theorem natDegree_diffusionGenerator_le (b₀ b₁ c₀ c₁ c₂ : ℝ) (p : ℝ[X]) :
    (diffusionGenerator b₀ b₁ c₀ c₁ c₂ p).natDegree ≤ p.natDegree := by
  obtain ⟨q, hq, h⟩ := (forall_exists_natDegree_le_iff_affine_quadratic
    ((C b₀ + C b₁ * X).eval ·) ((C c₀ + C c₁ * X + C c₂ * X ^ 2).eval ·)).2
    ⟨_, _, by compute_degree, by compute_degree, rfl, rfl⟩ p
  have : diffusionGenerator b₀ b₁ c₀ c₁ c₂ p = q := Polynomial.funext fun x ↦ by
    rw [eval_diffusionGenerator, ← h x]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  rwa [this]

/-- The matrix of `diffusionGenerator` on the monomials `1, x, …, xⁿ`: the row `k` holds the
coefficients of `L xᵏ`. -/
def momentMatrix (b₀ b₁ c₀ c₁ c₂ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j ↦ (diffusionGenerator b₀ b₁ c₀ c₁ c₂ (X ^ (k : ℕ))).coeff j

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {b : ℝ≥0 → ℝ → ℝ} {σ : ℝ≥0 → ℝ → J → ℝ} {T : ℝ≥0} {y : Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
  {b₀ b₁ c₀ c₁ c₂ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- A path whose maximum up to `T` has a finite `p`-th moment is in `Lᵖ` at each earlier time. -/
private theorem memLp_of_lintegral_runningSup_pow_ne_top
    (hm : ∀ s, AEStronglyMeasurable (Y s) μ) {p : ℕ} (hp : p ≠ 0)
    (h : ∫⁻ ω, runningSup (fun s ↦ Y s ω) T ^ p ∂μ ≠ ∞) {s : ℝ≥0} (hs : s ≤ T) :
    MemLp (Y s) p μ := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by exact_mod_cast hp)
    (ENNReal.natCast_ne_top _) (hm s)).2 ?_
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  exact (lintegral_mono fun ω ↦ pow_le_pow_left₀ (zero_le ..)
    (enorm_le_runningSup (fun s ↦ Y s ω) hs) _).trans_lt h.lt_top

namespace FilteredIto.IsScalarSDESolution

/-- **The path has the moments of the start**, of every integer order
`p ≥ 2`. Only the growth of the coefficients along the path is
used: affine drift and `∑ⱼ σⱼ² = c₀ + c₁ X + c₂ X²`. -/
theorem lintegral_runningSup_pow_ne_top (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hbm : Measurable (Function.uncurry b)) (h : IsScalarSDESolution hB b σ T y Y)
    (hb : ∀ᵐ ω ∂μ, ∀ s ≤ T, b s (Y s ω) = b₀ + b₁ * Y s ω)
    (hσ : ∀ᵐ ω ∂μ, ∀ s ≤ T, ∑ j, σ s (Y s ω) j ^ 2 = c₀ + c₁ * Y s ω + c₂ * Y s ω ^ 2)
    {p : ℕ} (hp : 2 ≤ p) (hy : MemLp y p μ) :
    ∫⁻ ω, runningSup (fun s ↦ Y s ω) T ^ p ∂μ ≠ ∞ := by
  set A : ℝ := 1 + |c₀| + |c₁| + |c₂| with hA
  set K : ℝ≥0 := (|b₁| + A).toNNReal with hK
  set G : ℝ≥0 := (|b₀| + A).toNNReal with hG
  have hA0 : 0 ≤ A := by positivity
  -- linear growth, as `runningSup` sees it
  have key (ω : Ω) (s : ℝ≥0) (z : ℝ≥0) (hz : (z : ℝ) ≤ K * |Y s ω| + G) :
      (z : ℝ≥0∞) ≤ K * runningSup (fun r (_ : Unit) ↦ Y r ω) s + G := by
    have h1 : ‖fun _ : Unit ↦ Y s ω‖ₑ ≤ runningSup (fun r (_ : Unit) ↦ Y r ω) s :=
      enorm_le_runningSup (fun r (_ : Unit) ↦ Y r ω) le_rfl
    rw [enorm_unit] at h1
    refine le_trans ?_ (add_le_add (mul_le_mul_right h1 _) le_rfl)
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    simpa using hz
  have hKc : (K : ℝ) = |b₁| + A := Real.coe_toNNReal _ (by positivity)
  have hGc : (G : ℝ) = |b₀| + A := Real.coe_toNNReal _ (by positivity)
  have hIto := IsSDESolution.hasItoDifferential (b := fun t x _ ↦ b t (x ()))
    (σ := fun t x _ ↦ σ t (x ())) hBc
    (hbm.comp (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)) |>
      fun h ↦ measurable_pi_iff.2 fun _ ↦ h) h
  have hle := lintegral_runningSup_rpow_le_of_affine (hB := hB) (K := K) (G := fun _ _ ↦ G)
    (D := fun t ω (_ : Unit) ↦ Y t ω) (p := p) hBc (by exact_mod_cast hp)
    (IsSDESolution.adapted h) (IsSDESolution.continuous h) hIto ?_ ?_
  rotate_left
  · filter_upwards [hb] with ω hω
    refine (ae_lt_timeMeasureT T).mono fun s hs ↦ key ω s ‖_‖₊ ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ ?_
    rw [Real.norm_eq_abs, hω s hs.le, hKc, hGc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (Y s ω), mul_nonneg hA0 (abs_nonneg (Y s ω))]
  · filter_upwards [hσ] with ω hω
    refine (ae_lt_timeMeasureT T).mono fun s hs ↦ key ω s ‖_‖₊ ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    have h1 : σ s (Y s ω) j ^ 2 ≤ (A * (1 + |Y s ω|)) ^ 2 := by
      refine (Finset.single_le_sum (f := fun j ↦ σ s (Y s ω) j ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans ?_
      rw [hω s hs.le, ← sq_abs (Y s ω)]
      have h2 : c₁ * Y s ω ≤ |c₁| * |Y s ω| := (le_abs_self _).trans_eq (abs_mul _ _)
      have h3 : c₂ * |Y s ω| ^ 2 ≤ |c₂| * |Y s ω| ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have h4 : A ≤ A ^ 2 := by
        refine le_self_pow₀ ?_ two_ne_zero
        rw [hA]
        linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂]
      have h5 : |c₀| + |c₁| * |Y s ω| + |c₂| * |Y s ω| ^ 2 ≤ A * (1 + |Y s ω|) ^ 2 := by
        rw [hA]
        nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg (Y s ω),
          sq_nonneg (Y s ω), mul_nonneg (abs_nonneg c₀) (abs_nonneg (Y s ω)),
          mul_nonneg (abs_nonneg c₂) (abs_nonneg (Y s ω)),
          mul_nonneg (abs_nonneg c₁) (sq_nonneg (|Y s ω|)),
          mul_nonneg (abs_nonneg c₀) (sq_nonneg (|Y s ω|))]
      rw [mul_pow]
      exact (add_le_add (add_le_add (le_abs_self c₀) h2) h3).trans
        (h5.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
    rw [Real.norm_eq_abs, hKc, hGc]
    refine (abs_le_of_sq_le_sq h1 (by positivity)).trans ?_
    nlinarith [mul_nonneg (abs_nonneg b₁) (abs_nonneg (Y s ω)), abs_nonneg b₀]
  have e (ω : Ω) : runningSup (fun r (_ : Unit) ↦ Y r ω) T = runningSup (fun r ↦ Y r ω) T := by
    simp only [runningSup, enorm_unit]
  have h0 : ∫⁻ ω, ‖fun _ : Unit ↦ Y 0 ω‖ₑ ^ (p : ℝ) ∂μ = ∫⁻ ω, ‖y ω‖ₑ ^ p ∂μ := by
    refine lintegral_congr_ae ((h.zero_ae hBc).mono fun ω hω ↦ ?_)
    simp only [enorm_unit, hω, ENNReal.rpow_natCast]
  simp only [e, ENNReal.rpow_natCast] at hle h0
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩))
    hle
  · rw [h0]
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := (p : ℝ≥0∞))
      (by exact_mod_cast (by omega : p ≠ 0)) (ENNReal.natCast_ne_top p) hy.eLpNorm_lt_top
    simpa using this.ne
  · simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ,
      timeMeasure_Ioc]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top

/-- One integrable variable dominates the powers `k ≤ n` of the path. -/
private theorem exists_forall_abs_pow_le (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hbm : Measurable (Function.uncurry b)) (h : IsScalarSDESolution hB b σ T y Y)
    (hb : ∀ᵐ ω ∂μ, ∀ s ≤ T, b s (Y s ω) = b₀ + b₁ * Y s ω)
    (hσ : ∀ᵐ ω ∂μ, ∀ s ≤ T, ∑ j, σ s (Y s ω) j ^ 2 = c₀ + c₁ * Y s ω + c₂ * Y s ω ^ 2)
    {n : ℕ} (hy : MemLp y (max n 2 : ℕ) μ) :
    ∃ R : Ω → ℝ, (∀ᵐ ω ∂μ, ∀ s ≤ T, ∀ k ≤ n, |Y s ω| ^ k ≤ R ω) ∧ Integrable R μ := by
  set m : ℕ := max n 2
  set S : Ω → ℝ≥0∞ := fun ω ↦ runningSup (fun s ↦ Y s ω) T
  have hS : Measurable S := measurable_runningSup (fun s ↦ (h.adapted s).mono (ℱ.le s))
    h.continuous measurable_const measurable_id
  have hfin := h.lintegral_runningSup_pow_ne_top hBc hbm hb hσ (le_max_right n 2) hy
  have hae : ∀ᵐ ω ∂μ, S ω ≠ ∞ := (ae_lt_top (hS.pow_const m) hfin).mono fun ω hω h' ↦ by
    rw [h', ENNReal.top_pow (by omega)] at hω
    exact lt_irrefl _ hω
  refine ⟨fun ω ↦ 1 + (S ω ^ m).toReal, hae.mono fun ω hω s hs k hk ↦ ?_,
    (integrable_const 1).add (integrable_toReal_of_lintegral_ne_top
      (hS.pow_const m).aemeasurable hfin)⟩
  have h1 : |Y s ω| ≤ (S ω).toReal := by
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono hω (enorm_le_runningSup (fun s ↦ Y s ω) hs)
  change |Y s ω| ^ k ≤ 1 + (S ω ^ m).toReal
  rw [ENNReal.toReal_pow]
  rcases le_total |Y s ω| 1 with h2 | h2
  · exact (pow_le_one₀ (abs_nonneg _) h2).trans (le_add_of_nonneg_right (by positivity))
  · exact ((pow_le_pow_right₀ h2 (hk.trans (le_max_left n 2))).trans
      (pow_le_pow_left₀ (abs_nonneg _) h1 _)).trans (le_add_of_nonneg_left zero_le_one)

/-- **Dynkin's formula for polynomials.** With affine drift and quadratic squared volatility along
the path, `E p(X t) = E p(X 0) + ∫₀ᵗ E (L p)(X s) ds` for every polynomial `p` of degree at most
`n`, when the start has a moment of order `max n 2`. -/
theorem integral_eval_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hbm : Measurable (Function.uncurry b)) (h : IsScalarSDESolution hB b σ T y Y)
    (hb : ∀ᵐ ω ∂μ, ∀ s ≤ T, b s (Y s ω) = b₀ + b₁ * Y s ω)
    (hσ : ∀ᵐ ω ∂μ, ∀ s ≤ T, ∑ j, σ s (Y s ω) j ^ 2 = c₀ + c₁ * Y s ω + c₂ * Y s ω ^ 2)
    {n : ℕ} (hy : MemLp y (max n 2 : ℕ) μ) {p : ℝ[X]} (hp : p.natDegree ≤ n) {t : ℝ≥0}
    (ht : t ≤ T) :
    ∫ ω, p.eval (Y t ω) ∂μ = ∫ ω, p.eval (Y 0 ω) ∂μ + ∫ s in Ioc 0 t,
      ∫ ω, (diffusionGenerator b₀ b₁ c₀ c₁ c₂ p).eval (Y s ω) ∂μ ∂timeMeasure := by
  obtain ⟨R, hR, hRi⟩ := h.exists_forall_abs_pow_le hBc hbm hb hσ hy
  have hbound (q : ℝ[X]) (hq : q.natDegree ≤ n) : ∀ᵐ ω ∂μ, ∀ s ≤ T,
      |q.eval (Y s ω)| ≤ (∑ k ∈ Finset.range (n + 1), |q.coeff k|) * R ω := by
    filter_upwards [hR] with ω hω s hs
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hω s hs k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
      (abs_nonneg _)
  set q := diffusionGenerator b₀ b₁ c₀ c₁ c₂ p with hq
  have hqn : q.natDegree ≤ n := (natDegree_diffusionGenerator_le ..).trans hp
  have hYm : Measurable (Function.uncurry Y) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := Y) h.continuous
      fun s ↦ (h.adapted s).mono (ℱ.le s)).measurable
  have hqm : Measurable (Function.uncurry fun s ω ↦ q.eval (Y s ω)) :=
    q.continuous.measurable.comp hYm
  have hprod : Integrable (Function.uncurry fun s ω ↦ q.eval (Y s ω))
      ((timeMeasure.restrict (Ioc 0 t)).prod μ) := by
    have : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (Integrable.comp_snd (hRi.const_mul (∑ k ∈ Finset.range (n + 1), |q.coeff k|))
      (timeMeasure.restrict (Ioc 0 t))).mono' hqm.aestronglyMeasurable ?_
    have hprodae : ∀ᵐ z ∂(timeMeasure.restrict (Ioc 0 t)).prod μ,
        z.1 ∈ Ioc 0 t ∧ ∀ s ≤ T, |q.eval (Y s z.2)|
          ≤ (∑ k ∈ Finset.range (n + 1), |q.coeff k|) * R z.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
        (Measure.quasiMeasurePreserving_snd.ae (hbound q hqn))
    exact hprodae.mono fun z hz ↦ hz.2 _ (hz.1.2.trans ht)
  -- Itô's formula for `p(X)`
  have hIto := ((h.hasItoDifferential hBc hbm).nullAugmentation hBc).comp_scalar hBc le_sup_right
    isOpen_univ (g := fun x ↦ p.eval x)
    (by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) p 2).contDiffOn) (ae_of_all _ fun _ _ _ ↦
      mem_univ _)
  have hd : deriv (fun x ↦ p.eval x) = fun x ↦ (derivative p).eval x :=
    funext fun x ↦ p.deriv
  have hdrift : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      deriv (fun x ↦ p.eval x) (Y s ω) * b s (Y s ω) + 1 / 2 *
        (deriv (deriv fun x ↦ p.eval x) (Y s ω) * ∑ j, σ s (Y s ω) j * σ s (Y s ω) j)
        = q.eval (Y s ω) := by
    filter_upwards [hb, hσ] with ω h1 h2
    refine (ae_lt_timeMeasureT T).mono fun s hs ↦ ?_
    simp only [hd, Polynomial.deriv, ← pow_two]
    rw [h1 s hs.le, h2 s hs.le, hq, eval_diffusionGenerator]
    ring
  have hX := hIto.congr (Y := fun s ω ↦ p.eval (Y s ω)) (b := fun s ω ↦ q.eval (Y s ω))
    (ae_of_all _ fun _ _ _ ↦ rfl) hdrift fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have hsup : ∫⁻ ω, runningSup (fun s ↦ p.eval (Y s ω)) T ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (hRi.const_mul
      (∑ k ∈ Finset.range (n + 1), |p.coeff k|)).lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hbound p hp] with ω hω
    refine runningSup_le fun s hs ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hω s hs)
  have hdi : ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖q.eval (Y s ω)‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (hRi.const_mul
      (∑ k ∈ Finset.range (n + 1), |q.coeff k|)).lintegral_lt_top.ne
      (ENNReal.coe_ne_top (r := T))) ?_
    rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hbound q hqn] with ω hω
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans_eq (by rw [setLIntegral_const,
      timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal])
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hω s hs.2)
  have key := (HasItoDifferential.setIntegral_eq (hB := hB) hBc hX
    (fun s ↦ (p.continuous.measurable.comp ((h.adapted s).mono (ℱ.le s)).measurable
      ).aestronglyMeasurable) hsup hdi (zero_le : 0 ≤ t) ht MeasurableSet.univ).2
  simp only [setIntegral_univ] at key
  rw [key, integral_integral_swap hprod]

/-- The moments along the path are continuous in time and solve `m' = M m`. -/
private theorem hasDerivWithinAt_integral_pow (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hbm : Measurable (Function.uncurry b)) (h : IsScalarSDESolution hB b σ T y Y)
    (hb : ∀ᵐ ω ∂μ, ∀ s ≤ T, b s (Y s ω) = b₀ + b₁ * Y s ω)
    (hσ : ∀ᵐ ω ∂μ, ∀ s ≤ T, ∑ j, σ s (Y s ω) j ^ 2 = c₀ + c₁ * Y s ω + c₂ * Y s ω ^ 2)
    {n : ℕ} (hy : MemLp y (max n 2 : ℕ) μ) :
    ContinuousOn (fun (s : ℝ) (k : Fin (n + 1)) ↦ ∫ ω, Y s.toNNReal ω ^ (k : ℕ) ∂μ)
        (Icc 0 (T : ℝ)) ∧
      ∀ s ∈ Ico 0 (T : ℝ), HasDerivWithinAt
        (fun (s : ℝ) (k : Fin (n + 1)) ↦ ∫ ω, Y s.toNNReal ω ^ (k : ℕ) ∂μ)
        (momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ fun k : Fin (n + 1) ↦
          ∫ ω, Y s.toNNReal ω ^ (k : ℕ) ∂μ) (Ici s) s := by
  set m : ℝ → Fin (n + 1) → ℝ := fun s k ↦ ∫ ω, Y s.toNNReal ω ^ (k : ℕ) ∂μ
  -- the integral equation
  have heq (k : Fin (n + 1)) {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) :
      m u k = m 0 k + ∫ x in (0)..u, (momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ m x) k := by
    have hk : (X ^ (k : ℕ) : ℝ[X]).natDegree ≤ n := by
      rw [natDegree_X_pow]; exact Nat.lt_succ_iff.1 k.2
    have hle : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h1 := h.integral_eval_eq hBc hbm hb hσ hy hk hle
    simp only [eval_pow, eval_X] at h1
    have hae : ∀ s : ℝ≥0, s ≤ T → ∫ ω, (diffusionGenerator b₀ b₁ c₀ c₁ c₂ (X ^ (k : ℕ))).eval
        (Y s ω) ∂μ = (momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ m s) k := by
      intro s hs
      have hint (j : ℕ) (hj : j ≤ n) : Integrable (fun ω ↦ Y s ω ^ j) μ := by
        have hS := h.lintegral_runningSup_pow_ne_top hBc hbm hb hσ (le_max_right n 2) hy
        have hmem : MemLp (Y s) (max n 2 : ℕ) μ := memLp_of_lintegral_runningSup_pow_ne_top
          (fun s ↦ ((h.adapted s).mono (ℱ.le s)).aestronglyMeasurable) (by omega) hS hs
        have := (hmem.mono_exponent (p := (j : ℝ≥0∞))
          (by exact_mod_cast hj.trans (le_max_left n 2))).integrable_norm_pow'
        refine (integrable_norm_iff (hmem.aestronglyMeasurable.pow j)).1 ?_
        simpa only [Pi.pow_apply, norm_pow] using this
      have hdeg : (diffusionGenerator b₀ b₁ c₀ c₁ c₂ (X ^ (k : ℕ))).natDegree < n + 1 :=
        Nat.lt_succ_of_le ((natDegree_diffusionGenerator_le ..).trans hk)
      simp only [eval_eq_sum_range' hdeg, Finset.sum_range]
      rw [integral_finsetSum _ fun (j : Fin (n + 1)) _ ↦ (hint j (Nat.lt_succ_iff.1
        j.2)).const_mul _]
      simp only [integral_const_mul, Matrix.mulVec, dotProduct, momentMatrix, Matrix.of_apply, m,
        Real.toNNReal_coe]
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hae s (hs.2.trans hle),
      ItoIntegralL2.timeMeasure_Ioc_eq_interval
        (g := fun x ↦ (momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ m x) k),
      Real.coe_toNNReal u hu.1] at h1
    simp only [m, Real.toNNReal_coe] at h1
    simpa only [m, Real.toNNReal_zero] using h1
  -- continuity by dominated convergence
  have hc : ContinuousOn m (Icc 0 (T : ℝ)) := by
    refine continuousOn_pi.2 fun k ↦ ?_
    obtain ⟨R, hR, hRi⟩ := h.exists_forall_abs_pow_le hBc hbm hb hσ hy
    refine continuousOn_of_dominated (bound := R)
      (fun s _ ↦ (((h.adapted _).mono (ℱ.le _)).aestronglyMeasurable.pow _))
      (fun s hs ↦ hR.mono fun ω hω ↦ ?_) hRi
      (ae_of_all _ fun ω ↦ (((h.continuous ω).comp continuous_real_toNNReal).pow _).continuousOn)
    rw [norm_pow, Real.norm_eq_abs]
    exact hω _ (Real.toNNReal_le_iff_le_coe.2 hs.2) _ (Nat.lt_succ_iff.1 k.2)
  refine ⟨hc, fun s hs ↦ hasDerivWithinAt_pi.2 fun k ↦ ?_⟩
  have hg : ContinuousOn (fun x ↦ (momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ m x) k) (Icc 0 (T : ℝ)) :=
    ((continuous_apply k).comp (Continuous.matrix_mulVec (A := fun _ ↦
      momentMatrix b₀ b₁ c₀ c₁ c₂ n) continuous_const continuous_id)).comp_continuousOn hc
  have hsI : s ∈ Icc 0 (T : ℝ) := Ico_subset_Icc_self hs
  have hmem : Icc 0 (T : ℝ) ∈ 𝓝[>] s := mem_of_superset (Ioo_mem_nhdsGT hs.2) fun x hx ↦
    ⟨hs.1.trans hx.1.le, hx.2.le⟩
  have hd : HasDerivWithinAt (fun u ↦ ∫ x in (0)..u, (momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ m x) k)
      ((momentMatrix b₀ b₁ c₀ c₁ c₂ n *ᵥ m s) k) (Ici s) s :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable)
      ⟨_, hmem, hg.aestronglyMeasurable measurableSet_Icc⟩ ((hg s hsI).mono_of_mem_nhdsWithin hmem)
  have hmemI : Icc 0 (T : ℝ) ∈ 𝓝[Ici s] s := mem_of_superset (Ico_mem_nhdsGE hs.2) fun x hx ↦
    ⟨hs.1.trans hx.1, hx.2.le⟩
  exact (hd.const_add (m 0 k)).congr_of_eventuallyEq
    (mem_of_superset hmemI fun u hu ↦ heq k hu) (heq k hsI)

/-- **The moments are the matrix exponential.** With affine drift and quadratic squared volatility
along the path, and a start with a moment of order `max n 2`, the vector `(E X tᵏ)_{k ≤ n}` is
`exp (t M)` applied to `(E X 0ᵏ)_{k ≤ n}`, where `M = momentMatrix` is the generator on the
monomials. -/
theorem integral_pow_eq_exp (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hbm : Measurable (Function.uncurry b)) (h : IsScalarSDESolution hB b σ T y Y)
    (hb : ∀ᵐ ω ∂μ, ∀ s ≤ T, b s (Y s ω) = b₀ + b₁ * Y s ω)
    (hσ : ∀ᵐ ω ∂μ, ∀ s ≤ T, ∑ j, σ s (Y s ω) j ^ 2 = c₀ + c₁ * Y s ω + c₂ * Y s ω ^ 2)
    {n : ℕ} (hy : MemLp y (max n 2 : ℕ) μ) {t : ℝ≥0} (ht : t ≤ T) :
    (fun k : Fin (n + 1) ↦ ∫ ω, Y t ω ^ (k : ℕ) ∂μ)
      = NormedSpace.exp ((t : ℝ) • momentMatrix b₀ b₁ c₀ c₁ c₂ n)
        *ᵥ fun k : Fin (n + 1) ↦ ∫ ω, y ω ^ (k : ℕ) ∂μ := by
  open scoped Matrix.Norms.Operator in
  set M := momentMatrix b₀ b₁ c₀ c₁ c₂ n with hM
  set v := fun k : Fin (n + 1) ↦ ∫ ω, y ω ^ (k : ℕ) ∂μ with hv
  obtain ⟨hc, hd⟩ := h.hasDerivWithinAt_integral_pow hBc hbm hb hσ hy
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := M.mulVecLin.toContinuousLinearMap
  open scoped Matrix.Norms.Operator in
  have hg (s : ℝ) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v)
      (M *ᵥ (NormedSpace.exp (s • M) *ᵥ v)) s := by
    let Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
      ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap
    rw [Matrix.mulVec_mulVec]
    exact Φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' M s)
  have h0 : (fun k : Fin (n + 1) ↦ ∫ ω, Y (0 : ℝ).toNNReal ω ^ (k : ℕ) ∂μ) = v := by
    funext k
    rw [Real.toNNReal_zero]
    exact integral_congr_ae ((h.zero_ae hBc).mono fun ω hω ↦ by simp only [hω])
  have huniq := ODE_solution_unique (v := fun _ ↦ L) (K := ‖L‖₊) (a := 0) (b := (T : ℝ))
    (f := fun (s : ℝ) (k : Fin (n + 1)) ↦ ∫ ω, Y s.toNNReal ω ^ (k : ℕ) ∂μ)
    (g := fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v) (fun _ ↦ L.lipschitzWith) hc hd
    (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ (hg s).hasDerivWithinAt)
    (by rw [h0]; simp [NormedSpace.exp_zero])
  have key := huniq (show (t : ℝ) ∈ Icc 0 (T : ℝ) from ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩)
  simpa only [Real.toNNReal_coe] using key

end FilteredIto.IsScalarSDESolution

namespace IsSquareRootDiffusion

variable {κ θ : ℝ} {β : J → ℝ} {V : ℝ≥0 → Ω → ℝ}

/-- The ladder of the square-root diffusion at the first two rungs:
`m₁' = κ (θ - m₁)` and `m₂' = (2 κ θ + ∑ⱼ βⱼ²) m₁ - 2 κ m₂`. -/
private theorem hasDerivWithinAt_moments (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) (hκθ : 0 ≤ κ * θ)
    (hy0 : ∀ᵐ ω ∂μ, 0 ≤ y ω) :
    let m := fun (k : ℕ) (s : ℝ) ↦ ∫ ω, V s.toNNReal ω ^ k ∂μ
    (ContinuousOn (m 1) (Icc 0 (T : ℝ)) ∧ ContinuousOn (m 2) (Icc 0 (T : ℝ))) ∧
      ∀ s ∈ Ico 0 (T : ℝ), HasDerivWithinAt (m 1) (κ * θ - κ * m 1 s) (Ici s) s ∧
        HasDerivWithinAt (m 2) ((2 * (κ * θ) + ∑ j, β j ^ 2) * m 1 s - 2 * κ * m 2 s)
          (Ici s) s := by
  intro m
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = ∑ j, β j ^ 2 := ⟨_, rfl⟩
  rw [← hξ]
  have hpos := h.ae_forall_nonneg hBc hκθ hy0
  have hb : ∀ᵐ ω ∂μ, ∀ s ≤ T, κ * (θ - V s ω) = κ * θ + -κ * V s ω :=
    ae_of_all _ fun _ _ _ ↦ by ring
  have hσ : ∀ᵐ ω ∂μ, ∀ s ≤ T, ∑ j, (β j * √(V s ω)) ^ 2
      = 0 + ξ * V s ω + 0 * V s ω ^ 2 := by
    filter_upwards [hpos] with ω hω s hs
    simp only [mul_pow, Real.sq_sqrt (hω s hs), ← Finset.sum_mul, ← hξ, zero_add, zero_mul,
      add_zero]
  obtain ⟨hc, hd⟩ := IsScalarSDESolution.hasDerivWithinAt_integral_pow (b := fun _ v ↦ κ * (θ - v))
    (σ := fun _ v j ↦ β j * √v) (n := 2) hBc (holderCoeff_squareRoot κ θ β T).measurable_drift h
    hb hσ (by simpa using hy)
  refine ⟨⟨continuousOn_pi.1 hc 1, continuousOn_pi.1 hc 2⟩, fun s hs ↦ ?_⟩
  have h1 := hasDerivWithinAt_pi.1 (hd s hs) 1
  have h2 := hasDerivWithinAt_pi.1 (hd s hs) 2
  have e1 : diffusionGenerator (κ * θ) (-κ) 0 ξ 0 X = C (κ * θ) + C (-κ) * X := by
    simp [diffusionGenerator]
  have e2 : diffusionGenerator (κ * θ) (-κ) 0 ξ 0 (X ^ 2)
      = C (2 * (κ * θ) + ξ) * X + C (-(2 * κ)) * X ^ 2 := by
    refine Polynomial.funext fun x ↦ ?_
    simp [eval_diffusionGenerator]
    ring
  have hm0 : m 0 s = 1 := by simp [m]
  constructor
  · refine h1.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, momentMatrix, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
    norm_num [m]
    rw [e1]
    simp [coeff_C, coeff_X]
    ring
  · refine h2.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, momentMatrix, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
    norm_num [m]
    rw [e2]
    simp only [coeff_add, neg_mul, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
    ring

/-- **The mean of the square-root diffusion**: `E V t = θ + (E y - θ) e^{-κ t}`, for a
square-integrable start. Neither a sign of the start nor of `κ θ` is needed: the drift is affine on
the whole line. For the squared Ornstein–Uhlenbeck construction of the process, `cirVariance_mean`
states the same formula. -/
theorem integral_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, V t ω ∂μ = θ + (∫ ω, y ω ∂μ - θ) * Real.exp (-(κ * t)) := by
  set S : Ω → ℝ≥0∞ := fun ω ↦ runningSup (fun s ↦ V s ω) T
  have hS : Measurable S := measurable_runningSup (fun s ↦ (h.adapted s).mono (ℱ.le s))
    h.continuous measurable_const measurable_id
  have hS2 : ∫⁻ ω, S ω ^ 2 ∂μ ≠ ∞ :=
    (holderCoeff_squareRoot κ θ β T).lintegral_runningSup_sq_ne_top hBc h hy
  have hae : ∀ᵐ ω ∂μ, S ω ≠ ∞ := (ae_lt_top (hS.pow_const 2) hS2).mono fun ω hω h' ↦ by
    simp [h'] at hω
  -- `1 + S²` is integrable and dominates `1`, `|V|` and hence the coefficients
  set R : Ω → ℝ := fun ω ↦ 1 + (S ω ^ 2).toReal with hR
  have hRi : Integrable R μ := (integrable_const 1).add
    (integrable_toReal_of_lintegral_ne_top (hS.pow_const 2).aemeasurable hS2)
  have hR1 (ω : Ω) : 1 ≤ R ω := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hVR : ∀ᵐ ω ∂μ, ∀ s ≤ T, |V s ω| ≤ R ω := hae.mono fun ω hω s hs ↦ by
    have h1 : |V s ω| ≤ (S ω).toReal := by
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono hω (enorm_le_runningSup (fun s ↦ V s ω) hs)
    rw [hR]
    dsimp only
    rw [ENNReal.toReal_pow]
    nlinarith [sq_nonneg ((S ω).toReal - 1 / 2)]
  have hVm : Measurable (Function.uncurry V) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := V) h.continuous
      fun s ↦ (h.adapted s).mono (ℱ.le s)).measurable
  have hbound (a : ℝ≥0 → Ω → ℝ) (c : ℝ)
      (hc : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖a s ω‖ₑ ≤ ENNReal.ofReal (c * R ω)) :
      ∫⁻ ω, ∫⁻ s in Ioc 0 T, ‖a s ω‖ₑ ∂timeMeasure ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (hRi.const_mul c).lintegral_lt_top.ne
      (ENNReal.coe_ne_top (r := T))) ?_
    rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae (hc.mono fun ω hω ↦ ?_)
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hω s hs.2).trans_eq (by
      rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.ofReal_coe_nnreal])
  set m : ℝ → ℝ := fun s ↦ ∫ ω, V s.toNNReal ω ∂μ with hm
  have h0 : m 0 = ∫ ω, y ω ∂μ := by
    simp only [hm, Real.toNNReal_zero]
    exact integral_congr_ae (IsScalarSDESolution.zero_ae hBc h)
  have hint (s : ℝ≥0) (hs : s ≤ T) : Integrable (V s) μ :=
    hRi.mono' ((h.adapted s).mono (ℱ.le s)).aestronglyMeasurable (hVR.mono fun ω hω ↦ hω s hs)
  have hc : ContinuousOn m (Icc 0 (T : ℝ)) :=
    continuousOn_of_dominated (bound := R)
      (fun s _ ↦ ((h.adapted _).mono (ℱ.le _)).aestronglyMeasurable)
      (fun s hs ↦ hVR.mono fun ω hω ↦ hω _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) hRi
      (ae_of_all _ fun ω ↦ ((h.continuous ω).comp continuous_real_toNNReal).continuousOn)
  -- Itô's formula in the mean for the identity
  have heq {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) : m u = m 0 + ∫ x in (0)..u, (κ * θ - κ * m x) := by
    have hle : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have key := (HasItoDifferential.integral_comp_eq (hB := hB) hBc (h.hasItoDifferential hBc) hVm
      (measurable_const.mul (measurable_const.sub hVm))
      (fun j ↦ measurable_const.mul hVm.sqrt)
      (hbound _ (|κ| * (|θ| + 1)) (hVR.mono fun ω hω s hs ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        refine (abs_sub _ _).trans ?_
        nlinarith [hω s hs, hR1 ω, abs_nonneg θ]))
      (fun j ↦ by
        have h2 := hbound (fun s ω ↦ (β j * √(V s ω)) ^ 2) (β j ^ 2) (hVR.mono fun ω hω s hs ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          rcases le_total 0 (V s ω) with h3 | h3
          · rw [Real.sq_sqrt h3]
            exact (le_abs_self _).trans (hω s hs)
          · rw [Real.sqrt_eq_zero_of_nonpos h3, zero_pow two_ne_zero]
            exact zero_le_one.trans (hR1 ω))
        simpa only [eNorm_pow] using h2)
      (f := id) contDiff_id (C₁ := 1) (C₂ := 0) (by simp) (by simp)
      (hint 0 zero_le) hle).2
    have hd : deriv (deriv (id : ℝ → ℝ)) = fun _ ↦ 0 := by
      rw [deriv_id']
      exact deriv_const' 1
    simp only [hd, deriv_id, id, one_mul, zero_mul, mul_zero, add_zero] at key
    have hae' : ∀ s : ℝ≥0, s ≤ T → ∫ ω, κ * (θ - V s ω) ∂μ = κ * θ - κ * m s := fun s hs ↦ by
      rw [integral_const_mul, integral_sub (integrable_const _) (hint s hs), integral_const,
        probReal_univ, one_smul, mul_sub]
      simp only [hm, Real.toNNReal_coe]
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hae' s (hs.2.trans hle),
      ItoIntegralL2.timeMeasure_Ioc_eq_interval (g := fun x ↦ κ * θ - κ * m x),
      Real.coe_toNNReal u hu.1] at key
    simp only [hm, Real.toNNReal_coe] at key
    simpa only [hm, Real.toNNReal_zero] using key
  have hd : ∀ s ∈ Ico 0 (T : ℝ), HasDerivWithinAt m (κ * θ - κ * m s) (Ici s) s := fun s hs ↦ by
    have hg : ContinuousOn (fun x ↦ κ * θ - κ * m x) (Icc 0 (T : ℝ)) :=
      continuousOn_const.sub (continuousOn_const.mul hc)
    have hsI : s ∈ Icc 0 (T : ℝ) := Ico_subset_Icc_self hs
    have hmem : Icc 0 (T : ℝ) ∈ 𝓝[>] s := mem_of_superset (Ioo_mem_nhdsGT hs.2) fun x hx ↦
      ⟨hs.1.trans hx.1.le, hx.2.le⟩
    have hmemI : Icc 0 (T : ℝ) ∈ 𝓝[Ici s] s := mem_of_superset (Ico_mem_nhdsGE hs.2) fun x hx ↦
      ⟨hs.1.trans hx.1, hx.2.le⟩
    have hI : HasDerivWithinAt (fun u ↦ ∫ x in (0)..u, (κ * θ - κ * m x)) (κ * θ - κ * m s)
        (Ici s) s := intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable)
      ⟨_, hmem, hg.aestronglyMeasurable measurableSet_Icc⟩ ((hg s hsI).mono_of_mem_nhdsWithin hmem)
    exact (hI.const_add (m 0)).congr_of_eventuallyEq
      (mem_of_superset hmemI fun u hu ↦ heq hu) (heq hsI)
  have key := constant_of_has_deriv_right_zero (a := 0) (b := (T : ℝ))
    (f := fun s ↦ (m s - θ) * Real.exp (κ * s))
    ((hc.sub continuousOn_const).mul (by fun_prop))
    (fun s hs ↦ (((hd s hs).sub_const θ).mul
      (((hasDerivAt_id s).const_mul κ).exp.hasDerivWithinAt)).congr_deriv (by
        simp only [id]; ring)) t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  simp only [mul_zero, Real.exp_zero, mul_one, h0] at key
  rw [← key, Real.exp_neg, mul_inv_cancel_right₀ (Real.exp_pos _).ne']
  simp [hm]

/-- **The variance of the square-root diffusion**, for a nonnegative square-integrable start,
`κ θ ≥ 0` and `κ ≠ 0`: with `ξ² = ∑ⱼ βⱼ²`,
`Var V t = e^{-2κt} Var y + ξ² (θ (1 - e^{-2κt}) / 2κ + (E y - θ) (e^{-κt} - e^{-2κt}) / κ)`. -/
theorem variance_eq (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : IsSquareRootDiffusion hB κ θ β T y V) (hy : MemLp y 2 μ) (hκθ : 0 ≤ κ * θ)
    (hy0 : ∀ᵐ ω ∂μ, 0 ≤ y ω) (hκ : κ ≠ 0) {t : ℝ≥0} (ht : t ≤ T) :
    Var[V t; μ] = Real.exp (-(2 * κ * t)) * Var[y; μ]
      + (∑ j, β j ^ 2) * (θ * (1 - Real.exp (-(2 * κ * t))) / (2 * κ)
        + (∫ ω, y ω ∂μ - θ) * (Real.exp (-(κ * t)) - Real.exp (-(2 * κ * t))) / κ) := by
  obtain ⟨⟨hc1, hc2⟩, hd⟩ := h.hasDerivWithinAt_moments hBc hy hκθ hy0
  set m := fun (k : ℕ) (s : ℝ) ↦ ∫ ω, V s.toNNReal ω ^ k ∂μ with hm
  set ξ := ∑ j, β j ^ 2
  set a := ∫ ω, y ω ∂μ - θ with ha
  have hV0 : V 0 =ᵐ[μ] y := IsScalarSDESolution.zero_ae hBc h
  have hmem : MemLp (V t) 2 μ := mod_cast memLp_of_lintegral_runningSup_pow_ne_top (p := 2)
    (fun s ↦ ((h.adapted s).mono (ℱ.le s)).aestronglyMeasurable) two_ne_zero
    ((holderCoeff_squareRoot κ θ β T).lintegral_runningSup_sq_ne_top hBc h hy) ht
  have h01 : m 1 0 = ∫ ω, y ω ∂μ := by
    simp only [hm, pow_one, Real.toNNReal_zero]
    exact integral_congr_ae hV0
  have h02 : m 2 0 = ∫ ω, y ω ^ 2 ∂μ := by
    simp only [hm, Real.toNNReal_zero]
    exact integral_congr_ae (hV0.mono fun ω hω ↦ by simp only [hω])
  have h1 : ∀ s ∈ Icc 0 (T : ℝ), m 1 s = θ + a * Real.exp (-(κ * s)) := fun s hs ↦ by
    have := h.integral_eq hBc hy (Real.toNNReal_le_iff_le_coe.2 hs.2)
    simpa only [hm, pow_one, Real.coe_toNNReal s hs.1] using this
  -- `e^{2κs}` times the variance, minus its primitive, is constant
  set F : ℝ → ℝ := fun s ↦ (m 2 s - m 1 s ^ 2) * Real.exp (2 * κ * s)
    - ξ * (θ * Real.exp (2 * κ * s) / (2 * κ) + a * Real.exp (κ * s) / κ) with hF
  have key := constant_of_has_deriv_right_zero (a := 0) (b := (T : ℝ)) (f := F)
    (((hc2.sub (hc1.pow 2)).mul (by fun_prop)).sub (by fun_prop))
    (fun s hs ↦ by
      have e1 := ((hasDerivAt_id s).const_mul (2 * κ)).exp.hasDerivWithinAt (s := Ici s)
      have e2 := ((hasDerivAt_id s).const_mul κ).exp.hasDerivWithinAt (s := Ici s)
      refine ((((hd s hs).2.sub ((hd s hs).1.pow 2)).mul e1).sub
        ((((e1.const_mul θ).div_const (2 * κ)).add ((e2.const_mul a).div_const κ)).const_mul
          ξ)).congr_deriv ?_
      have hsplit : Real.exp (2 * κ * s) = Real.exp (κ * s) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num [mul_assoc]
      simp only [id, Pi.sub_apply, Pi.pow_apply]
      rw [h1 s (Ico_subset_Icc_self hs), Real.exp_neg, hsplit]
      have := (Real.exp_pos (κ * s)).ne'
      field_simp
      ring_nf
      field_simp
      ring) t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  have hvar : Var[V t; μ] = m 2 t - m 1 t ^ 2 := by
    rw [variance_eq_sub hmem]
    simp [hm]
  have hvary : Var[y; μ] = m 2 0 - m 1 0 ^ 2 := by
    rw [variance_eq_sub hy, h01, h02]
    rfl
  simp only [hF, mul_zero, Real.exp_zero, mul_one] at key
  rw [hvar, hvary]
  have hsplit : Real.exp (2 * κ * t) = Real.exp (κ * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num [mul_assoc]
  rw [hsplit] at key
  rw [Real.exp_neg, Real.exp_neg, hsplit]
  have hE := (Real.exp_pos (κ * t)).ne'
  field_simp at key ⊢
  linear_combination key

end IsSquareRootDiffusion

end MathFinLib
