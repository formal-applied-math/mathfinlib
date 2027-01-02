/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import MathFinLib.Probability.Gaussian.PolynomialStein
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The forward equation with constant coefficients

`IsWeakForwardFlow afn bfn T ρ` says that a flow of probability measures `ρ : ℝ → Measure ℝ`
solves, on `[0, T]`, the integrated weak forward equation with coefficient functions `afn`,
`bfn : ℝ → ℝ → ℝ`: for every test `g` whose first three derivatives are bounded,

`∫ g dρ s = ∫ g dρ 0 + ∫ x in 0..s, (∫ g' · afn x dρ x + ½ ∫ g'' · bfn x dρ x)`,

and the generator integrand is interval-integrable (so the interval integral is not a junk
value). `MathFinLib.GyongyMimicry.gyongy_mimicry_of_flowUnique` is stated with it: the laws of the
two processes it compares are such flows, and its hypothesis `hunique` says that two flows with
the same start agree.

For constant coefficients (`afn ≡ b`, `bfn ≡ v`) the equation is solved here. Tested against the
real waves `x ↦ Re (z e^{iξx})`, it says that the characteristic function `φ_s(ξ)` of `ρ s` solves
one complex linear equation, `φ_s = φ_0 + ∫₀ˢ (ibξ - vξ²/2) φ_r dr`. Hence
`φ_s = φ_0 exp((ibξ - vξ²/2) s)`, the flow is fixed by its start, and for `v ≥ 0` it is
`ρ s = ρ 0 ∗ N(bs, vs)`.

Conversely, for `v ≥ 0`, `s ↦ μ ∗ N(bs, vs)` is a flow when `μ` has a first moment. The moment is
needed because `x ↦ x` is a test function: with `b ≠ 0`, `v ≥ 0` and `T > 0` no flow on `[0, T]` starts from a law
without one.

## Main definitions

* `IsWeakForwardFlow`: a flow of probability measures `ρ` solves, on `[0, T]`, the integrated
  weak forward equation with coefficient functions `afn`, `bfn`, tested against `g` with
  bounded first three derivatives, with interval-integrable generator integrand.

## Main results

* `IsWeakForwardFlow.charFun_eq`: the characteristic function of a constant-coefficient flow.
* `weakForwardUniqueConst`: two flows solving `IsWeakForwardFlow` with the same constant
  coefficients `b` and `v` and the same initial law coincide at every time `s ∈ (0, T]`.
* `IsWeakForwardFlow.eq_conv_gaussianReal`: for `v ≥ 0`, `ρ s = ρ 0 ∗ N(bs, vs)` on `(0, T]`.
* `isWeakForwardFlow_const_iff`: for `v ≥ 0` and `ρ 0` with a first moment, `ρ` is a flow if and
  only if `ρ s = ρ 0 ∗ N(bs, vs)` on `(0, T]`.
* `isWeakForwardFlow_conv_gaussianReal`: for `v ≥ 0` and `μ` with a first moment, the convolution
  is a flow that starts from `μ`.
* `IsWeakForwardFlow.integrable_id`: if `b ≠ 0`, `v ≥ 0` and `T > 0`, the initial law of a flow has
  a first moment.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [Stroock and Varadhan, *Multidimensional Diffusion Processes*][StroockVaradhan1979]

## Tags

Fokker–Planck equation, weak forward equation, uniqueness of flows, Gyöngy mimicking,
characteristic function, Volterra equation, Gaussian convolution, MSC 60J60, MSC 60E10, MSC 35K10
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open Complex (I I_sq)

/-- `ρ` is a flow of probability measures solving, on `[0, T]`, the integrated weak forward
equation with coefficient functions `afn`, `bfn`, for every test `g` with `HasDerivAt` chain
`g, g', g'', g'''` and bounded `g', g'', g'''`. The generator integrand is required to be
interval-integrable, so the interval integral in the identity is a genuine one. -/
def IsWeakForwardFlow (afn bfn : ℝ → ℝ → ℝ) (T : ℝ) (ρ : ℝ → Measure ℝ) : Prop :=
  (∀ s, IsProbabilityMeasure (ρ s)) ∧
  ∀ (g g' g'' g''' : ℝ → ℝ) (C1 C2 C3 : ℝ),
    (∀ x, HasDerivAt g (g' x) x) → (∀ x, HasDerivAt g' (g'' x) x) →
    (∀ x, HasDerivAt g'' (g''' x) x) →
    (∀ x, |g' x| ≤ C1) → (∀ x, |g'' x| ≤ C2) → (∀ x, |g''' x| ≤ C3) →
    ∀ s ∈ Set.Ioc 0 T,
      (∫ y, g y ∂(ρ s) = ∫ y, g y ∂(ρ 0)
        + ∫ x in (0)..s,
          ((∫ y, g' y * afn x y ∂(ρ x)) + 1 / 2 * (∫ y, g'' y * bfn x y ∂(ρ x)))) ∧
      IntervalIntegrable
        (fun x => (∫ y, g' y * afn x y ∂(ρ x)) + 1 / 2 * (∫ y, g'' y * bfn x y ∂(ρ x)))
        volume 0 s

/-- The constant-coefficient identity of `IsWeakForwardFlow`, with the constants pulled out
of the pairings. -/
private lemma IsWeakForwardFlow.const_identity {b v T : ℝ} {ρ : ℝ → Measure ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ)
    {g g' g'' g''' : ℝ → ℝ} {C1 C2 C3 : ℝ}
    (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (h3 : ∀ x, HasDerivAt g'' (g''' x) x)
    (hb1 : ∀ x, |g' x| ≤ C1) (hb2 : ∀ x, |g'' x| ≤ C2) (hb3 : ∀ x, |g''' x| ≤ C3)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 T) :
    (∫ y, g y ∂(ρ s) = ∫ y, g y ∂(ρ 0)
      + ∫ r in (0)..s, (b * ∫ y, g' y ∂(ρ r) + v / 2 * ∫ y, g'' y ∂(ρ r))) ∧
    IntervalIntegrable
      (fun r => b * ∫ y, g' y ∂(ρ r) + v / 2 * ∫ y, g'' y ∂(ρ r)) volume 0 s := by
  have hw : (fun r => (∫ y, g' y * b ∂(ρ r)) + 1 / 2 * (∫ y, g'' y * v ∂(ρ r)))
      = fun r => b * ∫ y, g' y ∂(ρ r) + v / 2 * ∫ y, g'' y ∂(ρ r) :=
    funext fun r => by rw [integral_mul_const, integral_mul_const]; ring
  simpa only [hw] using hρ.2 g g' g'' g''' C1 C2 C3 h1 h2 h3 hb1 hb2 hb3 s hs

/-! ### The Fourier pairing

The test functions are `x ↦ Re (z e^{iξx})`, one for each complex `z`. Differentiation multiplies
`z` by `iξ`, so the generator `b · (·)' + v/2 · (·)''` multiplies it by `ibξ - vξ²/2`. -/

/-- The real wave `x ↦ Re (z e^{iξx})`. -/
private noncomputable def wave (ξ : ℝ) (z : ℂ) (x : ℝ) : ℝ := (z * Complex.exp (ξ * x * I)).re

private lemma hasDerivAt_wave (ξ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (wave ξ z) (wave ξ (I * ξ * z) x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ (ξ : ℂ) * y * I) (ξ * I) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (ξ : ℂ)).mul_const I
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h.cexp.const_mul z)).congr_deriv ?_
  simp only [wave, Complex.reCLM_apply]
  congr 1
  ring

private lemma abs_wave_le (ξ : ℝ) (z : ℂ) (x : ℝ) : |wave ξ z x| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integral_wave (μ : Measure ℝ) [IsFiniteMeasure μ] (ξ : ℝ) (z : ℂ) :
    ∫ x, wave ξ z x ∂μ = (z * charFun μ ξ).re := by
  have hi : Integrable (fun x : ℝ ↦ z * Complex.exp (ξ * x * I)) μ :=
    .of_bound (by fun_prop) ‖z‖ (ae_of_all _ fun x ↦ by
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [charFun_apply_real, ← integral_const_mul]
  exact integral_re hi

/-- The characteristic function of a constant-coefficient flow solves the linear Volterra equation
`φ_s = φ_0 + ∫₀ˢ (ibξ - vξ²/2) φ_r dr`. -/
private lemma IsWeakForwardFlow.charFun_volterra {b v T : ℝ} {ρ : ℝ → Measure ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ) (ξ : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) :
    charFun (ρ s) ξ = charFun (ρ 0) ξ
      + ∫ r in (0)..s, (b * ξ * I - v * ξ ^ 2 / 2) * charFun (ρ r) ξ ∧
    IntervalIntegrable (fun r ↦ (b * ξ * I - v * ξ ^ 2 / 2) * charFun (ρ r) ξ) volume 0 s := by
  have := hρ.1
  set F : ℝ → ℂ := fun r ↦ (b * ξ * I - v * ξ ^ 2 / 2) * charFun (ρ r) ξ with hF
  have key (z : ℂ) : (z * charFun (ρ s) ξ).re = (z * charFun (ρ 0) ξ).re
      + ∫ r in (0)..s, (z * F r).re ∧ IntervalIntegrable (fun r ↦ (z * F r).re) volume 0 s := by
    have h := hρ.const_identity (hasDerivAt_wave ξ z) (hasDerivAt_wave ξ _) (hasDerivAt_wave ξ _)
      (abs_wave_le ξ _) (abs_wave_le ξ _) (abs_wave_le ξ _) hs
    have hw (r : ℝ) : b * (I * ξ * z * charFun (ρ r) ξ).re
        + v / 2 * (I * ξ * (I * ξ * z) * charFun (ρ r) ξ).re = (z * F r).re := by
      rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.add_re, hF]
      congr 1
      push_cast
      linear_combination (v / 2 * ξ ^ 2 * z * charFun (ρ r) ξ) * I_sq
    simpa only [integral_wave, hw] using h
  obtain ⟨hre, hire⟩ := key 1
  obtain ⟨him, hiim⟩ := key (-I)
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at hre hire him hiim
  have hint : IntervalIntegrable F volume 0 s := by
    rw [intervalIntegrable_iff] at hire hiim ⊢
    exact Integrable.re_im_iff.1 ⟨hire, hiim⟩
  refine ⟨Complex.ext ?_ ?_, hint⟩
  · rw [Complex.add_re, hre]
    exact congrArg _ (Complex.reCLM.intervalIntegral_comp_comm hint)
  · rw [Complex.add_im, him]
    exact congrArg _ (Complex.imCLM.intervalIntegral_comp_comm hint)

/-- **The characteristic function of a constant-coefficient flow.** If `ρ` solves the weak forward
equation with constant drift `b` and constant variance `v` on `[0, T]`, then
`φ_s(ξ) = φ_0(ξ) exp((ibξ - vξ²/2) s)` for `s ∈ (0, T]`. The sign of `v` is free. -/
theorem IsWeakForwardFlow.charFun_eq {b v T : ℝ} {ρ : ℝ → Measure ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ) (ξ : ℝ) :
    ∀ s ∈ Set.Ioc (0 : ℝ) T, charFun (ρ s) ξ
      = charFun (ρ 0) ξ * Complex.exp ((b * ξ * I - v * ξ ^ 2 / 2) * s) := by
  intro s hs
  set c : ℂ := b * ξ * I - v * ξ ^ 2 / 2
  set φ : ℝ → ℂ := fun r ↦ charFun (ρ r) ξ
  have hT : 0 ≤ T := hs.1.le.trans hs.2
  have hprim : ∀ r ∈ Set.Icc 0 T, φ r = ODE.picard (fun _ y ↦ c * y) 0 (φ 0) φ r := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | h0
    · simp
    · exact (hρ.charFun_volterra ξ ⟨h0, hr.2⟩).1
  have hcont : ContinuousOn φ (Set.Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (hρ.charFun_volterra ξ ⟨hs.1.trans_le hs.2, le_rfl⟩).2 Set.left_mem_uIcc
    rw [Set.uIcc_of_le hT] at h
    exact (continuousOn_const.add h).congr hprim
  have hderiv {r : ℝ} (hr : r ∈ Set.Icc 0 T) : HasDerivWithinAt φ (c * φ r) (Set.Icc 0 T) r :=
    (ODE.hasDerivWithinAt_picard_Icc (f := fun _ y ↦ c * y) (u := Set.univ)
      (Set.left_mem_Icc.2 hT) (by fun_prop) hcont (fun _ _ ↦ Set.mem_univ _) (φ 0) hr).congr
      hprim (hprim r hr)
  have hexp (r : ℝ) :
      HasDerivAt (fun r : ℝ ↦ Complex.exp (-c * r)) (Complex.exp (-c * r) * -c) r := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-c)).cexp
  have hconst := constant_of_has_deriv_right_zero (f := fun r ↦ φ r * Complex.exp (-c * r))
    (hcont.mul (by fun_prop)) (fun r hr ↦ by
      refine (((hderiv (Set.Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr)).mul (hexp r).hasDerivWithinAt).congr_deriv ?_
      ring) s (Set.Ioc_subset_Icc_self hs)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  change φ s = φ 0 * _
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

/-- **Weak uniqueness for the constant-coefficient forward equation.** Two flows solving
`IsWeakForwardFlow` with the same constant coefficients (`afn ≡ b`, `bfn ≡ v`) and the same
initial law coincide at every time in `(0, T]`. -/
theorem weakForwardUniqueConst {ρ η : ℝ → Measure ℝ} {b v T : ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ)
    (hη : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T η)
    (hstart : ρ 0 = η 0) :
    ∀ s ∈ Set.Ioc (0 : ℝ) T, ρ s = η s := by
  intro s hs
  have := hρ.1 s
  have := hη.1 s
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [hρ.charFun_eq ξ s hs, hη.charFun_eq ξ s hs, hstart]

/-- **A constant-coefficient weak forward flow is the initial law convolved with a Gaussian**:
for `v ≥ 0`, `ρ_s = ρ_0 ∗ N(bs, vs)` for `s ∈ (0, T]`. No moment of `ρ_0` is assumed. -/
theorem IsWeakForwardFlow.eq_conv_gaussianReal {b v T : ℝ} (hv : 0 ≤ v) {ρ : ℝ → Measure ℝ}
    (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ) :
    ∀ s ∈ Set.Ioc (0 : ℝ) T, ρ s = ρ 0 ∗ gaussianReal (b * s) (v * s).toNNReal := by
  intro s hs
  have := hρ.1
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [hρ.charFun_eq ξ s hs, charFun_conv, charFun_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg hv hs.1.le)]
  congr 2
  push_cast
  ring

/-! ### The Gaussian convolution is a flow

`ρ_0 ∗ N(bs, vs)` is the law of `x + bs + √v √s z` under `ρ_0 ⊗ N(0, 1)`. Its pairing with a test
function is differentiable in `s > 0`, and Gaussian integration by parts turns the factor
`√v z / (2√s)` from the chain rule into the second-order term. -/

section Convolution

variable {μ : Measure ℝ} {b v : ℝ}

/-- The point reached at time `s` from `p.1` with the normal draw `p.2`. -/
private noncomputable def endpoint (b v s : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + (b * s + √v * √s * p.2)

private lemma continuous_endpoint (b v : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ ↦ endpoint b v q.1 q.2 := by
  unfold endpoint; fun_prop

private lemma integral_conv_eq (hv : 0 ≤ v) {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ y, g y ∂(μ ∗ gaussianReal (b * s) (v * s).toNNReal)
      = ∫ p, g (endpoint b v s p) ∂(μ.prod (gaussianReal 0 1)) := by
  have hm : Measurable fun z ↦ b * s + √v * √s * z := by fun_prop
  have h := Measure.map_prod_map μ (gaussianReal 0 1) measurable_id hm
  rw [Measure.map_id] at h
  have hlaw : gaussianReal (b * s) (v * s).toNNReal
      = (gaussianReal 0 1).map fun z ↦ b * s + √v * √s * z := by
    refine Eq.trans ?_ (hasLaw_const_add_mul_of_stdNormal HasLaw.id (b * s) (√v * √s)).map_eq.symm
    congr 1
    refine NNReal.eq ((Real.coe_toNNReal _ (mul_nonneg hv hs)).trans ?_)
    change v * s = (√v * √s) ^ 2
    rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hs]
  rw [hlaw, Measure.conv, h,
    Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) hg.aestronglyMeasurable]
  rfl

variable [IsProbabilityMeasure μ]

/-- A test function with bounded derivative has one integrable bound along the endpoints for all
times in `[0, S]`. -/
private lemma exists_integrable_bound_comp_endpoint (hμ : Integrable id μ) {g g' : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ x, HasDerivAt g (g' x) x) (hb1 : ∀ x, |g' x| ≤ C) (S : ℝ) :
    ∃ G : ℝ × ℝ → ℝ, Integrable G (μ.prod (gaussianReal 0 1)) ∧
      ∀ s ∈ Set.Icc 0 S, ∀ p, |g (endpoint b v s p)| ≤ G p := by
  have hz : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine ⟨fun p ↦ |g 0| + C * (|b| * S) + C * |p.1| + C * (√v * √S) * |p.2|,
    ((integrable_const _).add ((hμ.comp_fst _).abs.const_mul C)).add
      ((hz.comp_snd μ).abs.const_mul _), fun s hs p ↦ ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb1 0)
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (h1 x).hasDerivWithinAt) (fun x _ ↦ hb1 x) (Set.mem_univ 0)
    (Set.mem_univ (endpoint b v s p))
  have he : |endpoint b v s p| ≤ |p.1| + (|b| * S + √v * √S * |p.2|) := by
    refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
    rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (by positivity : 0 ≤ √v * √s)]
    gcongr <;> exact hs.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hlip
  nlinarith [abs_sub_abs_le_abs_sub (g (endpoint b v s p)) (g 0),
    mul_le_mul_of_nonneg_left he hC]

private lemma continuous_integral_comp_endpoint {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hb : ∀ x, |g x| ≤ C) :
    Continuous fun s ↦ ∫ p, g (endpoint b v s p) ∂(μ.prod (gaussianReal 0 1)) :=
  have hc := hg.comp (continuous_endpoint b v)
  continuous_of_dominated (bound := fun _ ↦ C)
    (fun s ↦ (hc.comp (Continuous.prodMk_right s)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ hb _) (integrable_const C)
    (ae_of_all _ fun p ↦ hc.comp (Continuous.prodMk_left p))

/-- The pairing of `ρ_0 ∗ N(bs, vs)` with a test function satisfies the forward equation in
differential form at each `s > 0`. -/
private lemma hasDerivAt_integral_comp_endpoint (hv : 0 ≤ v) (hμ : Integrable id μ)
    {g g' g'' : ℝ → ℝ} {C1 C2 : ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) (hg'' : Continuous g'')
    (hb1 : ∀ x, |g' x| ≤ C1) (hb2 : ∀ x, |g'' x| ≤ C2) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ∫ p, g (endpoint b v r p) ∂(μ.prod (gaussianReal 0 1)))
      (b * ∫ p, g' (endpoint b v s p) ∂(μ.prod (gaussianReal 0 1))
        + v / 2 * ∫ p, g'' (endpoint b v s p) ∂(μ.prod (gaussianReal 0 1))) s := by
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (h1 x).continuousAt
  have hg' : Continuous g' := continuous_iff_continuousAt.2 fun x ↦ (h2 x).continuousAt
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans (hb1 0)
  have he (r : ℝ) : Continuous (endpoint b v r) :=
    (continuous_endpoint b v).comp (Continuous.prodMk_right r)
  have hz : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hd {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
      HasDerivAt (fun r ↦ endpoint b v r p) (b + √v / (2 * √r) * p.2) r := by
    refine ((((hasDerivAt_id r).const_mul b).add
      (((Real.hasDerivAt_sqrt hr.ne').const_mul √v).mul_const p.2)).const_add p.1).congr_deriv ?_
    ring
  have hbd (p : ℝ × ℝ) {r : ℝ} (hr : s / 2 < r) :
      ‖g' (endpoint b v r p) * (b + √v / (2 * √r) * p.2)‖
        ≤ C1 * |b| + C1 * (√v / (2 * √(s / 2))) * |p.2| := by
    rw [Real.norm_eq_abs, abs_mul, mul_assoc, ← mul_add]
    refine mul_le_mul (hb1 _) ((abs_add_le _ _).trans (add_le_add_right ?_ _)) (abs_nonneg _) hC1
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √v / (2 * √r))]
    have : 0 < √(s / 2) := Real.sqrt_pos.2 (half_pos hs)
    gcongr
  obtain ⟨G, hG, hgG⟩ := exists_integrable_bound_comp_endpoint (b := b) (v := v) hμ h1 hb1 s
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.prod (gaussianReal 0 1)) (Ioi_mem_nhds (half_lt_self hs))
    (F := fun r p ↦ g (endpoint b v r p))
    (F' := fun r p ↦ g' (endpoint b v r p) * (b + √v / (2 * √r) * p.2))
    (bound := fun p ↦ C1 * |b| + C1 * (√v / (2 * √(s / 2))) * |p.2|)
    (.of_forall fun r ↦ (hg.comp (he r)).aestronglyMeasurable)
    (hG.mono' (hg.comp (he s)).aestronglyMeasurable (ae_of_all _ (hgG s ⟨hs.le, le_rfl⟩)))
    ((hg'.comp (he s)).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun p r hr ↦ hbd p hr)
    ((integrable_const _).add ((hz.comp_snd μ).abs.const_mul _))
    (ae_of_all _ fun p r hr ↦ (h1 _).comp r (hd ((half_pos hs).trans hr) p))).2
  refine key.congr_deriv ?_
  have hi' : Integrable (fun p ↦ g' (endpoint b v s p)) (μ.prod (gaussianReal 0 1)) :=
    .of_bound (hg'.comp (he s)).aestronglyMeasurable C1 (ae_of_all _ fun _ ↦ hb1 _)
  have hzi : Integrable (fun p : ℝ × ℝ ↦ p.2 * g' (endpoint b v s p))
      (μ.prod (gaussianReal 0 1)) :=
    (hz.comp_snd μ).mul_bdd (hg'.comp (he s)).aestronglyMeasurable (ae_of_all _ fun _ ↦ hb1 _)
  have hi'' : Integrable (fun p ↦ g'' (endpoint b v s p)) (μ.prod (gaussianReal 0 1)) :=
    .of_bound (hg''.comp (he s)).aestronglyMeasurable C2 (ae_of_all _ fun _ ↦ hb2 _)
  have stein : ∫ p, p.2 * g' (endpoint b v s p) ∂(μ.prod (gaussianReal 0 1))
      = √v * √s * ∫ p, g'' (endpoint b v s p) ∂(μ.prod (gaussianReal 0 1)) := by
    rw [integral_prod _ hzi, integral_prod _ hi'', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hc (G : ℝ → ℝ) (hG : Continuous G) :
        Continuous fun z ↦ G (endpoint b v s (x, z)) :=
      hG.comp ((he s).comp (Continuous.prodMk_right x))
    have h := integral_sub_mul_gaussianReal (m := 0) (v := 1)
      (f := fun z ↦ g' (endpoint b v s (x, z)))
      (f' := fun z ↦ √v * √s * g'' (endpoint b v s (x, z)))
      (fun z ↦ ((h2 _).comp z (((hasDerivAt_const_mul (√v * √s)).const_add (b * s)).const_add
        x)).congr_deriv (mul_comm _ _))
      (.of_bound (hc g' hg').aestronglyMeasurable C1 (ae_of_all _ fun _ ↦ hb1 _))
      ((Integrable.of_bound (hc g'' hg'').aestronglyMeasurable C2
        (ae_of_all _ fun _ ↦ hb2 _)).const_mul _)
      (by simpa only [sub_zero] using
        hz.mul_bdd (hc g' hg').aestronglyMeasurable (ae_of_all _ fun _ ↦ hb1 _))
    simpa only [sub_zero, NNReal.coe_one, one_mul, integral_const_mul] using h
  have hsplit (p : ℝ × ℝ) : g' (endpoint b v s p) * (b + √v / (2 * √s) * p.2)
      = b * g' (endpoint b v s p) + √v / (2 * √s) * (p.2 * g' (endpoint b v s p)) := by ring
  simp only [hsplit]
  rw [integral_add (hi'.const_mul _) (hzi.const_mul _), integral_const_mul, integral_const_mul,
    stein]
  have h0 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hcoef : √v / (2 * √s) * (√v * √s) = v / 2 := by
    field_simp
    exact Real.sq_sqrt hv
  rw [← mul_assoc (√v / (2 * √s)), hcoef]

end Convolution

/-- **A family of probability measures with integrable initial law solves the constant-coefficient
forward equation exactly when it is the initial law convolved with a Gaussian**: for `v ≥ 0` and
`∫ |x| dρ_0 < ∞`, `ρ` is a weak forward flow on `[0, T]` with drift `b` and variance `v` if and only
if `ρ_s = ρ_0 ∗ N(bs, vs)` for every `s ∈ (0, T]`. Only the direction from the convolution to the
equation uses the first moment; `IsWeakForwardFlow.integrable_id` shows that it cannot be dropped
when `b ≠ 0` and `T > 0`. -/
theorem isWeakForwardFlow_const_iff {b v T : ℝ} (hv : 0 ≤ v) {ρ : ℝ → Measure ℝ}
    (hρ : ∀ s, IsProbabilityMeasure (ρ s)) (h0 : Integrable id (ρ 0)) :
    IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ ↔
      ∀ s ∈ Set.Ioc (0 : ℝ) T, ρ s = ρ 0 ∗ gaussianReal (b * s) (v * s).toNNReal := by
  refine ⟨fun h ↦ h.eq_conv_gaussianReal hv, fun h ↦ ⟨hρ, ?_⟩⟩
  intro g g' g'' g''' C1 C2 C3 h1 h2 h3 hb1 hb2 _ s hs
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (h1 x).continuousAt
  have hg' : Continuous g' := continuous_iff_continuousAt.2 fun x ↦ (h2 x).continuousAt
  have hg'' : Continuous g'' := continuous_iff_continuousAt.2 fun x ↦ (h3 x).continuousAt
  have hpair {G : ℝ → ℝ} (hG : Continuous G) {r : ℝ} (hr : r ∈ Set.Ioc 0 s) :
      ∫ y, G y ∂(ρ r) = ∫ p, G (endpoint b v r p) ∂((ρ 0).prod (gaussianReal 0 1)) := by
    rw [h r ⟨hr.1, hr.2.trans hs.2⟩, integral_conv_eq hv hr.1.le hG]
  set W : ℝ → ℝ := fun r ↦ b * ∫ p, g' (endpoint b v r p) ∂((ρ 0).prod (gaussianReal 0 1))
    + v / 2 * ∫ p, g'' (endpoint b v r p) ∂((ρ 0).prod (gaussianReal 0 1)) with hW
  have hWc : Continuous W :=
    ((continuous_integral_comp_endpoint hg' hb1).const_mul b).add
      ((continuous_integral_comp_endpoint hg'' hb2).const_mul (v / 2))
  have hcongr : Set.EqOn W
      (fun r ↦ (∫ y, g' y * b ∂(ρ r)) + 1 / 2 * ∫ y, g'' y * v ∂(ρ r)) (Set.uIoc 0 s) := by
    intro r hr
    rw [Set.uIoc_of_le hs.1.le] at hr
    simp only [hW, integral_mul_const, hpair hg' hr, hpair hg'' hr]
    ring
  obtain ⟨M, hM, hgM⟩ := exists_integrable_bound_comp_endpoint (b := b) (v := v) h0 h1 hb1 s
  have hcont : ContinuousOn
      (fun r ↦ ∫ p, g (endpoint b v r p) ∂((ρ 0).prod (gaussianReal 0 1))) (Set.Icc 0 s) :=
    continuousOn_of_dominated
      (fun r _ ↦ (hg.comp ((continuous_endpoint b v).comp
        (Continuous.prodMk_right r))).aestronglyMeasurable)
      (fun r hr ↦ ae_of_all _ (hgM r hr)) hM
      (ae_of_all _ fun p ↦ (hg.comp ((continuous_endpoint b v).comp
        (Continuous.prodMk_left p))).continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hcont
    (fun r hr ↦ hasDerivAt_integral_comp_endpoint hv h0 h1 h2 hg'' hb1 hb2 hr.1)
    (hWc.intervalIntegrable 0 s)
  have hzero : ∫ p, g (endpoint b v 0 p) ∂((ρ 0).prod (gaussianReal 0 1)) = ∫ y, g y ∂(ρ 0) := by
    simp [endpoint, integral_fun_fst]
  refine ⟨?_, (hWc.intervalIntegrable 0 s).congr hcongr⟩
  rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hr ↦ hcongr hr), hftc, hzero,
    hpair hg ⟨hs.1, le_rfl⟩]
  ring

/-- **The convolution is a flow**: for a probability measure `μ` with a first moment and `v ≥ 0`,
`s ↦ μ ∗ N(bs, vs)` solves the weak forward equation with drift `b` and variance `v` on `[0, T]`,
and it starts from `μ`. -/
theorem isWeakForwardFlow_conv_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (b : ℝ) {v : ℝ} (hv : 0 ≤ v) (T : ℝ) :
    IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T
      (fun s ↦ μ ∗ gaussianReal (b * s) (v * s).toNNReal) ∧
    μ ∗ gaussianReal (b * 0) (v * 0).toNNReal = μ := by
  have h : μ ∗ gaussianReal (b * 0) (v * 0).toNNReal = μ := by simp
  exact ⟨(isWeakForwardFlow_const_iff hv (fun _ ↦ inferInstance) (by rwa [h])).2
    fun s _ ↦ by rw [h], h⟩

/-- **The first moment is necessary when the drift is not zero**: a flow on `[0, T]` with `T > 0`,
drift `b ≠ 0` and variance `v ≥ 0` has an integrable initial law. The function `x ↦ x` is a test
function, and if `ρ_0` had no first moment then neither would `ρ_T`; both integrals would be `0`
by convention, and the equation would read `0 = bT`. The case `b = 0`, `v > 0` is not
treated. -/
theorem IsWeakForwardFlow.integrable_id {b v T : ℝ} (hv : 0 ≤ v) (hb : b ≠ 0) (hT : 0 < T)
    {ρ : ℝ → Measure ℝ} (hρ : IsWeakForwardFlow (fun _ _ ↦ b) (fun _ _ ↦ v) T ρ) :
    Integrable id (ρ 0) := by
  have := hρ.1
  have hTT : T ∈ Set.Ioc 0 T := ⟨hT, le_rfl⟩
  by_contra h0
  have hid := (hρ.const_identity (g := id) (g' := fun _ ↦ 1) (g'' := fun _ ↦ 0) (g''' := fun _ ↦ 0)
    (C1 := 1) (C2 := 0) (C3 := 0) hasDerivAt_id (fun _ ↦ hasDerivAt_const _ _)
    (fun _ ↦ hasDerivAt_const _ _) (by simp) (by simp) (by simp) hTT).1
  rw [integral_undef h0] at hid
  have hmean : ∫ y, id y ∂(ρ T) = b * T := by simpa [mul_comm] using hid
  have hi : Integrable id (ρ T) :=
    Integrable.of_integral_ne_zero (by rw [hmean]; exact mul_ne_zero hb hT.ne')
  rw [hρ.eq_conv_gaussianReal hv T hTT, Measure.conv,
    integrable_map_measure aestronglyMeasurable_id (by fun_prop)] at hi
  obtain ⟨z, hz⟩ := hi.prod_left_ae.exists
  exact h0 ((hz.sub (integrable_const z)).congr (ae_of_all _ fun x ↦ by simp))

end MathFinLib
