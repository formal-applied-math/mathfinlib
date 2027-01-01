/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Laws.RenewalEquation
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The first-jump equation of a compound Poisson process with drift

A path that rises at the rate `c` and falls by an independent amount of law `ν` at the times of a
Poisson process of rate `λ` starts afresh at its first jump. So a function `φ` of the starting
point, discounted at the rate `δ` and equal to `1` below `0`, solves
`φ v = ∫₀^∞ λ e^{−(λ+δ)t} ∫ φ(v + ct − x) ν(dx) dt` for `v ≥ 0`. This module is about that equation
alone, for a bounded measurable `φ`. It has no process in it.

The substitution `w = v + ct` turns the right side into an integral from `v` to `∞`. This gives the
continuity of `φ`, then the right continuity of `v ↦ ∫ φ(v − x) ν(dx)`, and then the right
derivative of `φ`. If `ν` has an atom at `a > 0`, `φ` need not be differentiable at `a`.

## Main results

* `MathFinLib.hasDerivWithinAt_of_firstJump`: `φ` is continuous on `[0, ∞)` and solves the
  integro-differential equation there, with the right derivative.
* `MathFinLib.mul_sub_eq_of_firstJump`: the equation integrated over `[0, v]`.
* `MathFinLib.tendsto_integral_comp_sub_mul`: `∫₀ᵛ h(v − y) G(y) dy → ∫₀^∞ G` if `G` is
  integrable on `(0, ∞)`, `|h| ≤ 1` is measurable and `h → 1`.
* `MathFinLib.tendsto_zero_of_antitone_of_integrableOn`: a nonnegative antitone function that is
  integrable on `(0, ∞)` tends to `0`.

## References

* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the Cramér–Lundberg
  Model to its Diffusion Approximation*][CohenYoung2020], (2.4)

## Tags

compound Poisson process, first-jump analysis, integro-differential equation, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {φ : ℝ → ℝ} {lam δ c : ℝ}

/-- **The first-jump equation in differential form.** Let `ν` be a probability law, let `|φ| ≤ 1` be
measurable and equal to `1` below `0`, and for `v ≥ 0` let
`φ v = ∫₀^∞ λ e^{−(λ+δ)t} ∫ φ(v + ct − x) ν(dx) dt`, with `λ, c > 0` and `δ ≥ 0`. Then `φ` is
continuous on `[0, ∞)` and has at every `v ≥ 0` the right derivative
`((λ + δ) φ v − λ ∫ φ(v − x) ν(dx)) / c`. -/
theorem hasDerivWithinAt_of_firstJump (hlam : 0 < lam) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hφm : Measurable φ) (hφ1 : ∀ v, ‖φ v‖ ≤ 1) (hneg : ∀ v < 0, φ v = 1)
    (hstep : ∀ v, 0 ≤ v → φ v
      = ∫ t in Ioi 0, lam * Real.exp (-((lam + δ) * t)) * ∫ x, φ (v + c * t - x) ∂ν) :
    ContinuousOn φ (Ici 0) ∧ ∀ v, 0 ≤ v →
      HasDerivWithinAt φ (((lam + δ) * φ v - lam * ∫ x, φ (v - x) ∂ν) / c) (Ici v) v := by
  set g : ℝ → ℝ := fun v ↦ ∫ x, φ (v - x) ∂ν with hg
  have hgm : Measurable g :=
    ((hφm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
  have hg1 (v : ℝ) : ‖g v‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun _ ↦ hφ1 _)).trans_eq
      (by rw [probReal_univ, mul_one])
  set a := (lam + δ) / c with ha
  have ha0 : 0 < a := div_pos (by linarith) hc
  set k : ℝ → ℝ := fun v ↦ Real.exp (-a * v) * g v with hk
  have hki : IntegrableOn k (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha0).mul_bdd (c := 1) hgm.aestronglyMeasurable (ae_of_all _ hg1)
  have hgint (x y : ℝ) : IntervalIntegrable g volume x y :=
    intervalIntegrable_const.mono_fun' (g := fun _ ↦ (1 : ℝ)) hgm.aestronglyMeasurable
      (ae_of_all _ hg1)
  have hkint (x y : ℝ) : IntervalIntegrable k volume x y :=
    (hgint x y).continuousOn_mul (by fun_prop)
  set Φ : ℝ → ℝ := fun v ↦ lam / c * Real.exp (a * v) * ((∫ w in Ioi 0, k w) - ∫ w in (0)..v, k w)
    with hΦ
  have hΦφ (v : ℝ) (hv : 0 ≤ v) : φ v = Φ v := by
    have htail : (∫ w in Ioi 0, k w) - ∫ w in (0)..v, k w = ∫ w in Ioi v, k w := by
      rw [← intervalIntegral.integral_interval_add_Ioi hki (hki.mono_set (Ioi_subset_Ioi hv)),
        add_sub_cancel_left]
    set F : ℝ → ℝ := fun s ↦ lam * Real.exp (-(a * s)) * g (v + s) with hF
    have h1 : ∫ t in Ioi 0, lam * Real.exp (-((lam + δ) * t)) * g (v + c * t)
        = ∫ t in Ioi 0, F (c * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [hF, ha]
      rw [← mul_assoc ((lam + δ) / c), div_mul_cancel₀ _ hc.ne']
    have h2 : ∫ s in Ioi 0, F s = ∫ w in Ioi v, F (w - v) := by
      have := (measurePreserving_add_right volume v).setIntegral_preimage_emb
        (measurableEmbedding_addRight v) (fun w ↦ F (w - v)) (Ioi v)
      simpa only [preimage_add_const_Ioi, sub_self, add_sub_cancel_right] using this
    have h3 : ∫ w in Ioi v, F (w - v) = lam * Real.exp (a * v) * ∫ w in Ioi v, k w := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      simp only [hF, hk, add_sub_cancel]
      rw [show -(a * (w - v)) = a * v + -a * w by ring, Real.exp_add]
      ring
    rw [hstep v hv, h1, integral_comp_mul_left_Ioi F 0 hc, mul_zero, h2, h3, hΦ]
    simp only [htail, smul_eq_mul]
    ring
  have hΦc : Continuous Φ := by
    have := intervalIntegral.continuous_primitive hkint 0
    fun_prop
  have hφc : ContinuousOn φ (Ici 0) := hΦc.continuousOn.congr hΦφ
  have hφr (y : ℝ) : ContinuousWithinAt φ (Ici y) y := by
    rcases lt_or_ge y 0 with hy | hy
    · refine (continuousAt_const.congr (f := fun _ ↦ (1 : ℝ)) ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds hy] with w hw using (hneg w hw).symm
    · exact (hφc y hy).mono (Ici_subset_Ici.2 hy)
  have hgr (v : ℝ) : ContinuousWithinAt g (Ici v) v := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun w ↦ (hφm.comp (measurable_const_sub w)).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ae_of_all _ fun x ↦ hφ1 _) (integrable_const _)
      (ae_of_all _ fun x ↦ ?_)
    exact (hφr (v - x)).tendsto.comp (((continuous_sub_right
      x).continuousWithinAt).tendsto_nhdsWithin fun w (hw : v ≤ w) ↦ sub_le_sub_right hw x)
  refine ⟨hφc, fun v hv ↦ ?_⟩
  have hI : HasDerivWithinAt (fun x ↦ ∫ w in (0)..x, k w) (k v) (Ici v) v :=
    intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi v) (hkint _ _)
      (((measurable_const_mul (-a)).exp.mul hgm).stronglyMeasurable.stronglyMeasurableAtFilter)
      (((by fun_prop : ContinuousWithinAt (fun w ↦ Real.exp (-a * w)) (Ici v) v).mul
        (hgr v)).mono Ioi_subset_Ici_self)
  have he : HasDerivAt (fun x ↦ lam / c * Real.exp (a * x))
      (lam / c * (Real.exp (a * v) * a)) v := by
    simpa using (((hasDerivAt_id v).const_mul a).exp).const_mul (lam / c)
  refine ((he.hasDerivWithinAt.mul (hI.const_sub _)).congr_deriv ?_).congr
    (fun x hx ↦ hΦφ x (hv.trans hx)) (hΦφ v hv)
  have h1 : Real.exp (a * v) * Real.exp (-a * v) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have h2 : ((lam + δ) * φ v - lam * g v) / c = a * φ v - lam / c * g v := by rw [ha]; ring
  rw [h2, hΦφ v hv]
  simp only [hΦ, hk]
  linear_combination (-(lam / c * g v)) * h1

/-- **The first-jump equation integrated over `[0, v]`**, under the hypotheses of
`hasDerivWithinAt_of_firstJump`, for a law `ν` on `[0, ∞)` and `v ≥ 0`:
`c (φ v − φ 0) = δ ∫₀ᵛ φ − λ ∫₀ᵛ (1 − φ(v − y)) ν(y, ∞) dy`. -/
theorem mul_sub_eq_of_firstJump (hlam : 0 < lam) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hν : 0 ≤ᵐ[ν] id)
    (hφm : Measurable φ) (hφ1 : ∀ v, ‖φ v‖ ≤ 1) (hneg : ∀ v < 0, φ v = 1)
    (hstep : ∀ v, 0 ≤ v → φ v
      = ∫ t in Ioi 0, lam * Real.exp (-((lam + δ) * t)) * ∫ x, φ (v + c * t - x) ∂ν)
    {v : ℝ} (hv : 0 ≤ v) :
    c * (φ v - φ 0) = δ * (∫ s in (0)..v, φ s)
      - lam * ∫ y in (0)..v, (1 - φ (v - y)) * ν.real (Ioi y) := by
  obtain ⟨hcont, hder⟩ := hasDerivWithinAt_of_firstJump hlam hδ hc hφm hφ1 hneg hstep
  have hφi (s : ℝ) : Integrable (fun y ↦ φ (s - y)) ν :=
    .of_bound (hφm.comp (measurable_const_sub s)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ hφ1 _)
  have hgm : Measurable fun s ↦ ∫ x, φ (s - x) ∂ν :=
    ((hφm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
  have hφint : IntervalIntegrable φ volume 0 v :=
    intervalIntegrable_const.mono_fun' (g := fun _ ↦ (1 : ℝ)) hφm.aestronglyMeasurable
      (ae_of_all _ hφ1)
  have hgint : IntervalIntegrable (fun s ↦ ∫ x, φ (s - x) ∂ν) volume 0 v :=
    intervalIntegrable_const.mono_fun' (g := fun _ ↦ (1 : ℝ)) hgm.aestronglyMeasurable
      (ae_of_all _ fun s ↦ (norm_integral_le_of_norm_le_const (C := 1)
        (ae_of_all _ fun _ ↦ hφ1 _)).trans_eq (by rw [probReal_univ, mul_one]))
  have hν0 : ν (Iio 0) = 0 := by
    simpa only [Pi.zero_apply, id, not_le, Iio_def] using ae_iff.1 hν
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv
    (hcont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hder s hs.1.le).mono Ioi_subset_Ici_self)
    (((hφint.const_mul (lam + δ)).sub (hgint.const_mul lam)).div_const c)
  have h2 := integral_sub_integral_comp_sub (W := fun s ↦ 1 - φ s) hν0 (hφm.const_sub 1)
    (fun s hs ↦ by rw [hneg s hs, sub_self])
    (fun _ ↦ ⟨2, fun s _ ↦ (abs_sub _ _).trans (by
      have := hφ1 s
      rw [Real.norm_eq_abs] at this
      rw [abs_one]; linarith)⟩) hv
  have h3 (s : ℝ) : 1 - φ s - ∫ y, (1 - φ (s - y)) ∂ν = (∫ y, φ (s - y) ∂ν) - φ s := by
    rw [integral_sub (integrable_const _) (hφi s), integral_const, probReal_univ, one_smul]; ring
  simp only [h3] at h2
  rw [← h2, intervalIntegral.integral_sub hgint hφint, ← h1, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hφint.const_mul _) (hgint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  field_simp
  ring

/-- If `G` is integrable on `(0, ∞)` and the measurable `h` is bounded by `1` and tends to `1`, then
`∫₀ᵛ h(v − y) G(y) dy` tends to `∫₀^∞ G`. -/
lemma tendsto_integral_comp_sub_mul {h G : ℝ → ℝ} (hh : Measurable h)
    (h1 : ∀ v, ‖h v‖ ≤ 1) (hlim : Tendsto h atTop (𝓝 1)) (hG : IntegrableOn G (Ioi 0)) :
    Tendsto (fun v ↦ ∫ y in (0)..v, h (v - y) * G y) atTop (𝓝 (∫ y in Ioi 0, G y)) := by
  have h' : Tendsto (fun v ↦ ∫ y in Ioi 0, (Iic v).indicator (fun y ↦ h (v - y) * G y) y) atTop
      (𝓝 (∫ y in Ioi 0, G y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖G y‖)
      (Eventually.of_forall fun v ↦ ((hh.comp (measurable_const_sub v)).aestronglyMeasurable.mul
        hG.aestronglyMeasurable).indicator measurableSet_Iic)
      (Eventually.of_forall fun v ↦ ae_of_all _ fun y ↦ ?_) hG.norm (ae_of_all _ fun y ↦ ?_)
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 _)
    · have hy : Tendsto (fun v ↦ h (v - y) * G y) atTop (𝓝 (1 * G y)) :=
        (hlim.comp (tendsto_atTop_add_const_right _ (-y) tendsto_id)).mul_const _
      rw [one_mul] at hy
      exact hy.congr' ((eventually_ge_atTop y).mono fun v hv ↦
        (indicator_of_mem (mem_Iic.2 hv) _).symm)
  refine h'.congr' ((eventually_ge_atTop 0).mono fun v hv ↦ ?_)
  dsimp only
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    intervalIntegral.integral_of_le hv, inter_comm, Ioi_inter_Iic]

/-- A nonnegative antitone function that is integrable on `(0, ∞)` tends to `0`. -/
lemma tendsto_zero_of_antitone_of_integrableOn {f : ℝ → ℝ} (hf : Antitone f)
    (h0 : ∀ v, 0 ≤ f v) (hi : IntegrableOn f (Ioi 0)) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun v ↦ (∫ u in Ioi 0, f u) / v) (Eventually.of_forall h0)
    ((eventually_gt_atTop 0).mono fun v hv ↦ ?_) (tendsto_const_nhds.div_atTop tendsto_id)
  rw [le_div_iff₀ hv]
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hv.le
    (intervalIntegrable_const (c := f v)) hf.intervalIntegrable fun s hs ↦ hf hs.2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
    intervalIntegral.integral_of_le hv.le] at h1
  exact h1.trans (setIntegral_mono_set hi (ae_of_all _ h0) (ae_of_all _ Ioc_subset_Ioi_self))

end MathFinLib
