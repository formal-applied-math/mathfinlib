/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Yang Ye
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fatou's lemma with an integrable lower bound

Mathlib has Fatou's lemma for functions with values in `[0, ∞]`. For real functions it gives two
statements at once: the limit is integrable, and its mean is at most the limit of the means. This
module states it for integrable functions which are not nonnegative but have one integrable lower
bound in common, on any measure space. For functions with a common upper bound on a finite measure
space, it also compares expectations in `[-∞, ∞)` through integrals in `[0, ∞]`.

## Main results

* `MeasureTheory.lintegral_ofReal_le_iff`: a bound for the integral of a nonnegative function in
  `[0, ∞]` is integrability with a bound for the mean.
* `MeasureTheory.integrable_and_isMaxOn_integral_iff_lintegral`: among functions with a common upper
  bound `B`, the largest integral is the least integral of `B - f` in `[0, ∞]`.
* `MeasureTheory.integrable_and_integral_le_of_tendsto`: Fatou's lemma with an integrable lower
  bound.

## References

* [W. Rudin, *Real and Complex Analysis*][Rudin1987], Chapter 1

## Tags

Fatou lemma, integrability, lower bound, MSC 28A25
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- For a nonnegative function and a real `c ≥ 0`, the bound `∫⁻ f ≤ c` says that `f` is integrable
with a mean of at most `c`. -/
theorem lintegral_ofReal_le_iff {f : α → ℝ} {c : ℝ} (hm : AEMeasurable f μ) (h0 : 0 ≤ᵐ[μ] f)
    (hc : 0 ≤ c) : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c ↔
      Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  have h1 (hi : Integrable f μ) :
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c ↔ ∫ x, f x ∂μ ≤ c := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0, ENNReal.ofReal_le_ofReal_iff hc]
  refine ⟨fun h ↦ ?_, fun h ↦ (h1 h.1).2 h.2⟩
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact h.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hi, (h1 hi).1 h⟩

/-- **Largest expectation as least expected loss.** On a finite measure space let the functions
`f j`, `j ∈ A`, be bounded above by `B`, and one of them integrable. Then `f i` is integrable with
the largest integral among the integrable ones if and only if its loss `∫ (B - f i) ∈ [0, ∞]` is the
least of all. An infinite loss is an expectation of `-∞`. -/
theorem integrable_and_isMaxOn_integral_iff_lintegral [IsFiniteMeasure μ]
    {ι : Type*} {A : Set ι} {f : ι → α → ℝ} {B : ℝ} (hB : ∀ j ∈ A, ∀ x, f j x ≤ B)
    (hm : ∀ j ∈ A, AEStronglyMeasurable (f j) μ) (hA : ∃ j ∈ A, Integrable (f j) μ) {i : ι}
    (hi : i ∈ A) :
    (Integrable (f i) μ ∧ IsMaxOn (fun j ↦ ∫ x, f j x ∂μ) {j | j ∈ A ∧ Integrable (f j) μ} i) ↔
      ∀ j ∈ A, ∫⁻ x, ENNReal.ofReal (B - f i x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (B - f j x) ∂μ := by
  have hnn {j : ι} (hj : j ∈ A) (x : α) : 0 ≤ B - f j x := sub_nonneg.2 (hB j hj x)
  have hint {j : ι} (hj : j ∈ A) :
      ∫⁻ x, ENNReal.ofReal (B - f j x) ∂μ ≠ ⊤ ↔ Integrable (f j) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_const.sub (hm j hj))
      (ae_of_all _ (hnn hj))).trans
      ⟨fun h ↦ ((integrable_const B).sub h).congr (ae_of_all _ fun x ↦ by simp),
      fun h ↦ (integrable_const B).sub h⟩
  have hval {j : ι} (hj : j ∈ A) (h : Integrable (f j) μ) : ∫⁻ x, ENNReal.ofReal (B - f j x) ∂μ =
      ENNReal.ofReal (∫ _, B ∂μ - ∫ x, f j x ∂μ) := by
    rw [← integral_sub (integrable_const B) h]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_const B).sub h)
      (ae_of_all _ (hnn hj))).symm
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · by_cases h' : Integrable (f j) μ
    · rw [hval hi h.1, hval hj h']
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h.2 ⟨hj, h'⟩) _)
    · rw [not_ne_iff.1 (mt (hint hj).1 h')]
      exact le_top
  · obtain ⟨k, hk, hkf⟩ := hA
    have hfi := (hint hi).1 (ne_top_of_le_ne_top ((hint hk).2 hkf) (h k hk))
    refine ⟨hfi, fun j ⟨hj, h'⟩ ↦ ?_⟩
    have h2 := h j hj
    rw [hval hi hfi, hval hj h', ENNReal.ofReal_le_ofReal_iff (by
      rw [← integral_sub (integrable_const B) h']
      exact integral_nonneg (hnn hj))] at h2
    exact (sub_le_sub_iff_left _).1 h2

/-- **Fatou's lemma with an integrable lower bound**: let integrable `u n` tend to `f` almost
everywhere, let one integrable function be a lower bound for all `u n`, and let the mean of `u n` be
at most `b n` with `b n → c`. Then `f` is integrable with a mean of at most `c`. -/
theorem integrable_and_integral_le_of_tendsto {u : ℕ → α → ℝ} {f B : α → ℝ} {b : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hB : Integrable B μ) (hle : ∀ n, ∀ᵐ x ∂μ, B x ≤ u n x)
    (hb : ∀ᶠ n in atTop, ∫ x, u n x ∂μ ≤ b n) (hc : Tendsto b atTop (𝓝 c))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  have hi (n : ℕ) : Integrable (fun x ↦ u n x - B x) μ := (hu n).sub hB
  have h0 (n : ℕ) : 0 ≤ᵐ[μ] fun x ↦ u n x - B x := (hle n).mono fun _ h ↦ sub_nonneg.2 h
  have hb' : ∀ᶠ n in atTop, ∫ x, (u n x - B x) ∂μ ≤ b n - ∫ x, B x ∂μ := by
    filter_upwards [hb] with n hn
    rw [integral_sub (hu n) hB]
    exact sub_le_sub_right hn _
  have hc' := hc.sub_const (∫ x, B x ∂μ)
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x - B x) atTop (𝓝 (f x - B x)) :=
    hlim.mono fun _ h ↦ h.sub_const _
  have hf0 : 0 ≤ᵐ[μ] fun x ↦ f x - B x := by
    filter_upwards [hlim', ae_all_iff.2 h0] with x h1 h2 using ge_of_tendsto' h1 h2
  obtain ⟨hf, hle'⟩ := (lintegral_ofReal_le_iff
    (aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hi n).aemeasurable) hlim') hf0
    (ge_of_tendsto hc' (hb'.mono fun n hn ↦ (integral_nonneg_of_ae (h0 n)).trans hn))).1 <|
    calc ∫⁻ x, ENNReal.ofReal (f x - B x) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (u n x - B x)) atTop ∂μ := by
          refine lintegral_congr_ae (hlim'.mono fun x hx ↦ ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (u n x - B x) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hi n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (b n - ∫ x, B x ∂μ)) atTop := by
          refine liminf_le_liminf (hb'.mono fun n hn ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (h0 n)]
          exact ENNReal.ofReal_le_ofReal hn
      _ = ENNReal.ofReal (c - ∫ x, B x ∂μ) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp hc').liminf_eq
  have hf' : Integrable f μ := (hf.add hB).congr (.of_forall fun x ↦ sub_add_cancel (f x) (B x))
  rw [integral_sub hf' hB] at hle'
  exact ⟨hf', (sub_le_sub_iff_right _).1 hle'⟩

end MeasureTheory
