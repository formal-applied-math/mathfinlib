/-
Copyright (c) 2027 Hamada Samalous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamada Samalous
-/
module

public import MathFinLib

/-!
# An Asian call whose averaging starts before the first listed maturity

A desk sells a call with strike `100` on the average `½ S_s + ½ S_T` of two prices. Options are
listed for two maturities only, `t` and `T`, and the first averaging date `s` is before `t`. No
listed option says anything about the price at `s`. What is the largest price that the Asian call
can have in a model that fits the listed options?

**Inputs.** The listed options say that `S_t` is `90` or `110` and that `S_T` is `80` or `120`. The
calls with strike `100` cost `5` and `10`. Rates are zero. One model that fits goes from `110` to
`120` with probability `¾` and from `90` to `120` with probability `¼`.

**Answer.** At most `6.25`, for every `s ≤ t` and in every martingale model (`asianCall_le`). If the
averaging starts at `t` itself, the price is `6.25` in every such model (`asianCall_eq`), so no
smaller bound holds for all `s ≤ t`. Splitting the payoff into half a call on each price gives only
`½ · 5 + ½ · 10 = 7.5`.

**How.** The average `½ S_t + ½ S_T` of the two listed dates has a hedge: `¾` of the first call, `¼`
of the second and, if `S_t = 110`, a holding of `¼` of the asset from `t` to `T`. It costs
`¾ · 5 + ¼ · 10 = 6.25`. It does not cover the option that starts at `s` in every scenario: with
`S_s = 100`, `S_t = 90` and `S_T = 120` the option pays `10` and the hedge `5`. Its cost still
bounds the price (`price_le_cost_of_superhedge`), since one martingale coupling of the laws at `t`
and `T` dominates every earlier averaging date (`exists_isMartingaleCoupling_erealIntegral_le`).
That is Conjecture 5.4 of Stebegg.

**Limits.** The figures are illustrative. The theorem bounds the price and gives no hedge of the
option that starts at `s`. It is for one early date, a convex payoff and weights that are not
negative.

## References

* [F. Stebegg, *Model-independent pricing of Asian options via optimal martingale
  transport*][Stebegg2014], Conjecture 5.4

## Tags

Asian option, averaging date, superhedging, model-free bound, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib
open scoped BoundedContinuousFunction

namespace MathFinLib.Examples.EarlyAveragingStart

variable {Ω ι : Type*} [Preorder ι] {m0 : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ι m0} {S : ι → Ω → ℝ}

/-- **A superhedge for the two listed dates bounds the price for every earlier averaging date.** Let
`S_t ∈ A` and `S_T ∈ B`. On these prices let the payoff `φ (a x + b y)` be at most the value of the
options `u x` and `v y` and of a position `h x` in the asset, held from `t` to `T`. Then
`φ (a S_s + b S_T)` costs at most as much as the two options, for every `s ≤ t`. -/
theorem price_le_cost_of_superhedge (hS : Martingale S ℱ P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hSA : ∀ᵐ ω ∂P, S t ω ∈ A)
    (hSB : ∀ᵐ ω ∂P, S T ω ∈ B) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hui : Integrable (fun ω ↦ u (S t ω)) P) (hvi : Integrable (fun ω ↦ v (S T ω)) P) (h : ℝ →ᵇ ℝ)
    (hedge : ∀ x ∈ A, ∀ y ∈ B, φ (a * x + b * y) ≤ u x + v y + h x * (y - x)) :
    erealIntegral P (fun ω ↦ ((φ (a * S s ω + b * S T ω) : ℝ) : EReal)) ≤
      ((∫ ω, u (S t ω) ∂P + ∫ ω, v (S T ω) ∂P : ℝ) : EReal) := by
  have hm (i) : Measurable (S i) := ((hS.1 i).mono (ℱ.le i)).measurable
  obtain ⟨π, hπ, hle⟩ := exists_isMartingaleCoupling_erealIntegral_le hS hst htT
  refine (hle φ hφ a b ha hb).trans ?_
  have hμ : Integrable id (P.map (S t)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable (hm t).aemeasurable).2
      (hS.integrable t)
  have hν : Integrable id (P.map (S T)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable (hm T).aemeasurable).2
      (hS.integrable T)
  have hfst : π.map Prod.fst = P.map (S t) := hπ.fst
  have hsnd : π.map Prod.snd = P.map (S T) := hπ.snd
  have i1 : Integrable (fun p : ℝ × ℝ ↦ u p.1) π := by
    refine (integrable_map_measure (f := Prod.fst) (g := u) hu.aestronglyMeasurable
      measurable_fst.aemeasurable).1 ?_
    rw [hfst]
    exact (integrable_map_measure hu.aestronglyMeasurable (hm t).aemeasurable).2 hui
  have i2 : Integrable (fun p : ℝ × ℝ ↦ v p.2) π := by
    refine (integrable_map_measure (f := Prod.snd) (g := v) hv.aestronglyMeasurable
      measurable_snd.aemeasurable).1 ?_
    rw [hsnd]
    exact (integrable_map_measure hv.aestronglyMeasurable (hm T).aemeasurable).2 hvi
  have i3 : Integrable (fun p : ℝ × ℝ ↦ h p.1 * (p.2 - p.1)) π :=
    ((hπ.integrable_snd hν).sub (hπ.integrable_fst hμ)).bdd_mul
      (h.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)
  have e1 : ∫ p, u p.1 ∂π = ∫ ω, u (S t ω) ∂P := by
    rw [← integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable, hfst,
      integral_map (hm t).aemeasurable hu.aestronglyMeasurable]
  have e2 : ∫ p, v p.2 ∂π = ∫ ω, v (S T ω) ∂P := by
    rw [← integral_map measurable_snd.aemeasurable hv.aestronglyMeasurable, hsnd,
      integral_map (hm T).aemeasurable hv.aestronglyMeasurable]
  have hA' : ∀ᵐ p ∂π, p.1 ∈ A := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := (· ∈ A)) ?_
    rw [hfst]
    exact (ae_map_iff (hm t).aemeasurable hA).2 hSA
  have hB' : ∀ᵐ p ∂π, p.2 ∈ B := by
    refine ae_of_ae_map measurable_snd.aemeasurable (p := (· ∈ B)) ?_
    rw [hsnd]
    exact (ae_map_iff (hm T).aemeasurable hB).2 hSB
  calc erealIntegral π (fun p ↦ ((φ (a * p.1 + b * p.2) : ℝ) : EReal))
      ≤ erealIntegral π (fun p ↦ ((u p.1 + v p.2 + h p.1 * (p.2 - p.1) : ℝ) : EReal)) :=
        erealIntegral_mono <| by
          filter_upwards [hA', hB'] with p h1 h2
          exact EReal.coe_le_coe_iff.2 (hedge _ h1 _ h2)
    _ = ((∫ ω, u (S t ω) ∂P + ∫ ω, v (S T ω) ∂P : ℝ) : EReal) := by
        have h1 := integral_add (i1.add i2) i3
        have h2 := integral_add i1 i2
        simp only [Pi.add_apply] at h1
        rw [erealIntegral_coe (f := fun p : ℝ × ℝ ↦ u p.1 + v p.2 + h p.1 * (p.2 - p.1))
          ((i1.add i2).add i3), h1, h2, hπ.integral_mul_sub h, add_zero, e1, e2]

/-- The holding between the two listed dates: nothing at the price `90` and `¼` at the price
`110`. -/
noncomputable def holding : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ max 0 (min (1 / 4) ((x - 90) / 80))) (by fun_prop) (1 / 4)
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (min_le_left _ _)

/-- At the listed prices the hedge pays exactly the payoff of the call on `½ S_t + ½ S_T`. -/
theorem hedge_eq {x y : ℝ} (hx : x = 90 ∨ x = 110) (hy : y = 80 ∨ y = 120) :
    max (1 / 2 * x + 1 / 2 * y - 100) 0 =
      3 / 4 * max (x - 100) 0 + 1 / 4 * max (y - 100) 0 + holding x * (y - x) := by
  have h1 : holding 90 = 0 := by
    change max 0 (min (1 / 4) ((90 - 90) / 80)) = (0 : ℝ)
    norm_num
  have h2 : holding 110 = 1 / 4 := by
    change max 0 (min (1 / 4) ((110 - 90) / 80)) = (1 / 4 : ℝ)
    norm_num
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only [h1, h2] <;> norm_num

/-- **The Asian call costs at most `6.25`** in every martingale model of the listed options, for
every first averaging date `s` up to the first listed maturity `t`. -/
theorem asianCall_le (hS : Martingale S ℱ P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (ht : ∀ᵐ ω ∂P, S t ω = 90 ∨ S t ω = 110) (hT : ∀ᵐ ω ∂P, S T ω = 80 ∨ S T ω = 120)
    (hct : ∫ ω, max (S t ω - 100) 0 ∂P = 5) (hcT : ∫ ω, max (S T ω - 100) 0 ∂P = 10) :
    ∫ ω, max (1 / 2 * S s ω + 1 / 2 * S T ω - 100) 0 ∂P ≤ 6.25 := by
  have hc (i) : Integrable (fun ω ↦ max (S i ω - 100) 0) P :=
    ((hS.integrable i).sub (integrable_const 100)).pos_part
  have hm (x y : ℝ) : MeasurableSet {z : ℝ | z = x ∨ z = y} :=
    (measurableSet_singleton x).union (measurableSet_singleton y)
  have h := price_le_cost_of_superhedge hS hst htT (convexOn_call_payoff_spot 100)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (hm 90 110) (hm 80 120) ht hT
    (u := fun x ↦ 3 / 4 * max (x - 100) 0) (v := fun y ↦ 1 / 4 * max (y - 100) 0)
    (by fun_prop) (by fun_prop) ((hc t).const_mul _) ((hc T).const_mul _) holding
    fun x hx y hy ↦ (hedge_eq hx hy).le
  have hi : Integrable (fun ω ↦ max (1 / 2 * S s ω + 1 / 2 * S T ω - 100) 0) P :=
    ((((hS.integrable s).const_mul _).add ((hS.integrable T).const_mul _)).sub
      (integrable_const 100)).pos_part
  rw [erealIntegral_coe hi, EReal.coe_le_coe_iff, integral_const_mul, integral_const_mul, hct,
    hcT] at h
  norm_num at h ⊢
  exact h

/-- **The bound is attained.** If the averaging starts at the first listed maturity `t`, the Asian
call costs `6.25` in every martingale model of the listed options. -/
theorem asianCall_eq (hS : Martingale S ℱ P) {t T : ι} (htT : t ≤ T)
    (ht : ∀ᵐ ω ∂P, S t ω = 90 ∨ S t ω = 110) (hT : ∀ᵐ ω ∂P, S T ω = 80 ∨ S T ω = 120)
    (hct : ∫ ω, max (S t ω - 100) 0 ∂P = 5) (hcT : ∫ ω, max (S T ω - 100) 0 ∂P = 10) :
    ∫ ω, max (1 / 2 * S t ω + 1 / 2 * S T ω - 100) 0 ∂P = 6.25 := by
  have hc (i) : Integrable (fun ω ↦ max (S i ω - 100) 0) P :=
    ((hS.integrable i).sub (integrable_const 100)).pos_part
  have hm : Measurable[ℱ t] fun ω ↦ holding (S t ω) :=
    holding.continuous.measurable.comp (hS.1 t).measurable
  have hi : Integrable (fun ω ↦ holding (S t ω) * (S T ω - S t ω)) P :=
    ((hS.integrable T).sub (hS.integrable t)).bdd_mul (hm.mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ holding.norm_coe_le_norm _)
  have h0 : ∫ ω, holding (S t ω) * (S T ω - S t ω) ∂P = 0 :=
    LevyQuadraticSums.integral_mul_increment_eq_zero hS htT hm.stronglyMeasurable
      fun ω ↦ holding.norm_coe_le_norm _
  have h1 := integral_add (((hc t).const_mul (3 / 4)).add ((hc T).const_mul (1 / 4))) hi
  have h2 := integral_add ((hc t).const_mul (3 / 4)) ((hc T).const_mul (1 / 4))
  simp only [Pi.add_apply] at h1
  rw [integral_congr_ae (g := fun ω ↦ 3 / 4 * max (S t ω - 100) 0 + 1 / 4 * max (S T ω - 100) 0 +
    holding (S t ω) * (S T ω - S t ω)) (by filter_upwards [ht, hT] with ω using hedge_eq), h1, h2,
    h0, integral_const_mul, integral_const_mul, hct, hcT]
  norm_num

end MathFinLib.Examples.EarlyAveragingStart
