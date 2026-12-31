/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedHoldings
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Two-step nondominated superhedging on product laws

A real upper semianalytic terminal payoff need not admit a single Borel modification for all
priors. The local duality works with a version for each reference law. The resulting holding
can be chosen measurably on the universal completion of the history space. To paste the hedge,
use almost-sure sections under each initial law and allowed Markov kernel; the null-measurable
hedging event need not be Borel on the whole path space.

## Main results

* `MeasureTheory.Measure.ae_compProd_iff_of_nullMeasurableSet`: the almost-sure section test for
  a null-measurable event under a measure/kernel product.
* `Nondominated.exists_twoStep_superhedge`: a real terminal continuation and a cash process
  bounding its local upper expectations admit an exact two-step hedge whenever the calibrated
  initial laws bound the value of that cash.
* `Nondominated.exists_twoStep_superhedge_with_slack`: the bounded-gain version with cash slack.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §§3–5.

## Tags

nondominated priors, superhedging, kernel pasting, predictable trading, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace MathFinLib.Nondominated

/-- A null-measurable event under a product with a kernel satisfies the almost-sure section
criterion. Choose the representative under the actual product law, not under a common prior. -/
theorem _root_.MeasureTheory.Measure.ae_compProd_iff_of_nullMeasurableSet
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure X} [SFinite P] {κ : Kernel X Ω} [IsSFiniteKernel κ]
    {s : Set (X × Ω)} (hs : NullMeasurableSet s (P ⊗ₘ κ)) :
    (∀ᵐ p ∂(P ⊗ₘ κ), p ∈ s) ↔ ∀ᵐ a ∂P, ∀ᵐ ω ∂κ a, (a, ω) ∈ s := by
  refine ⟨Measure.ae_ae_of_ae_compProd, fun h ↦ ?_⟩
  let A := toMeasurable (P ⊗ₘ κ) s
  have he : A =ᵐ[P ⊗ₘ κ] s := hs.toMeasurable_ae_eq
  have hA : ∀ᵐ a ∂P, ∀ᵐ ω ∂κ a, (a, ω) ∈ A ↔ (a, ω) ∈ s :=
    Measure.ae_ae_of_ae_compProd he
  have hAe : ∀ᵐ p ∂(P ⊗ₘ κ), p ∈ A := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_toMeasurable _ _) ?_
    filter_upwards [hA, h] with a ha hpa
    filter_upwards [ha, hpa] with ω hω hpω
    exact hω.mpr hpω
  filter_upwards [he, hAe] with p hp hmp
  exact hp.mp hmp

variable {X Ω F G : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

private theorem exists_twoStep_superhedge_of_choice
    {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y₀ : X → F} {Y₁ : X × Ω → G} {f : X × Ω → ℝ} {c : X → ℝ} {x ε : ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hf : IsUpperSemianalytic f) (hc : Measurable[universalCompletion X] c)
    (hchoose : (∀ a, Superhedges {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω))
        (fun ω ↦ f (a, ω)) (c a)) →
      ∃ H : X → G, Measurable[universalCompletion X] H ∧ ∀ a R, (a, R) ∈ 𝒟 →
        ∀ᵐ ω ∂(R : Measure Ω), f (a, ω) ≤ c a + ε + inner ℝ (H a) (Y₁ (a, ω)))
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω)))
    (hvalue₁ : ∀ a, upperExpectation (localPricingGraph 𝒟 Y₁) (fun p ↦ (f p : EReal)) a ≤ c a)
    (hvalue₀ : ∀ Q ∈ pricingMeasures priors Y₀, Integrable c (Q : Measure X) →
      ∫ a, c a ∂(Q : Measure X) ≤ x) :
    ∃ H₀ : F, ∃ H₁ : X → G, Measurable[universalCompletion X] H₁ ∧
      ∀ (P : ProbabilityMeasure X), P ∈ priors → ∀ (κ : Kernel X Ω) [IsMarkovKernel κ],
        (∀ᵐ a ∂(P : Measure X), (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) →
        ∀ᵐ p ∂((P : Measure X) ⊗ₘ κ),
          f p ≤ x + ε + inner ℝ H₀ (Y₀ p.1) + inner ℝ (H₁ p.1) (Y₁ p) := by
  have hcu := measurable_universalCompletion_iff.1 hc
  obtain ⟨H₀, hH₀⟩ := (superhedges_iff_forall_integral_le_of_aemeasurable hne₀ hY₀ hdir₀ hNA₀
    (fun P _ ↦ hcu (P : Measure X) P.2)).2 hvalue₀
  have hlocal (a : X) :
      Superhedges {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω)) (fun ω ↦ f (a, ω)) (c a) := by
    have hs : IsUpperSemianalytic (fun ω : Ω ↦ f (a, ω)) :=
      hf.comp_measurable measurable_prodMk_left
    have hu := hs.measurable_universalCompletion
    exact (superhedges_section_iff_upperExpectation_le_of_aemeasurable hY₁ a
      (fun R _ ↦ measurable_universalCompletion_iff.1 hu (R : Measure Ω) R.2)
      (hne₁ a) (hdir₁ a) (hNA₁ a)).2 (hvalue₁ a)
  obtain ⟨H₁, hH₁m, hH₁⟩ := hchoose hlocal
  refine ⟨H₀, H₁, hH₁m, fun P hP κ _ hκ ↦ ?_⟩
  have hproj : Measurable[universalCompletion (X × Ω), universalCompletion X]
      (Prod.fst : X × Ω → X) := measurable_universalCompletion measurable_fst
  have hg₀ : Measurable[universalCompletion (X × Ω)] (fun p ↦ inner ℝ H₀ (Y₀ p.1)) :=
    ((hY₀.const_inner (𝕜 := ℝ)).mono le_universalCompletion le_rfl).comp hproj
  have hg₁ : Measurable[universalCompletion (X × Ω)] (fun p ↦ inner ℝ (H₁ p.1) (Y₁ p)) :=
    (hH₁m.comp hproj).inner (hY₁.mono le_universalCompletion le_rfl)
  refine (Measure.ae_compProd_iff_of_nullMeasurableSet (κ := κ)
    (nullMeasurableSet_of_universalCompletion (measurableSet_le hf.measurable_universalCompletion
      ((measurable_const.add hg₀).add hg₁)))).2 ?_
  filter_upwards [hH₀ P hP, hκ] with a h₀ ha
  filter_upwards [hH₁ a ⟨κ a, inferInstance⟩ ha] with ω h₁
  change f (a, ω) ≤ x + ε + inner ℝ H₀ (Y₀ a) + inner ℝ (H₁ a) (Y₁ (a, ω))
  linarith only [h₀, h₁]

/-- Given a universally measurable cash process that bounds the local dual values, an upper
bound `x` on its initial calibrated prices buys an exact two-step superhedge. The first holding
is constant and the second depends only on the observed history. The gains need not be bounded.
This is the primal direction; no simultaneous law calibration is claimed. -/
theorem exists_twoStep_superhedge
    {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y₀ : X → F} {Y₁ : X × Ω → G} {f : X × Ω → ℝ} {c : X → ℝ} {x : ℝ}
    (hD : IsMeasurableAnalytic 𝒟) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hf : IsUpperSemianalytic f) (hc : Measurable[universalCompletion X] c)
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω)))
    (hvalue₁ : ∀ a, upperExpectation (localPricingGraph 𝒟 Y₁) (fun p ↦ (f p : EReal)) a ≤ c a)
    (hvalue₀ : ∀ Q ∈ pricingMeasures priors Y₀, Integrable c (Q : Measure X) →
      ∫ a, c a ∂(Q : Measure X) ≤ x) :
    ∃ H₀ : F, ∃ H₁ : X → G, Measurable[universalCompletion X] H₁ ∧
      ∀ (P : ProbabilityMeasure X), P ∈ priors → ∀ (κ : Kernel X Ω) [IsMarkovKernel κ],
        (∀ᵐ a ∂(P : Measure X), (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) →
        ∀ᵐ p ∂((P : Measure X) ⊗ₘ κ),
          f p ≤ x + inner ℝ H₀ (Y₀ p.1) + inner ℝ (H₁ p.1) (Y₁ p) := by
  have hchoose := exists_universallyMeasurable_exact_holding hD hY₁ hf hc
  simpa only [add_zero] using exists_twoStep_superhedge_of_choice (ε := 0)
    hY₀ hY₁ hf hc (fun h ↦ by simpa only [add_zero] using hchoose h)
    hne₀ hdir₀ hNA₀ hne₁ hdir₁ hNA₁ hvalue₁ hvalue₀

/-- Given a universally measurable cash process that bounds the local dual values, an upper
bound `x` on its initial calibrated prices buys a two-step superhedge for `x + ε`. The initial
holding is constant and the second depends only on the observed history. The inequality is
almost sure under every product of an initial prior and a Markov kernel admitted in its
conditional fibres almost surely. This proves a primal bound, not dynamic dual attainment. -/
theorem exists_twoStep_superhedge_with_slack
    {priors : Set (ProbabilityMeasure X)} {𝒟 : Set (X × ProbabilityMeasure Ω)}
    {Y₀ : X → F} {Y₁ : X × Ω → G} {f : X × Ω → ℝ} {c : X → ℝ} {x ε M : ℝ}
    (hD : IsMeasurableAnalytic 𝒟) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hf : IsUpperSemianalytic f) (hc : Measurable[universalCompletion X] c)
    (hM : ∀ p, ‖Y₁ p‖ ≤ M) (hε : 0 < ε)
    (hne₀ : priors.Nonempty)
    (hdir₀ : DirectedOn (fun P R : ProbabilityMeasure X ↦ (P : Measure X) ≪ (R : Measure X)) priors)
    (hNA₀ : NoArbitrage priors Y₀)
    (hne₁ : ∀ a, ({R | (a, R) ∈ 𝒟} : Set (ProbabilityMeasure Ω)).Nonempty)
    (hdir₁ : ∀ a, DirectedOn (fun P R : ProbabilityMeasure Ω ↦ (P : Measure Ω) ≪ (R : Measure Ω))
      {R | (a, R) ∈ 𝒟})
    (hNA₁ : ∀ a, NoArbitrage {R | (a, R) ∈ 𝒟} (fun ω ↦ Y₁ (a, ω)))
    (hvalue₁ : ∀ a, upperExpectation (localPricingGraph 𝒟 Y₁) (fun p ↦ (f p : EReal)) a ≤ c a)
    (hvalue₀ : ∀ Q ∈ pricingMeasures priors Y₀, Integrable c (Q : Measure X) →
      ∫ a, c a ∂(Q : Measure X) ≤ x) :
    ∃ H₀ : F, ∃ H₁ : X → G, Measurable[universalCompletion X] H₁ ∧
      ∀ (P : ProbabilityMeasure X), P ∈ priors → ∀ (κ : Kernel X Ω) [IsMarkovKernel κ],
        (∀ᵐ a ∂(P : Measure X), (a, (⟨κ a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟) →
        ∀ᵐ p ∂((P : Measure X) ⊗ₘ κ),
          f p ≤ x + ε + inner ℝ H₀ (Y₀ p.1) + inner ℝ (H₁ p.1) (Y₁ p) :=
  exists_twoStep_superhedge_of_choice hY₀ hY₁ hf hc
    (fun h ↦ exists_universallyMeasurable_holding_of_isUpperSemianalytic hD hY₁ hf hc hM h hε)
    hne₀ hdir₀ hNA₀ hne₁ hdir₁ hNA₁ hvalue₁ hvalue₀

end MathFinLib.Nondominated
