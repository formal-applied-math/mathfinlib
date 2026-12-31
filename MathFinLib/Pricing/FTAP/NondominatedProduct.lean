/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.NondominatedHoldings
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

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
* `Nondominated.exists_dominated_markov_versions`: under a fixed initial reference, a universally
  measurable family and its witnessing priors can be realized as actual Markov kernels.
* `Nondominated.integral_le_of_twoStep_superhedge`: a hedge under a calibrated product bounds
  its expected payoff by the initial capital, even without joint integrability of the gains.
* `Nondominated.exists_twoStep_superhedge`: a real terminal continuation and a cash process
  bounding its local upper expectations admit an exact two-step hedge whenever the calibrated
  initial laws bound the value of that cash.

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

/-- A universally measurable choice of one-step prices can be used as a Markov kernel under
a fixed initial reference `P`. Select the witnessing priors after taking the version under `P`;
their kernel has allowed fibres `P`-almost surely. Every initial law dominated by `P` can then
be combined with the price kernel to give a dominated product law. -/
theorem exists_dominated_markov_versions
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {𝒟 : Set (X × ProbabilityMeasure Ω)} (hD : IsMeasurableAnalytic 𝒟)
    (P : ProbabilityMeasure X) {Q : X → ProbabilityMeasure Ω}
    (hQm : Measurable[universalCompletion X] Q)
    (hQ : ∀ᵐ a ∂(P : Measure X), ∃ R : ProbabilityMeasure Ω, (a, R) ∈ 𝒟 ∧
      (Q a : Measure Ω) ≪ (R : Measure Ω)) :
    ∃ (κ η : Kernel X Ω) (_ : IsMarkovKernel κ) (_ : IsMarkovKernel η),
      (∀ᵐ a ∂(P : Measure X), (a, (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟 ∧
        κ a = (Q a : Measure Ω) ∧ κ a ≪ η a) ∧
      ∀ ν : Measure X, ν ≪ (P : Measure X) → ν ⊗ₘ κ ≪ (P : Measure X) ⊗ₘ η := by
  have hQa := measurable_universalCompletion_iff.1 hQm (P : Measure X) P.2
  let Q' := hQa.mk Q
  let G : Set (X × ProbabilityMeasure Ω) :=
    {p | p ∈ 𝒟 ∧ (Q' p.1 : Measure Ω) ≪ (p.2 : Measure Ω)}
  let identity : Kernel (ProbabilityMeasure Ω) Ω := ⟨Subtype.val, measurable_subtype_coe⟩
  let : IsMarkovKernel identity := ⟨fun p ↦ p.2⟩
  have hAC : MeasurableSet
      {p : X × ProbabilityMeasure Ω | (Q' p.1 : Measure Ω) ≪ (p.2 : Measure Ω)} :=
    Kernel.measurableSet_absolutelyContinuous
      (identity.comap (fun p ↦ Q' p.1) (hQa.measurable_mk.comp measurable_fst))
      (identity.comap Prod.snd measurable_snd)
  have hG : IsMeasurableAnalytic G := hD.inter hAC.isMeasurableAnalytic
  let : Nonempty (ProbabilityMeasure Ω) :=
    ⟨⟨Measure.dirac (Classical.arbitrary Ω), inferInstance⟩⟩
  obtain ⟨R, hRm, hR⟩ := hG.exists_selection
  have hRa := measurable_universalCompletion_iff.1 hRm (P : Measure X) P.2
  let R' := hRa.mk R
  let κ : Kernel X Ω := ⟨fun a ↦ (Q' a : Measure Ω),
    measurable_subtype_coe.comp hQa.measurable_mk⟩
  let η : Kernel X Ω := ⟨fun a ↦ (R' a : Measure Ω),
    measurable_subtype_coe.comp hRa.measurable_mk⟩
  let hk : IsMarkovKernel κ := ⟨fun a ↦ (Q' a).2⟩
  let hn : IsMarkovKernel η := ⟨fun a ↦ (R' a).2⟩
  have hvalid : ∀ᵐ a ∂(P : Measure X),
      (a, (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω)) ∈ 𝒟 ∧
      κ a = (Q a : Measure Ω) ∧ κ a ≪ η a := by
    filter_upwards [hQ, hQa.ae_eq_mk, hRa.ae_eq_mk] with a ha hqa hra
    obtain ⟨R₀, hprior, hdom⟩ := ha
    have hqa' : Q a = Q' a := hqa
    have hra' : R a = R' a := hra
    have hp : a ∈ Prod.fst '' G := ⟨(a, R₀), ⟨hprior, by rw [← hqa']; exact hdom⟩, rfl⟩
    have hv := hR a hp
    have he : (⟨η a, inferInstance⟩ : ProbabilityMeasure Ω) = R a :=
      ProbabilityMeasure.toMeasure_injective
        (congrArg (fun p : ProbabilityMeasure Ω ↦ (p : Measure Ω)) hra'.symm)
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      exact hv.1
    · exact congrArg (fun p : ProbabilityMeasure Ω ↦ (p : Measure Ω)) hqa'.symm
    · change (Q' a : Measure Ω) ≪ (R' a : Measure Ω)
      rw [← hra']
      exact hv.2
  exact ⟨κ, η, hk, hn, hvalid, fun ν hν ↦ hν.compProd (hν.ae_le (hvalid.mono fun _ h ↦ h.2.2))⟩

/-- Integrate a two-step hedge under an initial pricing law and conditionally centered stock
increments. The second holding needs no integrability assumption on the whole product: once
the history is fixed it is constant and the conditional stock gain has mean zero. -/
theorem integral_le_of_twoStep_superhedge
    {X Ω F G : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (Q : ProbabilityMeasure X) (κ : Kernel X Ω) [IsMarkovKernel κ]
    {Y₀ : X → F} {Y₁ : X × Ω → G} {f : X × Ω → ℝ} {x : ℝ} {H₀ : F} {H₁ : X → G}
    (hY₀ : Integrable Y₀ (Q : Measure X)) (h₀ : ∫ a, Y₀ a ∂(Q : Measure X) = 0)
    (hκ : ∀ᵐ a ∂(Q : Measure X), Integrable (fun ω ↦ Y₁ (a, ω)) (κ a) ∧
      ∫ ω, Y₁ (a, ω) ∂(κ a) = 0)
    (hf : Integrable f ((Q : Measure X) ⊗ₘ κ))
    (hhedge : ∀ᵐ p ∂((Q : Measure X) ⊗ₘ κ),
      f p ≤ x + inner ℝ H₀ (Y₀ p.1) + inner ℝ (H₁ p.1) (Y₁ p)) :
    ∫ p, f p ∂((Q : Measure X) ⊗ₘ κ) ≤ x := by
  let g (a : X) := x + inner ℝ H₀ (Y₀ a)
  have hgi : Integrable g (Q : Measure X) := (integrable_const x).add
    (Integrable.const_inner (𝕜 := ℝ) H₀ hY₀)
  have hsec : ∀ᵐ a ∂(Q : Measure X), ∫ ω, f (a, ω) ∂(κ a) ≤ g a := by
    filter_upwards [((Measure.integrable_compProd_iff hf.1).1 hf).1, hκ,
      Measure.ae_ae_of_ae_compProd hhedge] with a hfib hcent hle
    have hi := Integrable.const_inner (𝕜 := ℝ) (H₁ a) hcent.1
    calc
      _ ≤ ∫ ω, g a + inner ℝ (H₁ a) (Y₁ (a, ω)) ∂(κ a) :=
        integral_mono_ae hfib ((integrable_const _).add hi) hle
      _ = g a := by
        rw [integral_add (integrable_const _) hi, integral_inner (𝕜 := ℝ) hcent.1,
          hcent.2, inner_zero_right, add_zero, integral_const, probReal_univ, one_smul]
  have hfouter : Integrable (fun a ↦ ∫ ω, f (a, ω) ∂(κ a)) (Q : Measure X) := by
    rw [Measure.compProd] at hf
    simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply'] using hf.integral_compProd
  rw [Measure.integral_compProd hf]
  refine (integral_mono_ae hfouter hgi hsec).trans_eq ?_
  dsimp only [g]
  rw [integral_add (integrable_const _) (Integrable.const_inner (𝕜 := ℝ) H₀ hY₀),
    integral_inner (𝕜 := ℝ) hY₀, h₀, inner_zero_right, add_zero, integral_const,
    probReal_univ, one_smul]

variable {X Ω F G : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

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
  obtain ⟨H₁, hH₁m, hH₁⟩ := exists_universallyMeasurable_exact_holding hD hY₁ hf hc hlocal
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
  change f (a, ω) ≤ x + inner ℝ H₀ (Y₀ a) + inner ℝ (H₁ a) (Y₁ (a, ω))
  linarith only [h₀, h₁]

end MathFinLib.Nondominated
