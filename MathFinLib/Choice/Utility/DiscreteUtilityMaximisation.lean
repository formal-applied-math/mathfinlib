/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Pricing.FTAP.GeneralSuperhedging
public import MathFinLib.Pricing.FTAP.OnePeriodUtility

import MathFinLib.Probability.Analysis.ConvexCombinationLimit

/-!
# The best expected utility in discrete time is attained

Finitely many assets are traded at the dates `0, …, T` on any probability space. The discounted
prices `S` are adapted and there is no arbitrage. An investor with capital `x` holds the predictable
positions `φ`, which need not be bounded, and ends with the wealth `x + ∑ₜ ⟪φₜ, Sₜ - Sₜ₋₁⟫`. For
a concave utility `u` on the line that is bounded above, some strategy attains the largest expected
utility of terminal wealth (`exists_isOptimalStrategy`).

**Hypotheses.** The prices need not be integrable or bounded, assets may be redundant, and the
filtration is arbitrary. Wealth may be unbounded below. The utility need not be monotone, strictly
concave or differentiable. So the theorem covers the nondecreasing utilities of Rásonyi and Stettner
that are bounded above, and also a criterion that punishes gains beyond a target. Their theorem
allows some utilities that are not bounded above, and this one does not.

**Which strategies are compared.** A utility bounded above has an expectation in `[-∞, ∞)`.
`IsOptimalStrategy` compares the strategies for which it is finite, as
`OnePeriodVector.IsOptimalPortfolio` does in one period. The others have expected utility `-∞`.
`isOptimalStrategy_iff_lintegral` states the same optimality over all strategies. Cash is a strategy
of finite expected utility, so the supremum is never `-∞`.

**Proof.** Rásonyi and Stettner go backward in time and select an optimal position in each period.
Here the terminal gains are handled at once. A concave utility that is bounded above and not
constant lies below a line that is not horizontal, so a bound on the expected loss of utility bounds
the gain on one side, in `L¹(P)`. No arbitrage gives an equivalent martingale measure `Q` with
bounded density, and the gain has `Q`-mean zero, so a minimising sequence is bounded in `L¹(Q)`.
Convex combinations of its tails converge almost surely. The terminal gains of an arbitrage-free
market are closed under almost sure limits (`predictablyReplicates_zero_of_tendsto`), so the limit
is the gain of a strategy, and Fatou's lemma shows that it is optimal.

Uniqueness of the optimal wealth and random utilities are not treated.

## Main definitions

* `IsOptimalStrategy`: a predictable strategy whose terminal wealth has a finite expected utility,
  the largest among such strategies.

## Main results

* `exists_isOptimalStrategy`: without arbitrage an optimal strategy exists, for every concave
  utility bounded above and every initial capital.
* `isOptimalStrategy_iff_lintegral`: optimality over all predictable strategies, as least expected
  loss below an upper bound of the utility.
* `isOptimalStrategy_one_iff`: in one period without initial information it is the optimality of a
  portfolio.

## References

* [M. Rásonyi and L. Stettner, *On utility maximization in discrete-time financial market
  models*][RasonyiStettner2005], Theorem 2.7, for a nondecreasing concave utility under a growth
  condition and a finite value function; both hold for a utility bounded above

## Tags

utility maximisation, optimal strategy, discrete time, no arbitrage, incomplete market, convex
combinations, MSC 91G10, MSC 91B16, MSC 60G42, JEL G11
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace MathFinLib

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {P : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : ℕ → Ω → F} {T : ℕ} {u : ℝ → ℝ} {x : ℝ}
  {φ : ℕ → Ω → F}

/-- The strategy `φ` is **optimal** for the utility `u` and the capital `x` up to the horizon `T`:
its positions are predictable, and its terminal wealth has a finite expected utility, which is the
largest among the predictable strategies with finite expected utility. For a utility bounded above
the strategies left out have expected utility `-∞`. For any other utility this can be weaker than
optimality, since a strategy with expected utility `+∞` is left out as well. -/
structure IsOptimalStrategy (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ)
    (u : ℝ → ℝ) (x : ℝ) (φ : ℕ → Ω → F) : Prop where
  predictable : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))
  integrable : Integrable (fun ω ↦ u (x + martingaleTransform φ S T ω)) P
  isMaxOn : IsMaxOn (fun ψ ↦ ∫ ω, u (x + martingaleTransform ψ S T ω) ∂P)
    {ψ | (∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))) ∧
      Integrable (fun ω ↦ u (x + martingaleTransform ψ S T ω)) P} φ

private lemma measurable_utility (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hu : Measurable u)
    (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) :
    Measurable fun ω ↦ u (x + martingaleTransform φ S T ω) :=
  hu.comp (measurable_const.add
    ((stronglyMeasurable_martingaleTransform hS hφ T le_rfl).mono (𝓕.le T)).measurable)

/-- The expected loss `E[B - u(x + G)] ∈ [0, ∞]` of a gain `G`. -/
private noncomputable def expectedLoss (P : Measure Ω) (u : ℝ → ℝ) (B x : ℝ) (G : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (B - u (x + G ω)) ∂P

/-- The gains of predictable strategies with expected loss at most `K`. -/
private def gainsWithin (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ)
    (u : ℝ → ℝ) (B x : ℝ) (K : ℝ≥0∞) : Set (Ω → ℝ) :=
  {G | ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
    G = martingaleTransform φ S T ∧ expectedLoss P u B x G ≤ K}

/-- **Optimality over all strategies.** For a measurable utility bounded above by `B`, a
predictable `φ` is optimal if and only if it has the least expected loss
`E[B - u(x + ∑ₜ ⟪φₜ, Sₜ - Sₜ₋₁⟫)] ∈ [0, ∞]` of all predictable strategies. An infinite loss is an
expected utility of `-∞`. -/
theorem isOptimalStrategy_iff_lintegral [IsFiniteMeasure P] {B : ℝ}
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hu : Measurable u) (hB : ∀ y, u y ≤ B)
    (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) :
    IsOptimalStrategy 𝓕 P S T u x φ ↔
      ∀ ψ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))) →
        ∫⁻ ω, ENNReal.ofReal (B - u (x + martingaleTransform φ S T ω)) ∂P ≤
          ∫⁻ ω, ENNReal.ofReal (B - u (x + martingaleTransform ψ S T ω)) ∂P := by
  have h := integrable_and_isMaxOn_integral_iff_lintegral (μ := P)
    (A := {ψ : ℕ → Ω → F | ∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))})
    (f := fun ψ ω ↦ u (x + martingaleTransform ψ S T ω)) (fun _ _ _ ↦ hB _)
    (fun ψ hψ ↦ (measurable_utility hS hu hψ).aestronglyMeasurable)
    ⟨0, fun _ _ ↦ stronglyMeasurable_zero, by simp [martingaleTransform]⟩ hφ
  exact ⟨fun hopt ↦ h.1 ⟨hopt.integrable, hopt.isMaxOn⟩, fun hle ↦ ⟨hφ, (h.2 hle).1, (h.2 hle).2⟩⟩

/-- **One period without initial information.** If `𝓕 0` is trivial, a constant position `θ` is an
optimal strategy for the horizon one if and only if it is an optimal portfolio for the price change
`S₁ - S₀`. -/
theorem isOptimalStrategy_one_iff (h0 : 𝓕 0 = ⊥) {θ : F} :
    IsOptimalStrategy 𝓕 P S 1 u x (fun _ _ ↦ θ) ↔
      OnePeriodVector.IsOptimalPortfolio P (fun ω ↦ S 1 ω - S 0 ω) u x θ := by
  have hgain (ψ : ℕ → Ω → F) (ω : Ω) :
      martingaleTransform ψ S 1 ω = inner ℝ (ψ 1 ω) (S 1 ω - S 0 ω) := by
    simp [martingaleTransform]
  refine ⟨fun h ↦ ⟨by simpa only [hgain] using h.integrable, fun θ' h' ↦ ?_⟩,
    fun h ↦ ⟨fun _ _ ↦ stronglyMeasurable_const, by simpa only [hgain] using h.integrable, ?_⟩⟩
  · simpa only [mem_ofPred_eq, hgain] using h.isMaxOn (a := fun _ _ ↦ θ')
      ⟨fun _ _ ↦ stronglyMeasurable_const, by simpa only [mem_ofPred_eq, hgain] using h'⟩
  · rintro ψ ⟨hψ, hψi⟩
    obtain ⟨θ', hθ'⟩ := stronglyMeasurable_bot_iff.1 (h0 ▸ hψ 0 one_pos)
    simp only [zero_add] at hθ'
    simp only [hgain, hθ'] at hψi
    simpa only [mem_ofPred_eq, hgain, hθ'] using h.isMaxOn hψi

section Existence

variable {B : ℝ}

private lemma convex_gainsWithin (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hu : ConcaveOn ℝ univ u) (hB : ∀ y, u y ≤ B) (K : ℝ≥0∞) :
    Convex ℝ (gainsWithin 𝓕 P S T u B x K) := by
  have hcont : Continuous u := continuousOn_univ.1 (hu.continuousOn isOpen_univ)
  have hm {φ : ℕ → Ω → F} (hφ : ∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) :
      Measurable fun ω ↦ ENNReal.ofReal (B - u (x + martingaleTransform φ S T ω)) :=
    (measurable_const.sub (measurable_utility hS hcont.measurable hφ)).ennreal_ofReal
  rintro _ ⟨φ, hφ, rfl, hK⟩ _ ⟨ψ, hψ, rfl, hK'⟩ a b ha hb hab
  refine ⟨a • φ + b • ψ, fun t ht ↦ ((hφ t ht).const_smul a).add ((hψ t ht).const_smul b),
    funext fun ω ↦ (martingaleTransform_smul_add_smul a b φ ψ ω).symm, ?_⟩
  calc expectedLoss P u B x _
      ≤ ∫⁻ ω, ENNReal.ofReal a * ENNReal.ofReal (B - u (x + martingaleTransform φ S T ω)) +
          ENNReal.ofReal b * ENNReal.ofReal (B - u (x + martingaleTransform ψ S T ω)) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
          (mul_nonneg ha (sub_nonneg.2 (hB _))) (mul_nonneg hb (sub_nonneg.2 (hB _)))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hu.2 (mem_univ (x + martingaleTransform φ S T ω))
          (mem_univ (x + martingaleTransform ψ S T ω)) ha hb hab
        simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h ⊢
        rw [show a * (x + martingaleTransform φ S T ω) + b * (x + martingaleTransform ψ S T ω) =
          x + (a * martingaleTransform φ S T ω + b * martingaleTransform ψ S T ω) by
            linear_combination x * hab] at h
        linear_combination h - B * hab
    _ = ENNReal.ofReal a * expectedLoss P u B x (martingaleTransform φ S T) +
          ENNReal.ofReal b * expectedLoss P u B x (martingaleTransform ψ S T) := by
        rw [lintegral_add_left ((hm hφ).const_mul _), lintegral_const_mul _ (hm hφ),
          lintegral_const_mul _ (hm hψ)]
        rfl
    _ ≤ ENNReal.ofReal a * K + ENNReal.ofReal b * K := by gcongr
    _ = K := by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- Under an equivalent martingale measure with bounded density, the gains of the strategies with
expected loss at most `K` are bounded in `L¹`. -/
private lemma exists_integral_abs_le [CompleteSpace F] {Q : Measure Ω}
    (hQ : IsEMM 𝓕 P S T Q) {C : ℝ≥0∞} (hC : C ≠ ∞) (hQC : Q ≤ C • P)
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hu : ConcaveOn ℝ univ u) (hB : ∀ y, u y ≤ B)
    (hne : ∃ y z, u y ≠ u z) {K : ℝ≥0∞} (hK : K ≠ ∞) :
    ∃ M : ℝ, ∀ G ∈ gainsWithin 𝓕 P S T u B x K, Integrable G Q ∧ ∫ ω, |G ω| ∂Q ≤ M := by
  have := hQ.isProb
  have hcont : Continuous u := continuousOn_univ.1 (hu.continuousOn isOpen_univ)
  obtain ⟨s, hs, a, hsa⟩ := hu.exists_le_add_mul_sub_of_ne hB hne
  refine ⟨|s|⁻¹ * (2 * ((C * K).toReal + |s * (x - a)|)), ?_⟩
  rintro _ ⟨φ, hφ, rfl, hφK⟩
  set G := martingaleTransform φ S T
  let l (ω : Ω) : ℝ := B - u (x + G ω)
  have hl0 (ω : Ω) : 0 ≤ l ω := sub_nonneg.2 (hB _)
  have hlm : Measurable l := measurable_const.sub (measurable_utility hS hcont.measurable hφ)
  have hlQ : ∫⁻ ω, ENNReal.ofReal (l ω) ∂Q ≤ C * K :=
    (lintegral_mono' hQC le_rfl).trans
      ((lintegral_smul_measure _ _).trans_le (mul_le_mul_right hφK C))
  have hCK : C * K ≠ ∞ := ENNReal.mul_ne_top hC hK
  have hli : Integrable l Q := (lintegral_ofReal_ne_top_iff_integrable hlm.aestronglyMeasurable
    (ae_of_all _ hl0)).1 (ne_top_of_le_ne_top hCK hlQ)
  have hlM : ∫ ω, l ω ∂Q ≤ (C * K).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hl0) hlm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hCK hlQ
  -- the gain of `s • φ` is bounded below by an integrable variable, so it has price zero
  have hsG : martingaleTransform (s • φ) S T = fun ω ↦ s * G ω := funext fun ω ↦ by
    simpa using martingaleTransform_smul_add_smul (M := S) (n := T) s 0 φ 0 ω
  have hlow (ω : Ω) : -(l ω + |s * (x - a)|) ≤ s * G ω := by
    have h₁ := hsa (x + G ω)
    have h₂ := le_abs_self (s * (x - a))
    simp only [l]
    linarith
  have hsφ : ∀ t < T, StronglyMeasurable[𝓕 t] ((s • φ) (t + 1)) := fun t ht ↦ (hφ t ht).const_smul s
  have hbi : Integrable (fun ω ↦ l ω + |s * (x - a)|) Q := hli.add (integrable_const _)
  have hsi : Integrable (fun ω ↦ s * G ω) Q := hsG ▸ hQ.integrable_martingaleTransform_of_le hsφ
    hbi.neg (ae_of_all _ fun ω ↦ by rw [hsG]; exact hlow ω) le_rfl
  have hs0 : ∫ ω, s * G ω ∂Q = 0 := hQ.integral_eq_of_predictable_replication hsφ hsi (c := 0)
    (ae_of_all _ fun ω ↦ by simp [hsG])
  have hGi : Integrable G Q := (hsi.const_mul s⁻¹).congr (ae_of_all _ fun ω ↦ by simp [hs])
  refine ⟨hGi, ?_⟩
  rw [le_inv_mul_iff₀ (abs_pos.2 hs), ← integral_const_mul]
  calc ∫ ω, |s| * |G ω| ∂Q ≤ ∫ ω, (s * G ω + 2 * (l ω + |s * (x - a)|)) ∂Q := by
        refine integral_mono (hGi.abs.const_mul _) (hsi.add (hbi.const_mul 2)) fun ω ↦ ?_
        have h₁ := hlow ω
        have h₂ := add_nonneg (hl0 ω) (abs_nonneg (s * (x - a)))
        dsimp only
        rw [← abs_mul]
        exact abs_le'.2 ⟨by linarith, by linarith⟩
    _ = 2 * (∫ ω, l ω ∂Q + |s * (x - a)|) := by
        rw [integral_add hsi (hbi.const_mul 2), hs0, integral_const_mul,
          integral_add hli (integrable_const _)]
        simp
    _ ≤ _ := by gcongr

/-- **The best expected utility in discrete time is attained.** In an arbitrage-free market with
finitely many assets and dates on any probability space, let `u` be a concave utility on the line
that is bounded above. From every initial capital `x` some predictable strategy has the largest
expected utility of terminal wealth. The prices need not be integrable and the positions need not be
bounded. -/
theorem exists_isOptimalStrategy [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hu : ConcaveOn ℝ univ u) (hbdd : BddAbove (range u)) (x : ℝ) :
    ∃ φ, IsOptimalStrategy 𝓕 P S T u x φ := by
  obtain ⟨B, hB'⟩ := hbdd
  have hB (y : ℝ) : u y ≤ B := hB' (mem_range_self y)
  have hcont : Continuous u := continuousOn_univ.1 (hu.continuousOn isOpen_univ)
  suffices h : ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      ∀ ψ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))) →
        ∫⁻ ω, ENNReal.ofReal (B - u (x + martingaleTransform φ S T ω)) ∂P ≤
          ∫⁻ ω, ENNReal.ofReal (B - u (x + martingaleTransform ψ S T ω)) ∂P from
    h.imp fun φ ⟨hφ, hle⟩ ↦ (isOptimalStrategy_iff_lintegral hS hcont.measurable hB hφ).2 hle
  by_cases hne : ∃ y z, u y ≠ u z
  swap
  · push Not at hne
    exact ⟨0, fun _ _ ↦ stronglyMeasurable_zero, fun ψ _ ↦
      (lintegral_congr fun ω ↦ by rw [hne (x + martingaleTransform 0 S T ω)]).le⟩
  obtain ⟨Q, hQ, C, hC, hQC⟩ := exists_isEMM_le_smul_of_noArbitrage hS hNA
  have := hQ.isProb
  let Λ : ℝ≥0∞ := ⨅ (ψ : ℕ → Ω → F) (_ : ∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))),
    expectedLoss P u B x (martingaleTransform ψ S T)
  have h0 : ∀ t < T, StronglyMeasurable[𝓕 t] ((0 : ℕ → Ω → F) (t + 1)) :=
    fun _ _ ↦ stronglyMeasurable_zero
  have hΛle {ψ : ℕ → Ω → F} (hψ : ∀ t < T, StronglyMeasurable[𝓕 t] (ψ (t + 1))) :
      Λ ≤ expectedLoss P u B x (martingaleTransform ψ S T) := iInf₂_le ψ hψ
  have hΛ : Λ ≠ ∞ := ne_top_of_le_ne_top (by simp [expectedLoss, martingaleTransform]) (hΛle h0)
  -- a minimising sequence of gains, and convex combinations of its tails that converge
  have hε (n : ℕ) : ∃ G, G ∈ gainsWithin 𝓕 P S T u B x (Λ + (n : ℝ≥0∞)⁻¹) := by
    obtain ⟨ψ, h⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hΛ
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)))
    obtain ⟨hψ, h⟩ := iInf_lt_iff.1 h
    exact ⟨_, ψ, hψ, rfl, h.le⟩
  choose G hG using fun n ↦ hε (n + 1)
  have hanti {K K' : ℝ≥0∞} (h : K ≤ K') :
      gainsWithin 𝓕 P S T u B x K ⊆ gainsWithin 𝓕 P S T u B x K' :=
    fun _ ⟨ψ, hψ, he, hle⟩ ↦ ⟨ψ, hψ, he, hle.trans h⟩
  have htail (n m : ℕ) : G (n + m) ∈ gainsWithin 𝓕 P S T u B x (Λ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
    hanti (by gcongr; omega) (hG (n + m))
  obtain ⟨M, hM⟩ := exists_integral_abs_le (x := x) hQ hC hQC hS hu hB hne
    (ENNReal.add_ne_top.2 ⟨hΛ, ENNReal.one_ne_top⟩)
  have hGM (n : ℕ) := hM (G n) (hanti (by gcongr; simp) (hG n))
  obtain ⟨g, W, hg, hlim⟩ := exists_convexHull_tendsto_ae_of_integral_abs_le
    (fun n ↦ (hGM n).1) fun n ↦ (hGM n).2
  have hgK (n : ℕ) := convexHull_min (range_subset_iff.2 (htail n))
    (convex_gainsWithin hS hu hB _) (hg n)
  choose ψ hψ hgψ hloss using hgK
  have hlimP : ∀ᵐ ω ∂P, Tendsto (fun n ↦ martingaleTransform (ψ n) S T ω) atTop (𝓝 (W ω)) :=
    hQ.ac'.ae_le (hlim.mono fun ω h ↦ h.congr fun n ↦ congrFun (hgψ n) ω)
  -- the limit is the gain of one strategy, and Fatou's lemma bounds its loss
  obtain ⟨φ, hφ, hW⟩ := predictablyReplicates_zero_of_tendsto hS hNA hψ hlimP
  refine ⟨φ, hφ, fun ψ' hψ' ↦ le_trans ?_ (hΛle hψ')⟩
  calc ∫⁻ ω, ENNReal.ofReal (B - u (x + martingaleTransform φ S T ω)) ∂P
      = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (B - u (x + martingaleTransform (ψ n) S T ω)))
          atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlimP, hW] with ω h₁ h₂
        rw [zero_add] at h₂
        rw [← h₂]
        exact (((ENNReal.continuous_ofReal.comp (continuous_const.sub (hcont.comp
          (continuous_const.add continuous_id)))).tendsto (W ω)).comp h₁).liminf_eq.symm
    _ ≤ liminf (fun n ↦ expectedLoss P u B x (martingaleTransform (ψ n) S T)) atTop :=
        lintegral_liminf_le' fun n ↦ (measurable_const.sub
          (measurable_utility hS hcont.measurable (hψ n))).ennreal_ofReal.aemeasurable
    _ ≤ liminf (fun n : ℕ ↦ Λ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (.of_forall fun n ↦ hgψ n ▸ hloss n)
    _ = Λ := by
        have h := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
        simpa using (tendsto_const_nhds.add h).liminf_eq

end Existence

end MathFinLib
