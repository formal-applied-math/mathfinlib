/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.Lundberg
public import BrownianMotion.StochasticIntegral.OptionalSampling
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import MathFinLib.Probability.Laws.ProductShift
import MathFinLib.Probability.Martingales.ContinuousExit
import MathFinLib.Probability.Martingales.RobustSnell.MartingaleLaws
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.StrongLaw

/-!
# The exact ruin probability, and when ruin is certain

**The exact value.** Let the surplus `X` of an insurer start at `u` and have right-continuous paths,
let `e^{−γX}` be a martingale for some `γ > 0`, and let `X` tend to infinity on almost every path
without ruin. Write `τ` for the time of ruin, the infimum of the times `t` with `X_t < 0`.
Lundberg's bound `ℙ(τ < ∞) ≤ e^{−γu}` (`Insurance/Lundberg.lean`) then has an exact form: `𝔼[e^{−γ
X_τ}; τ < ∞] = e^{−γu}`, and if ruin has positive probability, `ℙ(τ < ∞) = e^{−γu} / 𝔼[e^{−γ X_τ} ∣
τ < ∞]`.

The proof stops the martingale at `τ ∧ n`. Before ruin `X ≥ 0`, so `e^{−γX_n} ≤ 1` on `{τ > n}`, and
this part vanishes as `n → ∞`: on a path with ruin the event ends, and on a path without ruin `X_n`
tends to infinity. On `{τ ≤ n}` the stopped value is `e^{−γX_τ}`, which increases to its value on
`{τ < ∞}`. The identity is proved for processes in continuous time and for random walks. At ruin
`X_τ ≤ 0` (`stoppedValue_ruin_nonpos`), so the denominator is at least `1`.

**Certain ruin.** Let the steps of a random walk be i.i.d. and integrable, with mean at most zero
and not almost surely zero. Then the walk goes below zero from every start, almost surely. The proof
uses no moment beyond the first. Let `h v` be the probability that the walk started at `v` never
goes below zero, and `Y` one step. Then `h v = 𝔼[h(v + Y)]` for `v ≥ 0`. Integrating over `v ∈ [0,
n]` and letting `n → ∞` gives `𝔼[∫₀^Y h] = h(∞) 𝔼 Y ≤ 0`, where the integral is zero for `Y ≤ 0`
because `h` vanishes on the negative half-line. So `h(∞) = 0`, or `𝔼 Y = 0` and `h` vanishes on `[0,
Y)` almost surely; then the equation for `h` carries the zeros to infinity. A process with
independent stationary increments contains such a walk.

## Main results

* `MathFinLib.setIntegral_exp_neg_ruin`, `MathFinLib.measureReal_ruin_eq_div`: the identity and the
  exact ruin probability for a surplus in continuous time.
* `MathFinLib.setIntegral_exp_neg_ruin_surplus`, `MathFinLib.measureReal_ruin_surplus_eq_div`: the
  same for a random walk with an adjustment coefficient, and `MathFinLib.tendsto_surplus_atTop`: the
  surplus of such a walk tends to infinity.
* `MathFinLib.ae_exists_surplus_neg`: certain ruin of a random walk.
* `MathFinLib.ae_exists_add_sub_neg`: certain ruin of a process with independent stationary
  increments.

## References

* [J. Spielmann, *Classification of the bounds on the probability of ruin for Lévy processes with
  light-tailed jumps*][Spielmann2017], Proposition 4 for the exact value and Theorem 1 (A) for
  certain ruin, both for Lévy processes
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010], for the model

## Tags

ruin probability, certain ruin, time of ruin, adjustment coefficient, exponential martingale,
optional stopping, random walk, first-step analysis, collective risk theory, MSC 91G05, MSC 60G50,
MSC 60G40, JEL G22
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal MeasureTheory.Filtration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The exact probability -/

section Exact

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {γ u : ℝ}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [TopologicalSpace.PseudoMetrizableSpace ι] in
private lemma ruin_eq (X : ι → Ω → ℝ) :
    {ω | ∃ t, X t ω < 0} = {ω | hittingAfter X (Iio 0) ⊥ ω ≠ ⊤} := by
  ext ω
  simp [hittingAfter_eq_top_iff]

/-- The identity for a general set of times, along a sequence of times `s n → ∞`. -/
private lemma setIntegral_exp_ruin [approx : Approximable 𝓕 P] (hγ : 0 < γ)
    (h0 : ∀ᵐ ω ∂P, X ⊥ ω = u)
    (hX : Martingale (fun t ω ↦ Real.exp (-γ * X t ω)) 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 (hittingAfter X (Iio 0) ⊥))
    {s : ℕ → ι} (hs : Monotone s) (hs' : Tendsto s atTop atTop)
    (htop : ∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) → Tendsto (X · ω) atTop atTop) :
    ∫ ω in {ω | ∃ t, X t ω < 0},
      Real.exp (-γ * stoppedValue X (hittingAfter X (Iio 0) ⊥) ω) ∂P = Real.exp (-γ * u) := by
  set τ := hittingAfter X (Iio 0) ⊥ with hτ_def
  set M : ι → Ω → ℝ := fun t ω ↦ Real.exp (-γ * X t ω) with hM
  have hMc (ω : Ω) : IsRightContinuous (M · ω) :=
    (hc ω).continuous_comp (by fun_prop : Continuous fun x ↦ Real.exp (-γ * x))
  have hst := hX.stoppedProcess hMc hτ
  have hA (n : ℕ) : MeasurableSet {ω | τ ω ≤ s n} := 𝓕.le _ _ (hτ (s n))
  have hmean (n : ℕ) : ∫ ω, stoppedProcess M τ (s n) ω ∂P = Real.exp (-γ * u) := by
    have h := hst.setIntegral_eq (bot_le (a := s n)) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [← h, integral_congr_ae (g := fun _ ↦ Real.exp (-γ * u)), integral_const, probReal_univ,
      one_smul]
    filter_upwards [h0] with ω hω
    rw [stoppedProcess_eq_of_le bot_le, hM]
    simp only [hω]
  -- before ruin the exponential is at most one
  have hle {n : ℕ} {ω : Ω} (h : ¬ τ ω ≤ s n) : M (s n) ω ≤ 1 :=
    Real.exp_le_one_iff.2 <| by
      have := not_lt.1 (notMem_of_lt_hittingAfter (not_le.1 h) bot_le)
      nlinarith
  -- what is left of the martingale off the ruin event vanishes
  have hrest : Tendsto (fun n ↦ ∫ ω, {ω | τ ω ≤ s n}ᶜ.indicator (M (s n)) ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hX.integrable (s n)).indicator (hA n).compl).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · by_cases h : τ ω ≤ s n
      · simp [h]
      · rw [indicator_of_mem (by exact h), Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle h
    · filter_upwards [htop] with ω hω
      by_cases h : τ ω = ⊤
      · have hpos (t : ι) : 0 ≤ X t ω := not_lt.1 (hittingAfter_eq_top_iff.1 h t bot_le)
        refine (Real.tendsto_exp_atBot.comp
          (((hω hpos).comp hs').const_mul_atTop_of_neg (neg_neg_of_pos hγ))).congr fun n ↦ ?_
        rw [indicator_of_mem (by simp [h])]
        rfl
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs'.eventually_ge_atTop t] with n hn
        rw [indicator_of_notMem]
        simpa [← ht] using hn
  have hsplit (n : ℕ) : stoppedProcess M τ (s n)
      = {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) + {ω | τ ω ≤ s n}ᶜ.indicator (M (s n)) := by
    ext ω
    by_cases h : τ ω ≤ s n
    · simp [h, stoppedProcess_eq_of_ge h, stoppedValue]
    · simp [h, stoppedProcess_eq_of_le (not_le.1 h).le]
  have hi (n : ℕ) : Integrable ({ω | τ ω ≤ s n}.indicator (stoppedValue M τ)) P := by
    have h := (hst.integrable (s n)).sub ((hX.integrable (s n)).indicator (hA n).compl)
    rwa [hsplit, add_sub_cancel_right] at h
  have hlim : Tendsto (fun n ↦ ∫ ω, {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω ∂P) atTop
      (𝓝 (Real.exp (-γ * u))) := by
    refine (sub_zero (Real.exp (-γ * u)) ▸ hrest.const_sub _).congr fun n ↦ ?_
    rw [← hmean n, hsplit, integral_add' (hi n) ((hX.integrable _).indicator (hA n).compl),
      add_sub_cancel_right]
  have hpt (ω : Ω) : Tendsto (fun n ↦ {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω) atTop
      (𝓝 ({ω | ∃ t, X t ω < 0}.indicator (stoppedValue M τ) ω)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [ruin_eq]
    by_cases h : τ ω = ⊤
    · filter_upwards with n
      simp [h, ← hτ_def]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
      filter_upwards [hs'.eventually_ge_atTop t] with n hn
      rw [indicator_of_mem (by exact h), indicator_of_mem]
      simpa [← ht] using hn
  have hnn (ω : Ω) : 0 ≤ stoppedValue M τ ω := (Real.exp_pos _).le
  have hmono : ∀ ω, Monotone fun n ↦ {ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω :=
    fun ω m n hmn ↦ indicator_le_indicator_of_subset
      (show {ω | τ ω ≤ s m} ⊆ {ω | τ ω ≤ s n} from
        fun _ h ↦ le_trans h (WithTop.coe_le_coe.2 (hs hmn))) hnn ω
  have hint : Integrable ({ω | ∃ t, X t ω < 0}.indicator (stoppedValue M τ)) P := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).1) (ae_of_all _ hpt),
      ((lintegral_congr fun ω ↦ (hpt ω).eNorm.liminf_eq.symm).trans_le
        (lintegral_liminf_le' fun n ↦ (hi n).1.eNorm)).trans_lt ?_⟩
    have h : Tendsto (fun n ↦ ∫⁻ ω, ‖{ω | τ ω ≤ s n}.indicator (stoppedValue M τ) ω‖ₑ ∂P) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-γ * u)))) := by
      refine ((ENNReal.continuous_ofReal.tendsto _).comp hlim).congr fun n ↦ ?_
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦
        (Real.norm_of_nonneg (indicator_nonneg (fun ω _ ↦ hnn ω) ω)).symm))
    rw [h.liminf_eq]
    exact ENNReal.ofReal_lt_top
  have hruin : MeasurableSet {ω | ∃ t, X t ω < 0} := by
    have : {ω | ∃ t, X t ω < 0} = ⋃ n, {ω | τ ω ≤ s n} := by
      ext ω
      rw [ruin_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hn⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
      obtain ⟨n, hn⟩ := (hs'.eventually_ge_atTop t).exists
      exact ⟨n, by simpa [hτ_def, ← ht] using hn⟩
    rw [this]
    exact MeasurableSet.iUnion hA
  refine Eq.trans ?_ (tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hi hint
    (ae_of_all _ hmono) (ae_of_all _ hpt)) hlim)
  rw [integral_indicator hruin]
  rfl

/-- The identity over the ruin event, divided by the probability of ruin. -/
private lemma measureReal_eq_div_integral_cond {A : Set Ω} {f : Ω → ℝ} {c : ℝ} (hA : P A ≠ 0)
    (hc : c ≠ 0) (h : ∫ ω in A, f ω ∂P = c) : P.real A = c / ∫ ω, f ω ∂P[|A] := by
  have hA' : P.real A ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hA
  rw [ProbabilityTheory.cond, integral_smul_measure, h, ENNReal.toReal_inv, smul_eq_mul]
  change _ = c / ((P.real A)⁻¹ * c)
  field_simp

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
/-- **The surplus at the time of ruin is at most zero** for a right-continuous path. In discrete
time it is negative; in continuous time a path can reach zero continuously and then go below. -/
theorem stoppedValue_ruin_nonpos {ω : Ω} (hc : IsRightContinuous (X · ω))
    (h : ∃ t, X t ω < 0) : stoppedValue X (hittingAfter X (Iio 0) ⊥) ω ≤ 0 := by
  obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1
    (by simpa [hittingAfter_eq_top_iff] using h : hittingAfter X (Iio 0) ⊥ ω ≠ ⊤)
  rw [stoppedValue, ← hσ]
  change X σ ω ≤ 0
  by_contra! hpos
  obtain ⟨t, ht⟩ := h
  have hσt : σ < t := by
    refine (WithTop.coe_le_coe.1 (hσ ▸ hittingAfter_le_of_mem bot_le ht)).lt_of_ne ?_
    rintro rfl
    exact hpos.not_gt ht
  obtain ⟨b, hb, hbs⟩ := (nhdsGT_basis_of_exists_gt ⟨t, hσt⟩).eventually_iff.1
    ((hc σ).eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr, hr0⟩ := hittingAfter_lt_iff.1 (hσ ▸ WithTop.coe_lt_coe.2 hb)
  have hσr : σ ≤ r := WithTop.coe_le_coe.1 (hσ ▸ hittingAfter_le_of_mem bot_le hr0)
  rcases hσr.eq_or_lt with rfl | hσr
  · exact hpos.not_gt hr0
  · exact (hbs ⟨hσr, hr.2⟩).not_gt hr0

end Exact

section Process

variable {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {γ u : ℝ}

/-- **The exponential martingale at the time of ruin.** Let the surplus `X` start at `u` and have
right-continuous paths, let `e^{−γX}` be a martingale for some `γ > 0`, and let `X` tend to infinity
on almost every path without ruin. With `τ` the time of ruin,
`𝔼[e^{−γ X_τ}; τ < ∞] = e^{−γu}`. The filtration need not be right-continuous, and the increments
need not be independent. -/
theorem setIntegral_exp_neg_ruin (hγ : 0 < γ) (h0 : ∀ᵐ ω ∂P, X 0 ω = u)
    (hX : Martingale (fun t ω ↦ Real.exp (-γ * X t ω)) 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (htop : ∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) → Tendsto (X · ω) atTop atTop) :
    ∫ ω in {ω | ∃ t, X t ω < 0},
      Real.exp (-γ * stoppedValue X (hittingAfter X (Iio 0) 0) ω) ∂P = Real.exp (-γ * u) := by
  have hX' := hX.rightCont fun ω ↦
    (hc ω).continuous_comp (by fun_prop : Continuous fun x ↦ Real.exp (-γ * x))
  have ha : Adapted 𝓕₊ X := fun t ↦ by
    have := ((hX'.stronglyAdapted t).measurable.log).const_mul (-γ)⁻¹
    simpa [Real.log_exp, hγ.ne'] using this
  exact setIntegral_exp_ruin (approx := NNReal.approximable) hγ h0 hX' hc
    (isStoppingTime_hittingAfter_of_open ha hc isOpen_Iio ⊥) Nat.mono_cast tendsto_natCast_atTop_atTop htop

/-- **The exact ruin probability.** Under the hypotheses of `setIntegral_exp_neg_ruin`, if ruin has
positive probability then `ℙ(τ < ∞) = e^{−γu} / 𝔼[e^{−γ X_τ} ∣ τ < ∞]`. -/
theorem measureReal_ruin_eq_div (hγ : 0 < γ) (h0 : ∀ᵐ ω ∂P, X 0 ω = u)
    (hX : Martingale (fun t ω ↦ Real.exp (-γ * X t ω)) 𝓕 P)
    (hc : ∀ ω, IsRightContinuous (X · ω))
    (htop : ∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) → Tendsto (X · ω) atTop atTop)
    (hruin : P {ω | ∃ t, X t ω < 0} ≠ 0) :
    P.real {ω | ∃ t, X t ω < 0} = Real.exp (-γ * u) /
      ∫ ω, Real.exp (-γ * stoppedValue X (hittingAfter X (Iio 0) 0) ω)
        ∂P[|{ω | ∃ t, X t ω < 0}] :=
  measureReal_eq_div_integral_cond hruin (Real.exp_pos _).ne'
    (setIntegral_exp_neg_ruin hγ h0 hX hc htop)

end Process

section Walk

variable {Y : ℕ → Ω → ℝ} {R u : ℝ}

/-- **At an adjustment coefficient the surplus tends to infinity.** If the period results are i.i.d.
and integrable, not almost surely zero, and `𝔼[e^{−R Y₀}] = 1` for some `R > 0`, then `𝔼 Y₀ > 0`,
because `e^{−Ry} > 1 − Ry` for `y ≠ 0`, and the strong law of large numbers applies. -/
theorem tendsto_surplus_atTop (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hne : ¬ Y 0 =ᵐ[P] 0) (hR : 0 < R) (hadj : mgf (Y 0) P (-R) = 1) (u : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ surplus u Y n ω) atTop atTop := by
  have hexp : Integrable (fun ω ↦ Real.exp (-R * Y 0 ω)) P :=
    Integrable.of_integral_ne_zero (by change mgf (Y 0) P (-R) ≠ 0; simp [hadj])
  have hnn (ω : Ω) : 0 ≤ Real.exp (-R * Y 0 ω) - 1 + R * Y 0 ω := by
    linarith [Real.add_one_le_exp (-R * Y 0 ω)]
  have hi := (hexp.sub (integrable_const 1)).add (hint.const_mul R)
  have hval : ∫ ω, (Real.exp (-R * Y 0 ω) - 1 + R * Y 0 ω) ∂P = R * ∫ ω, Y 0 ω ∂P := by
    rw [integral_add (f := fun ω ↦ Real.exp (-R * Y 0 ω) - 1) (hexp.sub (integrable_const 1))
        (hint.const_mul R),
      integral_sub hexp (integrable_const 1), integral_const_mul]
    change mgf (Y 0) P (-R) - _ + _ = _
    simp [hadj]
  have hmean : 0 < ∫ ω, Y 0 ω ∂P := by
    refine pos_of_mul_pos_right ((hval ▸ integral_nonneg hnn).lt_of_ne fun h ↦ hne ?_) hR.le
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).1 (hval.trans h.symm)] with ω hω
    by_contra hy
    have := Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.2 hR.ne') hy)
    have hω' : Real.exp (-R * Y 0 ω) - 1 + R * Y 0 ω = 0 := hω
    linarith
  filter_upwards [strong_law_ae_real Y hint (fun i j hij ↦ hindep.indepFun hij) hident] with ω hω
  refine tendsto_atTop_add_const_left _ u
    ((Tendsto.pos_mul_atTop hmean hω tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-- **The exponential martingale at the time of ruin of a random walk.** Let the period results `Yₖ`
be i.i.d., let `R > 0` satisfy `𝔼[e^{−R Y₀}] = 1`, and let the surplus `Uₙ = u + ∑_{k<n} Yₖ` tend to
infinity on almost every path without ruin. With `τ` the time of ruin,
`𝔼[e^{−R U_τ}; τ < ∞] = e^{−Ru}`. -/
theorem setIntegral_exp_neg_ruin_surplus (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hR : 0 < R) (hadj : mgf (Y 0) P (-R) = 1)
    (htop : ∀ᵐ ω ∂P, (∀ n, 0 ≤ surplus u Y n ω) → Tendsto (surplus u Y · ω) atTop atTop) :
    ∫ ω in {ω | ∃ n, surplus u Y n ω < 0},
      Real.exp (-R * stoppedValue (surplus u Y) (hittingAfter (surplus u Y) (Iio 0) 0) ω) ∂P
        = Real.exp (-R * u) := by
  have ha : Adapted (incrementFiltration Y hY) (surplus u Y) := fun n ↦
    (adapted_sum_incrementFiltration hY n).const_add u
  exact setIntegral_exp_ruin hR (ae_of_all _ fun ω ↦ by simp [surplus])
    (lundbergExp_martingale u hY hindep hident hadj)
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous)
    (ha.isStoppingTime_hittingAfter measurableSet_Iio) monotone_id tendsto_id htop

/-- **The exact ruin probability of a random walk.** Under the hypotheses of
`setIntegral_exp_neg_ruin_surplus`, if ruin has positive probability then
`ℙ(τ < ∞) = e^{−Ru} / 𝔼[e^{−R U_τ} ∣ τ < ∞]`. For integrable results that are not almost surely
zero, the surplus tends to infinity by `tendsto_surplus_atTop`. -/
theorem measureReal_ruin_surplus_eq_div (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hR : 0 < R) (hadj : mgf (Y 0) P (-R) = 1)
    (htop : ∀ᵐ ω ∂P, (∀ n, 0 ≤ surplus u Y n ω) → Tendsto (surplus u Y · ω) atTop atTop)
    (hruin : P {ω | ∃ n, surplus u Y n ω < 0} ≠ 0) :
    P.real {ω | ∃ n, surplus u Y n ω < 0} = Real.exp (-R * u) /
      ∫ ω, Real.exp (-R * stoppedValue (surplus u Y) (hittingAfter (surplus u Y) (Iio 0) 0) ω)
        ∂P[|{ω | ∃ n, surplus u Y n ω < 0}] :=
  measureReal_eq_div_integral_cond hruin (Real.exp_pos _).ne'
    (setIntegral_exp_neg_ruin_surplus hY hindep hident hR hadj htop)

end Walk

/-! ### Certain ruin -/

section Certain

/-- A bounded nondecreasing solution of the first-step equation of a walk whose steps have mean at
most zero and are not zero vanishes, if it vanishes on the negative half-line. -/
private lemma eq_zero_of_firstStep {η : Measure ℝ} [IsProbabilityMeasure η]
    (hi : Integrable (fun x ↦ x) η) (hmean : ∫ x, x ∂η ≤ 0) (hne : ¬ ∀ᵐ x ∂η, x = 0) {h : ℝ → ℝ}
    (hmono : Monotone h) (h0 : ∀ v, 0 ≤ h v) (h1 : ∀ v, h v ≤ 1) (hneg : ∀ v < 0, h v = 0)
    (hstep : ∀ v, 0 ≤ v → h v = ∫ a, h (v + a) ∂η) (v : ℝ) : h v = 0 := by
  have hn (v : ℝ) : ‖h v‖ ≤ 1 := by rw [Real.norm_of_nonneg (h0 v)]; exact h1 v
  have hii (a b : ℝ) : IntervalIntegrable h volume a b := hmono.intervalIntegrable
  have hhi (v : ℝ) : Integrable (fun a ↦ h (v + a)) η :=
    .of_bound (hmono.measurable.comp (measurable_const_add v)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ hn _)
  -- the largest value of `h`, at infinity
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

variable {Y : ℕ → Ω → ℝ}

/-- **Ruin is certain for a random walk whose gains have mean at most zero.** Let the period results
`Yₖ` be i.i.d. and integrable with `𝔼 Y₀ ≤ 0`, and not almost surely zero. Then for every initial
capital `u` the surplus `u + ∑_{k<n} Yₖ` is almost surely negative at some time. -/
theorem ae_exists_surplus_neg (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hmean : ∫ ω, Y 0 ω ∂P ≤ 0) (hne : ¬ Y 0 =ᵐ[P] 0) (u : ℝ) :
    ∀ᵐ ω ∂P, ∃ n, surplus u Y n ω < 0 := by
  set η := P.map (Y 0) with hη
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).2 inferInstance
  set A : ℝ → Set (ℕ → ℝ) := fun v ↦ {y | ∀ n, 0 ≤ v + ∑ k ∈ Finset.range n, y k} with hA
  have hAm (v : ℝ) : MeasurableSet (A v) := by
    simp only [hA, ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (by fun_prop)
  have hlaw : P.map (fun ω k ↦ Y k ω) = Measure.infinitePi fun _ : ℕ ↦ η := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hY).1 hindep]
    exact congrArg _ (funext fun k ↦ (hident k).map_eq)
  have h : (Measure.infinitePi fun _ : ℕ ↦ η).real (A u) = 0 := by
    refine eq_zero_of_firstStep (η := η) (h := fun v ↦ (Measure.infinitePi fun _ ↦ η).real (A v))
      ?_ ?_ ?_ (fun a b hab ↦ measureReal_mono fun y hy n ↦ (hy n).trans (by gcongr))
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one) (fun v hv ↦ ?_)
      (fun v hv ↦ infinitePi_real_forall_nonneg_step η hv) u
    · exact (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).2 hint
    · rwa [hη, integral_map (f := fun x : ℝ ↦ x) (hY 0).aemeasurable
        measurable_id.aestronglyMeasurable]
    · rwa [hη, ae_map_iff (hY 0).aemeasurable (measurableSet_singleton 0)]
    · have : A v = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hv.not_ge (by simpa using hy 0)
      simp only [this, measureReal_empty]
  rw [← hlaw, map_measureReal_apply (measurable_pi_iff.2 hY) (hAm u),
    measureReal_eq_zero_iff] at h
  exact measure_mono_null (show {ω | ∃ n, surplus u Y n ω < 0}ᶜ ⊆ (fun ω k ↦ Y k ω) ⁻¹' A u from
    fun ω hω n ↦ not_lt.1 fun hn ↦ hω ⟨n, hn⟩) h

/-- **Ruin is certain for a process with independent stationary increments whose gains have mean at
most zero.** Let `S` have independent increments, and for one time `t` let the increments over the
periods `[kt, (k+1)t]` have the law of `S_t − S_0`, which is integrable with mean at most zero and
not almost surely zero. Then for every `u` the surplus `u + S − S_0` is almost surely negative at
some time. No regularity of the paths is used. -/
theorem ae_exists_add_sub_neg {S : ℝ≥0 → Ω → ℝ} (hS : ∀ t, Measurable (S t))
    (hindep : HasIndepIncrements S P) (t : ℝ≥0)
    (hstat : ∀ k : ℕ, IdentDistrib (S ((k + 1) * t) - S (k * t)) (S t - S 0) P P)
    (hint : Integrable (S t - S 0) P) (hmean : ∫ ω, (S t ω - S 0 ω) ∂P ≤ 0)
    (hne : ¬ S t =ᵐ[P] S 0) (u : ℝ) :
    ∀ᵐ ω ∂P, ∃ s, u + (S s ω - S 0 ω) < 0 := by
  have hm : Monotone fun k : ℕ ↦ (k : ℝ≥0) * t := fun a b hab ↦ by dsimp only; gcongr
  set Y : ℕ → Ω → ℝ := fun k ω ↦ S ((k + 1 : ℕ) * t) ω - S (k * t) ω with hY
  have hY0 : Y 0 = S t - S 0 := by ext ω; simp [hY]
  have hYk (k : ℕ) : Y k = S ((k + 1) * t) - S (k * t) := by ext ω; simp [hY]
  have h := ae_exists_surplus_neg (Y := Y) (fun k ↦ (hS _).sub (hS _)) (hindep.nat hm)
    (fun k ↦ by rw [hYk, hY0]; exact hstat k) (hY0 ▸ hint) (by rw [hY0]; exact hmean)
    (by rw [hY0]; exact fun h ↦ hne (h.mono fun ω hω ↦ sub_eq_zero.1 hω)) u
  filter_upwards [h] with ω ⟨n, hω⟩
  have hsum : ∑ k ∈ Finset.range n, Y k ω = S (n * t) ω - S 0 ω :=
    (Finset.sum_range_sub (fun k : ℕ ↦ S (k * t) ω) n).trans (by simp)
  exact ⟨n * t, by rwa [surplus, hsum] at hω⟩

end Certain

end MathFinLib
