/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.PollaczekKhinchine
public import MathFinLib.Probability.Dependence.IndependentPairs
public import MathFinLib.Probability.Laws.FirstJumpEquation
public import Mathlib.Probability.Process.HittingTime

/-!
# The time of ruin: its transform and its mean

I.i.d. claims `Xₖ ≥ 0` arrive at the times of an independent Poisson process of rate `λ > 0` against
a premium rate `c > 0`, and `T` is the first time the surplus is negative, `∞` if it never is. The
ruin probability `ψ` says whether the insurer fails; this module is about when.

* For `δ ≥ 0` the transform `φ(u) = E_u[e^{−δT}; T < ∞]` solves
  `c φ'(u) − (λ + δ) φ(u) + λ ∫_{[0,u]} φ(u − y) F(dy) + λ P(Y > u) = 0` at every `u ≥ 0`, with the
  right derivative `φ'` and `F` the law of a claim `Y`. No moment of the claims is needed. The
  right derivative is needed: `φ` can have a kink where `F` has an atom.
* If `c > λμ` with `μ = E Y > 0`, and `E Y² < ∞`, then
  `c E₀[T; T < ∞] = ∫₀^∞ ψ(u) du = λ E[Y²] / (2(c − λμ))`.

The first claim arrives at a time `t ∼ Exp(λ)` and leaves `u + ct − Y`, or ruin if this is negative.
So `φ(u) = ∫₀^∞ λ e^{−(λ+δ)t} g(u + ct) dt` with `g(v) = E φ(v − Y)` and `φ = 1` below `0`. The
equation is the right derivative of this integral, as `g` is continuous from the right.

The integral of `ψ` comes from its renewal equation. With the equilibrium law `B₀` of the claims and
`ρ = λμ/c`, the equation integrates to `(1 − ρ) ∫₀ᵛ ψ = ρ ∫₀ᵛ (1 − ψ(v − y)) B₀(y, ∞) dy`, and the
right side tends to `ρ` times the mean of `B₀`. This is the mean of the geometric sum of the
Pollaczek–Khinchine formula.

For the mean of `T`, the equation integrated over `[0, ∞)` is `c φ(0) = λμ − δ ∫₀^∞ φ(u) du`. Its
difference from the case `δ = 0`, divided by `δ`, is `c E₀[(1 − e^{−δT})/δ; T < ∞] = ∫₀^∞ φ(u) du`,
and `δ → 0` gives the identity. It is not assumed that `E_u[T; T < ∞]` is integrable in `u`, as
Yurieva's Theorem 3 does.

## Main definitions

* `cramerLundbergRuinTime`: the time of ruin, with values in `[0, ∞]`.
* `ruinTransform`: the transform `E_u[e^{−δT}; T < ∞]`.

## Main results

* `cramerLundbergRuinTime_lt_top_iff`: the time of ruin is finite exactly on ruin.
* `ruinTransform_zero`: at `δ = 0` the transform is the ruin probability.
* `ruinTransform_mem_Icc`: for `δ ≥ 0` it lies between `0` and the ruin probability.
* `IsPoissonProcess.continuousOn_ruinTransform`: it is continuous in the initial capital.
* `IsPoissonProcess.ruinTransform_equation`: the integro-differential equation.
* `IsPoissonProcess.integral_ruin`: the integral of the ruin probability.
* `IsPoissonProcess.premium_mul_integral_ruinTime`: the mean time of ruin without initial reserve.

## References

* [G. Yurieva, *The Laplace transform of the time of ruin in the Cramér–Lundberg model with Erlang
  E₂(μ) claims: spectrum, exact moments and matrix reduction*][Yurieva2026], Proposition 1 and
  Theorem 3
* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the Cramér–Lundberg
  Model to its Diffusion Approximation*][CohenYoung2020], (2.4)

## Tags

time of ruin, Laplace transform, integro-differential equation, ruin probability, Cramér–Lundberg
model, MSC 91G05, MSC 60G51, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The **time of ruin** of the Cramér–Lundberg surplus: the first time the surplus is negative,
and `∞` if it never is. -/
noncomputable def cramerLundbergRuinTime (u c : ℝ) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    Ω → ℝ≥0∞ :=
  hittingAfter (cramerLundbergSurplus u c N X) (Iio 0) 0

/-- The **transform of the time of ruin**, `E_u[e^{−δT}; T < ∞]`, for `δ ≥ 0`. For `δ < 0` the
exponential need not be integrable, and the value is then `0` and has no meaning. -/
noncomputable def ruinTransform (P : Measure Ω) (δ u c : ℝ) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    ℝ :=
  ∫ ω in {ω | cramerLundbergRuinTime u c N X ω < ∞},
    Real.exp (-(δ * (cramerLundbergRuinTime u c N X ω).toReal)) ∂P

/-- The time of ruin is finite exactly when the surplus is negative at some time. -/
lemma cramerLundbergRuinTime_lt_top_iff {u c : ℝ} {N : ℝ≥0 → Ω → ℕ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    cramerLundbergRuinTime u c N X ω < ∞ ↔ ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0 := by
  have h : cramerLundbergRuinTime u c N X ω = ∞ ↔ _ :=
    hittingAfter_eq_top_iff (u := cramerLundbergSurplus u c N X) (s := Iio 0) (n := 0) (ω := ω)
  rw [lt_top_iff_ne_top, Ne, h]
  simp

/-- The transform at `δ = 0` is the probability of ruin. -/
lemma ruinTransform_zero (u c : ℝ) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    ruinTransform P 0 u c N X
      = P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} := by
  simp [ruinTransform, cramerLundbergRuinTime_lt_top_iff]

/-- For `δ ≥ 0` the transform lies between `0` and the probability of ruin. -/
lemma ruinTransform_mem_Icc [IsFiniteMeasure P] {δ : ℝ} (hδ : 0 ≤ δ) (u c : ℝ)
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    ruinTransform P δ u c N X
      ∈ Icc 0 (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}) := by
  refine ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, ?_⟩
  have h := norm_setIntegral_le_of_norm_le_const (μ := P) (C := 1)
    (s := {ω | cramerLundbergRuinTime u c N X ω < ∞})
    (f := fun ω ↦ Real.exp (-(δ * (cramerLundbergRuinTime u c N X ω).toReal)))
    (measure_lt_top _ _) fun ω _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ ENNReal.toReal_nonneg))
  simp only [one_mul, cramerLundbergRuinTime_lt_top_iff] at h
  simpa only [ruinTransform, cramerLundbergRuinTime_lt_top_iff] using (le_abs_self _).trans h

/-! ### The discounted ruin of a walk at claim times -/

/-- The largest `e^{−δ(t₀ + ⋯ + tₙ₋₁)}` over the `n` at which the walk
`v + ∑_{k<n} (c tₖ − xₖ)` is negative, and `0` if there is none. For waiting times `tₖ ≥ 0` the
first such `n` gives the largest value. -/
private noncomputable def walkWeight (δ c v : ℝ) (z : ℕ → ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ n, if v + ∑ k ∈ Finset.range n, (c * (z k).1 - (z k).2) < 0 then
    ENNReal.ofReal (Real.exp (-(δ * ∑ k ∈ Finset.range n, (z k).1))) else 0

private lemma measurable_walkWeight (δ c : ℝ) :
    Measurable fun p : ℝ × (ℕ → ℝ × ℝ) ↦ walkWeight δ c p.1 p.2 := by
  unfold walkWeight
  refine Measurable.iSup fun n ↦ Measurable.ite (measurableSet_lt ?_ measurable_const) ?_
    measurable_const <;> fun_prop

/-- The first step of the walk: what comes after it is a walk from `v + c t₀ − x₀`, discounted
by `e^{−δt₀}`. -/
private lemma walkWeight_step (δ c : ℝ) {v : ℝ} (hv : 0 ≤ v) (z : ℕ → ℝ × ℝ) :
    walkWeight δ c v z = ENNReal.ofReal (Real.exp (-(δ * (z 0).1)))
      * walkWeight δ c (v + c * (z 0).1 - (z 0).2) fun n ↦ z (n + 1) := by
  unfold walkWeight
  rw [← sup_iSup_nat_succ, ENNReal.mul_iSup]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, not_lt.2 hv, ite_false, bot_sup_eq,
    ← ENNReal.bot_eq_zero]
  refine iSup_congr fun n ↦ ?_
  have h : v + ∑ k ∈ Finset.range (n + 1), (c * (z k).1 - (z k).2)
      = v + c * (z 0).1 - (z 0).2
        + ∑ k ∈ Finset.range n, (c * (z (k + 1)).1 - (z (k + 1)).2) := by
    rw [Finset.sum_range_succ']; ring
  rw [h, mul_ite, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    Finset.sum_range_succ', ENNReal.bot_eq_zero, mul_zero]
  congr 4
  ring

private lemma walkWeight_antitone (δ c : ℝ) (z : ℕ → ℝ × ℝ) :
    Antitone fun v ↦ walkWeight δ c v z := fun a b hab ↦ iSup_mono fun n ↦ by
  by_cases h : b + ∑ k ∈ Finset.range n, (c * (z k).1 - (z k).2) < 0
  · rw [ite_eq_left h, ite_eq_left (lt_of_le_of_lt (by gcongr) h)]
  · rw [ite_eq_right h]; exact zero_le

private lemma walkWeight_le_one {δ : ℝ} (hδ : 0 ≤ δ) (c v : ℝ) {z : ℕ → ℝ × ℝ}
    (hz : ∀ k, 0 ≤ (z k).1) : walkWeight δ c v z ≤ 1 := iSup_le fun n ↦ by
  split_ifs
  · exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg hδ (Finset.sum_nonneg fun k _ ↦ hz k))))
  · exact zero_le

private lemma walkWeight_of_neg {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) {v : ℝ} (hv : v < 0)
    {z : ℕ → ℝ × ℝ} (hz : ∀ k, 0 ≤ (z k).1) : walkWeight δ c v z = 1 :=
  (walkWeight_le_one hδ c v hz).antisymm <| le_iSup_of_le 0 (by simp [hv])

/-- On a path, ruin happens at the first claim that makes the surplus negative. -/
private lemma ruinTime_eq {T X : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {u c : ℝ} (hc : 0 ≤ c) {ω : Ω}
    (hN : ∀ t n, n ≤ N t ω ↔ arrivalTime T n ω ≤ t) (hT : ∀ k, 0 ≤ T k ω)
    (hX : ∀ k, 0 ≤ X k ω) {n : ℕ} (hn : surplus u (fun k ω ↦ c * T k ω - X k ω) n ω < 0)
    (hmin : ∀ m < n, 0 ≤ surplus u (fun k ω ↦ c * T k ω - X k ω) m ω) :
    cramerLundbergRuinTime u c N X ω = ENNReal.ofReal (arrivalTime T n ω) := by
  have hA : 0 ≤ arrivalTime T n ω := Finset.sum_nonneg fun k _ ↦ hT k
  have hmem : cramerLundbergSurplus u c N X (arrivalTime T n ω).toNNReal ω < 0 := by
    have hle := (hN (arrivalTime T n ω).toNNReal n).2 (Real.coe_toNNReal _ hA).ge
    have hsum : ∑ i ∈ Finset.range n, X i ω
        ≤ ∑ i ∈ Finset.range (N (arrivalTime T n ω).toNNReal ω), X i ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun i _ _ ↦ hX i
    rw [surplus_gap_eq] at hn
    unfold cramerLundbergSurplus compoundSum
    rw [Real.coe_toNNReal _ hA]
    linarith
  refine le_antisymm (hittingAfter_le_of_mem zero_le hmem) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨s, ⟨-, hs⟩, hneg⟩ :=
    hittingAfter_lt_iff.1 (show cramerLundbergRuinTime u c N X ω
      < ((arrivalTime T n ω).toNNReal : ℝ≥0∞) from hlt)
  have harr := (hN s _).1 le_rfl
  have hlt' : N s ω < n := by
    by_contra h
    have h1 := (hN s n).1 (not_lt.1 h)
    exact (Real.toNNReal_le_iff_le_coe.2 h1).not_gt hs
  have hpos := hmin _ hlt'
  rw [surplus_gap_eq] at hpos
  have hneg' : cramerLundbergSurplus u c N X s ω < 0 := hneg
  unfold cramerLundbergSurplus compoundSum at hneg'
  nlinarith [mul_le_mul_of_nonneg_left harr hc]

/-- On a path, the weight of the walk at claim times is `e^{−δT}` if ruin happens and `0`
otherwise. -/
private lemma walkWeight_eq {T X : ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {δ u c : ℝ} (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) {ω : Ω} (hN : ∀ t n, n ≤ N t ω ↔ arrivalTime T n ω ≤ t)
    (hT : ∀ k, 0 ≤ T k ω) (hX : ∀ k, 0 ≤ X k ω) :
    walkWeight δ c u (fun k ↦ (T k ω, X k ω))
      = {ω | cramerLundbergRuinTime u c N X ω < ∞}.indicator
          (fun ω ↦ ENNReal.ofReal
            (Real.exp (-(δ * (cramerLundbergRuinTime u c N X ω).toReal)))) ω := by
  have hiff := exists_surplus_neg_iff (u := u) hc ω hN hT hX
  by_cases h : ∃ n, surplus u (fun k ω ↦ c * T k ω - X k ω) n ω < 0
  · classical
    have hT' := ruinTime_eq hc hN hT hX (Nat.find_spec h) fun m hm ↦ not_lt.1 (Nat.find_min h hm)
    have hA : 0 ≤ arrivalTime T (Nat.find h) ω := Finset.sum_nonneg fun k _ ↦ hT k
    rw [indicator_of_mem (cramerLundbergRuinTime_lt_top_iff.2 (hiff.2 h)), hT',
      ENNReal.toReal_ofReal hA]
    refine le_antisymm (iSup_le fun n ↦ ?_)
      (le_iSup_of_le (Nat.find h) (ite_eq_left (Nat.find_spec h)).ge)
    split_ifs with hn
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ hδ)))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.find_min' h hn))
        fun k _ _ ↦ hT k
    · exact zero_le
  · rw [indicator_of_notMem fun h' ↦ h (hiff.1 (cramerLundbergRuinTime_lt_top_iff.1 h'))]
    exact ENNReal.iSup_eq_zero.2 fun n ↦ ite_eq_right fun hn ↦ h ⟨n, hn⟩

namespace IsPoissonProcess

variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hN : IsPoissonProcess N rate P) (hr : 0 < rate)
  {X : ℕ → Ω → ℝ} {δ c : ℝ} (hX : ∀ k, 0 ≤ᵐ[P] X k) (hm : ∀ k, Measurable (X k))

include hN hr hX

/-- Almost surely the weight of the walk at claim times is `e^{−δT}` on ruin and `0` otherwise. -/
private lemma walkWeight_ae_eq (hδ : 0 ≤ δ) (hc : 0 ≤ c) (u : ℝ) :
    (fun ω ↦ walkWeight δ c u fun k ↦ (interarrival N k ω, X k ω)) =ᵐ[P]
      {ω | cramerLundbergRuinTime u c N X ω < ∞}.indicator (fun ω ↦ ENNReal.ofReal
        (Real.exp (-(δ * (cramerLundbergRuinTime u c N X ω).toReal)))) := by
  filter_upwards [hN.isArrivalCount hr, hN.ae_interarrival_pos hr, ae_all_iff.2 hX] with ω h1 h2 h3
  exact walkWeight_eq hδ hc h1 (fun k ↦ (h2 k).le) h3

include hm

omit hr hX in
private lemma measurable_walk (v : ℝ) :
    Measurable fun ω ↦ walkWeight δ c v fun k ↦ (interarrival N k ω, X k ω) :=
  (measurable_walkWeight δ c).comp (measurable_const.prodMk
    (Measurable.of_eval fun k ↦ (measurable_interarrival hN k).prodMk (hm k)))

private lemma nullMeasurableSet_ruinTime_lt_top (hc : 0 ≤ c) (u : ℝ) :
    NullMeasurableSet {ω | cramerLundbergRuinTime u c N X ω < ∞} P := by
  simpa only [cramerLundbergRuinTime_lt_top_iff] using hN.nullMeasurableSet_ruin hr hX hm u hc

private lemma ruinTransform_eq_toReal (hδ : 0 ≤ δ) (hc : 0 ≤ c) (u : ℝ) :
    ruinTransform P δ u c N X
      = (∫⁻ ω, walkWeight δ c u (fun k ↦ (interarrival N k ω, X k ω)) ∂P).toReal := by
  have h := hN.walkWeight_ae_eq hr hX hδ hc u
  rw [← integral_toReal (hN.measurable_walk hm u).aemeasurable
    (h.mono fun ω hω ↦ by
      refine lt_of_eq_of_lt hω ?_
      exact (indicator_le_self' (fun _ _ ↦ zero_le) ω).trans_lt ENNReal.ofReal_lt_top),
    ruinTransform, ← integral_indicator₀ (hN.nullMeasurableSet_ruinTime_lt_top hr hX hm hc u)]
  refine integral_congr_ae (h.mono fun ω hω ↦ ?_)
  refine Eq.trans ?_ (congrArg ENNReal.toReal hω).symm
  by_cases hT : ω ∈ {ω | cramerLundbergRuinTime u c N X ω < ∞}
  · rw [indicator_of_mem hT, indicator_of_mem hT, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [indicator_of_notMem hT, indicator_of_notMem hT, ENNReal.toReal_zero]

variable [IsProbabilityMeasure P]

omit hX hm in
private lemma lintegral_walkWeight_le_one (hδ : 0 ≤ δ) (u : ℝ) :
    ∫⁻ ω, walkWeight δ c u (fun k ↦ (interarrival N k ω, X k ω)) ∂P ≤ 1 := by
  refine (lintegral_mono_ae ((hN.ae_interarrival_pos hr).mono fun ω h ↦
    walkWeight_le_one hδ c u fun k ↦ (h k).le)).trans ?_
  simp

/-- The transform does not increase with the initial capital. -/
private lemma antitone_ruinTransform (hδ : 0 ≤ δ) (hc : 0 ≤ c) :
    Antitone fun u ↦ ruinTransform P δ u c N X := fun a b hab ↦ by
  dsimp only
  rw [hN.ruinTransform_eq_toReal hr hX hm hδ hc, hN.ruinTransform_eq_toReal hr hX hm hδ hc]
  exact ENNReal.toReal_mono
    ((hN.lintegral_walkWeight_le_one hr hδ a).trans_lt ENNReal.one_lt_top).ne
    (lintegral_mono fun ω ↦ walkWeight_antitone δ c _ hab)

private lemma ruinTransform_norm_le_one (hδ : 0 ≤ δ) (hc : 0 ≤ c) (u : ℝ) :
    ‖ruinTransform P δ u c N X‖ ≤ 1 := by
  rw [hN.ruinTransform_eq_toReal hr hX hm hδ hc, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using hN.lintegral_walkWeight_le_one hr hδ u)

private lemma ruinTransform_of_neg (hδ : 0 ≤ δ) (hc : 0 ≤ c) {u : ℝ} (hu : u < 0) :
    ruinTransform P δ u c N X = 1 := by
  rw [hN.ruinTransform_eq_toReal hr hX hm hδ hc,
    lintegral_congr_ae ((hN.ae_interarrival_pos hr).mono fun ω h ↦
      walkWeight_of_neg hδ c hu fun k ↦ (h k).le)]
  simp

variable (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
  (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)

include hi hd hind

/-- **Conditioning on the first claim.** From `v ≥ 0` the surplus is `v + ct − x` after a first
claim `x` at time `t`, and ruin is discounted by `e^{−δt}`. -/
private lemma ruinTransform_firstClaim (hδ : 0 ≤ δ) (hc : 0 ≤ c) {v : ℝ} (hv : 0 ≤ v) :
    ruinTransform P δ v c N X = ∫ t in Ioi 0, rate * Real.exp (-((rate + δ) * t))
      * ∫ x, ruinTransform P δ (v + c * t - x) c N X ∂(P.map (X 0)) := by
  have hr' : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  have hT := measurable_interarrival hN
  set ν := P.map (X 0) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hr'
  set η := (expMeasure rate).prod ν with hη
  have hTX := hN.indepFun_interarrival hind
  have hlaw : HasLaw (fun ω k ↦ (interarrival N k ω, X k ω)) (Measure.infinitePi fun _ ↦ η) P := by
    refine (iIndepFun_pairs hT hm (hN.iIndepFun_interarrival hr) hi hTX).hasLaw_infinitePi
      (fun k ↦ ⟨((hT k).prodMk (hm k)).aemeasurable, ?_⟩)
      (Measurable.of_eval fun k ↦ (hT k).prodMk (hm k)).aemeasurable
    have hk : IndepFun (interarrival N k) (X k) P :=
      hTX.comp (measurable_pi_apply k) (measurable_pi_apply k)
    rw [hk.map_prod_eq_prod_map_map (hT k).aemeasurable (hm k).aemeasurable,
      hN.map_interarrival hr, (hd k).map_eq]
  set Ψ : ℝ → ℝ≥0∞ := fun v ↦ ∫⁻ z, walkWeight δ c v z ∂(Measure.infinitePi fun _ ↦ η) with hΨ
  have hWm (v : ℝ) : Measurable (walkWeight δ c v) :=
    (measurable_walkWeight δ c).comp (measurable_const.prodMk measurable_id)
  have hΨφ (v : ℝ) : ruinTransform P δ v c N X = (Ψ v).toReal := by
    rw [hN.ruinTransform_eq_toReal hr hX hm hδ hc]
    simp only [hΨ]
    rw [← hlaw.map_eq, lintegral_map' (hWm v).aemeasurable hlaw.aemeasurable]
  have hΨm : Measurable Ψ := (measurable_walkWeight δ c).lintegral_prod_right'
  have hstep : Ψ v = ∫⁻ p, ENNReal.ofReal (Real.exp (-(δ * p.1))) * Ψ (v + c * p.1 - p.2) ∂η := by
    have hF : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (-(δ * q.1.1)))
        * walkWeight δ c (v + c * q.1.1 - q.1.2) q.2 :=
      (by fun_prop : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦
        ENNReal.ofReal (Real.exp (-(δ * q.1.1)))).mul
        ((measurable_walkWeight δ c).comp (by fun_prop :
          Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ (v + c * q.1.1 - q.1.2, q.2)))
    calc Ψ v = ∫⁻ z, ENNReal.ofReal (Real.exp (-(δ * (z 0).1)))
          * walkWeight δ c (v + c * (z 0).1 - (z 0).2) (fun n ↦ z (n + 1))
            ∂(Measure.infinitePi fun _ ↦ η) := lintegral_congr fun z ↦ walkWeight_step δ c hv z
      _ = ∫⁻ q, ENNReal.ofReal (Real.exp (-(δ * q.1.1)))
          * walkWeight δ c (v + c * q.1.1 - q.1.2) q.2
            ∂(η.prod (Measure.infinitePi fun _ ↦ η)) := by
        rw [← infinitePi_map_head_tail, lintegral_map hF (by fun_prop)]
      _ = _ := by
        rw [lintegral_prod _ hF.aemeasurable]
        exact lintegral_congr fun p ↦ lintegral_const_mul
          (ENNReal.ofReal (Real.exp (-(δ * p.1)))) (hWm (v + c * p.1 - p.2))
  have hφm : Measurable fun v ↦ ruinTransform P δ v c N X :=
    (hN.antitone_ruinTransform hr hX hm hδ hc).measurable
  have hpos : ∀ᵐ p ∂η, 0 < p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_expMeasure_pos hr')
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(δ * p.1))
      * ruinTransform P δ (v + c * p.1 - p.2) c N X) η := by
    refine .of_bound (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-(δ * p.1))).mul
      (hφm.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ v + c * p.1 - p.2))).aestronglyMeasurable)
      1 (hpos.mono fun p hp ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ hp.le)))
      (hN.ruinTransform_norm_le_one hr hX hm hδ hc _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hreal : ruinTransform P δ v c N X = ∫ p, Real.exp (-(δ * p.1))
      * ruinTransform P δ (v + c * p.1 - p.2) c N X ∂η := by
    rw [hΨφ, hstep, ← integral_toReal (by fun_prop) (ae_of_all _ fun p ↦ ?_)]
    · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hΨφ]
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have := hN.lintegral_walkWeight_le_one (c := c) (X := X) hr hδ (v + c * p.1 - p.2)
      simp only [hΨ]
      rw [← hlaw.map_eq, lintegral_map' (hWm _).aemeasurable hlaw.aemeasurable]
      exact this.trans_lt ENNReal.one_lt_top
  rw [hreal, hη, integral_prod _ hint, integral_expMeasure hr'.le]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only
  rw [integral_const_mul, ← mul_assoc, mul_assoc (rate : ℝ), ← Real.exp_add]
  congr 3
  ring

/-- For i.i.d. claims `Xₖ ≥ 0` at the times of an independent Poisson process of rate `λ > 0`, a
premium rate `c > 0` and `δ ≥ 0`, the transform of the time of ruin is continuous in the initial
capital on `[0, ∞)`. -/
theorem continuousOn_ruinTransform (hδ : 0 ≤ δ) (hc : 0 < c) :
    ContinuousOn (fun u ↦ ruinTransform P δ u c N X) (Ici 0) := by
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  exact (hasDerivWithinAt_of_firstJump (ν := P.map (X 0)) (NNReal.coe_pos.2 hr) hδ hc
    (hN.antitone_ruinTransform hr hX hm hδ hc.le).measurable
    (hN.ruinTransform_norm_le_one hr hX hm hδ hc.le)
    (fun v hv ↦ hN.ruinTransform_of_neg hr hX hm hδ hc.le hv)
    (fun v hv ↦ hN.ruinTransform_firstClaim hr hX hm hi hd hind hδ hc.le hv)).1

private lemma hasDerivWithinAt_ruinTransform (hδ : 0 ≤ δ) (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (fun v ↦ ruinTransform P δ v c N X)
      (((rate + δ) * ruinTransform P δ u c N X
        - rate * (∫ y in Icc 0 u, ruinTransform P δ (u - y) c N X ∂(P.map (X 0)))
        - rate * P.real {ω | u < X 0 ω}) / c) (Ici u) u := by
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have hφm := (hN.antitone_ruinTransform (δ := δ) hr hX hm hδ hc.le).measurable
  have hφ1 := hN.ruinTransform_norm_le_one (δ := δ) hr hX hm hδ hc.le
  refine ((hasDerivWithinAt_of_firstJump (ν := P.map (X 0)) (NNReal.coe_pos.2 hr) hδ hc hφm hφ1
    (fun v hv ↦ hN.ruinTransform_of_neg hr hX hm hδ hc.le hv)
    (fun v hv ↦ hN.ruinTransform_firstClaim hr hX hm hi hd hind hδ hc.le hv)).2 u hu).congr_deriv ?_
  have hi' : Integrable (fun y ↦ ruinTransform P δ (u - y) c N X) (P.map (X 0)) :=
    .of_bound (hφm.comp (measurable_const_sub u)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ hφ1 _)
  have hIcc : (Iic u : Set ℝ) =ᵐ[P.map (X 0)] Icc 0 u := by
    have h0 : ∀ᵐ y ∂(P.map (X 0)), 0 ≤ y := by
      exact (ae_map_iff (hm 0).aemeasurable measurableSet_Ici).2 (hX 0)
    filter_upwards [h0] with y hy
    exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
  have htail : ∫ y in Ioi u, ruinTransform P δ (u - y) c N X ∂(P.map (X 0))
      = P.real {ω | u < X 0 ω} := by
    rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioi fun y (hy : u < y) ↦
      hN.ruinTransform_of_neg hr hX hm hδ hc.le (sub_neg.2 hy), setIntegral_const, smul_eq_mul,
      mul_one, map_measureReal_apply (hm 0) measurableSet_Ioi]
    rfl
  rw [← integral_add_compl measurableSet_Iic hi', compl_Iic, htail, setIntegral_congr_set hIcc]
  ring

/-- **The integro-differential equation of the transform of the time of ruin.** Let i.i.d. claims
`Xₖ ≥ 0` of law `F` arrive at the times of an independent Poisson process of rate `λ > 0` against a
premium rate `c > 0`, and let `δ ≥ 0`. At every `u ≥ 0` the function `φ(u) = E_u[e^{−δT}; T < ∞]`
has a right derivative `φ'(u)`, and
`c φ'(u) − (λ + δ) φ(u) + λ ∫_{[0,u]} φ(u − y) F(dy) + λ P(X₀ > u) = 0`. No moment of the claims is
assumed. -/
theorem ruinTransform_equation (hδ : 0 ≤ δ) (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    DifferentiableWithinAt ℝ (fun v ↦ ruinTransform P δ v c N X) (Ici u) u ∧
      c * derivWithin (fun v ↦ ruinTransform P δ v c N X) (Ici u) u
        - (rate + δ) * ruinTransform P δ u c N X
        + rate * (∫ y in Icc 0 u, ruinTransform P δ (u - y) c N X ∂(P.map (X 0)))
        + rate * P.real {ω | u < X 0 ω} = 0 := by
  have h := hN.hasDerivWithinAt_ruinTransform hr hX hm hi hd hind hδ hc hu
  refine ⟨h.differentiableWithinAt, ?_⟩
  rw [h.derivWithin (uniqueDiffOn_Ici u u self_mem_Ici)]
  field_simp
  ring

/-! ### The mean -/

variable (hX2 : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hmu : 0 < ∫ ω, X 0 ω ∂P)
  (hnet : rate * ∫ ω, X 0 ω ∂P < c)

include hX2 hmu hnet

/-- **The integral of the ruin probability.** Let i.i.d. claims `Xₖ ≥ 0` of mean `μ > 0` and finite
second moment arrive at the times of an independent Poisson process of rate `λ > 0` against a
premium rate `c > λμ`. The ruin probability `ψ` is integrable over the initial capital and
`∫₀^∞ ψ(u) du = λ E[X₀²] / (2(c − λμ))`. -/
theorem integral_ruin :
    IntegrableOn (fun u ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}) (Ioi 0) ∧
      ∫ u in Ioi 0, P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
        = rate * (∫ ω, X 0 ω ^ 2 ∂P) / (2 * (c - rate * ∫ ω, X 0 ω ∂P)) := by
  have hr' : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  have hc : 0 < c := (mul_pos hr' hmu).trans hnet
  have hXi : Integrable (X 0) P := .of_integral_ne_zero hmu.ne'
  have hren := fun {s : ℝ} (hs : 0 ≤ s) ↦ hN.ruin_renewal hr hX hm hi hd hind hXi hmu hnet hs
  have hanti := antitone_measureReal_ruin (P := P) c N X
  set ψ : ℝ → ℝ := fun u ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} with hψ
  have hψ0 (v : ℝ) : 0 ≤ ψ v := measureReal_nonneg
  have hψ1 (v : ℝ) : ψ v ≤ 1 := measureReal_le_one
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  set ν := P.map (X 0) with hν
  set μ := ∫ ω, X 0 ω ∂P with hμ
  have hmean : ∫ y, y ∂ν = μ := integral_map (hm 0).aemeasurable (by fun_prop)
  have hsq : ∫ y, y ^ 2 ∂ν = ∫ ω, X 0 ω ^ 2 ∂P := integral_map (hm 0).aemeasurable (by fun_prop)
  have hνid : 0 ≤ᵐ[ν] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
  have hνi : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id (hm 0).aemeasurable).2 hXi
  have hνsq : Integrable (fun y ↦ y ^ 2) ν :=
    (integrable_map_measure (by fun_prop) (hm 0).aemeasurable).2 hX2
  have hB := isProbabilityMeasure_equilibriumLaw hνid hνi (hmean ▸ hmu)
  obtain ⟨hBi, hBmean⟩ := integral_id_equilibriumLaw hνid hνsq (hmean ▸ hmu)
  set B := equilibriumLaw ν with hBdef
  have hB0 : B (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self (equilibriumLaw_Iic_zero ν)
  have hBid : 0 ≤ᵐ[B] id := by
    rw [EventuallyLE, ae_iff]; simpa only [Pi.zero_apply, id, not_le, Iio_def] using hB0
  have hGi := integrableOn_measureReal_Ioi hBid hBi
  have hGint := setIntegral_Ioi_measureReal_Ioi hBid hBi
  have hG (y : ℝ) : P.real {ω | y < X 0 ω} = ν.real (Ioi y) := by
    rw [hν, map_measureReal_apply (hm 0) measurableSet_Ioi]; rfl
  set W : ℝ → ℝ := (Ici 0).indicator ψ with hW
  have hWm : Measurable W := hanti.measurable.indicator measurableSet_Ici
  have hWψ {s : ℝ} (hs : 0 ≤ s) : W s = ψ s := indicator_of_mem hs _
  have hW1 (s : ℝ) : |W s| ≤ 1 := by
    rw [hW]
    by_cases h : s ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem h, abs_of_nonneg (hψ0 s)]; exact hψ1 s
    · rw [indicator_of_notMem h]; simp
  -- the renewal equation with the equilibrium law `B`
  have hWren {s : ℝ} (hs : 0 ≤ s) :
      c * W s = rate * μ * (∫ y, W (s - y) ∂B + B.real (Ioi s)) := by
    have h1 : ∫ y, W (s - y) ∂B = (∫ y in (0)..s, ψ (s - y) * ν.real (Ioi y)) / μ := by
      rw [hW, ← setIntegral_Icc_comp_const_sub hB0, hBdef,
        setIntegral_Icc_equilibriumLaw (hmean ▸ hmu.le) _ hs, hmean]
    have h2 : B.real (Ioi s) = (∫ y in Ioi s, ν.real (Ioi y)) / μ := by
      have h3 : B.real (Icc 0 s) = (∫ y in (0)..s, ν.real (Ioi y)) / μ := by
        have := setIntegral_Icc_equilibriumLaw (ν := ν) (hmean ▸ hmu.le) (fun _ ↦ (1 : ℝ)) hs
        simpa only [setIntegral_const, smul_eq_mul, mul_one, one_mul, hmean] using this
      have h4 : B.real (Iic s) = B.real (Icc 0 s) := by
        refine measureReal_congr ?_
        filter_upwards [hBid] with y hy
        exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
      have h5 := integrableOn_measureReal_Ioi hνid hνi
      have h6 := intervalIntegral.integral_interval_add_Ioi h5
        (h5.mono_set (Ioi_subset_Ioi hs))
      rw [setIntegral_Ioi_measureReal_Ioi hνid hνi, hmean] at h6
      rw [← compl_Iic (a := s), probReal_compl_eq_one_sub measurableSet_Iic, h4, h3, compl_Iic,
        ← h6]
      have : (∫ y in (0)..s, ν.real (Ioi y)) + ∫ y in Ioi s, ν.real (Ioi y) ≠ 0 :=
        h6 ▸ hmu.ne'
      field_simp
      ring
    have h := hren hs
    simp only [hG] at h
    rw [hWψ hs, h1, h2]
    refine h.trans ?_
    field_simp
    rfl
  -- integrated over `[0, v]`
  have hWint (v : ℝ) : IntervalIntegrable W volume 0 v :=
    intervalIntegrable_const.mono_fun' (g := fun _ ↦ (1 : ℝ)) hWm.aestronglyMeasurable
      (ae_of_all _ hW1)
  have hGv (v : ℝ) (hv : 0 ≤ v) : IntervalIntegrable (fun y ↦ B.real (Ioi y)) volume 0 v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).2 (hGi.mono_set Ioc_subset_Ioi_self)
  have hWv {v : ℝ} (hv : 0 ≤ v) : (c - rate * μ) * ∫ s in (0)..v, W s
      = rate * μ * ∫ y in (0)..v, (1 - W (v - y)) * B.real (Ioi y) := by
    have h1 := integral_sub_integral_comp_sub hB0 hWm
      (fun s hs ↦ indicator_of_notMem (notMem_Ici.2 hs) _) (fun _ ↦ ⟨1, fun s _ ↦ hW1 s⟩) hv
    have h2 : ∫ s in (0)..v, rate * μ * (W s - ∫ y, W (s - y) ∂B)
        = ∫ s in (0)..v, (rate * μ * B.real (Ioi s) - (c - rate * μ) * W s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hv] at hs
      linear_combination hWren hs.1
    have h3 : IntervalIntegrable (fun y ↦ W (v - y) * B.real (Ioi y)) volume 0 v :=
      (hGv v hv).mono_fun' ((hWm.comp (measurable_const_sub v)).mul
        (measurable_measureReal_Ioi B)).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg (measureReal_nonneg (s := Ioi y))]
          exact mul_le_of_le_one_left measureReal_nonneg (hW1 _))
    rw [intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_sub
      ((hGv v hv).const_mul _) ((hWint v).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h2
    simp only [sub_mul, one_mul]
    rw [intervalIntegral.integral_sub (hGv v hv) h3]
    linear_combination h2
  have hgap : 0 < c - rate * μ := sub_pos.2 hnet
  have hρ : 0 < rate * μ := mul_pos hr' hmu
  -- the integrals over `[0, v]` are bounded, so `ψ` is integrable and tends to `0`
  set C := rate * μ * (∫ y, y ∂B) / (c - rate * μ) with hC
  have hbound {v : ℝ} (hv : 0 ≤ v) : ∫ s in (0)..v, W s ≤ C := by
    rw [hC, le_div_iff₀ hgap, mul_comm, hWv hv, ← hGint]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    rw [intervalIntegral.integral_of_le hv]
    refine (integral_mono_of_nonneg (g := fun y ↦ B.real (Ioi y)) (ae_of_all _ fun y ↦ ?_)
      (hGi.mono_set Ioc_subset_Ioi_self) (ae_of_all _ fun y ↦ ?_)).trans
      (setIntegral_mono_set hGi (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (ae_of_all _ Ioc_subset_Ioi_self))
    · exact mul_nonneg (sub_nonneg.2 ((le_abs_self _).trans (hW1 _))) measureReal_nonneg
    · refine mul_le_of_le_one_left measureReal_nonneg (sub_le_self _ ?_)
      exact indicator_nonneg (fun _ _ ↦ hψ0 _) _
  have hWi : IntegrableOn W (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := id) C 0
      (fun v ↦ (hWint v).1) tendsto_id ((eventually_ge_atTop 0).mono fun v hv ↦ ?_)
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans_le (hbound hv)
    exact Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hψ0 _) _)
  have hψW : EqOn W ψ (Ioi 0) := fun s hs ↦ hWψ (le_of_lt hs)
  have hψi := (integrableOn_congr_fun hψW measurableSet_Ioi).1 hWi
  have hW0 : Tendsto W atTop (𝓝 0) :=
    (tendsto_zero_of_antitone_of_integrableOn hanti hψ0 hψi).congr'
      ((eventually_ge_atTop 0).mono fun _ hv ↦ (hWψ hv).symm)
  refine ⟨hψi, ?_⟩
  have hl := (intervalIntegral_tendsto_integral_Ioi 0 hWi tendsto_id).const_mul (c - rate * μ)
  have hR := (tendsto_integral_comp_sub_mul (hWm.const_sub 1) (fun v ↦ ?_)
    (by simpa using hW0.const_sub 1) hGi).const_mul (rate * μ)
  · have h := tendsto_nhds_unique (hl.congr' ((eventually_ge_atTop 0).mono fun v hv ↦ hWv hv)) hR
    rw [hGint, hBmean, hmean, hsq, setIntegral_congr_fun measurableSet_Ioi hψW] at h
    rw [eq_div_iff (by positivity)]
    field_simp at h
    linear_combination h
  · have h0 : 0 ≤ W v := indicator_nonneg (fun _ _ ↦ hψ0 _) _
    rw [Real.norm_of_nonneg (sub_nonneg.2 ((le_abs_self _).trans (hW1 v)))]
    linarith

omit [IsProbabilityMeasure P] hi hd hind hX2 hmu hnet in
/-- On the event of ruin the time of ruin is a random variable up to a null set. -/
private lemma aemeasurable_ruinTime (hc : 0 ≤ c) (u : ℝ) :
    AEMeasurable (fun ω ↦ (cramerLundbergRuinTime u c N X ω).toReal)
      (P.restrict {ω | cramerLundbergRuinTime u c N X ω < ∞}) := by
  refine ⟨fun ω ↦ -Real.log (walkWeight 1 c u fun k ↦ (interarrival N k ω, X k ω)).toReal,
    (hN.measurable_walk hm u).ennreal_toReal.log.neg, ?_⟩
  refine (ae_restrict_iff'₀ (hN.nullMeasurableSet_ruinTime_lt_top hr hX hm hc u)).2 ?_
  filter_upwards [hN.walkWeight_ae_eq (δ := 1) hr hX zero_le_one hc u] with ω h hω
  rw [h, indicator_of_mem hω, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  ring

/-- Without initial reserve, `c φ(0) = λμ − δ ∫₀^∞ φ(u) du`. -/
private lemma premium_mul_ruinTransform_zero (hδ : 0 ≤ δ) :
    c * ruinTransform P δ 0 c N X
      = rate * (∫ ω, X 0 ω ∂P) - δ * ∫ u in Ioi 0, ruinTransform P δ u c N X := by
  have hr' : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  have hc : 0 < c := (mul_pos hr' hmu).trans hnet
  have hXi : Integrable (X 0) P := .of_integral_ne_zero hmu.ne'
  obtain ⟨hψi, -⟩ := hN.integral_ruin hr hX hm hi hd hind hX2 hmu hnet
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have hνid : 0 ≤ᵐ[P.map (X 0)] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
  have hνi : Integrable id (P.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hm 0).aemeasurable).2 hXi
  have hanti := hN.antitone_ruinTransform (δ := δ) hr hX hm hδ hc.le
  have hφ1 := hN.ruinTransform_norm_le_one (δ := δ) hr hX hm hδ hc.le
  have hφ0 (u : ℝ) : 0 ≤ ruinTransform P δ u c N X := (ruinTransform_mem_Icc hδ u c N X).1
  have hφi : IntegrableOn (fun u ↦ ruinTransform P δ u c N X) (Ioi 0) :=
    hψi.mono' hanti.measurable.aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (hφ0 u)]; exact (ruinTransform_mem_Icc hδ u c N X).2)
  have hlim := tendsto_zero_of_antitone_of_integrableOn hanti hφ0 hφi
  have h1 := (hlim.sub_const (ruinTransform P δ 0 c N X)).const_mul c
  have h2 := ((intervalIntegral_tendsto_integral_Ioi 0 hφi tendsto_id).const_mul δ).sub
    ((tendsto_integral_comp_sub_mul (hanti.measurable.const_sub 1) (fun v ↦ by
        have := (le_abs_self _).trans (hφ1 v)
        rw [Real.norm_of_nonneg (sub_nonneg.2 this)]
        linarith [hφ0 v])
      (by simpa using hlim.const_sub 1)
      (integrableOn_measureReal_Ioi hνid hνi)).const_mul (rate : ℝ))
  have h := tendsto_nhds_unique h1 (h2.congr' ((eventually_ge_atTop 0).mono fun v hv ↦
    (mul_sub_eq_of_firstJump hr' hδ hc hνid hanti.measurable hφ1
      (fun v hv ↦ hN.ruinTransform_of_neg hr hX hm hδ hc.le hv)
      (fun v hv ↦ hN.ruinTransform_firstClaim hr hX hm hi hd hind hδ hc.le hv) hv).symm))
  rw [setIntegral_Ioi_measureReal_Ioi hνid hνi,
    integral_map (hm 0).aemeasurable (by fun_prop)] at h
  linarith

/-- **The mean time of ruin without initial reserve.** Let i.i.d. claims `Xₖ ≥ 0` of mean `μ > 0`
and finite second moment arrive at the times of an independent Poisson process of rate `λ > 0`
against a premium rate `c > λμ`, and let `T` be the time of ruin from the initial capital `0`. Then
`T` is integrable on the event `T < ∞` of ruin, and `c E₀[T; T < ∞] = ∫₀^∞ ψ(u) du`, where `ψ` is
the ruin probability. With `integral_ruin` the common value is `λ E[X₀²] / (2(c − λμ))`. -/
theorem premium_mul_integral_ruinTime :
    IntegrableOn (fun ω ↦ (cramerLundbergRuinTime 0 c N X ω).toReal)
        {ω | cramerLundbergRuinTime 0 c N X ω < ∞} P ∧
      c * ∫ ω in {ω | cramerLundbergRuinTime 0 c N X ω < ∞},
          (cramerLundbergRuinTime 0 c N X ω).toReal ∂P
        = ∫ u in Ioi 0, P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} := by
  have hr' : (0 : ℝ) < rate := NNReal.coe_pos.2 hr
  have hc : 0 < c := (mul_pos hr' hmu).trans hnet
  obtain ⟨hψi, -⟩ := hN.integral_ruin hr hX hm hi hd hind hX2 hmu hnet
  have hJ := fun {d : ℝ} (hd' : 0 ≤ d) ↦
    hN.premium_mul_ruinTransform_zero hr hX hm hi hd hind hX2 hmu hnet hd'
  set S : ℝ → Set Ω := fun u ↦ {ω | cramerLundbergRuinTime u c N X ω < ∞} with hS
  set τ : Ω → ℝ := fun ω ↦ (cramerLundbergRuinTime 0 c N X ω).toReal with hτ
  have hτ0 (ω : Ω) : 0 ≤ τ ω := ENNReal.toReal_nonneg
  have hτm : AEMeasurable τ (P.restrict (S 0)) := hN.aemeasurable_ruinTime hr hX hm hc.le 0
  set ψ : ℝ → ℝ := fun u ↦ P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} with hψ
  -- discount rates that decrease to `0`
  set d : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hddef
  have hd0 (n : ℕ) : 0 < d n := Nat.one_div_pos_of_nat
  have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set f : ℕ → Ω → ℝ := fun n ω ↦ (1 - Real.exp (-(d n * τ ω))) / d n with hf
  have hf0 (n : ℕ) (ω : Ω) : 0 ≤ f n ω := div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
    (neg_nonpos.2 (mul_nonneg (hd0 n).le (hτ0 ω))))) (hd0 n).le
  have hfτ (n : ℕ) (ω : Ω) : f n ω ≤ τ ω := by
    rw [hf, div_le_iff₀ (hd0 n)]
    linarith [Real.one_sub_le_exp_neg (d n * τ ω)]
  have hfm (n : ℕ) : AEMeasurable (f n) (P.restrict (S 0)) :=
    (((hτm.const_mul (d n)).neg.exp).const_sub 1).div_const _
  have hflim (ω : Ω) : Tendsto (fun n ↦ f n ω) atTop (𝓝 (τ ω)) := by
    have h : HasDerivAt (fun x ↦ 1 - Real.exp (-(x * τ ω))) (τ ω) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (τ ω)).neg).exp).const_sub 1
    refine (h.tendsto_slope_zero_right.comp (tendsto_nhdsWithin_iff.2
      ⟨hdlim, Eventually.of_forall hd0⟩)).congr fun n ↦ ?_
    simp [hf, div_eq_inv_mul]
  -- the mean of `(1 − e^{−δT})/δ` is `c⁻¹ ∫ φ`
  have hfint (n : ℕ) : Integrable (f n) (P.restrict (S 0)) := by
    refine .of_bound (hfm n).aestronglyMeasurable (1 / d n) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 n ω)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (hd0 n).le
  have hfJ (n : ℕ) : c * ∫ ω in S 0, f n ω ∂P = ∫ u in Ioi 0, ruinTransform P (d n) u c N X := by
    have he : Integrable (fun ω ↦ Real.exp (-(d n * τ ω))) (P.restrict (S 0)) := by
      refine .of_bound ((hτm.const_mul (d n)).neg.exp).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hd0 n).le (hτ0 ω)))
    have h1 : ∫ ω in S 0, f n ω ∂P
        = (ruinTransform P 0 0 c N X - ruinTransform P (d n) 0 c N X) / d n := by
      rw [hf, integral_div, integral_sub (integrable_const _) he]
      simp [ruinTransform, hS, hτ]
    have h2 := hJ le_rfl
    have h3 := hJ (hd0 n).le
    rw [h1, mul_div_assoc', div_eq_iff (hd0 n).ne']
    linarith
  have hJlim : Tendsto (fun n ↦ ∫ u in Ioi 0, ruinTransform P (d n) u c N X) atTop
      (𝓝 (∫ u in Ioi 0, ψ u)) := by
    refine tendsto_integral_of_dominated_convergence ψ (fun n ↦
      (hN.antitone_ruinTransform hr hX hm (hd0 n).le hc.le).measurable.aestronglyMeasurable)
      hψi (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · have h := ruinTransform_mem_Icc (P := P) (hd0 n).le u c N X
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    · rw [hψ]
      dsimp only
      rw [← ruinTransform_zero]
      have hTm := hN.aemeasurable_ruinTime hr hX hm hc.le u
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ ((hTm.const_mul (d n)).neg.exp).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2
          (mul_nonneg (hd0 n).le ENNReal.toReal_nonneg))
      · exact (Real.continuous_exp.tendsto _).comp (hdlim.mul_const _).neg
  -- Fatou's lemma bounds the mean of `T`
  have hτi : Integrable τ (P.restrict (S 0)) := by
    refine ⟨hτm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hτ0)]
    have hbound (n : ℕ) : ∫⁻ ω in S 0, ENNReal.ofReal (f n ω) ∂P
        ≤ ENNReal.ofReal ((∫ u in Ioi 0, ψ u) / c) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hfint n) (ae_of_all _ (hf0 n))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hc, mul_comm, hfJ n]
      exact integral_mono_of_nonneg
        (ae_of_all _ fun u ↦ (ruinTransform_mem_Icc (hd0 n).le u c N X).1) hψi
        (ae_of_all _ fun u ↦ (ruinTransform_mem_Icc (hd0 n).le u c N X).2)
    calc ∫⁻ ω in S 0, ENNReal.ofReal (τ ω) ∂P
        = ∫⁻ ω in S 0, liminf (fun n ↦ ENNReal.ofReal (f n ω)) atTop ∂P :=
          lintegral_congr fun ω ↦ (ENNReal.tendsto_ofReal (hflim ω)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω in S 0, ENNReal.ofReal (f n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hfm n).ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal ((∫ u in Ioi 0, ψ u) / c)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ < ∞ := by rw [liminf_const]; exact ENNReal.ofReal_lt_top
  refine ⟨hτi, tendsto_nhds_unique ?_ (hJlim.congr fun n ↦ (hfJ n).symm)⟩
  refine (tendsto_integral_of_dominated_convergence τ (fun n ↦ (hfm n).aestronglyMeasurable) hτi
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ hflim)).const_mul c
  rw [Real.norm_of_nonneg (hf0 n ω)]
  exact hfτ n ω

end IsPoissonProcess

end MathFinLib
