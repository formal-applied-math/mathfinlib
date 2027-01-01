/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Utility.ConstrainedExponentialUtility
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Portfolio constraints through auxiliary markets

**The theorem of Cvitanić and Karatzas.** An investor in a Brownian market with the rate `r`,
stock drifts `b` and volatility `S` holds the fractions `π` of wealth in the stocks, and the
fractions are constrained to a closed convex set `K` containing `0`. For a process
`v` with a finite value of the constraint premium

`δ(v) = sup_{π ∈ K} (−⟪π, v⟫)`,

the *auxiliary market* has the rate `r + δ(v)` and the drifts `b + v + δ(v) • 1`. This module
carries the wealth-level core of the construction: the wealth of the same fractions there is the
wealth of the constrained problem multiplied by the exponential of `∫ (δ(v) + ⟪π, v⟫) ds`, which
is at least `1` for fractions in `K`, so the auxiliary wealth dominates; a fraction that
maximises expected logarithmic wealth in the auxiliary market and satisfies
`δ(v) + ⟪π, v⟫ = 0` therefore maximises it in the constrained problem. The rate of the fractions
is explicit: the market rate plus the excess return less half the squared exposure to the noise
(`fractionRate`), which is what makes the wealth comparison pointwise.

Not carried here: the logarithmic dual itself — a predictable `v` that minimises
`2 δ(v) + ⟪(SSᵀ)⁻¹ (b − r + v), b − r + v⟫` pointwise yields the certificate
`δ(v) + ⟪(SSᵀ)⁻¹ (b − r + v), v⟫ = 0` along the ray `{λ v}` and
`(SSᵀ)⁻¹ (b − r + v) ∈ K` by separation. The premium lemmas below (`supportGap_const_smul`,
`supportGap_const_smul_add_le`) are the two perturbation facts those arguments consume.

**The premium.** `supportGap` is `δ` as a function into `ℝ≥0∞`; it is the support function of
`−K`. Its homogeneity `δ(λ v) = λ δ(v)` for `λ ≥ 0` and subadditivity `δ(v + t w) ≤ δ(v) + t δ(w)`
for `t ≥ 0` carry the two perturbation arguments of the logarithmic case.

## Main definitions

* `ConstrainedAuxiliaryMarket.supportGap`: the constraint premium `δ(v) = sup_{π ∈ K} (−⟪π, v⟫)`.
* `ConstrainedAuxiliaryMarket.fractionRate`: the return rate of fractions of wealth: the rate
  plus the excess return less half the squared exposure to the noise.
* `ConstrainedAuxiliaryMarket.fractionWealth`: the wealth of fractions of wealth in a market
  with a rate, drifts and a volatility matrix.
* `ConstrainedAuxiliaryMarket.IsFractionProcess`: a predictable fraction process whose fractions
  are square integrable in time along every path.

## Main results

* `ConstrainedAuxiliaryMarket.pathwiseSquareIntegrable_exposure`: the noise channel processes of
  a fraction process in an elliptic market are square integrable along the paths.
* `ConstrainedAuxiliaryMarket.fractionRate_auxiliary_eq`: the auxiliary market's rate of the
  same fractions exceeds the constrained one by the slack `δ + ⟪π, v⟫`, which is nonnegative
  for fractions in `K`.
* `ConstrainedAuxiliaryMarket.fractionWealth_auxiliary_eq`: the auxiliary wealth equals the
  constrained wealth times the exponential of the integrated slack.
* `ConstrainedAuxiliaryMarket.fractionWealth_congr_of_slack_eq_zero`: on the certificate the two
  wealths agree.
* `ConstrainedAuxiliaryMarket.fractionWealth_le_auxiliary_of_admissible`: the constrained wealth
  is dominated by the auxiliary wealth.
* `ConstrainedAuxiliaryMarket.integral_log_constrained_le_of_auxiliary_optimal`: optimality
  transfers from the auxiliary market to the constrained problem.

## References

* [J. Cvitanić, I. Karatzas, *Convex duality in constrained portfolio
  optimization*][CvitanicKaratzas1992], Proposition 8.3
* [M. Kohlmann, *A review of multi-dimensional utility maximisation in semimartingale
  models*][Kohlmann2017]

## Tags

portfolio constraint, auxiliary market, convex duality, logarithmic utility, Merton,
MSC 91G10, MSC 60G40
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal RealInnerProductSpace

namespace MathFinLib.ConstrainedAuxiliaryMarket

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype ι] [Fintype J]

/-- **The constraint premium** of a set `K` of fractions of wealth: the support function of `−K`,

`δ(v) = sup_{π ∈ K} (−⟪π, v⟫)`,

as a value in `ℝ≥0∞`. For `v` with a finite value it is the smallest nonnegative extra rate for
which the auxiliary market with rate `r + δ(v)` and drifts `b + v + δ(v) • 1` carries the wealth
of every fraction in `K` at least as far as the constrained market
(`fractionWealth_auxiliary_ge`). -/
noncomputable def supportGap (K : Set (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ⨆ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫))

section SupportGap

variable {K : Set (EuclideanSpace ℝ ι)} {v w : EuclideanSpace ℝ ι} {π : EuclideanSpace ℝ ι}
  {c : ℝ≥0∞}

private theorem ofReal_le_supportGap (hπ : π ∈ K) :
    ENNReal.ofReal (-(⟪π, v⟫)) ≤ supportGap K v :=
  le_iSup₂_of_le π hπ le_rfl

private theorem supportGap_le (hc : ∀ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫)) ≤ c) :
    supportGap K v ≤ c :=
  iSup₂_le hc

/-- The premium is positively homogeneous: `δ(λ v) = λ δ(v)` for `λ ≥ 0`. -/
theorem supportGap_const_smul (a : ℝ) (ha : 0 ≤ a) :
    supportGap K (a • v) = ENNReal.ofReal a * supportGap K v := by
  have hsmul : ∀ p : EuclideanSpace ℝ ι,
      ENNReal.ofReal (-⟪p, a • v⟫) = ENNReal.ofReal a * ENNReal.ofReal (-⟪p, v⟫) := fun p ↦ by
    rw [real_inner_smul_right, ← mul_neg, ENNReal.ofReal_mul ha]
  have hmul : (⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)))
      = ENNReal.ofReal a * ⨆ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫)) := by
    by_cases hK : K = ∅
    · subst hK
      have hR : (ENNReal.ofReal a
          * ⨆ π ∈ (∅ : Set (EuclideanSpace ℝ ι)), ENNReal.ofReal (-(⟪π, v⟫))) = 0 := by
        have h0 : (⨆ π ∈ (∅ : Set (EuclideanSpace ℝ ι)), ENNReal.ofReal (-(⟪π, v⟫))) ≤ 0 :=
          iSup₂_le fun π hπ ↦ absurd hπ (notMem_empty π)
        rw [le_antisymm h0 bot_le, mul_zero]
      rw [hR]
      exact le_antisymm (iSup₂_le fun π hπ ↦ absurd hπ (notMem_empty π)) bot_le
    by_cases ha0 : ENNReal.ofReal a = 0
    · rw [ha0]
      refine le_antisymm (iSup₂_le fun π _ ↦ ?_) ?_
      · rw [zero_mul]
        exact bot_le
      · rw [zero_mul]
        exact bot_le
    rcases eq_top_or_lt_top (ENNReal.ofReal a) with hat | hat
    · rw [hat]
      by_cases hs : ⨆ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫)) = 0
      · rw [hs, mul_zero]
        exact le_antisymm (iSup₂_le fun π hπ ↦ by
          have hg : ENNReal.ofReal (-(⟪π, v⟫)) = 0 :=
            le_antisymm ((le_iSup₂_of_le π hπ le_rfl).trans hs.le) bot_le
          rw [hg, mul_zero]) bot_le
      · obtain ⟨π₀, hπ₀, hg₀⟩ : ∃ π₀ ∈ K, ENNReal.ofReal (-(⟪π₀, v⟫)) ≠ 0 := by
          by_contra hc
          refine hs (le_antisymm (iSup₂_le fun π hπ ↦ ?_) bot_le)
          have hg0 : ENNReal.ofReal (-(⟪π, v⟫)) = 0 := by
            by_contra hg'
            exact hc ⟨π, hπ, hg'⟩
          exact hg0.le
        rw [ENNReal.top_mul hs]
        refine le_antisymm le_top ?_
        have h1 : ((⊤ : ℝ≥0∞) * ENNReal.ofReal (-(⟪π₀, v⟫)))
            ≤ ⨆ π ∈ K, (⊤ : ℝ≥0∞) * ENNReal.ofReal (-(⟪π, v⟫)) :=
          le_iSup₂_of_le π₀ hπ₀ le_rfl
        rw [ENNReal.top_mul hg₀] at h1
        exact h1
    · have hbound1 : ∀ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫)) ≤ ⨆ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫)) :=
        fun π hπ ↦ le_iSup₂_of_le π hπ le_rfl
      have hbound2 : ∀ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫))
          ≤ ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)) :=
        fun π hπ ↦ le_iSup₂_of_le π hπ le_rfl
      refine le_antisymm (iSup₂_le fun π hπ ↦ mul_le_mul_right (hbound1 π hπ) (ENNReal.ofReal a)) ?_
      have hbound : ∀ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫))
          ≤ (ENNReal.ofReal a)⁻¹ * ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)) :=
        fun π hπ ↦
        calc ENNReal.ofReal (-(⟪π, v⟫))
            = 1 * ENNReal.ofReal (-(⟪π, v⟫)) := (one_mul _).symm
          _ = ((ENNReal.ofReal a)⁻¹ * ENNReal.ofReal a) * ENNReal.ofReal (-(⟪π, v⟫)) := by
              rw [← ENNReal.mul_inv_cancel ha0 hat.ne,
                mul_comm (ENNReal.ofReal a)⁻¹ (ENNReal.ofReal a)]
          _ = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫))) :=
            mul_assoc _ _ _
          _ ≤ (ENNReal.ofReal a)⁻¹ * ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)) :=
            mul_le_mul_right (hbound2 π hπ) _
      have hs_le : ⨆ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫))
          ≤ (ENNReal.ofReal a)⁻¹ * ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)) :=
        iSup₂_le hbound
      calc ENNReal.ofReal a * ⨆ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫))
          ≤ ENNReal.ofReal a
              * ((ENNReal.ofReal a)⁻¹ * ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫))) :=
            mul_le_mul_right hs_le (ENNReal.ofReal a)
        _ = (ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹)
              * ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)) := (mul_assoc _ _ _).symm
        _ = ⨆ π ∈ K, ENNReal.ofReal a * ENNReal.ofReal (-(⟪π, v⟫)) := by
              rw [ENNReal.mul_inv_cancel ha0 hat.ne, one_mul]
  simp only [supportGap]
  refine le_antisymm (iSup₂_le fun π hπ ↦ ?_) ?_
  · rw [hsmul π]
    exact mul_le_mul_right (ofReal_le_supportGap hπ) _
  · refine Eq.trans_le hmul.symm (iSup₂_le fun p hp ↦ ?_)
    have hb : ENNReal.ofReal (-(⟪p, a • v⟫)) ≤ ⨆ π ∈ K, ENNReal.ofReal (-⟪π, a • v⟫) :=
      le_iSup₂_of_le p hp le_rfl
    exact (hsmul p).symm.le.trans hb

/-- The premium is subadditive along nonnegative scalings: `δ(v + t w) ≤ δ(v) + t δ(w)` for
`t ≥ 0`. -/
theorem supportGap_const_smul_add_le (t : ℝ) (ht : 0 ≤ t) :
    supportGap K (v + t • w) ≤ supportGap K v + ENNReal.ofReal t * supportGap K w := by
  simp only [supportGap]
  refine iSup₂_le fun π hπ ↦ ?_
  have hsplit : -(⟪π, v + t • w⟫) = -(⟪π, v⟫) + -(t * ⟪π, w⟫) := by
    rw [inner_add_right, real_inner_smul_right]; ring
  calc ENNReal.ofReal (-(⟪π, v + t • w⟫))
      = ENNReal.ofReal (-(⟪π, v⟫) + -(t * ⟪π, w⟫)) := by rw [hsplit]
    _ ≤ ENNReal.ofReal (-(⟪π, v⟫)) + ENNReal.ofReal (-(t * ⟪π, w⟫)) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (-(⟪π, v⟫)) + ENNReal.ofReal t * ENNReal.ofReal (-(⟪π, w⟫)) := by
        rw [← mul_neg, ENNReal.ofReal_mul ht]
    _ ≤ supportGap K v + ENNReal.ofReal t * supportGap K w :=
        add_le_add (ofReal_le_supportGap hπ) (mul_le_mul_right (ofReal_le_supportGap hπ) _)

private theorem ofReal_inner_le (hδ : supportGap K v ≠ ∞) (hπ : π ∈ K) :
    -⟪π, v⟫ ≤ (supportGap K v).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hδ).1 (ofReal_le_supportGap hπ)

private theorem supportGap_zero (h0 : (0 : EuclideanSpace ℝ ι) ∈ K) : supportGap K 0 = 0 := by
  refine le_antisymm (iSup₂_le fun π _ ↦ ?_) ?_
  · rw [inner_zero_right, neg_zero, ENNReal.ofReal_zero]
  · have := ofReal_le_supportGap (K := K) (v := 0) h0
    rw [inner_zero_left, neg_zero, ENNReal.ofReal_zero] at this
    exact this

/-- The premium, as a function of `v`, is Borel measurable: the supremum over `K` equals the
supremum over a countable dense sequence in `K`. It stays private until a consumer publishes
it. -/
private theorem measurable_supportGap : Measurable (supportGap K) := by
  by_cases hK : K = ∅
  · subst hK
    have hc : ∀ v, supportGap (∅ : Set (EuclideanSpace ℝ ι)) v = ⊥ := fun v ↦
      le_antisymm (iSup₂_le fun π hπ ↦ absurd hπ (notMem_empty π)) bot_le
    rw [funext hc]
    exact measurable_const
  obtain ⟨π₀, h₀⟩ := Set.nonempty_iff_ne_empty.mpr hK
  have hKne : Nonempty K := ⟨⟨π₀, h₀⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  set e : ℕ → EuclideanSpace ℝ ι := fun n ↦ ((d n : K) : EuclideanSpace ℝ ι) with he_def
  have he : ∀ n : ℕ, e n ∈ K := fun n ↦ (d n).2
  have hdense : ∀ (x : EuclideanSpace ℝ ι) (hx : x ∈ K) (ε : ℝ), 0 < ε →
      ∃ n : ℕ, ‖e n - x‖ < ε := by
    intro x hx ε hε
    obtain ⟨y, hyball, hyrange⟩ := Metric.dense_iff.1 hd ⟨x, hx⟩ ε hε
    obtain ⟨n, rfl⟩ := hyrange
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hyball
    refine ⟨n, ?_⟩
    simpa [he_def] using hyball
  have hterm : ∀ n : ℕ,
      Measurable fun v : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (-⟪e n, v⟫) := by
    intro n
    have h1 : Measurable fun v : EuclideanSpace ℝ ι ↦ -⟪e n, v⟫ :=
      ((continuous_const.inner continuous_id).neg).measurable
    exact (ENNReal.continuous_ofReal).measurable.comp h1
  have heq : supportGap K = fun v : EuclideanSpace ℝ ι ↦ ⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫) := by
    funext v
    refine le_antisymm (iSup₂_le fun π hπ ↦ ?_)
      (iSup_le fun (n : ℕ) ↦ ofReal_le_supportGap (π := e n) (he n))
    have hstep : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (-⟪π, v⟫)
          ≤ (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)) + ENNReal.ofReal (t * ‖v‖) := by
      intro t ht
      obtain ⟨n, hn⟩ := hdense π hπ t ht
      have hsplit : -⟪π, v⟫ = -⟪e n, v⟫ + (⟪e n, v⟫ - ⟪π, v⟫) := by ring
      have hbound : ⟪e n, v⟫ - ⟪π, v⟫ ≤ t * ‖v‖ := by
        have h1 : ⟪e n, v⟫ - ⟪π, v⟫ = ⟪e n - π, v⟫ := by rw [inner_sub_left]
        rw [h1]
        have h2 := abs_real_inner_le_norm (e n - π) v
        exact le_abs_self _ |>.trans (h2.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg v)))
      have hb2 : ENNReal.ofReal (-⟪e n, v⟫) ≤ ⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫) :=
        le_iSup_of_le n le_rfl
      calc ENNReal.ofReal (-⟪π, v⟫)
          = ENNReal.ofReal (-⟪e n, v⟫ + (⟪e n, v⟫ - ⟪π, v⟫)) := by rw [hsplit]
        _ ≤ ENNReal.ofReal (-⟪e n, v⟫) + ENNReal.ofReal (⟪e n, v⟫ - ⟪π, v⟫) :=
              ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (-⟪e n, v⟫) + ENNReal.ofReal (t * ‖v‖) :=
              add_le_add_right (ENNReal.ofReal_le_ofReal hbound) _
        _ ≤ (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)) + ENNReal.ofReal (t * ‖v‖) :=
              add_le_add_left hb2 (ENNReal.ofReal (t * ‖v‖))
    by_cases hS : (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)) = ∞
    · rw [hS]
      exact le_top
    rcases le_or_gt 0 (-⟪π, v⟫) with hpos | hpos
    · have hSne : (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)) ≠ ∞ := hS
      have hreal : ∀ δ : ℝ, 0 < δ →
          -⟪π, v⟫ ≤ (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)).toReal + δ := by
        intro δ hδ
        have h1 := hstep (δ / (‖v‖ + 1)) (by positivity)
        have hne : (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫))
            + ENNReal.ofReal (δ / (‖v‖ + 1) * ‖v‖) ≠ ∞ := by
          have hlt : (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫))
              + ENNReal.ofReal (δ / (‖v‖ + 1) * ‖v‖) < ∞ :=
            ENNReal.add_lt_top.2 ⟨Ne.lt_top hSne,
              (show ENNReal.ofReal (δ / (‖v‖ + 1) * ‖v‖) < ∞ from ENNReal.ofReal_lt_top)⟩
          exact hlt.ne
        have h2 : -⟪π, v⟫
            ≤ ((⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫))
              + ENNReal.ofReal (δ / (‖v‖ + 1) * ‖v‖)).toReal :=
          ENNReal.ofReal_le_iff_le_toReal hne |>.1 h1
        have h3 : ((⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫))
              + ENNReal.ofReal (δ / (‖v‖ + 1) * ‖v‖)).toReal
            = (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)).toReal + (δ / (‖v‖ + 1) * ‖v‖) := by
          rw [ENNReal.toReal_add hS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
        refine h2.trans ?_
        rw [h3]
        have hdiv : (δ / (‖v‖ + 1)) * ‖v‖ ≤ δ := by
          calc (δ / (‖v‖ + 1)) * ‖v‖ ≤ (δ / (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v])
                (div_nonneg hδ.le (by positivity))
            _ = δ := by field_simp
        linarith
      have hfin : -⟪π, v⟫ ≤ (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)).toReal := by
        by_contra hcon
        have hcon' : (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)).toReal < -⟪π, v⟫ := not_le.1 hcon
        have hinst := hreal ((-⟪π, v⟫
          - (⨆ n : ℕ, ENNReal.ofReal (-⟪e n, v⟫)).toReal) / 2) (by linarith)
        linarith
      refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).2 hfin |>.trans ?_
      rw [ENNReal.ofReal_toReal hS]
    · have hA0 : ENNReal.ofReal (-⟪π, v⟫) ≤ 0 := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).2 (le_of_lt hpos)
      exact hA0.trans bot_le
  rw [heq]
  exact Measurable.iSup hterm

end SupportGap

/-! ### The wealth of fractions -/

section FractionWealth

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype ι] [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ) {T : ℝ≥0}
  {b : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {S : ℝ≥0 → Ω → Matrix ι J ℝ}
  {ε L : ℝ}
  {π : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {ρ : ℝ≥0 → Ω → ℝ}

/-- A fraction process: the fractions of wealth are predictable and square integrable along the
paths. -/
def IsFractionProcess (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (π : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsStronglyPredictable ℱ π ∧ ∀ ω, Integrable (fun s ↦ ‖π s ω‖ ^ 2) (timeMeasureT T)

omit [Fintype J] in
private lemma measurable_exposure' [Finite J] {α : Type*} {mα : MeasurableSpace α}
    {S : α → Matrix ι J ℝ} {π : α → EuclideanSpace ℝ ι}
    (hπm : Measurable π) (hSm : ∀ i j, Measurable fun z : α ↦ S z i j) :
    Measurable fun z : α ↦ noiseExposure (S z) (π z) := by
  have : Fintype J := Fintype.ofFinite J
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j ↦ ?_)
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hπm).mul (hSm i j)

omit [Fintype J] in
theorem stronglyPredictable_exposure [Finite J] (hπ : IsFractionProcess ℱ T π)
    (hS : ∀ i j, IsStronglyPredictable ℱ fun t ω ↦ S t ω i j) :
    IsStronglyPredictable ℱ fun t ω ↦ noiseExposure (S t ω) (π t ω) := by
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨hp, -⟩ := hπ
  exact (measurable_exposure' (mα := ℱ.predictable)
    (S := fun z : ℝ≥0 × Ω ↦ S z.1 z.2) (π := fun z : ℝ≥0 × Ω ↦ π z.1 z.2)
    hp.measurable (fun i j ↦ (hS i j).measurable)).stronglyMeasurable

omit [Fintype J] in
private lemma measurable_exposure_coord [Finite J] {α : Type*} {mα : MeasurableSpace α}
    {S : α → Matrix ι J ℝ} {p : α → EuclideanSpace ℝ ι} (j : J)
    (hpm : Measurable p) (hSm : ∀ i j, Measurable fun z : α ↦ S z i j) :
    Measurable fun z : α ↦ noiseExposure (S z) (p z) j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (measurable_exposure' hpm hSm)

/-- The noise channel processes of a fraction process in an elliptic market are square integrable
along the paths. -/
theorem pathwiseSquareIntegrable_exposure (hm : IsEllipticMarket ℱ b S ε L)
    (hπ : IsFractionProcess ℱ T π) (j : J) :
    PathwiseSquareIntegrable ℱ T fun t ω ↦ noiseExposure (S t ω) (π t ω) j := by
  have hcoord : IsStronglyPredictable ℱ fun t ω ↦ noiseExposure (S t ω) (π t ω) j :=
    (measurable_exposure_coord (mα := ℱ.predictable) j
      (p := fun z : ℝ≥0 × Ω ↦ π z.1 z.2) (S := fun z : ℝ≥0 × Ω ↦ S z.1 z.2)
      hπ.1.measurable (fun i k ↦ (hm.volatility i k).measurable)).stronglyMeasurable
  refine ⟨hcoord, fun ω ↦ ?_⟩
  have hg : AEStronglyMeasurable (fun s : ℝ≥0 ↦ (noiseExposure (S s ω) (π s ω) j) ^ 2)
      (timeMeasureT T) :=
    ((hcoord.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_right).pow 2 |>.aestronglyMeasurable
  have hconst : Integrable (fun s : ℝ≥0 ↦ L ^ 2 * ‖π s ω‖ ^ 2) (timeMeasureT T) :=
    Integrable.const_mul (hπ.2 ω) (L ^ 2)
  exact hconst.mono' hg (ae_of_all _ fun s ↦ by
    have h1 : ‖noiseExposure (S s ω) (π s ω) j‖ ≤ ‖noiseExposure (S s ω) (π s ω)‖ :=
      PiLp.norm_apply_le _ _
    have h2 : ‖noiseExposure (S s ω) (π s ω)‖ ≤ L * ‖π s ω‖ := hm.norm_exposure_le s ω (π s ω)
    have h3 : ‖(noiseExposure (S s ω) (π s ω) j) ^ 2‖
        = ‖noiseExposure (S s ω) (π s ω) j‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    calc ‖(noiseExposure (S s ω) (π s ω) j) ^ 2‖
        = ‖noiseExposure (S s ω) (π s ω) j‖ ^ 2 := h3
      _ ≤ ‖noiseExposure (S s ω) (π s ω)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (L * ‖π s ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = L ^ 2 * ‖π s ω‖ ^ 2 := by rw [mul_pow])

/-- The vector of ones, as an element of `EuclideanSpace ℝ ι`: the market portfolio of one
unit of wealth spread evenly across the stocks. -/
def oneVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (1 : ι → ℝ)

/-- The total return rate of the fraction wealth: the market rate plus the fractions' excess
return, less half the squared exposure to the noise. -/
noncomputable def fractionRate (r : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι J ℝ)
    (p : EuclideanSpace ℝ ι) : ℝ :=
  r + ⟪p, m - r • (oneVec : EuclideanSpace ℝ ι)⟫ - ‖noiseExposure S p‖ ^ 2 / 2

private lemma measurable_fractionRate {α : Type*} {mα : MeasurableSpace α}
    {r : α → ℝ} {m : α → EuclideanSpace ℝ ι} {S : α → Matrix ι J ℝ}
    {p : α → EuclideanSpace ℝ ι}
    (hrm : Measurable r) (hmm : Measurable m) (hpm : Measurable p)
    (hSm : ∀ i j, Measurable fun z : α ↦ S z i j) :
    Measurable fun z : α ↦ fractionRate (r z) (m z) (S z) (p z) := by
  have hbv : Measurable fun z : α ↦ m z - r z • (oneVec : EuclideanSpace ℝ ι) :=
    hmm.sub (Measurable.smul hrm measurable_const)
  have hex : Measurable fun z : α ↦ noiseExposure (S z) (p z) := measurable_exposure' hpm hSm
  have hnorm : Measurable fun z : α ↦ ‖noiseExposure (S z) (p z)‖ ^ 2 :=
    hex.norm.pow measurable_const
  exact (hrm.add (Measurable.inner hpm hbv)).sub (hnorm.div measurable_const)

theorem stronglyPredictable_fractionRate (hρ : IsStronglyPredictable ℱ ρ)
    (hπ : IsFractionProcess ℱ T π) (hm : IsEllipticMarket ℱ b S ε L) :
    IsStronglyPredictable ℱ fun t ω ↦ fractionRate (ρ t ω) (b t ω) (S t ω) (π t ω) :=
  (measurable_fractionRate (mα := ℱ.predictable)
    (r := fun z : ℝ≥0 × Ω ↦ ρ z.1 z.2) (m := fun z : ℝ≥0 × Ω ↦ b z.1 z.2)
    (p := fun z : ℝ≥0 × Ω ↦ π z.1 z.2) (S := fun z : ℝ≥0 × Ω ↦ S z.1 z.2)
    hρ.measurable hm.drift.measurable hπ.1.measurable
    (fun i j ↦ (hm.volatility i j).measurable)).stronglyMeasurable

end FractionWealth

/-! ### The wealth identity and optimality transfer -/

section WealthIdentity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {ι J : Type*} [Fintype ι] [Fintype J]
  {B : J → ℝ≥0 → Ω → ℝ}
  {b : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {S : ℝ≥0 → Ω → Matrix ι J ℝ}
  {π : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {ρ : ℝ≥0 → Ω → ℝ}
  {K : Set (EuclideanSpace ℝ ι)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {d : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianFamily B ℱ μ) {t : ℝ≥0} {w : ℝ}
  {g : ∀ j, PathwiseSquareIntegrable ℱ t fun s ω ↦ noiseExposure (S s ω) (π s ω) j}

/-- The fraction wealth: initial wealth `w` grown at the exponential of the integrated rate plus
the Brownian channels of the exposures `X`, the channels certified square integrable by `g`. -/
noncomputable def fractionWealth (hB : IsBrownianFamily B ℱ μ) (t : ℝ≥0) (w : ℝ)
    (rate : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ J)
    (g : ∀ j, PathwiseSquareIntegrable ℱ t fun s ω ↦ X s ω j) : Ω → ℝ :=
  fun ω ↦ w * Real.exp (driftPath rate t ω + ∑ j, localItoMod (hB.filtered j) (g j) t ω)

/-- The auxiliary market's rate of the same fractions exceeds the constrained one by the slack
`δ + ⟪p, v⟫`. -/
theorem fractionRate_auxiliary_eq (r : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι J ℝ)
    (p : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) (δ : ℝ) :
    fractionRate (r + δ) (m + v + δ • oneVec) S p
      = fractionRate r m S p + (δ + ⟪p, v⟫) := by
  simp only [fractionRate, inner_sub_right, inner_add_right, real_inner_smul_right]
  ring

omit mΩ in
/-- The slack of fractions inside `K` is nonnegative: this is why the auxiliary wealth
dominates. The bound stays private: the wealth theorems below are its public interface. -/
private theorem slack_nonneg (hπK : ∀ s ω, π s ω ∈ K) (hδ : ∀ s ω, supportGap K (v s ω) ≠ ∞)
    (hd : ∀ s ω, d s ω = (supportGap K (v s ω)).toReal) (s : ℝ≥0) (ω : Ω) :
    0 ≤ d s ω + ⟪π s ω, v s ω⟫ := by
  have h1 := ofReal_inner_le (hδ s ω) (hπK s ω)
  rw [hd s ω]
  linarith

/-- **The wealth identity** of Cvitanić–Karatzas: in the auxiliary market with rate `ρ + d` and
drifts `b + v + d • 1`, the wealth of the same fractions is the constrained wealth multiplied by
the exponential of the integrated slack `∫ (d + ⟪π, v⟫) ds`. -/
theorem fractionWealth_auxiliary_eq
    (hint₁ : ∀ ω, IntegrableOn (fun s ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
      (Set.Ioc 0 ↑t) timeMeasure)
    (hint₂ : ∀ ω, IntegrableOn (fun s ↦ d s ω + ⟪π s ω, v s ω⟫) (Set.Ioc 0 ↑t) timeMeasure) :
    fractionWealth hB t w
      (fun s ω ↦ fractionRate (ρ s ω + d s ω)
        (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω))
      (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g
      = fun ω ↦ fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g ω *
          Real.exp (driftPath (fun s ω ↦ d s ω + ⟪π s ω, v s ω⟫) t ω) := by
  funext ω
  rw [fractionWealth, fractionWealth]
  have hsplit : driftPath
      (fun s ω ↦ fractionRate (ρ s ω + d s ω)
        (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω)) t ω
      = driftPath (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω)) t ω
        + driftPath (fun s ω ↦ d s ω + ⟪π s ω, v s ω⟫) t ω := by
    have hfun : (fun s ω ↦ fractionRate (ρ s ω + d s ω)
          (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω))
        = fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω)
            + (d s ω + ⟪π s ω, v s ω⟫) := by
      funext s ω
      exact fractionRate_auxiliary_eq (ρ s ω) (b s ω) (S s ω) (π s ω) (v s ω) (d s ω)
    rw [hfun, AdaptedDrift.driftPath_add_of_integrableOn (hint₁ ω) (hint₂ ω)]
  rw [hsplit, add_right_comm, Real.exp_add, mul_assoc]

/-- When the slack vanishes — a fraction meeting the certificate `d + ⟪π, v⟫ = 0` — the
auxiliary and constrained wealths agree. -/
theorem fractionWealth_congr_of_slack_eq_zero
    (hslack : ∀ s ω, d s ω + ⟪π s ω, v s ω⟫ = 0) :
    fractionWealth hB t w
      (fun s ω ↦ fractionRate (ρ s ω + d s ω)
        (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω))
      (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g
      = fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g := by
  funext ω
  have hfun : (fun s ω ↦ fractionRate (ρ s ω + d s ω)
        (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω))
      = fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω) := by
    funext s ω
    rw [fractionRate_auxiliary_eq, hslack s ω, add_zero]
  rw [fractionWealth, fractionWealth, hfun]

/-- The constrained wealth of fractions inside `K` is dominated by the auxiliary wealth of the
same fractions. -/
theorem fractionWealth_le_auxiliary_of_admissible {w : ℝ} (hw : 0 ≤ w)
    (hπK : ∀ s ω, π s ω ∈ K) (hδ : ∀ s ω, supportGap K (v s ω) ≠ ∞)
    (hd : ∀ s ω, d s ω = (supportGap K (v s ω)).toReal)
    (hint₁ : ∀ ω, IntegrableOn (fun s ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
      (Set.Ioc 0 ↑t) timeMeasure)
    (hint₂ : ∀ ω, IntegrableOn (fun s ↦ d s ω + ⟪π s ω, v s ω⟫) (Set.Ioc 0 ↑t) timeMeasure)
    (ω : Ω) :
    fractionWealth hB t w
      (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
      (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g ω
      ≤ fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω + d s ω)
          (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g ω := by
  rw [fractionWealth_auxiliary_eq hB hint₁ hint₂, fractionWealth]
  have hD : 0 ≤ driftPath (fun s ω ↦ d s ω + ⟪π s ω, v s ω⟫) t ω :=
    AdaptedDrift.driftPath_nonneg (fun s ↦ slack_nonneg hπK hδ hd s ω) t
  have h1 : (1 : ℝ) ≤ Real.exp (driftPath (fun s ω ↦ d s ω + ⟪π s ω, v s ω⟫) t ω) :=
    Real.one_le_exp hD
  exact le_mul_of_one_le_right (mul_nonneg hw (le_of_lt (Real.exp_pos _))) h1

/-- **Optimality transfer** (Cvitanić–Karatzas): if a fraction `π` in `K` maximises the expected
logarithmic wealth among admissible fractions in the auxiliary market, and the fraction `π₀`
meets the certificate `d + ⟪π₀, v⟫ = 0`, then `π₀` maximises it in the constrained market. -/
theorem integral_log_constrained_le_of_auxiliary_optimal {w : ℝ} (hw : 0 < w)
    {π₀ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    {g₀ : ∀ j, PathwiseSquareIntegrable ℱ t fun s ω ↦ noiseExposure (S s ω) (π₀ s ω) j}
    (hπK : ∀ s ω, π s ω ∈ K) (hδ : ∀ s ω, supportGap K (v s ω) ≠ ∞)
    (hd : ∀ s ω, d s ω = (supportGap K (v s ω)).toReal)
    (hcert : ∀ s ω, d s ω + ⟪π₀ s ω, v s ω⟫ = 0)
    (hint₁ : ∀ ω, IntegrableOn (fun s ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
      (Set.Ioc 0 ↑t) timeMeasure)
    (hint₂ : ∀ ω, IntegrableOn (fun s ↦ d s ω + ⟪π s ω, v s ω⟫) (Set.Ioc 0 ↑t) timeMeasure)
    (hintD : Integrable (fun ω ↦ driftPath (fun s ω' ↦ d s ω' + ⟪π s ω', v s ω'⟫) t ω) μ)
    (hint : Integrable (fun ω ↦ Real.log (fractionWealth hB t w
      (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
      (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g ω)) μ)
    (hopt : ∫ ω, Real.log (fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω + d s ω)
          (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g ω) ∂μ
      ≤ ∫ ω, Real.log (fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω + d s ω)
          (b s ω + v s ω + d s ω • oneVec) (S s ω) (π₀ s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π₀ s ω)) g₀ ω) ∂μ) :
    ∫ ω, Real.log (fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π s ω)) g ω) ∂μ
      ≤ ∫ ω, Real.log (fractionWealth hB t w
        (fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π₀ s ω))
        (fun s ω ↦ noiseExposure (S s ω) (π₀ s ω)) g₀ ω) ∂μ := by
  set A : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π s ω) with hA
  set A' : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ fractionRate (ρ s ω + d s ω)
      (b s ω + v s ω + d s ω • oneVec) (S s ω) (π s ω) with hA'
  set X : ℝ≥0 → Ω → EuclideanSpace ℝ J :=
    fun s ω ↦ noiseExposure (S s ω) (π s ω) with hX
  set D : ℝ≥0 → Ω → ℝ := fun s ω ↦ d s ω + ⟪π s ω, v s ω⟫ with hD
  set A₀ : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ fractionRate (ρ s ω) (b s ω) (S s ω) (π₀ s ω) with hA₀
  set A'₀ : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ fractionRate (ρ s ω + d s ω)
      (b s ω + v s ω + d s ω • oneVec) (S s ω) (π₀ s ω) with hA'₀
  set X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ J :=
    fun s ω ↦ noiseExposure (S s ω) (π₀ s ω) with hX₀
  have hWaux : ∀ ω, fractionWealth hB t w A' X g ω
      = fractionWealth hB t w A X g ω * Real.exp (driftPath D t ω) :=
    fun ω ↦ congrFun (fractionWealth_auxiliary_eq hB hint₁ hint₂) ω
  have hwpos : ∀ ω, 0 < fractionWealth hB t w A X g ω := fun ω ↦ mul_pos hw (Real.exp_pos _)
  have hlog : ∀ ω, Real.log (fractionWealth hB t w A' X g ω)
      = Real.log (fractionWealth hB t w A X g ω) + driftPath D t ω := by
    intro ω
    rw [hWaux ω, Real.log_mul (ne_of_gt (hwpos ω)) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp]
  have hsum : ∫ ω, Real.log (fractionWealth hB t w A' X g ω) ∂μ
      = ∫ ω, Real.log (fractionWealth hB t w A X g ω) ∂μ + ∫ ω, driftPath D t ω ∂μ := by
    rw [integral_congr_ae (Eventually.of_forall hlog), integral_add hint hintD]
  have hDnn : 0 ≤ ∫ ω, driftPath D t ω ∂μ :=
    integral_nonneg fun ω ↦ AdaptedDrift.driftPath_nonneg
      (fun s ↦ slack_nonneg hπK hδ hd s ω) t
  have hEq₀ : fractionWealth hB t w A'₀ X₀ g₀ = fractionWealth hB t w A₀ X₀ g₀ :=
    fractionWealth_congr_of_slack_eq_zero hB (g := g₀) hcert
  calc ∫ ω, Real.log (fractionWealth hB t w A X g ω) ∂μ
      ≤ ∫ ω, Real.log (fractionWealth hB t w A' X g ω) ∂μ := by
        rw [hsum]; exact le_add_of_nonneg_right hDnn
    _ ≤ ∫ ω, Real.log (fractionWealth hB t w A'₀ X₀ g₀ ω) ∂μ := hopt
    _ = ∫ ω, Real.log (fractionWealth hB t w A₀ X₀ g₀ ω) ∂μ := by rw [hEq₀]

end WealthIdentity

end MathFinLib.ConstrainedAuxiliaryMarket
