/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Choice.Utility.ConstrainedExponentialUtility
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# Portfolio constraints through auxiliary markets

**The theorem of Cvitanić and Karatzas.** An investor in a Brownian market with the rate `r`,
stock drifts `b` and volatility `S` holds the fractions `π` of wealth in the stocks, and the
fractions are constrained to a closed convex set `K` containing `0`. For a predictable process
`v` with a finite value of the constraint premium

`δ(v) = sup_{π ∈ K} (−⟪π, v⟫)`,

the *auxiliary market* has the rate `r + δ(v)` and the drifts `b + v + δ(v) • 1`. The wealth of
the same fractions there is the wealth of the constrained problem multiplied by the exponential
of `∫ (δ(v) + ⟪π, v⟫) ds`, which is at least `1`: so the auxiliary wealth dominates, and a
fraction that maximises an expected utility of terminal wealth in the auxiliary market, lies in
`K` and satisfies `δ(v) + ⟪π, v⟫ = 0` maximises it in the constrained problem. For the logarithm,
a predictable `v` that minimises `2 δ(v) + ⟪(SSᵀ)⁻¹ (b − r + v), b − r + v⟫` pointwise makes the
fractions `(SSᵀ)⁻¹ (b − r + v)` optimal in the constrained problem: the minimisation gives
`δ(v) + ⟪(SSᵀ)⁻¹ (b − r + v), v⟫ = 0` along the ray `{λ v}` and
`(SSᵀ)⁻¹ (b − r + v) ∈ K` by separation, so the transfer applies.

**The premium.** `supportGap` is `δ` as a function into `ℝ≥0∞`; it is the support function of
`−K`. Its homogeneity `δ(λ v) = λ δ(v)` for `λ ≥ 0` and subadditivity `δ(v + t w) ≤ δ(v) + t δ(w)`
for `t ≥ 0` carry the two perturbation arguments of the logarithmic case.

## Main definitions

* `ConstrainedAuxiliaryMarket.supportGap`: the constraint premium `δ(v) = sup_{π ∈ K} (−⟪π, v⟫)`.
* `ConstrainedAuxiliaryMarket.fractionWealth`: the wealth of fractions of wealth in a market
  with a rate, drifts and a volatility matrix.
* `ConstrainedAuxiliaryMarket.IsFractionProcess`: a predictable fraction process whose noise
  channel processes are square integrable along the paths and in `L²` of time and probability.

## Main results

* `ConstrainedAuxiliaryMarket.hasItoDifferential_fractionWealth`: the fraction wealth solves its
  wealth equation.
* `ConstrainedAuxiliaryMarket.fractionWealth_auxiliary_eq`: the auxiliary wealth equals the
  constrained wealth times the exponential of the premium-plus-slack integral.
* `ConstrainedAuxiliaryMarket.fractionWealth_auxiliary_ge`: the auxiliary wealth dominates.
* `ConstrainedAuxiliaryMarket.isGreatest_integral_utility_of_auxiliary`: optimality transfers
  from the auxiliary market to the constrained problem.
* `ConstrainedAuxiliaryMarket.isGreatest_integral_log_constrained`: the logarithmic optimum under
  a constraint, from a pointwise minimiser of the dual objective.
* `ConstrainedAuxiliaryMarket.isGreatest_integral_log_of_isUniv`: the unconstrained market, where
  the minimiser is `v = 0`.

## References

* [J. Cvitanić, I. Karatzas, *Convex duality in constrained portfolio
  optimization*][CvitanicKaratzas1992], Proposition 8.3
* [M. Kohlmann, *A review of multi-dimensional utility maximisation in semimartingale
  models*][Kohlmann2017]

## Tags

portfolio constraint, auxiliary market, convex duality, logarithmic utility, Merton,
MSC 91G10, MSC 60G40
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation)
open MathFinLib.AdaptedDrift (driftPath)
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

theorem ofReal_le_supportGap (hπ : π ∈ K) :
    ENNReal.ofReal (-(⟪π, v⟫)) ≤ supportGap K v :=
  le_iSup₂_of_le π hπ le_rfl

theorem supportGap_le (hc : ∀ π ∈ K, ENNReal.ofReal (-(⟪π, v⟫)) ≤ c) :
    supportGap K v ≤ c :=
  iSup₂_le hc

omit [Fintype ι] in
private lemma supGap_eq_zero_iff (g : EuclideanSpace ℝ ι → ℝ≥0∞) :
    (⨆ π ∈ K, g π) = 0 ↔ ∀ π ∈ K, g π = 0 := by
  constructor
  · intro h π hπ
    exact le_antisymm ((le_iSup₂_of_le π hπ le_rfl).trans h.le) bot_le
  · intro h
    exact le_antisymm (iSup₂_le fun π hπ ↦ (h π hπ).le) bot_le

omit [Fintype ι] in
private lemma ciSup_mul_eq {g : EuclideanSpace ℝ ι → ℝ≥0∞} (a : ℝ≥0∞) :
    (⨆ π ∈ K, a * g π) = a * ⨆ π ∈ K, g π := by
  by_cases hK : K = ∅
  · subst hK
    have hR : (a * ⨆ π ∈ (∅ : Set (EuclideanSpace ℝ ι)), g π) = 0 := by
      have h0 : (⨆ π ∈ (∅ : Set (EuclideanSpace ℝ ι)), g π) ≤ 0 :=
        iSup₂_le fun π hπ ↦ absurd hπ (notMem_empty π)
      rw [le_antisymm h0 bot_le, mul_zero]
    rw [hR]
    exact le_antisymm (iSup₂_le fun π hπ ↦ absurd hπ (notMem_empty π)) bot_le
  by_cases ha0 : a = 0
  · subst ha0
    refine le_antisymm (iSup₂_le fun π _ ↦ (zero_mul _).le.trans bot_le) ?_
    rw [zero_mul]
    exact bot_le
  rcases eq_top_or_lt_top a with hat | hat
  · subst hat
    by_cases hs : ⨆ π ∈ K, g π = 0
    · rw [hs, mul_zero]
      exact le_antisymm (iSup₂_le fun π hπ ↦ by
        have hg : g π = 0 := (supGap_eq_zero_iff g).1 hs π hπ
        rw [hg, mul_zero]) bot_le
    · obtain ⟨π₀, hπ₀, hg₀⟩ : ∃ π₀ ∈ K, g π₀ ≠ 0 := by
        by_contra hc
        refine hs (le_antisymm (iSup₂_le fun π hπ ↦ ?_) bot_le)
        have hg0 : g π = 0 := by
          by_contra hg'
          exact hc ⟨π, hπ, hg'⟩
        exact hg0.le
      rw [ENNReal.top_mul hs]
      refine le_antisymm le_top ?_
      have h1 : ((⊤ : ℝ≥0∞) * g π₀) ≤ ⨆ π ∈ K, ((⊤ : ℝ≥0∞) * g π) := le_iSup₂_of_le π₀ hπ₀ le_rfl
      rw [ENNReal.top_mul hg₀] at h1
      exact h1
  · have hbound1 : ∀ π ∈ K, g π ≤ ⨆ π ∈ K, g π := fun π hπ ↦ le_iSup₂_of_le π hπ le_rfl
    have hbound2 : ∀ π ∈ K, a * g π ≤ ⨆ π ∈ K, a * g π := fun π hπ ↦ le_iSup₂_of_le π hπ le_rfl
    refine le_antisymm (iSup₂_le fun π hπ ↦ mul_le_mul_right (hbound1 π hπ) a) ?_
    have hbound : ∀ π ∈ K, g π ≤ a⁻¹ * ⨆ π ∈ K, a * g π := fun π hπ ↦
      calc g π = 1 * g π := (one_mul _).symm
        _ = (a⁻¹ * a) * g π := by rw [← ENNReal.mul_inv_cancel ha0 hat.ne, mul_comm a⁻¹ a]
        _ = a⁻¹ * (a * g π) := mul_assoc _ _ _
        _ ≤ a⁻¹ * ⨆ π ∈ K, a * g π := mul_le_mul_right (hbound2 π hπ) _
    have hs_le : ⨆ π ∈ K, g π ≤ a⁻¹ * ⨆ π ∈ K, a * g π := iSup₂_le hbound
    calc a * ⨆ π ∈ K, g π
        ≤ a * (a⁻¹ * ⨆ π ∈ K, a * g π) := mul_le_mul_right hs_le a
      _ = (a * a⁻¹) * ⨆ π ∈ K, a * g π := (mul_assoc _ _ _).symm
      _ = ⨆ π ∈ K, a * g π := by rw [ENNReal.mul_inv_cancel ha0 hat.ne, one_mul]

private lemma ofReal_inner_smul_eq (a : ℝ) (ha : 0 ≤ a) (p : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (-⟪p, a • v⟫) = ENNReal.ofReal a * ENNReal.ofReal (-⟪p, v⟫) := by
  rw [real_inner_smul_right, ← mul_neg, ENNReal.ofReal_mul ha]

/-- The premium is positively homogeneous: `δ(λ v) = λ δ(v)` for `λ ≥ 0`. -/
theorem supportGap_const_smul (a : ℝ) (ha : 0 ≤ a) :
    supportGap K (a • v) = ENNReal.ofReal a * supportGap K v := by
  simp only [supportGap]
  refine le_antisymm (iSup₂_le fun π hπ ↦ ?_) ?_
  · rw [ofReal_inner_smul_eq a ha]
    exact mul_le_mul_right (ofReal_le_supportGap hπ) _
  · refine Eq.trans_le (ciSup_mul_eq _).symm (iSup₂_le fun p hp ↦ ?_)
    have hb : ENNReal.ofReal (-⟪p, a • v⟫) ≤ ⨆ π ∈ K, ENNReal.ofReal (-⟪π, a • v⟫) :=
      le_iSup₂_of_le p hp le_rfl
    exact (ofReal_inner_smul_eq a ha p).symm.le.trans hb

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

theorem ofReal_inner_le (hδ : supportGap K v ≠ ∞) (hπ : π ∈ K) :
    -⟪π, v⟫ ≤ (supportGap K v).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hδ).1 (ofReal_le_supportGap hπ)

theorem supportGap_zero (h0 : (0 : EuclideanSpace ℝ ι) ∈ K) : supportGap K 0 = 0 := by
  refine le_antisymm (iSup₂_le fun π _ ↦ ?_) ?_
  · rw [inner_zero_right, neg_zero, ENNReal.ofReal_zero]
  · have := ofReal_le_supportGap (K := K) (v := 0) h0
    rw [inner_zero_left, neg_zero, ENNReal.ofReal_zero] at this
    exact this

/-- The premium, as a function of `v`, is Borel measurable: the supremum over `K` equals the
supremum over a countable dense sequence in `K`. -/
theorem measurable_supportGap : Measurable (supportGap K) := by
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

end MathFinLib.ConstrainedAuxiliaryMarket
