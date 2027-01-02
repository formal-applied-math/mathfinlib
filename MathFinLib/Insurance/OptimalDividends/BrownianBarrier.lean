/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.OptimalDividends.BrownianModel
public import MathFinLib.Insurance.OptimalDividends.FirstClaim
public import MathFinLib.Pricing.Value
public import MathFinLib.Probability.Brownian.BrownianDoobMaximal
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Reflected.ReflectedProcess
public import MathFinLib.Probability.Brownian.UnifPart

/-!
# A barrier is optimal for a Brownian surplus

In de Finetti's problem for the surplus `x + μt + σW_t` (`BrownianModel`) the best strategy is a
barrier: pay exactly what keeps the surplus at or below `b*`, until the surplus is `0`. From
`0 ≤ x ≤ b*` it is worth `(e^{r₁x} - e^{r₂x}) / (r₁e^{r₁b*} - r₂e^{r₂b*})`, and from `x > b*` it is
worth `μ/α + x - b*`.

The filtration is any one for which `W` is a Brownian motion, so the strategies may use information
besides the surplus. No completeness or right-continuity is asked of it.

**The proof** uses no stochastic integral. Let `V` be the formula and `F ≥ V` the function that is
`V` up to the barrier and its analytic continuation above it.

* `e^{-αt + rY_t}` is a martingale for both roots `r`, where `Y_t = x + μt + σW_t`. So `e^{-αt}F` of
  the surplus without payments is a martingale, and `e^{-αt}V` of it is a supermartingale: above the
  barrier because `V` is at most the line `μ/α + y - b*`.
* On a grid of `[0, T]` let all payments of a step be made at its end. A payment `d` then costs
  `V(y) - V(y - d) ≥ d`, so the payments of the grid are worth at most `V(x)`, up to what the
  surplus can fall below `0` within the step of ruin.
* For the barrier strategy the same sum with `F` is an equality, up to `F(y) - F(y - d) - d`.
  Payments are made only near the barrier, where `F'` is near `1`, so this is small.
* The errors are bounded by the largest move of a path within a step, which tends to `0`, and are
  dominated by an exponential moment of `sup_{t ≤ T} |W_t|`.

## Main definitions

* `BrownianDividendModel.excess`: the least payments that keep the surplus at or below the barrier.
* `BrownianDividendModel.emptyTime`: the first time the surplus after these payments is at
  most `0`.
* `BrownianDividendModel.barrierStrategy`: pay the excess until that time.
* `BrownianDividendModel.Strategy.account`: the dividends up to a date, reinvested at the discount
  rate.

## Main results

* `BrownianDividendModel.Strategy.value_le`: no strategy is worth more than the formula.
* `BrownianDividendModel.value_barrierStrategy`: the barrier strategy is worth the formula.
* `BrownianDividendModel.barrierStrategy_optimal`: both in one statement.
* `BrownianDividendModel.value_eq`: the formula is the value of the problem.
* `BrownianDividendModel.value_eq_iSup_account`: the value as the least upper bound of the values of
  contracts that pay the balance of a dividend account at a fixed date.
* `BrownianDividendModel.surplus_barrierStrategy_mem_Icc`: until the surplus is `0`, the barrier
  strategy keeps it in `[0, b*]`.

## References

* [K. Lindensjö and F. Lindskog, *Optimal dividends and capital injection under dividend
  restrictions*][LindensjoLindskog2020], Theorem 3.1, without a restriction on the payments
* [M. Jeanblanc-Picqué and A. N. Shiryaev, *Optimization of the flow of
  dividends*][JeanblancShiryaev1995]
* [S. E. Shreve, J. P. Lehoczky and D. P. Gaver, *Optimal consumption for general diffusions with
  absorbing and reflecting barriers*][ShreveLehoczkyGaver1984]

## Tags

optimal dividends, de Finetti's problem, singular control, dividend barrier, reflected Brownian
motion, MSC 91G05, MSC 93E20, MSC 60J65, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open MathFinLib.Contracts (Contract Payoff scenarioAt)
open scoped ENNReal NNReal

namespace MathFinLib

namespace BrownianDividendModel

variable (M : BrownianDividendModel)

/-! ### Bounds of the value -/

/-- A bound of the derivative of `F` within `w` of the barrier. -/
private noncomputable def slopeBound (w : ℝ) : ℝ :=
  (M.posRoot * Real.exp (M.posRoot * (M.barrier + w))
    - M.negRoot * Real.exp (M.negRoot * (M.barrier - w))) / M.innerDenom

private lemma slope_le {x w : ℝ} (h1 : M.barrier - w ≤ x) (h2 : x ≤ M.barrier + w) :
    M.innerSlope x ≤ M.slopeBound w := by
  have hr := M.posRoot_pos
  have hr' := M.negRoot_neg
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ ?_) M.innerDenom_pos.le
  · gcongr
  · exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h1 hr'.le)) hr'.le

private lemma innerValue_sub_le {u a C : ℝ} (hua : u ≤ a)
    (hC : ∀ x, u ≤ x → x ≤ a → M.innerSlope x ≤ C) :
    M.innerValue a - M.innerValue u ≤ C * (a - u) :=
  (convex_Icc u a).image_sub_le_mul_sub_of_deriv_le
    (fun x _ ↦ (M.hasDerivAt_innerValue x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (M.hasDerivAt_innerValue x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(M.hasDerivAt_innerValue x).deriv]
      exact hC x hx.1.le hx.2.le) u (left_mem_Icc.2 hua) a (right_mem_Icc.2 hua) hua

private lemma continuous_innerValue : Continuous M.innerValue :=
  continuous_iff_continuousAt.2 fun x ↦ (M.hasDerivAt_innerValue x).continuousAt

/-- Growth of the value and of `F`: at most exponential. -/
private lemma exists_abs_le : ∃ K, 0 ≤ K ∧ ∀ y x, |x| ≤ y →
    |M.innerValue x| ≤ K * Real.exp ((M.posRoot - M.negRoot) * y) ∧
    |M.barrierValue x| ≤ K * Real.exp ((M.posRoot - M.negRoot) * y) ∧
    M.slopeBound y ≤ K * Real.exp ((M.posRoot - M.negRoot) * y) ∧
    y ≤ K * Real.exp ((M.posRoot - M.negRoot) * y) := by
  have h1 := M.posRoot_pos
  have h2 := M.negRoot_neg
  have hρ := M.sub_root_pos
  have hd := M.innerDenom_pos
  have hμ := div_pos M.drift_pos M.discount_pos
  refine ⟨1 / M.innerDenom + M.drift / M.discount + 1 / (M.posRoot - M.negRoot) + 1, by positivity,
    fun y x hxy ↦ ?_⟩
  have hy := (abs_nonneg x).trans hxy
  obtain ⟨hx1, hx2⟩ := abs_le.1 hxy
  set E := Real.exp ((M.posRoot - M.negRoot) * y)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hyE : y ≤ 1 / (M.posRoot - M.negRoot) * E := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hρ]
    linarith [Real.add_one_le_exp ((M.posRoot - M.negRoot) * y)]
  have e1 : Real.exp (M.posRoot * x) ≤ E := Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (M.negRoot * x) ≤ E := Real.exp_le_exp.2 (by nlinarith)
  have hF : |M.innerValue x| ≤ 1 / M.innerDenom * E := by
    rw [innerValue, abs_div, abs_of_pos hd, one_div, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hd.le
    · linarith [Real.exp_pos (M.posRoot * x)]
    · linarith [Real.exp_pos (M.negRoot * x)]
  have n1 : 0 ≤ 1 / M.innerDenom * E := by positivity
  have n2 : 0 ≤ 1 / (M.posRoot - M.negRoot) * E := by positivity
  have n3 : M.drift / M.discount ≤ M.drift / M.discount * E := le_mul_of_one_le_right hμ.le hE1
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · rw [barrierValue]
    split_ifs with h
    · linarith
    · have := M.barrier_pos
      rw [abs_of_nonneg (by linarith)]
      linarith
  · have hs : M.slopeBound y ≤ E := by
      rw [slopeBound, div_le_iff₀ hd, innerDenom, mul_add, mul_sub, Real.exp_add, Real.exp_sub]
      have a1 : Real.exp (M.posRoot * y) ≤ E := Real.exp_le_exp.2 (by nlinarith)
      have a2 : (Real.exp (M.negRoot * y))⁻¹ ≤ E := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by nlinarith)
      have b1 := mul_le_mul_of_nonneg_left a1
        (mul_pos h1 (Real.exp_pos (M.posRoot * M.barrier))).le
      have b2 := mul_le_mul_of_nonneg_left a2
        (mul_pos (neg_pos.2 h2) (Real.exp_pos (M.negRoot * M.barrier))).le
      rw [div_eq_mul_inv]
      linarith
    linarith
  · linarith

/-! ### Paths -/

/-- If there is no ruin before `r ≤ t`, the payments up to `t` are at most the surplus without
dividends at some time of `[r, t]`. -/
private lemma IsAdmissiblePath.exists_le {y : ℝ≥0 → ℝ} {D : StieltjesFunction ℝ}
    (h : IsAdmissiblePath y D) {r t : ℝ≥0} (hrt : r ≤ t) (hr : ∀ s < r, 0 ≤ y s - D s) :
    ∃ s, r ≤ s ∧ s ≤ t ∧ D t ≤ y s := by
  by_cases ht : ∀ s < t, 0 ≤ y s - D s
  · exact ⟨t, hrt, le_rfl, by linarith [h.covered t ht]⟩
  push Not at ht
  obtain ⟨v, hvt, hv⟩ := ht
  set S := {s | y s - D s < 0}
  have hvS : v ∈ S := hv
  have hbdd : BddBelow S := OrderBot.bddBelow S
  set τ := sInf S
  have hbefore : ∀ s < τ, 0 ≤ y s - D s := fun s hs ↦
    not_lt.1 fun h' ↦ notMem_of_lt_csInf hs hbdd h'
  refine ⟨τ, le_csInf ⟨v, hvS⟩ fun s hs ↦ ?_, (csInf_le hbdd hvS).trans hvt.le, ?_⟩
  · by_contra hsr
    exact absurd hs (not_lt.2 (hr s (not_le.1 hsr)))
  have key : D t ≤ D τ := by
    by_contra hlt
    have hrc := (D.right_continuous (τ : ℝ)).eventually (gt_mem_nhds (not_le.1 hlt))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hrc
    obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt ⟨v, hvS⟩
      (show τ < u.toNNReal from Real.lt_toNNReal_iff_coe_lt.2 hu)
    have h1 : D s < D t := hsub ⟨by exact_mod_cast csInf_le hbdd hs,
      Real.lt_toNNReal_iff_coe_lt.1 hsu⟩
    rcases le_total s t with hst | hst
    · exact h1.ne (h.frozen s t hst hs).symm
    · exact h1.not_ge (D.mono (by exact_mod_cast hst))
  linarith [h.covered τ hbefore]

/-- The times of the grid that divides `[0, T]` into `n + 1` steps. -/
local notation:max "grid" T:max n:max => unifPart T (n + 1)

/-- Over each step of the grid the path moves by at most `w`. -/
private def MovesAtMost (y : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) (w : ℝ) : Prop :=
  ∀ i ≤ n, ∀ u v, u ∈ Icc (grid T n i) (grid T n (i + 1)) →
    v ∈ Icc (grid T n i) (grid T n (i + 1)) → |y u - y v| ≤ w

private lemma movesAtMost_of_abs_le {y : ℝ≥0 → ℝ} {T : ℝ≥0} {S : ℝ} (h : ∀ t ≤ T, |y t| ≤ S)
    (n : ℕ) : MovesAtMost y T n (2 * S) := fun i hi u v hu hv ↦ by
  have hT := unifPart_le_T (T := T) (Nat.succ_le_succ hi)
  linarith [abs_sub (y u) (y v), h u (hu.2.trans hT), h v (hv.2.trans hT)]

/-- A continuous path moves little over the steps of a fine grid. -/
private lemma eventually_grid_abs_sub_le {y : ℝ≥0 → ℝ} (hy : Continuous y) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, MovesAtMost y T n ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hy.continuousOn) ε hε
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually_lt_const hδ)]
    with n hn i hi u v hu hv
  have hT := unifPart_le_T (T := T) (Nat.succ_le_succ hi)
  refine (h u ⟨zero_le, hu.2.trans hT⟩ v ⟨zero_le, hv.2.trans hT⟩ (lt_of_le_of_lt ?_ hn)).le
  rw [NNReal.dist_eq, ← unifPart_succ_sub T (n + 1) i]
  exact abs_sub_le_of_le_of_le hu.1 hu.2 hv.1 hv.2

/-- The dividends up to the time `T`, with the payments of each step of the grid discounted from
its end. -/
private noncomputable def gridSum (D : StieltjesFunction ℝ) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), Real.exp (-(M.discount * grid T n (i + 1)))
    * (D (grid T n (i + 1)) - D (grid T n i))

private lemma gridSum_nonneg (D : StieltjesFunction ℝ) (T : ℝ≥0) (n : ℕ) :
    0 ≤ M.gridSum D T n :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.2 (D.mono (NNReal.coe_le_coe.2 (unifPart_mono T (n + 1) i.le_succ))))

/-- The discounted dividends up to `T` lie between the sum over the grid and the sum with the
payments discounted from the beginning of each step. -/
private lemma setLIntegral_mem_Icc {D : StieltjesFunction ℝ} (hD : ∀ t < 0, D t = 0) (T : ℝ≥0)
    (n : ℕ) : ENNReal.ofReal (D 0 + M.gridSum D T n)
        ≤ ∫⁻ s in Iic (T : ℝ), ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂D.measure ∧
      ∫⁻ s in Iic (T : ℝ), ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂D.measure
        ≤ ENNReal.ofReal (D 0 + Real.exp (M.discount * (T / (n + 1))) * M.gridSum D T n) := by
  have hα := M.discount_pos
  have hD0 : 0 ≤ D 0 := DividendModel.nonneg_of_zero_of_neg hD 0
  set f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.exp (-(M.discount * s))) with hf
  set e : ℕ → ℝ := fun i ↦ Real.exp (-(M.discount * grid T n (i + 1)))
    * (D (grid T n (i + 1)) - D (grid T n i)) with he
  have he0 (i : ℕ) : 0 ≤ e i := mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.2 (D.mono (NNReal.coe_le_coe.2 (unifPart_mono T (n + 1) i.le_succ))))
  have key (k : ℕ) : ENNReal.ofReal (D 0 + ∑ i ∈ Finset.range k, e i)
        ≤ ∫⁻ s in Iic (grid T n k : ℝ), f s ∂D.measure ∧
      ∫⁻ s in Iic (grid T n k : ℝ), f s ∂D.measure ≤ ENNReal.ofReal
        (D 0 + Real.exp (M.discount * (T / (n + 1))) * ∑ i ∈ Finset.range k, e i) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, unifPart_zero,
        NNReal.coe_zero]
      constructor
      · rw [← D.measure_Iic_eq_ofReal hD 0, ← setLIntegral_one]
        refine setLIntegral_mono' measurableSet_Iic fun s hs ↦ ?_
        rw [hf, ENNReal.one_le_ofReal]
        exact Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hα.le hs))
      · have := isProbabilityMeasure_expMeasure hα
        rw [hf, setLIntegral_exp_stieltjes hα D hD 0]
        exact (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
          (D.mono (min_le_right u 0))).trans_eq (by simp)
    | succ k ih =>
      have hk : (grid T n k : ℝ) ≤ grid T n (k + 1) :=
        NNReal.coe_le_coe.2 (unifPart_mono T (n + 1) k.le_succ)
      have hpiece : ENNReal.ofReal (e k)
            ≤ ∫⁻ s in Ioc (grid T n k : ℝ) (grid T n (k + 1)), f s ∂D.measure ∧
          ∫⁻ s in Ioc (grid T n k : ℝ) (grid T n (k + 1)), f s ∂D.measure
            ≤ ENNReal.ofReal (Real.exp (M.discount * (T / (n + 1))) * e k) := by
        have hm (c : ℝ) : ∫⁻ _ in Ioc (grid T n k : ℝ) (grid T n (k + 1)),
            ENNReal.ofReal (Real.exp c) ∂D.measure
              = ENNReal.ofReal (Real.exp c * (D (grid T n (k + 1)) - D (grid T n k))) := by
          rw [setLIntegral_const, D.measure_Ioc, ENNReal.ofReal_mul (Real.exp_pos _).le]
        constructor
        · rw [he, ← hm]
          exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hs.2 hα.le)))
        · rw [he, ← mul_assoc, ← Real.exp_add, ← hm]
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 ?_)
          have h := congrArg (M.discount * ·) (unifPart_succ_sub T (n + 1) k)
          push_cast at h
          linarith [mul_lt_mul_of_pos_left hs.1 hα]
      have hsum : 0 ≤ ∑ i ∈ Finset.range k, e i := Finset.sum_nonneg fun i _ ↦ he0 i
      rw [← Iic_union_Ioc_eq_Iic hk, lintegral_union measurableSet_Ioc
        (Iic_disjoint_Ioc le_rfl), Finset.sum_range_succ, ← add_assoc, mul_add, ← add_assoc,
        ENNReal.ofReal_add (add_nonneg hD0 hsum) (he0 k),
        ENNReal.ofReal_add (add_nonneg hD0 (mul_nonneg (Real.exp_pos _).le hsum))
          (mul_nonneg (Real.exp_pos _).le (he0 k))]
      exact ⟨add_le_add ih.1 hpiece.1, add_le_add ih.2 hpiece.2⟩
  have h := key (n + 1)
  rwa [unifPart_self _ n.add_one_ne_zero] at h

/-! ### Strategies -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {x : ℝ} {M}

private lemma continuous_freeSurplus {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (M.freeSurplus x w) := by unfold freeSurplus; fun_prop

private lemma measurable_freeSurplus (hWa : StronglyAdapted 𝓕 W) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[𝓕 t] fun ω ↦ M.freeSurplus x (W · ω) s := by
  have := (hWa s).measurable.mono (𝓕.mono hst) le_rfl
  unfold freeSurplus
  exact (this.const_mul _).const_add _

/-- Whether there was ruin by time `t` is known at time `t`. -/
private lemma Strategy.measurableSet_forall_nonneg (L : M.Strategy 𝓕 W x)
    (hWa : StronglyAdapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω)) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | ∀ s ≤ t, 0 ≤ L.surplus s ω} := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hm (s : ℝ≥0) (hs : s ≤ t) : MeasurableSet[𝓕 t] {ω | 0 ≤ L.surplus s ω} :=
    ((measurable_freeSurplus hWa hs).sub ((L.adapted s).mono (𝓕.mono hs) le_rfl)) measurableSet_Ici
  have h : {ω | ∀ s ≤ t, 0 ≤ L.surplus s ω}
      = {ω | 0 ≤ L.surplus t ω} ∩ ⋂ q ∈ Q ∩ Iic t, {ω | 0 ≤ L.surplus q ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iic]
    refine ⟨fun h ↦ ⟨h t le_rfl, fun q hq ↦ h q hq.2⟩, fun h s hs ↦ ?_⟩
    rcases hs.eq_or_lt with rfl | hs
    · exact h.1
    by_contra hneg
    have hc : ContinuousWithinAt (fun u : ℝ≥0 ↦ L.surplus u ω) (Ici s) s :=
      (continuous_freeSurplus (hWc ω)).continuousWithinAt.sub
        (((L.pay ω).right_continuous s).comp NNReal.continuous_coe.continuousWithinAt
          fun u hu ↦ NNReal.coe_le_coe.2 hu)
    obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (hc.eventually (gt_mem_nhds (not_le.1 hneg)))
    obtain ⟨q, hq, hsq, hqv⟩ := hQd.exists_between (lt_min hv hs)
    exact absurd (h.2 q ⟨hq, hqv.le.trans (min_le_right _ _)⟩)
      (not_le.2 (hsub ⟨hsq.le, hqv.trans_le (min_le_left _ _)⟩))
  rw [h]
  exact (hm t le_rfl).inter (MeasurableSet.biInter (hQc.mono inter_subset_left)
    fun q hq ↦ hm q hq.2)

/-! ### Martingale steps -/

/-- The growth of the functions that are integrated. -/
private def HasGrowth (M : BrownianDividendModel) (G : ℝ → ℝ) : Prop :=
  Measurable G ∧ ∃ K, 0 ≤ K ∧ ∀ y z, |z| ≤ y →
    |G z| ≤ K * Real.exp ((M.posRoot - M.negRoot) * y)

private lemma hasGrowth_innerValue : M.HasGrowth M.innerValue := by
  obtain ⟨K, hK, h⟩ := M.exists_abs_le
  exact ⟨M.measurable_innerValue, K, hK, fun y z hz ↦ (h y z hz).1⟩

private lemma hasGrowth_barrierValue : M.HasGrowth M.barrierValue := by
  obtain ⟨K, hK, h⟩ := M.exists_abs_le
  exact ⟨M.measurable_barrierValue, K, hK, fun y z hz ↦ (h y z hz).2.1⟩

private lemma hasGrowth_exp {r : ℝ} (hr : |r| ≤ M.posRoot - M.negRoot) :
    M.HasGrowth fun z ↦ Real.exp (r * z) := by
  refine ⟨by fun_prop, 1, zero_le_one, fun y z hz ↦ ?_⟩
  rw [one_mul, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul hr hz (abs_nonneg _) M.sub_root_pos.le

private lemma abs_posRoot_le : |M.posRoot| ≤ M.posRoot - M.negRoot := by
  rw [abs_of_pos M.posRoot_pos]; linarith [M.negRoot_neg]

private lemma abs_negRoot_le : |M.negRoot| ≤ M.posRoot - M.negRoot := by
  rw [abs_of_neg M.negRoot_neg]; linarith [M.posRoot_pos]

namespace Strategy

variable [IsProbabilityMeasure P] (L : M.Strategy 𝓕 W x)

/-- On `[0, T]` the surplus and the dividends lie below a random variable with exponential
moments. -/
private lemma exists_envelope (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) : ∃ H : Ω → ℝ, Integrable H P ∧ ∀ᵐ ω ∂P, W 0 ω = 0 ∧ ∃ S, 0 ≤ S ∧
      (∀ t ≤ T, |M.freeSurplus x (W · ω) t| ≤ S) ∧
      (∀ t ≤ T, 0 ≤ L.pay ω t ∧ L.pay ω t ≤ S) ∧
      Real.exp (3 * (M.posRoot - M.negRoot) * S) ≤ H ω := by
  have hρ := M.sub_root_pos
  have hσ := M.vol_pos
  have hμ := M.drift_pos
  set c := 3 * (M.posRoot - M.negRoot)
  have hc : 0 < c := by positivity
  obtain ⟨G, hG, h⟩ := hW.exists_integrable_exp_mul_abs_le hWc (c * M.vol) T
  refine ⟨fun ω ↦ Real.exp (c * (|x| + M.drift * T)) * G ω, hG.const_mul _, ?_⟩
  filter_upwards [h, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω h0
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 T) ⟨0, le_rfl, zero_le⟩
    (hWc ω).abs.continuousOn
  have hS (t : ℝ≥0) (ht : t ≤ T) :
      |M.freeSurplus x (W · ω) t| ≤ |x| + M.drift * T + M.vol * |W u ω| := by
    have h1 : |W t ω| ≤ |W u ω| := hmax ⟨zero_le, ht⟩
    have h2 : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    calc |x + M.drift * t + M.vol * W t ω|
        ≤ |x| + |M.drift * t| + |M.vol * W t ω| := abs_add_three _ _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_pos hμ, abs_of_nonneg t.coe_nonneg]
        gcongr
  refine ⟨h0, |x| + M.drift * T + M.vol * |W u ω|, by positivity, hS, fun t ht ↦
    ⟨DividendModel.nonneg_of_zero_of_neg (L.pay_of_neg ω) t, ?_⟩, ?_⟩
  · obtain ⟨s, -, hst, hs⟩ := (L.admissible ω h0).exists_le (zero_le (a := t))
      fun s hs ↦ absurd hs not_lt_zero
    exact hs.trans ((le_abs_self _).trans (hS s (hst.trans ht)))
  · rw [mul_add, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hω u hu.2) (Real.exp_pos _).le

private lemma measurable_sub (hWa : StronglyAdapted 𝓕 W) (s t : ℝ≥0) :
    Measurable fun ω ↦ M.freeSurplus x (W · ω) t - L.pay ω s :=
  ((measurable_freeSurplus hWa le_rfl).mono (𝓕.le t) le_rfl).sub
    ((L.adapted s).mono (𝓕.le s) le_rfl)

private lemma integrable_comp (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    {G : ℝ → ℝ} (hG : M.HasGrowth G) (s t : ℝ≥0) :
    Integrable (fun ω ↦ G (M.freeSurplus x (W · ω) t - L.pay ω s)) P := by
  obtain ⟨H, hH, h⟩ := L.exists_envelope hW hWc (max s t)
  obtain ⟨hGm, K, hK, hGK⟩ := hG
  refine (hH.const_mul K).mono'
    (hGm.comp (L.measurable_sub hW.stronglyAdapted s t)).aestronglyMeasurable ?_
  filter_upwards [h] with ω ⟨_, S, hS, h1, h2, h3⟩
  have hz : |M.freeSurplus x (W · ω) t - L.pay ω s| ≤ 2 * S := by
    have a1 := abs_le.1 (h1 t (le_max_right _ _))
    have a2 := h2 s (le_max_left _ _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (hGK _ _ hz).trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans h3) hK)
  nlinarith [mul_nonneg M.sub_root_pos.le hS]

private lemma integrable_pay (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (t : ℝ≥0) : Integrable (fun ω ↦ L.pay ω t) P := by
  obtain ⟨H, hH, h⟩ := L.exists_envelope hW hWc t
  obtain ⟨K, hK, hKb⟩ := M.exists_abs_le
  refine (hH.const_mul K).mono' ((L.adapted t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ?_
  filter_upwards [h] with ω ⟨_, S, hS, _, h2, h3⟩
  rw [Real.norm_of_nonneg (h2 t le_rfl).1]
  refine ((h2 t le_rfl).2.trans (hKb S 0 (by simpa using hS)).2.2.2).trans
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans h3) hK)
  nlinarith [mul_nonneg M.sub_root_pos.le hS]

/-- For a root `r` of `σ²r²/2 + μr = α`, the process `e^{-αt + rY_t}` is a martingale. -/
private lemma setIntegral_exp_step (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) {r : ℝ}
    (hr : M.vol ^ 2 * r ^ 2 / 2 + M.drift * r = M.discount)
    (hr' : |r| ≤ M.posRoot - M.negRoot) {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    Real.exp (-(M.discount * t))
        * ∫ ω in B, Real.exp (r * (M.freeSurplus x (W · ω) t - L.pay ω s)) ∂P
      = Real.exp (-(M.discount * s))
        * ∫ ω in B, Real.exp (r * (M.freeSurplus x (W · ω) s - L.pay ω s)) ∂P := by
  have e (u : ℝ≥0) (ω : Ω) : Real.exp (-(M.discount * u))
      * Real.exp (r * (M.freeSurplus x (W · ω) u - L.pay ω s))
      = Real.exp (r * (x - L.pay ω s))
        * Real.exp (r * M.vol * W u ω - (r * M.vol) ^ 2 * u / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, freeSurplus, ← hr]
    ring_nf
  rw [← integral_const_mul, ← integral_const_mul]
  simp only [e]
  have hN := hW.waldExponential_isMartingale (r * M.vol)
  have hi := ((L.integrable_comp hW hWc (hasGrowth_exp hr') s t).const_mul
    (Real.exp (-(M.discount * t)))).congr (.of_forall (e t))
  refine (setIntegral_condExp (𝓕.le s) hi hB).symm.trans (setIntegral_congr_ae (𝓕.le s _ hB) ?_)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left
    (((L.adapted s).const_sub x).const_mul r).exp.stronglyMeasurable hi (hN.integrable t),
    hN.condExp_ae_eq hst] with ω h1 h2 _
  exact h1.trans (congrArg (_ * ·) h2)

/-- `e^{-αt}F(Y_t - d)` is a martingale from time `s` on, if `d` is known at time `s`. -/
private lemma setIntegral_innerValue_step (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    Real.exp (-(M.discount * t))
        * ∫ ω in B, M.innerValue (M.freeSurplus x (W · ω) t - L.pay ω s) ∂P
      = Real.exp (-(M.discount * s))
        * ∫ ω in B, M.innerValue (M.freeSurplus x (W · ω) s - L.pay ω s) ∂P := by
  have h1 := L.setIntegral_exp_step hW hWc M.posRoot_eq abs_posRoot_le hst hB
  have h2 := L.setIntegral_exp_step hW hWc M.negRoot_eq abs_negRoot_le hst hB
  have e (u : ℝ≥0) : ∫ ω in B, M.innerValue (M.freeSurplus x (W · ω) u - L.pay ω s) ∂P
      = ((∫ ω in B, Real.exp (M.posRoot * (M.freeSurplus x (W · ω) u - L.pay ω s)) ∂P)
        - ∫ ω in B, Real.exp (M.negRoot * (M.freeSurplus x (W · ω) u - L.pay ω s)) ∂P)
          / M.innerDenom := by
    have h (z : ℝ) : M.innerValue z
        = (Real.exp (M.posRoot * z) - Real.exp (M.negRoot * z)) / M.innerDenom := rfl
    simp only [h]
    rw [integral_div, integral_sub
      (L.integrable_comp hW hWc (hasGrowth_exp abs_posRoot_le) s u).integrableOn
      (L.integrable_comp hW hWc (hasGrowth_exp abs_negRoot_le) s u).integrableOn]
  rw [e, e, ← mul_div_assoc, ← mul_div_assoc, mul_sub, mul_sub, h1, h2]

/-- `e^{-αt}V(Y_t - d)` is a supermartingale from time `s` on, if `d` is known at time `s`. -/
private lemma setIntegral_barrierValue_step (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    Real.exp (-(M.discount * t))
        * ∫ ω in B, M.barrierValue (M.freeSurplus x (W · ω) t - L.pay ω s) ∂P
      ≤ Real.exp (-(M.discount * s))
        * ∫ ω in B, M.barrierValue (M.freeSurplus x (W · ω) s - L.pay ω s) ∂P := by
  have hWa := hW.stronglyAdapted
  set C : Set Ω := {ω | M.freeSurplus x (W · ω) s - L.pay ω s ≤ M.barrier}
  have hC : MeasurableSet[𝓕 s] C :=
    ((measurable_freeSurplus hWa le_rfl).sub (L.adapted s)) measurableSet_Iic
  have hi (u : ℝ≥0) := (L.integrable_comp hW hWc hasGrowth_barrierValue s u)
  have hBC := hB.inter hC
  have hBC' : MeasurableSet[𝓕 s] (B \ C) := hB.diff hC
  have hYi (u : ℝ≥0) : Integrable (fun ω ↦ M.freeSurplus x (W · ω) u - L.pay ω s) P := by
    have h1 : Integrable (fun ω ↦ M.freeSurplus x (W · ω) u) P :=
      (integrable_const (x + M.drift * u)).add
        ((hW.toIsPreBrownianReal.integrable_eval u).const_mul M.vol)
    exact h1.sub (L.integrable_pay hW hWc s)
  rw [← integral_inter_add_sdiff (𝓕.le s _ hC) (hi t).integrableOn,
    ← integral_inter_add_sdiff (𝓕.le s _ hC) (hi s).integrableOn, mul_add, mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ Real.exp (-(M.discount * t))
          * ∫ ω in B ∩ C, M.innerValue (M.freeSurplus x (W · ω) t - L.pay ω s) ∂P :=
        mul_le_mul_of_nonneg_left (setIntegral_mono (hi t).integrableOn
          (L.integrable_comp hW hWc hasGrowth_innerValue s t).integrableOn
          fun ω ↦ M.barrierValue_le_innerValue _) (Real.exp_pos _).le
      _ = _ := L.setIntegral_innerValue_step hW hWc hst hBC
      _ = _ := by
        congr 1
        refine setIntegral_congr_fun (𝓕.le s _ hBC) fun ω hω ↦ ?_
        exact (ite_eq_left hω.2).symm
  · set ℓ : ℝ → ℝ := fun z ↦ M.drift / M.discount + z - M.barrier with hℓ
    have hℓi (u : ℝ≥0) : Integrable (fun ω ↦ ℓ (M.freeSurplus x (W · ω) u - L.pay ω s)) P :=
      ((integrable_const (M.drift / M.discount)).add (hYi u)).sub (integrable_const M.barrier)
    have hℓs : Integrable (fun ω ↦
        ℓ (M.freeSurplus x (W · ω) s - L.pay ω s) + M.drift * (t - s)) P :=
      (hℓi s).add (integrable_const _)
    have hmart : ∫ ω in B \ C, W t ω ∂P = ∫ ω in B \ C, W s ω ∂P :=
      ((IsPreBrownianReal.isMartingale W 𝓕 P).setIntegral_eq hst hBC').symm
    have hstep : ∫ ω in B \ C, ℓ (M.freeSurplus x (W · ω) t - L.pay ω s) ∂P
        = ∫ ω in B \ C, (ℓ (M.freeSurplus x (W · ω) s - L.pay ω s) + M.drift * (t - s)) ∂P := by
      have hWi (u : ℝ≥0) : IntegrableOn (fun ω ↦ M.vol * W u ω) (B \ C) P :=
        ((hW.toIsPreBrownianReal.integrable_eval u).const_mul M.vol).integrableOn
      rw [← sub_eq_zero, ← integral_sub (hℓi t).integrableOn hℓs.integrableOn]
      have h (ω : Ω) : ℓ (M.freeSurplus x (W · ω) t - L.pay ω s)
          - (ℓ (M.freeSurplus x (W · ω) s - L.pay ω s) + M.drift * (t - s))
          = M.vol * W t ω - M.vol * W s ω := by
        simp only [hℓ, freeSurplus]; ring
      simp only [h]
      rw [integral_sub (hWi t) (hWi s), integral_const_mul, integral_const_mul, hmart, sub_self]
    calc _ ≤ Real.exp (-(M.discount * t))
          * ∫ ω in B \ C, ℓ (M.freeSurplus x (W · ω) t - L.pay ω s) ∂P :=
        mul_le_mul_of_nonneg_left (setIntegral_mono (hi t).integrableOn (hℓi t).integrableOn
          fun ω ↦ M.barrierValue_le_line _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [hstep, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_mono_on (hℓs.const_mul _).integrableOn
          ((hi s).const_mul _).integrableOn (𝓕.le s _ hBC') fun ω hω ↦ ?_
        have hgt : M.barrier < M.freeSurplus x (W · ω) s - L.pay ω s := not_le.1 hω.2
        rw [barrierValue, ite_eq_right (not_le.2 hgt)]
        have hα := M.discount_pos
        have hlow : M.drift / M.discount ≤ ℓ (M.freeSurplus x (W · ω) s - L.pay ω s) := by
          simp only [hℓ]; linarith
        have hst' : (0 : ℝ) ≤ t - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
        rw [show Real.exp (-(M.discount * s))
          = Real.exp (-(M.discount * t)) * Real.exp (M.discount * (t - s)) by
            rw [← Real.exp_add]; ring_nf, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hq : 0 ≤ ℓ (M.freeSurplus x (W · ω) s - L.pay ω s) :=
          (div_pos M.drift_pos hα).le.trans hlow
        have a1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (M.discount * (t - s))) hq
        have a2 := mul_le_mul_of_nonneg_left hlow (mul_nonneg hα.le hst')
        have a3 : M.discount * (t - s) * (M.drift / M.discount) = M.drift * (t - s) := by
          field_simp
        change _ ≤ _ * ℓ (M.freeSurplus x (W · ω) s - L.pay ω s)
        linarith

/-! ### The telescoping sum -/

/-- What is lost over the grid, if the surplus is valued by `G` until the events `A`: the discounted
sum of `1_{A_i} G(Y_{i+1} - D_i) - 1_{A_{i+1}} G(Y_{i+1} - D_{i+1}) - (D_{i+1} - D_i)`. -/
private noncomputable def defect (G : ℝ → ℝ) (A : ℕ → Set Ω) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), Real.exp (-(M.discount * grid T n (i + 1))) *
    ((A i).indicator (fun ω ↦ G (M.freeSurplus x (W · ω) (grid T n (i + 1))
        - L.pay ω (grid T n i))) ω
      - (A (i + 1)).indicator (fun ω ↦ G (M.freeSurplus x (W · ω) (grid T n (i + 1))
        - L.pay ω (grid T n (i + 1)))) ω
      - (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)))

private lemma integral_gridSum (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) {G : ℝ → ℝ} (hG : M.HasGrowth G) {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (T : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ M.gridSum (L.pay ω) T n) P ∧ Integrable (L.defect G A T n) P ∧
    ∫ ω, M.gridSum (L.pay ω) T n ∂P
      = ∫ ω in A 0, G (M.freeSurplus x (W · ω) 0 - L.pay ω 0) ∂P
        - Real.exp (-(M.discount * T))
          * ∫ ω in A (n + 1), G (M.freeSurplus x (W · ω) T - L.pay ω T) ∂P
        - ∫ ω, L.defect G A T n ω ∂P
        + ∑ i ∈ Finset.range (n + 1), (Real.exp (-(M.discount * grid T n (i + 1)))
            * ∫ ω in A i, G (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n i)) ∂P
          - Real.exp (-(M.discount * grid T n i))
            * ∫ ω in A i, G (M.freeSurplus x (W · ω) (grid T n i) - L.pay ω (grid T n i)) ∂P) := by
  have hI (i j : ℕ) := L.integrable_comp hW hWc hG (grid T n i) (grid T n j)
  have hi1 (i : ℕ) := (hI i (i + 1)).indicator (hA i)
  have hi2 (i : ℕ) := (hI (i + 1) (i + 1)).indicator (hA (i + 1))
  have hd (i : ℕ) : Integrable (fun ω ↦ L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)) P :=
    (L.integrable_pay hW hWc _).sub (L.integrable_pay hW hWc _)
  have hr (i : ℕ) : Integrable (fun ω ↦
      (A i).indicator (fun ω ↦ G (M.freeSurplus x (W · ω) (grid T n (i + 1))
        - L.pay ω (grid T n i))) ω
      - (A (i + 1)).indicator (fun ω ↦ G (M.freeSurplus x (W · ω) (grid T n (i + 1))
        - L.pay ω (grid T n (i + 1)))) ω
      - (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i))) P :=
    ((hi1 i).sub (hi2 i)).sub (hd i)
  have hs : Integrable (fun ω ↦ M.gridSum (L.pay ω) T n) P :=
    integrable_finsetSum _ fun i _ ↦ (hd i).const_mul _
  have hq : Integrable (L.defect G A T n) P :=
    integrable_finsetSum _ fun i _ ↦ (hr i).const_mul _
  refine ⟨hs, hq, ?_⟩
  set a : ℕ → ℝ := fun i ↦ Real.exp (-(M.discount * grid T n i))
    * ∫ ω in A i, G (M.freeSurplus x (W · ω) (grid T n i) - L.pay ω (grid T n i)) ∂P with ha
  set g : ℕ → ℝ := fun i ↦ Real.exp (-(M.discount * grid T n (i + 1)))
    * ∫ ω in A i, G (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n i)) ∂P
  set p : ℕ → ℝ := fun i ↦ Real.exp (-(M.discount * grid T n (i + 1)))
    * ∫ ω, (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)) ∂P
  have e1 : ∫ ω, M.gridSum (L.pay ω) T n ∂P = ∑ i ∈ Finset.range (n + 1), p i := by
    unfold gridSum
    rw [integral_finsetSum _ fun i _ ↦ (hd i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have e2 : ∫ ω, L.defect G A T n ω ∂P
      = ∑ i ∈ Finset.range (n + 1), (g i - a (i + 1) - p i) := by
    unfold defect
    rw [integral_finsetSum _ fun i _ ↦ (hr i).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    have h1 := integral_sub ((hi1 i).sub (hi2 i)) (hd i)
    have h2 := integral_sub (hi1 i) (hi2 i)
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_indicator (hA i), integral_indicator (hA (i + 1)), mul_sub, mul_sub]
  have e3 : a 0 = ∫ ω in A 0, G (M.freeSurplus x (W · ω) 0 - L.pay ω 0) ∂P := by
    simp [ha, unifPart_zero]
  have e4 : a (n + 1) = Real.exp (-(M.discount * T))
      * ∫ ω in A (n + 1), G (M.freeSurplus x (W · ω) T - L.pay ω T) ∂P := by
    simp only [ha, unifPart_self _ n.add_one_ne_zero]
  have h5 := Finset.sum_range_sub a (n + 1)
  rw [e1, e2, ← e3, ← e4]
  simp only [Finset.sum_sub_distrib] at h5 ⊢
  linarith

end Strategy

/-- Random variables that are small when the path moves little over the steps of the grid have
positive parts that tend to `0` in mean. -/
private lemma tendsto_integral_max (hWc : ∀ ω, Continuous (W · ω))
    {T : ℝ≥0} {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) P) {H : Ω → ℝ} (hH : Integrable H P)
    (h : ∀ᵐ ω ∂P, ∃ φ : ℝ → ℝ, ContinuousAt φ 0 ∧ φ 0 = 0 ∧
      (∀ n w, 0 ≤ w → MovesAtMost (M.freeSurplus x (W · ω)) T n w → f n ω ≤ φ w) ∧
      ∃ w, 0 ≤ w ∧ (∀ n, MovesAtMost (M.freeSurplus x (W · ω)) T n w) ∧ φ w ≤ H ω) :
    Tendsto (fun n ↦ ∫ ω, max (f n ω) 0 ∂P) atTop (𝓝 0) := by
  have key := tendsto_integral_of_dominated_convergence (F := fun n ω ↦ max (f n ω) 0)
    (f := fun _ ↦ (0 : ℝ)) (μ := P) (fun ω ↦ |H ω|)
    (fun n ↦ (hf n).pos_part.aestronglyMeasurable) hH.abs ?_ ?_
  · simpa using key
  · intro n
    filter_upwards [h] with ω ⟨φ, _, _, h1, w, hw, h2, h3⟩
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((h1 n w hw (h2 n)).trans (h3.trans (le_abs_self _))) (abs_nonneg _)
  · filter_upwards [h] with ω ⟨φ, hc, h0, h1, _⟩
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (le_max_right _ _),
      fun ε hε ↦ ?_⟩
    have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), φ w < ε ∧ 0 < w :=
      ((hc.eventually (gt_mem_nhds (h0.trans_lt hε))).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin
    obtain ⟨w, hw, hw0⟩ := hev.exists
    filter_upwards [eventually_grid_abs_sub_le (continuous_freeSurplus (hWc ω)) T hw0] with n hn
    exact max_lt ((h1 n w hw0.le hn).trans_lt hw) hε

private lemma exp_discount_le_one (t : ℝ≥0) : Real.exp (-(M.discount * t)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg M.discount_pos.le t.coe_nonneg))

/-! ### No strategy is worth more -/

namespace Strategy

variable (L : M.Strategy 𝓕 W x)

/-- No ruin by the `i`-th time of the grid. -/
private def alive (T : ℝ≥0) (n i : ℕ) : Set Ω := {ω | ∀ s ≤ grid T n i, 0 ≤ L.surplus s ω}

private lemma neg_defect_le {ω : Ω} (h0 : W 0 ω = 0) {T : ℝ≥0} {n : ℕ} {w : ℝ} (hw0 : 0 ≤ w)
    (hw : MovesAtMost (M.freeSurplus x (W · ω)) T n w) :
    -L.defect M.barrierValue (L.alive T n) T n ω ≤ -M.innerValue (-w) := by
  have hV : M.barrierValue (-w) = M.innerValue (-w) :=
    ite_eq_left (show -w ≤ M.barrier by linarith [M.barrier_pos])
  have hV0 : M.barrierValue (-w) ≤ 0 := by
    rw [hV, ← M.innerValue_zero]; exact M.monotone_innerValue (by linarith)
  have hmono {u a : ℝ} (h : u ≤ a) : M.barrierValue u ≤ M.barrierValue a := by
    linarith [M.sub_le_barrierValue_sub h]
  set c := M.barrierValue (-w)
  rw [← hV, neg_le_neg_iff]
  have hsum := Finset.sum_range_sub' (fun i ↦ (L.alive T n i).indicator (fun _ ↦ c) ω) (n + 1)
  have hends : c ≤ (L.alive T n 0).indicator (fun _ ↦ c) ω
      - (L.alive T n (n + 1)).indicator (fun _ ↦ c) ω := by
    by_cases h1 : ω ∈ L.alive T n 0 <;> by_cases h2 : ω ∈ L.alive T n (n + 1) <;>
      simp [h1, h2, hV0]
  rw [← hsum] at hends
  refine hends.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hg := unifPart_mono T (n + 1) i.le_succ
  have he := Real.exp_pos (-(M.discount * grid T n (i + 1)))
  have he1 := M.exp_discount_le_one (grid T n (i + 1))
  have hadm := L.admissible ω h0
  have hD : L.pay ω (grid T n i) ≤ L.pay ω (grid T n (i + 1)) :=
    (L.pay ω).mono (NNReal.coe_le_coe.2 hg)
  by_cases hi1 : ω ∈ L.alive T n i
  · obtain ⟨s, hs1, hs2, hs⟩ := hadm.exists_le hg fun s hs ↦ hi1 s hs.le
    have hx := (abs_le.1 (hw i hin (grid T n (i + 1)) s ⟨hg, le_rfl⟩ ⟨hs1, hs2⟩)).1
    have h2 := M.sub_le_barrierValue_sub (sub_le_sub_left hD
      (M.freeSurplus x (W · ω) (grid T n (i + 1))))
    have h3 : c ≤ M.barrierValue (M.freeSurplus x (W · ω) (grid T n (i + 1))
        - L.pay ω (grid T n (i + 1))) := hmono (by linarith)
    by_cases hi2 : ω ∈ L.alive T n (i + 1)
    · simp only [indicator_of_mem hi1, indicator_of_mem hi2, sub_self]
      exact mul_nonneg he.le (by linarith)
    · simp only [indicator_of_mem hi1, indicator_of_notMem hi2, sub_zero]
      calc c ≤ Real.exp (-(M.discount * grid T n (i + 1))) * c := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he.le
  · have hi2 : ω ∉ L.alive T n (i + 1) := fun h ↦ hi1 fun s hs ↦ h s (hs.trans hg)
    obtain ⟨s, hs, hneg⟩ : ∃ s ≤ grid T n i, L.surplus s ω < 0 := by
      simpa [alive] using hi1
    have h1 := hadm.frozen s _ hs hneg
    have h2 := hadm.frozen s _ (hs.trans hg) hneg
    simp only [indicator_of_notMem hi1, indicator_of_notMem hi2, h1, h2, sub_self, mul_zero,
      le_refl]

/-- The dividends up to a fixed time are a random variable. -/
private lemma measurable_setLIntegral (T : ℝ) : Measurable fun ω ↦
    ∫⁻ s in Iic T, ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure := by
  have := isProbabilityMeasure_expMeasure M.discount_pos
  simp_rw [setLIntegral_exp_stieltjes M.discount_pos _ (L.pay_of_neg _)]
  have hm (t : ℝ) : Measurable fun ω ↦ L.pay ω t := by
    rcases lt_or_ge t 0 with ht | ht
    · simp only [L.pay_of_neg _ t ht, measurable_const]
    · exact (L.adapted ⟨t, ht⟩).mono (𝓕.le _) le_rfl
  have h : IsStronglyProgressive (Filtration.const ℝ mΩ le_rfl) fun t ω ↦ L.pay ω t :=
    StronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun t ↦ (hm t).stronglyMeasurable)
      fun ω t ↦ ((L.pay ω).right_continuous t).mono Ioi_subset_Ici_self
  have hg : Measurable fun q : Ω × ℝ ↦ ((⟨min q.2 T, min_le_right _ _⟩ : Iic T), q.1) := by
    fun_prop
  exact Measurable.lintegral_prod_right'
    (f := fun q : Ω × ℝ ↦ ENNReal.ofReal (L.pay q.1 (min q.2 T)))
    ((h T).comp_measurable hg).measurable.ennreal_ofReal

variable [IsProbabilityMeasure P]

private lemma lintegral_setLIntegral_le (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Iic (T : ℝ), ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure ∂P
      ≤ ENNReal.ofReal (M.barrierValue x) := by
  have hA (n i : ℕ) : MeasurableSet[𝓕 (grid T n i)] (L.alive T n i) :=
    L.measurableSet_forall_nonneg hW.stronglyAdapted hWc _
  have hI (n : ℕ) := L.integral_gridSum hW hWc hasGrowth_barrierValue
    (fun i ↦ 𝓕.le _ _ (hA n i)) T n
  obtain ⟨H, hH, hae⟩ := L.exists_envelope hW hWc T
  obtain ⟨K, hK, hKb⟩ := M.exists_abs_le
  set q : ℕ → ℝ := fun n ↦
    ∫ ω, max (-L.defect M.barrierValue (L.alive T n) T n ω) 0 ∂P
  have hq : Tendsto q atTop (𝓝 0) := by
    refine tendsto_integral_max hWc (M := M) (x := x) (T := T) (fun n ↦ (hI n).2.1.neg)
      (hH.const_mul K) ?_
    filter_upwards [hae] with ω ⟨h0, S, hS, h1, _, h3⟩
    refine ⟨fun w ↦ -M.innerValue (-w),
      (M.continuous_innerValue.comp continuous_neg).neg.continuousAt, by simp [M.innerValue_zero],
      fun n w hw0 hw ↦ L.neg_defect_le h0 hw0 hw, 2 * S, by positivity,
      movesAtMost_of_abs_le h1, ?_⟩
    have hb := (hKb (2 * S) (-(2 * S)) (by rw [abs_neg, abs_of_nonneg (by positivity)])).1
    refine (neg_le_abs _).trans (hb.trans
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans h3) hK))
    nlinarith [mul_nonneg M.sub_root_pos.le hS]
  set D₀ := ∫ ω, L.pay ω 0 ∂P
  set V₀ := ∫ ω, M.barrierValue (M.freeSurplus x (W · ω) 0 - L.pay ω 0) ∂P
  have hp0 : Integrable (fun ω ↦ L.pay ω 0) P := by
    simpa using L.integrable_pay hW hWc 0
  have hv0 : Integrable (fun ω ↦ M.barrierValue (M.freeSurplus x (W · ω) 0 - L.pay ω 0)) P := by
    simpa using L.integrable_comp hW hWc hasGrowth_barrierValue 0 0
  have hcov : ∀ᵐ ω ∂P, M.freeSurplus x (W · ω) 0 = x ∧ 0 ≤ L.pay ω 0 ∧ 0 ≤ x - L.pay ω 0 := by
    filter_upwards [hae] with ω ⟨h0, _⟩
    have hy : M.freeSurplus x (W · ω) 0 = x := by simp [freeSurplus, h0]
    refine ⟨hy, DividendModel.nonneg_of_zero_of_neg (L.pay_of_neg ω) 0, ?_⟩
    simpa [hy] using (L.admissible ω h0).covered 0 fun s hs ↦ absurd hs not_lt_zero
  have hstart : D₀ + V₀ ≤ M.barrierValue x := by
    rw [← integral_add hp0 hv0]
    refine (integral_mono_ae (hp0.add hv0) (integrable_const (M.barrierValue x)) ?_).trans_eq
      (by simp)
    filter_upwards [hcov] with ω ⟨hy, h1, _⟩
    have := M.sub_le_barrierValue_sub (sub_le_self x h1)
    simp only [Pi.add_apply, hy]
    linarith
  have hgrid (n : ℕ) : ∫ ω, M.gridSum (L.pay ω) T n ∂P ≤ V₀ + q n := by
    have h1 : ∫ ω in L.alive T n 0, M.barrierValue (M.freeSurplus x (W · ω) 0 - L.pay ω 0) ∂P
        ≤ V₀ := by
      refine setIntegral_le_integral hv0 ?_
      filter_upwards [hcov] with ω ⟨hy, _, h2⟩
      rw [hy]; exact M.barrierValue_nonneg h2
    have h2 : 0 ≤ ∫ ω in L.alive T n (n + 1),
        M.barrierValue (M.freeSurplus x (W · ω) T - L.pay ω T) ∂P :=
      setIntegral_nonneg (𝓕.le _ _ (hA n _)) fun ω hω ↦
        M.barrierValue_nonneg (hω T (unifPart_self T n.add_one_ne_zero).ge)
    have h3 : -∫ ω, L.defect M.barrierValue (L.alive T n) T n ω ∂P ≤ q n := by
      rw [← integral_neg]
      exact integral_mono (hI n).2.1.neg (hI n).2.1.neg.pos_part fun ω ↦ le_max_left _ _
    have h4 := Finset.sum_nonpos fun i (_ : i ∈ Finset.range (n + 1)) ↦ sub_nonpos.2
      (L.setIntegral_barrierValue_step hW hWc (unifPart_mono T (n + 1) i.le_succ) (hA n i))
    have h5 := mul_nonneg (Real.exp_pos (-(M.discount * T))).le h2
    linarith [(hI n).2.2]
  have hc : Tendsto (fun n : ℕ ↦ Real.exp (M.discount * (T / (n + 1)))) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ ↦ (T : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h := (Real.continuous_exp.tendsto _).comp (hl.const_mul M.discount)
    rwa [mul_zero, Real.exp_zero] at h
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (D₀ + Real.exp (M.discount * (T / (n + 1))) * (V₀ + q n))) atTop
      (𝓝 (ENNReal.ofReal (D₀ + V₀))) := by
    have := ENNReal.tendsto_ofReal ((hc.mul (hq.const_add V₀)).const_add D₀)
    simpa using this
  refine (ge_of_tendsto' hlim fun n ↦ ?_).trans (ENNReal.ofReal_le_ofReal hstart)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (L.pay ω 0
        + Real.exp (M.discount * (T / (n + 1))) * M.gridSum (L.pay ω) T n) ∂P :=
      lintegral_mono fun ω ↦ (M.setLIntegral_mem_Icc (L.pay_of_neg ω) T n).2
    _ = ENNReal.ofReal (D₀ + Real.exp (M.discount * (T / (n + 1)))
        * ∫ ω, M.gridSum (L.pay ω) T n ∂P) := by
      have hi : Integrable (fun ω ↦ L.pay ω 0
          + Real.exp (M.discount * (T / (n + 1))) * M.gridSum (L.pay ω) T n) P :=
        hp0.add ((hI n).1.const_mul _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun ω ↦ add_nonneg (DividendModel.nonneg_of_zero_of_neg (L.pay_of_neg ω) 0)
          (mul_nonneg (Real.exp_pos _).le (M.gridSum_nonneg _ _ _))),
        integral_add hp0 ((hI n).1.const_mul _), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_left (hgrid n) (Real.exp_pos (M.discount * (T / (n + 1)))).le
      linarith)

omit [IsProbabilityMeasure P] in
/-- The value as the limit of the values of the dividends up to a date. -/
private lemma value_eq_iSup_nat : L.value P = ⨆ n : ℕ, ∫⁻ ω, ∫⁻ s in Iic (n : ℝ),
    ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure ∂P := by
  have hU : ⋃ n : ℕ, Iic (n : ℝ) = univ := iUnion_eq_univ_iff.2 exists_nat_ge
  have h (ω : Ω) : ∫⁻ s, ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure
      = ⨆ n : ℕ, ∫⁻ s in Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure := by
    rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed]
    exact Monotone.directed_le fun m n h ↦ Iic_subset_Iic.2 (Nat.cast_le.2 h)
  rw [value, lintegral_congr h, lintegral_iSup (fun n ↦ L.measurable_setLIntegral n)
    fun m n hmn ω ↦ lintegral_mono_set (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))]

/-- **No strategy is worth more than the barrier formula.** -/
theorem value_le (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω)) :
    L.value P ≤ ENNReal.ofReal (M.barrierValue x) :=
  L.value_eq_iSup_nat.trans_le
    (iSup_le fun n ↦ by simpa using L.lintegral_setLIntegral_le hW hWc n)

/-- The dividend account: the dividends paid up to time `T`, each of which earns the discount rate
from its payment on. -/
noncomputable def account (L : M.Strategy 𝓕 W x) : Unit → ℝ≥0 → Ω → ℝ := fun _ T ω ↦
  Real.exp (M.discount * T)
    * ∫ s in Iic (T : ℝ), Real.exp (-(M.discount * s)) ∂(L.pay ω).measure

/-- **The value of a strategy is the value of its dividend account over a long time.** It is the
least upper bound, over the dates `T`, of the values of the contracts that pay the balance of the
account at `T`. Values are with the law of the surplus, which is not a pricing measure of a market:
the model has no traded asset. -/
theorem value_eq_iSup_account (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) :
    L.value P = ⨆ T : ℝ≥0, ENNReal.ofReal ((Contract.pay T (.obs () T)).value P
      (fun u _ ↦ Real.exp (-(M.discount * u))) L.account) := by
  have h (T : ℝ≥0) : ENNReal.ofReal ((Contract.pay T (.obs () T)).value P
      (fun u _ ↦ Real.exp (-(M.discount * u))) L.account)
      = ∫⁻ ω, ∫⁻ s in Iic (T : ℝ),
        ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure ∂P := by
    have hfin := ((L.lintegral_setLIntegral_le hW hWc T).trans_lt ENNReal.ofReal_lt_top).ne
    rw [Contract.value_pay, ← ENNReal.ofReal_toReal hfin,
      ← integral_toReal (L.measurable_setLIntegral T).aemeasurable
        (ae_lt_top (L.measurable_setLIntegral T) hfin)]
    congr 2 with ω
    simp only [Payoff.eval, scenarioAt, account]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ (Real.exp_pos _).le)
      (by fun_prop : Measurable _).aestronglyMeasurable
  simp_rw [h]
  refine le_antisymm (L.value_eq_iSup_nat.trans_le (iSup_le fun n ↦ ?_))
    (iSup_le fun T ↦ lintegral_mono fun ω ↦ setLIntegral_le_lintegral _ _)
  simpa using le_iSup (fun T : ℝ≥0 ↦ ∫⁻ ω, ∫⁻ s in Iic (T : ℝ),
    ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω).measure ∂P) n

end Strategy

/-! ### The barrier strategy -/

open ReflectedProcess Skorokhod

variable (M) in
/-- On a continuous path, the least nondecreasing payments that keep the surplus at or below the
barrier, `sup_{s ≤ t} (x + μs + σW_s - b*)⁺`. -/
noncomputable def excess (x : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  runMax (fun s ↦ M.barrier - M.freeSurplus x (W · ω) s) t

variable (M) in
/-- The first time at which the surplus after the payments `excess` is at most `0`. The surplus
is then exactly `0`, if `x ≥ 0` and the path is continuous and starts at `0`. -/
noncomputable def emptyTime (x : ℝ) (W : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ M.freeSurplus x (W · ω) t - M.excess x W t ω) (Iic 0) 0

section Path

variable {ω : Ω}

private lemma continuous_sub_freeSurplus (hω : Continuous (W · ω)) :
    Continuous fun s ↦ M.barrier - M.freeSurplus x (W · ω) s :=
  continuous_const.sub (continuous_freeSurplus hω)

lemma continuous_excess (hω : Continuous (W · ω)) : Continuous (M.excess x W · ω) :=
  continuous_runMax (continuous_sub_freeSurplus hω)

private lemma sub_le_excess (hω : Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    max (M.freeSurplus x (W · ω) s - M.barrier) 0 ≤ M.excess x W t ω := by
  have hc := (continuous_sub_freeSurplus (M := M) (x := x) hω).continuousOn (s := Icc 0 t)
  have h := le_regulator (pathOf _ t hc) ⟨s, s.coe_nonneg, NNReal.coe_le_coe.2 hst⟩
    ⟨t, t.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.2 hst)
  rw [pathOf_apply hc hst, neg_sub] at h
  rwa [excess, runMax_eq_regulator hc le_rfl]

private lemma exists_excess_eq (hω : Continuous (W · ω)) (t : ℝ≥0) :
    ∃ s ≤ t, M.excess x W t ω = max (M.freeSurplus x (W · ω) s - M.barrier) 0 := by
  have hc := (continuous_sub_freeSurplus (M := M) (x := x) hω).continuousOn (s := Icc 0 t)
  obtain ⟨⟨s, hs0, hst⟩, hs, h⟩ := regulator_attained (pathOf _ t hc) ⟨t, t.coe_nonneg, le_rfl⟩
  lift s to ℝ≥0 using hs0
  have hst' : s ≤ t := NNReal.coe_le_coe.1 hst
  refine ⟨s, hst', ?_⟩
  rw [excess, runMax_eq_regulator hc le_rfl, h, pathOf_apply hc hst', neg_sub]

private lemma excess_nonneg (hω : Continuous (W · ω)) (t : ℝ≥0) : 0 ≤ M.excess x W t ω :=
  (le_max_right _ _).trans (sub_le_excess hω le_rfl)

private lemma monotone_excess (hω : Continuous (W · ω)) : Monotone (M.excess x W · ω) :=
  fun s t hst ↦ by
    obtain ⟨u, hu, h⟩ := exists_excess_eq (M := M) (x := x) hω s
    exact h.trans_le (sub_le_excess hω (hu.trans hst))

/-- A payment is made only at the barrier. -/
private lemma exists_of_excess_lt (hω : Continuous (W · ω)) {s t : ℝ≥0}
    (h : M.excess x W s ω < M.excess x W t ω) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ M.excess x W t ω = M.freeSurplus x (W · ω) u - M.barrier := by
  obtain ⟨u, hu, hut⟩ := exists_excess_eq (M := M) (x := x) hω t
  have h0 := excess_nonneg (M := M) (x := x) hω s
  refine ⟨u, le_of_not_gt fun hus ↦ ?_, hu, ?_⟩
  · linarith [sub_le_excess (M := M) (x := x) hω hus.le]
  · rcases max_choice (M.freeSurplus x (W · ω) u - M.barrier) 0 with h' | h' <;> rw [hut, h']
    linarith

/-- The first payment is the initial surplus above the barrier. -/
lemma excess_zero (hω : Continuous (W · ω)) (h0 : W 0 ω = 0) :
    M.excess x W 0 ω = max (x - M.barrier) 0 := by
  obtain ⟨u, hu, h⟩ := exists_excess_eq (M := M) (x := x) hω 0
  rw [h, nonpos_iff_eq_zero.1 hu]
  simp [freeSurplus, h0]

private lemma emptyTime_le_iff (hω : Continuous (W · ω)) (t : ℝ≥0) :
    M.emptyTime x W ω ≤ t ↔ ∃ s ≤ t, M.freeSurplus x (W · ω) s - M.excess x W s ω ≤ 0 :=
  (hittingAfter_le_iff_of_isClosed
    (X := fun t ω ↦ M.freeSurplus x (W · ω) t - M.excess x W t ω) isClosed_Iic
    ((continuous_freeSurplus hω).sub (continuous_excess hω)) 0 t).trans (by simp)

/-- Until the surplus is `0` it is nonnegative. -/
private lemma excess_le_freeSurplus (hx : 0 ≤ x) (hω : Continuous (W · ω)) (h0 : W 0 ω = 0)
    {t : ℝ≥0} (ht : t ≤ M.emptyTime x W ω) :
    0 ≤ M.freeSurplus x (W · ω) t - M.excess x W t ω := by
  have hstart : 0 ≤ M.freeSurplus x (W · ω) 0 - M.excess x W 0 ω := by
    rw [excess_zero hω h0, sub_nonneg]
    have : M.freeSurplus x (W · ω) 0 = x := by simp [freeSurplus, h0]
    rw [this]
    exact max_le (by linarith [M.barrier_pos]) hx
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le (a := t))
    ((continuous_freeSurplus (M := M) (x := x) hω).sub (continuous_excess hω)).continuousOn
    ⟨hneg.le, hstart⟩
  have hst : s < t := hs.2.lt_of_ne fun h ↦ by rw [h] at hs0; exact hneg.ne hs0
  have := (emptyTime_le_iff hω s).2 ⟨s, le_rfl, hs0.le⟩
  exact (ht.trans this).not_gt (WithTop.coe_lt_coe.2 hst)

end Path

/-- The first time at which the surplus is `0` is a stopping time. -/
private lemma isStoppingTime_emptyTime (hWa : StronglyAdapted 𝓕 W)
    (hWc : ∀ ω, Continuous (W · ω)) :
    StronglyAdapted 𝓕 (M.excess x W) ∧ IsStoppingTime 𝓕 (M.emptyTime x W) := by
  have hYa : StronglyAdapted 𝓕 fun t ω ↦ M.freeSurplus x (W · ω) t := fun t ↦
    (measurable_freeSurplus hWa le_rfl).stronglyMeasurable
  have hEa : StronglyAdapted 𝓕 (M.excess x W) :=
    stronglyAdapted_runMax fun t ↦ stronglyMeasurable_const.sub (hYa t)
  exact ⟨hEa, isStoppingTime_hittingAfter_of_isClosed (fun t ↦ ((hYa t).sub (hEa t)).measurable)
    (fun ω ↦ (continuous_freeSurplus (hWc ω)).sub (continuous_excess (hWc ω))) isClosed_Iic⟩

variable (M) in
/-- The payments of the barrier strategy along one path: the excess over the barrier, until the
surplus is `0`. -/
noncomputable def barrierPay (x : ℝ) {ω : Ω} (hω : Continuous (W · ω)) : StieltjesFunction ℝ where
  toFun t := if t < 0 then 0 else stoppedProcess (M.excess x W) (M.emptyTime x W) t.toNNReal ω
  mono' s t hst := by
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · exact excess_nonneg hω _
    · exact absurd (hst.trans_lt h2) h1
    · refine monotone_excess hω (WithTop.untopA_mono ?_ ?_)
      · exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      · exact min_le_min_right _ (WithTop.coe_le_coe.2 (Real.toNNReal_le_toNNReal hst))
  right_continuous' t := by
    rcases lt_or_ge t 0 with ht | ht
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_left ht)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with v hv
      exact ite_eq_left (show v < 0 from hv)
    · exact (((continuous_excess hω).stoppedProcess _).comp
        continuous_real_toNNReal).continuousWithinAt.congr
        (fun v hv ↦ ite_eq_right (not_lt.2 (ht.trans hv))) (ite_eq_right (not_lt.2 ht))

lemma barrierPay_apply {ω : Ω} (hω : Continuous (W · ω)) (t : ℝ≥0) :
    M.barrierPay x hω t = stoppedProcess (M.excess x W) (M.emptyTime x W) t ω := by
  change (if (t : ℝ) < 0 then 0
    else stoppedProcess (M.excess x W) (M.emptyTime x W) (t : ℝ).toNNReal ω) = _
  rw [ite_eq_right (not_lt.2 t.coe_nonneg), Real.toNNReal_coe]

/-- **The barrier strategy**: pay the excess over the barrier, until the surplus is `0`. -/
noncomputable def barrierStrategy (hx : 0 ≤ x) (hWa : StronglyAdapted 𝓕 W)
    (hWc : ∀ ω, Continuous (W · ω)) : M.Strategy 𝓕 W x where
  pay ω := M.barrierPay x (hWc ω)
  pay_of_neg _ _ ht := ite_eq_left ht
  adapted t := by
    have h := isStoppingTime_emptyTime (M := M) (x := x) hWa hWc
    simpa only [barrierPay_apply] using
      (h.1.stoppedProcess (fun ω ↦ continuous_excess (hWc ω)) h.2 t).measurable
  admissible ω h0 := by
    have hbefore {t : ℝ≥0} (ht : t ≤ M.emptyTime x W ω) :
        0 ≤ M.freeSurplus x (W · ω) t - M.barrierPay x (hWc ω) t := by
      rw [barrierPay_apply, stoppedProcess_eq_of_le ht]
      exact excess_le_freeSurplus hx (hWc ω) h0 ht
    constructor
    · intro t ht
      rcases le_or_gt (t : WithTop ℝ≥0) (M.emptyTime x W ω) with h | h
      · exact hbefore h
      have ht0 : (0 : ℝ≥0) < t := WithTop.coe_lt_coe.1 (lt_of_le_of_lt zero_le h)
      have hc : Continuous fun t : ℝ≥0 ↦
          M.freeSurplus x (W · ω) t - M.barrierPay x (hWc ω) t := by
        simp only [barrierPay_apply]
        exact (continuous_freeSurplus (hWc ω)).sub ((continuous_excess (hWc ω)).stoppedProcess _)
      have hmem : t ∈ closure (Iio t) := by
        rw [closure_Iio' (a := t) ⟨0, ht0⟩]; exact le_refl t
      exact closure_minimal (fun s hs ↦ ht s hs) (isClosed_Ici.preimage hc) hmem
    · intro s t hst hs
      have h : M.emptyTime x W ω ≤ s := by
        by_contra h
        exact (hbefore (not_le.1 h).le).not_gt hs
      rw [barrierPay_apply, barrierPay_apply, stoppedProcess_eq_of_ge h,
        stoppedProcess_eq_of_ge (h.trans (WithTop.coe_le_coe.2 hst))]

section Barrier

variable (hx : 0 ≤ x) (hWa : StronglyAdapted 𝓕 W) (hWc : ∀ ω, Continuous (W · ω))

/-- The barrier strategy pays the excess over the barrier, and stops when the surplus is `0`. -/
lemma barrierStrategy_pay (t : ℝ≥0) (ω : Ω) : (barrierStrategy (M := M) hx hWa hWc).pay ω t
    = stoppedProcess (M.excess x W) (M.emptyTime x W) t ω :=
  barrierPay_apply (hWc ω) t

/-- Until the surplus is `0`, the barrier strategy keeps it between `0` and the barrier, on every
path that starts at `0`. Almost every path of a Brownian motion does. -/
theorem surplus_barrierStrategy_mem_Icc {t : ℝ≥0} {ω : Ω} (h0 : W 0 ω = 0)
    (ht : t ≤ M.emptyTime x W ω) :
    (barrierStrategy (M := M) hx hWa hWc).surplus t ω ∈ Icc 0 M.barrier := by
  rw [Strategy.surplus, barrierStrategy_pay, stoppedProcess_eq_of_le ht]
  refine ⟨excess_le_freeSurplus hx (hWc ω) h0 ht, ?_⟩
  linarith [(le_max_left _ _).trans (sub_le_excess (M := M) (x := x) (hWc ω) (le_refl t))]

/-- The surplus is not yet `0` at the `i`-th time of the grid. -/
private def running (M : BrownianDividendModel) (x : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n i : ℕ) :
    Set Ω := {ω | grid T n i < M.emptyTime x W ω}

private lemma one_le_slopeBound {w : ℝ} (hw : 0 ≤ w) : 1 ≤ M.slopeBound w :=
  (M.one_le_innerSlope M.barrier).trans (M.slope_le (by linarith) (by linarith))

private lemma defect_le {ω : Ω} {T : ℝ≥0} {n : ℕ} {w S : ℝ} (hw0 : 0 ≤ w)
    (hw : MovesAtMost (M.freeSurplus x (W · ω)) T n w)
    (hS : (barrierStrategy (M := M) hx hWa hWc).pay ω T ≤ S) :
    (barrierStrategy (M := M) hx hWa hWc).defect M.innerValue (running M x W T n) T n ω
      ≤ (M.slopeBound w - 1) * S + M.innerValue w := by
  set L := barrierStrategy (M := M) hx hWa hWc
  have hF0 : 0 ≤ M.innerValue w := by
    rw [← M.innerValue_zero]; exact M.monotone_innerValue hw0
  have hσ : 0 ≤ M.slopeBound w - 1 := sub_nonneg.2 (one_le_slopeBound hw0)
  have hpay (t : ℝ≥0) : L.pay ω t = stoppedProcess (M.excess x W) (M.emptyTime x W) t ω :=
    barrierStrategy_pay hx hWa hWc t ω
  set c := M.innerValue w
  have key (i : ℕ) (hin : i ≤ n) : Real.exp (-(M.discount * grid T n (i + 1))) *
      ((running M x W T n i).indicator (fun ω ↦ M.innerValue
          (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n i))) ω
        - (running M x W T n (i + 1)).indicator (fun ω ↦ M.innerValue
          (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n (i + 1)))) ω
        - (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)))
      ≤ (M.slopeBound w - 1) * (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i))
        + ((running M x W T n i).indicator (fun _ ↦ c) ω
          - (running M x W T n (i + 1)).indicator (fun _ ↦ c) ω) := by
    have hg := unifPart_mono T (n + 1) i.le_succ
    have he := Real.exp_pos (-(M.discount * grid T n (i + 1)))
    have he1 := M.exp_discount_le_one (grid T n (i + 1))
    have hD : L.pay ω (grid T n i) ≤ L.pay ω (grid T n (i + 1)) :=
      (L.pay ω).mono (NNReal.coe_le_coe.2 hg)
    by_cases hi1 : ω ∈ running M x W T n i
    swap
    · have hi2 : ω ∉ running M x W T n (i + 1) := fun h ↦
        hi1 ((WithTop.coe_le_coe.2 hg).trans_lt h)
      have h1 : M.emptyTime x W ω ≤ grid T n i := not_lt.1 hi1
      have h2 : L.pay ω (grid T n (i + 1)) = L.pay ω (grid T n i) := by
        rw [hpay, hpay, stoppedProcess_eq_of_ge h1,
          stoppedProcess_eq_of_ge (h1.trans (WithTop.coe_le_coe.2 hg))]
      simp only [indicator_of_notMem hi1, indicator_of_notMem hi2, h2, sub_self, mul_zero,
        add_zero, le_refl]
    have hDi : L.pay ω (grid T n i) = M.excess x W (grid T n i) ω := by
      rw [hpay, stoppedProcess_eq_of_le (le_of_lt hi1)]
    obtain ⟨v, hv1, hv2, hDv, hv3⟩ : ∃ v, grid T n i ≤ v ∧ v ≤ grid T n (i + 1) ∧
        L.pay ω (grid T n (i + 1)) = M.excess x W v ω ∧ (ω ∉ running M x W T n (i + 1) →
          M.freeSurplus x (W · ω) v ≤ M.excess x W v ω) := by
      by_cases hi2 : ω ∈ running M x W T n (i + 1)
      · exact ⟨_, hg, le_rfl, by rw [hpay, stoppedProcess_eq_of_le (le_of_lt hi2)],
          fun h ↦ absurd hi2 h⟩
      · have h1 : M.emptyTime x W ω ≤ grid T n (i + 1) := not_lt.1 hi2
        have h2 : M.emptyTime x W ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h1
        have h3 : ((M.emptyTime x W ω).untopA : WithTop ℝ≥0) = M.emptyTime x W ω := by
          rw [WithTop.untopA_eq_untop h2, WithTop.coe_untop]
        refine ⟨(M.emptyTime x W ω).untopA, ?_, ?_, by rw [hpay, stoppedProcess_eq_of_ge h1],
          fun _ ↦ ?_⟩
        · exact WithTop.coe_le_coe.1 (h3.symm ▸ le_of_lt hi1)
        · exact WithTop.coe_le_coe.1 (h3.symm ▸ h1)
        · obtain ⟨s, hs, hs0⟩ := (emptyTime_le_iff (hWc ω) _).1 h3.ge
          have h4 := (emptyTime_le_iff (hWc ω) s).2 ⟨s, le_rfl, hs0⟩
          have h5 : (M.emptyTime x W ω).untopA = s :=
            le_antisymm (WithTop.coe_le_coe.1 (h3.symm ▸ h4)) hs
          rw [h5]; linarith
    have hm (s : ℝ≥0) (h1 : grid T n i ≤ s) (h2 : s ≤ grid T n (i + 1)) :=
      abs_le.1 (hw i hin (grid T n (i + 1)) s ⟨hg, le_rfl⟩ ⟨h1, h2⟩)
    have hstep : M.innerValue (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n i))
        - M.innerValue (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n (i + 1)))
        ≤ M.slopeBound w * (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)) := by
      rcases hD.eq_or_lt with h | h
      · rw [h]; simp
      · rw [hDi, hDv] at h
        obtain ⟨u, hu1, hu2, hu⟩ := exists_of_excess_lt (hWc ω) h
        have h1 := hm u hu1 (hu2.trans hv2)
        have h2 := hm _ le_rfl hg
        have h3 := (le_max_left _ _).trans
          (sub_le_excess (M := M) (x := x) (hWc ω) (le_refl (grid T n i)))
        refine (M.innerValue_sub_le (sub_le_sub_left hD _) fun z hz1 hz2 ↦
          M.slope_le ?_ ?_).trans_eq (by ring)
        · rw [hDv, hu] at hz1; linarith
        · rw [hDi] at hz2; linarith
    have hd0 : 0 ≤ (M.slopeBound w - 1)
        * (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)) := mul_nonneg hσ (sub_nonneg.2 hD)
    by_cases hi2 : ω ∈ running M x W T n (i + 1)
    · simp only [indicator_of_mem hi1, indicator_of_mem hi2, sub_self, add_zero]
      refine (mul_le_mul_of_nonneg_left (b := _) (c := (M.slopeBound w - 1)
        * (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i))) (by linarith) he.le).trans ?_
      exact mul_le_of_le_one_left hd0 he1
    · simp only [indicator_of_mem hi1, indicator_of_notMem hi2, sub_zero]
      have h4 : M.innerValue (M.freeSurplus x (W · ω) (grid T n (i + 1))
          - L.pay ω (grid T n (i + 1))) ≤ c := M.monotone_innerValue (by
        rw [hDv]; linarith [hv3 hi2, hm v hv1 hv2])
      refine (mul_le_mul_of_nonneg_left (c := (M.slopeBound w - 1)
        * (L.pay ω (grid T n (i + 1)) - L.pay ω (grid T n i)) + c) (by linarith) he.le).trans ?_
      exact mul_le_of_le_one_left (add_nonneg hd0 hF0) he1
  refine (Finset.sum_le_sum fun i hi ↦
    key i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun i ↦ (running M x W T n i).indicator (fun _ ↦ c) ω),
    Finset.sum_range_sub (fun i ↦ L.pay ω (grid T n i)), unifPart_self _ n.add_one_ne_zero,
    unifPart_zero, NNReal.coe_zero]
  have h1 := DividendModel.nonneg_of_zero_of_neg (L.pay_of_neg ω) 0
  refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) hσ) ?_
  have h2 : (running M x W T n 0).indicator (fun _ ↦ c) ω ≤ c :=
    indicator_le_self' (fun _ _ ↦ hF0) ω
  have h3 : 0 ≤ (running M x W T n (n + 1)).indicator (fun _ ↦ c) ω :=
    indicator_nonneg (fun _ _ ↦ hF0) ω
  linarith

variable [IsProbabilityMeasure P]

private lemma le_value_barrierStrategy (hW : IsFilteredPreBrownian W 𝓕 P) (T : ℝ≥0) :
    ENNReal.ofReal (M.barrierValue x - Real.exp (-(M.discount * T)) * (M.drift / M.discount))
      ≤ (barrierStrategy (M := M) hx hW.stronglyAdapted hWc).value P := by
  have hWa := hW.stronglyAdapted
  set L := barrierStrategy (M := M) hx hW.stronglyAdapted hWc
  have hpay (t : ℝ≥0) (ω : Ω) :
      L.pay ω t = stoppedProcess (M.excess x W) (M.emptyTime x W) t ω :=
    barrierStrategy_pay hx hWa hWc t ω
  have hτ := (isStoppingTime_emptyTime (M := M) (x := x) hWa hWc).2
  have hA (n i : ℕ) : MeasurableSet[𝓕 (grid T n i)] (running M x W T n i) :=
    hτ.measurableSet_gt _
  have hI (n : ℕ) := L.integral_gridSum hW hWc hasGrowth_innerValue
    (fun i ↦ 𝓕.le _ _ (hA n i)) T n
  obtain ⟨H, hH, hae⟩ := L.exists_envelope hW hWc T
  obtain ⟨K, hK, hKb⟩ := M.exists_abs_le
  set q : ℕ → ℝ := fun n ↦ ∫ ω, max (L.defect M.innerValue (running M x W T n) T n ω) 0 ∂P
  have hq : Tendsto q atTop (𝓝 0) := by
    refine tendsto_integral_max hWc (M := M) (x := x) (T := T) (fun n ↦ (hI n).2.1)
      (hH.const_mul (K * K + K)) ?_
    filter_upwards [hae] with ω ⟨h0, S, hS, h1, h2, h3⟩
    refine ⟨fun w ↦ (M.slopeBound w - 1) * S + M.innerValue w, ?_, ?_,
      fun n w hw0 hw ↦ defect_le hx hWa hWc hw0 hw (h2 T le_rfl).2, 2 * S, by positivity,
      movesAtMost_of_abs_le h1, ?_⟩
    · have : Continuous M.slopeBound := by unfold slopeBound; fun_prop
      exact (((this.sub continuous_const).mul continuous_const).add
        M.continuous_innerValue).continuousAt
    · have : M.slopeBound 0 = 1 := by
        rw [slopeBound, add_zero, sub_zero, ← innerDenom, div_self M.innerDenom_pos.ne']
      change (M.slopeBound 0 - 1) * S + M.innerValue 0 = 0
      rw [this, M.innerValue_zero]; ring
    · have hρ := M.sub_root_pos
      have b1 := hKb (2 * S) (2 * S) (abs_of_nonneg (by positivity)).le
      have b2 := (hKb S S (abs_of_nonneg hS).le).2.2.2
      set E := Real.exp ((M.posRoot - M.negRoot) * S)
      have hE : 1 ≤ E := Real.one_le_exp (by positivity)
      have e2 : Real.exp ((M.posRoot - M.negRoot) * (2 * S)) = E ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have e3 : Real.exp (3 * (M.posRoot - M.negRoot) * S) = E ^ 3 := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [e3] at h3
      rw [e2] at b1
      calc (M.slopeBound (2 * S) - 1) * S + M.innerValue (2 * S)
          ≤ (K * E ^ 2) * (K * E) + K * E ^ 2 := by
            refine add_le_add ?_ ((le_abs_self _).trans b1.1)
            exact mul_le_mul (by linarith [b1.2.2.1]) b2 hS (by positivity)
        _ ≤ (K * K + K) * E ^ 3 := by
            have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
            nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hp0 : Integrable (fun ω ↦ L.pay ω 0) P := by
    simpa using L.integrable_pay hW hWc 0
  have hstart (n : ℕ) : ∫ ω, L.pay ω 0 ∂P
      + ∫ ω in running M x W T n 0, M.innerValue (M.freeSurplus x (W · ω) 0 - L.pay ω 0) ∂P
      = M.barrierValue x := by
    have hv0 : Integrable (fun ω ↦ M.innerValue (M.freeSurplus x (W · ω) 0 - L.pay ω 0)) P := by
      simpa using L.integrable_comp hW hWc hasGrowth_innerValue 0 0
    have hm := 𝓕.le _ _ (hA n 0)
    rw [← integral_indicator hm, ← integral_add hp0 (hv0.indicator hm)]
    refine (integral_congr_ae (g := fun _ ↦ M.barrierValue x) ?_).trans (by simp)
    filter_upwards [hae] with ω ⟨h0, _⟩
    have hy : M.freeSurplus x (W · ω) 0 = x := by simp [freeSurplus, h0]
    have hp : L.pay ω 0 = max (x - M.barrier) 0 := by
      have := hpay 0 ω
      rw [NNReal.coe_zero, stoppedProcess_eq_of_le zero_le, excess_zero (hWc ω) h0]
        at this
      exact this
    have hind : (running M x W T n 0).indicator
        (fun ω ↦ M.innerValue (M.freeSurplus x (W · ω) 0 - L.pay ω 0)) ω
        = M.innerValue (x - max (x - M.barrier) 0) := by
      by_cases h : ω ∈ running M x W T n 0
      · rw [indicator_of_mem h, hy, hp]
      · rw [indicator_of_notMem h]
        have h1 : M.emptyTime x W ω ≤ (0 : ℝ≥0) := by simpa [running, unifPart_zero] using h
        obtain ⟨s, hs, hs0⟩ := (emptyTime_le_iff (hWc ω) 0).1 h1
        rw [nonpos_iff_eq_zero.1 hs] at hs0
        have h2 := excess_le_freeSurplus hx (hWc ω) h0 (M := M) (t := 0) zero_le
        have h3 := le_antisymm hs0 h2
        rw [hy, excess_zero (hWc ω) h0] at h3
        rw [h3, M.innerValue_zero]
    rw [hind, hp]
    exact (M.barrierValue_eq x).symm
  have hgrid (n : ℕ) : M.barrierValue x - Real.exp (-(M.discount * T)) * (M.drift / M.discount)
      - q n ≤ ∫ ω, (L.pay ω 0 + M.gridSum (L.pay ω) T n) ∂P := by
    have h2 : ∫ ω in running M x W T n (n + 1),
        M.innerValue (M.freeSurplus x (W · ω) T - L.pay ω T) ∂P ≤ M.drift / M.discount := by
      have hμ := (div_pos M.drift_pos M.discount_pos).le
      calc _ ≤ ∫ _ in running M x W T n (n + 1), M.drift / M.discount ∂P := by
            refine setIntegral_mono_on
              (L.integrable_comp hW hWc hasGrowth_innerValue T T).integrableOn
              (integrable_const _).integrableOn (𝓕.le _ _ (hA n _)) fun ω hω ↦ ?_
            have hT : (T : WithTop ℝ≥0) < M.emptyTime x W ω := by
              simpa [running, unifPart_self _ n.add_one_ne_zero] using hω
            rw [← M.innerValue_barrier, hpay, stoppedProcess_eq_of_le hT.le]
            refine M.monotone_innerValue ?_
            linarith [(le_max_left _ _).trans
              (sub_le_excess (M := M) (x := x) (hWc ω) (le_refl T))]
        _ ≤ _ := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left hμ measureReal_le_one
    have h3 : ∫ ω, L.defect M.innerValue (running M x W T n) T n ω ∂P ≤ q n :=
      integral_mono (hI n).2.1 (hI n).2.1.pos_part fun ω ↦ le_max_left _ _
    have h4 : ∑ i ∈ Finset.range (n + 1), (Real.exp (-(M.discount * grid T n (i + 1)))
            * ∫ ω in running M x W T n i,
              M.innerValue (M.freeSurplus x (W · ω) (grid T n (i + 1)) - L.pay ω (grid T n i)) ∂P
          - Real.exp (-(M.discount * grid T n i)) * ∫ ω in running M x W T n i,
              M.innerValue (M.freeSurplus x (W · ω) (grid T n i) - L.pay ω (grid T n i)) ∂P) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.2
        (L.setIntegral_innerValue_step hW hWc (unifPart_mono T (n + 1) i.le_succ) (hA n i))
    have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(M.discount * T))).le
    rw [integral_add hp0 (hI n).1, (hI n).2.2, h4]
    linarith [hstart n]
  have hlim := ENNReal.tendsto_ofReal (hq.const_sub
    (M.barrierValue x - Real.exp (-(M.discount * T)) * (M.drift / M.discount)))
  rw [sub_zero] at hlim
  refine le_of_tendsto' hlim fun n ↦ (ENNReal.ofReal_le_ofReal (hgrid n)).trans ?_
  have hi : Integrable (fun ω ↦ L.pay ω 0 + M.gridSum (L.pay ω) T n) P := hp0.add (hI n).1
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun ω ↦ add_nonneg (DividendModel.nonneg_of_zero_of_neg (L.pay_of_neg ω) 0)
      (M.gridSum_nonneg _ _ _))]
  exact lintegral_mono fun ω ↦ (M.setLIntegral_mem_Icc (L.pay_of_neg ω) T n).1.trans
    (setLIntegral_le_lintegral _ _)

/-- **The value of the barrier strategy** with the barrier `b*`. -/
theorem value_barrierStrategy (hW : IsFilteredPreBrownian W 𝓕 P) :
    (barrierStrategy (M := M) hx hW.stronglyAdapted hWc).value P
      = ENNReal.ofReal (M.barrierValue x) := by
  refine le_antisymm (Strategy.value_le _ hW hWc) ?_
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M.barrierValue x
      - Real.exp (-(M.discount * n)) * (M.drift / M.discount))) atTop
      (𝓝 (ENNReal.ofReal (M.barrierValue x))) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ).const_mul_atTop M.discount_pos)
    simpa using ENNReal.tendsto_ofReal
      ((h.mul_const (M.drift / M.discount)).const_sub (M.barrierValue x))
  exact le_of_tendsto' hlim fun n ↦ by
    simpa using le_value_barrierStrategy (M := M) hx hWc hW (n : ℝ≥0)

/-- **A barrier is optimal for a Brownian surplus**: the barrier strategy is worth the formula, and
no strategy is worth more. -/
theorem barrierStrategy_optimal (hW : IsFilteredPreBrownian W 𝓕 P) :
    (barrierStrategy (M := M) hx hW.stronglyAdapted hWc).value P
      = ENNReal.ofReal (M.barrierValue x) ∧
    ∀ L : M.Strategy 𝓕 W x,
      L.value P ≤ (barrierStrategy (M := M) hx hW.stronglyAdapted hWc).value P :=
  have h := value_barrierStrategy hx hWc hW
  ⟨h, fun L ↦ (L.value_le hW hWc).trans_eq h.symm⟩

/-- **The value of de Finetti's problem for a Brownian surplus.** -/
theorem value_eq (hx : 0 ≤ x) (hWc : ∀ ω, Continuous (W · ω)) (hW : IsFilteredPreBrownian W 𝓕 P) :
    M.value 𝓕 W P x = ENNReal.ofReal (M.barrierValue x) :=
  le_antisymm (iSup_le fun L ↦ L.value_le hW hWc)
    ((value_barrierStrategy hx hWc hW).symm.trans_le
      (le_iSup (fun L : M.Strategy 𝓕 W x ↦ L.value P) _))

/-- **The value as a bound for contract values.** It is the least upper bound, over all strategies
and all dates `T`, of the values of the contracts that pay at `T` the dividends up to `T`,
reinvested at the discount rate. Values are with the law of the surplus, which is not a pricing
measure of a market: the model has no traded asset. -/
theorem value_eq_iSup_account (hWc : ∀ ω, Continuous (W · ω)) (hW : IsFilteredPreBrownian W 𝓕 P) :
    M.value 𝓕 W P x = ⨆ L : M.Strategy 𝓕 W x, ⨆ T : ℝ≥0, ENNReal.ofReal
      ((Contract.pay T (.obs () T)).value P (fun u _ ↦ Real.exp (-(M.discount * u))) L.account) :=
  iSup_congr fun L ↦ L.value_eq_iSup_account hW hWc

end Barrier

end BrownianDividendModel

end MathFinLib
