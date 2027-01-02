/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# Ruin one unit at a time

An insurer starts with `u` units of capital, a natural number. Its period results are i.i.d.
integers that are at least `−1`, integrable and not almost surely zero, so it loses at most one unit
in a period. At ruin the surplus is then exactly `−1`, and the conditional mean in the exact ruin
probability is known: if `R > 0` satisfies `𝔼[e^{−R Y₀}] = 1`, the insurer is ruined with
probability `e^{−R(u+1)}`.

The concrete case is a gain of one unit with probability `p` and a loss of one unit with probability
`q = 1 − p`, on the product space of the periods. For `1/2 < p < 1` the ruin probability is the
gambler's `(q/p)^{u+1}`, where Lundberg's bound gives `(q/p)^u`. For `p ≤ 1/2` ruin is certain.

## Main results

* `MathFinLib.Examples.ruin_eq_of_loss_le_one`: the ruin probability `e^{−R(u+1)}`.
* `MathFinLib.Examples.gamblersRuin_eq`: the ruin probability `(q/p)^{u+1}` for unit steps.
* `MathFinLib.Examples.ae_gamblersRuin`: certain ruin for unit steps and `p ≤ 1/2`.

## References

* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010]

## Tags

ruin probability, gambler's ruin, skip-free random walk, adjustment coefficient, MSC 91G05,
MSC 60G50, JEL G22
-/

@[expose] public section

namespace MathFinLib.Examples

open MeasureTheory ProbabilityTheory MathFinLib Set

/-- **Ruin with losses of at most one unit.** Let the period results be i.i.d. integers that are at
least `−1`, integrable and not almost surely zero, and let `R > 0` satisfy `𝔼[e^{−R Y₀}] = 1`. From
`u` units of capital, ruin has probability `e^{−R(u+1)}`. -/
theorem ruin_eq_of_loss_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hint : Integrable (Y 0) P)
    (hne : ¬ Y 0 =ᵐ[P] 0) (hstep : ∀ k ω, ∃ z : ℤ, -1 ≤ z ∧ Y k ω = z) {R : ℝ} (hR : 0 < R)
    (hadj : mgf (Y 0) P (-R) = 1) (u : ℕ) :
    P.real {ω | ∃ n, surplus u Y n ω < 0} = Real.exp (-R * (u + 1)) := by
  have hint' (n : ℕ) (ω : Ω) : ∃ z : ℤ, surplus u Y n ω = z := by
    choose z _ hz using fun k ↦ hstep k ω
    exact ⟨u + ∑ k ∈ Finset.range n, z k, by simp [surplus, hz]⟩
  have hruin (ω : Ω) (h : ∃ n, surplus u Y n ω < 0) :
      stoppedValue (surplus u Y) (hittingAfter (surplus u Y) (Iio 0) 0) ω = -1 := by
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1
      (by simpa [hittingAfter_eq_top_iff] using h :
        hittingAfter (surplus u Y) (Iio 0) 0 ω ≠ ⊤)
    have hneg : surplus u Y n ω < 0 := by
      have := hittingAfter_mem_set (u := surplus u Y) (s := Iio 0) (n := 0) (ω := ω)
        (by simpa using h)
      rwa [← hn] at this
    rw [stoppedValue, ← hn]
    change surplus u Y n ω = -1
    cases n with
    | zero => exact absurd hneg (by simp [surplus])
    | succ n =>
      have hpos : 0 ≤ surplus u Y n ω := not_lt.1 <|
        notMem_of_lt_hittingAfter (hn ▸ WithTop.coe_lt_coe.2 n.lt_succ_self) n.zero_le
      have hs : surplus u Y (n + 1) ω = surplus u Y n ω + Y n ω := by
        simp only [surplus, Finset.sum_range_succ]; ring
      obtain ⟨a, ha⟩ := hint' n ω
      obtain ⟨z, hz, hYz⟩ := hstep n ω
      rw [hs, ha, hYz] at hneg ⊢
      rw [ha] at hpos
      norm_cast at hneg hpos ⊢
      omega
  have hA : MeasurableSet {ω | ∃ n, surplus u Y n ω < 0} := by
    rw [ofPred_exists]
    exact .iUnion fun n ↦ measurableSet_lt (by unfold surplus; fun_prop) measurable_const
  have h := setIntegral_exp_neg_ruin_surplus (u := u) hY hindep hident hR hadj
    ((tendsto_surplus_atTop hindep hident hint hne hR hadj u).mono fun _ h _ ↦ h)
  rw [setIntegral_congr_fun (g := fun _ ↦ Real.exp R) hA fun ω hω ↦ by
      simp only [hruin ω hω, mul_neg_one, neg_neg], setIntegral_const, smul_eq_mul] at h
  rw [show -R * ((u : ℝ) + 1) = -R * u + -R by ring, Real.exp_add, ← h, mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, mul_one]

/-- The law of one period: `true`, a gain, with probability `p`, and `false`, a loss, with
probability `1 − p`. -/
noncomputable def coinLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • .dirac true + ENNReal.ofReal (1 - p) • .dirac false

/-- The result of period `k`: one unit gained or one unit lost. -/
def unitStep (k : ℕ) (ω : ℕ → Bool) : ℝ := if ω k then 1 else -1

section Coin

variable {p : ℝ}

private lemma isProbabilityMeasure_coinLaw (hp : p ∈ Icc 0 1) :
    IsProbabilityMeasure (coinLaw p) :=
  ⟨by simp [coinLaw, ← ENNReal.ofReal_add hp.1 (sub_nonneg.2 hp.2)]⟩

private lemma integral_coinLaw (hp : p ∈ Icc 0 1) (f : Bool → ℝ) :
    ∫ b, f b ∂coinLaw p = p * f true + (1 - p) * f false := by
  rw [coinLaw, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp.2), smul_eq_mul, smul_eq_mul]

private lemma measurable_unitStep (k : ℕ) : Measurable (unitStep k) :=
  (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp (measurable_pi_apply k)

private lemma integrable_unitStep {P : Measure (ℕ → Bool)} [IsFiniteMeasure P] :
    Integrable (unitStep 0) P :=
  .of_bound (measurable_unitStep 0).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by unfold unitStep; split_ifs <;> simp)

private lemma unitStep_ne_zero {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] :
    ¬ unitStep 0 =ᵐ[P] 0 := fun h ↦ by
  obtain ⟨ω, hω⟩ := h.exists
  simp only [unitStep, Pi.zero_apply] at hω
  split_ifs at hω <;> norm_num at hω

private lemma iIndepFun_unitStep [IsProbabilityMeasure (coinLaw p)] :
    iIndepFun unitStep (Measure.infinitePi fun _ ↦ coinLaw p) :=
  iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1)
    fun _ ↦ measurable_of_finite _

private lemma identDistrib_unitStep [IsProbabilityMeasure (coinLaw p)] (k : ℕ) :
    IdentDistrib (unitStep k) (unitStep 0) (Measure.infinitePi fun _ ↦ coinLaw p)
      (Measure.infinitePi fun _ ↦ coinLaw p) :=
  have h (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coinLaw p) i
  have he : IdentDistrib (Function.eval k) (Function.eval 0) (Measure.infinitePi fun _ ↦ coinLaw p)
      (Measure.infinitePi fun _ ↦ coinLaw p) :=
    ⟨(h k).aemeasurable, (h 0).aemeasurable, by rw [(h k).map_eq, (h 0).map_eq]⟩
  he.comp (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1)

private lemma integral_comp_eval [IsProbabilityMeasure (coinLaw p)] (hp : p ∈ Icc 0 1)
    (f : Bool → ℝ) :
    ∫ ω, f (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ coinLaw p) = p * f true + (1 - p) * f false := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coinLaw p) 0
  have hi := integral_map h.aemeasurable (measurable_of_finite f).aestronglyMeasurable
  rw [h.map_eq, integral_coinLaw hp] at hi
  exact hi.symm

/-- **The gambler's ruin probability.** Each period gains one unit with probability `p`, where
`1/2 < p < 1`, and loses one unit otherwise, independently. From `u` units of capital, ruin has
probability `((1 − p)/p)^{u+1}`. -/
theorem gamblersRuin_eq (hp : 1 / 2 < p) (hp1 : p < 1) (u : ℕ) :
    (Measure.infinitePi fun _ ↦ coinLaw p).real {ω | ∃ n, surplus u unitStep n ω < 0}
      = ((1 - p) / p) ^ (u + 1) := by
  have hpI : p ∈ Icc 0 1 := ⟨by linarith, hp1.le⟩
  have := isProbabilityMeasure_coinLaw hpI
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hR : 0 < Real.log (p / (1 - p)) := Real.log_pos ((one_lt_div hq).2 (by linarith))
  have hadj : mgf (unitStep 0) (Measure.infinitePi fun _ ↦ coinLaw p)
      (-Real.log (p / (1 - p))) = 1 := by
    refine (integral_comp_eval hpI fun b ↦
      Real.exp (-Real.log (p / (1 - p)) * if b then 1 else -1)).trans ?_
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, neg_neg, Real.exp_neg]
    rw [Real.exp_log (div_pos hp0 hq)]
    field_simp
    ring
  rw [ruin_eq_of_loss_le_one measurable_unitStep iIndepFun_unitStep identDistrib_unitStep
    integrable_unitStep unitStep_ne_zero (fun k ω ↦ ?_) hR hadj, neg_mul, mul_comm, ← mul_neg,
    ← Real.log_inv, inv_div]
  · rw [← Real.exp_log (div_pos hq hp0), ← Real.exp_nat_mul, Real.exp_log (div_pos hq hp0)]
    push_cast
    rfl
  · unfold unitStep
    split_ifs
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨-1, le_rfl, by norm_num⟩

/-- **Certain ruin in a game that is fair or worse.** If each period gains one unit with probability
`p ≤ 1/2` and loses one unit otherwise, independently, ruin is certain from every capital. -/
theorem ae_gamblersRuin (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (u : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ ↦ coinLaw p), ∃ n, surplus u unitStep n ω < 0 := by
  have hpI : p ∈ Icc 0 1 := ⟨hp0, by linarith⟩
  have := isProbabilityMeasure_coinLaw hpI
  refine ae_exists_surplus_neg measurable_unitStep iIndepFun_unitStep identDistrib_unitStep
    integrable_unitStep ?_ unitStep_ne_zero u
  refine (integral_comp_eval hpI fun b ↦ if b then 1 else -1).trans_le ?_
  norm_num
  linarith

end Coin

end MathFinLib.Examples
