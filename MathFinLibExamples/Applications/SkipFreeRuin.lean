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
integers that are at least `−1`, so it loses at most one unit in a period. At ruin the surplus is
then exactly `−1`, and the conditional mean in the exact ruin probability is known: if `R > 0`
satisfies `𝔼[e^{−R Y₀}] = 1`, the insurer is ruined with probability `e^{−R(u+1)}`.

For a gain of one unit with probability `p > 1/2` and a loss of one unit with probability
`q = 1 − p`, `e^{−R} = q/p`, and the result is the gambler's ruin probability `(q/p)^{u+1}`.
Lundberg's bound `e^{−Ru}` is too large by the factor `e^R = p/q`.

## Main results

* `MathFinLib.Examples.ruin_eq_of_loss_le_one`: the ruin probability `e^{−R(u+1)}`.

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
  -- at ruin the surplus is `−1`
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

end MathFinLib.Examples
