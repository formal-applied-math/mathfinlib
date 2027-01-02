/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import MathFinLib

/-!
# API regression for bounded share superhedging

The zero claim is not costless under an imposed strictly positive inventory:
long inventory two with down excess return minus one requires capital two.

## Main definitions

None.

## Main results

* `forced_inventory_zero_claim`: exact cost for the forced position.
* `discounted_inventory_cap`: exact threshold under a non-unit discount factor.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], 1.2

## Tags

share limits, binomial, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLibTest.BinomialShareBounds

/-- Even the zero claim requires capital when two shares are forced. -/
theorem forced_inventory_zero_claim (x : ℝ) :
    (∃ θ : Unit → ℝ, 2 ≤ θ () ∧ θ () ≤ 2 ∧
      MathFinLib.SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then 1 else -1)
        (fun _ ↦ 0) x θ) ↔ 2 ≤ x := by
  have h := MathFinLib.superReplicates_binomial_share_bounds_iff
    (a := 1) (b := 1) (U := 0) (D := 0) (L := 2) (H := 2) (x := x)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- With spot two, gross riskless return two, stock multipliers three and one,
terminal up/down obligations six and zero, and shares in `[0,1]`, the native
discounted gain is ±1, the discounted claim is (3,0), and minimum capital is two
rather than the unrestricted price of three halves. -/
theorem discounted_inventory_cap (x : ℝ) :
    (∃ θ : Unit → ℝ, 0 ≤ θ () ∧ θ () ≤ 1 ∧
      MathFinLib.SuperReplicates
        (fun (_ : Unit) (up : Bool) ↦ if up then 1 else -1)
        (fun up ↦ if up then 3 else 0) x θ) ↔ 2 ≤ x := by
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hno : MathFinLib.BinomialNoArb 3 1 (Real.log 2) := by
    exact ⟨by norm_num, by rw [he]; norm_num, by rw [he]; norm_num⟩
  have h := MathFinLib.binomial_superReplication_share_bounds_iff
    (S := 2) (U := 6) (D := 0) (L := 0) (H := 1) (x := x)
    (by norm_num) hno (by norm_num)
  norm_num [MathFinLib.binomialOptionPriceOnePeriod_eq_formula,
    MathFinLib.crrUpProb, Real.exp_neg, he] at h
  exact h

end MathFinLibTest.BinomialShareBounds
