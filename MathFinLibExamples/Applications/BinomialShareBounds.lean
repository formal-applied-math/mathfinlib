/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import MathFinLib

/-!
# Minimum long-only share cap for a one-period call

Spot and strike are both two, terminal stock prices are three and one, and the
interest rate is zero. The call therefore pays one up and zero down. For a
budget of at least one half, the minimum allowable long-only share cap is
`max 0 (1 - x)`. This is an inventory-planning application of the native
binomial superhedging price, not a restatement of the price bound.

## Main definitions

None; the numerical inputs are illustrative and explicit.

## Main results

* `minimum_long_only_cap`: the cap-inversion rule for the sample call.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], 1.2

## Tags

binomial, share caps, long-only hedging, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.BinomialShareBounds

/-- At budget `x ≥ 1/2`, the illustrative call described above is superhedgeable
with long-only inventory at most `H` exactly when `H ≥ max 0 (1 - x)`.
There are no intermediate trades, fees, or other assets. -/
theorem minimum_long_only_cap {x H : ℝ} (hx : 1 / 2 ≤ x) :
    (∃ θ : Unit → ℝ, 0 ≤ θ () ∧ θ () ≤ H ∧
      SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then 1 else -1)
        (fun up ↦ if up then 1 else 0) x θ) ↔ max 0 (1 - x) ≤ H := by
  have hno : BinomialNoArb (3 / 2) (1 / 2) 0 := by
    constructor <;> norm_num
  have hspec (hH : 0 ≤ H) :
      (∃ θ : Unit → ℝ, 0 ≤ θ () ∧ θ () ≤ H ∧
        SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then 1 else -1)
          (fun up ↦ if up then 1 else 0) x θ) ↔
        max (1 / 2) (max (1 - H) 0) ≤ x := by
    have h := binomial_superReplication_share_bounds_iff (S := 2) (U := 1) (D := 0)
      (L := 0) (H := H) (x := x) (by norm_num) hno hH
    norm_num [binomialOptionPriceOnePeriod_eq_formula, crrUpProb] at h
    constructor
    · intro hs
      obtain ⟨h1, h2, h3⟩ := h.mp hs
      exact max_le h1 (max_le (by linarith) h3)
    · intro hm
      obtain ⟨h1, hrest⟩ := max_le_iff.mp hm
      obtain ⟨h2, h3⟩ := max_le_iff.mp hrest
      exact h.mpr ⟨h1, by linarith, h3⟩
  constructor
  · rintro ⟨θ, h0, hθH, hs⟩
    have hH := h0.trans hθH
    have ht := (hspec hH).mp ⟨θ, h0, hθH, hs⟩
    rw [max_le_iff, max_le_iff] at ht
    exact max_le hH (by linarith [ht.2.1])
  · intro hcap
    have hH : 0 ≤ H := (le_max_left _ _).trans hcap
    apply (hspec hH).mpr
    refine max_le hx (max_le ?_ ?_)
    · linarith [(le_max_right (0 : ℝ) (1 - x)).trans hcap]
    · linarith

end MathFinLib.Examples.BinomialShareBounds
