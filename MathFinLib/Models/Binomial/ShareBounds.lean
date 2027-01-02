/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import MathFinLib.Pricing.BinomialShareBounds
public import MathFinLib.Models.Binomial.Model

/-!
# Share limits in the native one-period binomial model

Use the existing `BinomialNoArb` and `binomialOptionPriceOnePeriod` definitions.
Discount the two terminal stock prices and payoffs by `exp (-r)`, so the native
`SuperReplicates` predicate is exactly the two-state budget constraint. The budget
threshold is the maximum of the unconstrained binomial price and the two inventory
limit terms. The clipped replicating delta attains it.

## Main definitions

No new model, market or hedge predicate.

## Main results

* `binomial_superReplication_share_bounds_iff`: the exact bound in native CRR variables.
* `binomial_superReplication_share_bounds_attained`: attainment at least capital.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], 1.2
* [Cox, Ross and Rubinstein, *Option pricing: a simplified approach*][CoxRossRubinstein1979]

The share-limits extension is the AI-assisted contribution proposed at MathFinLib #1592.

## Tags

binomial, superhedging, CRR, share bounds, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

private theorem binomial_discounted_share_terms {S u d r U D L H : ℝ}
    (hS : 0 < S) (h : BinomialNoArb u d r) :
    let e := Real.exp (-r)
    let a := e * S * (u - Real.exp r)
    let b := e * S * (Real.exp r - d)
    0 < a ∧ 0 < b ∧
      (b * (e * U) + a * (e * D)) / (a + b) =
        binomialOptionPriceOnePeriod u d r U D ∧
      e * U - a * H = e * (U - H * S * (u - Real.exp r)) ∧
      e * D + b * L = e * (D + L * S * (Real.exp r - d)) ∧
      (e * U - e * D) / (a + b) = (U - D) / (S * (u - d)) := by
  let e := Real.exp (-r)
  let a := e * S * (u - Real.exp r)
  let b := e * S * (Real.exp r - d)
  have he : 0 < e := Real.exp_pos _
  have ha : 0 < a := mul_pos (mul_pos he hS) (sub_pos.mpr h.lt_u)
  have hb : 0 < b := mul_pos (mul_pos he hS) (sub_pos.mpr h.d_lt)
  have hden : a + b ≠ 0 := (add_pos ha hb).ne'
  have hud : u - d ≠ 0 := (sub_pos.mpr h.d_lt_u).ne'
  have hp : (b * (e * U) + a * (e * D)) / (a + b) =
      binomialOptionPriceOnePeriod u d r U D := by
    rw [binomialOptionPriceOnePeriod_eq_formula]
    unfold crrUpProb
    dsimp [a, b, e] at hden ⊢
    field_simp [hden, hud]; ring
  have hu : e * U - a * H = e * (U - H * S * (u - Real.exp r)) := by
    dsimp [a]; ring
  have hd : e * D + b * L = e * (D + L * S * (Real.exp r - d)) := by
    dsimp [b]; ring
  have hδ : (e * U - e * D) / (a + b) = (U - D) / (S * (u - d)) := by
    dsimp [a, b]
    field_simp [hden, hud, hS.ne']; ring
  exact ⟨ha, hb, hp, hu, hd, hδ⟩

/-- The exact initial capital threshold for a one-period binomial superhedge
with shares in `[L,H]`, expressed through the native discounted excess returns
and the existing one-period binomial price. The terminal obligations `U,D` are
undiscounted; the claim passed to `SuperReplicates` is discounted. -/
theorem binomial_superReplication_share_bounds_iff {S u d r U D L H x : ℝ}
    (hS : 0 < S) (h : BinomialNoArb u d r) (hLH : L ≤ H) :
    let e := Real.exp (-r)
    let a := e * S * (u - Real.exp r)
    let b := e * S * (Real.exp r - d)
    (∃ θ : Unit → ℝ, L ≤ θ () ∧ θ () ≤ H ∧
      SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then a else -b)
        (fun up ↦ if up then e * U else e * D) x θ) ↔
      max (binomialOptionPriceOnePeriod u d r U D)
        (max (e * (U - H * S * (u - Real.exp r))) (e * (D + L * S * (Real.exp r - d)))) ≤ x := by
  dsimp only
  obtain ⟨ha, hb, hp, hu, hd, -⟩ :=
    binomial_discounted_share_terms (U := U) (D := D) (L := L) (H := H) hS h
  rw [superReplicates_binomial_share_bounds_iff ha hb hLH, hp, hu, hd]

/-- The least-capital binomial superhedge is attained by clipping the native
replicating stock position to the prescribed interval. -/
theorem binomial_superReplication_share_bounds_attained {S u d r U D L H : ℝ}
    (hS : 0 < S) (h : BinomialNoArb u d r) (hLH : L ≤ H) :
    let e := Real.exp (-r)
    let a := e * S * (u - Real.exp r)
    let b := e * S * (Real.exp r - d)
    let x := max (binomialOptionPriceOnePeriod u d r U D)
      (max (e * (U - H * S * (u - Real.exp r))) (e * (D + L * S * (Real.exp r - d))))
    let Δ := min H (max L ((U - D) / (S * (u - d))))
    L ≤ Δ ∧ Δ ≤ H ∧
      SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then a else -b)
        (fun up ↦ if up then e * U else e * D) x (fun _ ↦ Δ) := by
  dsimp only
  obtain ⟨ha, hb, hp, hu, hd, hδ⟩ :=
    binomial_discounted_share_terms (U := U) (D := D) (L := L) (H := H) hS h
  have hx : max ((Real.exp (-r) * S * (Real.exp r - d) * (Real.exp (-r) * U) +
      Real.exp (-r) * S * (u - Real.exp r) * (Real.exp (-r) * D)) /
      (Real.exp (-r) * S * (u - Real.exp r) + Real.exp (-r) * S * (Real.exp r - d)))
      (max (Real.exp (-r) * U - Real.exp (-r) * S * (u - Real.exp r) * H)
        (Real.exp (-r) * D + Real.exp (-r) * S * (Real.exp r - d) * L)) =
      max (binomialOptionPriceOnePeriod u d r U D)
        (max (Real.exp (-r) * (U - H * S * (u - Real.exp r)))
          (Real.exp (-r) * (D + L * S * (Real.exp r - d)))) := by rw [hp, hu, hd]
  have hbound := superReplicates_binomial_share_bounds_attained ha hb hLH hx.le
  simpa only [hδ, hx] using hbound

end MathFinLib
