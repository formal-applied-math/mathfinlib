/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Pricing.SuperhedgingDuality
public import Mathlib.Tactic.LinearCombination

/-!
# Two-state superhedging with share bounds

For one stock with positive discounted up excess return `a` and negative discounted
down excess return `-b`, a share constraint `L ≤ Δ ≤ H` changes the minimum cost
of dominating discounted payoffs `U,D`. The cost is the maximum of the unconstrained
replication price, the up-state shortfall at the upper inventory limit and the
down-state shortfall at the lower inventory limit. The clipped replication delta
attains the minimum. This uses the library's existing `SuperReplicates` predicate.

## Main definitions

No new market or hedge predicate is introduced.

## Main results

* `superReplicates_binomial_share_bounds_iff`: the exact capital condition.
* `superReplicates_binomial_share_bounds_attained`: the explicit clipped hedge.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance I*][ShreveSCFI], 1.2
* [Cox, Ross and Rubinstein, *Option pricing: a simplified approach*][CoxRossRubinstein1979]

The elementary bounded-share extension is motivated by MathFinLib issue #1592;
this is an AI-assisted formalization, with no novelty claim.

## Tags

binomial, superhedging, share bounds, discounted excess returns, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open scoped Matrix

private theorem superReplicates_unit_bool_iff (a b U D x : ℝ) (θ : Unit → ℝ) :
    SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then a else -b)
      (fun up ↦ if up then U else D) x θ ↔
      U ≤ x + a * θ () ∧ D ≤ x - b * θ () := by
  constructor
  · intro h
    exact ⟨by simpa [Matrix.vecMul, dotProduct, mul_comm] using h true,
      by simpa [Matrix.vecMul, dotProduct, sub_eq_add_neg, mul_comm] using h false⟩
  · rintro ⟨hu, hd⟩ n
    cases n
    · simpa [Matrix.vecMul, dotProduct, sub_eq_add_neg, mul_comm] using hd
    · simpa [Matrix.vecMul, dotProduct, mul_comm] using hu

/-- At any capital at least the three-term bound, the replication delta clipped
to `[L,H]` is an admissible native superhedge. All quantities are discounted. -/
theorem superReplicates_binomial_share_bounds_attained {a b U D L H x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hLH : L ≤ H)
    (hx : max ((b * U + a * D) / (a + b)) (max (U - a * H) (D + b * L)) ≤ x) :
    let Δ := min H (max L ((U - D) / (a + b)))
    L ≤ Δ ∧ Δ ≤ H ∧
      SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then a else -b)
        (fun up ↦ if up then U else D) x (fun _ ↦ Δ) := by
  let p := (b * U + a * D) / (a + b)
  let δ := (U - D) / (a + b)
  have hden : a + b ≠ 0 := (add_pos ha hb).ne'
  have hu : U = p + a * δ := by
    dsimp [p, δ]
    field_simp [hden]; ring
  have hd : D = p - b * δ := by
    dsimp [p, δ]
    field_simp [hden]; ring
  have hp : p ≤ x := le_trans (le_max_left _ _) hx
  have hcap : U - a * H ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hfloor : D + b * L ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  change L ≤ min H (max L δ) ∧ min H (max L δ) ≤ H ∧
    SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then a else -b)
      (fun up ↦ if up then U else D) x (fun _ ↦ min H (max L δ))
  refine ⟨le_min hLH (le_max_left _ _), min_le_left _ _, ?_⟩
  apply (superReplicates_unit_bool_iff a b U D x _).mpr
  rcases le_total δ L with hlow | hlow
  · rw [max_eq_left hlow, min_eq_right hLH]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hlow ha.le], by linarith⟩
  · rcases le_total H δ with hhigh | hhigh
    · rw [max_eq_right hlow, min_eq_left hhigh]
      exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hhigh hb.le]⟩
    · rw [max_eq_right hlow, min_eq_right hhigh]
      exact ⟨by linarith, by linarith⟩

/-- A bounded-share native superhedge exists exactly when capital covers the
unconstrained two-state price and both share-limit demands. In particular, the
bound is attained and any strictly smaller capital is impossible. -/
theorem superReplicates_binomial_share_bounds_iff {a b U D L H x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hLH : L ≤ H) :
    (∃ θ : Unit → ℝ, L ≤ θ () ∧ θ () ≤ H ∧
      SuperReplicates (fun (_ : Unit) (up : Bool) ↦ if up then a else -b)
        (fun up ↦ if up then U else D) x θ) ↔
      max ((b * U + a * D) / (a + b)) (max (U - a * H) (D + b * L)) ≤ x := by
  constructor
  · rintro ⟨θ, hlo, hhi, hs⟩
    obtain ⟨hu, hd⟩ := (superReplicates_unit_bool_iff a b U D x θ).mp hs
    refine max_le ?_ (max_le ?_ ?_)
    · apply (div_le_iff₀ (add_pos ha hb)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hu hb.le, mul_le_mul_of_nonneg_left hd ha.le]
    · linarith [mul_le_mul_of_nonneg_left hhi ha.le]
    · linarith [mul_le_mul_of_nonneg_left hlo hb.le]
  · intro hx
    obtain ⟨hlo, hhi, hs⟩ := superReplicates_binomial_share_bounds_attained ha hb hLH hx
    exact ⟨fun _ ↦ min H (max L ((U - D) / (a + b))), hlo, hhi, hs⟩

end MathFinLib
