/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# One auction a day, or many

The question: a stock is worth `V ~ N(100, 4²)` at the end of the day, and one trader knows `V` in
the morning. Noise traders submit a net order with a standard deviation of 1,000 shares over the
day. The exchange can hold one auction, or split the day into many equal intervals with an auction
in each. What does this do to the cost of trading and to the information in the price?

| | one auction | many auctions, at midday |
|---|---|---|
| price impact of 1,000 shares | 2 | tends to 4 |
| variance of the value that is left | 8, after the auction | tends to 8 |

Frequent auctions double the price impact (`one_auction`, `many_auctions`). The single auction
reveals half of the variance, and at midday the frequent auctions have revealed as much; by three
quarters of the day it is three quarters, because the limit at the time `t` is `16 (1 - t)`.

The figures are illustrative. They hold in every equilibrium whose price is affine in the order flow
of the current auction. The result for many auctions is a limit: it gives no number of auctions that
is enough, and it says nothing about the last auctions of the day.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], Theorems 2 to 4

## Tags

Kyle model, auction frequency, price impact, market depth, informed trading, JEL G14, JEL D82
-/

@[expose] public section

namespace MathFinLib.Examples.FrequentAuctions

open MeasureTheory ProbabilityTheory Filter Topology KyleSequential

/-- **One auction**: in any equilibrium with a price affine in the order flow, 1,000 shares move the
price by 2, and the auction leaves the variance 8. -/
theorem one_auction {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {V : Ω → ℝ}
    {U X : Fin 1 → Ω → ℝ} {P : Fin 1 → (Fin 1 → ℝ) → ℝ}
    (h : KyleSequentialModel μ V U 100 4 1000 fun _ ↦ 1) (hP : IsAffineInFlow P)
    (he : IsKyleSequentialEquilibrium μ V U 100 P X) :
    price 100 P (X + U) 1 =ᵐ[μ] (fun ω ↦ 100 + 2 / 1000 * (X 0 ω + U 0 ω)) ∧
      Var[V; μ | flowInfo (X + U) 1] =ᵐ[μ] fun _ ↦ 8 := by
  have hc := (KyleCoefficients.isSolution_one_iff (Δt := fun _ ↦ 1) (σ_v := 4) (σ_u := 1000)
    (by norm_num) (by norm_num) one_pos).2 rfl
  have h1 := ((isKyleSequentialEquilibrium_iff h hc hP).1 he).2 0
  have h2 := (he.condVar_and_condExp_profit h hc hP).1 1
  exact ⟨h1.2.trans (.of_eq (by funext ω; norm_num)), h2.trans (.of_eq (by funext ω; norm_num))⟩

/-- **Many auctions**: in any equilibria with prices affine in the current order flow, as the number
of equal intervals grows, the price impact of 1,000 shares at midday tends to 4, and the variance
that is left tends to 8. -/
theorem many_auctions {N : ℕ → ℕ} {Ω : ℕ → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {μ : ∀ i, Measure (Ω i)} {V : ∀ i, Ω i → ℝ} {U X : ∀ i, Fin (N i) → Ω i → ℝ}
    {P : ∀ i, Fin (N i) → (Fin (N i) → ℝ) → ℝ}
    (h : ∀ i, KyleSequentialModel (μ i) (V i) (U i) 100 4 1000 fun _ ↦ 1 / (N i : ℝ))
    (hP : ∀ i, IsAffineInFlow (P i))
    (he : ∀ i, IsKyleSequentialEquilibrium (μ i) (V i) (U i) 100 (P i) (X i))
    (hN : Tendsto N atTop atTop) {n : ∀ i, Fin (N i)}
    (hn : Tendsto (fun i ↦ (n i : ℝ) / N i) atTop (𝓝 (1 / 2))) :
    ∃ impact S : ℕ → ℝ,
      (∀ i, price 100 (P i) (X i + U i) (n i).succ =ᵐ[μ i] fun ω ↦
        price 100 (P i) (X i + U i) (n i).castSucc ω
          + impact i / 1000 * (X i (n i) ω + U i (n i) ω)) ∧
      (∀ i, Var[V i; μ i | flowInfo (X i + U i) (n i).castSucc] =ᵐ[μ i] fun _ ↦ S i) ∧
      Tendsto impact atTop (𝓝 4) ∧ Tendsto S atTop (𝓝 8) := by
  obtain ⟨lam, S, h1, h2, h3, h4⟩ :=
    tendsto_continuousEquilibrium_equalLengths h hP he hN hn (by norm_num)
  refine ⟨fun i ↦ lam i * 1000, S, fun i ↦ ?_, h2, ?_, ?_⟩
  · simpa using h1 i
  · simpa [show (4 : ℝ) / 1000 * 1000 = 4 by norm_num] using h3.mul_const 1000
  · simpa [show (1 - 2⁻¹ : ℝ) * 4 ^ 2 = 8 by norm_num] using h4

/-- The model and an equilibrium with a linear price exist for every number of auctions, so the two
theorems above are not empty. -/
theorem exists_equilibrium (N : ℕ) : ∃ (μ : Measure (Fin (N + 1) → ℝ))
    (V : (Fin (N + 1) → ℝ) → ℝ) (U X : Fin N → (Fin (N + 1) → ℝ) → ℝ)
    (P : Fin N → (Fin N → ℝ) → ℝ),
    KyleSequentialModel μ V U 100 4 1000 (fun _ ↦ 1 / (N : ℝ)) ∧ IsLinearRule P ∧
      IsKyleSequentialEquilibrium μ V U 100 P X := by
  have h := kyleSequentialModel_pi (N := N) (Δt := fun _ ↦ 1 / (N : ℝ)) 100 (σ_v := 4)
    (σ_u := 1000) (by norm_num) (by norm_num) fun n ↦ by
      have : (0 : ℝ) < N := by exact_mod_cast n.pos
      positivity
  obtain ⟨c, -, ⟨X, hX⟩, -⟩ := kyleSequentialEquilibrium h
  exact ⟨_, _, _, X, _, h, isLinearRule_linearRule _ _, hX⟩

end MathFinLib.Examples.FrequentAuctions
