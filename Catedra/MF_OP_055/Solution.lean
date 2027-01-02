/-
Copyright (c) 2027 Hamada Samalous. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hamada Samalous
-/
module

public import MathFinLib.Probability.Martingales.EarlierAveragingDates

/-!
# MF-OP-055: the solution

The pinned statement of `Catedra/MF_OP_055/Challenge.lean`, repeated and proved by
`MathFinLib.asian_twoDate_optimiser_dominates`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib

/-- **MF-OP-055: the two-date Asian optimiser dominates earlier averaging dates** (Stebegg 2014,
Conjecture 5.4). Let `X` be a martingale on `[0, T]` and `0 < t₁ < T`, let `φ` be convex, and let
`π` maximise the expectation of `φ (t₁ x + (T - t₁) y)` over the martingale couplings of the laws of
`X t₁` and `X T`. Then the expectation of `φ (t₁ X_t + (T - t₁) X_T)` is at most the one under `π`,
for every `t ∈ [0, t₁]`. -/
theorem MathFinLibFrontier.asian_twoDate_optimiser_dominates {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {t₁ T : ℝ} (h0 : 0 < t₁) (h1 : t₁ < T)
    {ℱ : Filtration (Icc (0 : ℝ) T) m0} {X : Icc (0 : ℝ) T → Ω → ℝ} (hX : Martingale X ℱ P)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {π : Measure (ℝ × ℝ)}
    (hπ : IsMartingaleCoupling (P.map (X ⟨t₁, h0.le, h1.le⟩))
        (P.map (X ⟨T, (h0.trans h1).le, le_rfl⟩)) π ∧
      ∀ π', IsMartingaleCoupling (P.map (X ⟨t₁, h0.le, h1.le⟩))
          (P.map (X ⟨T, (h0.trans h1).le, le_rfl⟩)) π' →
        erealIntegral π' (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)) ≤
          erealIntegral π (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁) :
    erealIntegral P (fun ω ↦ ((φ (t₁ * X ⟨t, ht0, ht.trans h1.le⟩ ω +
        (T - t₁) * X ⟨T, (h0.trans h1).le, le_rfl⟩ ω) : ℝ) : EReal)) ≤
      erealIntegral π (fun p ↦ ((φ (t₁ * p.1 + (T - t₁) * p.2) : ℝ) : EReal)) :=
  MathFinLib.asian_twoDate_optimiser_dominates h0 h1 hX hφ hπ ht0 ht
