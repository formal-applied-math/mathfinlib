/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Insurance.PollaczekKhinchine
public import MathFinLib.Probability.Laws.ProductShift
public import MathFinLib.Probability.Laws.ExponentialClock
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The time of ruin: its Laplace transform and its equation

[TO BE COMPLETED]

## Main definitions

* `MathFinLib.ruinTime`: the time of ruin.

## Main results

[TO BE COMPLETED]

## References

* [A. Yurieva, *The Laplace transform of the time of ruin in the Cramér–Lundberg model with
  Erlang E₂(μ) claims*][Yurieva2026], Proposition 1, Theorem 3
* [A. Cohen and V. R. Young, *Rate of Convergence of the Probability of Ruin in the
  Cramér–Lundberg Model to its Diffusion Approximation*][CohenYoung2020], (2.4)

## Tags

time of ruin, Laplace transform, integro-differential equation, Cramér–Lundberg model,
MSC 91G05, MSC 60G51, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [IsProbabilityMeasure P]

/-- The **time of ruin**: the first time the Cramér–Lundberg surplus goes negative, and `∞`
when it never does. -/
noncomputable def ruinTime (u c : ℝ) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ((sInf {t : ℝ≥0 | cramerLundbergSurplus u c N X t ω < 0} : ℝ≥0) : ℝ≥0∞)

/-! ### The canonical sequence space -/

/-- The sequence with one pair in front. -/
private def consPair (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun k ↦ match k with
    | 0 => a
    | k + 1 => t k

/-- The indices `n` at which the walk `u + ∑_{k<n}(c τₖ − xₖ)` is negative. -/
private def ruinWalkBadSet (u c : ℝ) (z : ℕ → ℝ × ℝ) : Set ℕ :=
  {n : ℕ | u + ∑ k ∈ Finset.range n, (c * (z k).1 - (z k).2) < 0}

/-- The embedded walk's **ruin index**: the first `n` at which the walk is negative, and `⊤`
when there is none. -/
private noncomputable def ruinWalkIndex (u c : ℝ) (z : ℕ → ℝ × ℝ) : ℕ∞ :=
  if _h : (ruinWalkBadSet u c z).Nonempty then
    ((sInf (ruinWalkBadSet u c z) : ℕ) : ℕ∞)
  else ⊤

/-- The **ruin clock**: the sum of the interarrival times up to the ruin index, `0` when the
walk never ruins. -/
private noncomputable def ruinWalkClock (u c : ℝ) (z : ℕ → ℝ × ℝ) : ℝ :=
  if _h : (ruinWalkBadSet u c z).Nonempty then
    ∑ k ∈ Finset.range (sInf (ruinWalkBadSet u c z)), (z k).1
  else 0

/-- The **Laplace weight** of the ruin clock: `e^{−δT}` on a ruin path and `0` otherwise. -/
private noncomputable def ruinWalkWeight (δ u c : ℝ) (z : ℕ → ℝ × ℝ) : ℝ :=
  if _h : (ruinWalkBadSet u c z).Nonempty then
    Real.exp (-(δ * ruinWalkClock u c z))
  else 0

/-- The weight of a restart after ruin has happened: `1` below the starting point, the Laplace
weight of a fresh walk otherwise. -/
private noncomputable def ruinWalkWeightExt (δ v c : ℝ) (z : ℕ → ℝ × ℝ) : ℝ :=
  if v < 0 then 1 else ruinWalkWeight δ v c z

/-- The surplus of the cons-sequence at `n + 1` is the surplus of the tail at `n`, shifted by
the first step. -/
private lemma surplus_consPair (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (n : ℕ) :
    u + ∑ k ∈ Finset.range (n + 1), (c * (consPair a t k).1 - (consPair a t k).2)
      = (u + c * a.1 - a.2) + ∑ k ∈ Finset.range n, (c * (t k).1 - (t k).2) := by
  rw [Finset.sum_range_succ']
  simp only [consPair]
  ring

/-- When the first step ruins the walk, its first bad index is `1`. -/
private lemma sInf_badSet_cons_lt (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u)
    (hs : u + c * a.1 - a.2 < 0) :
    sInf (ruinWalkBadSet u c (consPair a t)) = 1 := by
  have hmem1 : (1 : ℕ) ∈ ruinWalkBadSet u c (consPair a t) := by
    simp only [ruinWalkBadSet, Set.mem_ofPred_eq, Finset.sum_range_one, consPair]
    linarith
  have h1 : (ruinWalkBadSet u c (consPair a t)).Nonempty := ⟨1, hmem1⟩
  have hbb : BddBelow (ruinWalkBadSet u c (consPair a t)) :=
    ⟨0, fun x _ ↦ Nat.zero_le x⟩
  refine le_antisymm (csInf_le hbb hmem1) (le_csInf h1 fun m hm ↦ ?_)
  simp only [ruinWalkBadSet, Set.mem_ofPred_eq] at hm ⊢
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hm
    linarith
  · exact_mod_cast h0

private lemma ruinWalkIndex_cons_lt (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u)
    (hs : u + c * a.1 - a.2 < 0) : ruinWalkIndex u c (consPair a t) = 1 := by
  have h1 : (ruinWalkBadSet u c (consPair a t)).Nonempty :=
    ⟨1, by
      simp only [ruinWalkBadSet, Set.mem_ofPred_eq, Finset.sum_range_one, consPair]
      linarith⟩
  rw [ruinWalkIndex, dite_eq_left h1, sInf_badSet_cons_lt u c a t hu hs, Nat.cast_one]

/-- The infimum of a successor-shifted nonempty set of naturals. -/
private lemma sInf_succ_image {S : Set ℕ} (hI : S.Nonempty) :
    sInf (Nat.succ '' S) = sInf S + 1 := by
  have hbb : BddBelow (Nat.succ '' S) := ⟨0, fun x _ ↦ Nat.zero_le x⟩
  have hbb' : BddBelow S := ⟨0, fun x _ ↦ Nat.zero_le x⟩
  have hk : sInf S ∈ S := csInf_mem hI
  have hmem : sInf S + 1 ∈ Nat.succ '' S := ⟨sInf S, hk, rfl⟩
  refine le_antisymm (csInf_le hbb hmem) (le_csInf ⟨_, hmem⟩ fun n hn ↦ ?_)
  obtain ⟨m, hm, rfl⟩ := hn
  show sInf S + 1 ≤ m + 1
  exact add_le_add_left (csInf_le hbb' hm) 1

/-- If the first step does not ruin the walk, its bad set is the successor-shift of the
tail's. -/
private lemma ruinWalkBadSet_cons_ge (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u) :
    ruinWalkBadSet u c (consPair a t)
      = Nat.succ '' ruinWalkBadSet (u + c * a.1 - a.2) c t := by
  ext n
  simp only [ruinWalkBadSet, Set.mem_ofPred_eq, mem_image]
  constructor
  · rintro hn
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hn
      linarith
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine ⟨l, ?_, rfl⟩
    rw [surplus_consPair u c a t l] at hn
    linarith [hn]
  · rintro ⟨l, hl, rfl⟩
    rw [surplus_consPair u c a t l]
    linarith [hl]

private lemma ruinWalkIndex_cons_ge (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u) :
    ruinWalkIndex u c (consPair a t) = 1 + ruinWalkIndex (u + c * a.1 - a.2) c t := by
  set s := u + c * a.1 - a.2 with hsdef
  by_cases hI : (ruinWalkBadSet s c t).Nonempty
  · have hC : (ruinWalkBadSet u c (consPair a t)).Nonempty := by
      obtain ⟨m, hm⟩ := hI
      refine ⟨m + 1, ?_⟩
      rw [ruinWalkBadSet_cons_ge u c a t hu]
      exact ⟨m, hm, rfl⟩
    rw [ruinWalkIndex, dite_eq_left hC, ruinWalkBadSet_cons_ge u c a t hu,
      sInf_succ_image hI]
    simp only [ruinWalkIndex, dite_eq_left hI]
    push_cast
    exact add_comm (↑(sInf (ruinWalkBadSet s c t)) : ℕ∞) 1
  · have hC : ¬(ruinWalkBadSet u c (consPair a t)).Nonempty := by
      intro hC0
      obtain ⟨m, hm⟩ := hC0
      rw [ruinWalkBadSet_cons_ge u c a t hu] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      exact hI ⟨m', hm'⟩
    rw [ruinWalkIndex, dite_eq_right hC]
    simp only [ruinWalkIndex, dite_eq_right hI]
    exact by simp

private lemma ruinWalkClock_cons_lt (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u)
    (hs : u + c * a.1 - a.2 < 0) : ruinWalkClock u c (consPair a t) = a.1 := by
  have h1 : (ruinWalkBadSet u c (consPair a t)).Nonempty :=
    ⟨1, by
      simp only [ruinWalkBadSet, Set.mem_ofPred_eq, Finset.sum_range_one, consPair]
      linarith⟩
  rw [ruinWalkClock, dite_eq_left h1, sInf_badSet_cons_lt u c a t hu hs,
    Finset.sum_range_one, consPair]

private lemma ruinWalkClock_cons_ge (u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u)
    (hI : (ruinWalkBadSet (u + c * a.1 - a.2) c t).Nonempty) :
    ruinWalkClock u c (consPair a t)
      = a.1 + ruinWalkClock (u + c * a.1 - a.2) c t := by
  have hC : (ruinWalkBadSet u c (consPair a t)).Nonempty := by
    obtain ⟨m, hm⟩ := hI
    refine ⟨m + 1, ?_⟩
    rw [ruinWalkBadSet_cons_ge u c a t hu]
    exact ⟨m, hm, rfl⟩
  rw [ruinWalkClock, dite_eq_left hC, ruinWalkBadSet_cons_ge u c a t hu,
    sInf_succ_image hI, ruinWalkClock, dite_eq_left hI, Finset.sum_range_succ']
  simp only [consPair]
  ring

private lemma ruinWalkWeight_cons (δ u c : ℝ) (a : ℝ × ℝ) (t : ℕ → ℝ × ℝ) (hu : 0 ≤ u) :
    ruinWalkWeight δ u c (consPair a t)
      = Real.exp (-(δ * a.1)) * ruinWalkWeightExt δ (u + c * a.1 - a.2) c t := by
  by_cases hs : u + c * a.1 - a.2 < 0
  · have h1 : (ruinWalkBadSet u c (consPair a t)).Nonempty :=
      ⟨1, by
        simp only [ruinWalkBadSet, Set.mem_ofPred_eq, Finset.sum_range_one, consPair]
        linarith⟩
    rw [ruinWalkWeight, dite_eq_left h1, ruinWalkClock_cons_lt u c a t hu hs,
      ruinWalkWeightExt, ite_eq_left hs]
    ring
  · have hsge : 0 ≤ u + c * a.1 - a.2 := le_of_not_gt hs
    by_cases hI : (ruinWalkBadSet (u + c * a.1 - a.2) c t).Nonempty
    · have hC : (ruinWalkBadSet u c (consPair a t)).Nonempty := by
        obtain ⟨m, hm⟩ := hI
        refine ⟨m + 1, ?_⟩
        rw [ruinWalkBadSet_cons_ge u c a t hu]
        exact ⟨m, hm, rfl⟩
      rw [ruinWalkWeight, dite_eq_left hC, ruinWalkClock_cons_ge u c a t hu hI,
        ruinWalkWeightExt, ite_eq_right hs, ruinWalkWeight, dite_eq_left hI, ← Real.exp_add]
      congr 1
      ring
    · have hC : ¬(ruinWalkBadSet u c (consPair a t)).Nonempty := by
        intro hC0
        obtain ⟨m, hm⟩ := hC0
        rw [ruinWalkBadSet_cons_ge u c a t hu] at hm
        obtain ⟨m', hm', rfl⟩ := hm
        exact hI ⟨m', hm'⟩
      rw [ruinWalkWeight, dite_eq_right hC, ruinWalkWeightExt, ite_eq_right hs, ruinWalkWeight,
        dite_eq_right hI]
      ring

private lemma ruinWalkWeight_nonneg (δ u c : ℝ) (z : ℕ → ℝ × ℝ) :
    0 ≤ ruinWalkWeight δ u c z := by
  by_cases hI : (ruinWalkBadSet u c z).Nonempty
  · rw [ruinWalkWeight, dite_eq_left hI]
    exact Real.exp_nonneg _
  · rw [ruinWalkWeight, dite_eq_right hI]

private lemma ruinWalkWeightExt_nonneg (δ v c : ℝ) (z : ℕ → ℝ × ℝ) :
    0 ≤ ruinWalkWeightExt δ v c z := by
  by_cases h : v < 0
  · rw [ruinWalkWeightExt, ite_eq_left h]
    exact zero_le_one
  · rw [ruinWalkWeightExt, ite_eq_right h]
    exact ruinWalkWeight_nonneg δ v c z
