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

private lemma integral_pow_zero (x : ℝ) : ∫ t in (0:ℝ)..x, t = x ^ 2 / 2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
    intro y
    have h := ((hasDerivAt_id y).mul (hasDerivAt_id y)).div_const 2
    simpa [pow_two] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ t) 0 x)]
  simp


/-- Tonelli on the cone `{0 < y ≤ u}`: swapping the order and shifting the integrated
variable turns the cone into the product `{v ∈ Ici 0} × {y ∈ Ioi 0}`. -/
private lemma lintegral_cone_swap (f : ℝ → ℝ → ℝ≥0∞)
    (hf : AEMeasurable (fun p : ℝ × ℝ ↦ f p.1 p.2) (volume.prod volume)) :
    ∫⁻ u in Ioi (0:ℝ), ∫⁻ y in Ioc (0:ℝ) u, f u y
      = ∫⁻ y in Ioi (0:ℝ), ∫⁻ v in Ici (0:ℝ), f (v + y) y := by
  set C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioc (0:ℝ) p.1} with hC
  have hCm : MeasurableSet C := by
    have hC' : C = {p : ℝ × ℝ | (0:ℝ) < p.2 ∧ p.2 ≤ p.1} := by
      ext p
      simp [hC, Set.mem_Ioc]
    rw [hC']
    exact MeasurableSet.inter
      (measurableSet_lt (by fun_prop : Measurable fun _ : ℝ × ℝ ↦ (0:ℝ)) measurable_snd)
      (measurableSet_le measurable_snd measurable_fst)
  have hf2 : AEMeasurable
      (fun p : ℝ × ℝ ↦ f p.1 p.2 * C.indicator (fun _ => (1:ℝ≥0∞)) p)
      (volume.prod volume) := by measurability
  have hA : ∫⁻ u in Ioi (0:ℝ), ∫⁻ y in Ioc (0:ℝ) u, f u y
      = ∫⁻ u : ℝ, ∫⁻ y : ℝ, f u y * C.indicator (fun _ => (1:ℝ≥0∞)) (u, y)
        ∂volume ∂volume := by
    rw [← lintegral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu0 : 0 < u
    · rw [indicator_of_mem hu0,
        ← lintegral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) u))]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Ioc (0:ℝ) u
      · rw [indicator_of_mem hy, indicator_of_mem (by simp [hC, Set.mem_Ioc]; exact hy), mul_one]
      · have hCne : (u, y) ∉ C := by
          intro hc
          exact hy hc
        rw [indicator_of_notMem hy, indicator_of_notMem hCne, mul_zero]
    · rw [indicator_of_notMem (fun hc => hu0 (Set.mem_Ioi.1 hc))]
      rw [← lintegral_zero]
      refine lintegral_congr fun y ↦ ?_
      rw [indicator_of_notMem (fun hc => hu0 (Set.mem_Ioi.2 (show (0:ℝ) < u by
        have h := Set.mem_Ioc.1 hc; linarith))), mul_zero]
  rw [hA, lintegral_lintegral_swap (by exact hf2 : AEMeasurable (Function.uncurry
    (fun u y : ℝ ↦ f u y * C.indicator (fun _ => (1:ℝ≥0∞)) (u, y))) (volume.prod volume))]
  rw [← lintegral_indicator (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy0 : 0 < y
  · rw [indicator_of_mem hy0,
      ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ ↦ f u y * C.indicator (fun _ => (1:ℝ≥0∞)) (u, y)) y,
      ← lintegral_indicator (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : 0 ≤ v
    · rw [indicator_of_mem (Set.mem_Ici.2 hv),
        indicator_of_mem (by have := hy0; simp only [hC, Set.mem_Ioc]; exact ⟨this, by linarith⟩),
        mul_one]
    · have hCne : (v + y, y) ∉ C := by
        intro hc
        simp [hC, Set.mem_Ioc] at hc
        exact hv (by linarith)
      rw [indicator_of_notMem (fun hc => hv (Set.mem_Ici.1 hc)),
        indicator_of_notMem hCne, mul_zero]
  · rw [indicator_of_notMem (by simp; linarith : ¬(y ∈ Ioi (0:ℝ)))]
    rw [← lintegral_zero]
    refine lintegral_congr fun u ↦ ?_
    have hCne : (u, y) ∉ C := by
      intro hc
      simp [hC, Set.mem_Ioc] at hc
      exact hy0 hc.1
    rw [indicator_of_notMem hCne, mul_zero]


/-! ### The integral of the ruin probability -/

namespace IsPoissonProcess

variable {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hN : IsPoissonProcess N rate P) (hr : 0 < rate)
  {X : ℕ → Ω → ℝ} {c : ℝ} (hX : ∀ k, 0 ≤ᵐ[P] X k) (hm : ∀ k, Measurable (X k))
  (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
  (hind : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ X k ω) P)
  (hXi : Integrable (X 0) P) (hmu : 0 < ∫ ω, X 0 ω ∂P) (hnet : rate * ∫ ω, X 0 ω ∂P < c)

include hN hr hX hm hmu hnet hi hd hind hXi


omit hN hr hmu hnet hi hd hind hXi in
/-- The tail integral of the claim law is half the second moment. Both sides are real
integrals of nonnegative functions, so the identity holds even where the moment is
infinite (both sides degenerate consistently); the public theorem guards meaning with
`Integrable`. -/
private lemma sq_integral_eq_two_tail :
    ∫ y in Ioi (0:ℝ), y * (P.map (X 0)).real (Ioi y) = (∫ ω, (X 0 ω) ^ 2 ∂P) / 2 := by
  set ν := P.map (X 0) with hνdef
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have hνid : 0 ≤ᵐ[ν] id :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 (hX 0)
-- the layer cake turns the square integral into the tail integral
  have gae : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (0:ℝ) ≤ t := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
      with t ht
    exact ht.le
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := fun x : ℝ ↦ x)
    (g := fun t : ℝ ↦ t) hνid (by fun_prop : AEMeasurable (fun x : ℝ ↦ x) ν)
    (fun t _ ↦ (Continuous.intervalIntegrable (by fun_prop : Continuous fun x : ℝ ↦ x) 0 t))
    gae
  -- the layer-cake tail `ν (Ioi t) * e^t` in `ν.real` form (`ν (Ioi t)` is finite)
  have hconv : ∫⁻ t in Ioi (0:ℝ), ν (Ioi t) * ENNReal.ofReal t
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * ν.real (Ioi t)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
      with t ht
    calc ν (Ioi t) * ENNReal.ofReal t
        = ENNReal.ofReal (ν.real (Ioi t)) * ENNReal.ofReal t :=
          by rw [← ENNReal.ofReal_toReal (ne_of_lt (measure_lt_top ν (Ioi t)))]; rfl
      _ = ENNReal.ofReal (ν.real (Ioi t) * t) :=
          by rw [ENNReal.ofReal_mul measureReal_nonneg]
      _ = ENNReal.ofReal (t * ν.real (Ioi t)) := by rw [mul_comm]
  -- second-moment layer cake: the tail integral of the law is half the square moment
  have hsplit : ∫⁻ x, ENNReal.ofReal ((x ^ 2) / 2) ∂ν
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * ν.real (Ioi t)) := by
    calc ∫⁻ x, ENNReal.ofReal ((x ^ 2) / 2) ∂ν
        = ∫⁻ x, ENNReal.ofReal (∫ t in (0:ℝ)..x, t) ∂ν := by
            refine lintegral_congr fun x ↦ ?_
            rw [integral_pow_zero x]
      _ = ∫⁻ t in Ioi (0:ℝ), ν {a : ℝ | t < a} * ENNReal.ofReal t := hlc
      _ = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * ν.real (Ioi t)) := hconv
  have hmap : ∫ ω, (X 0 ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂ν := by
    rw [hνdef]
    exact (integral_map (hm 0).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map (X 0)) from
        ⟨fun x : ℝ ↦ x ^ 2, by measurability, Filter.EventuallyEq.rfl⟩)).symm
  -- the real integral equals the toReal of the ENNReal integral
  have hR : (∫ ω, (X 0 ω) ^ 2 ∂P) / 2 = (∫⁻ x, ENNReal.ofReal ((x ^ 2) / 2) ∂ν).toReal := by
    rw [hmap, ← integral_toReal
      (f := fun x : ℝ ↦ ENNReal.ofReal ((x ^ 2) / 2))
      (by fun_prop : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal ((x ^ 2) / 2)) ν)
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
    rw [← integral_div 2 (fun x : ℝ ↦ x ^ 2),
      integral_congr_ae (Eventually.of_forall fun x ↦
        (ENNReal.toReal_ofReal
          (div_nonneg (pow_two_nonneg x) (by norm_num : (0:ℝ) ≤ 2))).symm)]
  have hL : ∫ t in Ioi (0:ℝ), t * ν.real (Ioi t)
      = (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * ν.real (Ioi t))).toReal := by
    show ∫ t, t * ν.real (Ioi t) ∂(volume.restrict (Ioi (0:ℝ)))
      = (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * ν.real (Ioi t))).toReal
    rw [← integral_toReal
      (f := fun t : ℝ ↦ ENNReal.ofReal (t * ν.real (Ioi t)))
      ((ENNReal.measurable_ofReal.comp
        (measurable_id.mul
          (Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)))).aemeasurable)
      (Eventually.of_forall fun t ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [self_mem_ae_restrict
      (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    exact (ENNReal.toReal_ofReal (mul_nonneg ht.le measureReal_nonneg)).symm
  rw [hL, hR, ← hsplit]


set_option linter.unusedVariables false in
/-- **The integral of the ruin probability over the initial capital.** For claims `Xₖ ≥ 0`
of finite second moment arriving at the times of a Poisson process of rate `λ` against a
premium rate `c > λμ`, `∫₀^∞ ψ(u) du = λ E[X₀²] / (2(c − λμ))`, where `ψ(u)` is the ruin
probability from initial capital `u`. The `hE2` hypothesis guards the meaning of `E[X₀²]`:
without it both sides of the identity degenerate to `0` consistently when the second moment
is infinite. -/
theorem ruin_prob_integral (hE2 : Integrable (fun ω ↦ (X 0 ω) ^ 2) P) :
    ∫ u in Ioi 0, P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      = rate * (∫ ω, (X 0 ω) ^ 2 ∂P) / (2 * (c - rate * ∫ ω, X 0 ω ∂P)) := by
  have hc : 0 < c := (mul_pos (NNReal.coe_pos.2 hr) hmu).trans hnet
  set ν := P.map (X 0) with hνdef
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have htail : ∀ y : ℝ, ν.real (Ioi y) = P.real {ω | y < X 0 ω} := by
    intro y
    have hset : (X 0) ⁻¹' (Ioi y) = {ω | y < X 0 ω} := by
      ext ω
      simp [Set.mem_Ioi]
    rw [Measure.real_def, hνdef, Measure.map_apply (hm 0) (Ioi y), ← hset]
    rfl
  have hpsi_ant : Antitone fun u : ℝ ↦
      P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} :=
    antitone_measureReal_ruin (P := P) c N X
  have hpsi_m : Measurable fun u : ℝ ↦
      P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} :=
    Antitone.measurable hpsi_ant
  have hre1 : ∀ s : Set Ω, P.real s ≤ 1 := by
    intro s
    have hle : P s ≤ 1 :=
      le_trans (measure_mono (Set.subset_univ s))
        (le_of_eq ‹IsProbabilityMeasure P›.measure_univ)
    rcases eq_or_lt_of_le hle with h | h
    · rw [Measure.real_def, h]
      simp
    · rw [Measure.real_def]
      exact (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hle (by simp)))
        (by simp)).2 hle
  have hpsi_le1 : ∀ u : ℝ,
      P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0} ≤ 1 := fun u ↦ hre1 _
  have htailm : Measurable fun y : ℝ ↦ ν.real (Ioi y) :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have hνle1 : ∀ s : Set ℝ, ν.real s ≤ 1 := by
    intro s
    have hle : ν s ≤ 1 :=
      le_trans (measure_mono (Set.subset_univ s)) (le_of_eq hνp.measure_univ)
    rcases eq_or_lt_of_le hle with h | h
    · rw [Measure.real_def, h]
      simp
    · rw [Measure.real_def]
      exact (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt hle (by simp)))
        (by simp)).2 hle
  have htail1 : ∀ y : ℝ, ν.real (Ioi y) ≤ 1 := fun y ↦ hνle1 _
  -- the two ENNReal constants: `Φ` = ∫ψ and `G` = ∫ y·P(Y>y)
  set Φ : ℝ≥0∞ := ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal
    (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}) with hΦdef
  set G : ℝ≥0∞ := ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (y * ν.real (Ioi y)) with hGdef
  -- the real integral of ψ is the toReal of Φ
  have hLhs : ∫ u in Ioi 0, P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}
      = Φ.toReal := by
    rw [integral_congr_ae (Eventually.of_forall fun u ↦
      (ENNReal.toReal_ofReal measureReal_nonneg).symm),
      ← integral_toReal
        (f := fun u : ℝ ↦ ENNReal.ofReal
          (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}))
        (show AEMeasurable (fun u : ℝ ↦ ENNReal.ofReal
          (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0}))
          (volume.restrict (Ioi (0:ℝ))) from
          (ENNReal.measurable_ofReal.comp hpsi_m).aemeasurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  -- per-`u` renewal in ENNReal, from `ruin_renewal`
  have hI1bridge : ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (∫ y in (0)..u,
          P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
            * P.real {ω | y < X 0 ω})
        = ∫⁻ y in Ioc (0:ℝ) u,
            ENNReal.ofReal (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
              * ν.real (Ioi y)) := by
    intro u hu
    have hmeas : AEMeasurable (fun y : ℝ ↦
        P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
          * ν.real (Ioi y)) (volume.restrict (Ioc (0:ℝ) u)) :=
      (((hpsi_m.comp (measurable_const.sub measurable_id)).mul htailm).aemeasurable)
    have hbound : ∀ y ∈ Ioc (0:ℝ) u,
        P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
          * ν.real (Ioi y) ≤ 1 := by
      intro y _
      exact le_trans (mul_le_mul (hpsi_le1 (u - y)) (htail1 y) (by positivity)
        (by positivity)) (by norm_num)
    have hint : Integrable (fun y : ℝ ↦
        P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
          * ν.real (Ioi y)) (volume.restrict (Ioc (0:ℝ) u)) := by
      haveI hfin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) u)) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.mono' (integrable_const (1:ℝ)) hmeas.aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
        MeasurableSet (Ioc (0:ℝ) u))] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact hbound y hy
    rw [intervalIntegral.integral_of_le hu]
    simp only [← htail]
    rw [ofReal_integral_eq_lintegral_ofReal hint ?_]
    · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc :
        MeasurableSet (Ioc (0:ℝ) u))] with y hy
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
  -- first-moment layer cake: ∫₀^∞ P(Y > y) dy = μ
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have hνid : 0 ≤ᵐ[ν] (id : ℝ → ℝ) :=
    (ae_map_iff (hm 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2
      (hX 0)
  have hintid : Integrable (fun x : ℝ ↦ x) (P.map (X 0)) := by
    refine ⟨(by measurability : AEStronglyMeasurable (fun x : ℝ ↦ x) ν), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (μ := P.map (X 0)) (f := fun x : ℝ ↦ x)
      (by show 0 ≤ᵐ[P.map (X 0)] fun x : ℝ ↦ x; exact hνid), ← lintegral_comp'
      (hf := (by measurability :
        AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal x) (P.map (X 0))))]
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hXi (hX 0)]
    exact ENNReal.ofReal_lt_top
  have hTbar : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (ν.real (Ioi y))
      = ENNReal.ofReal (∫ ω, X 0 ω ∂P) := by
    have h1 : ∀ x ∈ Ioi (0:ℝ), (∫ t in (0:ℝ)..x, (1:ℝ)) = x := by
      intro x _
      rw [intervalIntegral.integral_const]
      simp
    have hlc1 := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := fun x : ℝ ↦ x)
      (g := fun _ : ℝ ↦ (1:ℝ)) hνid (by fun_prop : AEMeasurable (fun x : ℝ ↦ x) ν)
      (fun t _ ↦ (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun _ : ℝ ↦ (1:ℝ)) 0 t))
      (Eventually.of_forall fun _ ↦ zero_le_one)
    have hL : ∫⁻ x : ℝ, ENNReal.ofReal (∫ t in (0:ℝ)..x, (1:ℝ)) ∂ν
        = ∫⁻ x : ℝ, ENNReal.ofReal x ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hνid] with x hx
      rcases eq_or_lt_of_le (show (0:ℝ) ≤ x from hx) with h | h
      · rw [← h, intervalIntegral.integral_same]
      · rw [h1 x (Set.mem_Ioi.2 h)]
    have hR : ∫⁻ t in Ioi (0:ℝ), ν (Ioi t) * ENNReal.ofReal 1
        = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (ν.real (Ioi t)) := by
      refine lintegral_congr fun t ↦ ?_
      rw [ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_toReal (ne_of_lt (measure_lt_top ν (Ioi t)))]
      rfl
    calc ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (ν.real (Ioi y))
        = ∫⁻ t in Ioi (0:ℝ), ν (Ioi t) * ENNReal.ofReal 1 := hR.symm
      _ = ∫⁻ x : ℝ, ENNReal.ofReal (∫ t in (0:ℝ)..x, (1:ℝ)) ∂ν := hlc1.symm
      _ = ∫⁻ x : ℝ, ENNReal.ofReal x ∂ν := hL
      _ = ENNReal.ofReal (∫ x : ℝ, x ∂(P.map (X 0))) := by
            rw [hνdef, ← ofReal_integral_eq_lintegral_ofReal hintid
              (by show 0 ≤ᵐ[P.map (X 0)] fun x : ℝ ↦ x; exact hνid)]
      _ = ENNReal.ofReal (∫ ω, X 0 ω ∂P) := by
            have himp : ∫ x : ℝ, x ∂(P.map (X 0)) = ∫ ω, X 0 ω ∂P :=
              integral_map (show AEMeasurable (X 0) P from (hm 0).aemeasurable)
                (show AEStronglyMeasurable (fun x : ℝ ↦ x) (P.map (X 0)) from
                  ⟨fun x : ℝ ↦ x, by measurability, Filter.EventuallyEq.rfl⟩)
            rw [himp]
  have hI2bridge : ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (∫ y in Ioi u, P.real {ω | y < X 0 ω})
        = ∫⁻ y in Ioi u, ENNReal.ofReal (ν.real (Ioi y)) := by
    intro u hu
    rw [integral_congr_ae (Eventually.of_forall fun y ↦ by
      rw [htail y]
      exact (ENNReal.toReal_ofReal
        (measureReal_nonneg (μ := ν) (s := Ioi y))).symm),
      ← integral_toReal
        (f := fun y : ℝ ↦ ENNReal.ofReal (ν.real (Ioi y)))
        ((ENNReal.measurable_ofReal.comp htailm).aemeasurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ENNReal.ofReal_toReal (ne_of_lt ?_)
    refine lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi hu)) ?_
    rw [hTbar]
    exact ENNReal.ofReal_lt_top
  have hstep : ∀ u ∈ Ici (0:ℝ),
      ENNReal.ofReal c * ENNReal.ofReal
          (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus u c N X t ω < 0})
        = ENNReal.ofReal rate * ∫⁻ y in Ioc (0:ℝ) u,
            ENNReal.ofReal (P.real {ω | ∃ t : ℝ≥0, cramerLundbergSurplus (u - y) c N X t ω < 0}
              * ν.real (Ioi y))
          + ENNReal.ofReal rate * ∫⁻ y in Ioi u, ENNReal.ofReal (ν.real (Ioi y)) := by
    intro u hu
    have hrr := ruin_renewal hN hr hX hm hi hd hind hXi hmu hnet hu
    rw [← ENNReal.ofReal_mul hc.le, hrr,
      ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg rate)
        (MeasureTheory.integral_nonneg (by intro y; exact measureReal_nonneg))),
      ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
      ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
      hI1bridge u hu, hI2bridge u hu]
  sorry

end IsPoissonProcess

end MathFinLib