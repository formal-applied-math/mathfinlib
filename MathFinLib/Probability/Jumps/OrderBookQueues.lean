/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Discrete.OrderBookUpMove
public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
public import MathFinLib.Probability.Jumps.PoissonThinning
public import MathFinLib.Probability.Jumps.PoissonWaitingTimes

/-!
# The next price move of an order book with Poisson order flow

In the balanced limit order book of Cont and de Larrard, limit orders arrive at the best bid and
at the best ask at the rate `λ`, and market orders and cancellations together remove orders from
each of the two queues at the same rate `λ`. The four streams are independent Poisson processes,
so until one of the two queues is empty they are independent birth and death chains. The next
price move is up if the ask queue empties first. From `n` orders at the bid and `p` at the ask the
probability of this is
`(1/π) ∫₀^π (2 - cos t - √((2 - cos t)² - 1))^p sin(nt) cos(t/2) / sin(t/2) dt`.

The random walk of the two queues is treated in `Probability/Discrete/OrderBookUpMove`. Here the
theorem is carried to continuous time. The probability depends only on the joint law of the four
streams, because the paths are right-continuous and the event can be read off at the times of a
countable dense set. Four independent Poisson processes of rate `λ` have the joint law of the four
streams which i.i.d. uniform marks split off one Poisson process of rate `4λ`. For these the two
queues are the walk, read at the number of orders up to `t`, and that number takes every value. The
paper reads the walk at a Poisson process of rate `2λ`, which is the rate of one queue. The
probability does not depend on this rate.

## Main definitions

* `MathFinLib.queueSize`: the initial size of a queue plus the arrivals minus the removals.
* `MathFinLib.EmptiesFirst`: the second of two paths reaches `0` at a time before which neither
  path was `0`.

## Main results

* `MathFinLib.exists_isLeast_eq_of_rightContinuous`: a right-continuous path in a discrete space has
  a first time at each of its values.
* `MathFinLib.measureReal_emptiesFirst_queueSize`: the probability that the next price move is up.

## References

* [R. Cont and A. de Larrard,
  *Price dynamics in a Markovian limit order market*][ContDeLarrard2013], Proposition 2

## Tags

limit order book, order flow, best bid and ask queue, price move, birth and death chain,
Poisson process, MSC 60G55, MSC 60J27, MSC 91G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  {μ' : Measure Ω'} {r : ℝ≥0}

/-! ### Right-continuous paths in a discrete space -/

/-- A right-continuous path with values in a discrete space has a first time at each of its
values. -/
lemma exists_isLeast_eq_of_rightContinuous {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {f : ℝ≥0 → E} (hf : ∀ t, ContinuousWithinAt f (Ici t) t) (q : ℝ≥0) :
    ∃ t, IsLeast {s | f s = f q} t := by
  obtain ⟨u, htu, hu⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one _)).1
    (eventually_eq_of_continuousWithinAt_discrete (hf (sInf {s | f s = f q})))
  obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt (s := {s | f s = f q}) ⟨q, rfl⟩ htu
  exact ⟨_, (hu ⟨csInf_le' hs, hsu⟩).symm.trans hs, fun _ ↦ csInf_le'⟩

/-! ### The queues -/

/-- **The size of a queue** which starts with `n` orders, receives `L t` limit orders up to time `t`
and loses `M t` orders to market orders and cancellations. It describes the queue until it is empty,
and the integer may be negative after that. -/
def queueSize (n : ℕ) (L M : ℝ≥0 → ℕ) (t : ℝ≥0) : ℤ := n + L t - M t

/-- **The path `a` empties first**: `a` is `0` at some time, and before that time neither `b` nor
`a` was `0`. -/
def EmptiesFirst (b a : ℝ≥0 → ℤ) : Prop := ∃ t, a t = 0 ∧ ∀ s < t, b s ≠ 0 ∧ a s ≠ 0

/-- For right-continuous paths `EmptiesFirst` can be read off at the times of a dense set. -/
private lemma emptiesFirst_iff {b a : ℝ≥0 → ℤ} (hb : ∀ t, ContinuousWithinAt b (Ici t) t)
    (ha : ∀ t, ContinuousWithinAt a (Ici t) t) {D : Set ℝ≥0} (hD : Dense D) :
    EmptiesFirst b a ↔ ∃ q ∈ D, a q = 0 ∧
      ∀ u ∈ D, u ≤ q → (∀ v ∈ D, v ≤ u → a v ≠ 0) → b u ≠ 0 := by
  constructor
  · rintro ⟨t, hat, hlt⟩
    obtain ⟨u, htu, hu⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one _)).1
      (eventually_eq_of_continuousWithinAt_discrete (ha t))
    obtain ⟨q, hqD, hq⟩ := hD.exists_between htu
    refine ⟨q, hqD, (hu ⟨hq.1.le, hq.2⟩).trans hat, fun s hsD _ hs ↦ ?_⟩
    rcases lt_trichotomy s t with h | rfl | h
    · exact (hlt s h).1
    · exact absurd hat (hs s hsD le_rfl)
    · obtain ⟨v, hvD, hv⟩ := hD.exists_between (lt_min h htu)
      exact absurd ((hu ⟨hv.1.le, hv.2.trans_le (min_le_right _ _)⟩).trans hat)
        (hs v hvD (hv.2.trans_le (min_le_left _ _)).le)
  · rintro ⟨q, -, hq, hb0⟩
    obtain ⟨t, hat, hleast⟩ := exists_isLeast_eq_of_rightContinuous ha q
    have hbefore (s : ℝ≥0) (hs : s < t) : a s ≠ 0 := fun h ↦ hs.not_ge (hleast (h.trans hq.symm))
    refine ⟨t, hat.trans hq, fun s hs ↦ ⟨fun hbs ↦ ?_, hbefore s hs⟩⟩
    obtain ⟨u, hsu, hu⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one _)).1
      (eventually_eq_of_continuousWithinAt_discrete (hb s))
    obtain ⟨v, hvD, hv⟩ := hD.exists_between (lt_min hsu hs)
    have hvt : v < t := hv.2.trans_le (min_le_right _ _)
    exact hb0 v hvD (hvt.le.trans (hleast rfl)) (fun w _ hw ↦ hbefore w (hw.trans_lt hvt))
      ((hu ⟨hv.1.le, hv.2.trans_le (min_le_left _ _)⟩).trans hbs)

/-- The event that the ask queue empties first, for four streams of orders: limit orders and
removals at the bid, limit orders and removals at the ask. -/
private def AskFirst (n p : ℕ) (x : Fin 4 → ℝ≥0 → ℕ) : Prop :=
  EmptiesFirst (queueSize n (x 0) (x 1)) (queueSize p (x 2) (x 3))

/-- On right-continuous streams the event agrees with a measurable set of paths. -/
private lemma exists_measurableSet_askFirst (n p : ℕ) :
    ∃ S : Set (Fin 4 → ℝ≥0 → ℕ), MeasurableSet S ∧
      ∀ x : Fin 4 → ℝ≥0 → ℕ, (∀ i t, ContinuousWithinAt (x i) (Ici t) t) →
        (AskFirst n p x ↔ x ∈ S) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hm (m : ℕ) (i j : Fin 4) (t : ℝ≥0) :
      Measurable fun x : Fin 4 → ℝ≥0 → ℕ ↦ queueSize m (x i) (x j) t :=
    (measurable_of_countable fun k : ℕ × ℕ ↦ (m : ℤ) + k.1 - k.2).comp
      (f := fun x : Fin 4 → ℝ≥0 → ℕ ↦ (x i t, x j t)) (by fun_prop)
  have h0 (m : ℕ) (i j : Fin 4) (t : ℝ≥0) :
      MeasurableSet {x : Fin 4 → ℝ≥0 → ℕ | queueSize m (x i) (x j) t = 0} :=
    hm m i j t (measurableSet_singleton 0)
  refine ⟨{x | ∃ q ∈ D, queueSize p (x 2) (x 3) q = 0 ∧ ∀ u ∈ D, u ≤ q →
    (∀ v ∈ D, v ≤ u → queueSize p (x 2) (x 3) v ≠ 0) → queueSize n (x 0) (x 1) u ≠ 0}, ?_,
    fun x hx ↦ emptiesFirst_iff (fun t ↦ ?_) (fun t ↦ ?_) hD⟩
  · have hsplit : {x : Fin 4 → ℝ≥0 → ℕ | ∃ q ∈ D, queueSize p (x 2) (x 3) q = 0 ∧
          ∀ u ∈ D, u ≤ q → (∀ v ∈ D, v ≤ u → queueSize p (x 2) (x 3) v ≠ 0) →
            queueSize n (x 0) (x 1) u ≠ 0}
        = ⋃ q ∈ D, ({x | queueSize p (x 2) (x 3) q = 0} ∩ ⋂ u ∈ D, ⋂ (_ : u ≤ q),
            ((⋂ v ∈ D, ⋂ (_ : v ≤ u), {x | queueSize p (x 2) (x 3) v = 0}ᶜ)ᶜ
              ∪ {x | queueSize n (x 0) (x 1) u = 0}ᶜ)) := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        exists_prop, imp_iff_not_or]
    rw [hsplit]
    exact .biUnion hDc fun q _ ↦ (h0 p 2 3 q).inter <| .biInter hDc fun u _ ↦ .iInter fun _ ↦
      (MeasurableSet.biInter hDc fun v _ ↦ .iInter fun _ ↦ (h0 p 2 3 v).compl).compl.union
        (h0 n 0 1 u).compl
  all_goals
    exact (continuous_of_discreteTopology (f := fun k : ℕ × ℕ ↦ (_ : ℤ) + k.1 - k.2)).continuousAt
      |>.comp_continuousWithinAt ((hx _ t).prodMk (hx _ t))

/-- The probability of the event for independent streams is a probability under the product of the
laws of the paths, which are those of the counts of independent exponential waiting times. -/
private lemma measure_askFirst_eq_pi {N : Fin 4 → ℝ≥0 → Ω → ℕ}
    (h : ∀ i, IsPoissonProcess (N i) r μ) (hind : iIndepFun (fun i ω t ↦ N i t ω) μ)
    (hr : 0 < r) {n p : ℕ} {S : Set (Fin 4 → ℝ≥0 → ℕ)} (hS : MeasurableSet S)
    (hiff : ∀ x : Fin 4 → ℝ≥0 → ℕ, (∀ i t, ContinuousWithinAt (x i) (Ici t) t) →
      (AskFirst n p x ↔ x ∈ S)) :
    μ {ω | AskFirst n p fun i t ↦ N i t ω} = Measure.pi (fun _ ↦
      (Measure.infinitePi fun _ ↦ expMeasure r).map fun x t ↦
        arrivalCount (fun i (y : ℕ → ℝ) ↦ y i) t x) S := by
  have := hind.isProbabilityMeasure
  have hpath (i : Fin 4) := ((h i).isArrivalCount hr).map_path_eq ((h i).iIndepFun_interarrival hr)
    fun k ↦ ⟨(measurable_interarrival (h i) k).aemeasurable, (h i).map_interarrival hr k⟩
  have hm (i : Fin 4) : Measurable fun ω t ↦ N i t ω := measurable_pi_iff.2 (h i).measurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hm i).aemeasurable).1 hind
  simp only [hpath] at hmap
  rw [← hmap, Measure.map_apply (measurable_pi_iff.2 hm) hS]
  congr 1 with ω
  exact hiff _ fun i ↦ (h i).rightCont ω

/-- The probability that the ask queue empties first is the same for any two families of four
independent Poisson processes of one rate. -/
private lemma measure_askFirst_eq {N : Fin 4 → ℝ≥0 → Ω → ℕ} {N' : Fin 4 → ℝ≥0 → Ω' → ℕ}
    (h : ∀ i, IsPoissonProcess (N i) r μ) (hind : iIndepFun (fun i ω t ↦ N i t ω) μ)
    (h' : ∀ i, IsPoissonProcess (N' i) r μ') (hind' : iIndepFun (fun i ω t ↦ N' i t ω) μ')
    (hr : 0 < r) (n p : ℕ) :
    μ {ω | AskFirst n p fun i t ↦ N i t ω} = μ' {ω | AskFirst n p fun i t ↦ N' i t ω} := by
  obtain ⟨S, hS, hiff⟩ := exists_measurableSet_askFirst n p
  rw [measure_askFirst_eq_pi h hind hr hS hiff, measure_askFirst_eq_pi h' hind' hr hS hiff]

/-! ### The streams split off one Poisson process -/

/-- The four moves of the two queues, in the order of the streams in `AskFirst`. -/
private def move : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

private lemma move_injective : Injective move := by decide

private lemma orderBookStepLaw_move (i : Fin 4) : orderBookStepLaw {move i} = 1 / 4 := by
  fin_cases i <;> simp [orderBookStepLaw, move]

private lemma orderBookStepLaw_range_move : orderBookStepLaw (range move)ᶜ = 0 := by
  have h (i : Fin 4) : move i ∈ range move := mem_range_self i
  simp [orderBookStepLaw, show ((1, 0) : ℤ × ℤ) ∈ range move from h 0,
    show ((-1, 0) : ℤ × ℤ) ∈ range move from h 1, show ((0, 1) : ℤ × ℤ) ∈ range move from h 2,
    show ((0, -1) : ℤ × ℤ) ∈ range move from h 3]

open PoissonThinning in
/-- The walk of the two queues counts the marks of each kind. -/
private lemma orderBookWalk_eq_marksIn {y : ℕ → ℤ × ℤ} (hy : ∀ j, y j ∈ range move) (n p k : ℕ) :
    orderBookWalk (n, p) y k
      = ((n : ℤ) + marksIn (fun j (y : ℕ → ℤ × ℤ) ↦ y j) {move 0} k y
          - marksIn (fun j (y : ℕ → ℤ × ℤ) ↦ y j) {move 1} k y,
        (p : ℤ) + marksIn (fun j (y : ℕ → ℤ × ℤ) ↦ y j) {move 2} k y
          - marksIn (fun j (y : ℕ → ℤ × ℤ) ↦ y j) {move 3} k y) := by
  have hone (i l : Fin 4) : (if move i ∈ ({move l} : Set (ℤ × ℤ)) then (1 : ℕ) else 0)
      = if i = l then 1 else 0 := by simp [move_injective.eq_iff]
  induction k with
  | zero => simp [orderBookWalk, marksIn]
  | succ k ih =>
    obtain ⟨i, hi⟩ := hy k
    have hsucc (l : Fin 4) : marksIn (fun j (y : ℕ → ℤ × ℤ) ↦ y j) {move l} (k + 1) y
        = marksIn (fun j (y : ℕ → ℤ × ℤ) ↦ y j) {move l} k y + if i = l then 1 else 0 := by
      classical
      rw [marksIn_add, ← hone, hi]
      simp [marksIn, Finset.filter_singleton, apply_ite Finset.card]
    rw [orderBookWalk_succ, ih, ← hi]
    simp only [hsucc]
    fin_cases i <;> simp [move] <;> ring

/-- If the number of orders takes every value, the ask queue empties first in continuous time
exactly when it does for the walk. -/
private lemma emptiesFirst_comp_iff {c : ℝ≥0 → ℕ} (hc : Monotone c)
    (hr : ∀ t, ContinuousWithinAt c (Ici t) t) (hsurj : Surjective c) (s : ℤ × ℤ)
    (y : ℕ → ℤ × ℤ) :
    EmptiesFirst (fun t ↦ (orderBookWalk s y (c t)).1) (fun t ↦ (orderBookWalk s y (c t)).2)
      ↔ orderBookUpEvent s y := by
  constructor
  · rintro ⟨t, h0, h⟩
    refine ⟨c t, h0, fun j hj ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hsurj j
    exact h u (hc.reflect_lt hj)
  · rintro ⟨k, h0, h⟩
    obtain ⟨q, hq⟩ := hsurj k
    obtain ⟨t, ht, hleast⟩ := exists_isLeast_eq_of_rightContinuous hr q
    have htk : c t = k := ht.trans hq
    exact ⟨t, by simpa [htk] using h0, fun u hu ↦ h _ <|
      lt_of_le_of_ne (htk ▸ hc hu.le) fun hu' ↦ hu.not_ge (hleast (hu'.trans hq.symm))⟩

/-- A Poisson process of positive rate takes every value, almost surely. -/
private lemma IsPoissonProcess.ae_surjective {N : ℝ≥0 → Ω → ℕ} (h : IsPoissonProcess N r μ)
    (hr : 0 < r) : ∀ᵐ ω ∂μ, Surjective (N · ω) := by
  filter_upwards [h.isArrivalCount hr, h.ae_le_leftLim_add_one] with ω h1 h2 k
  have hk : k ≤ N (arrivalTime (interarrival N) k ω).toNNReal ω :=
    (h1 _ k).2 (Real.le_coe_toNNReal _)
  obtain ⟨t, -, ht⟩ := exists_le_eq_of_le_nat (h.mono ω) (h.rightCont ω) h2
    (by simp [h.zero]) hk
  exact ⟨t, ht⟩

open PoissonThinning in
/-- **The probability that the next price move is up** (Cont and de Larrard, Proposition 2). Let the
limit orders and the removals at the best bid, `N 0` and `N 1`, and at the best ask, `N 2` and
`N 3`, be four independent Poisson processes of rate `r > 0`. From `n ≥ 1` orders at the bid and
`p` at the ask, the probability that the ask queue empties first is
`(1/π) ∫₀^π (2 - cos t - √((2 - cos t)² - 1))^p sin(nt) cos(t/2) / sin(t/2) dt`. It does not depend
on `r`. -/
theorem measureReal_emptiesFirst_queueSize {N : Fin 4 → ℝ≥0 → Ω → ℕ}
    (hN : ∀ i, IsPoissonProcess (N i) r μ) (hr : 0 < r)
    (hind : iIndepFun (fun i ω t ↦ N i t ω) μ) {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    μ.real {ω | EmptiesFirst (queueSize n (N 0 · ω) (N 1 · ω)) (queueSize p (N 2 · ω) (N 3 · ω))}
      = 1 / Real.pi * ∫ t in (0 : ℝ)..Real.pi,
          (2 - Real.cos t - √((2 - Real.cos t) ^ 2 - 1)) ^ p
            * (Real.sin (n * t) * Real.cos (t / 2) / Real.sin (t / 2)) := by
  obtain ⟨P, K, hP, hK⟩ := exists_isPoissonProcess (4 * r)
  set Q := Measure.infinitePi fun _ : ℕ ↦ orderBookStepLaw with hQ
  set Y : ℕ → (ℝ≥0 → ℝ) × (ℕ → ℤ × ℤ) → ℤ × ℤ := fun j z ↦ z.2 j with hYdef
  have hK' := hK.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := Q))
  have hY (j : ℕ) : Measurable (Y j) := (measurable_pi_apply j).comp measurable_snd
  have hYlaw (j : ℕ) : (P.prod Q).map (Y j) = orderBookStepLaw :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ orderBookStepLaw) j).comp
      (measurePreserving_snd (μ := P) (ν := Q))).map_eq
  have hYind : iIndepFun Y (P.prod Q) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY]
    simp only [hYlaw]
    exact measurePreserving_snd.map_eq
  have hYid (j : ℕ) : IdentDistrib (Y j) (Y 0) (P.prod Q) (P.prod Q) :=
    ⟨(hY j).aemeasurable, (hY 0).aemeasurable, (hYlaw j).trans (hYlaw 0).symm⟩
  have hKY : IndepFun (fun z t ↦ K t z.1) (fun z i ↦ Y i z) (P.prod Q) :=
    indepFun_prod (measurable_pi_iff.2 hK.measurable) measurable_id
  have hA (i : Fin 4) : MeasurableSet ({move i} : Set (ℤ × ℤ)) := measurableSet_singleton _
  have hrate (i : Fin 4) : ((P.prod Q) (Y 0 ⁻¹' {move i})).toNNReal * (4 * r) = r := by
    rw [← Measure.map_apply (hY 0) (hA i), hYlaw, orderBookStepLaw_move, ← mul_assoc,
      show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_div four_ne_zero]; rfl,
      ENNReal.toNNReal_coe, one_div_mul_cancel four_ne_zero, one_mul]
  have hthin (i : Fin 4) := hrate i ▸ hK'.isPoissonProcess_marksIn hY hYind hYid hKY (hA i)
  have hthinInd := hK'.iIndepFun_marksIn hY hYind hYid hKY hA fun i j hij ↦
    disjoint_singleton.2 (move_injective.ne hij)
  have hmoves : ∀ᵐ z ∂P.prod Q, ∀ j, z.2 j ∈ range move := ae_all_iff.2 fun j ↦
    ae_of_ae_map (hY j).aemeasurable ((hYlaw j).symm ▸ orderBookStepLaw_range_move)
  have hlaw := measure_askFirst_eq hN hind hthin hthinInd hr n p
  have hwalk : (P.prod Q) {z | AskFirst n p fun i t ↦ marksIn Y {move i} (K t z.1) z}
      = Q {y | orderBookUpEvent ((n : ℤ), (p : ℤ)) y} := by
    rw [← (measurePreserving_snd (μ := P) (ν := Q)).measure_preimage
      (measurableSet_orderBookUpEvent _).nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [hmoves, measurePreserving_fst.quasiMeasurePreserving.ae
      (hK.ae_surjective (by positivity))] with z hz hsurj
    refine Iff.trans ?_ (emptiesFirst_comp_iff (hK.mono z.1) (hK.rightCont z.1) hsurj (n, p) z.2)
    simp only [orderBookWalk_eq_marksIn hz]
    rfl
  rw [measureReal_def, show μ {ω | EmptiesFirst (queueSize n (N 0 · ω) (N 1 · ω))
    (queueSize p (N 2 · ω) (N 3 · ω))} = _ from hlaw.trans hwalk]
  exact orderBookUpProb_eq_integral hn p

end MathFinLib
