/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Markets.Microstructure.KyleSequential

/-!
# Kyle's sequential auctions tend to the continuous equilibrium

Kyle (1985) splits the time interval `[0, 1]` into `N` auctions and then lets the longest of them
shrink to zero. This file proves that the coefficients of the sequential equilibrium at a time
`t < 1` tend to those of his continuous auction equilibrium:

* the price impact `λ` tends to the constant `σ_v / σ_u`;
* the variance `Σ` of the value that is left tends to `(1 − t) σ_v²`;
* the trading intensity `β` tends to `σ_u / (σ_v (1 − t))`;
* the coefficient `α` of the insider's value function tends to `σ_u / (2 σ_v)`.

The lengths `Δt_n` are arbitrary positive numbers with sum `1`, and the auctions may be chosen
differently for every `N` as long as they start at times that tend to `t`. The continuous-time model
itself is not constructed here: its coefficients enter as the values of the limits.

The restriction `t < 1` is needed for `λ`. For equal lengths the price impact of the last auction
settles near `0.85 σ_v / σ_u` (a computation, not a theorem of this file).

## The argument

It is not Kyle's own, which passes to a differential equation for `Σ`. His variable
`φ_n = 4 α_n² Σ_n / σ_u²` satisfies `φ_N = 0` and, with `x_n = 1 − 2 α_n λ_n` in `(0, 1]`,

`φ_{n−1} = φ_n + Δt_n (1 + x_n − x_n²)`  and  `x_n φ_{n−1} = Δt_n`.

So `φ_n` is at least the time `r_n` that is left after auction `n`, and summing the excess gives
`φ_n ≤ r_n + 2 √(m r_n)`, where `m` bounds the lengths. The other equation is
`α_n = α_{n−1} (1 − x_n²)`. Since `x_n ≤ Δt_n / r_{n−1}`, the product of these factors up to date
`n` is at least `1 − m (1 / r_n − 1)`, so `α` is almost constant away from the end. Its first value
is known, because `φ_0 → 1` and `Σ_0 = σ_v²`. The functions `φ` and `α` determine `λ`, `β` and `Σ`.

## Main results

* `KyleCoefficients.tendsto_of_mesh`: the limits of `λ`, `Σ`, `β` and `α` for the solutions of
  Kyle's difference equations.
* `KyleSequential.tendsto_continuousEquilibrium`: the limits of the price impact, the trading
  intensity and the conditional variance of the value in the equilibria of the model.
* `KyleSequential.tendsto_continuousEquilibrium_equalLengths`: the limits of the price impact and
  the conditional variance for `N` auctions of length `1 / N`.

## Differences from Kyle

* Kyle's Theorem 4 also gives the limit of the constant term `δ` of the value function, and uniform
  convergence of `Σ` and `δ` on all of `[0, 1]`. Neither is proved here.
* For `λ`, `β` and `α` the theorem has uniform convergence on closed intervals without `t = 1`. Here
  the auctions may vary along the sequence, which is the sequential form of the same statement.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], Theorem 3, equations (4.8) to
  (4.11), for the limits, Theorem 4 for the convergence, and equations (5.6) to (5.11) for `φ`. His
  own proof of the convergence is in equations (5.12) to (5.17).

## Tags

Kyle model, sequential auctions, continuous limit, price impact, market depth, MSC 91B26, JEL D82,
JEL G14
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology KyleSequential

namespace KyleCoefficients

variable {N : ℕ} {c : KyleCoefficients N} {σ_v σ_u : ℝ} {Δt : Fin N → ℝ}

/-- The number `x_n = 1 − 2 α_n λ_n` of an auction. -/
private noncomputable def slack (c : KyleCoefficients N) (n : Fin N) : ℝ :=
  1 - 2 * (c.α n.succ * c.lam n)

/-- Kyle's `φ = 4 α² Σ / σ_u²` at each date. -/
private noncomputable def phi (c : KyleCoefficients N) (σ_u : ℝ) (j : Fin (N + 1)) : ℝ :=
  4 * c.α j ^ 2 * c.errVar j / σ_u ^ 2

namespace IsSolution

private lemma slack_pos (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) : 0 < c.slack n := by
  unfold slack; linarith [h.alpha_mul_lam_lt hv hu hΔ n]

private lemma slack_le_one (h : c.IsSolution σ_v σ_u Δt) (n : Fin N) : c.slack n ≤ 1 := by
  unfold slack; linarith [mul_nonneg (h.alpha_nonneg n.succ) (h.lam_pos n).le]

/-- The price impact, from the value function before the auction. -/
private lemma alpha_mul_lam_mul (h : c.IsSolution σ_v σ_u Δt) (n : Fin N) :
    2 * c.α n.castSucc * c.lam n * (1 + c.slack n) = 1 := by
  have h1 := h.alpha_eq n
  rw [eq_div_iff (by linarith [h.secondOrder n])] at h1
  unfold slack
  linear_combination h1

/-- One auction multiplies `α` by `1 − x²`. -/
private lemma alpha_succ (h : c.IsSolution σ_v σ_u Δt) (n : Fin N) :
    c.α n.succ = c.α n.castSucc * (1 - c.slack n ^ 2) := by
  refine mul_right_cancel₀ (mul_pos two_pos (h.lam_pos n)).ne' ?_
  have h1 : c.α n.succ * (2 * c.lam n) = 1 - c.slack n := by unfold slack; ring
  linear_combination h1 - (1 - c.slack n) * h.alpha_mul_lam_mul n

private lemma slack_mul_phi (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) : c.slack n * c.phi σ_u n.castSucc = Δt n := by
  have hx := h.slack_pos hv hu hΔ n
  have h1 : c.α n.castSucc ^ 2 * c.errVar n.castSucc = σ_u ^ 2 * Δt n / (4 * c.slack n) :=
    h.rho_castSucc hv hu hΔ n
  rw [phi, mul_assoc 4, h1]
  field_simp

/-- Kyle's difference equation for `φ`. -/
private lemma phi_castSucc (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (n : Fin N) :
    c.phi σ_u n.castSucc
      = c.phi σ_u n.succ + Δt n * (1 + c.slack n - c.slack n ^ 2) := by
  have h1 : c.errVar n.castSucc = (1 + c.slack n) * c.errVar n.succ := by
    rw [h.errVar_castSucc]; unfold slack; ring
  have h2 : c.phi σ_u n.succ = c.phi σ_u n.castSucc * ((1 - c.slack n) ^ 2 * (1 + c.slack n)) := by
    unfold phi; rw [h.alpha_succ n, h1]; ring
  rw [← h.slack_mul_phi hv hu hΔ n, h2]
  ring

/-- `φ` is the time that is left, up to an error that vanishes with the mesh `m`. -/
private lemma phi_mem_Icc (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (hsum : ∑ n, Δt n = 1) {m : ℝ} (hm : ∀ n, Δt n ≤ m) (j : Fin (N + 1)) :
    0 ≤ 1 - Fin.partialSum Δt j ∧ 1 - Fin.partialSum Δt j ≤ c.phi σ_u j ∧
      c.phi σ_u j ≤ 1 - Fin.partialSum Δt j + 2 * √(m * (1 - Fin.partialSum Δt j)) := by
  induction j using Fin.reverseInduction with
  | last =>
    have : Fin.partialSum Δt (Fin.last N) = 1 := by
      rw [← hsum, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]
    simp [this, phi, h.alpha_last]
  | cast n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hx := h.slack_pos hv hu hΔ n
    have hx1 := h.slack_le_one n
    have hd := hΔ n
    have hdm := hm n
    have h3 := h.slack_mul_phi hv hu hΔ n
    have h4 := h.phi_castSucc hv hu hΔ n
    rw [Fin.partialSum_succ] at h0 h1 h2
    set r := 1 - Fin.partialSum Δt n.castSucc
    have hr : 1 - (Fin.partialSum Δt n.castSucc + Δt n) = r - Δt n :=
      sub_add_eq_sub_sub _ _ _
    rw [hr] at h0 h1 h2
    have hr0 : 0 < r := by linarith
    have hlow : r ≤ c.phi σ_u n.castSucc := by
      nlinarith [mul_nonneg hd.le (mul_nonneg hx.le (sub_nonneg.2 hx1))]
    refine ⟨hr0.le, hlow, ?_⟩
    have h5 : c.slack n * r ≤ Δt n := by rw [← h3]; gcongr
    have h6 : Δt n * c.slack n ≤ 2 * √(m * r) - 2 * √(m * (r - Δt n)) := by
      have ha := Real.sq_sqrt (mul_nonneg (hd.le.trans hdm) hr0.le)
      have hb := Real.sq_sqrt (mul_nonneg (hd.le.trans hdm) h0)
      have hab : √(m * (r - Δt n)) ≤ √(m * r) := Real.sqrt_le_sqrt (by nlinarith)
      have hpos : 0 < √(m * r) := Real.sqrt_pos.2 (by nlinarith)
      have hb0 := Real.sqrt_nonneg (m * (r - Δt n))
      have h7 : m * Δt n ≤ 2 * √(m * r) * (√(m * r) - √(m * (r - Δt n))) := by nlinarith
      have h8 : √(m * r) * c.slack n ≤ m := by
        refine le_of_sq_le_sq ?_ (hd.le.trans hdm)
        rw [mul_pow, ha]
        have : r * c.slack n ^ 2 ≤ m := by nlinarith
        nlinarith
      refine le_of_mul_le_mul_left ?_ hpos
      nlinarith
    nlinarith [mul_nonneg hd.le (sq_nonneg (c.slack n))]

private lemma slack_le (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (hsum : ∑ n, Δt n = 1) {m : ℝ} (hm : ∀ n, Δt n ≤ m) {n : Fin N}
    (hn : Fin.partialSum Δt n.castSucc < 1) :
    c.slack n ≤ Δt n / (1 - Fin.partialSum Δt n.castSucc) := by
  rw [le_div_iff₀ (sub_pos.2 hn), ← h.slack_mul_phi hv hu hΔ n]
  exact mul_le_mul_of_nonneg_left (h.phi_mem_Icc hv hu hΔ hsum hm _).2.1
    (h.slack_pos hv hu hΔ n).le

/-- Away from the end, `α` stays close to its first value. -/
private lemma alpha_mem_Icc (h : c.IsSolution σ_v σ_u Δt) (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hΔ : ∀ n, 0 < Δt n) (hsum : ∑ n, Δt n = 1) {m : ℝ} (hm : ∀ n, Δt n ≤ m) (j : Fin (N + 1))
    (hj : Fin.partialSum Δt j < 1) :
    c.α 0 * (1 - m * ((1 - Fin.partialSum Δt j)⁻¹ - 1)) ≤ c.α j ∧ c.α j ≤ c.α 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ n ih =>
    have hd := hΔ n
    have hdm := hm n
    rw [Fin.partialSum_succ] at hj ⊢
    obtain ⟨h1, h2⟩ := ih (by linarith)
    have hx := h.slack_pos hv hu hΔ n
    have hx1 := h.slack_le_one n
    have h3 := h.slack_le hv hu hΔ hsum hm (n := n) (by linarith)
    have h0 := h.alpha_nonneg 0
    have hA := h.alpha_nonneg n.castSucc
    have he : 0 ≤ Fin.partialSum Δt n.castSucc := by
      rw [Fin.partialSum]
      exact List.sum_nonneg fun a ha ↦ by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take ha); exact (hΔ k).le
    set r := 1 - Fin.partialSum Δt n.castSucc
    have hr : 1 - (Fin.partialSum Δt n.castSucc + Δt n) = r - Δt n :=
      sub_add_eq_sub_sub _ _ _
    rw [hr]
    have hr' : 0 < r - Δt n := by linarith
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 (by linarith)
    have h4 : c.slack n ^ 2 ≤ m * ((r - Δt n)⁻¹ - r⁻¹) := by
      calc c.slack n ^ 2 ≤ (Δt n / r) ^ 2 := by gcongr
        _ = Δt n * (Δt n / (r * r)) := by rw [div_pow, sq, sq, mul_div_assoc]
        _ ≤ m * (Δt n / (r * (r - Δt n))) := by gcongr <;> linarith
        _ = _ := by rw [inv_sub_inv hr'.ne' hr0.ne', sub_sub_cancel, mul_comm r]
    rw [h.alpha_succ n]
    have h5 : c.slack n ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1
    have h6 : 0 ≤ m * (r⁻¹ - 1) := mul_nonneg (hd.le.trans hdm) (by linarith)
    refine ⟨?_, by nlinarith [sq_nonneg (c.slack n)]⟩
    calc c.α 0 * (1 - m * ((r - Δt n)⁻¹ - 1))
        ≤ c.α 0 * (1 - m * (r⁻¹ - 1)) * (1 - c.slack n ^ 2) := by
          rw [mul_assoc]
          gcongr
          nlinarith [mul_nonneg h6 (sq_nonneg (c.slack n))]
      _ ≤ _ := by gcongr

end IsSolution

/-- **Kyle's coefficients tend to those of the continuous equilibrium** (Kyle 1985, Theorem 4,
without `δ` and without uniformity up to `t = 1`). Take solutions of Kyle's difference equations
with common `σ_v` and `σ_u`. Let the `N i` auctions have positive lengths with sum `1`, none longer
than `m i → 0`, and let auction `n i` start at a time that tends to `t < 1`. Then the price impact
tends to `σ_v / σ_u`, the error variance to `(1 - t) σ_v²`, the trading intensity to
`σ_u / (σ_v (1 - t))` and the quadratic coefficient of the value function to `σ_u / (2 σ_v)`. -/
theorem tendsto_of_mesh {ι : Type*} {l : Filter ι} {N : ι → ℕ} {c : ∀ i, KyleCoefficients (N i)}
    {Δt : ∀ i, Fin (N i) → ℝ} {m : ι → ℝ} {t : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u)
    (hc : ∀ i, (c i).IsSolution σ_v σ_u (Δt i)) (hΔ : ∀ i n, 0 < Δt i n)
    (hsum : ∀ i, ∑ n, Δt i n = 1) (hm : ∀ i n, Δt i n ≤ m i) (hm0 : Tendsto m l (𝓝 0))
    {n : ∀ i, Fin (N i)} (hn : Tendsto (fun i ↦ Fin.partialSum (Δt i) (n i).castSucc) l (𝓝 t))
    (ht : t < 1) :
    Tendsto (fun i ↦ (c i).lam (n i)) l (𝓝 (σ_v / σ_u)) ∧
      Tendsto (fun i ↦ (c i).errVar (n i).castSucc) l (𝓝 ((1 - t) * σ_v ^ 2)) ∧
      Tendsto (fun i ↦ (c i).β (n i)) l (𝓝 (σ_u / (σ_v * (1 - t)))) ∧
      Tendsto (fun i ↦ (c i).α (n i).castSucc) l (𝓝 (σ_u / (2 * σ_v))) := by
  have ht' : 0 < 1 - t := sub_pos.2 ht
  have hev : ∀ᶠ i in l, Fin.partialSum (Δt i) (n i).castSucc < 1 := hn.eventually_lt_const ht
  have hr : Tendsto (fun i ↦ 1 - Fin.partialSum (Δt i) (n i).castSucc) l (𝓝 (1 - t)) :=
    hn.const_sub 1
  have hx : Tendsto (fun i ↦ (c i).slack (n i)) l (𝓝 0) := by
    have h1 := hm0.div hr ht'.ne'
    rw [zero_div] at h1
    refine squeeze_zero' (.of_forall fun i ↦ ((hc i).slack_pos hv hu (hΔ i) _).le) ?_ h1
    filter_upwards [hev] with i hi
    refine ((hc i).slack_le hv hu (hΔ i) (hsum i) (hm i) hi).trans ?_
    exact div_le_div_of_nonneg_right (hm i _) (sub_pos.2 hi).le
  have hphi {j : ∀ i, Fin (N i + 1)} {s : ℝ}
      (hj : Tendsto (fun i ↦ 1 - Fin.partialSum (Δt i) (j i)) l (𝓝 s)) :
      Tendsto (fun i ↦ (c i).phi σ_u (j i)) l (𝓝 s) := by
    have h1 := hj.add (((hm0.mul hj).sqrt).const_mul 2)
    simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hj h1
      (fun i ↦ ((hc i).phi_mem_Icc hv hu (hΔ i) (hsum i) (hm i) _).2.1)
      fun i ↦ ((hc i).phi_mem_Icc hv hu (hΔ i) (hsum i) (hm i) _).2.2
  have hα0 : Tendsto (fun i ↦ (c i).α 0) l (𝓝 (σ_u / (2 * σ_v))) := by
    have h0 := hphi (j := fun _ ↦ 0) (s := 1) (by simpa using tendsto_const_nhds)
    have h1 := h0.sqrt.mul_const (σ_u / (2 * σ_v))
    rw [Real.sqrt_one, one_mul] at h1
    refine h1.congr fun i ↦ ?_
    have h2 : (c i).phi σ_u 0 = (2 * (c i).α 0 * σ_v / σ_u) ^ 2 := by
      rw [phi, (hc i).errVar_zero]; ring
    have h3 := (hc i).alpha_nonneg 0
    rw [h2, Real.sqrt_sq (by positivity)]
    field_simp
  have hα : Tendsto (fun i ↦ (c i).α (n i).castSucc) l (𝓝 (σ_u / (2 * σ_v))) := by
    have h1 := hα0.mul ((hm0.mul ((hr.inv₀ ht'.ne').sub_const 1)).const_sub 1)
    rw [zero_mul, sub_zero, mul_one] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hα0 ?_ ?_ <;>
      filter_upwards [hev] with i hi
    · exact ((hc i).alpha_mem_Icc hv hu (hΔ i) (hsum i) (hm i) _ hi).1
    · exact ((hc i).alpha_mem_Icc hv hu (hΔ i) (hsum i) (hm i) _ hi).2
  have hapos (i : ι) : 0 < (c i).α (n i).castSucc := by
    have h1 := (hc i).alpha_mul_lam_mul (n i)
    refine lt_of_le_of_ne ((hc i).alpha_nonneg _) fun h0 ↦ ?_
    rw [← h0] at h1; norm_num at h1
  refine ⟨?_, ?_, ?_, hα⟩
  · have h1 := ((hα.const_mul 2).mul (hx.const_add 1)).inv₀ (by positivity)
    rw [show (2 * (σ_u / (2 * σ_v)) * (1 + 0))⁻¹ = σ_v / σ_u by
      rw [add_zero, mul_one]; field_simp] at h1
    refine h1.congr fun i ↦ ?_
    exact inv_eq_of_mul_eq_one_right (by linear_combination (hc i).alpha_mul_lam_mul (n i))
  · have h1 := ((hphi hr).mul_const (σ_u ^ 2)).div ((hα.pow 2).const_mul 4) (by positivity)
    rw [show (1 - t) * σ_u ^ 2 / (4 * (σ_u / (2 * σ_v)) ^ 2) = (1 - t) * σ_v ^ 2 by
      field_simp; ring] at h1
    refine h1.congr fun i ↦ ?_
    have := hapos i
    change (c i).phi σ_u (n i).castSucc * σ_u ^ 2 / (4 * (c i).α (n i).castSucc ^ 2) = _
    unfold phi
    field_simp
  · have h1 := (hα.const_mul 2).div (hphi hr) ht'.ne'
    rw [show 2 * (σ_u / (2 * σ_v)) / (1 - t) = σ_u / (σ_v * (1 - t)) by field_simp] at h1
    refine h1.congr fun i ↦ ?_
    have h2 := (hc i).beta_eq (n i)
    have h3 := (hc i).slack_mul_phi hv hu (hΔ i) (n i)
    have h4 := (hc i).alpha_mul_lam_mul (n i)
    have h5 := (hc i).slack_pos hv hu (hΔ i) (n i)
    have h6 := (hc i).lam_pos (n i)
    have h7 := hΔ i (n i)
    have h8 : 0 < (c i).phi σ_u (n i).castSucc := by
      rw [← h3] at h7; exact (pos_iff_pos_of_mul_pos h7).1 h5
    rw [show 1 - 2 * (c i).α (n i).succ * (c i).lam (n i) = (c i).slack (n i) by
        unfold slack; ring,
      show 2 * (c i).lam (n i) * (1 - (c i).α (n i).succ * (c i).lam (n i))
        = (c i).lam (n i) * (1 + (c i).slack (n i)) by unfold slack; ring,
      eq_div_iff (by positivity), ← h3] at h2
    change 2 * (c i).α (n i).castSucc / (c i).phi σ_u (n i).castSucc = (c i).β (n i)
    rw [div_eq_iff h8.ne']
    refine mul_left_cancel₀ (by positivity :
      (c i).slack (n i) * ((c i).lam (n i) * (1 + (c i).slack (n i))) ≠ 0) ?_
    linear_combination (c i).slack (n i) * h4 - h2

end KyleCoefficients

namespace KyleSequential

/-- **Kyle's sequential auctions tend to the continuous equilibrium.** Take any equilibria, with
prices affine in the current order flow, of models that share `p₀`, `σ_v` and `σ_u` and whose
auctions have lengths with sum `1`, none longer than `m i → 0`. At auctions that start at times
tending to `t < 1`:

* the price moves by `lam i` times the order flow, and `lam i → σ_v / σ_u`;
* the insider orders `β i * Δt` times the gap between value and price, and
  `β i → σ_u / (σ_v (1 - t))`;
* the variance of the value given the past order flow is `S i → (1 - t) σ_v²`. -/
theorem tendsto_continuousEquilibrium {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    {V : ∀ i, Ω i → ℝ} {U X : ∀ i, Fin (N i) → Ω i → ℝ} {p₀ σ_v σ_u t : ℝ}
    {Δt : ∀ i, Fin (N i) → ℝ} {P : ∀ i, Fin (N i) → (Fin (N i) → ℝ) → ℝ} {m : ι → ℝ}
    (h : ∀ i, KyleSequentialModel (μ i) (V i) (U i) p₀ σ_v σ_u (Δt i))
    (hP : ∀ i, IsAffineInFlow (P i))
    (he : ∀ i, IsKyleSequentialEquilibrium (μ i) (V i) (U i) p₀ (P i) (X i))
    (hsum : ∀ i, ∑ n, Δt i n = 1) (hm : ∀ i n, Δt i n ≤ m i) (hm0 : Tendsto m l (𝓝 0))
    {n : ∀ i, Fin (N i)} (hn : Tendsto (fun i ↦ Fin.partialSum (Δt i) (n i).castSucc) l (𝓝 t))
    (ht : t < 1) :
    ∃ lam β S : ι → ℝ,
      (∀ i, price p₀ (P i) (X i + U i) (n i).succ =ᵐ[μ i] fun ω ↦
        price p₀ (P i) (X i + U i) (n i).castSucc ω + lam i * (X i (n i) ω + U i (n i) ω)) ∧
      (∀ i, X i (n i) =ᵐ[μ i] fun ω ↦
        β i * Δt i (n i) * (V i ω - price p₀ (P i) (X i + U i) (n i).castSucc ω)) ∧
      (∀ i, Var[V i; μ i | flowInfo (X i + U i) (n i).castSucc] =ᵐ[μ i] fun _ ↦ S i) ∧
      Tendsto lam l (𝓝 (σ_v / σ_u)) ∧ Tendsto β l (𝓝 (σ_u / (σ_v * (1 - t)))) ∧
      Tendsto S l (𝓝 ((1 - t) * σ_v ^ 2)) := by
  choose c hc _ hr using fun i ↦ kyleSequentialEquilibrium (h i)
  replace hc (i : ι) := (hc i (c i)).2 rfl
  replace hr (i : ι) := (hr i _ _ (hP i) (he i)).1 (n i)
  refine ⟨fun i ↦ (c i).lam (n i), fun i ↦ (c i).β (n i), fun i ↦ (c i).errVar (n i).castSucc,
    fun i ↦ (hr i).2.1, fun i ↦ (hr i).1,
    fun i ↦ ((he i).condVar_and_condExp_profit (h i) (hc i) (hP i)).1 _, ?_⟩
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · rw [filter_eq_bot_of_isEmpty l]; exact ⟨tendsto_bot, tendsto_bot, tendsto_bot⟩
  obtain ⟨h1, h2, h3, -⟩ := KyleCoefficients.tendsto_of_mesh (h i).σ_v_pos (h i).σ_u_pos hc
    (fun i ↦ (h i).Δt_pos) hsum hm hm0 hn ht
  exact ⟨h1, h3, h2⟩

/-- **Auctions of equal length.** In any equilibria, with prices affine in the current order flow,
of models that share `p₀`, `σ_v` and `σ_u` and have `N i → ∞` auctions of length `1 / N i`, the
price impact of the auctions `n i` with `n i / N i → t < 1` tends to `σ_v / σ_u`, and the variance
of the value given the order flow before them tends to `(1 - t) σ_v²`. -/
theorem tendsto_continuousEquilibrium_equalLengths {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    {V : ∀ i, Ω i → ℝ} {U X : ∀ i, Fin (N i) → Ω i → ℝ} {p₀ σ_v σ_u t : ℝ}
    {P : ∀ i, Fin (N i) → (Fin (N i) → ℝ) → ℝ}
    (h : ∀ i, KyleSequentialModel (μ i) (V i) (U i) p₀ σ_v σ_u fun _ ↦ 1 / (N i : ℝ))
    (hP : ∀ i, IsAffineInFlow (P i))
    (he : ∀ i, IsKyleSequentialEquilibrium (μ i) (V i) (U i) p₀ (P i) (X i))
    (hN : Tendsto N l atTop) {n : ∀ i, Fin (N i)}
    (hn : Tendsto (fun i ↦ (n i : ℝ) / N i) l (𝓝 t)) (ht : t < 1) :
    ∃ lam S : ι → ℝ,
      (∀ i, price p₀ (P i) (X i + U i) (n i).succ =ᵐ[μ i] fun ω ↦
        price p₀ (P i) (X i + U i) (n i).castSucc ω + lam i * (X i (n i) ω + U i (n i) ω)) ∧
      (∀ i, Var[V i; μ i | flowInfo (X i + U i) (n i).castSucc] =ᵐ[μ i] fun _ ↦ S i) ∧
      Tendsto lam l (𝓝 (σ_v / σ_u)) ∧ Tendsto S l (𝓝 ((1 - t) * σ_v ^ 2)) := by
  have hN0 (i : ι) : (N i : ℝ) ≠ 0 := by exact_mod_cast (n i).pos.ne'
  obtain ⟨lam, β, S, h1, -, h2, h3, -, h4⟩ := tendsto_continuousEquilibrium h hP he
    (fun i ↦ by simp [hN0 i]) (fun _ _ ↦ le_rfl)
    (by simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ).comp hN))
    (n := n) (by simpa [Fin.partialSum, List.ofFn_const, div_eq_mul_inv] using hn) ht
  exact ⟨lam, S, h1, h2, h3, h4⟩

end KyleSequential

end MathFinLib
