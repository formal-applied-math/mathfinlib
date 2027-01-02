/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Markets.Microstructure.KyleSequential
public import Mathlib.Analysis.PSeries

/-!
# Kyle's auctions tend to the continuous equilibrium

Kyle (1985) solves his model with `N` auctions of arbitrary lengths. When the auctions are equal
and their number grows, the discrete equilibria converge to the continuous-time model: at any
fraction `t < 1` of the interval, the remaining variance of the value tends to `(1 − t) Σ₀` and
the price impact of an auction tends to the constant `√Σ₀ / σ_u` of the continuous model. This
file proves that, in the form: for every `ε` there are a window `δ` and a size `K` such that, for
every `N ≥ K`, every solution `c` of the difference equations with `N` auctions of length `1/N`,
and every date `n` with `|n/N − t| ≤ δ`, the variance `c.errVar n` is within `ε` of `(1 − t)σ_v²`
and the impact `c.lam n` of the auction at `n` is within `ε` of `σ_v/σ_u`. Equivalently: along
dates `n/N → t`, `Σ_n → (1 − t)Σ₀` and `λ_n → √Σ₀/σ_u`.

The claim fails at `t = 1`: the last auctions form a boundary layer, where the impact of the last
auction stays a fixed constant strictly between `0` and `σ_v/σ_u` (numerically about `0.85 σ_v/σ_u`),
not `σ_v/σ_u`. Uniformity also fails on the window `0 ≤ n/N ≤ t`: the variance at the start of the
interval is `Σ₀` at every `N`.

## The argument

Count the auctions from the end. The dimensionless numbers `q_k = α_{N−k} λ_{N−k−1}` of the
unique solution (`KyleCoefficients.IsSolution`) satisfy a recursion that does not know the length
of the auctions: `q_0 = 0` (the last auction) and `8 q_{k+1}² (1 − q_{k+1}) (1 − 2 q_k) =
1 − 2 q_{k+1}`. For `e_k = 1/2 − q_k` this says `e_k − e_{k+1} = 2 e_k e_{k+1}(1 + 2 e_{k+1} −
4 e_{k+1}²)`, hence `1/e_{k+1} = 1/e_k + 2(1 + 2 e_{k+1} − 4 e_{k+1}²)` with the second factor in
`[1, 5/4]`. Two inductions give `e_k ≤ 1/(2(k+1))` and, for `k ≥ 1`, `e_k ≥ 1/(2(k+2+log k))`,
so `q_k → 1/2` and the deficit `1/(k+1) − 2e_k` is at most `(1 + log k)/(k+1)²`. Each factor
`1 + 2 e_i` splits as `(i+2)/(i+1)` times `1 − d_i` with `d_i` controlled by the deficit, so the
products `∏ (1 + 2 e_i)` over a window are the telescoping product `∏ (i+2)/(i+1)` up to a
factor `1 − Σ d_i` that tends to `1` on any window that slides to infinity: with `m` the number
of auctions still to come, `Σ = σ_v² / ∏_{i ∈ [m, N)} (1 + 2 e_i) → (1 − t)σ_v²` when
`m/N → 1 − t`. The impact follows from `2 λ_n² (1 − q) σ_u² Δt = (1 − 2 q) Σ_{n+1}`: writing the
factors out, `λ_n² (σ_u/σ_v)²` is squeezed between `1 − O(1/N + f + 2 e_m)` and `1 + O(Σ d_i)`
with `f` the scaled deficit at `m`, and every error term tends to `0` uniformly on the window.

## Main results

* `MathFinLib.kyleContinuousLimit`: for auctions of length `1/N`, uniformly at dates `n/N → t <
  1`, the remaining variance tends to `(1 − t)σ_v²` and the price impact to `σ_v/σ_u`.
* `MathFinLib.kyleContinuousLimitEquilibrium`: the same for any equilibrium of the market model
  whose price rule is affine in the current order flow: at dates `n/N → t` its price moves by a
  factor within `ε` of `σ_v/σ_u` per unit of order flow.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], §5, for the model and the
  continuous limit. The text of the paper was not available to us; the limit is proved here from
  the difference equations, whose provenance is the next reference.
* [U. Çetin and K. Larsen, *Is Kyle's equilibrium model stable?*][CetinLarsen2023], Theorem 2.1,
  for the difference equations. Their stability result (the best-response iterations diverge for
  three or more auctions) is about fixed-point iteration, not about this limit.

## Tags

Kyle model, sequential auctions, continuous limit, price impact, market depth, MSC 91B26,
JEL D82, JEL G14
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

namespace KyleLimitAux

/-! ## The backward sequence of the roots -/

/-- The root in `[0, 1/2)` of `2 s q ^ 2 * (1 - q) = (1 - 2 * q) * ρ` when it exists, and `0`
otherwise. The sequence below feeds it only arguments for which it exists. -/
private noncomputable def kyleRoot (s ρ : ℝ) : ℝ :=
  if h : 0 < s ∧ 0 ≤ ρ then (existsUnique_kyleCubic h.1 h.2).choose else 0

private theorem kyleRoot_spec {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) :
    (0 ≤ kyleRoot s ρ ∧ kyleRoot s ρ < 1 / 2) ∧
      2 * s * kyleRoot s ρ ^ 2 * (1 - kyleRoot s ρ) = (1 - 2 * kyleRoot s ρ) * ρ := by
  rw [kyleRoot]
  split
  · exact (existsUnique_kyleCubic hs hρ).choose_spec.1
  · next hneg => exact absurd ⟨hs, hρ⟩ hneg

private theorem kyleRoot_unique {s ρ q : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) (hq0 : 0 ≤ q)
    (hq1 : q < 1 / 2) (hc : 2 * s * q ^ 2 * (1 - q) = (1 - 2 * q) * ρ) : kyleRoot s ρ = q :=
  (existsUnique_kyleCubic hs hρ).unique
    ⟨⟨(kyleRoot_spec hs hρ).1.1, (kyleRoot_spec hs hρ).1.2⟩, (kyleRoot_spec hs hρ).2⟩
    ⟨⟨hq0, hq1⟩, hc⟩

/-- The backward sequence of `α ^ 2 * Σ` counted in auctions from the end, in units of `s`:
`ρ₀ = 0` (no auction left) and `ρ_{k+1} = s / (4 (1 − 2 q_k))`, where `q_k` is the root with
parameter `ρ_k`. -/
private noncomputable def kyleRhoSeq (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => s / (4 * (1 - 2 * kyleRoot s (kyleRhoSeq s k)))

private theorem kyleRhoSeq_succ (s : ℝ) (k : ℕ) :
    kyleRhoSeq s (k + 1) = s / (4 * (1 - 2 * kyleRoot s (kyleRhoSeq s k))) :=
  rfl

private theorem kyleRhoSeq_nonneg {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 ≤ kyleRhoSeq s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 := ((kyleRoot_spec hs ih).1).2
    rw [kyleRhoSeq_succ]
    exact div_nonneg hs.le (by linarith)

/-- The last auction's root is `0`: with no later profit at stake, the cubic degenerates. -/
private theorem kyleRoot_zero {s : ℝ} (hs : 0 < s) : kyleRoot s 0 = 0 :=
  kyleRoot_unique hs (le_of_eq rfl) (by norm_num) (by norm_num) (by ring)

/-- Twice the distance of the root at `k` auctions left from the fixed point `1/2`. -/
private noncomputable def kyleE (s : ℝ) (k : ℕ) : ℝ := 1 / 2 - kyleRoot s (kyleRhoSeq s k)

private theorem kyleE_pos {s : ℝ} (hs : 0 < s) (k : ℕ) : 0 < kyleE s k :=
  sub_pos.2 ((kyleRoot_spec hs (kyleRhoSeq_nonneg hs k)).1).2

private theorem kyleE_le_half {s : ℝ} (hs : 0 < s) (k : ℕ) : kyleE s k ≤ 1 / 2 := by
  have h := ((kyleRoot_spec hs (kyleRhoSeq_nonneg hs k)).1).1
  rw [kyleE]
  linarith

private theorem kyleE_zero {s : ℝ} (hs : 0 < s) : kyleE s 0 = 1 / 2 := by
  rw [kyleE, show kyleRhoSeq s 0 = 0 from rfl, kyleRoot_zero hs]
  ring

private theorem kyleE_root {s : ℝ} (k : ℕ) :
    1 / 2 - kyleE s k = kyleRoot s (kyleRhoSeq s k) := by rw [kyleE]; ring

/-- The roots do not know the unit `s`: only the ratio `ρ / s` matters, and the recursion is
scale-free. -/
private theorem kyleRoot_sIndep {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (k : ℕ) :
    kyleRoot s (kyleRhoSeq s k) = kyleRoot s' (kyleRhoSeq s' k) := by
  induction k with
  | zero =>
    rw [show kyleRhoSeq s 0 = 0 from rfl, show kyleRhoSeq s' 0 = 0 from rfl, kyleRoot_zero hs,
      kyleRoot_zero hs']
  | succ k ih =>
    have hy' := (kyleRoot_spec hs' (kyleRhoSeq_nonneg hs' (k + 1))).1
    have hys := (kyleRoot_spec hs' (kyleRhoSeq_nonneg hs' (k + 1))).2
    rw [kyleRhoSeq_succ] at hy' hys
    rw [← ih] at hy' hys
    have hlt := ((kyleRoot_spec hs (kyleRhoSeq_nonneg hs k)).1).2
    set R := kyleRoot s (kyleRhoSeq s k) with hRdef
    set Y := kyleRoot s' (s' / (4 * (1 - 2 * R))) with hYdef
    have hDpos : (0:ℝ) < 4 * (1 - 2 * R) := by linarith
    -- the `s'`-equation of `Y`, in multiplier form
    have h1 : 2 * s' * Y ^ 2 * (1 - Y) * (4 * (1 - 2 * R)) = (1 - 2 * Y) * s' := by
      have h1' := congrArg (fun x : ℝ => x * (4 * (1 - 2 * R))) hys
      rw [mul_comm (1 - 2 * Y) (s' / (4 * (1 - 2 * R))), div_mul_eq_mul_div,
        div_mul_cancel₀ _ (ne_of_gt hDpos), mul_comm s' (1 - 2 * Y)] at h1'
      exact h1'
    -- rescale: the same equation with `s` in place of `s'`
    have h2 : 2 * s * Y ^ 2 * (1 - Y) * (4 * (1 - 2 * R)) = (1 - 2 * Y) * s := by
      apply mul_right_cancel₀ (ne_of_gt hs')
      calc 2 * s * Y ^ 2 * (1 - Y) * (4 * (1 - 2 * R)) * s'
          = s * (2 * s' * Y ^ 2 * (1 - Y) * (4 * (1 - 2 * R))) := by ring
        _ = s * ((1 - 2 * Y) * s') := by rw [h1]
        _ = (1 - 2 * Y) * s * s' := by ring
    -- so `Y` satisfies the cubic that defines the `s`-root
    have hy2 : 2 * s * Y ^ 2 * (1 - Y) = (1 - 2 * Y) * (s / (4 * (1 - 2 * R))) := by
      rw [mul_comm (1 - 2 * Y) (s / (4 * (1 - 2 * R))), div_mul_eq_mul_div,
        eq_div_iff hDpos.ne', mul_comm s (1 - 2 * Y)]
      exact h2
    rw [kyleRhoSeq_succ, kyleRhoSeq_succ]
    conv_rhs => rw [← ih]
    exact kyleRoot_unique hs
      ((kyleRhoSeq_nonneg hs (k + 1)).trans_eq (kyleRhoSeq_succ s k)) hy'.1 hy'.2 hy2

/-- The `e`-sequence does not know the unit `s` either. -/
private theorem kyleE_sIndep {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (k : ℕ) :
    kyleE s k = kyleE s' k := by
  simp only [kyleE, kyleRoot_sIndep hs hs' k]

/-- The step of the roots: `8 q_{k+1}² (1 − q_{k+1}) (1 − 2 q_k) = 1 − 2 q_{k+1}`. -/
private theorem kyleRoot_step {s : ℝ} (hs : 0 < s) (k : ℕ) :
    8 * kyleRoot s (kyleRhoSeq s (k + 1)) ^ 2 * (1 - kyleRoot s (kyleRhoSeq s (k + 1))) *
      (1 - 2 * kyleRoot s (kyleRhoSeq s k)) = 1 - 2 * kyleRoot s (kyleRhoSeq s (k + 1)) := by
  rw [kyleRhoSeq_succ]
  have h1 := (kyleRoot_spec hs (kyleRhoSeq_nonneg hs (k + 1))).2
  rw [kyleRhoSeq_succ] at h1
  have hlt := ((kyleRoot_spec hs (kyleRhoSeq_nonneg hs k)).1).2
  have hd : 0 < 4 * (1 - 2 * kyleRoot s (kyleRhoSeq s k)) := by linarith
  rw [mul_comm (1 - 2 * kyleRoot s (s / (4 * (1 - 2 * kyleRoot s (kyleRhoSeq s k)))))
    (s / (4 * (1 - 2 * kyleRoot s (kyleRhoSeq s k))))] at h1
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne'] at h1
  refine mul_left_cancel₀ hs.ne' ?_
  linear_combination h1

/-- The recursion of `e`: `e_k − e_{k+1} = 2 e_k e_{k+1} (1 + 2 e_{k+1} − 4 e_{k+1}²)`. -/
private theorem kyleE_rec {s : ℝ} (hs : 0 < s) (k : ℕ) :
    kyleE s k - kyleE s (k + 1) =
      2 * kyleE s k * kyleE s (k + 1) *
        (1 + 2 * kyleE s (k + 1) - 4 * kyleE s (k + 1) ^ 2) := by
  have h := kyleRoot_step hs k
  rw [show kyleRoot s (kyleRhoSeq s k) = 1 / 2 - kyleE s k from by rw [kyleE]; ring,
    show kyleRoot s (kyleRhoSeq s (k + 1)) = 1 / 2 - kyleE s (k + 1) from by rw [kyleE]; ring] at h
  linear_combination (norm := ring_nf) (1 / 2 : ℝ) * h

/-- The second factor of the recursion lies in `[1, 5/4]` on `[0, 1/2]`. -/
private theorem kyleE_factor {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    (1:ℝ) ≤ 1 + 2 * e - 4 * e ^ 2 ∧ 1 + 2 * e - 4 * e ^ 2 ≤ 5 / 4 :=
  ⟨by nlinarith, by nlinarith [sq_nonneg (2 * e - 1 / 2)]⟩

/-- The reciprocal form of the recursion. -/
private theorem kyleE_inv_rec {s : ℝ} (hs : 0 < s) (k : ℕ) :
    1 / kyleE s (k + 1) =
      1 / kyleE s k + 2 * (1 + 2 * kyleE s (k + 1) - 4 * kyleE s (k + 1) ^ 2) := by
  have h1 := kyleE_pos hs k
  have h2 := kyleE_pos hs (k + 1)
  have h3 := kyleE_rec hs k
  field_simp
  linear_combination (norm := ring_nf) h3

/-- `1/e_k ≥ 2 (k+1)`. -/
private theorem kyleE_inv_ge {s : ℝ} (hs : 0 < s) (k : ℕ) : 2 * (k + 1 : ℝ) ≤ 1 / kyleE s k := by
  induction k with
  | zero => rw [kyleE_zero hs]; norm_num
  | succ k ih =>
    have h1 := kyleE_factor (kyleE_pos hs (k + 1)).le (kyleE_le_half hs (k + 1))
    have hrec := kyleE_inv_rec hs k
    have h2 : 0 ≤ 2 * kyleE s (k + 1) - 4 * kyleE s (k + 1) ^ 2 := by linarith
    push_cast
    linarith [hrec, ih, h2]

/-- The upper bound `e_k ≤ 1/(2 (k+1))`. -/
private theorem kyleE_le {s : ℝ} (hs : 0 < s) (k : ℕ) : kyleE s k ≤ 1 / (2 * (k + 1 : ℝ)) := by
  have h1 := kyleE_pos hs k
  have h2 := kyleE_inv_ge hs k
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * ((k:ℝ) + 1))]
  have h3 : 2 * ((k:ℝ) + 1) * kyleE s k ≤ (1 / kyleE s k) * kyleE s k :=
    mul_le_mul_of_nonneg_right h2 (kyleE_pos hs k).le
  rw [div_mul_cancel₀ _ h1.ne'] at h3
  linarith

/-- The increment of the reciprocal is at most `2 + 2/(k+2)`. -/
private theorem kyleE_inv_le {s : ℝ} (hs : 0 < s) (k : ℕ) :
    1 / kyleE s (k + 1) ≤ 1 / kyleE s k + 2 + 2 / (k + 2 : ℝ) := by
  have h1 := kyleE_factor (kyleE_pos hs (k + 1)).le (kyleE_le_half hs (k + 1))
  have h41 := kyleE_le hs (k + 1)
  push_cast at h41
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * ((k:ℕ) + 1 + 1 : ℝ))] at h41
  have h6 : 4 * kyleE s (k + 1) ≤ 2 / ((k:ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ) + 2)]
    linarith
  have h5 : 2 * (1 + 2 * kyleE s (k + 1) - 4 * kyleE s (k + 1) ^ 2)
      ≤ 2 + 2 / ((k:ℝ) + 2) := by
    linarith [h6, h1.2, kyleE_pos hs (k + 1), sq_nonneg (kyleE s (k + 1))]
  linarith [kyleE_inv_rec hs k, h5]

/-- `log (1 + 1/k) ≥ 1/(k+1)`, from `log x ≤ x − 1` at `x = k/(k+1)`. -/
private theorem log_ge_inv (k : ℕ) (hk : 1 ≤ k) :
    (1:ℝ) / (k + 1) ≤ Real.log ((k:ℝ) + 1) - Real.log k := by
  have hy : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have h2 := Real.log_le_sub_one_of_pos
    (x := (k:ℝ) / ((k:ℝ) + 1)) (div_pos (by positivity) hy)
  have h3 : Real.log ((k:ℝ) / ((k:ℝ) + 1)) = Real.log k - Real.log ((k:ℝ) + 1) :=
    Real.log_div (by positivity) (by positivity)
  rw [h3] at h2
  have h4 : (k:ℝ) / ((k:ℝ) + 1) - 1 = -(1 / ((k:ℝ) + 1)) := by field_simp; ring
  rw [h4] at h2
  linarith

/-- The lower bound: for `k = m+1 ≥ 1`, `1/e_k ≤ 2 (k + 2 + log k)`. -/
private theorem kyleE_inv_le' {s : ℝ} (hs : 0 < s) (m : ℕ) :
    1 / kyleE s (m + 1) ≤ 2 * (m + 3 + Real.log (m + 1) : ℝ) := by
  induction m with
  | zero =>
    have h1 := kyleE_inv_rec hs 0
    have h2 := (kyleE_factor (kyleE_pos hs 1).le (kyleE_le_half hs 1)).2
    rw [kyleE_zero hs] at h1
    have hlog : Real.log ((0:ℕ) + 1) = 0 := by simp
    rw [hlog]
    linarith
  | succ m ih =>
    have h2 := kyleE_inv_le hs (m + 1)
    have h3 := log_ge_inv (m + 1) (by omega)
    push_cast at h2 h3
    rw [show ((m:ℝ) + 1 + 2 : ℝ) = (m:ℝ) + 3 from by ring] at h2
    rw [show (2:ℝ) / ((m:ℝ) + 3) = 2 * (1 / ((m:ℝ) + 3)) from by ring] at h2
    rw [show ((m:ℝ) + 1 + 1 : ℝ) = (m:ℝ) + 2 from by ring] at h3
    have h5 : (1:ℝ) / ((m:ℝ) + 3) ≤ 1 / ((m:ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmid : 1 / kyleE s (m + 1 + 1)
        ≤ 2 * ((m:ℝ) + 4 + Real.log ((m:ℝ) + 2)) := by
      calc 1 / kyleE s (m + 1 + 1)
            ≤ 1 / kyleE s (m + 1) + 2 + 2 * (1 / ((m:ℝ) + 3)) := by linarith [h2]
        _ ≤ 2 * ((m:ℝ) + 3 + Real.log ((m:ℝ) + 1)) + 2 + 2 * (1 / ((m:ℝ) + 3)) := by linarith [ih]
        _ ≤ 2 * ((m:ℝ) + 4 + Real.log ((m:ℝ) + 2)) := by linarith [h3, h5]
    exact le_trans hmid (by
      rw [Nat.cast_add, Nat.cast_one, show ((m:ℝ) + 1 + 1 : ℝ) = (m:ℝ) + 2 from by ring]
      linarith)

/-- `log k ≤ 2 √k` for `k ≥ 1`, from `log x ≤ x − 1` at `x = √k`. -/
private theorem log_le_two_sqrt (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k:ℝ) ≤ 2 * (k:ℝ) ^ ((1:ℝ) / 2) := by
  have hk0 : (0:ℝ) < k := by
    have := (Nat.one_le_cast (α := ℝ)).mpr hk
    linarith
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hk0)
  have h3 : Real.log (k:ℝ) = 2 * Real.log (Real.sqrt (k:ℝ)) := by
    rw [Real.log_sqrt (by positivity)]
    ring
  rw [Real.sqrt_eq_rpow] at h2
  rw [h3, Real.sqrt_eq_rpow]
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)]

/-- The two-sided bounds put together: for `k ≥ 1`, `e_k ≥ 1/(2 (k + 2 + log k))`. -/
private theorem kyleE_ge {s : ℝ} (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * (k + 2 + Real.log (k:ℝ))) ≤ kyleE s k := by
  obtain ⟨m, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h1 := kyleE_inv_le' hs m
  have h2 := kyleE_pos hs (m + 1)
  push_cast at h1 ⊢
  have hlog1 : 0 ≤ Real.log ((m:ℕ) + 1 : ℝ) :=
    Real.log_nonneg (le_add_of_nonneg_left (show (0:ℝ) ≤ (m:ℝ) from Nat.cast_nonneg m))
  rw [show ((m:ℝ) + 1 + 2 : ℝ) = (m:ℝ) + 3 from by ring,
    div_le_iff₀ (show (0:ℝ) < 2 * ((m:ℝ) + 3 + Real.log ((m:ℕ) + 1 : ℝ)) from
      by linarith [hlog1, show (0:ℝ) ≤ (m:ℝ) from Nat.cast_nonneg m])]
  have h5 : (1 / kyleE s (m + 1)) * kyleE s (m + 1) ≤
      2 * ((m:ℝ) + 3 + Real.log ((m:ℕ) + 1 : ℝ)) * kyleE s (m + 1) :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt h2)
  rw [div_mul_cancel₀ _ h2.ne'] at h5
  ring_nf at h5 ⊢
  linarith

/-- The deficit `1/(k+1) − 2 e_k` is nonnegative. -/
private theorem kyleE_deficit_nonneg {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 ≤ 1 / (k + 1 : ℝ) - 2 * kyleE s k := by
  have h1 := kyleE_le hs k
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * ((k:ℕ) + 1 : ℝ))] at h1
  rw [sub_nonneg, le_div_iff₀ (by positivity : (0:ℝ) < ((k:ℕ) + 1 : ℝ))]
  linarith

/-- For `k ≥ 1`, the deficit is at most `(1 + log k)/(k+1)²`. -/
private theorem kyleE_deficit_le {s : ℝ} (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) :
    1 / (k + 1 : ℝ) - 2 * kyleE s k ≤ (1 + Real.log k) / ((k:ℝ) + 1) ^ (2:ℝ) := by
  have h1 := kyleE_ge hs k hk
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (Nat.one_le_cast.mpr hk)
  rw [div_le_iff₀ (show (0:ℝ) < 2 * ((k:ℝ) + 2 + Real.log (k:ℝ)) from by positivity)] at h1
  calc 1 / (k + 1 : ℝ) - 2 * kyleE s k
      ≤ 1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 2 + Real.log (k:ℝ)) := by
        have h2 : 1 / ((k:ℝ) + 2 + Real.log (k:ℝ)) ≤ 2 * kyleE s k := by
          rw [div_le_iff₀ (show (0:ℝ) < (k:ℝ) + 2 + Real.log (k:ℝ) from by positivity)]
          linarith [h1]
        linarith
    _ = (1 + Real.log k) / (((k:ℝ) + 1) * ((k:ℝ) + 2 + Real.log (k:ℝ))) := by
        rw [div_sub_div (1:ℝ) (1:ℝ) (by positivity) (by positivity)]
        ring
    _ ≤ (1 + Real.log k) / ((k:ℝ) + 1) ^ (2:ℝ) :=
        div_le_div_of_nonneg_left
          (show (0:ℝ) ≤ 1 + Real.log (k:ℝ) from by linarith [hlog])
          (show (0:ℝ) < ((k:ℝ) + 1) ^ (2:ℝ) from by positivity)
          (show ((k:ℝ) + 1) ^ (2:ℝ) ≤ ((k:ℝ) + 1) * ((k:ℝ) + 2 + Real.log (k:ℝ)) from by
            have hpow : ((k:ℝ) + 1) ^ (2:ℝ) = ((k:ℝ) + 1) * ((k:ℝ) + 1) := by
              rw [Real.rpow_two]
              ring
            rw [hpow]
            nlinarith [show ((k:ℝ) + 1 : ℝ) ≤ (k:ℝ) + 2 + Real.log (k:ℝ) from by linarith [hlog],
              show (0:ℝ) ≤ (k:ℝ) + 1 from by linarith [Nat.cast_nonneg (α := ℝ) k]])

/-! ## The window products -/

/-- `∏ (1 − x_i) ≥ 1 − Σ x_i` for `0 ≤ x_i ≤ 1`. -/
private theorem prod_one_sub_ge_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    (1:ℝ) - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hacc : (1:ℝ) - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hpos : 0 ≤ x a * ∑ i ∈ s, x i :=
      mul_nonneg (h0 a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hx1 : x a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    calc (1:ℝ) - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by
          ring_nf; linarith
      _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
          mul_le_mul_of_nonneg_left hacc (by linarith)

/-- The telescoping product. -/
private theorem prod_telescope (k L : ℕ) :
    ∏ i ∈ Finset.range L, (((k + i : ℕ) : ℝ) + 2) / (((k + i : ℕ) : ℝ) + 1)
      = ((k + L + 1 : ℕ) : ℝ) / (((k : ℕ) : ℝ) + 1) := by
  induction L with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty,
      show ((k + 0 + 1 : ℕ) : ℝ) = ((k:ℕ) + 1 : ℝ) from by push_cast; ring]
    rw [div_self (by positivity)]
  | succ L ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

/-- The scaled deficit factor is at most `1`. -/
private theorem deficitFactor_le_one {s : ℝ} (hs : 0 < s) (i : ℕ) :
    ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE s i) ≤ 1 := by
  have h3 : ((i:ℝ) + 1) / ((i:ℝ) + 2) ≤ 1 :=
    (div_le_one (show (0:ℝ) < (i:ℝ) + 2 by positivity)).mpr (by linarith)
  have h4 : 1 / ((i:ℕ) + 1 : ℝ) ≤ 1 :=
    (div_le_one (show (0:ℝ) < ((i:ℕ) + 1 : ℝ) by positivity)).mpr
      (le_add_of_nonneg_left (show (0:ℝ) ≤ (i:ℝ) from Nat.cast_nonneg i))
  calc ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE s i)
      ≤ 1 * (1 / (i + 1 : ℝ) - 2 * kyleE s i) :=
        mul_le_mul_of_nonneg_right h3 (kyleE_deficit_nonneg hs i)
    _ = 1 / (i + 1 : ℝ) - 2 * kyleE s i := by ring
    _ ≤ 1 / ((i:ℕ) + 1 : ℝ) := by linarith [kyleE_pos hs i]
    _ ≤ 1 := h4

/-- Each factor `1 + 2 e_i` splits as the telescoping ratio `(i+2)/(i+1)` times `1 − d_i`. -/
private theorem prod_decomp {s : ℝ} (hs : 0 < s) (k N : ℕ) (hk : k ≤ N) :
    ∏ i ∈ Finset.Ico k N, (1 + 2 * kyleE s i)
      = ((N:ℝ) + 1) / ((k:ℝ) + 1) *
        ∏ i ∈ Finset.Ico k N, (1 - ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE s i)) := by
  have hfac (i : ℕ) : (1:ℝ) + 2 * kyleE s i
      = ((i:ℝ) + 2) / ((i:ℝ) + 1) * (1 - ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE s i)) := by
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ Finset.Ico k N) => hfac i),
    Finset.prod_Ico_eq_prod_range, Finset.prod_mul_distrib, prod_telescope k (N - k),
    Finset.prod_Ico_eq_prod_range]
  push_cast [Nat.cast_sub hk]
  ring

/-! ## The tails -/

/-- `Σ (1 + log i) / (i+1)²` converges: `log i ≤ 2 √i` and both powers are summable. -/
private theorem summable_deficit :
    Summable fun k : ℕ => (1 + Real.log (k:ℝ)) / ((k:ℝ) + 1) ^ (2:ℝ) := by
  have hbound (k : ℕ) : (1 + Real.log (k:ℝ)) / ((k:ℝ) + 1) ^ (2:ℝ)
      ≤ 1 / ((k:ℝ) + 1) ^ (2:ℝ) + 2 / ((k:ℝ) + 1) ^ ((3:ℝ) / 2) := by
    by_cases hk : k = 0
    · subst hk; simp only [Nat.cast_zero, Real.log_zero, zero_add]; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hlog := log_le_two_sqrt k hk1
      have hsqrt : (k:ℝ) ^ ((1:ℝ) / 2) ≤ ((k:ℝ) + 1) ^ ((1:ℝ) / 2) :=
        Real.rpow_le_rpow (show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k)
          (show (k:ℝ) ≤ (k:ℝ) + 1 from by linarith)
          (show (0:ℝ) ≤ (1:ℝ) / 2 from by norm_num)
      have h31 : ((k:ℝ) + 1) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ)
          = ((k:ℝ) + 1) ^ (-((3:ℝ) / 2)) := by
        rw [← Real.rpow_sub (show (0:ℝ) < ((k:ℝ) + 1) from by positivity),
          show ((1:ℝ) / 2 - 2) = -((3:ℝ) / 2) from by ring]
      have h2 : (k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ) ≤ ((k:ℝ) + 1) ^ (-((3:ℝ) / 2)) :=
        (div_le_div_of_nonneg_right hsqrt
          (Real.rpow_nonneg (show (0:ℝ) ≤ ((k:ℝ) + 1) from by positivity) (2:ℝ))).trans h31.le
      have hscaled : 2 * (k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ)
          ≤ 2 / ((k:ℝ) + 1) ^ ((3:ℝ) / 2) := by
        have h3 : (2:ℝ) * (k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ)
            = 2 * ((k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ)) := by ring
        have h5 : 2 / ((k:ℝ) + 1) ^ ((3:ℝ) / 2)
            = 2 * ((k:ℝ) + 1) ^ (-((3:ℝ) / 2)) := by
          rw [div_eq_mul_inv,
            ← Real.rpow_neg (show (0:ℝ) ≤ ((k:ℝ) + 1) from by positivity) ((3:ℝ) / 2)]
        calc 2 * (k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ)
            = 2 * ((k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ)) := h3
          _ ≤ 2 * ((k:ℝ) + 1) ^ (-((3:ℝ) / 2)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 2 / ((k:ℝ) + 1) ^ ((3:ℝ) / 2) := h5.symm
      have hsplit : (1 + Real.log (k:ℝ)) / ((k:ℝ) + 1) ^ (2:ℝ)
          = 1 / ((k:ℝ) + 1) ^ (2:ℝ) + Real.log (k:ℝ) / ((k:ℝ) + 1) ^ (2:ℝ) := by
        field_simp
      have hstep : Real.log (k:ℝ) / ((k:ℝ) + 1) ^ (2:ℝ)
          ≤ 2 * (k:ℝ) ^ ((1:ℝ) / 2) / ((k:ℝ) + 1) ^ (2:ℝ) :=
        div_le_div_of_nonneg_right hlog
          (Real.rpow_nonneg (show (0:ℝ) ≤ ((k:ℝ) + 1) from by positivity) (2:ℝ))
      have hchain : 1 / ((k:ℝ) + 1) ^ (2:ℝ) + Real.log (k:ℝ) / ((k:ℝ) + 1) ^ (2:ℝ)
          ≤ 1 / ((k:ℝ) + 1) ^ (2:ℝ) + 2 / ((k:ℝ) + 1) ^ ((3:ℝ) / 2) := by
        linarith [hscaled, add_le_add_left hstep (1 / ((k:ℝ) + 1) ^ (2:ℝ))]
      rw [hsplit]
      exact hchain
  have hs2 : Summable fun k : ℕ => (1:ℝ) / ((k:ℝ) + 1) ^ (2:ℝ) := by
    have h := (Real.summable_one_div_nat_add_rpow (1:ℝ) (2:ℝ)).2 (by norm_num)
    exact h.congr fun b => by
      rw [abs_of_nonneg (show (0:ℝ) ≤ ((b:ℕ) + 1 : ℝ) from by positivity)]
  have hs15 : Summable fun k : ℕ => (1:ℝ) / ((k:ℝ) + 1) ^ ((3:ℝ) / 2) := by
    have h := (Real.summable_one_div_nat_add_rpow (1:ℝ) ((3:ℝ) / 2)).2 (by norm_num)
    exact h.congr fun b => by
      rw [abs_of_nonneg (show (0:ℝ) ≤ ((b:ℕ) + 1 : ℝ) from by positivity)]
  have hscaled : Summable fun k : ℕ => 2 / ((k:ℝ) + 1) ^ ((3:ℝ) / 2) := by
    have h := hs15.smul_const (2:ℝ)
    exact h.congr fun b => by rw [smul_eq_mul]; ring
  exact Summable.of_nonneg_of_le (fun k => by positivity) hbound (hs2.add hscaled)

/-- The window sums of the deficit are eventually small. -/
private theorem exists_window_sum_le {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ N ≥ j,
      ∑ i ∈ Finset.Ico j N, (1 / (i + 1 : ℝ) - 2 * kyleE s i) ≤ δ := by
  have hd : ∀ i : ℕ, (1:ℝ) / (i + 1) - 2 * kyleE s i
      ≤ (1 + Real.log (i:ℝ)) / ((i:ℝ) + 1) ^ (2:ℝ) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have := kyleE_zero hs
      simp [this]
    · exact kyleE_deficit_le hs i (by omega)
  obtain ⟨S, hT⟩ : ∃ S, Filter.Tendsto (fun m => ∑ i ∈ Finset.range m,
      (1 + Real.log (i:ℝ)) / ((i:ℝ) + 1) ^ (2:ℝ)) Filter.atTop (nhds S) :=
    ⟨_, summable_deficit.hasSum.tendsto_sum_nat⟩
  have hTmem := Filter.tendsto_def.1 hT (Metric.ball S (δ / 2))
    (Metric.ball_mem_nhds S (half_pos hδ))
  rcases Filter.eventually_atTop.mp hTmem with ⟨m₀, hm₀⟩
  refine ⟨m₀ + 1, fun j hjN1 N hjN2 => ?_⟩
  have h1 := hm₀ N (by omega)
  have h2 := hm₀ j (by omega)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  simp only [] at h1a h1b h2a h2b
  have hsplit : ∑ i ∈ Finset.range j, (1 + Real.log (i:ℝ)) / ((i:ℝ) + 1) ^ (2:ℝ)
      + ∑ i ∈ Finset.Ico j N, (1 + Real.log (i:ℝ)) / ((i:ℝ) + 1) ^ (2:ℝ)
      = ∑ i ∈ Finset.range N, (1 + Real.log (i:ℝ)) / ((i:ℝ) + 1) ^ (2:ℝ) :=
    Finset.sum_range_add_sum_Ico _ hjN2
  have h4 : ∑ i ∈ Finset.Ico j N, (1 / (i + 1 : ℝ) - 2 * kyleE s i)
      ≤ ∑ i ∈ Finset.Ico j N, (1 + Real.log (i:ℝ)) / ((i:ℝ) + 1) ^ (2:ℝ) :=
    Finset.sum_le_sum fun i _ => hd i
  linarith

/-! ## The bridges to the model -/

/-- The `ρ` of the solution is the backward sequence: with `k` auctions left at date `N − k`,
`α² Σ` equals `ρ_k` in units of `s = σ_u² Δt ⟨0, hN⟩`. -/
private theorem rhoSeq_bridge {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) {N : ℕ} (hN : 0 < N)
    {Δt : Fin N → ℝ} {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hΔ : ∀ i, Δt i = Δt ⟨0, hN⟩) (hΔ0 : 0 < Δt ⟨0, hN⟩) :
    ∀ k ≤ N, c.α (⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩ : Fin (N + 1)) ^ 2
      * c.errVar (⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩ : Fin (N + 1))
      = kyleRhoSeq (σ_u ^ 2 * Δt ⟨0, hN⟩) k := by
  intro k
  induction k with
  | zero =>
    intro hle
    have h0 : (⟨N - 0, Nat.lt_succ_of_le (Nat.sub_le N 0)⟩ : Fin (N + 1)) = Fin.last N :=
      Fin.ext (show N - 0 = N from Nat.sub_zero N)
    rw [h0, hc.alpha_last]
    simp only [kyleRhoSeq]
    ring
  | succ k ih =>
    intro hle
    have hkN : k ≤ N := by omega
    have hIH := ih hkN
    have hn0 : N - k - 1 < N := by omega
    have hfeq : Fin.succ (⟨N - k - 1, hn0⟩ : Fin N)
        = (⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩ : Fin (N + 1)) := by
      simp [show N - k - 1 + 1 = N - k from by omega]
    have hs0 : 0 < σ_u ^ 2 * Δt ⟨0, hN⟩ := mul_pos (pow_pos hu 2) hΔ0
    have hcub := hc.cubic hu (⟨N - k - 1, hn0⟩ : Fin N)
    rw [hΔ (⟨N - k - 1, hn0⟩ : Fin N)] at hcub
    -- the dimensionless cubic at `N − k − 1` auctions left
    have hq₀ : c.α (⟨N - k - 1, hn0⟩ : Fin N).succ * c.lam (⟨N - k - 1, hn0⟩ : Fin N)
        = kyleRoot (σ_u ^ 2 * Δt ⟨0, hN⟩) (kyleRhoSeq (σ_u ^ 2 * Δt ⟨0, hN⟩) k) := by
      have hρsucc : c.α (⟨N - k - 1, hn0⟩ : Fin N).succ ^ 2
          * c.errVar (⟨N - k - 1, hn0⟩ : Fin N).succ
          = kyleRhoSeq (σ_u ^ 2 * Δt ⟨0, hN⟩) k := by rw [hfeq, hIH]
      have hcub2 : 2 * (σ_u ^ 2 * Δt ⟨0, hN⟩) * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
            * c.lam (⟨N - k - 1, hn0⟩ : Fin N)) ^ 2
          * (1 - c.α (⟨N - k - 1, hn0⟩ : Fin N).succ * c.lam (⟨N - k - 1, hn0⟩ : Fin N))
          = (1 - 2 * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
              * c.lam (⟨N - k - 1, hn0⟩ : Fin N))) *
            (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ ^ 2
              * c.errVar (⟨N - k - 1, hn0⟩ : Fin N).succ) := by
        linear_combination (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ ^ 2) * hcub
      have h2 : 2 * (σ_u ^ 2 * Δt ⟨0, hN⟩) * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
            * c.lam (⟨N - k - 1, hn0⟩ : Fin N)) ^ 2
          * (1 - c.α (⟨N - k - 1, hn0⟩ : Fin N).succ * c.lam (⟨N - k - 1, hn0⟩ : Fin N))
          = (1 - 2 * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
              * c.lam (⟨N - k - 1, hn0⟩ : Fin N))) *
            kyleRhoSeq (σ_u ^ 2 * Δt ⟨0, hN⟩) k := by rw [← hρsucc]; exact hcub2
      exact (kyleRoot_unique hs0 (kyleRhoSeq_nonneg hs0 k)
        (mul_nonneg (hc.alpha_nonneg _) (hc.lam_pos _).le)
        (hc.alpha_mul_lam_lt hv hu (fun i => by rw [hΔ i]; exact hΔ0)
          (⟨N - k - 1, hn0⟩ : Fin N)) h2).symm
    have hshift : (⟨N - (k + 1), Nat.lt_succ_of_le (Nat.sub_le N (k + 1))⟩ : Fin (N + 1))
        = (⟨N - k - 1, Nat.lt_succ_of_le (Nat.sub_le N (k + 1))⟩ : Fin (N + 1)) :=
      Fin.ext (show N - (k + 1) = N - k - 1 from by omega)
    rw [hshift]
    rw [show (⟨N - k - 1, Nat.lt_succ_of_le (Nat.sub_le N (k + 1))⟩ : Fin (N + 1))
        = Fin.castSucc (⟨N - k - 1, hn0⟩ : Fin N) from rfl]
    have key : c.α (Fin.castSucc (⟨N - k - 1, hn0⟩ : Fin N)) ^ 2
        * c.errVar (Fin.castSucc (⟨N - k - 1, hn0⟩ : Fin N))
        = σ_u ^ 2 * Δt ⟨0, hN⟩ / (4 * (1 - 2 * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
          * c.lam (⟨N - k - 1, hn0⟩ : Fin N)))) := by
      rw [hc.alpha_eq (⟨N - k - 1, hn0⟩ : Fin N),
        hc.errVar_castSucc (⟨N - k - 1, hn0⟩ : Fin N)]
      have hlam := hc.lam_pos (⟨N - k - 1, hn0⟩ : Fin N)
      have hb1 : 0 < 1 - (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
          * c.lam (⟨N - k - 1, hn0⟩ : Fin N)) := by
        have := hc.alpha_mul_lam_lt_one (⟨N - k - 1, hn0⟩ : Fin N)
        linarith
      have hb3 : 0 < 1 - 2 * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
          * c.lam (⟨N - k - 1, hn0⟩ : Fin N)) := by
        have := hc.alpha_mul_lam_lt hv hu (fun i => by rw [hΔ i]; exact hΔ0)
          (⟨N - k - 1, hn0⟩ : Fin N)
        linarith
      generalize 1 - (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
        * c.lam (⟨N - k - 1, hn0⟩ : Fin N)) = r at hb1 hcub ⊢
      generalize 1 - 2 * (c.α (⟨N - k - 1, hn0⟩ : Fin N).succ
        * c.lam (⟨N - k - 1, hn0⟩ : Fin N)) = w at hb3 hcub ⊢
      field_simp
      linear_combination -2 * hcub
    rw [hq₀] at key
    rw [key, kyleRhoSeq_succ]

/-- The `q` of the auction with `n` auctions before it is the root of the backward sequence at
`N − n − 1` auctions left. -/
private theorem q_bridge {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) {N : ℕ} (hN : 0 < N)
    {Δt : Fin N → ℝ} {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hΔ : ∀ i, Δt i = Δt ⟨0, hN⟩) (hΔ0 : 0 < Δt ⟨0, hN⟩) (n : ℕ) (hn : n < N) :
    c.α (⟨n, hn⟩ : Fin N).succ * c.lam (⟨n, hn⟩ : Fin N)
      = kyleRoot (σ_u ^ 2 * Δt ⟨0, hN⟩) (kyleRhoSeq (σ_u ^ 2 * Δt ⟨0, hN⟩) (N - n - 1)) := by
  have hρ := rhoSeq_bridge hv hu hN hc hΔ hΔ0 (N - n - 1) (by omega)
  have hρi : (⟨N - (N - n - 1), Nat.lt_succ_of_le (Nat.sub_le N (N - n - 1))⟩ : Fin (N + 1))
      = (⟨n + 1, Nat.lt_succ_of_le (by omega : n + 1 ≤ N)⟩ : Fin (N + 1)) :=
    Fin.ext (show N - (N - n - 1) = n + 1 from by omega)
  rw [hρi] at hρ
  have hcub := hc.cubic hu (⟨n, hn⟩ : Fin N)
  rw [hΔ (⟨n, hn⟩ : Fin N)] at hcub
  have hs0 : 0 < σ_u ^ 2 * Δt ⟨0, hN⟩ := mul_pos (pow_pos hu 2) hΔ0
  have h2 : 2 * (σ_u ^ 2 * Δt ⟨0, hN⟩) * (c.α (⟨n, hn⟩ : Fin N).succ * c.lam (⟨n, hn⟩ : Fin N)) ^ 2
      * (1 - c.α (⟨n, hn⟩ : Fin N).succ * c.lam (⟨n, hn⟩ : Fin N))
      = (1 - 2 * (c.α (⟨n, hn⟩ : Fin N).succ * c.lam (⟨n, hn⟩ : Fin N))) *
        (c.α (⟨n, hn⟩ : Fin N).succ ^ 2 * c.errVar (⟨n, hn⟩ : Fin N).succ) := by
    linear_combination (c.α (⟨n, hn⟩ : Fin N).succ ^ 2) * hcub
  rw [show (⟨n, hn⟩ : Fin N).succ = (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) from rfl,
    hρ] at h2
  exact (kyleRoot_unique hs0 (kyleRhoSeq_nonneg hs0 (N - n - 1))
    (mul_nonneg (hc.alpha_nonneg _) (hc.lam_pos _).le)
    (hc.alpha_mul_lam_lt hv hu (fun i => by rw [hΔ i]; exact hΔ0)
      (⟨n, hn⟩ : Fin N)) h2).symm

/-- The variance of the solution: with `n` auctions run, `Σ_n` is `σ_v²` divided by the window
product over the backward sequence. -/
private theorem errVar_bridge {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) {N : ℕ} (hN : 0 < N)
    {Δt : Fin N → ℝ} {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hΔ : ∀ i, Δt i = Δt ⟨0, hN⟩) (hΔ0 : 0 < Δt ⟨0, hN⟩) (n : ℕ) (hn : n ≤ N) :
    c.errVar (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) *
      ∏ i ∈ Finset.Ico (N - n) N, (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i) = σ_v ^ 2 := by
  induction n with
  | zero =>
    rw [show (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) = 0 from rfl, hc.errVar_zero,
      Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, mul_one]
  | succ n ih =>
    have hnN : n ≤ N := le_trans (Nat.le_succ n) hn
    have hIH := ih hnN
    have hnlt : n < N := by omega
    have h1 := hc.errVar_castSucc (⟨n, hnlt⟩ : Fin N)
    rw [show Fin.castSucc (⟨n, hnlt⟩ : Fin N)
        = (⟨n, Nat.lt_succ_of_le hnN⟩ : Fin (N + 1)) from rfl,
      show Fin.succ (⟨n, hnlt⟩ : Fin N)
        = (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) from rfl] at h1
    have h2 := q_bridge hv hu hN hc hΔ hΔ0 n hnlt
    rw [show Fin.succ (⟨n, hnlt⟩ : Fin N)
        = (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) from rfl] at h2
    have hE : 1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) (N - n - 1)
        = 2 * (1 - c.α (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1))
          * c.lam (⟨n, hnlt⟩ : Fin N)) := by
      rw [h2, ← kyleE_root]
      ring
    have hsplit : ∏ i ∈ Finset.Ico (N - (n + 1)) N, (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i)
        = (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) (N - n - 1)) *
          ∏ i ∈ Finset.Ico (N - n) N, (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i) := by
      have hconsec := Finset.prod_Ico_consecutive
        (fun i => (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i))
        (show N - (n + 1) ≤ N - n from by omega) (show N - n ≤ N from Nat.sub_le N n)
      have hset : Finset.Ico (N - (n + 1)) (N - n) = {N - n - 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      have hsingle : ∏ i ∈ Finset.Ico (N - (n + 1)) (N - n),
          (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i)
          = 1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) (N - n - 1) := by
        rw [hset, Finset.prod_singleton]
      rw [← hsingle, hconsec]
    calc c.errVar (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) *
          ∏ i ∈ Finset.Ico (N - (n + 1)) N, (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i)
        = (2 * (1 - c.α (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1))
            * c.lam (⟨n, hnlt⟩ : Fin N)) *
            c.errVar (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (N + 1))) *
          ∏ i ∈ Finset.Ico (N - n) N, (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i) := by
          rw [hsplit, hE]
          ring
      _ = c.errVar (⟨n, Nat.lt_succ_of_le hnN⟩ : Fin (N + 1)) *
          ∏ i ∈ Finset.Ico (N - n) N, (1 + 2 * kyleE (σ_u ^ 2 * Δt ⟨0, hN⟩) i) := by
          rw [h1]
      _ = σ_v ^ 2 := hIH

/-! ## The limit -/

/-- The squeeze used twice in the impact bound: `(1 − a − f − x)(1+a)(1+x) ≤ 1 − f` whenever
`0 ≤ a`, `0 ≤ x`, `0 ≤ f ≤ 1` and `a + x ≤ 1`. -/
private theorem squeeze_key (a x f : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hs : a + x ≤ 1) : (1 - a - f - x) * (1 + a) * (1 + x) ≤ 1 - f := by
  have hge : a + x + a * x ≤ (a + x) * (1 + a + x + a * x) := by
    have h1 : a * x * (1 - a - x) ≤ a * x := by
      calc a * x * (1 - a - x) = (1 - a - x) * (a * x) := by ring
        _ ≤ 1 * (a * x) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha hx)
        _ = a * x := one_mul _
    have h2 : a * x ≤ (a + x) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg x]
    have hrw : (a + x) * (1 + a + x + a * x) - (a + x + a * x)
        = (a + x) ^ 2 - a * x * (1 - a - x) := by ring
    linarith
  have h2 : (1 - f) * (a + x + a * x) ≤ (a + x) * (1 + a + x + a * x) := by
    have hstep : (1 - f) * (a + x + a * x) ≤ 1 * (a + x + a * x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [mul_nonneg ha hx])
    linarith [hstep, hge]
  have expand : (1 - a - f - x) * (1 + a) * (1 + x)
      = (1 - f) * (1 + a + x + a * x) - (a + x) * (1 + a + x + a * x) := by
    ring
  rw [expand]
  have h3 : (1 - f) * (1 + a + x + a * x) ≤ (1 - f) + (a + x) * (1 + a + x + a * x) := by
    have e1 : (1 - f) * (1 + a + x + a * x) = (1 - f) + (1 - f) * (a + x + a * x) := by ring
    rw [e1]
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- The variances at the dates near the fraction `t < 1` of the interval tend to `(1 − t)σ_v²`. -/
private theorem errVar_close {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) {t : ℝ} (ht : t < 1) :
    ∀ ε > 0, ∃ δ > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ c : KyleCoefficients N,
      c.IsSolution σ_v σ_u (fun _ ↦ (1:ℝ)/N) →
      ∀ n : Fin (N + 1), |(n.val : ℝ)/N - t| ≤ δ →
        |c.errVar n - (1 - t) * σ_v ^ 2| ≤ ε := by
  intro ε hε
  have hv2 : 0 < σ_v ^ 2 := pow_pos hv 2
  have hA : 0 < 1 - t := by linarith
  have hdpos : (0:ℝ) < 8 * σ_v ^ 2 * (1 - t) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hv 2)) hA
  have hden : (8:ℝ) * σ_v ^ 2 * (1 - t) ≠ 0 := ne_of_gt hdpos
  obtain ⟨Δ, hΔ0, hΔq, hΔA⟩ :
      ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 / 4 ∧ σ_v ^ 2 * ((1 - t) * Δ) ≤ ε / 8 :=
    ⟨min (1 / 4) (ε / (8 * σ_v ^ 2 * (1 - t))),
      by exact lt_min (by norm_num) (div_pos hε hdpos),
      by exact min_le_left _ _,
      by
        calc σ_v ^ 2 * ((1 - t) * min (1 / 4) (ε / (8 * σ_v ^ 2 * (1 - t))))
            ≤ σ_v ^ 2 * ((1 - t) * (ε / (8 * σ_v ^ 2 * (1 - t)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith))
                (by positivity)
          _ = ε / 8 := by field_simp⟩
  obtain ⟨δ, hδ0, hδh, hδε⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ (1 - t) / 2 ∧ σ_v ^ 2 * δ ≤ ε / 8 :=
    ⟨min ((1 - t) / 2) (ε / (8 * σ_v ^ 2)), by exact lt_min (by linarith) (by positivity),
      by exact min_le_left _ _,
      by
        calc σ_v ^ 2 * min ((1 - t) / 2) (ε / (8 * σ_v ^ 2))
            ≤ σ_v ^ 2 * (ε / (8 * σ_v ^ 2)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε / 8 := by field_simp⟩
  obtain ⟨j₀, hj₀⟩ := exists_window_sum_le (s := 1) one_pos hΔ0
  set r₁ : ℝ := 8 * σ_v ^ 2 / ε with hr₁def
  set r₂ : ℝ := 2 * ((j₀:ℝ) + 1) / (1 - t) with hr₂def
  refine ⟨δ, hδ0, max (Nat.ceil r₁) (Nat.ceil r₂), ?_⟩
  intro N hN c hc n hn
  have hceil1 : Nat.ceil r₁ ≤ N := le_trans (Nat.le_max_left _ _) hN
  have hceil2 : Nat.ceil r₂ ≤ N := le_trans (Nat.le_max_right _ _) hN
  have hNpos : 0 < N :=
    lt_of_lt_of_le (Nat.ceil_pos.mpr (show (0:ℝ) < r₁ by rw [hr₁def]; positivity)) hceil1
  have hr₁ : (N:ℝ) ≥ r₁ :=
    le_trans (Nat.le_ceil r₁) (Nat.cast_le.2 hceil1)
  have hr₂ : (N:ℝ) ≥ r₂ :=
    le_trans (Nat.le_ceil r₂) (Nat.cast_le.2 hceil2)
  set j := N - n.val with hjdef
  have hjN : j ≤ N := Nat.sub_le _ _
  have habs := abs_le.1 hn
  have hnN : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
  have hjlow : ((N - n.val : ℕ) : ℝ) ≥ (1 - t - δ) * (N:ℝ) := by
    have hcast : ((N - n.val : ℕ) : ℝ) = (N:ℝ) * (1 - (n.val : ℝ) / (N:ℝ)) := by
      push_cast [Nat.cast_sub hnN]
      field_simp
    have hge : (1:ℝ) - t - δ ≤ 1 - (n.val : ℝ) / (N:ℝ) := by linarith [habs.2]
    rw [hcast]
    calc (1 - t - δ) * (N:ℝ) ≤ (N:ℝ) * (1 - t - δ) := by rw [mul_comm]
      _ ≤ (N:ℝ) * (1 - (n.val : ℝ) / (N:ℝ)) := mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg N)
  have hj₀le : j₀ ≤ j := by
    have h1 : (1:ℝ) - t - δ ≥ (1 - t) / 2 := by linarith
    have h2 : ((1 - t) / 2) * (N:ℝ) ≤ ((N - n.val : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)) hjlow
    have h3 : ((1 - t) / 2 : ℝ) * (N:ℝ) ≥ (j₀:ℝ) + 1 := by
      calc ((1 - t) / 2 : ℝ) * (N:ℝ) ≥ ((1 - t) / 2) * (2 * ((j₀:ℝ) + 1) / (1 - t)) :=
            mul_le_mul_of_nonneg_left hr₂ (by positivity)
        _ = (j₀:ℝ) + 1 := by field_simp
    have h4 : ((j₀:ℝ) + 1 : ℝ) ≤ ((N - n.val : ℕ) : ℝ) := le_trans h3 h2
    have h5 : (j₀:ℕ) + 1 ≤ N - n.val := by exact_mod_cast h4
    omega
  set D := ∏ i ∈ Finset.Ico j N, (1 - ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i))
    with hDdef
  set S := ∑ i ∈ Finset.Ico j N, ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i)
    with hSdef
  have hSle : S ≤ Δ := by
    have hmid : S ≤ ∑ i ∈ Finset.Ico j N, (1 / (i + 1 : ℝ) - 2 * kyleE 1 i) :=
      Finset.sum_le_sum fun i _ => by
        have hd0 : 0 ≤ 1 / (i + 1 : ℝ) - 2 * kyleE 1 i := kyleE_deficit_nonneg one_pos i
        calc ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i)
            ≤ 1 * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i) :=
              mul_le_mul_of_nonneg_right
                ((div_le_one (show (0:ℝ) < (i:ℝ) + 2 by positivity)).mpr (by linarith)) hd0
          _ = 1 / (i + 1 : ℝ) - 2 * kyleE 1 i := by ring
    exact le_trans hmid (hj₀ j hj₀le N hjN)
  have hSpos : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (kyleE_deficit_nonneg one_pos i)
  have hSpos' : ∀ i ∈ Finset.Ico j N,
      0 ≤ ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i) := fun i _ =>
    mul_nonneg (by positivity) (kyleE_deficit_nonneg one_pos i)
  have hDge : (1:ℝ) - S ≤ D :=
    prod_one_sub_ge_sum _ _ hSpos' (fun i _ => deficitFactor_le_one one_pos i)
  have hDle : D ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => sub_nonneg.2 (deficitFactor_le_one one_pos i))
      (fun i hi => sub_le_self 1 (hSpos' i hi))
  set w := ((j:ℝ) + 1) / ((N:ℝ) + 1) with hwdef
  have htδ : 0 ≤ t + δ := by
    have hnn : 0 ≤ (n.val : ℝ) / (N:ℝ) := div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg N)
    linarith [habs.2, hnn]
  have hwlo : (1 - t) - δ ≤ w := by
    rw [hwdef, hjdef]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (N:ℝ) + 1)]
    have hdist : (1 - t - δ) * ((N:ℝ) + 1) = (1 - t - δ) * (N:ℝ) + (1 - t - δ) := by ring
    rw [hdist]
    have e1 : (1 - t - δ) * (N:ℝ) ≤ (N:ℝ) - (n.val : ℝ) := by
      push_cast [Nat.cast_sub hnN] at hjlow
      exact hjlow
    have e2 : (1:ℝ) - t - δ ≤ 1 := by linarith [htδ]
    push_cast [Nat.cast_sub hnN]
    linarith
  have hwhi : w ≤ (1 - t) + δ + 1 / ((N:ℝ) + 1) := by
    rw [hwdef, hjdef]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ) + 1)]
    have hjhi : (N:ℝ) - (n.val : ℝ) ≤ (1 - t + δ) * (N:ℝ) := by
      have hns : (n.val : ℝ) = (N:ℝ) * ((n.val : ℝ) / (N:ℝ)) := by field_simp
      have hlo : t - δ ≤ (n.val : ℝ) / (N:ℝ) := by linarith [habs.1]
      have hmul : (t - δ) * (N:ℝ) ≤ (n.val : ℝ) := by
        rw [mul_comm, hns]
        exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg N)
      have hsplit' : (1 - t + δ) * (N:ℝ) = (N:ℝ) - (t - δ) * (N:ℝ) := by ring
      linarith [hmul, hsplit']
    have hdist : ((1 - t) + δ + 1 / ((N:ℝ) + 1)) * ((N:ℝ) + 1)
        = (1 - t + δ) * (N:ℝ) + (1 - t + δ) + 1 := by
      have hN1 : (N:ℝ) + 1 ≠ 0 := by positivity
      rw [show ((1 - t) + δ + 1 / ((N:ℝ) + 1)) * ((N:ℝ) + 1)
          = (1 - t + δ) * ((N:ℝ) + 1) + 1 / ((N:ℝ) + 1) * ((N:ℝ) + 1) from by ring,
        div_mul_cancel₀ (1:ℝ) hN1]
      ring
    rw [hdist]
    push_cast [Nat.cast_sub hnN]
    linarith
  have hPdec := prod_decomp one_pos j N hjN
  have hnle : n.val ≤ N := hnN
  have hP0 := errVar_bridge hv hu hNpos hc (fun _ => rfl)
    (by show 0 < (1:ℝ)/N; positivity) n.val hnle
  rw [show (⟨n.val, Nat.lt_succ_of_le hnle⟩ : Fin (N + 1)) = n from rfl] at hP0
  have hE : ∀ i : ℕ, kyleE (σ_u ^ 2 * (1 / (N:ℝ))) i = kyleE 1 i := fun i ↦
    kyleE_sIndep (by positivity) one_pos i
  simp only [hE] at hP0
  rw [← hjdef] at hP0
  have hP1 : c.errVar n * D = σ_v ^ 2 * w := by
    rw [hDdef, hwdef]
    have h0 := hP0
    rw [hPdec] at h0
    have h2' : c.errVar n * ((↑N + 1 : ℝ) * (∏ i ∈ Finset.Ico j N,
        (1 - ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i))))
        = σ_v ^ 2 * ((j:ℝ) + 1) := by
      have h3 := congrArg (fun x : ℝ => x * ((j:ℝ) + 1)) h0
      rw [div_mul_eq_mul_div (a := (↑N + 1 : ℝ)), mul_assoc,
        div_mul_cancel₀ _ (by positivity)] at h3
      exact h3
    rw [mul_comm (σ_v ^ 2 : ℝ) (((j:ℝ) + 1) / ((N:ℝ) + 1)),
      div_mul_eq_mul_div (a := ((j:ℝ) + 1)),
      eq_div_iff (by positivity : ((N:ℝ) + 1) ≠ 0)]
    linear_combination h2'
  have hErrLo : σ_v ^ 2 * w ≤ c.errVar n := by
    calc σ_v ^ 2 * w = c.errVar n * D := hP1.symm
      _ ≤ c.errVar n * 1 := mul_le_mul_of_nonneg_left hDle (hc.errVar_pos hv n).le
      _ = c.errVar n := mul_one _
  have hErrUp : c.errVar n ≤ σ_v ^ 2 * w * (1 + 2 * S) := by
    have hSlow : 1 ≤ (1 + 2 * S) * D := by
      have hS12 : S ≤ 1 / 2 := le_trans (le_trans hSle hΔq) (by norm_num)
      have hS2 : 0 ≤ 1 - 2 * S := by linarith
      have hS4 : 0 ≤ 1 + 2 * S := by linarith
      nlinarith [hS2, hSpos, hDge, hS4]
    have hkey : c.errVar n * D * (1 + 2 * S) = σ_v ^ 2 * w * (1 + 2 * S) :=
      congrArg (fun x : ℝ => x * (1 + 2 * S)) hP1
    calc c.errVar n = c.errVar n * 1 := (mul_one _).symm
      _ ≤ c.errVar n * ((1 + 2 * S) * D) :=
          mul_le_mul_of_nonneg_left hSlow (hc.errVar_pos hv n).le
      _ = c.errVar n * D * (1 + 2 * S) := by rw [mul_assoc, mul_comm D (1 + 2 * S)]
      _ = σ_v ^ 2 * w * (1 + 2 * S) := hkey
  have h1N : 1 / ((N:ℝ) + 1) ≤ ε / (8 * σ_v ^ 2) := by
    have hgt : (N:ℝ) + 1 > 8 * σ_v ^ 2 / ε := by linarith [hr₁]
    calc 1 / ((N:ℝ) + 1) ≤ 1 / (8 * σ_v ^ 2 / ε) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = ε / (8 * σ_v ^ 2) := by field_simp
  have hkey : ((1 - t) + δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ)
      ≤ ((1 - t) * (2 * Δ)) + ((2:ℝ) * (δ + 1 / ((N:ℝ) + 1))) + (1 - t) := by
    have hA1 : 0 ≤ (1:ℝ) - t := by linarith
    have hΔ2 : (1:ℝ) + 2 * Δ ≤ (3:ℝ) / 2 := by linarith
    have hup : 0 < 1 / ((N:ℝ) + 1) := by positivity
    have hh0 : 0 ≤ δ + 1 / ((N:ℝ) + 1) := by linarith
    have hsplit : ((1 - t) + δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ)
        = ((1 - t) * (2 * Δ)) + (δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ) + (1 - t) := by ring
    rw [hsplit]
    have hmid : (δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ)
        ≤ (2:ℝ) * (δ + 1 / ((N:ℝ) + 1)) := by
      nlinarith [hh0, hΔ2]
    nlinarith [hmid, hh0]
  have hUp : c.errVar n ≤ (1 - t) * σ_v ^ 2 + ε := by
    have e2 : σ_v ^ 2 * w * (1 + 2 * S)
        ≤ σ_v ^ 2 * ((1 - t) + δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ) := by
      have hwpos2 : 0 ≤ σ_v ^ 2 * w := by
        have hwnonneg : 0 ≤ ((j:ℝ) + 1) / ((N:ℝ) + 1) := by positivity
        rw [hwdef]
        exact mul_nonneg (by positivity) hwnonneg
      have hwpos2b : 0 ≤ σ_v ^ 2 * (1 - t + δ + 1 / ((N:ℝ) + 1)) := by
        have hu2 : 0 < 1 / ((N:ℝ) + 1) := by positivity
        have hpos : 0 < (1:ℝ) - t + δ + 1 / ((N:ℝ) + 1) := by linarith
        exact mul_nonneg (by positivity) (le_of_lt hpos)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hwhi (by positivity))
        (by linarith [hSle]) (by linarith [hSpos]) hwpos2b
    calc c.errVar n ≤ σ_v ^ 2 * w * (1 + 2 * S) := hErrUp
      _ ≤ σ_v ^ 2 * ((1 - t) + δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ) := e2
      _ ≤ σ_v ^ 2 * (1 - t) + σ_v ^ 2 * (δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ)
          + σ_v ^ 2 * ((1 - t) * (2 * Δ)) := le_of_eq (by ring)
      _ ≤ (1 - t) * σ_v ^ 2 + ε := by
          have p1 : σ_v ^ 2 * ((1 - t) * (2 * Δ)) ≤ ε / 4 := by linarith [hΔA]
          have p2 : σ_v ^ 2 * (δ + 1 / ((N:ℝ) + 1)) * (1 + 2 * Δ) ≤ ε / 2 := by
            have hcancel : σ_v ^ 2 * (ε / (8 * σ_v ^ 2)) = ε / 8 := by
              rw [mul_comm (σ_v ^ 2 : ℝ), div_mul_eq_mul_div]
              field_simp
            have hσu : σ_v ^ 2 * (1 / ((N:ℝ) + 1)) ≤ ε / 8 := by
              have hstep := mul_le_mul_of_nonneg_left h1N
                (show (0:ℝ) ≤ σ_v ^ 2 from by positivity)
              rw [hcancel] at hstep
              exact hstep
            have q1 : σ_v ^ 2 * (δ + 1 / ((N:ℝ) + 1)) ≤ ε / 4 := by linarith [hδε, hσu]
            have q2 : (1:ℝ) + 2 * Δ ≤ 3 / 2 := by linarith
            have q3 : 0 ≤ σ_v ^ 2 * (δ + 1 / ((N:ℝ) + 1)) := by
              have hδn : 0 ≤ δ := le_of_lt hδ0
              nlinarith [hδn, h1N]
            nlinarith [q1, q2, q3]
          linarith
  have hLo : (1 - t) * σ_v ^ 2 - ε ≤ c.errVar n := by
    have h2 : σ_v ^ 2 * ((1 - t) - δ) ≤ σ_v ^ 2 * w :=
      mul_le_mul_of_nonneg_left hwlo (by positivity)
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
/-- The impacts at the dates near the fraction `t < 1` of the interval tend to `σ_v/σ_u`. -/
private theorem lam_close {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) {t : ℝ} (ht : t < 1) :
    ∀ ε > 0, ∃ δ > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ c : KyleCoefficients N,
      c.IsSolution σ_v σ_u (fun _ ↦ (1:ℝ)/N) →
      ∀ n : Fin N, |(n.val : ℝ)/N - t| ≤ δ → |c.lam n - σ_v / σ_u| ≤ ε := by
  intro ε hε
  have hA : 0 < 1 - t := by linarith
  set V := σ_v / σ_u with hVdef
  have hV : 0 < V := div_pos hv hu
  have hVpos8 : (0:ℝ) < 8 * V := mul_pos (by norm_num) hV
  have hV8 : (8:ℝ) * V ≠ 0 := ne_of_gt hVpos8
  obtain ⟨Δ, hΔ0, hΔq, hΔV⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 / 4 ∧ V * Δ ≤ ε / 8 :=
    ⟨min (1 / 4) (ε / (8 * V)), by exact lt_min (by norm_num) (div_pos hε hVpos8),
      by exact min_le_left _ _,
      by
        calc V * min (1 / 4) (ε / (8 * V)) ≤ V * (ε / (8 * V)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hV)
          _ = ε / 8 := by field_simp⟩
  obtain ⟨j₀, hj₀⟩ := exists_window_sum_le (s := 1) one_pos hΔ0
  set M₀ := max (max j₀ (Nat.ceil (4 * V / ε))) (max (Nat.ceil ((12 * V / ε) ^ 2)) 4) with hMdef
  set r : ℝ := 2 * ((M₀:ℝ) + 1) / (1 - t) with hrdef
  refine ⟨(1 - t) / 2, by linarith, max (max (Nat.ceil (4 * V / ε)) 4) (Nat.ceil r), ?_⟩
  intro N hN c hc n hn
  have hceil1 : Nat.ceil (4 * V / ε) ≤ N :=
    le_trans (Nat.le_max_left (Nat.ceil (4 * V / ε)) 4) (le_trans (Nat.le_max_left _ _) hN)
  have hceil4 : (4:ℕ) ≤ N :=
    le_trans (Nat.le_max_right (Nat.ceil (4 * V / ε)) 4) (le_trans (Nat.le_max_left _ _) hN)
  have hceilr : Nat.ceil r ≤ N := le_trans (Nat.le_max_right _ _) hN
  have hNpos : 0 < N :=
    lt_of_lt_of_le (Nat.ceil_pos.mpr (show (0:ℝ) < 4 * V / ε by positivity)) hceil1
  have hr₁ : (4:ℝ) * V / ε ≤ (N:ℝ) :=
    le_trans (Nat.le_ceil (4 * V / ε)) (Nat.cast_le.2 hceil1)
  have hr₁c : 4 * V ≤ ε * (N:ℝ) := by rw [div_le_iff₀ hε] at hr₁; linarith
  have hrN : r ≤ (N:ℝ) := le_trans (Nat.le_ceil r) (Nat.cast_le.2 hceilr)
  have hsplit : (N:ℝ) * (1 - t) / 2 ≥ ((M₀:ℝ)) + 1 := by
    have hkey : r * (1 - t) ≤ (N:ℝ) * (1 - t) := mul_le_mul_of_nonneg_right hrN (by linarith)
    calc ((M₀:ℝ)) + 1 ≤ r * (1 - t) / 2 := by rw [hrdef]; field_simp; exact le_refl 1
      _ ≤ (N:ℝ) * (1 - t) / 2 := div_le_div_of_nonneg_right hkey (by norm_num)
  have habs := abs_le.1 hn
  have hnN : n.val < N := n.isLt
  have hnle : n.val ≤ N - 1 := by omega
  have hm1 : (((N - n.val - 1 : ℕ) : ℝ) + 1) = (N:ℝ) - (n:ℝ) := by
    rw [show (N - n.val - 1 : ℕ) = N - (n.val + 1) from by omega,
      Nat.cast_sub (show n.val + 1 ≤ N from by omega)]
    push_cast
    ring
  have hM : 0 < (N:ℝ) - (n:ℝ) := by rw [← hm1]; positivity
  have hmn : ((M₀:ℝ)) ≤ ((N - n.val - 1 : ℕ) : ℝ) := by
    have hnhi : (n:ℝ) ≤ (N:ℝ) * ((1 + t) / 2) := by
      have hx : (n:ℝ) / (N:ℝ) ≤ (1 + t) / 2 := by linarith [habs.2]
      have hs2 : (n:ℝ) = (N:ℝ) * ((n:ℝ) / (N:ℝ)) := by field_simp
      rw [hs2]
      exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N)
    have hc : ((N - n.val - 1 : ℕ) : ℝ) = (N:ℝ) - (n:ℝ) - 1 := by
      push_cast [Nat.cast_sub (show n.val ≤ N by omega),
        Nat.cast_sub (show 1 ≤ N - n.val by omega)]
      ring
    rw [hc]
    linarith [hnhi, hsplit]
  have hmj₀ : j₀ ≤ N - n.val - 1 :=
    le_trans (le_trans (Nat.le_max_left j₀ (Nat.ceil (4 * V / ε)))
      (Nat.le_max_left (max j₀ (Nat.ceil (4 * V / ε)))
        (max (Nat.ceil ((12 * V / ε) ^ 2)) 4))) (Nat.cast_le.mp hmn)
  have hm4 : 4 ≤ N - n.val - 1 :=
    le_trans (le_trans (Nat.le_max_right (Nat.ceil ((12 * V / ε) ^ 2)) 4) (Nat.le_max_right _ _))
      (Nat.cast_le.1 hmn)
  have hsq12 : ((12:ℝ) * V / ε) ^ 2 ≤ ((N - n.val - 1 : ℕ) : ℝ) :=
    le_trans (le_trans (Nat.le_ceil (((12:ℝ) * V / ε) ^ 2))
      (Nat.cast_le.2 (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) hmn
  have hsqrtm12 : (12:ℝ) * V / ε ≤ Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := by
    have h1 : Real.sqrt (((12:ℝ) * V / ε) ^ 2) ≤ Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hsq12
    rw [Real.sqrt_sq (show 0 ≤ (12:ℝ) * V / ε from by positivity)] at h1
    exact h1
  have hsqm : (2:ℝ) ≤ Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := by
    have h4m : (4:ℝ) ≤ ((N - n.val - 1 : ℕ) : ℝ) := by exact_mod_cast hm4
    have h2 : (2:ℝ) ^ 2 ≤ ((N - n.val - 1 : ℕ) : ℝ) := by
      have hpow : (2:ℝ) ^ 2 = 4 := by norm_num
      rw [hpow]
      exact h4m
    exact (Real.le_sqrt (show (0:ℝ) ≤ 2 from by norm_num)
      (show 0 ≤ ((N - n.val - 1 : ℕ) : ℝ) from by positivity)).2 h2
  -- the q at auction n
  have hq : c.α (Fin.succ n) * c.lam n = 1 / 2 - kyleE 1 (N - n.val - 1) := by
    have hq0 : c.α (Fin.succ n) * c.lam n
        = kyleRoot (σ_u ^ 2 * (1 / (N:ℝ))) (kyleRhoSeq (σ_u ^ 2 * (1 / (N:ℝ))) (N - n.val - 1)) := by
      have hnlt : n.val < N := n.isLt
      have hqb := q_bridge hv hu hNpos hc (fun _ => rfl)
        (by show 0 < (1:ℝ)/N; positivity) n.val hnlt
      rw [show (⟨n.val, hnlt⟩ : Fin N) = n from rfl] at hqb
      exact hqb
    rw [hq0, kyleRoot_sIndep (by positivity) one_pos (N - n.val - 1), kyleE_root]
  have hcub := hc.cubic hu n
  rw [hq] at hcub
  -- the variance identity at auction n + 1
  have hP' : c.errVar n.succ * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)
      = σ_v ^ 2 := by
    have hle1 : n.val + 1 ≤ N := by omega
    have h0 := errVar_bridge hv hu hNpos hc (fun _ => rfl)
      (by show 0 < (1:ℝ)/N; positivity) (n.val + 1) hle1
    rw [show (⟨n.val + 1, Nat.lt_succ_of_le hle1⟩ : Fin (N + 1)) = n.succ from rfl] at h0
    have hE : ∀ i : ℕ, kyleE (σ_u ^ 2 * (1 / (N:ℝ))) i = kyleE 1 i := fun i ↦
      kyleE_sIndep (by positivity) one_pos i
    simp only [hE] at h0
    have hidx : N - (n.val + 1) = N - n.val - 1 := by omega
    rw [hidx] at h0
    exact h0
  have hcubN : 2 * c.lam n ^ 2 * (1 - (1 / 2 - kyleE 1 (N - n.val - 1))) * σ_u ^ 2
      = (1 - 2 * (1 / 2 - kyleE 1 (N - n.val - 1))) * c.errVar n.succ * (N:ℝ) := by
    have h := congrArg (fun x : ℝ => x * (N:ℝ)) hcub
    rw [mul_assoc (2 * c.lam n ^ 2 * (1 - (1 / 2 - kyleE 1 (N - n.val - 1))))
          (σ_u ^ 2 * (1 / (N:ℝ))) (N:ℝ),
      mul_assoc (σ_u ^ 2 : ℝ) (1 / (N:ℝ)) (N:ℝ),
      mul_comm (1 / (N:ℝ)) (N:ℝ), mul_div_cancel₀ (1:ℝ) (by positivity), mul_one] at h
    exact h
  have hstep : c.lam n ^ 2 * ((1 + 2 * kyleE 1 (N - n.val - 1)) * σ_u ^ 2)
      = (N:ℝ) * (2 * kyleE 1 (N - n.val - 1)) * c.errVar n.succ := by
    linear_combination hcubN
  have hmain : c.lam n ^ 2 * ((1 + 2 * kyleE 1 (N - n.val - 1)) * σ_u ^ 2
        * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i))
      = (N:ℝ) * (2 * kyleE 1 (N - n.val - 1)) * σ_v ^ 2 := by
    linear_combination (norm := ring_nf)
      (∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)) * hstep
      + ((N:ℝ) * (2 * kyleE 1 (N - n.val - 1))) * hP'
  -- abbreviations
  set X := 2 * kyleE 1 (N - n.val - 1) with hXdef
  set a := 1 / (N:ℝ) with hadef
  set f := ((N:ℝ) - (n:ℝ)) * (1 / ((N:ℝ) - (n:ℝ)) - X) with hfdef
  set D := ∏ i ∈ Finset.Ico (N - n.val - 1) N,
    (1 - ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i)) with hDdef
  set S := ∑ i ∈ Finset.Ico (N - n.val - 1) N,
    ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i) with hSdef
  have hSmN : N - n.val - 1 ≤ N := by omega
  have hSle0 : (∑ i ∈ Finset.Ico (N - n.val - 1) N,
      ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i)) ≤ Δ := by
    have hdef : (∑ i ∈ Finset.Ico (N - n.val - 1) N,
        (1 / (i + 1 : ℝ) - 2 * kyleE 1 i)) ≤ Δ := hj₀ (N - n.val - 1) hmj₀ N hSmN
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hdef
    have hd0 : 0 ≤ 1 / (i + 1 : ℝ) - 2 * kyleE 1 i := kyleE_deficit_nonneg one_pos i
    calc ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i)
        ≤ 1 * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i) :=
          mul_le_mul_of_nonneg_right
            ((div_le_one (show (0:ℝ) < (i:ℝ) + 2 by positivity)).mpr (by linarith)) hd0
      _ = 1 / (i + 1 : ℝ) - 2 * kyleE 1 i := by ring
  rw [← hSdef] at hSle0
  have hSle : S ≤ Δ := hSle0
  have hShalf : S ≤ 1 / 2 := le_trans (le_trans hSle hΔq) (by norm_num)
  have hSpos : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (kyleE_deficit_nonneg one_pos i)
  have hSpos' : ∀ i ∈ Finset.Ico (N - n.val - 1) N,
      0 ≤ ((i:ℝ) + 1) / ((i:ℝ) + 2) * (1 / (i + 1 : ℝ) - 2 * kyleE 1 i) := fun i _ =>
    mul_nonneg (by positivity) (kyleE_deficit_nonneg one_pos i)
  have hDge : (1:ℝ) - S ≤ D :=
    prod_one_sub_ge_sum _ _ hSpos' (fun i _ => deficitFactor_le_one one_pos i)
  have hDle : D ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => sub_nonneg.2 (deficitFactor_le_one one_pos i))
      (fun i hi => sub_le_self 1 (hSpos' i hi))
  have hPdec := prod_decomp one_pos (N - n.val - 1) N hSmN
  rw [hm1] at hPdec
  have hXden : (1:ℝ) + X = ((N:ℝ) - (n:ℝ) + 1 - f) / ((N:ℝ) - (n:ℝ)) := by
    rw [hXdef, hfdef]
    field_simp
    ring
  have hPden : ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)
      = ((N:ℝ) + 1) * D / ((N:ℝ) - (n:ℝ)) := by
    rw [hPdec, ← hDdef, div_mul_eq_mul_div]
  have hXM : X * ((N:ℝ) - (n:ℝ)) = 1 - f := by
    rw [hXdef, hfdef]
    field_simp
    ring
  have hXpos : 0 < X := by linarith [hXdef, kyleE_pos one_pos (N - n.val - 1)]
  have hapos : 0 < a := by rw [hadef]; positivity
  have hXe_le : X ≤ 1 / ((N:ℝ) - (n:ℝ)) := by
    have h1 := kyleE_le one_pos (N - n.val - 1)
    rw [hm1, le_div_iff₀ (show (0:ℝ) < 2 * ((N:ℝ) - (n:ℝ)) from by positivity)] at h1
    rw [hXdef, le_div_iff₀ (show (0:ℝ) < (N:ℝ) - (n:ℝ) from hM)]
    linarith
  have haX : a + X ≤ 1 / 2 := by
    have h1 : a ≤ 1 / 4 := by
      rw [hadef]
      exact one_div_le_one_div_of_le (show (0:ℝ) < 4 from by norm_num)
        (show (4:ℝ) ≤ (N:ℝ) from by exact_mod_cast hceil4)
    have hXq : X ≤ 1 / 4 := by
      have hstep : (1:ℝ) / ((N:ℝ) - (n:ℝ)) ≤ 1 / 4 := by
        have h4le : (4:ℝ) ≤ (N:ℝ) - (n.val:ℝ) := by
          rw [← Nat.cast_sub (show n.val ≤ N from by omega)]
          exact_mod_cast (show 4 ≤ N - n.val from by omega)
        exact one_div_le_one_div_of_le (show (0:ℝ) < 4 from by norm_num) h4le
      linarith [hXe_le, hstep]
    linarith [h1, hXq]
  have hf0 : 0 ≤ f := mul_nonneg (by linarith) (by
    have hd := kyleE_deficit_nonneg one_pos (N - n.val - 1)
    rw [hm1] at hd
    linarith)
  have hf1 : f ≤ 1 := by
    calc f ≤ ((N:ℝ) - (n:ℝ)) * (1 / ((N:ℝ) - (n:ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 1 := by field_simp
      _ ≤ 1 := le_rfl
  have hfSmall : f ≤ ε / (4 * V) := by
    have h1 := kyleE_deficit_le one_pos (N - n.val - 1) (by omega)
    rw [hm1, ← hXdef] at h1
    rw [le_div_iff₀ (by positivity : (0:ℝ) < ((N:ℝ) - (n:ℝ)) ^ (2:ℝ))] at h1
    rw [Real.rpow_natCast, sq] at h1
    have h2 : f * ((N:ℝ) - (n:ℝ)) ≤ 1 + Real.log ((N - n.val - 1 : ℕ) : ℝ) := by
      rw [hfdef]
      calc ((N:ℝ) - (n:ℝ)) * (1 / ((N:ℝ) - (n:ℝ)) - X) * ((N:ℝ) - (n:ℝ))
          = (1 / ((N:ℝ) - (n:ℝ)) - X) * ((N:ℝ) - (n:ℝ)) * ((N:ℝ) - (n:ℝ)) := by ring
        _ ≤ 1 + Real.log ((N - n.val - 1 : ℕ) : ℝ) := h1
    have h2d : f ≤ (1 + Real.log ((N - n.val - 1 : ℕ) : ℝ)) / ((N:ℝ) - (n:ℝ)) := by
      rw [le_div_iff₀ (show (0:ℝ) < (N:ℝ) - (n:ℝ) from hM)]
      exact h2
    have hlog2' : Real.log ((N - n.val - 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact log_le_two_sqrt (N - n.val - 1) (by omega)
    have hM2 : (0:ℝ) ≤ (N:ℝ) - (n:ℝ) := le_of_lt hM
    have hd1 : (0:ℝ) < Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hsqm
    have h3 : f ≤ 3 / Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := by
      calc f ≤ (1 + Real.log ((N - n.val - 1 : ℕ) : ℝ)) / ((N:ℝ) - (n:ℝ)) := h2d
        _ ≤ (1 + 2 * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) / ((N:ℝ) - (n:ℝ)) :=
              div_le_div_of_nonneg_right (by linarith [hlog2']) hM2
        _ ≤ (3 * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) / ((N:ℝ) - (n:ℝ)) :=
              div_le_div_of_nonneg_right (by nlinarith [hsqm]) hM2
        _ ≤ 3 / Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := by
              have hcore : Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)
                  = ((N - n.val - 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
              have hc : (3 * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) / ((N:ℝ) - (n:ℝ))
                  * (((N:ℝ) - (n:ℝ)) * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ))
                  ≤ 3 / Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)
                    * (((N:ℝ) - (n:ℝ)) * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) := by
                calc (3 * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) / ((N:ℝ) - (n:ℝ))
                    * (((N:ℝ) - (n:ℝ)) * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ))
                    = 3 * (Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) := by
                      field_simp; ring
                  _ = 3 * ((N - n.val - 1 : ℕ) : ℝ) := by rw [hcore]
                  _ ≤ 3 * ((N:ℝ) - (n:ℝ)) := by nlinarith [hM]
                  _ = 3 / Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)
                      * (((N:ℝ) - (n:ℝ)) * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)) := by
                      field_simp; ring
              exact le_of_mul_le_mul_right hc (by positivity)
      have hkey : (3:ℝ) * (4 * V) ≤ ε * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := by
        calc (3:ℝ) * (4 * V) = (12:ℝ) * V := by ring
          _ = ε * ((12:ℝ) * V / ε) := by field_simp
          _ ≤ ε * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hsqrtm12 (by positivity)
      have hc : (3:ℝ) / Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)
          * (Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) * (4 * V))
          ≤ ε / (4 * V) * (Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) * (4 * V)) := by
        calc (3:ℝ) / Real.sqrt ((N - n.val - 1 : ℕ) : ℝ)
            * (Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) * (4 * V)) = 3 * (4 * V) := by
              field_simp
          _ ≤ ε * Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) := hkey
          _ = ε / (4 * V) * (Real.sqrt ((N - n.val - 1 : ℕ) : ℝ) * (4 * V)) := by
              field_simp
      exact le_of_mul_le_mul_right hc (by positivity)
  -- the two cleared bounds
  have hRup : (N:ℝ) * (1 - f) * ((N:ℝ) - (n:ℝ))
      ≤ (1 + 2 * S) * ((N:ℝ) - (n:ℝ) + 1 - f) * ((N:ℝ) + 1) * D := by
    have hf0' : 0 ≤ (1:ℝ) - f := by linarith
    have hM2 : (0:ℝ) ≤ (N:ℝ) - (n:ℝ) := le_of_lt hM
    have hF : 0 ≤ (N:ℝ) - (n:ℝ) + 1 - f := by linarith
    have hmulnonneg : 0 ≤ ((N:ℝ) + 1) * ((N:ℝ) - (n:ℝ) + 1 - f) :=
      mul_nonneg (by positivity) hF
    have s1 : (N:ℝ) * (1 - f) * ((N:ℝ) - (n:ℝ))
        ≤ ((N:ℝ) + 1) * (1 - f) * ((N:ℝ) - (n:ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (show (N:ℝ) ≤ (N:ℝ) + 1 from by linarith) hf0')
        hM2
    have hF2 : 0 ≤ ((N:ℝ) + 1) * (1 - f) := mul_nonneg (by positivity) hf0'
    have s2 : ((N:ℝ) + 1) * (1 - f) * ((N:ℝ) - (n:ℝ))
        ≤ ((N:ℝ) + 1) * (1 - f) * ((N:ℝ) - (n:ℝ) + 1 - f) :=
      mul_le_mul_of_nonneg_left (by linarith [hM2, hf0']) hF2
    have s3 : (1:ℝ) - f ≤ (1 + 2 * S) * D := by
      have t1 : ((1:ℝ) + 2 * S) * ((1:ℝ) - S) ≥ 1 := by nlinarith only [hShalf, hSpos]
      have hS4 : (0:ℝ) ≤ (1:ℝ) + 2 * S := by linarith
      nlinarith only [hDge, hS4, t1, hf0]
    calc (N:ℝ) * (1 - f) * ((N:ℝ) - (n:ℝ))
        ≤ ((N:ℝ) + 1) * (1 - f) * ((N:ℝ) - (n:ℝ)) := s1
      _ ≤ ((N:ℝ) + 1) * (1 - f) * ((N:ℝ) - (n:ℝ) + 1 - f) := s2
      _ ≤ (1 + 2 * S) * ((N:ℝ) - (n:ℝ) + 1 - f) * ((N:ℝ) + 1) * D := by
          nlinarith only [s3, hmulnonneg]
  have hRlo : (1 - a - f - X) * (1 + X) * (1 + a) * D ≤ (1:ℝ) - f := by
    by_cases hcase : a + f + X ≤ 1
    · have hs0 : 0 ≤ (1:ℝ) - a - f - X := by linarith
      have hp1 : 0 ≤ (1:ℝ) + X := by linarith [hXpos]
      have hp2 : 0 ≤ (1:ℝ) + a := by linarith [hapos]
      have hfac : 0 ≤ (1 - a - f - X) * (1 + X) * (1 + a) :=
        mul_nonneg (mul_nonneg hs0 hp1) hp2
      have s1 : (1 - a - f - X) * (1 + X) * (1 + a) * D
          ≤ (1 - a - f - X) * (1 + X) * (1 + a) :=
        (mul_le_mul_of_nonneg_left hDle hfac).trans (le_of_eq (mul_one _))
      have s2 := squeeze_key a X f (le_of_lt hapos) (le_of_lt hXpos) hf0 hf1 (by linarith)
      calc (1 - a - f - X) * (1 + X) * (1 + a) * D
          ≤ (1 - a - f - X) * (1 + X) * (1 + a) := s1
        _ = (1 - a - f - X) * (1 + a) * (1 + X) := by ring
        _ ≤ 1 - f := s2
    · have hLgt : (1:ℝ) < a + f + X := lt_of_not_ge hcase
      have hs0 : (1:ℝ) - a - f - X ≤ 0 := by linarith
      have hp1 : 0 ≤ (1:ℝ) + X := by linarith [hXpos]
      have hp2 : 0 ≤ (1:ℝ) + a := by linarith [hapos]
      have hd0 : (0:ℝ) ≤ D := by linarith [hDge, hShalf]
      have hrest : 0 ≤ (1 + X) * (1 + a) * D :=
        mul_nonneg (mul_nonneg hp1 hp2) hd0
      have hdneg : (1 - a - f - X) * (1 + X) * (1 + a) * D ≤ 0 := by
        nlinarith only [hs0, hrest]
      linarith [hdneg, hf1]
  have hkeyUp : (N:ℝ) * X
      ≤ (1 + 2 * S) * ((1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)) := by
    have tid : (N:ℝ) * X * (((N:ℝ) - (n:ℝ)) ^ 2)
        ≤ (1 + 2 * S) * ((N:ℝ) - (n:ℝ) + 1 - f) * ((N:ℝ) + 1) * D := by
      calc (N:ℝ) * X * ((N:ℝ) - (n:ℝ)) ^ 2 = (N:ℝ) * X * ((N:ℝ) - (n:ℝ)) * ((N:ℝ) - (n:ℝ)) := by ring
        _ = (N:ℝ) * (1 - f) * ((N:ℝ) - (n:ℝ)) := by rw [hXM]; ring
        _ ≤ (1 + 2 * S) * ((N:ℝ) - (n:ℝ) + 1 - f) * ((N:ℝ) + 1) * D := hRup
    calc (N:ℝ) * X = (N:ℝ) * X * ((N:ℝ) - (n:ℝ)) ^ 2 / ((N:ℝ) - (n:ℝ)) ^ 2 := by field_simp
      _ ≤ (1 + 2 * S) * ((N:ℝ) - (n:ℝ) + 1 - f) * ((N:ℝ) + 1) * D / ((N:ℝ) - (n:ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right tid (by positivity)
      _ = (1 + 2 * S) * ((1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)) := by
            rw [hXden, hPden]
            field_simp
  have hPpos' : 0 < (1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i) :=
    mul_pos (by linarith [hXpos]) (Finset.prod_pos
      (fun i (_ : i ∈ Finset.Ico (N - n.val - 1) N) => by
        have hk := kyleE_pos one_pos i
        linarith))
  have hlam2up : c.lam n ^ 2 * σ_u ^ 2 ≤ σ_v ^ 2 * (1 + 2 * S) := by
    have e1 : c.lam n ^ 2 * σ_u ^ 2 * ((1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i))
        ≤ σ_v ^ 2 * ((1 + 2 * S) * ((1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i))) := by
      have e0 : c.lam n ^ 2 * σ_u ^ 2 * ((1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i))
          = σ_v ^ 2 * ((N:ℝ) * X) := by linear_combination (norm := ring_nf) hmain
      rw [e0]
      exact mul_le_mul_of_nonneg_left hkeyUp (by positivity)
    exact le_of_mul_le_mul_right e1 (by positivity)
  have hlam2lo : σ_v ^ 2 * (1 - a - f - X) ≤ c.lam n ^ 2 * σ_u ^ 2 := by
    have hNa : (N:ℝ) * (1 + a) = (N:ℝ) + 1 := by rw [hadef]; field_simp
    have tid : (1 - a - f - X) * (1 + X) * (((N:ℝ) + 1) * D)
        ≤ (N:ℝ) * X * ((N:ℝ) - (n:ℝ)) := by
      have h2 := hRlo
      rw [hadef] at h2
      calc (1 - a - f - X) * (1 + X) * (((N:ℝ) + 1) * D)
          = (N:ℝ) * ((1 - a - f - X) * (1 + X) * (1 + a) * D) := by rw [← hNa]; ring
        _ ≤ (N:ℝ) * (1 - f) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (N:ℝ) * X * ((N:ℝ) - (n:ℝ)) := by rw [← hXM]; ring
    have core : (1 - a - f - X) * (1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)
        ≤ (N:ℝ) * X := by
      have hdiv := div_le_div_of_nonneg_right tid
        (show (0:ℝ) ≤ (N:ℝ) - (n:ℝ) from le_of_lt hM)
      have hcancel : ((N:ℝ) * X * ((N:ℝ) - (n:ℝ))) / ((N:ℝ) - (n:ℝ)) = (N:ℝ) * X := by
        field_simp
      calc (1 - a - f - X) * (1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)
          = ((1 - a - f - X) * (1 + X) * (((N:ℝ) + 1) * D)) / ((N:ℝ) - (n:ℝ)) := by
            rw [hPden]
            field_simp
        _ ≤ ((N:ℝ) * X * ((N:ℝ) - (n:ℝ))) / ((N:ℝ) - (n:ℝ)) := hdiv
        _ = (N:ℝ) * X := hcancel
    have e1 : σ_v ^ 2 * ((1 - a - f - X) * (1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i))
        ≤ σ_v ^ 2 * ((N:ℝ) * X) := mul_le_mul_of_nonneg_left core (by positivity)
    have e2 : σ_v ^ 2 * ((N:ℝ) * X)
        ≤ c.lam n ^ 2 * σ_u ^ 2 * ((1 + X) * ∏ i ∈ Finset.Ico (N - n.val - 1) N, (1 + 2 * kyleE 1 i)) := by
      linear_combination (norm := ring_nf) hmain
    exact le_of_mul_le_mul_right (le_trans e1 e2) (by positivity)
  -- assemble the λ bound
  have hsq1 : c.lam n ≤ V * (1 + S) := by
    have hSpos2 : (0:ℝ) ≤ S := hSpos
    have h1 : c.lam n ^ 2 ≤ V ^ 2 * (1 + 2 * S) := by
      have e1 : c.lam n ^ 2 * σ_u ^ 2 ≤ V ^ 2 * (1 + 2 * S) * σ_u ^ 2 := by
        calc c.lam n ^ 2 * σ_u ^ 2 ≤ σ_v ^ 2 * (1 + 2 * S) := hlam2up
          _ = V ^ 2 * σ_u ^ 2 * (1 + 2 * S) := by rw [hVdef]; field_simp
          _ = V ^ 2 * (1 + 2 * S) * σ_u ^ 2 := by ring
      exact le_of_mul_le_mul_right e1 (by positivity)
    have h2 : V ^ 2 * (1 + 2 * S) ≤ (V * (1 + S)) ^ 2 := by
      rw [mul_pow]
      nlinarith only [hSpos2, sq_nonneg S]
    nlinarith only [h1, h2, hc.lam_pos n, hSpos2,
      (show 0 ≤ V * (1 + S) from by nlinarith [hV, hSpos2])]
  have hsq2 : V * (1 - (a + f + X)) ≤ c.lam n := by
    by_cases hLg : a + f + X ≤ 1
    · have hLgt' : 0 ≤ (1:ℝ) - (a + f + X) := by linarith
      have hunit : 0 ≤ (1:ℝ) - (a + f + X) := hLgt'
      have hone : (1:ℝ) - (a + f + X) ≤ 1 := by linarith
      have h1 : (V * (1 - (a + f + X))) ^ 2 ≤ c.lam n ^ 2 := by
        have e1 : (V * (1 - (a + f + X))) ^ 2 * σ_u ^ 2 ≤ c.lam n ^ 2 * σ_u ^ 2 := by
          calc (V * (1 - (a + f + X))) ^ 2 * σ_u ^ 2
              = V * V * ((1 - (a + f + X)) * (1 - (a + f + X))) * σ_u ^ 2 := by ring
            _ ≤ V * V * (1 - (a + f + X)) * σ_u ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      ((mul_le_mul_of_nonneg_right hone hunit).trans
                        (le_of_eq (one_mul (1 - (a + f + X)))))
                      (by positivity))
                    (by positivity)
            _ = σ_v ^ 2 * (1 - (a + f + X)) := by rw [hVdef]; field_simp; ring
            _ ≤ c.lam n ^ 2 * σ_u ^ 2 := hlam2lo
        exact le_of_mul_le_mul_right e1 (by positivity)
      have hvn : 0 ≤ V * (1 - (a + f + X)) := by nlinarith only [hV, hLgt']
      nlinarith only [h1, hvn, hc.lam_pos n]
    · have hLgt : (1:ℝ) < a + f + X := lt_of_not_ge hLg
      have hneg : (V:ℝ) * (1 - (a + f + X)) ≤ 0 :=
        mul_le_mul_of_nonneg_right (by linarith [hLgt]) (le_of_lt hV)
      linarith [hc.lam_pos n, hneg]
  have hup : c.lam n - V ≤ V * S := by linarith [hsq1]
  have hlo : V - c.lam n ≤ V * (a + f + X) := by
    calc V - c.lam n ≤ V - V * (1 - (a + f + X)) := by linarith [hsq2]
      _ = V * (a + f + X) := by ring
  have hbudget : V * (a + f + X) + V * S ≤ ε := by
    have b1 : V * a ≤ ε / 4 := by
      have hVle : V ≤ (ε / 4) * (N:ℝ) := by linarith [hr₁c]
      have hVan : V * a * (N:ℝ) ≤ (ε / 4) * (N:ℝ) := by
        calc V * a * (N:ℝ) = V := by rw [hadef]; field_simp
          _ ≤ (ε / 4) * (N:ℝ) := hVle
      exact le_of_mul_le_mul_right hVan (by positivity)
    have b2 : V * f ≤ ε / 4 := by
      have h1 : f * ((4:ℝ) * V) ≤ ε := by
        have h2 : f * ((4:ℝ) * V) ≤ (ε / (4 * V)) * ((4:ℝ) * V) :=
          mul_le_mul_of_nonneg_right hfSmall (by positivity)
        calc f * ((4:ℝ) * V) ≤ (ε / (4 * V)) * ((4:ℝ) * V) := h2
          _ = ε := by field_simp
      linarith
    have b3 : V * X ≤ ε / 4 := by
      have hMge : (4:ℝ) * V ≤ ε * ((N:ℝ) - (n:ℝ)) := by
        have h3 : Nat.ceil (4 * V / ε) ≤ N - n.val - 1 := by
          exact le_trans (le_trans (Nat.le_max_left (Nat.ceil (4 * V / ε)) 4)
            (Nat.le_max_left _ _)) (Nat.cast_le.1 hmn)
        have h4 : (4:ℝ) * V / ε ≤ ((N - n.val - 1 : ℕ) : ℝ) := by
          exact le_trans (Nat.cast_le.2 (Nat.le_ceil (4 * V / ε))) (Nat.cast_le.2 h3)
        rw [div_le_iff₀ hε] at h4
        linarith
      have hVle : V ≤ (ε / 4) * ((N:ℝ) - (n:ℝ)) := by linarith [hMge]
      have hVXM : V * (2 * kyleE 1 (N - n.val - 1)) * ((N:ℝ) - (n:ℝ)) ≤ V := by
        have h1 := kyleE_le one_pos (N - n.val - 1)
        rw [hm1, le_div_iff₀ (show (0:ℝ) < 2 * ((N:ℝ) - (n:ℝ)) from by positivity)] at h1
        calc V * (2 * kyleE 1 (N - n.val - 1)) * ((N:ℝ) - (n:ℝ))
            = V * (kyleE 1 (N - n.val - 1) * (2 * ((N:ℝ) - (n:ℝ)))) := by ring
          _ ≤ V * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ V := mul_one _
      have goalC : V * (2 * kyleE 1 (N - n.val - 1)) * ((N:ℝ) - (n:ℝ))
          ≤ (ε / 4) * ((N:ℝ) - (n:ℝ)) := le_trans hVXM hVle
      have hfin : V * (2 * kyleE 1 (N - n.val - 1)) ≤ ε / 4 :=
        le_of_mul_le_mul_right goalC hM
      rw [hXdef]
      linarith [hfin]
    have b4 : V * S ≤ ε / 8 := by linarith [hΔV, hSle]
    linarith
  exact abs_le.2 ⟨by linarith [hlo, hbudget], by linarith [hup, hbudget]⟩

end KyleLimitAux

/-- **Kyle's auctions tend to the continuous equilibrium.** With `N` auctions of length `1/N`,
uniformly over the dates `n` in any window `|n/N − t| ≤ δ` around a fraction `t < 1` of the
interval, the remaining variance of the value is within `ε` of `(1 − t)σ_v²` and the price impact
of the auction at `n` is within `ε` of `σ_v/σ_u`. -/
theorem kyleContinuousLimit {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) {t : ℝ} (ht : t < 1) :
    ∀ ε > 0, ∃ δ > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ c : KyleCoefficients N,
      c.IsSolution σ_v σ_u (fun _ ↦ (1:ℝ)/N) →
      (∀ n : Fin (N + 1), |(n.val : ℝ)/(N:ℝ) - t| ≤ δ → |c.errVar n - (1 - t) * σ_v ^ 2| ≤ ε) ∧
      (∀ n : Fin N, |(n.val : ℝ)/(N:ℝ) - t| ≤ δ → |c.lam n - σ_v / σ_u| ≤ ε) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, K₁, hK₁⟩ := KyleLimitAux.errVar_close hv hu ht ε hε
  obtain ⟨δ₂, hδ₂, K₂, hK₂⟩ := KyleLimitAux.lam_close hv hu ht ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max K₁ K₂, ?_⟩
  intro N hN c hc
  have h1 := hK₁ N (le_trans (Nat.le_max_left K₁ K₂) hN) c hc
  have h2 := hK₂ N (le_trans (Nat.le_max_right K₁ K₂) hN) c hc
  exact ⟨fun n hn => h1 n (le_trans hn (min_le_left _ _)),
    fun n hn => h2 n (le_trans hn (min_le_right _ _))⟩

/-- **Any affine-in-flow equilibrium moves prices at nearly the continuous depth.** For the
market model with `N` auctions of length `1/N`, any equilibrium price rule that is affine in the
current order flow moves the price, at every date `n` with `|n/N − t| ≤ δ`, by a multiple of the
order flow whose factor is within `ε` of `σ_v/σ_u` — the continuous depth of Kyle's model. -/
theorem kyleContinuousLimitEquilibrium {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {V : Ω → ℝ} {p₀ σ_v σ_u : ℝ} {t : ℝ}
    (hv : 0 < σ_v) (hu : 0 < σ_u) (ht : t < 1) :
    ∀ ε > 0, ∃ δ > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ Δt : Fin N → ℝ, (∀ i, Δt i = 1 / (N:ℝ)) →
      ∀ U : Fin N → Ω → ℝ, ∀ h : KyleSequentialModel μ V U p₀ σ_v σ_u Δt,
      ∀ P : Fin N → (Fin N → ℝ) → ℝ, ∀ X : Fin N → Ω → ℝ,
      KyleSequential.IsAffineInFlow P →
      IsKyleSequentialEquilibrium μ V U p₀ P X →
      ∀ n : Fin N, |(n.val : ℝ)/(N:ℝ) - t| ≤ δ →
        ∃ r : ℝ, |r - σ_v / σ_u| ≤ ε ∧
          KyleSequential.price p₀ P (X + U) n.succ =ᵐ[μ]
            fun ω ↦ KyleSequential.price p₀ P (X + U) n.castSucc ω
              + r * (X n ω + U n ω) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, K₁, hK₁⟩ := kyleContinuousLimit hv hu ht ε hε
  refine ⟨δ₁, hδ₁, K₁, ?_⟩
  intro N hN Δt hΔt1 U h P X hP he n hn
  have hΔtf : Δt = fun _ ↦ (1:ℝ)/N := funext hΔt1
  obtain ⟨c, huniq, -, hmove⟩ := KyleSequential.kyleSequentialEquilibrium h
  rw [hΔtf] at huniq
  have hcsol : c.IsSolution σ_v σ_u (fun _ ↦ (1:ℝ)/N) := (huniq c).mpr rfl
  have hm := (hmove P X hP he).1 n
  exact ⟨c.lam n, (hK₁ N hN c hcsol).2 n hn, hm.2.1⟩

end MathFinLib
