module

public import Mathlib
public import PottsDiscontinuity.Bethe.ThetaK

/-!
# Discrete Bethe matrix estimates independent of `ρ`

This file isolates the sign and calculus estimates for the phase difference used
in the discrete diagonal-dominance argument.  It does not include the later
Riemann-sum estimates involving `ρ`.
-/

@[expose] public section

open scoped BigOperators
open Set

namespace PottsDiscontinuity.Bethe

/-- The phase difference used to control the off-diagonal entries. -/
noncomputable def discreteBetheG (Δ x y : ℝ) : ℝ :=
  theta Δ x y - theta Δ (-x) y

/-- If the cosine argument is larger, the corresponding `Xi` kernel is larger. -/
theorem Xi_le_of_cos_le {μ a b : ℝ} (hμ : 0 < μ)
    (hcos : b.cos ≤ a.cos) : Xi μ b ≤ Xi μ a := by
  have hc  := Real.one_lt_cosh.mpr hμ.ne'
  have hda : 0 < μ.cosh - a.cos := by
    grind [Real.cos_le_one]
  have hdb : 0 < μ.cosh - b.cos := by
    linarith
  have hden : μ.cosh - a.cos ≤ μ.cosh - b.cos := by linarith
  simp_all [Xi, div_le_div_iff₀]

/-- The derivative of `G(k(α),k(β))` in `β`, written as a difference of two `Xi` kernels. -/
theorem hasDerivAt_discreteBetheG_kMap {Δ : ℝ} (hΔ : Δ < -1)
    (α β : ℝ) :
    HasDerivAt (fun t => discreteBetheG Δ (kMap (lamOf Δ) α) (kMap (lamOf Δ) t))
      (Xi (2 * lamOf Δ) (α - β) - Xi (2 * lamOf Δ) (-α - β)) β := by
  let lam := lamOf Δ
  have hlam  := lamOf_pos hΔ
  have hfun : (fun t => discreteBetheG Δ (kMap lam α) (kMap lam t)) =
      fun t => kMap (2 * lam) (-α - t) - kMap (2 * lam) (α - t) := by
    funext t
    unfold discreteBetheG
    rw [← kMap_neg lam α]
    grind [theta_kMap_lamOf]
  rw [hfun]
  have harg₁ : HasDerivAt (fun t  => -α - t) (-1) β := by
    change HasDerivAt ((fun _  => -α) - id) _ β
    simpa  using (hasDerivAt_const β _).sub (hasDerivAt_id β)
  have harg₂ : HasDerivAt (fun t  => α - t) (-1) β := by
    change HasDerivAt ((fun _  => α) - id) _ β
    simpa  using (hasDerivAt_const β α).sub (hasDerivAt_id β)
  convert (((hasDerivAt_kMap (by linarith : 0 < 2 * lam) _).comp β harg₁).sub ((hasDerivAt_kMap (by linarith : 0 < 2 * lam) _).comp β harg₂)) using 1
  · rfl
  linarith

/-- The endpoint difference of `G` has a one-arctangent closed form. -/
theorem discreteBetheG_endpoint_formula {Δ : ℝ} (hΔ : Δ < -1)
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) 0) :
    discreteBetheG Δ x 0 - discreteBetheG Δ x (-Real.pi) =
      4 * Real.arctan ((-x.sin) /
        (2 * (-Δ) * (x.cos - Δ))) := by
  let t := -x.sin
  let dm := x.cos - 1 - 2 * Δ
  let dp := x.cos + 1 - 2 * Δ
  have hsin  := Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1
  have ht : 0 ≤ t := by linarith
  have hdm : 0 < dm := by
    grind [Real.neg_one_le_cos]
  have hdp : 0 < dp := by
    linarith
  have hraw : discreteBetheG Δ x 0 - discreteBetheG Δ x (-Real.pi) =
      4 * (Real.arctan (x.sin / dp) - Real.arctan (x.sin / dm)) := by
    unfold discreteBetheG theta
    simp  [neg_div, Real.arctan_neg]
    grind
  have hraw' : discreteBetheG Δ x 0 - discreteBetheG Δ x (-Real.pi) =
      4 * (Real.arctan (t / dm) + Real.arctan (-t / dp)) := by
    rw [hraw, show x.sin = -t by ring]
    simp  [neg_div, Real.arctan_neg]
    ring
  rw [hraw', Real.arctan_add (by
      have hleft  := div_nonneg ht hdm.le
      have hright  := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hdp.le
      nlinarith)] 
  grind [Real.sin_sq_add_cos_sq]

/-- The calculus bound in Lemma 2.5.  Its constant is valid as printed when
`Δ ≤ Δ₀ < -1`; the source line stating only `Δ₀ < 1` is insufficient. -/
theorem discreteBetheG_endpoint_bound {Δ Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1)
    (hΔ : Δ ≤ Δ₀) {x : ℝ} (hx : x ∈ Icc (-Real.pi) 0) :
    discreteBetheG Δ x 0 - discreteBetheG Δ x (-Real.pi) ≤
      4 * Real.arctan (1 / (2 * |Δ₀| * Real.sqrt (Δ₀ ^ 2 - 1))) ∧
    4 * Real.arctan (1 / (2 * |Δ₀| * Real.sqrt (Δ₀ ^ 2 - 1))) < 2 * Real.pi := by
  rw [discreteBetheG_endpoint_formula (hΔ.trans_lt hΔ₀) hx]
  let d := -Δ
  let d₀ := -Δ₀
  let c := x.cos
  let t := -x.sin
  have hd₀ : 1 < d₀ := by linarith
  have hd : d₀ ≤ d := by linarith
  have hc : -1 ≤ c := by grind [Real.neg_one_le_cos]
  have hs₀ : 0 < d₀ ^ 2 - 1 := by nlinarith
  have hs : 0 < d ^ 2 - 1 := by nlinarith
  let w₀ := Real.sqrt (d₀ ^ 2 - 1)
  let w := Real.sqrt (d ^ 2 - 1)
  have hwle : w₀ ≤ w := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have htrig := x.sin_sq_add_cos_sq
  have hsquare : (t * w) ^ 2 ≤ (c + d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs.le]
    nlinarith [sq_nonneg (x.cos * d + 1)]
  have hroot : t * w ≤ c + d := by
    nlinarith
  have harg : t / (2 * d * (c + d)) ≤ 1 / (2 * d₀ * w₀) := by
    have hleft : t / (c + d) ≤ 1 / w :=
      (div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr hs)).2 (by linarith)
    have hdpos : 0 < d := by linarith
    calc
      t / (2 * d * (c + d)) = (1 / (2 * d)) * (t / (c + d)) := by field_simp
      _ ≤ (1 / (2 * d)) * (1 / w) := by
        gcongr
      _ = 1 / (2 * d * w) := by field_simp
      _ ≤ 1 / (2 * d₀ * w₀) := by
        gcongr
  grind [mul_le_mul_of_nonneg_left, Real.arctan_le_arctan_iff, Real.arctan_lt_pi_div_two]

/-- Abstract Levy--Desplanques criterion: strict row diagonal dominance makes a real
square matrix invertible. -/
theorem discrete_strict_row_diagonal_dominance_invertible {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) : A.det ≠ 0 := by
  simp_all [det_ne_zero_of_sum_row_lt_diag]

end PottsDiscontinuity.Bethe
