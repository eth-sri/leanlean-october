module

public import Erdos408.Extraction.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The cutoff `Ψ(y) = y Φ(y)`

`TwoSidedCorrelation` weights `w` by `Ψ(w/x) / w`, so the proxy sum's
weight `Φ(w/x)` corresponds to `Ψ(y) = y Φ(y)`, up to the factor `x`. By
Leibniz, `Ψ^{(r+1)} = y Φ^{(r+1)} + (r + 1) Φ^{(r)}`. Since `Φ` vanishes off
`[κ⁻¹, κ]`, so do its derivatives, and `|y Φ^{(r)}(y)| ≤ κ |Φ^{(r)}(y)|`.
Hence `Ψ` lies in the cutoff class with `M'_r = κ M_r + r M_{r-1}` and
`C_Ψ = max C_Φ 0`.
-/

public section

namespace Erdos408

open Filter Real Topology

/-- `|y Φ^{(r)}(y)| ≤ κ |Φ^{(r)}(y)|`. -/
lemma abs_mul_iteratedDeriv_le {Φ } {κ } (hκ : 1 < κ)
    (hsupp : ∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) (r : ℕ) (y : ℝ) :
    |y * iteratedDeriv r Φ y| ≤ κ * |iteratedDeriv r Φ y| := by
  rcases le_or_gt |y| κ with h | h
  · rw [abs_mul]
    gcongr
  · rw [show iteratedDeriv r Φ y = 0 by
      have hκ0 : 0 < κ⁻¹ := by positivity
      rw [((show Φ =ᶠ[𝓝 y] fun _ => 0 by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with z hz
          grind).iteratedDeriv r).eq_of_nhds]
      simp]
    simp

/-- `Ψ(y) = y Φ(y)` is in the cutoff class of `TwoSidedCorrelation` with
`M'_r = κ M_r + r M_{r-1}` and `C_Ψ = max C_Φ 0`. -/
theorem isCutoff_mul_id {κ CΦ } {M } {x } {Φ } (hκ : 1 < κ)
    (hT : 1 ≤ logLog x) (hΦ : IsCutoff κ CΦ M x Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => y * Φ y) ∧
      (∀ y, y * Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) ∧
      ∀ r y, |iteratedDeriv r (fun y => y * Φ y) y| ≤
        (κ * M r + r * M (r - 1)) * Real.log (Real.log x) ^ (max CΦ 0 * r) := by
  obtain ⟨hsmooth, -, hsupp, hder⟩ := hΦ
  have hM : ∀ r, 0 ≤ M r := fun r => by
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hder r 0)) (rpow_pos_of_pos (by linarith) _)
  have hexp : ∀ (r : ℕ) (a : ℝ), a ≤ max CΦ 0 * r →
      Real.log (Real.log x) ^ a ≤ Real.log (Real.log x) ^ (max CΦ 0 * r) :=
    fun r a h => rpow_le_rpow_of_exponent_le hT h
  refine ⟨contDiff_id.mul hsmooth, fun y hy => hsupp y (right_ne_zero_of_mul hy), ?_⟩
  intro r y
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, add_zero, mul_zero, rpow_zero,
      mul_one]
    have h := abs_mul_iteratedDeriv_le hκ hsupp 0 y
    have h0 := hder 0 y
    simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, rpow_zero, mul_one] at h h0
    nlinarith
  | succ r =>
    rw [show iteratedDeriv (r + 1) (fun y => y * Φ y) = fun y => y * iteratedDeriv (r + 1) Φ y + (r + 1) * iteratedDeriv r Φ y by
        have hd := fun k =>
          hsmooth.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
        induction r with
        | zero =>
          rw [iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one]
          funext y
          have h : HasDerivAt (fun y => y * Φ y) (1 * Φ y + y * deriv Φ y) y :=
            (hasDerivAt_id' y).mul (hsmooth.differentiable (by simp) y).hasDerivAt
          rw [h.deriv]
          push_cast
          ring
        | succ r ih =>
          rw [iteratedDeriv_succ, ih]
          funext y
          have h : HasDerivAt (fun y => y * iteratedDeriv (r + 1) Φ y + (r + 1) * iteratedDeriv r Φ y)
              (1 * iteratedDeriv (r + 1) Φ y + y * deriv (iteratedDeriv (r + 1) Φ) y +
                (r + 1) * deriv (iteratedDeriv r Φ) y) y :=
            ((hasDerivAt_id' y).mul ((hd (r + 1)) y).hasDerivAt).add
              (((hd r) y).hasDerivAt.const_mul ((r : ℝ) + 1))
          rw [h.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
          push_cast
          ring]
    have e1 := hexp (r + 1) (CΦ * ↑(r + 1)) (by gcongr; simp)
    have e2 := hexp (r + 1) (CΦ * r) (by
      push_cast
      have : CΦ * r ≤ max CΦ 0 * r := by gcongr; simp
      grind)
    calc _
        ≤ |y * iteratedDeriv (r + 1) Φ y| + (r + 1) * |iteratedDeriv r Φ y| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          grind
      _ ≤ κ * (M (r + 1) * Real.log (Real.log x) ^ (CΦ * ↑(r + 1))) +
            (r + 1) * (M r * Real.log (Real.log x) ^ (CΦ * r)) := by
          gcongr
          · exact (abs_mul_iteratedDeriv_le hκ hsupp (r + 1) y).trans (mul_le_mul_of_nonneg_left (hder (r + 1) y) (by linarith))
          · exact hder r y
      _ ≤ κ * (M (r + 1) * Real.log (Real.log x) ^ (max CΦ 0 * ↑(r + 1))) +
            (r + 1) * (M r * Real.log (Real.log x) ^ (max CΦ 0 * ↑(r + 1))) := by
          gcongr
          · exact hM _
          grind
      _ = _ := by
          grind
