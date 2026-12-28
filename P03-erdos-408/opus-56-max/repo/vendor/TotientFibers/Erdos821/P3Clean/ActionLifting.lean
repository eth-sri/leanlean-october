module

public import Erdos821.P3Clean.FourierLifting

/-! Transferring from the regular translation representation to finite weighted orbits. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

theorem weighted_fibre_forms_bound {α β } [Fintype α] [Fintype β]
    (mass) (weight : β → ℝ) (K : β → α → α → ℂ) (C)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ j, 0 ≤ weight j) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, (weight j : ℂ) *
      ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, weight j * ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, weight j * ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ weight j * ∑ a, mass a * ‖f j a‖ ^ 2 :=
    mul_nonneg (hw j) (Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _)))
  have hg (j : β) : 0 ≤ weight j * ∑ b, mass b * ‖g j b‖ ^ 2 :=
    mul_nonneg (hw j) (Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _)))
  have hscale (j : β) (U V : ℝ) : weight j * (C * Real.sqrt U * Real.sqrt V) =
      C * (Real.sqrt (weight j * U) * Real.sqrt (weight j * V)) := by
    rw [Real.sqrt_mul (hw j), Real.sqrt_mul (hw j)]
    grind
  calc
    _ ≤ _ := norm_sum_le _ _
    _ = ∑ j, weight j *
        ‖∑ a, ∑ b, mass a * star (f j a) * K j a b * g j b‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    _ ≤ ∑ j, weight j * (C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hK j Finset.univ Finset.univ (f j) (g j)) (hw j)
    _ = C * ∑ j, Real.sqrt (weight j * ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (weight j * ∑ b, mass b * ‖g j b‖ ^ 2) := by
      rw [Finset.mul_sum]
      grind
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC

section
variable {G V : Type*} [Fintype G] [Fintype V] (act : G → V ≃ V) (weight : V → ℝ) (hw : ∀ r v, weight (act r v) = weight v)
include hw

theorem weighted_orbit_sum_real (f : V → ℝ) :
    ∑ v : V, ∑ r : G, weight v * f (act r v) =
      (Fintype.card G : ℝ) * ∑ v : V, weight v * f v := by
  rw [Finset.sum_comm]
  have h (r : G) : ∑ v : V, weight v * f (act r v) = ∑ v : V, weight v * f v := by
    have hh := Equiv.sum_comp (act r) (fun v => weight v * f v)
    grind
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem weighted_orbit_sum_complex (f : V → ℂ) :
    ∑ v : V, ∑ r : G, (weight v : ℂ) * f (act r v) =
      (Fintype.card G : ℂ) * ∑ v : V, (weight v : ℂ) * f v := by
  rw [Finset.sum_comm]
  have h (r : G) : ∑ v : V, weight v * f (act r v) =
      ∑ v : V, weight v * f v := by
    have hh := Equiv.sum_comp (act r) (fun v => weight v * f v)
    grind
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

theorem orbit_energy {α G V } [Fintype α] [Fintype G] [Fintype V]
    (mass : α → ℝ) (weight : V → ℝ) (act : G → V ≃ V)
    (hw : ∀ r v, weight (act r v) = weight v) (f : α × V → ℂ) :
    ∑ v : V, weight v * ∑ p : α × G, mass p.1 * ‖f (p.1, act p.2 v)‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ p : α × V, mass p.1 * weight p.2 * ‖f p‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ a : α, ∑ v : V, ∑ r : G, weight v * (mass a * ‖f _‖ ^ 2) =
        ∑ a : α, Fintype.card G * ∑ v : V, weight v * (mass a * ‖f _‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      exact weighted_orbit_sum_real act weight hw (fun v => mass a * ‖f _‖ ^ 2)
    _ = _ := by
      simp only [Finset.mul_sum]
      grind
