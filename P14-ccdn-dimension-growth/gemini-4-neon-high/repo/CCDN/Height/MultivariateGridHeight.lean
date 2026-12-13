/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Complex.Norm
import CCDN.ForMathlib.MvPolynomial
import CCDN.Height.ComplexGridInterpolation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! Coefficient control on the integer grid in every finite dimension. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private theorem complex_multivariate_coefficient_bound_of_integer_grid {n : ℕ}
    (f : MvPolynomial (Fin n) ℂ) {d : ℕ} (hd : f.totalDegree ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (heval : ∀ a : Fin n → ℕ, (∀ i, a i ≤ d) → ‖eval (fun i => (a i : ℂ)) f‖ ≤ H)
    (m : Fin n →₀ ℕ) : ‖f.coeff m‖ ≤ (3 : ℝ) ^ (n * d) * H := by
  induction n generalizing H with
  | zero =>
    have hh := heval Fin.elim0 fun i => Fin.elim0 i
    rw [eq_C_of_isEmpty f] at hh
    simpa [Subsingleton.elim m 0] using hh
  | succ n ih =>
    let g := (finSuccEquiv ℂ n f).coeff (m 0)
    have hg : g.totalDegree ≤ d := by
      by_cases hzero : g = 0
      · simp [hzero]
      · have := totalDegree_coeff_finSuccEquiv_add_le f (m 0) hzero; dsimp only [g]; omega
    have hvalues (a : Fin n → ℕ) (ha : ∀ i, a i ≤ d) : ‖eval (fun i => (a i : ℂ)) g‖ ≤ (3 : ℝ) ^ d * H := by
      have hh := complex_polynomial_coefficient_bound_of_integer_grid
        (Polynomial.map (eval fun i => (a i : ℂ)) (finSuccEquiv ℂ n f))
        (Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv f).le.trans
          ((degreeOf_le_totalDegree f 0).trans hd))) hH (fun x hx => by
          rw [← eval_eq_eval_mv_eval']
          have hcons : (Fin.cons (x : ℂ) fun i => (a i : ℂ)) =
              fun i => (((Fin.cons x a : Fin (n + 1) → ℕ) i) : ℂ) :=
            funext (Fin.cases rfl fun _ => rfl)
          rw [hcons]; exact heval (Fin.cons x a) (Fin.cases hx ha)) (m 0)
      simpa only [g, Polynomial.coeff_map] using hh
    have hh := ih g hg (by positivity) hvalues m.tail
    rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail] at hh
    exact hh.trans_eq (by rw [show (n + 1) * d = n * d + d by ring, pow_add]; ring)

private lemma three_pow_mul_le (n d : ℕ) : (3 : ℝ) ^ (n * d) ≤ ((d : ℝ) + 1) ^ (n * (d + 1)) := by
  rw [pow_mul', pow_mul']; gcongr
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d <;> norm_num
  · have h3 : (3 : ℝ) ≤ d + 1 := by exact_mod_cast (show 3 ≤ d + 1 by omega)
    exact (pow_le_pow_left₀ (by norm_num) h3 d).trans (pow_le_pow_right₀ (by linarith) d.le_succ)

private lemma coefficient_bound_of_integer_grid_of_ringHom {R : Type*} [CommRing R]
    (φ : R →+* ℂ) {n : ℕ} (f : MvPolynomial (Fin n) R) {d : ℕ} (hd : f.totalDegree ≤ d)
    {H : ℝ} (hH : 0 ≤ H)
    (heval : ∀ a : Fin n → ℕ, (∀ i, a i ≤ d) → ‖φ (eval (fun i => (a i : R)) f)‖ ≤ H)
    (m : Fin n →₀ ℕ) : ‖φ (f.coeff m)‖ ≤ ((d : ℝ) + 1) ^ (n * (d + 1)) * H := by
  have h := complex_multivariate_coefficient_bound_of_integer_grid (map φ f)
    ((totalDegree_map_le _ _).trans hd) hH
    (fun a ha => by simpa [map_eval, Function.comp_def] using heval a ha) m
  rw [coeff_map] at h; exact h.trans (mul_le_mul_of_nonneg_right (three_pow_mul_le n d) hH)

theorem multivariate_coefficient_bound_of_integer_grid {n : ℕ}
    (f : MvPolynomial (Fin n) ℝ) {d : ℕ} (hd : f.totalDegree ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (heval : ∀ a : Fin n → ℕ, (∀ i, a i ≤ d) → |eval (fun i => (a i : ℝ)) f| ≤ H)
    (m : Fin n →₀ ℕ) : |f.coeff m| ≤ ((d : ℝ) + 1) ^ (n * (d + 1)) * H := by
  simpa [Complex.norm_real] using coefficient_bound_of_integer_grid_of_ringHom Complex.ofRealHom f hd hH
    (fun a ha => by simpa [Complex.norm_real] using heval a ha) m

theorem integer_multivariate_coefficient_bound_of_grid {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (heval : ∀ a : Fin n → ℕ, (∀ i, a i ≤ d) → |(eval (fun i => (a i : ℤ)) f : ℝ)| ≤ H)
    (m : Fin n →₀ ℕ) : |(f.coeff m : ℝ)| ≤ ((d : ℝ) + 1) ^ (n * (d + 1)) * H := by
  simpa [Complex.norm_intCast] using coefficient_bound_of_integer_grid_of_ringHom (Int.castRingHom ℂ) f hd hH
    (fun a ha => by simpa [Complex.norm_intCast] using heval a ha) m

theorem exists_integer_multivariate_grid_height_witness {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f ≠ 0) {d : ℕ} (hd : f.totalDegree ≤ d) :
    ∃ a : Fin n → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ d) ∧ eval a f ≠ 0 ∧ ∀ m,
      |(f.coeff m : ℝ)| ≤ ((d : ℝ) + 1) ^ (n * (d + 1)) * |(eval a f : ℝ)| := by
  classical
  let S := Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun a => |(eval (fun i => (a i : ℤ)) f : ℝ)|) ⟨fun _ => 0, by simp [S]⟩
  have hb : ∀ i, a i ≤ d := by simpa only [S, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] using ha
  have hc (m) : |(f.coeff m : ℝ)| ≤ ((d : ℝ) + 1) ^ (n * (d + 1)) * |(eval (fun i => (a i : ℤ)) f : ℝ)| :=
    integer_multivariate_coefficient_bound_of_grid f hd (abs_nonneg _)
      (fun b hbd => hmax b (by simpa only [S, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] using hbd)) m
  refine ⟨fun i => (a i : ℤ), fun i => ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (hb i)⟩, fun hz => hf ?_, hc⟩
  refine MvPolynomial.ext _ _ fun m => ?_
  have hh := hc m; rw [hz, Int.cast_zero, abs_zero, mul_zero] at hh
  exact_mod_cast abs_nonpos_iff.mp hh

end
end CCDN
