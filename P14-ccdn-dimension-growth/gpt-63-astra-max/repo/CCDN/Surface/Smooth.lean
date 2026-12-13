/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.AffineHypersurfaceAuxiliary
import CCDN.AuxiliaryPolynomial.BadPrimeCharge
import CCDN.Height.PolynomialBoxHeight
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Determinant.PlaneSingularities
import Mathlib.NumberTheory.Bertrand

/-! Ninety smooth primes of size comparable to `(e B)^(1/200)` give
more than the modulus `B^(1/√d)` we need, with room for the cost of
one more prime in the induction. We may take all the primes from a
single set of bounded cardinality. -/

@[expose] public section
namespace CCDN.Surface
noncomputable section
open MvPolynomial Finset Real

abbrev Equation := MvPolynomial (Fin 3) ℤ

lemma window (m : ℕ) : ∃ E : ℝ, 1 ≤ E ∧ ∀ U : ℝ, 1 ≤ U →
    ∃ W : Finset ℕ, W.card = m ∧ ∀ p ∈ W, Nat.Prime p ∧ U ≤ p ∧ (p : ℝ) ≤ E*U := by
  induction m with
  | zero => exact ⟨1,le_rfl,fun _ _ => ⟨∅,by simp⟩⟩
  | succ m ih =>
    obtain ⟨E,hE,ih⟩ := ih
    refine ⟨2*E, by linarith, fun U hU => ?_⟩
    obtain ⟨W,hW,hw⟩ := ih U hU
    have h := one_le_mul_of_one_le_of_one_le hE hU
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊E*U⌋₊
      (Nat.ne_of_gt (Nat.floor_pos.mpr h))
    have hl : E*U < p := (Nat.floor_lt (by positivity)).mp hlo
    refine ⟨insert p W,by rw [card_insert_of_notMem, hW]; exact fun h => hl.not_ge (hw p h).2.2,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨hp,(le_mul_of_one_le_left (by positivity) hE).trans hl.le,
        (by rw [mul_assoc]; refine (by exact_mod_cast hhi : (q : ℝ) ≤ 2*⌊E*U⌋₊).trans ?_
            gcongr; exact Nat.floor_le (by positivity))⟩
    exact ⟨(hw q hq).1,(hw q hq).2.1,(hw q hq).2.2.trans (by gcongr; linarith)⟩

abbrev Smooth (f : Equation) (x : IntPoint 3) (p : ℕ) :=
  ∃ j, eval (fun i => (x i : ZMod p)) (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0

variable {B U : ℝ} {f : Equation}

private lemma derivative_log (hd : f.totalDegree ≤ 16) (hh : ¬ Tall f B) (hB : 1 ≤ B)
    (x : IntPoint 3) (hx : InBox x B) (j : Fin 3) (hne : eval x (pderiv j f) ≠ 0) :
    log |(eval x (pderiv j f) : ℝ)| ≤ 500 * (1+log B) := by
  let H := (integerCoefficientHeight f : ℝ)
  have hH : 0 < H := by
    unfold H
    exact_mod_cast integerCoefficientHeight_pos f (by rintro rfl; simp at hne)
  have hc : CoefficientHeightLE (pderiv j f) (17*H) := by
    intro e
    rw [coeff_pderiv]
    by_cases he : f.coeff (e + Finsupp.single j 1) = 0
    · simp [he]; positivity
    have h := (degreeOf_le_iff.mp ((degreeOf_le_totalDegree f j).trans hd))
      _ (mem_support_iff.mpr he)
    simp at h
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ e j + 1),mul_comm]
    exact mul_le_mul (by exact_mod_cast (by omega : e j + 1 ≤ 17))
      (coefficient_abs_le_integerCoefficientHeight f _) (by positivity) (by norm_num)
  have heq : (eval x (pderiv j f) : ℝ) =
      eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) (pderiv j f) :=
    eval₂_comp_left (Int.castRingHom ℝ) (RingHom.id ℤ) x _
  have h := polynomial_eval₂_box_bound _ _ B (by positivity) hB hc _ hx
  rw [← heq,Fintype.card_fin] at h
  have hdeg : (pderiv j f).totalDegree ≤ 16 := by
    rw [← rational_map_totalDegree, ← pderiv_map]
    exact (pderiv_totalDegree_le _ _).trans (by rw [rational_map_totalDegree]; omega)
  have hl := log_le_log (abs_pos.mpr (by exact_mod_cast hne))
    (h.trans (show _ ≤ (16+1:ℝ)^3*(17*H)*B^16 by gcongr; exact_mod_cast hdeg))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) hH.ne', log_pow] at hl
  have hd0 : 0 < f.totalDegree := by
    by_contra! h
    have := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [this] at hne
    simp at hne
  have hlog := (div_lt_iff₀ (by positivity : (0:ℝ)<8*f.totalDegree)).mp (not_le.mp hh)
  norm_num at hl hlog
  have : (f.totalDegree : ℝ) * log B ≤ 16 * log B := by gcongr; exact log_nonneg hB; exact_mod_cast hd
  unfold H at hl
  rw [log_abs]
  linarith [log_nonneg hB, log_le_self (show (0:ℝ) ≤ 17 by norm_num)]

lemma smooth_subset (hd : f.totalDegree ≤ 16) (hh : ¬ Tall f B)
    (hB : 1 ≤ B) (hU : 1 ≤ U) (hu : 1 + log B = 200 * log U)
    {W : Finset ℕ} (hW : 100090 ≤ W.card) (hw : ∀ p ∈ W, Nat.Prime p ∧ U ≤ p)
    (x : IntPoint 3) (hx : InBox x B) (j : Fin 3) (hne : eval x (pderiv j f) ≠ 0) :
    ∃ R ⊆ W, R.card = 90 ∧ ∀ p ∈ R, Smooth f x p := by
  let D := eval x (pderiv j f)
  let P := W.filter (fun p : ℕ => (p : ℤ) ∣ D)
  have h1 := derivative_log hd hh hB x hx j hne
  have h2 : P.card * log U ≤ log |(D : ℝ)| := by
    have h := prime_divisor_log_sum_le P (abs_pos.mpr hne)
      (fun p hp => (hw p (mem_filter.mp hp).1).1) (fun _ hp => (dvd_abs _ _).mpr (mem_filter.mp hp).2)
    rw [Int.cast_abs] at h
    convert le_trans (sum_le_sum (fun p (hp : p ∈ P) =>
      log_le_log (by positivity) (hw p (mem_filter.mp hp).1).2)) h using 1
    simp
  have hcard : P.card ≤ 100000 := by
    have hpos : 0 < log U := by linarith [log_nonneg hB]
    have h : (P.card : ℝ) ≤ 100000 := le_of_mul_le_mul_right (by linarith) hpos
    exact_mod_cast h
  obtain ⟨R,hr,hR⟩ := exists_subset_card_eq (show 90 ≤ (W.filter (fun p : ℕ => ¬ (p : ℤ) ∣ D)).card by
    have : P.card + (W.filter (fun p : ℕ => ¬ (p : ℤ) ∣ D)).card = W.card :=
      card_filter_add_card_filter_not _
    omega)
  refine ⟨R,hr.trans (filter_subset ..),hR,fun p hp => ⟨j,?_⟩⟩
  rw [pderiv_map]
  change eval (Int.castRingHom (ZMod p) ∘ x) _ ≠ _
  rw [← map_eval]
  exact fun h => (mem_filter.mp (hr hp)).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)

end
end CCDN.Surface
