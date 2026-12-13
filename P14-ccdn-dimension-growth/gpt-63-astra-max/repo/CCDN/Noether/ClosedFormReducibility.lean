/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateTotalDegree
public import CCDN.Algebra.CharZeroOrGT
import CCDN.Noether.BivariateFactorForms
import CCDN.ForMathlib.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A nontrivial factorization gives two independent forms. Use the two
logarithmic differentials when the factors are coprime. If a prime factor
is repeated, use both its logarithmic differential and `dg/g²`. -/

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial
/-- Full outer degree forces the outer leading coefficient to be constant. -/
lemma bivariate_leadingCoeff_eq_constant {R : Type*} [CommRing R]
    (f : R[X][X]) (htotal : bivariateTotalDegree f ≤ f.natDegree) :
    f.leadingCoeff = C (f.leadingCoeff.coeff 0) := by
  by_cases hc : f.leadingCoeff = 0
  · simp [hc]
  have hn :=
    Polynomial.leadingCoeff_ne_zero.mpr hc
  have h := bivariateTotalDegree_coeff_le f f.natDegree f.leadingCoeff.natDegree hn
  have hz : f.leadingCoeff.natDegree = 0 := by omega
  exact eq_C_of_natDegree_eq_zero hz

private lemma positive_of_leading_unit {K : Type*} [Field K] {f : K[X][X]}
    (hl : IsUnit f.leadingCoeff) (hf : ¬ IsUnit f) : 0 < f.natDegree := by
  by_contra! h
  have h0 := Nat.eq_zero_of_le_zero h
  exact hf (Polynomial.isUnit_iff.mpr ⟨_, hl, by
    rw [leadingCoeff, h0]; exact (eq_C_of_natDegree_eq_zero h0).symm⟩)

theorem closedForm_rank_drop {K : Type*} [Field K]
    (d : ℕ) (hd : 0 < d) (hc : CharZeroOrGT K d)
    (f : K[X][X]) (hf : ¬ Irreducible f) (he : f.natDegree = d)
    (ht : bivariateTotalDegree f ≤ d) :
    (closedFormCoefficientMatrix d f).rank + 2 ≤ 2 * d ^ 2 := by
  have h0 : f ≠ 0 := fun h => by simp [h] at he; omega
  have hnu : ¬IsUnit f := fun h => by have := natDegree_eq_zero_of_isUnit h; omega
  have hu : IsUnit f.leadingCoeff := by
    have hl := bivariate_leadingCoeff_eq_constant f (by omega)
    rw [hl]
    exact (isUnit_iff_ne_zero.mpr (show f.leadingCoeff.coeff 0 ≠ 0 from fun h =>
      (leadingCoeff_ne_zero.mpr h0) (by rw [hl, h, map_zero]))).map C
  obtain ⟨g, hg, h, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hnu h0
  rw [leadingCoeff_mul] at hu
  have hh0 := right_ne_zero_of_mul h0
  have hgp := positive_of_leading_unit (isUnit_of_mul_isUnit_left hu) hg.not_isUnit
  have hhp := positive_of_leading_unit (isUnit_of_mul_isUnit_right hu)
    (fun hh => hf (irreducible_mul_isUnit hh |>.mpr hg))
  rw [natDegree_mul hg.ne_zero hh0] at he
  have hD (a : K[X][X]) (ha : 0 < a.natDegree) (ha' : a.natDegree ≤ d) : a.derivative ≠ 0 :=
    derivative_ne_zero_of_natCast_natDegree_ne_zero (by
      simpa using (map_ne_zero (C : K →+* K[X])).mpr (hc _ ha ha'))
  have hg' := hD g hgp (by omega)
  have hgt := hgp.trans_le (bivariate_natDegree_le_totalDegree g)
  let D := bivariateCoefficientDerivative K
  obtain ⟨hg1,hg2⟩ := bivariate_factor_form_in_grid d g h hg.ne_zero hh0 hgt ht
  have hgf : closedFormOperator (g * h) (h * g.derivative, h * D g) = 0 := by
    change _ - _ - _ + _ = (0 : K[X][X])
    linear_combination bivariate_factor_closed_form g h
  have hgn : (h * g.derivative, h * D g) ≠ 0 := fun e =>
    (mul_ne_zero hh0 hg') (congrArg Prod.fst e)
  by_cases hh : g ∣ h
  · obtain ⟨k, rfl⟩ := hh
    have hk := right_ne_zero_of_mul hh0
    have ht' : bivariateTotalDegree (g*k) ≤ d := by
      rw [bivariateTotalDegree_mul g _ hg.ne_zero hh0] at ht; omega
    obtain ⟨h1,h2⟩ := bivariate_factor_form_in_grid d g k hg.ne_zero hk hgt ht'
    apply closedForm_rank_drop_of_two_forms d _ _ (k * g.derivative, k * D g)
      hg1 hg2 h1 h2 hgf _ hgn
    · intro a ha
      have he : C (C a) * (g*k*g.derivative) = k*g.derivative := by
        simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using congrArg Prod.fst ha
      have hone : C (C a) * g = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero hk hg')
        linear_combination he
      exact hg.not_isUnit (isUnit_of_mul_isUnit_right (hone ▸ isUnit_one))
    have e := bivariate_square_factor_closed_form g k
    rw [sq, mul_assoc] at e
    change _ - _ - _ + _ = (0 : K[X][X])
    linear_combination e
  obtain ⟨h1,h2⟩ := bivariate_factor_form_in_grid d h g hh0 hg.ne_zero
    (hhp.trans_le (bivariate_natDegree_le_totalDegree h)) (by rw [mul_comm]; exact ht)
  apply closedForm_rank_drop_of_two_forms d _ _ (g * h.derivative, g * D h)
    hg1 hg2 h1 h2 hgf _ hgn
  · intro a ha
    have e : C (C a) * (h*g.derivative) = g*h.derivative := by
        simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using congrArg Prod.fst ha
    have hv : g ∣ C (C a) * (h*g.derivative) := by rw [e]; exact dvd_mul_right _ _
    rcases hg.prime.dvd_mul.mp hv with h|h
    · have hn := left_ne_zero_of_mul (e.symm ▸ mul_ne_zero hg.ne_zero (hD _ hhp (by omega)))
      exact hgp.not_ge (by simpa using natDegree_le_of_dvd h hn)
    exact (natDegree_derivative_lt hgp.ne').not_ge
      (natDegree_le_of_dvd ((hg.prime.dvd_mul.mp h).resolve_left hh) hg')
  rw [mul_comm g h]
  change _ - _ - _ + _ = (0 : K[X][X])
  linear_combination bivariate_factor_closed_form h g

end
end CCDN
