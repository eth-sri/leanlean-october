/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.TwoTorsion
import CCDN.AuxiliaryPolynomial.AffineHypersurfaceAuxiliary
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.ClassGroup.BalancedGenerator
import CCDN.ClassGroup.NormPolynomial
import CCDN.ClassGroup.NumberFieldLatticeBox
import CCDN.ClassGroup.NumberFieldShortBasis
import CCDN.ClassGroup.QuadraticClassGroupDescent
import CCDN.Height.ScaledHypersurfaceHeight
import CCDN.Noether.BivariateTotalDegree
import CCDN.Noether.ShearNormalization
import CCDN.Plane.AffineNonzeroConstant
import CCDN.Plane.Bezout
import CCDN.Plane.CurveCount
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial NumberField NumberField.InfinitePlace IntermediateField Module
open scoped NumberField IntermediateField
universe u

private lemma double_cover_bivariateTotalDegree {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) (hp : 2 ≤ p.natDegree) :
    bivariateTotalDegree (X ^ 2 - C p : R[X][X]) = p.natDegree := by
  refine le_antisymm ((bivariateTotalDegree_le_iff _ _).mpr fun i j hij => ?_) ?_
  · by_cases hi : i = 2
    · subst i; have hj : j = 0 := by_contra fun h => by simp [coeff_one, h] at hij
      omega
    · by_cases hi0 : i = 0
      · subst i; simpa using le_natDegree_of_ne_zero (by simpa using hij : p.coeff j ≠ 0)
      · simp [coeff_sub, coeff_X_pow, coeff_C, hi, hi0] at hij
  · have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    simpa using bivariateTotalDegree_coeff_le (X ^ 2 - C p : R[X][X]) 0 p.natDegree
      (by simpa using neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0))

private lemma signedNorm_bivariate_map (K E : Type*) [Field K] [NumberField K] [Field E] (β : 𝓞 K) (ε : ℤ) :
    bivariatePolynomialEquiv E (MvPolynomial.map (Int.castRingHom E) (signedNormCurvePolynomial K β ε)) =
      X ^ 2 - C (C (ε : E) * (integerNormPolynomial K β).map (Int.castRingHom E)) := by
  rw [← bivariatePolynomialEquiv_map]; simp only [signedNormCurvePolynomial, AlgEquiv.apply_symm_apply]
  change Polynomial.map (Polynomial.mapRingHom (Int.castRingHom E)) (X ^ 2 - C (C ε * integerNormPolynomial K β)) = _
  simp

private lemma signedNorm_map_totalDegree (K E : Type*) [Field K] [NumberField K] [Field E]
    (β : 𝓞 K) {ε : ℤ} (hε : (ε : E) ≠ 0) (hn : 2 ≤ Module.finrank ℚ K) :
    (MvPolynomial.map (Int.castRingHom E) (signedNormCurvePolynomial K β ε)).totalDegree = Module.finrank ℚ K := by
  have hd : (C (ε : E) * (integerNormPolynomial K β).map (Int.castRingHom E)).natDegree = Module.finrank ℚ K := by
    rw [natDegree_C_mul hε, (integerNormPolynomial_monic K β).natDegree_map, integerNormPolynomial_natDegree]
  have hh : bivariateTotalDegree (bivariatePolynomialEquiv E
      (MvPolynomial.map (Int.castRingHom E) (signedNormCurvePolynomial K β ε))) = Module.finrank ℚ K := by
    rw [signedNorm_bivariate_map, double_cover_bivariateTotalDegree _ (by omega), hd]
  simpa only [bivariateTotalDegree, AlgEquiv.symm_apply_apply] using hh

private lemma signedNorm_map_irred_odd (K E : Type*) [Field K] [NumberField K] [Field E]
    (β : 𝓞 K) {ε : ℤ} (hε : (ε : E) ≠ 0) (hn : Odd (Module.finrank ℚ K)) :
    Irreducible (MvPolynomial.map (Int.castRingHom E) (signedNormCurvePolynomial K β ε)) := by
  refine (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv E)).mp ?_
  rw [signedNorm_bivariate_map]
  let p : E[X] := C (ε : E) * (integerNormPolynomial K β).map (Int.castRingHom E)
  have hp : Odd p.natDegree := by
    rwa [natDegree_C_mul hε, (integerNormPolynomial_monic K β).natDegree_map, integerNormPolynomial_natDegree]
  refine (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc E)
    (monic_X_pow_sub_C p (by decide : (2 : ℕ) ≠ 0))).mpr ?_
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b he => ?_
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hb : b ≠ 0 := fun h => hp0 (IsFractionRing.injective E[X] (RatFunc E) (by simpa [h] using he.symm))
  have hd := congrArg RatFunc.intDegree he
  rw [sq, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_polynomial] at hd
  obtain ⟨k, hk⟩ := hp; have : (p.natDegree : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  omega

private lemma signedNorm_abs_irred_odd_index (K : Type*) [Field K] [NumberField K]
    (β : 𝓞 K) {ε : ℤ} (hε : ε ≠ 0) (hindex : Odd (Module.finrank ℚ⟮(β : K)⟯ K)) :
    AbsolutelyIrreducible (signedNormCurvePolynomial K β ε) := by
  let F := AlgebraicClosure ℚ
  have hQ : (integerNormPolynomial K β).map (Int.castRingHom ℚ) =
      minpoly ℚ (β : K) ^ Module.finrank ℚ⟮(β : K)⟯ K := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ <|
      (Set.infinite_range_of_injective (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℚ)))).mono ?_
    rintro _ ⟨x, rfl⟩
    change ((integerNormPolynomial K β).map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) x) = _
    rw [Polynomial.eval_map_apply, integerNormPolynomial_eval]
    change (Algebra.norm ℤ (algebraMap ℤ (𝓞 K) x - β) : ℚ) = _
    rw [Algebra.coe_norm_int, Polynomial.eval_pow]
    let L := ℚ⟮(β : K)⟯; let γ : L := AdjoinSimple.gen ℚ (β : K)
    have hβ : IsIntegral ℚ (β : K) := IsIntegral.of_finite ℚ (β : K)
    have he : algebraMap L K (algebraMap ℚ L (x : ℚ) - γ) = ((algebraMap ℤ (𝓞 K) x - β : 𝓞 K) : K) := by simp [γ, L]
    rw [← he, ← Algebra.norm_norm (S := L), Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis L K),
      map_pow, ← Module.finrank_eq_card_chooseBasisIndex]
    dsimp only [γ]
    rw [← IntermediateField.adjoin.powerBasis_gen hβ, Algebra.norm_eq_matrix_det (adjoin.powerBasis hβ).basis,
      map_sub, (Algebra.leftMulMatrix (adjoin.powerBasis hβ).basis).commutes]
    change (Matrix.scalar (Fin (adjoin.powerBasis hβ).dim) (x : ℚ) -
      Algebra.leftMulMatrix (adjoin.powerBasis hβ).basis (adjoin.powerBasis hβ).gen).det ^ _ = _
    rw [← Matrix.eval_charpoly, charpoly_leftMulMatrix (adjoin.powerBasis hβ),
      IntermediateField.adjoin.powerBasis_gen hβ, IntermediateField.minpoly_gen]
  have hF : (integerNormPolynomial K β).map (Int.castRingHom F) =
      (minpoly ℚ (β : K)).map (algebraMap ℚ F) ^ Module.finrank ℚ⟮(β : K)⟯ K := by
    rw [show Int.castRingHom F = (algebraMap ℚ F).comp (Int.castRingHom ℚ) by ext; simp,
      ← Polynomial.map_map, hQ, Polynomial.map_pow]
  have hrmPow {p : F[X]} (hp : p ≠ 0) (a : F) (m : ℕ) : rootMultiplicity a (p ^ m) = m * rootMultiplicity a p := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hp) hp), ih]; ring
  refine (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv F)).mp ?_
  rw [signedNorm_bivariate_map, hF]
  have hβ : IsIntegral ℚ (β : K) := IsIntegral.of_finite ℚ (β : K)
  let p : F[X] := (minpoly ℚ (β : K)).map (algebraMap ℚ F)
  let q : F[X] := C (ε : F) * p ^ Module.finrank ℚ⟮(β : K)⟯ K
  have hp0 : p ≠ 0 := fun h => by
    have := minpoly.natDegree_pos hβ; rw [← (minpoly.monic hβ).natDegree_map (algebraMap ℚ F)] at this
    change 0 < p.natDegree at this; simp [h] at this
  have hq0 : q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast hε)) (pow_ne_zero _ hp0)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (ne_of_gt <| Polynomial.natDegree_pos_iff_degree_pos.mp <| by
    rw [show p.natDegree = (minpoly ℚ (β : K)).natDegree from (minpoly.monic hβ).natDegree_map _]; exact minpoly.natDegree_pos hβ)
  have hm : rootMultiplicity a q = Module.finrank ℚ⟮(β : K)⟯ K := by
    have h1 : rootMultiplicity a p = 1 := le_antisymm
      (rootMultiplicity_le_one_of_separable (minpoly.irreducible hβ).separable.map a) ((rootMultiplicity_pos hp0).mpr ha)
    rw [show q = C (ε : F) * p ^ Module.finrank ℚ⟮(β : K)⟯ K from rfl,
      rootMultiplicity_mul hq0, rootMultiplicity_C, hrmPow hp0, h1, mul_one, zero_add]
  change Irreducible (X ^ 2 - C q)
  refine (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)
    (monic_X_pow_sub_C q (by decide : (2 : ℕ) ≠ 0))).mpr ?_
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b he => ?_
  have hi := IsFractionRing.injective F[X] (RatFunc F)
  have hd : algebraMap F[X] (RatFunc F) b.denom ≠ 0 := fun h => b.denom_ne_zero (hi (by simpa using h))
  have hnum : b.num ≠ 0 := RatFunc.num_ne_zero fun h => hq0 (hi (by simpa [h] using he.symm))
  have hpoly : b.num ^ 2 = q * b.denom ^ 2 := hi <| by
    rw [map_pow, map_mul, map_pow, (div_eq_iff hd).mp b.num_div_denom, mul_pow, he]
  have hrm := congrArg (rootMultiplicity a) hpoly
  rw [hrmPow hnum, rootMultiplicity_mul (mul_ne_zero hq0 (pow_ne_zero _ b.denom_ne_zero)), hrmPow b.denom_ne_zero, hm] at hrm
  obtain ⟨k, hk⟩ := hindex; omega

private lemma normCurveBoxHeight_root_le {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 1 ≤ B) :
    (max (2 * B) (Real.sqrt (B ^ n))) ^ (1 / (n : ℝ)) ≤ 2 * Real.sqrt B := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hsq : (2 * Real.sqrt B) ^ 2 = 4 * B := by rw [mul_pow, Real.sq_sqrt hB0]; ring
  have hpow : 4 * B ≤ (2 * Real.sqrt B) ^ n := hsq ▸ pow_le_pow_right₀ (by linarith [Real.one_le_sqrt.mpr hB]) hn
  have hH : max (2 * B) (Real.sqrt (B ^ n)) ≤ (2 * Real.sqrt B) ^ n := max_le (by linarith) <|
    (Real.sqrt_le_left (by positivity)).mpr <|
      (pow_le_pow_left₀ hB0 (by linarith : B ≤ (2 * Real.sqrt B) ^ 2) n).trans_eq (by rw [← pow_mul, ← pow_mul, mul_comm n 2])
  have hh := Real.rpow_le_rpow (by positivity) hH (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hh
  simpa only [one_div] using hh

private lemma discr_bound_of_balanced {D A N : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n)
    (h : N * Real.sqrt D ≤ A * ((9 * D ^ (1 / (n : ℝ))) ^ (n - 1) * Real.sqrt (9 * D ^ (1 / (n : ℝ))))) :
    N ≤ (A * (3 * (9 : ℝ) ^ (n - 1))) * D ^ (1 / 2 - 1 / (2 * (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsqrt : Real.sqrt (9 * D ^ (1 / (n : ℝ))) = 3 * D ^ (1 / (2 * (n : ℝ))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num : (9 : ℝ) = 3 ^ 2),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le]; congr 2; field_simp
  have hp : (D ^ (1 / (n : ℝ))) ^ (n - 1) = D ^ (((n - 1 : ℕ) : ℝ) / n) := by
    rw [← Real.rpow_mul_natCast hD.le]; congr 1; ring
  have hexp : ((n - 1 : ℕ) : ℝ) / n + 1 / (2 * (n : ℝ)) = (1 / 2 - 1 / (2 * (n : ℝ))) + 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp; ring
  have hid : (9 * D ^ (1 / (n : ℝ))) ^ (n - 1) * Real.sqrt (9 * D ^ (1 / (n : ℝ))) =
      (3 * (9 : ℝ) ^ (n - 1)) * D ^ (1 / 2 - 1 / (2 * (n : ℝ))) * Real.sqrt D := by
    rw [mul_pow, hp, hsqrt, Real.sqrt_eq_rpow]
    calc _ = (3 * (9 : ℝ) ^ (n - 1)) * (D ^ (((n - 1 : ℕ) : ℝ) / n) * D ^ (1 / (2 * (n : ℝ)))) := by ring
      _ = (3 * (9 : ℝ) ^ (n - 1)) * (D ^ (1 / 2 - 1 / (2 * (n : ℝ))) * D ^ (1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hD, hexp, Real.rpow_add hD]
      _ = _ := by ring
  rw [hid] at h; exact (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hD)).mp (by nlinarith only [h])

private lemma translationClasses_uniform_count (K : Type*) [Field K] [NumberField K]
    (hn : 2 ≤ Module.finrank ℚ K) {B : ℝ} (hB1 : 1 ≤ B) (hB : |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ)) ≤ B) :
    ((boundedSquareNormTranslationClasses K B).card : ℝ) * Real.sqrt |(discr K : ℝ)| ≤
      (numberFieldLatticeBoxConstant (Module.finrank ℚ K) ((Module.finrank ℚ K : ℝ) ^ 3) *
        (2 : ℝ) ^ Module.finrank ℚ K) * B ^ (Module.finrank ℚ K - 1) := by
  obtain ⟨b, hb, hnorm⟩ := exists_numberField_short_basis K hn
  exact boundedSquareNormTranslationClasses_count_of_relative_short_basis K b hb hB1 (by positivity)
    fun i => (hnorm i).trans (mul_le_mul_of_nonneg_left hB (by positivity))

private lemma odd_degree_bound (K : Type*) [Field K] [NumberField K]
    (hn : 2 ≤ Module.finrank ℚ K) (hodd : Odd (Module.finrank ℚ K)) :
    (classGroupTwoTorsionCard K : ℝ) ≤
      ((12 * affineHypersurfaceAuxiliaryConstant 0 * (Module.finrank ℚ K : ℝ) ^ 4) *
        (numberFieldLatticeBoxConstant (Module.finrank ℚ K) ((Module.finrank ℚ K : ℝ) ^ 3) *
          (2 : ℝ) ^ Module.finrank ℚ K) * (3 * (9 : ℝ) ^ (Module.finrank ℚ K - 1))) *
        |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (Module.finrank ℚ K : ℝ))) := by
  classical
  let n := Module.finrank ℚ K
  have hD1 := one_le_abs_discr K
  let B := 9 * |(discr K : ℝ)| ^ (1 / (n : ℝ))
  have hrootD : 1 ≤ |(discr K : ℝ)| ^ (1 / (n : ℝ)) := Real.one_le_rpow hD1 (by positivity)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨β, _, _, hcover⟩ := exists_norm_curve_family K B
  let H := max (2 * B) (Real.sqrt (B ^ n))
  have hH : 1 ≤ H := le_trans (by linarith) (le_max_left _ _)
  have hcurve (q : boundedSquareNormTranslationClasses K B) {ε : ℤ} (hε : IsUnit ε) :
      (count (signedNormCurveLocus K (β q) ε) H : ℝ) ≤
        (3 * affineHypersurfaceAuxiliaryConstant 0) * (n : ℝ) ^ 4 * H ^ (1 / (n : ℝ)) := by
    let f := signedNormCurvePolynomial K (β q) ε
    have hprim : PrimitiveIntegerPolynomial f := fun c hc => by
      have hcoef : f.coeff (Finsupp.cons 2 (Finsupp.single 0 0)) = 1 := by
        rw [← bivariatePolynomialEquiv_coeff, show f = signedNormCurvePolynomial K (β q) ε from rfl,
          signedNormCurvePolynomial, AlgEquiv.apply_symm_apply]
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num
      exact isUnit_iff_dvd_one.mpr (hcoef ▸ hc _)
    have hdeg : f.totalDegree = n := by
      have hd : (C ε * integerNormPolynomial K (β q)).natDegree = n := by
        rw [natDegree_C_mul hε.ne_zero, integerNormPolynomial_natDegree]
      change bivariateTotalDegree (X ^ 2 - C (C ε * integerNormPolynomial K (β q))) = n
      rw [double_cover_bivariateTotalDegree _ (by omega), hd]
    have hirQ : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) :=
      signedNorm_map_irred_odd K ℚ (β q) (hε.map (Int.castRingHom ℚ)).ne_zero hodd
    have hbad : hypersurfaceBadPrimeFactor f = 1 := by
      have hnone (p : ℕ) : p ∈ (∅ : Finset ℕ) ↔ stepanovThreshold f.totalDegree < p ∧ HypersurfaceBadReduction f p := by
        simp only [Finset.notMem_empty, false_iff, not_and]
        rintro _ ⟨hp, hbad⟩; let : Fact p.Prime := ⟨hp⟩
        have hεp : (ε : AlgebraicClosure (ZMod p)) ≠ 0 := (hε.map (Int.castRingHom _)).ne_zero
        exact hbad.elim (fun h => h ((signedNorm_map_totalDegree K _ (β q) hεp hn).trans hdeg.symm))
          (fun h => h (signedNorm_map_irred_odd K _ (β q) hεp hodd))
      rw [hypersurfaceBadPrimeFactor_eq_exp _
        (signedNorm_map_irred_odd K (AlgebraicClosure ℚ) (β q) (hε.map (Int.castRingHom _)).ne_zero hodd) rfl ∅ hnone]; simp
    obtain ⟨g, ⟨_, hfg, hgz⟩, hgdeg⟩ := affine_hypersurface_auxiliary f hprim (hprim.irreducible_of_rational_map hirQ) (by omega) hH
    let L : ℝ := integerCoefficientHeight (MvPolynomial.homogeneousComponent f.totalDegree f)
    have hL : 1 ≤ L := leading_height_one_le f (ne_zero_of_irreducible_map hirQ)
    have hlogH := Real.log_nonneg hH; have hlogL := Real.log_nonneg hL
    have hdR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow : 1 ≤ H ^ (1 / (n : ℝ)) := Real.one_le_rpow hH (by positivity)
    have hden : 1 ≤ L ^ (1 / ((n : ℝ) * n)) := Real.one_le_rpow hL (by positivity)
    have hmin : 0 ≤ min (Real.log L + n * Real.log H + (n : ℝ) ^ 2) ((n : ℝ) ^ 2) := le_min (by positivity) (by positivity)
    have hfrac : (n : ℝ) * min (Real.log L + n * Real.log H + (n : ℝ) ^ 2) ((n : ℝ) ^ 2) *
          H ^ (1 / (n : ℝ)) / L ^ (1 / ((n : ℝ) * n)) ≤ (n : ℝ) ^ 3 * H ^ (1 / (n : ℝ)) :=
      (div_le_self (by positivity) hden).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)).trans_eq (by ring)
    have hdcube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hdR (by omega : 1 ≤ 3)
    have hlog' := (log_le_dimension_root (by omega : 0 < n) (zero_lt_one.trans_le hH)).trans (mul_le_mul_of_nonneg_right hdcube (by positivity))
    have hcube := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    have hexpr : affineAuxiliaryDegreeExpression 0 n H L 1 ≤ 3 * (n : ℝ) ^ 3 * H ^ (1 / (n : ℝ)) := by
      unfold affineAuxiliaryDegreeExpression
      norm_num only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, Real.rpow_zero, one_mul, sub_self, mul_one,
        show (2 - 1 : ℝ) = 1 by norm_num, show (4 - 1 : ℝ) = 3 by norm_num, Real.rpow_natCast, Real.rpow_ofNat]
      nlinarith
    have hdegree : (g.totalDegree : ℝ) ≤ affineHypersurfaceAuxiliaryConstant 0 * (3 * (n : ℝ) ^ 3 * H ^ (1 / (n : ℝ))) := by
      change (g.totalDegree : ℝ) ≤ affineHypersurfaceAuxiliaryConstant 0 * affineAuxiliaryDegreeExpression 0 f.totalDegree H L (hypersurfaceBadPrimeFactor f) at hgdeg
      rw [hdeg, hbad] at hgdeg
      exact hgdeg.trans (mul_le_mul_of_nonneg_left hexpr (affineHypersurfaceAuxiliaryConstant_pos 0).le)
    have hfgQ : ¬ MvPolynomial.map (Int.castRingHom ℚ) f ∣ MvPolynomial.map (Int.castRingHom ℚ) g :=
      fun h => hfg (hprim.rational_map_dvd_iff.mp h)
    refine integer_zero_count_le_of_family_bound f H _ fun t z hinj hzf hbox => ?_
    have hmapzero (p : MvPolynomial (Fin 2) ℤ) (i : Fin t) (hp : MvPolynomial.eval (z i) p = 0) :
        MvPolynomial.eval (rationalPoint (z i)) (MvPolynomial.map (Int.castRingHom ℚ) p) = 0 := by
      unfold rationalPoint
      simpa only [Function.comp_def, Int.coe_castRingHom, MvPolynomial.map_eval, map_zero] using congrArg (Int.castRingHom ℚ) hp
    have hbezout := plane_common_zeros_card_le (MvPolynomial.map (Int.castRingHom ℚ) f)
      (MvPolynomial.map (Int.castRingHom ℚ) g) hirQ hfgQ (fun i => rationalPoint (z i))
      (fun _ _ h => hinj (funext fun k => Int.cast_injective (congrFun h k)))
      (fun i => hmapzero f i (hzf i)) (fun i => hmapzero g i (hgz (z i) (hbox i) (hzf i)))
    rw [Fintype.card_fin, rational_map_totalDegree, rational_map_totalDegree, hdeg] at hbezout
    exact (show (t : ℝ) ≤ (n : ℝ) * g.totalDegree by exact_mod_cast hbezout).trans <|
      (mul_le_mul_of_nonneg_left hdegree (Nat.cast_nonneg n)).trans_eq (by ring)
  have hpos := (affineHypersurfaceAuxiliaryConstant_pos 0).le
  have hpair (q : boundedSquareNormTranslationClasses K B) :
      ((count (signedNormCurveLocus K (β q) 1) H + count (signedNormCurveLocus K (β q) (-1)) H : ℕ) : ℝ) ≤
        (12 * affineHypersurfaceAuxiliaryConstant 0 * (n : ℝ) ^ 4) * Real.sqrt B := by
    have hp := hcurve q isUnit_one; have hm := hcurve q (by simp : IsUnit (-1 : ℤ))
    push_cast
    calc _ ≤ 2 * (3 * affineHypersurfaceAuxiliaryConstant 0 * (n : ℝ) ^ 4) * H ^ (1 / (n : ℝ)) := by linarith
      _ ≤ 2 * (3 * affineHypersurfaceAuxiliaryConstant 0 * (n : ℝ) ^ 4) * (2 * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left (normCurveBoxHeight_root_le hn hB) (by positivity)
      _ = _ := by ring
  have hs : ((boundedSquareNormIntegers K B).ncard : ℝ) ≤
      (12 * affineHypersurfaceAuxiliaryConstant 0 * (n : ℝ) ^ 4) * (boundedSquareNormTranslationClasses K B).card * Real.sqrt B :=
    (by exact_mod_cast hcover : ((boundedSquareNormIntegers K B).ncard : ℝ) ≤ _).trans <|
      (Finset.sum_le_sum fun q _ => hpair q).trans_eq (by simp; ring)
  have hq := translationClasses_uniform_count K hn hB (by dsimp [B]; linarith)
  have hcard : (classGroupTwoTorsionCard K : ℝ) ≤ (boundedSquareNormIntegers K B).ncard := by
    dsimp only [B, n]; exact_mod_cast classGroupTwoTorsionCard_le_boundedSquareNormIntegers K
  have h1 := mul_le_mul_of_nonneg_right (hcard.trans hs) (Real.sqrt_nonneg |(discr K : ℝ)|)
  have h2 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 12 * affineHypersurfaceAuxiliaryConstant 0 * (n : ℝ) ^ 4 * Real.sqrt B)
  exact discr_bound_of_balanced (zero_lt_one.trans_le hD1) (by omega) (by nlinarith only [h1, h2])

private def noIndexTwoConst (n : ℕ) : ℝ :=
  ((8 * (2 * Real.exp 1 * affineNonzeroConstantBound planeResidueConstant) * (n : ℝ) ^ 4) *
    (numberFieldLatticeBoxConstant n ((n : ℝ) ^ 3) * (2 : ℝ) ^ n) * (3 * (9 : ℝ) ^ (n - 1))) *
      (Real.log 9 + 2) +
    smallSubfieldIntegerCountConstant n * (9 : ℝ) ^ ((n : ℝ) / 4)

private lemma noIndexTwoConst_pos (n : ℕ) : 0 < noIndexTwoConst n := by
  have := affineNonzeroConstantBound_pos planeResidueConstant
  have := numberFieldLatticeBoxConstant_nonneg n (by positivity : 0 ≤ (n : ℝ) ^ 3)
  have := smallSubfieldIntegerCountConstant_pos n
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)
  unfold noIndexTwoConst; positivity

private lemma no_index_two_bound (K : Type u) [Field K] [NumberField K]
    (hn : 2 ≤ Module.finrank ℚ K) (hnoTwo : ∀ L : IntermediateField ℚ K, Module.finrank L K ≠ 2) :
    (classGroupTwoTorsionCard K : ℝ) ≤
      noIndexTwoConst (Module.finrank ℚ K) *
        ((discr K).natAbs : ℝ) ^ (1 / 2 - 1 / (2 * (Module.finrank ℚ K : ℝ))) *
          (Real.log ((discr K).natAbs : ℝ) + 1) := by
  classical
  rw [numberField_discriminant_natAbs_cast]
  let n := Module.finrank ℚ K; let D := |(discr K : ℝ)|; let B := 9 * D ^ (1 / (n : ℝ))
  let C0 := 2 * Real.exp 1 * affineNonzeroConstantBound planeResidueConstant
  let P := 8 * C0 * (n : ℝ) ^ 4
  let A := numberFieldLatticeBoxConstant n ((n : ℝ) ^ 3) * (2 : ℝ) ^ n
  let E := smallSubfieldIntegerCountConstant n * (9 : ℝ) ^ ((n : ℝ) / 4)
  let a := 1 / 2 - 1 / (2 * (n : ℝ))
  have hC0 : 0 < C0 := mul_pos (by positivity) (affineNonzeroConstantBound_pos planeResidueConstant)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hA : 0 ≤ A := mul_nonneg (numberFieldLatticeBoxConstant_nonneg n (by positivity)) (by positivity)
  have hE : 0 ≤ E := mul_nonneg (smallSubfieldIntegerCountConstant_pos n).le (by positivity)
  have hnpos : 0 < n := by dsimp [n]; omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD3 : 3 ≤ D := three_le_abs_discr K hn
  have hD1 : 1 ≤ D := by linarith
  have hD : 0 < D := by linarith
  have hlog : 1 ≤ Real.log D := one_le_log_abs_discr K hn
  have hroot : 1 ≤ D ^ (1 / (n : ℝ)) := Real.one_le_rpow hD1 (by positivity)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B + 1 := by linarith [Real.log_nonneg hB]
  let H := max (2 * B) (Real.sqrt (B ^ n))
  have hH : 1 ≤ H := le_trans (by linarith) (le_max_left _ _)
  let Q := boundedSquareNormTranslationClasses K B
  let sf := (boundedSquareNormIntegers_finite K B).toFinset
  choose r hr hq using fun q : Q => Finset.mem_image.mp q.2
  let β : Q → 𝓞 K := fun q => -r q
  have hb (q : Q) (w : InfinitePlace K) : w (β q : K) ≤ B := by
    change w.val (-((r q : 𝓞 K) : K)) ≤ B; rw [AbsoluteValue.map_neg]
    exact ((boundedSquareNormIntegers_finite K B).mem_toFinset.mp (hr q)).2.1 w
  have hcover : (boundedSquareNormIntegers K B).ncard ≤ (boundedSmallSubfieldIntegers K B).ncard +
      ∑ q : Q, if Odd (Module.finrank ℚ⟮(β q : K)⟯ K) then
        count (signedNormCurveLocus K (β q) 1) H + count (signedNormCurveLocus K (β q) (-1)) H else 0 := by
    let ef := (boundedSmallSubfieldIntegers_finite K B).toFinset
    let tf (q : Q) := if Odd (Module.finrank ℚ⟮(β q : K)⟯ K) then (squareNormTranslateFiber_finite K (β q) B).toFinset else ∅
    have hsub : sf ⊆ ef ∪ Finset.univ.biUnion tf := fun α hα => by
      have hαS := (boundedSquareNormIntegers_finite K B).mem_toFinset.mp hα
      let q : Q := ⟨(α : IntegerTranslationQuotient K), Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩
      obtain ⟨x, hx⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp (hq q).symm)
      have hfib : α ∈ squareNormTranslateFiber K (β q) B := ⟨hαS, x, by
        have hx' : algebraMap ℤ (𝓞 K) x = α - r q := by simpa using hx
        change α = algebraMap ℤ (𝓞 K) x - -r q; rw [hx']; abel⟩
      by_cases hodd : Odd (Module.finrank ℚ⟮(β q : K)⟯ K)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by
          simp only [tf, ite_eq_left hodd]; exact (squareNormTranslateFiber_finite K (β q) B).mem_toFinset.mpr hfib⟩)
      · refine Finset.mem_union_left _ ((boundedSmallSubfieldIntegers_finite K B).mem_toFinset.mpr ?_)
        let L := ℚ⟮(β q : K)⟯
        obtain ⟨k, hk⟩ := (Nat.even_or_odd (Module.finrank L K)).resolve_right hodd
        have hpos : 0 < Module.finrank L K := Module.finrank_pos
        have hne := hnoTwo L; have ht := Module.finrank_mul_finrank ℚ L K
        refine ⟨hfib.1.2.1, L, by have : 4 ≤ Module.finrank L K := by omega
                                  nlinarith, ?_⟩
        obtain ⟨y, hy⟩ := hfib.2; rw [hy]; change algebraMap ℤ K y - (β q : K) ∈ L
        exact L.sub_mem (L.intCast_mem y) (IntermediateField.mem_adjoin_simple_self ℚ (β q : K))
    calc _ = sf.card := Set.ncard_eq_toFinset_card _ _
      _ ≤ ef.card + ∑ q : Q, (tf q).card :=
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _ ≤ _ := by
        rw [← Set.ncard_eq_toFinset_card _ (boundedSmallSubfieldIntegers_finite K B)]
        refine Nat.add_le_add_left (Finset.sum_le_sum fun q _ => ?_) _
        by_cases hodd : Odd (Module.finrank ℚ⟮(β q : K)⟯ K)
        · simp only [tf, ite_eq_left hodd]
          rw [← Set.ncard_eq_toFinset_card _ (squareNormTranslateFiber_finite K (β q) B)]
          exact squareNormTranslateFiber_count_le K (β q) (hb q)
        · simp [tf, hodd]
  have hlogH : Real.log H + n ≤ 2 * (n : ℝ) * (Real.log B + 1) := by
    have hpow : 1 ≤ B ^ n := one_le_pow₀ hB
    have hHle : H ≤ (2 * B) ^ n := max_le
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2 * B) (by omega : 1 ≤ n))
      (((Real.sqrt_le_left (by positivity)).mpr (by nlinarith)).trans (pow_le_pow_left₀ hB0.le (by linarith) n))
    have hl := Real.log_le_log (by linarith) hHle
    rw [Real.log_pow, Real.log_mul (by norm_num) hB0.ne'] at hl
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have := Real.log_nonneg hB; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hcurve (q : Q) (ho : Odd (Module.finrank ℚ⟮(β q : K)⟯ K)) {ε : ℤ} (hε : ε ≠ 0) :
      (count (signedNormCurveLocus K (β q) ε) H : ℝ) ≤ C0 * (n : ℝ) ^ 3 * H ^ (1 / (n : ℝ)) * (Real.log H + n) := by
    have hd := signedNorm_map_totalDegree K ℚ (β q) (by exact_mod_cast hε) hn
    have h := count_rational_plane_of_residue_bound _
      ((absolutelyIrreducibleRat_map_iff _).mpr (signedNorm_abs_irred_odd_index K (β q) hε ho))
      (by omega) hH planeResidueConstant_pos.le planeResidueBound
    rw [hd] at h; simpa only [signedNormCurveLocus, n, curveBound, C0, mul_assoc] using h
  have hpair (q : Q) : ((if Odd (Module.finrank ℚ⟮(β q : K)⟯ K) then
        count (signedNormCurveLocus K (β q) 1) H + count (signedNormCurveLocus K (β q) (-1)) H else 0 : ℕ) : ℝ) ≤
      P * Real.sqrt B * (Real.log B + 1) := by
    by_cases ho : Odd (Module.finrank ℚ⟮(β q : K)⟯ K)
    · simp only [ite_eq_left ho, Nat.cast_add]
      have hp := hcurve q ho (ε := 1) (by norm_num); have hm := hcurve q ho (ε := -1) (by norm_num)
      have hprod := mul_le_mul (normCurveBoxHeight_root_le hn hB) hlogH
        (by linarith [Real.log_nonneg hH, Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * (C0 * (n : ℝ) ^ 3) by positivity)
      calc _ ≤ 2 * (C0 * (n : ℝ) ^ 3) * (H ^ (1 / (n : ℝ)) * (Real.log H + n)) := by linarith
        _ ≤ _ := hh
        _ = _ := by dsimp only [P]; ring
    · simp only [ite_eq_right ho, Nat.cast_zero]; positivity
  have hcoverR : ((boundedSquareNormIntegers K B).ncard : ℝ) ≤ (boundedSmallSubfieldIntegers K B).ncard +
      ∑ q : Q, ((if Odd (Module.finrank ℚ⟮(β q : K)⟯ K) then
        count (signedNormCurveLocus K (β q) 1) H + count (signedNormCurveLocus K (β q) (-1)) H else 0 : ℕ) : ℝ) := by
    exact_mod_cast hcover
  have hcnt : ((boundedSquareNormIntegers K B).ncard : ℝ) ≤
      (boundedSmallSubfieldIntegers K B).ncard + P * Q.card * Real.sqrt B * (Real.log B + 1) :=
    hcoverR.trans <| (add_le_add le_rfl (Finset.sum_le_sum fun q _ => hpair q)).trans_eq (by simp; ring)
  have hQ := translationClasses_uniform_count K hn hB (by dsimp [B]; linarith)
  have hmain : P * Q.card * Real.sqrt B * (Real.log B + 1) ≤ (P * A * (3 * (9 : ℝ) ^ (n - 1))) * D ^ a * (Real.log B + 1) := by
    have hpre : (P * Q.card * Real.sqrt B * (Real.log B + 1)) * Real.sqrt D ≤
        (P * A * (Real.log B + 1)) * (B ^ (n - 1) * Real.sqrt B) := by
      convert mul_le_mul_of_nonneg_left hQ (mul_nonneg (mul_nonneg hP (Real.sqrt_nonneg B)) hlogB) using 1 <;> ring
    convert discr_bound_of_balanced hD hnpos hpre using 1; ring
  have hradlog : Real.log B + 1 ≤ (Real.log 9 + 2) * Real.log D := by
    have hinv : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)
    dsimp [B]; rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hD _).ne', Real.log_rpow hD]; nlinarith
  have hmain' : P * Q.card * Real.sqrt B * (Real.log B + 1) ≤ (P * A * (3 * (9 : ℝ) ^ (n - 1)) * (Real.log 9 + 2)) * D ^ a * Real.log D :=
    hmain.trans (by convert mul_le_mul_of_nonneg_left hradlog (show 0 ≤ (P * A * (3 * (9 : ℝ) ^ (n - 1))) * D ^ a by positivity) using 1; ring)
  have hexc : ((boundedSmallSubfieldIntegers K B).ncard : ℝ) ≤ E * D ^ a * Real.log D := by
    have ha : (1 / 4 : ℝ) ≤ a := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * n)
      dsimp [a]; linarith
    exact (boundedSmallSubfieldIntegers_balanced_count K hD1).trans <|
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD1 ha) hE).trans (le_mul_of_one_le_right (by positivity) hlog)
  have hcard : (classGroupTwoTorsionCard K : ℝ) ≤ (boundedSquareNormIntegers K B).ncard := by
    dsimp only [B, D, n]; exact_mod_cast classGroupTwoTorsionCard_le_boundedSquareNormIntegers K
  have hlog_bound : (classGroupTwoTorsionCard K : ℝ) ≤ noIndexTwoConst n * D ^ a * Real.log D :=
    (hcard.trans hcnt).trans <| (add_le_add hexc hmain').trans_eq (by unfold noIndexTwoConst; dsimp [E, P, C0, A, n, D, a]; ring)
  exact hlog_bound.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (noIndexTwoConst_pos n).le (Real.rpow_nonneg (abs_nonneg _) _)))

/-- The full class-group application, including the logarithmic exponent
specified by the parity of the field degree. -/
theorem classGroup_two_torsion_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = n →
        (classGroupTwoTorsionCard K : ℝ) ≤
          C * |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (n : ℝ))) *
            (Real.log |(discr K : ℝ)|) ^ (1 - n % 2) := by
  classical
  have hunif : ∀ m, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = m →
      (classGroupTwoTorsionCard K : ℝ) ≤ C * ((discr K).natAbs : ℝ) ^ (1 / 2 - 1 / (2 * (m : ℝ))) * (Real.log ((discr K).natAbs : ℝ) + 1) := by
    have hlog1 (K : Type u) [Field K] [NumberField K] : 1 ≤ Real.log ((discr K).natAbs : ℝ) + 1 := by
      rw [numberField_discriminant_natAbs_cast]; linarith [Real.log_nonneg (one_le_abs_discr K)]
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm2 : m = 2
      · subst m; obtain ⟨C, hC, hbound⟩ := quadratic_field_classGroup_base_bound.{u}
        refine ⟨C, hC, fun K _ _ hdeg => ?_⟩
        convert (hbound K hdeg).trans (le_mul_of_one_le_right (by positivity) (hlog1 K)) using 1; norm_num
      by_cases hhalf : 2 ≤ m / 2
      · obtain ⟨C, hC, hbase⟩ := ih (m / 2) (Nat.div_lt_self (by omega) (by omega)) hhalf
        obtain ⟨A, hA, hstep⟩ := quadratic_classGroup_descent_step.{u} (m / 2) hhalf C hC
        refine ⟨max A (noIndexTwoConst m), hA.trans_le (le_max_left _ _), fun K _ _ hdeg => ?_⟩
        by_cases hno : ∀ L : IntermediateField ℚ K, Module.finrank L K ≠ 2
        · have hh := no_index_two_bound K (by omega) hno; rw [hdeg] at hh
          exact hh.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith [hlog1 K]))
        push Not at hno; obtain ⟨L, hL⟩ := hno
        have ht := Module.finrank_mul_finrank ℚ L K
        have hLdeg : Module.finrank ℚ L = m / 2 := by rw [hL, hdeg] at ht; omega
        have hmEq : m = 2 * (m / 2) := by rw [hL, hLdeg, hdeg] at ht; omega
        have hh := hstep L K hLdeg hL (hbase L hLdeg)
        exact (show (classGroupTwoTorsionCard K : ℝ) ≤ A * ((discr K).natAbs : ℝ) ^ (1 / 2 - 1 / (2 * (m : ℝ))) by
          simpa only [← hmEq] using hh).trans <|
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) (hlog1 K))
      · refine ⟨noIndexTwoConst m, noIndexTwoConst_pos m, fun K _ _ hdeg => ?_⟩
        simpa only [hdeg] using no_index_two_bound K (by omega) fun L hL => by
          have := Module.finrank_mul_finrank ℚ L K; rw [hL, hdeg] at this; omega
  obtain ⟨C, hC, hbound⟩ := hunif n (by omega)
  let Codd := (12 * affineHypersurfaceAuxiliaryConstant 0 * (n : ℝ) ^ 4) *
    (numberFieldLatticeBoxConstant n ((n : ℝ) ^ 3) * (2 : ℝ) ^ n) * (3 * (9 : ℝ) ^ (n - 1))
  let T := max Codd (2 * C)
  have hCT : 2 * C ≤ T := le_max_right _ _
  refine ⟨T, by linarith, fun K _ _ hdeg => ?_⟩
  have hlog : 1 ≤ Real.log |(discr K : ℝ)| := one_le_log_abs_discr K (by omega)
  by_cases hodd : Odd n
  · rw [Nat.odd_iff.mp hodd, Nat.sub_self, pow_zero, mul_one]
    have hh := odd_degree_bound K (by omega) (by simpa only [hdeg] using hodd)
    rw [hdeg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [Nat.not_odd_iff.mp hodd, Nat.sub_zero, pow_one]
    have hh := hbound K hdeg; rw [numberField_discriminant_natAbs_cast] at hh
    have hpow : 0 ≤ |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (n : ℝ))) := by positivity
    have hpl : 0 ≤ |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (n : ℝ))) * Real.log |(discr K : ℝ)| := by positivity
    nlinarith [mul_nonneg hC.le hpow]

end
end CCDN
