/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Analysis.PrimeCutoff
public import CCDN.Determinant.HypersurfaceDeterminantRank
public import CCDN.Height.Box
public import CCDN.Height.IntegerCoefficientHeight
public import CCDN.Plane.IntegerPlaneLogHeight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Sqrt
import CCDN.Algebra.MonomialEvaluationMatrix
import CCDN.Algebra.RowSelection
import CCDN.Algebra.ScaledHomogenization
import CCDN.AuxiliaryPolynomial.BadPrimeCharge
import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates
import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeHeight
import CCDN.AuxiliaryPolynomial.HypersurfaceRankArchimedean
import CCDN.AuxiliaryPolynomial.HypersurfaceRankProfile
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.UnscaledHypersurfaceAuxiliary
import CCDN.AuxiliaryPolynomial.UnscaledHypersurfaceBadPrimes
import CCDN.Determinant.BlockDeterminant
import CCDN.Determinant.HypersurfaceMultiplicityEstimate
import CCDN.Determinant.PlaneMultiplicitySmooth
import CCDN.Determinant.ProjectiveHypersurfaceLocal
import CCDN.ForMathlib.MvPolynomial
import CCDN.ForMathlib.StandardExponents
import CCDN.Hilbert.PlaneHilbert
import CCDN.Hilbert.PrincipalStandardMonomials
import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset Matrix

def affineCongruencePoints {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (B : ℝ) (P : Finset ℕ) (a : ℕ → IntPoint n) : Finset (IntPoint n) := by
  classical
  exact (integerBox n B).filter fun x => eval x f = 0 ∧ ∀ p ∈ P, ∀ j, (p : ℤ) ∣ x j - a p j

lemma mem_affineCongruencePoints {n : ℕ} {f : MvPolynomial (Fin n) ℤ}
    {B : ℝ} {P : Finset ℕ} {a : ℕ → IntPoint n} {x : IntPoint n} :
    x ∈ affineCongruencePoints f B P a ↔
      InBox x B ∧ eval x f = 0 ∧ ∀ p ∈ P, ∀ j, (p : ℤ) ∣ x j - a p j := by
  classical
  simp only [affineCongruencePoints, mem_filter, mem_integerBox]

def surfaceCongruenceGapConstant (d : ℕ) (K : ℝ) : ℝ :=
  8 * Real.log d + 2 * (Real.log (2 + 27 * (d : ℝ) ^ 4 * hypersurfaceHeightConstant 4 *
    (1 + K / (d : ℝ) ^ 2)) + 2 * mertensError + 1) + hypersurfaceDeterminantError 1 + 6 * d + 22

def surfaceCongruenceDegreeConstant (d : ℕ) (K : ℝ) : ℝ :=
  d + 2 * (Real.exp (surfaceCongruenceGapConstant d K / 2) + 1) + 1

theorem surfaceCongruenceDegreeConstant_pos (d : ℕ) (K : ℝ) :
    0 < surfaceCongruenceDegreeConstant d K := by
  unfold surfaceCongruenceDegreeConstant; positivity

private lemma exists_surface_standard_auxiliary_of_zero_det {N t M : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (mon : Fin N → (Fin 3 →₀ ℕ))
    (hmon : Function.Injective mon)
    (hstd : ∀ j, mon j ∈ Ideal.standardExponents (Ideal.span {f}) MonomialOrder.degLex)
    (hdegree : ∀ j, (mon j).degree ≤ M) (x : Fin t → IntPoint 3)
    (hdet : ∀ b : Fin N → Fin t, (evaluationMatrix mon (x ∘ b)).det = 0) :
    ∃ g : MvPolynomial (Fin 3) ℤ, g ≠ 0 ∧ ¬ f ∣ map (Int.castRingHom ℚ) g ∧
      g.totalDegree ≤ M ∧ ∀ i, eval (x i) g = 0 := by
  classical
  let A := evaluationMatrix mon x
  obtain ⟨r, b, _, hli, hspan, hr⟩ := exists_independent_spanning_rows (A.map ((↑) : ℤ → ℚ))
  have hrN : r < N := by
    by_contra hn; obtain rfl : r = N := by omega
    have hdet0 : ((A.map ((↑) : ℤ → ℚ)).submatrix b id).det = 0 := by
      rw [show (A.map ((↑) : ℤ → ℚ)).submatrix b id = (Int.castRingHom ℚ).mapMatrix (evaluationMatrix mon (x ∘ b)) by ext; rfl]
      simpa only [RingHom.map_det, map_zero] using congrArg (Int.castRingHom ℚ) (hdet b)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero hdet0
  let A' := evaluationMatrix mon (x ∘ b)
  let AQ : Matrix (Fin r) (Fin N) ℚ := A'.map ((↑) : ℤ → ℚ)
  have hker : AQ.mulVecLin.ker ≠ ⊥ := fun h => by
    have h1 := AQ.mulVecLin.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℚ (LinearMap.range AQ.mulVecLin) ≤ r := by
      simpa using Submodule.finrank_le (LinearMap.range AQ.mulVecLin)
    rw [h, finrank_bot, Module.finrank_pi, Fintype.card_fin] at h1; omega
  obtain ⟨q, hAq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let D : ℕ := ∏ j : Fin N, (q j).den
  have hD : (0 : ℚ) < D := by exact_mod_cast prod_pos fun j _ => (q j).pos
  let v : Fin N → ℤ := fun j => (q j).num * (D / (q j).den : ℕ)
  have hvQ (j : Fin N) : (v j : ℚ) = (D : ℚ) * q j := by
    have hmul : ((D / (q j).den : ℕ) : ℚ) * (q j).den = D := by
      exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ j))
    calc (v j : ℚ) = (q j).num * ((D / (q j).den : ℕ) : ℚ) := by simp only [v, Int.cast_mul, Int.cast_natCast]
      _ = (q j * (q j).den) * ((D / (q j).den : ℕ) : ℚ) := by rw [(q j).mul_den_eq_num]
      _ = q j * (((D / (q j).den : ℕ) : ℚ) * (q j).den) := by ring
      _ = _ := by rw [hmul, mul_comm]
  have hv : v ≠ 0 := fun h => hq0 (funext fun j => (mul_eq_zero.mp (by rw [← hvQ j, h]; simp)).resolve_left hD.ne')
  have hAv : A' *ᵥ v = 0 := by
    ext i; refine Int.cast_injective (α := ℚ) ?_
    calc ((A' *ᵥ v) i : ℚ) = ∑ j, (A' i j : ℚ) * (v j : ℚ) := by simp [Matrix.mulVec, dotProduct]
      _ = (D : ℚ) * ∑ j, (A' i j : ℚ) * q j := by
          simp_rw [hvQ]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by simpa [AQ, Matrix.mulVec, dotProduct] using congrArg ((D : ℚ) * ·) (congrFun hAq i)
  let g := polynomialOfCoefficients mon v
  have hg0 : g ≠ 0 := polynomialOfCoefficients_ne_zero mon hmon hv
  refine ⟨g, hg0, fun hdvd => (map_ne_zero_iff _ (map_injective _ Int.cast_injective)).mpr hg0
    (Ideal.eq_zero_of_mem_restrictSupport_standardExponents (Ideal.span {f}) MonomialOrder.degLex
      (fun m hm => by_contra fun hbad => (mem_support_iff.mp hm) <| by
        show (map (Int.castRingHom ℚ) g).coeff m = 0
        rw [coeff_map]; dsimp only [g]; rw [polynomialOfCoefficients, ← lcoeff_apply, map_sum]
        simp only [lcoeff_apply, coeff_monomial]
        rw [sum_eq_zero fun j _ => by simp only [ite_eq_right_iff]; exact fun he => (hbad (he ▸ hstd j)).elim, map_zero])
      (Ideal.mem_span_singleton.mpr hdvd)),
    totalDegree_polynomialOfCoefficients_le mon v hdegree, fun i =>
      vanishes_of_evaluation_row_mem_span mon (x ∘ b) v hAv (x i) (by
        change (A.map ((↑) : ℤ → ℚ)).row i ∈ _
        rw [show Submodule.span ℚ (Set.range ((evaluationMatrix mon (x ∘ b)).map ((↑) : ℤ → ℚ)).row) =
          Submodule.span ℚ (Set.range (A.map ((↑) : ℤ → ℚ)).row) from hspan]
        exact Submodule.subset_span ⟨i, rfl⟩)⟩

private lemma minorGcd_dvd_abs_det {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) :
    Int.Matrix.minorGcd A ∣ |A.det| := by
  have h : Int.Matrix.minorGcd A ∣ A.det :=
    Finset.gcd_dvd (mem_univ (OrderIso.refl (Fin N)).toOrderEmbedding)
  rcases abs_choice A.det with h1 | h1
  · rwa [h1]
  · rw [h1]; exact dvd_neg.mpr h

theorem exists_surface_congruence_auxiliary
    (f : MvPolynomial (Fin 3) ℤ) (hir : AbsolutelyIrreducible f)
    (hd : 0 < f.totalDegree) {K H B : ℝ} (hK : 0 ≤ K) (hH : 1 ≤ H) (hB : 1 ≤ B)
    (hcoeff : CoefficientHeightLE f H) (hheight : Real.log H ≤ K * (Real.log B + 1))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ → IntPoint 3)
    (ha : ∀ p ∈ P, eval₂ (Int.castRingHom (ZMod p)) (fun j => (a p j : ZMod p)) f = 0)
    (hsmooth : ∀ p ∈ P, ∃ j, eval (fun i => (a p i : ZMod p))
      (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0) :
    ∃ g : MvPolynomial (Fin 3) ℤ, g ≠ 0 ∧
      ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) g ∧
      (g.totalDegree : ℝ) ≤ surfaceCongruenceDegreeConstant f.totalDegree K *
        (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) / Real.exp (∑ p ∈ P, Real.log p) + 1) *
        (1 + Real.log B + ∑ p ∈ P, Real.log p) ∧
      ∀ x ∈ affineCongruencePoints f B P a, eval x g = 0 := by
  classical
  let d := f.totalDegree
  let Q := ∑ p ∈ P, Real.log p
  have hQ : 0 ≤ Q := sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)
  have hlogB := Real.log_nonneg hB
  have hlogH := Real.log_nonneg hH
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let T := 1 + Real.log B + Q
  let ρ := B ^ (1 / Real.sqrt (d : ℝ)) / Real.exp Q
  let E := Real.exp (surfaceCongruenceGapConstant d K / 2) + 1
  let S := E * (ρ + 1) * T
  have hT : 1 ≤ T := by dsimp only [T]; linarith
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hE : 1 ≤ E := by dsimp only [E]; linarith [Real.exp_pos (surfaceCongruenceGapConstant d K / 2)]
  have hS0 : 0 < S := by dsimp only [S]; positivity
  let M := d + ⌈2 * S⌉₊
  have hdM : d ≤ M := Nat.le_add_right _ _
  have hMR : (d : ℝ) ≤ M := by exact_mod_cast hdM
  have hMl : 2 * S ≤ (M : ℝ) - d + 1 := by
    have := Nat.le_ceil (2 * S); dsimp only [M]; push_cast; linarith
  have hMu : (M : ℝ) ≤ surfaceCongruenceDegreeConstant d K * (ρ + 1) * T := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * S by positivity)
    have : 1 ≤ (ρ + 1) * T := by nlinarith
    dsimp only [M, S] at this ⊢; push_cast
    change _ ≤ ((d : ℝ) + 2 * E + 1) * (ρ + 1) * T
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (d : ℝ) + 1 by positivity)]
  have hf : f ≠ 0 := ne_zero_of_irreducible_map hir
  let fQ := map (Int.castRingHom ℚ) f
  have hdeg : fQ.totalDegree = d := rational_map_totalDegree f
  have hfQ : fQ ≠ 0 := (map_ne_zero_iff _ (map_injective _ Int.cast_injective)).mpr hf
  let Smon := standardMonomialPrefix (Ideal.span {fQ}) MonomialOrder.degLex M
  let emon := (Fintype.equivFin Smon).symm
  let N := Fintype.card Smon
  let mon : Fin N → (Fin 3 →₀ ℕ) := fun j => (emon j).val
  have hNcard : N = Smon.card := Fintype.card_coe Smon
  have hbounds (k : ℕ) (hk : d ≤ k) :
      (d : ℝ) * ((k : ℝ) - d + 1) ^ 2 / 2 ≤ Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) k) ∧
      (Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) k) : ℝ) ≤ (d : ℝ) * ((k : ℝ) + 2) ^ 2 / 2 := by
    have hb := hypersurface_rank_power_bounds (r := 2) (d := d) (M := k) hk
      (by simpa only [finrank_restrictTotalDegree, Fintype.card_fin, hdeg] using
        principal_filtered_finrank fQ hfQ (hdeg ▸ hk))
    norm_num at hb; exact hb
  have hNrank : N = Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) M) :=
    hNcard.trans (standardMonomialPrefix_card (Ideal.span {fQ}) M)
  have hNlo : (d : ℝ) * ((M : ℝ) - d + 1) ^ 2 / 2 ≤ N := hNrank ▸ (hbounds M hdM).1
  have hNhi : (N : ℝ) ≤ (d : ℝ) * ((M : ℝ) + 2) ^ 2 / 2 := hNrank ▸ (hbounds M hdM).2
  have hN : 0 < N := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < d * ((M : ℝ) - d + 1) ^ 2 / 2) hNlo
  have hweight : (∑ j, ((Finsupp.degree (mon j) : ℕ) : ℝ)) ≤
      (2 / 3 : ℝ) * N * Real.sqrt (2 * N / (d : ℝ)) + (2 * d + 2) * N := by
    have hsq : ∀ n : ℕ, (n : ℝ) ^ 3 / 3 ≤ ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ]; push_cast; nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    have hsum1 : (d : ℝ) / 2 * ∑ i ∈ range (M - d), ((i : ℝ) + 1) ^ 2 ≤
        ∑ i ∈ range (M - d), (Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) (d + i)) : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun i _ => ?_
      have h := (hbounds (d + i) (by omega)).1; push_cast at h; linarith
    have hnum := mul_le_mul_of_nonneg_left (hsq (M - d)) (show 0 ≤ (d : ℝ) / 2 by positivity)
    rw [Nat.cast_sub hdM] at hnum
    have hprefix : ∑ i ∈ range (M - d), (Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) (d + i)) : ℝ) ≤
        ∑ k ∈ range M, (Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) k) : ℝ) := by
      conv_rhs => rw [show M = d + (M - d) by omega, sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hidR : (∑ j ∈ Smon, ((Finsupp.degree j : ℕ) : ℝ)) +
        ∑ k ∈ range M, (Module.finrank ℚ (filteredCoordinateSpace (Ideal.span {fQ}) k) : ℝ) = (M : ℝ) * N := by
      rw [hNrank]; exact_mod_cast standardMonomialPrefix_weight_identity (Ideal.span {fQ}) M
    have hW : (∑ j, ((Finsupp.degree (mon j) : ℕ) : ℝ)) + (d : ℝ) * ((M : ℝ) - d) ^ 3 / 6 ≤ (M : ℝ) * N := by
      rw [show (∑ j, ((Finsupp.degree (mon j) : ℕ) : ℝ)) = ∑ j ∈ Smon, ((Finsupp.degree j : ℕ) : ℝ) by
        rw [← Finset.sum_coe_sort Smon]; exact emon.sum_comp (fun j : Smon => ((Finsupp.degree j.val : ℕ) : ℝ))]
      linarith
    let R : ℝ := Real.sqrt (2 * (N : ℝ) / (d : ℝ))
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hroot : (d : ℝ) * R ^ 2 = 2 * N := by dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; field_simp
    have hRlo : (M : ℝ) - d ≤ R := Real.le_sqrt_of_sq_le ((le_div_iff₀ hd0).mpr (by nlinarith only [hNlo, hd0, hMR]))
    have hRhi : R ≤ (M : ℝ) + 2 := (Real.sqrt_le_left (by positivity)).mpr ((div_le_iff₀ hd0).mpr (by nlinarith only [hNhi, hd0]))
    have hcube : R ^ 3 - ((M : ℝ) - d) ^ 3 ≤ 3 * ((d : ℝ) + 2) * R ^ 2 := by
      have hsq' : ((M : ℝ) - d) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith only [hMR]) hRlo 2
      have h1 : 0 ≤ (R - ((M : ℝ) - d)) * (3 * R ^ 2 - (R ^ 2 + R * ((M : ℝ) - d) + ((M : ℝ) - d) ^ 2)) :=
        mul_nonneg (by linarith only [hRlo]) (by nlinarith only [hsq', hR0, hMR, hRlo])
      have h2 : 0 ≤ (((d : ℝ) + 2) - (R - ((M : ℝ) - d))) * R ^ 2 :=
        mul_nonneg (by linarith only [hRhi]) (sq_nonneg R)
      nlinarith only [h1, h2]
    have hc := mul_le_mul_of_nonneg_left hcube hd0.le
    have hr3 : (d : ℝ) * R ^ 3 = 2 * N * R := by linear_combination R * hroot
    have hr2 : 3 * (d : ℝ) * ((d : ℝ) + 2) * R ^ 2 = 6 * ((d : ℝ) + 2) * N := by linear_combination 3 * ((d : ℝ) + 2) * hroot
    nlinarith only [hW, hc, hr3, hr2, mul_le_mul_of_nonneg_right (show (M : ℝ) ≤ R + d by linarith only [hRlo]) (Nat.cast_nonneg (α := ℝ) N)]
  let qCharge : ℝ := Real.log (1 + 27 * (d : ℝ) ^ 4 *
    (hypersurfaceHeightConstant 4 * (1 + Real.log H / (d : ℝ) ^ 2)) + Q) + 2 * mertensError + 1
  have hgap : Real.log (N.factorial : ℝ) + (∑ j, ((Finsupp.degree (mon j) : ℕ) : ℝ)) * Real.log B <
      hypersurfaceRankLowerBound 1 N d qCharge + (hypersurfaceDeterminantMain 1 N - (3 : ℝ) * N) * Q := by
    have hsq : S ^ 2 ≤ (N : ℝ) := by
      have h1 : (2 * S) ^ 2 ≤ ((M : ℝ) - d + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hMl 2
      nlinarith only [h1, hNlo, mul_le_mul_of_nonneg_right hdR (sq_nonneg ((M : ℝ) - d + 1)), sq_nonneg S]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hroot : T ≤ Real.sqrt (N : ℝ) :=
      (show T ≤ S by have h1 : 1 ≤ E * (ρ + 1) := by nlinarith only [hE, hρ]
                     nlinarith only [h1, hT]).trans (Real.le_sqrt_of_sq_le hsq)
    have hlogS : 2 * Real.log S ≤ Real.log (N : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
    have hlogE : surfaceCongruenceGapConstant d K / 2 ≤ Real.log E := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
        (by dsimp only [E]; linarith only : Real.exp (surfaceCongruenceGapConstant d K / 2) ≤ E)
    have hlogρ : (1 / Real.sqrt (d : ℝ)) * Real.log B - Q ≤ Real.log (ρ + 1) := by
      have := Real.log_le_log hρ (by linarith only : ρ ≤ ρ + 1)
      rwa [show Real.log ρ = (1 / Real.sqrt (d : ℝ)) * Real.log B - Q by
        dsimp only [ρ]; rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_rpow (by linarith only [hB]), Real.log_exp]] at this
    have hSeq : Real.log S = Real.log E + Real.log (ρ + 1) + Real.log T := by
      dsimp only [S]; rw [Real.log_mul (by positivity) (by linarith only [hT]), Real.log_mul (by positivity) (by positivity)]
    have hhc : 0 ≤ hypersurfaceHeightConstant 4 := zero_le_one.trans (hypersurfaceHeightConstant_one_le 4)
    let C := 27 * (d : ℝ) ^ 4 * hypersurfaceHeightConstant 4
    have hcharge : qCharge ≤ Real.log T + Real.log (2 + C * (1 + K / (d : ℝ) ^ 2)) + 2 * mertensError + 1 := by
      have hdiv : Real.log H / (d : ℝ) ^ 2 ≤ K / (d : ℝ) ^ 2 * T := by
        rw [div_mul_eq_mul_div]; gcongr; dsimp only [T]; nlinarith only [hK, hQ, hheight]
      have hins : 1 + C * (1 + Real.log H / (d : ℝ) ^ 2) + Q ≤ (2 + C * (1 + K / (d : ℝ) ^ 2)) * T := by
        have hC : 0 ≤ C := by dsimp only [C]; positivity
        have hm := mul_le_mul_of_nonneg_left hdiv hC
        have hc1 := mul_le_mul_of_nonneg_left hT hC
        dsimp only [T] at hdiv hm hc1 ⊢; nlinarith only [hlogB, hQ, hm, hc1]
      have hl := Real.log_le_log (by positivity) hins
      rw [Real.log_mul (by positivity) (by linarith only [hT])] at hl
      dsimp only [qCharge, C, T] at hl ⊢; simp only [mul_assoc] at hl ⊢; linarith only [hl]
    have hfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
      (show Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N by
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.factorial_le_pow N : (N.factorial : ℝ) ≤ (N : ℝ) ^ N)).trans
        (by gcongr; simpa only [Nat.cast_ofNat, ← Real.sqrt_eq_rpow] using log_le_dimension_root (r := 2) (by omega) hNR)
    let A : ℝ := Real.sqrt 2 / 3 * N * Real.sqrt N
    have hA : 0 < A := by dsimp only [A]; positivity
    have hA' : (N : ℝ) * Real.sqrt N ≤ 3 * A := by
      have hh := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2))
        (show 0 ≤ (N : ℝ) * Real.sqrt N by positivity)
      dsimp only [A]; linarith only [hh]
    have hmain : (2 / 3 : ℝ) * N * Real.sqrt (2 * N / (d : ℝ)) = A * (2 / Real.sqrt (d : ℝ)) := by
      dsimp only [A]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]; ring
    have hlow : hypersurfaceRankLowerBound 1 N d qCharge + (hypersurfaceDeterminantMain 1 N - (3 : ℝ) * N) * Q =
        A * (Real.log N + 2 * Q - 8 * Real.log d - 2 * qCharge - hypersurfaceDeterminantError 1) - 3 * N * Q := by
      unfold hypersurfaceRankLowerBound hypersurfaceDeterminantMain factorialRoot
      norm_num only [Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one,
        Nat.cast_add, Nat.cast_succ, mul_one]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg N) (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      dsimp only [A]; ring
    have hbr : (2 / Real.sqrt (d : ℝ)) * Real.log B + (6 * d + 22) ≤
        Real.log N + 2 * Q - 8 * Real.log d - 2 * qCharge - hypersurfaceDeterminantError 1 := by
      unfold surfaceCongruenceGapConstant at hlogE
      have heq : (2 / Real.sqrt (d : ℝ)) * Real.log B = 2 * ((1 / Real.sqrt (d : ℝ)) * Real.log B) := by ring
      linarith only [hlogS, hSeq, hlogE, hlogρ, hcharge, heq]
    have herr : Real.log (N.factorial : ℝ) + (2 * d + 2) * N * Real.log B + 3 * N * Q ≤ A * (6 * d + 21) := by
      dsimp only [T] at hroot
      have hb' := mul_le_mul_of_nonneg_left (show Real.log B ≤ Real.sqrt N by linarith only [hroot, hQ])
        (show 0 ≤ (2 * (d : ℝ) + 2) * N by positivity)
      have hq' := mul_le_mul_of_nonneg_left (show Q ≤ Real.sqrt N by linarith only [hroot, hlogB])
        (show 0 ≤ 3 * (N : ℝ) by positivity)
      have hsc := mul_le_mul_of_nonneg_left hA' (show 0 ≤ 2 * (d : ℝ) + 7 by positivity)
      linarith only [hfac, hb', hq', hsc]
    have hwB := mul_le_mul_of_nonneg_right hweight hlogB
    rw [hmain] at hwB
    have hm := mul_le_mul_of_nonneg_left hbr hA.le
    rw [hlow]; linarith only [hwB, hm, herr, hA]
  let X := affineCongruencePoints f B P a
  let ex := (Fintype.equivFin X).symm
  let x : Fin (Fintype.card X) → IntPoint 3 := fun i => (ex i).val
  have hx (i) := mem_affineCongruencePoints.mp (ex i).property
  have hdegmon (j : Fin N) : (mon j).degree ≤ M := ((mem_standardMonomialPrefix _ _ _ _).mp (emon j).property).2
  have hdet : ∀ b : Fin N → Fin (Fintype.card X), (evaluationMatrix mon (x ∘ b)).det = 0 := fun b => by
    by_contra hne
    let A := evaluationMatrix mon (x ∘ b)
    let F := scaledHomogenize d 1 f
    let G : Fin N → MvPolynomial (Fin 4) ℤ := fun j => scaledHomogenize M 1 (monomial (mon j) 1)
    let z : Fin N → IntPoint 4 := fun i => Fin.cons 1 (x (b i))
    have hFhom : F.IsHomogeneous d := scaledHomogenize_homogeneous 1 f le_rfl
    have hFir : Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) F) :=
      (unscaledHomogenize_absolute_irreducible_iff f hf).mpr hir
    have hmat : (Matrix.of fun i j => eval (z i) (G j)) = A := Matrix.ext fun i j => by
      change eval (Fin.cons 1 (x (b i))) (scaledHomogenize M 1 (monomial (mon j) 1)) = _
      rw [← affineChart_eval, affineChart_scaledHomogenize_one]; simp [A, evaluationMatrix, eval_monomial]
    have hrows : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row := by
      refine Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_))
      change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
      rw [← RingHom.map_det (Int.castRingHom ℚ)]; change (A.det : ℚ) ≠ 0; exact_mod_cast hne
    have hchart : projectiveHypersurfaceChart (0 : Fin 4) F = f := by
      simp only [projectiveHypersurfaceChart, Equiv.swap_self, Equiv.coe_refl, rename_id_apply, F, affineChart_scaledHomogenize_one]
    have hprim (i : Fin N) : Finset.univ.gcd (z i) = 1 := by
      simpa only [Finset.gcd_insert, z, Fin.cons_zero, gcd_one_left] using
        (congrArg (fun U : Finset (Fin 4) => U.gcd (z i)) (insert_eq_of_mem (mem_univ (0 : Fin 4)))).symm
    have hzf (i : Fin N) : eval (z i) F = 0 := by
      rw [← affineChart_eval, affineChart_scaledHomogenize_one]; exact (hx (b i)).2.1
    obtain ⟨bad, hmem⟩ := exists_hypersurface_bad_prime_finset F hFhom hd hFir
    have hDpos : (0 : ℤ) < Int.Matrix.minorGcd A := one_pos.trans_le (Int.Matrix.one_le_minorGcd hrows)
    have hlo_det := hypersurface_log_lower_at_rank_of_local_divisors_congruence (n := 1) (s := N) (d := d)
      hN hd (bad ∪ P) P subset_union_right hP (fun _ => hypersurfaceMultiplicityExponent 2 1 N) hDpos
      (fun p hp hcut => by
        have : Fact p.Prime := ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
        obtain ⟨hf0, hir'⟩ := hypersurface_good_reduction F p fun hb =>
          (mem_sdiff.mp hp).2 (mem_union_left P ((hmem p).mpr ⟨by exact_mod_cast hcut, hb⟩))
        rw [← hmat]
        exact projective_hypersurface_minorGcd_dvd F hFhom hd hf0 hir' hcut G
          (fun j => scaledHomogenize_homogeneous 1 _ ((totalDegree_monomial_le _ _).trans (hdegmon j))) z hprim hzf)
      (fun p hp => by
        let : Fact p.Prime := ⟨hP p hp⟩
        obtain ⟨μ, hμ, _, hpow, hcomp⟩ := exists_hypersurface_reduction_multiplicity
          (projectiveHypersurfaceChart 0 F) (a p)
          (fun h => by obtain ⟨j, hj⟩ := hsmooth p hp; exact hj (by simp [hchart ▸ h]))
          (hchart.symm ▸ ha p hp)
        obtain rfl : μ = 1 := origin_order_eq_one_of_smooth _ _ hμ
          (originShift_map (Int.castRingHom (ZMod p)) (a p) (projectiveHypersurfaceChart 0 F) ▸ hpow)
          (hchart.symm ▸ hsmooth p hp)
        rw [← hmat]
        exact Finset.dvd_gcd fun c _ => projective_hypersurface_local_det_divisibility F hFhom _
          (fun j => scaledHomogenize_homogeneous 1 _ ((totalDegree_monomial_le _ _).trans (hdegmon (c j))))
          z 0 (a p) hpow hcomp (fun _ => isCoprime_one_right)
          (fun i j => by simpa only [Equiv.swap_self, Equiv.refl_apply, z, Fin.cons_succ, Fin.cons_zero, mul_one] using
            (hx (b i)).2.2 p hp j) hzf)
    have he_mult : hypersurfaceDeterminantMain 1 N - (3 : ℝ) * N ≤ (hypersurfaceMultiplicityExponent 2 1 N : ℝ) := by
      simpa only [Nat.cast_one, div_one, hypersurfaceDeterminantMain, Nat.cast_add,
        show (1 : ℝ) + 1 + 1 = 3 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num] using
        hypersurfaceMultiplicityExponent_lower_bound (1 + 1) N (by omega) zero_lt_one
    rw [← mul_sum] at hlo_det
    have hFdeg : F.totalDegree = d := hFhom.totalDegree (scaledHomogenize_ne_zero _ one_ne_zero hf)
    have hcharge_bound : (∑ p ∈ bad ∪ P, Real.log p / p) ≤ qCharge := by
      let e0 : Fin 4 ≃ Option (Fin 3) := finSuccEquiv' 0
      have hgd : (rename e0 F).totalDegree = d := (totalDegree_renameEquiv e0 F).trans hFdeg
      have hgir : Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) (rename e0 F)) := by
        rw [map_rename]; exact (MulEquiv.irreducible_iff (f := renameEquiv (AlgebraicClosure ℚ) e0)).mpr hFir
      have hFcoeff : CoefficientHeightLE F H := fun e => (coefficient_abs_le_integerCoefficientHeight F e).trans
        (by rw [show F = scaledHomogenize d 1 f from rfl, integerCoefficientHeight_scaledHomogenize_one]
            exact integerCoefficientHeight_le f (by linarith) hcoeff)
      obtain ⟨D, hD, hDht, hdiv⟩ := exists_hypersurface_bad_prime_height_witness (rename e0 F) hgir
        (hgd ▸ hd) H hH (polynomial_coefficient_bound_renameEquiv e0 F H hFcoeff)
      simp only [hgd, Fintype.card_option, Fintype.card_fin] at hDht
      let q : ℤ := ∏ p ∈ P, (p : ℤ)
      have hq : 0 < q := prod_pos fun p hp => by exact_mod_cast (hP p hp).pos
      have hlogq : Real.log (q : ℝ) = Q := by
        dsimp only [q, Q]; rw [Int.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne_zero]
        simp only [Int.cast_natCast]
      have hprime (p : ℕ) (hp : p ∈ bad ∪ P) : p.Prime :=
        (mem_union.mp hp).elim (fun hb => ((hmem p).mp hb).2.choose) (hP p)
      have hdvd (p : ℕ) (hp : p ∈ bad ∪ P) : (p : ℤ) ∣ D * q := by
        rcases mem_union.mp hp with hb | hp
        · refine dvd_mul_of_dvd_left (hdiv p ?_ ((hypersurfaceBadReduction_renameEquiv e0 F p).mpr ((hmem p).mp hb).2)) q
          have hcut : 27 * d ^ 4 < p := ((hmem p).mp hb).1
          have := Nat.le_mul_self d; have := Nat.le_mul_self (d * d); rw [hgd]; nlinarith
        · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p : ℕ => (p : ℤ)) hp) D
      refine bad_prime_charge_of_height (bad ∪ P) (mul_pos hD hq) hprime hdvd
        (L := 1) (H := 1 + 27 * (d : ℝ) ^ 4 * (hypersurfaceHeightConstant 4 * (1 + Real.log H / (d : ℝ) ^ 2)) + Q)
        le_rfl ?_ (fun p hp => by exact_mod_cast (hprime p hp).one_lt) ?_
      · have := (hypersurfaceHeightConstant_one_le 4).trans' zero_le_one
        have : 0 ≤ 27 * (d : ℝ) ^ 4 * (hypersurfaceHeightConstant 4 * (1 + Real.log H / (d : ℝ) ^ 2)) := by positivity
        linarith
      · rw [Int.cast_mul, Real.log_mul (by exact_mod_cast hD.ne') (by exact_mod_cast hq.ne'), hlogq, one_mul]; linarith
    have hmg_le : Real.log (Int.Matrix.minorGcd A : ℝ) ≤ Real.log |(A.det : ℝ)| :=
      Real.log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast Int.le_of_dvd (abs_pos.mpr hne) (minorGcd_dvd_abs_det A))
    have hdet_upper : Real.log |(A.det : ℝ)| ≤
        Real.log (N.factorial : ℝ) + (∑ j, ((Finsupp.degree (mon j) : ℕ) : ℝ)) * Real.log B := by
      let AR := A.map (Int.castRingHom ℝ)
      let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
      have hdet_le : |(A.det : ℝ)| ≤ (N.factorial : ℝ) * B ^ (∑ j, Finsupp.degree (mon j)) := by
        rw [show (A.det : ℝ) = AR.det from (Int.castRingHom ℝ).map_det _, ← prod_pow_eq_pow_sum]
        calc |AR.det| ≤ ∑ σ : Equiv.Perm (Fin N), abv (Equiv.Perm.sign σ • ∏ j, AR (σ j) j) := by
              rw [Matrix.det_apply]; exact abv.sum_le _ _
          _ = ∑ σ : Equiv.Perm (Fin N), ∏ j, |AR (σ j) j| :=
              sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]; rfl
          _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∏ j, B ^ Finsupp.degree (mon j) :=
              sum_le_sum fun σ _ => prod_le_prod₀ (fun _ _ => abs_nonneg _)
                fun j _ => abs_monomial_value_le (mon j) (x (b (σ j))) hB (hx (b (σ j))).1 le_rfl
          _ = _ := by simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hl := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hne)) hdet_le
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos N).ne') (pow_pos (by linarith only [hB]) _).ne', Real.log_pow] at hl
      simpa only [Nat.cast_sum] using hl
    have hrank_mono : hypersurfaceRankLowerBound 1 N d qCharge ≤
        hypersurfaceRankLowerBound 1 N d (∑ p ∈ bad ∪ P, Real.log p / p) := by
      unfold hypersurfaceRankLowerBound
      refine mul_le_mul_of_nonneg_left (by linarith only [hcharge_bound]) (by positivity)
    have hmult_mono := mul_le_mul_of_nonneg_right he_mult hQ
    linarith only [hgap, hlo_det, hmg_le, hdet_upper, hrank_mono, hmult_mono]
  obtain ⟨g, hg0, hgnd, hgdeg, hgz⟩ := exists_surface_standard_auxiliary_of_zero_det fQ mon
    (Subtype.val_injective.comp emon.injective)
    (fun j => ((mem_standardMonomialPrefix _ _ _ _).mp (emon j).property).1) hdegmon x hdet
  refine ⟨g, hg0, hgnd, (by exact_mod_cast hgdeg : (g.totalDegree : ℝ) ≤ M).trans hMu, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := ex.surjective ⟨y, hy⟩
  simpa only [x, hi] using hgz i

end
end CCDN
