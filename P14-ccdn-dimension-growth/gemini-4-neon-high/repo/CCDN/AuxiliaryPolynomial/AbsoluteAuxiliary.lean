/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveTranslation
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates
public import CCDN.AuxiliaryPolynomial.HypersurfaceLargeHeightDegree
public import CCDN.AuxiliaryPolynomial.HypersurfaceNormalizedComparison
public import CCDN.AuxiliaryPolynomial.HypersurfaceRankArchimedean
public import CCDN.AuxiliaryPolynomial.HypersurfaceRankLogarithm
public import CCDN.AuxiliaryPolynomial.Nonmultiple
public import CCDN.Determinant.HypersurfaceDeterminantRank
import CCDN.AuxiliaryPolynomial.HypersurfaceHeightComparison
import CCDN.AuxiliaryPolynomial.HypersurfaceKernelRatio
import CCDN.AuxiliaryPolynomial.HypersurfacePositionHeight
import CCDN.AuxiliaryPolynomial.HypersurfaceRankRoots
import CCDN.AuxiliaryPolynomial.PolynomialMapAuxiliary
import CCDN.AuxiliaryPolynomial.RatioEstimates
import CCDN.Determinant.HomogeneousDeterminantComparison
import CCDN.ForMathlib.Log

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def hypersurfaceBadPrimeNormalizedError (n : ℕ) : ℝ :=
  hypersurfaceDeterminantError n +
    (n + 2 : ℝ) * hypersurfaceArchimedeanError (n + 1) /
      ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ))

def hypersurfaceSmallHeightError (r : ℕ) (E : ℝ) : ℝ :=
  (E + hypersurfaceRankLogError r + 4 * (r + 1 : ℝ) ^ 2) / r

def hypersurfaceAbsoluteAuxiliaryConstant (n : ℕ) : ℝ :=
  let T : ℝ := (5 * (n + 2 : ℝ) + 5) * (n + 2 : ℝ)
  (4 + 8 * (n + 2 : ℝ) +
    Real.exp (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) T) +
    Real.exp (T / (n + 1 : ℝ)) *
      Real.exp (hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n))) *
    (Real.exp ((n + 2 : ℝ) ^ 2 / (n + 1 : ℝ)) + (n + 3 : ℝ))

lemma hypersurfaceAbsoluteAuxiliaryConstant_one_le (n : ℕ) :
    1 ≤ hypersurfaceAbsoluteAuxiliaryConstant n := by
  unfold hypersurfaceAbsoluteAuxiliaryConstant
  have := Real.exp_pos (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) ((5 * (n + 2 : ℝ) + 5) * (n + 2 : ℝ)))
  have := Real.exp_pos (((5 * (n + 2 : ℝ) + 5) * (n + 2 : ℝ)) / (n + 1 : ℝ))
  have := Real.exp_pos (hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n))
  have := Real.exp_pos ((n + 2 : ℝ) ^ 2 / (n + 1 : ℝ))
  have := Nat.cast_nonneg (α := ℝ) n
  exact one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)

lemma hypersurfaceAbsoluteAuxiliaryConstant_pos (n : ℕ) :
    0 < hypersurfaceAbsoluteAuxiliaryConstant n :=
  zero_lt_one.trans_le (hypersurfaceAbsoluteAuxiliaryConstant_one_le n)

def hypersurfaceAuxiliaryDegreeBound (n d : ℕ) (B b H : ℝ) : ℝ :=
  hypersurfaceAbsoluteAuxiliaryConstant n * auxDegreeBound n d B b H

theorem hypersurface_absolute_auxiliary_degree
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n d t : ℕ}
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (Int.castRingHom K) f))
    (z : Fin t → IntPoint (n + 3)) (hprim : ∀ i, Finset.univ.gcd (z i) = 1)
    (hz : ∀ i, eval (z i) f = 0) {B : ℝ} (hB : 1 ≤ B) (hbox : ∀ i, InBox (z i) B) :
    ∃ (bad : Finset ℕ) (M : ℕ),
      (∀ p, p ∈ bad ↔ stepanovThreshold d < p ∧ HypersurfaceBadReduction f p) ∧
      (M : ℝ) ≤ hypersurfaceAuxiliaryDegreeBound n d B (primeSetFactor bad)
        (integerCoefficientHeight f) ∧
      ∃ g : MvPolynomial (Fin (n + 3)) ℤ, g ≠ 0 ∧ g.IsHomogeneous M ∧
        (∀ i, eval (z i) g = 0) ∧ ¬ f ∣ g := by
  classical
  have hf0 := ne_zero_of_irreducible_map hir
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnN : n + 1 + 1 = n + 2 := by omega
  have hnR : (n : ℝ) + 1 + 1 = n + 2 := by ring
  obtain ⟨bad, hbad⟩ := exists_hypersurface_bad_prime_finset f hf hd hir
  obtain ⟨a, H, ha, hH, hcf, hcg, hpos⟩ :=
    exists_hypersurface_coefficient_position (r := n + 1) (by omega) hd f hf hf0
  let model := homogeneousTranslation ℤ a f
  have hmhom : model.IsHomogeneous d := homogeneousTranslation_homogeneous a hf
  have hm0 : model ≠ 0 := (homogeneousTranslation ℤ a).injective.ne (by simpa using hf0)
  have hmir : Irreducible (map (Int.castRingHom K) model) := by
    dsimp only [model]; rw [homogeneousTranslation_map]
    exact (MulEquiv.irreducible_iff (f := homogeneousTranslation K (Int.castRingHom K ∘ a))).mpr hir
  let w : Fin t → IntPoint (n + 3) := fun i => homogeneousPointTranslation (-a) (z i)
  let R := ((d : ℝ) + 1) * B
  have hB0 : 0 < B := by linarith only [hB]
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hB
  have hR0 : 0 < R := by linarith only [hR]
  have hwz (i : Fin t) : eval (w i) model = 0 := by
    rw [homogeneousTranslation_eval]
    have he := homogeneousPointTranslation_inverse (-a) (z i); simp only [neg_neg] at he
    exact (congrArg (fun p => eval p f) he).trans (hz i)
  have hwbox (i : Fin t) (j : Fin (n + 3)) : |(w i j : ℝ)| ≤ R :=
    homogeneousPointTranslation_box hB a ha (z i) (hbox i) j
  have hwprim (i : Fin t) : Finset.univ.gcd (w i) = 1 :=
    (homogeneousPointTranslation_gcd (-a) (z i)).trans (hprim i)
  have hbad_model (p : ℕ) : p ∈ bad ↔ stepanovThreshold d < p ∧ HypersurfaceBadReduction model p := by
    rw [hbad]; refine and_congr_right fun _ => ?_
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [homogeneous_hypersurfaceBadReduction_iff _ hmhom hm0, homogeneous_hypersurfaceBadReduction_iff _ hf hf0,
        homogeneousTranslation_map]
      exact not_congr (MulEquiv.irreducible_iff (f := homogeneousTranslation _ (Int.castRingHom _ ∘ a))).symm
    · constructor <;> intro h <;> exact (hp h.1).elim
  let T : ℝ := (5 * (n + 2 : ℝ) + 5) * (n + 2 : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpos' : Real.log H ≤ Real.log |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)| + T * d * degreeRoot n d := by
    simpa only [T, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hnR] using hpos
  let L : ℝ := |((MonomialOrder.lex.leadingCoeff model : ℤ) : ℝ)|
  have hL1 : 1 ≤ L := by dsimp only [L]; exact_mod_cast Int.one_le_abs (MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hm0)
  have hL0 : 0 < L := by linarith only [hL1]
  let D : ℝ := (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))
  let Cpos : ℝ := 4 + 8 * (n + 2 : ℝ) +
    Real.exp (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) T) +
    Real.exp (T / (n + 1 : ℝ)) *
      Real.exp (hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n))
  have hpos_M : ∃ M : ℕ, (M : ℝ) ≤ Cpos * auxDegreeBound n d R (primeSetFactor bad) H ∧
      ∃ g, IsPointAuxiliary model g M w := by
    let Q := auxMainTerm n d R (primeSetFactor bad) H
    let l := (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log R
    let Cs := Real.exp (T / (n + 1 : ℝ)) *
      Real.exp (hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n))
    have hQ : 0 ≤ Q := by dsimp [Q, auxMainTerm, primeSetFactor]; positivity
    have hl : 0 ≤ l := mul_nonneg (Real.rpow_nonneg hd0.le _) (Real.log_nonneg hR)
    have hD : 0 ≤ D := Real.rpow_nonneg hd0.le _
    have hlgpos := Real.exp_pos (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) T)
    have hCspos : 0 < Cs := by dsimp [Cs]; positivity
    by_cases hsmall : Real.log H ≤ 2 * d * (n + 2 : ℝ) * Real.log R
    · let thresh : ℝ := Real.exp (hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n)) *
        D * primeSetFactor bad * R ^ (boxExponent n d) / L ^ (heightExponent n d)
      obtain ⟨M, hM, hscale, hthreshold, hbound⟩ := auxiliary_integer_degree_selection (2 * d) hl
        (show 0 ≤ thresh by dsimp [thresh, D, primeSetFactor]; positivity)
      have hex : ∃ g, IsPointAuxiliary model g M w := by_contra fun hnone => by
        have hdM : d ≤ M := by omega
        obtain ⟨s, sel, _, _, hr, hi, hupper⟩ :=
          homogeneous_no_auxiliary_box_comparison MonomialOrder.lex model hmhom hm0 hdM w hwz hR hwbox
            (dvd_of_not_exists_isPointAuxiliary hnone)
        have hs := hypersurface_homogeneous_rank_pos hd hdM hr
        let Fm := fun j => (monomial (homogeneousMonomials (n + 2) M j) 1 : MvPolynomial (Fin (n + 3)) ℤ)
        have hme : (Matrix.of fun i j => eval (w (sel i)) (Fm j)) =
            evaluationMatrix (homogeneousMonomials (n + 2) M) (w ∘ sel) := by
          ext i j; simp [Fm, evaluationMatrix, eval_monomial]
        have hdet := hypersurface_determinant_log_lower_at_rank hs model hmhom hd Fm
          (fun j => isHomogeneous_monomial _ (homogeneousMonomials_degree (n + 2) M j)) (w ∘ sel)
          (fun i => hwprim (sel i)) (fun i => hwz (sel i)) (hme.symm ▸ hi) bad
          (fun p _ hp hcut => hasGoodReduction_of_not_mem hbad_model p (Finset.mem_sdiff.mp hp).2 hcut)
        have hnorm := hypersurface_rank_comparison_normalized (r := n + 1) (by omega) hd hdM hr
          _ L (primeSetFactor bad) (hypersurfaceDeterminantError n)
          (by simpa only [hypersurfaceRankLowerBound, hnN, Nat.cast_add, Nat.cast_one, hnR, Real.log_exp] using
            (hme ▸ hdet).trans hupper)
        have hsc : (d : ℝ) * Real.log R ≤ (d : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) * M := by
          have hX : (0 : ℝ) < (d : ℝ) ^ (1 / (n + 1 : ℝ)) := by positivity
          dsimp only [l] at hscale
          rw [Real.rpow_sub hd0, Real.rpow_one] at hscale
          have hh := mul_le_mul_of_nonneg_right hscale hX.le
          rw [show (d : ℝ) / (d : ℝ) ^ (1 / (n + 1 : ℝ)) * Real.log R * (d : ℝ) ^ (1 / (n + 1 : ℝ)) =
            d * Real.log R by field_simp] at hh
          simpa only [Nat.cast_add, Nat.cast_one] using (show (d : ℝ) * Real.log R ≤ (d : ℝ) ^ (1 / (n + 1 : ℝ)) * M by linarith only [hh])
        have hheight : Real.log L ≤ 2 * d * (((n + 1 : ℕ) : ℝ) + 1) * Real.log R := by
          simpa only [Nat.cast_add, Nat.cast_one, hnR] using (Real.log_le_log hL0 (hcg (MonomialOrder.lex.degree model))).trans hsmall
        obtain ⟨hlr, hur⟩ := hypersurface_rank_root_bounds (r := n + 1) (by omega) hdM hr
        have hXpos : (0 : ℝ) < (d : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) := by positivity
        have hh := auxiliary_small_height_bracket_bound (r := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
          (by exact_mod_cast hd) (by exact_mod_cast hM) hXpos
          (div_le_div_of_nonneg_right (by linarith only [hlr, hXpos]) (by positivity))
          (div_le_div_of_nonneg_right hur (by positivity))
          (by positivity) (hypersurface_kernel_ratio_bounds hd hdM hr).1
          (Real.log_nonneg hR) (Real.log_nonneg hL1) hheight hsc
          (by simpa only [hypersurfaceBadPrimeNormalizedError, hnN, Nat.cast_add, Nat.cast_one, hnR] using hnorm)
        have hlogerr := (abs_le.mp (hypersurface_rank_log_error (r := n + 1) (by omega) hd hM hr)).1
        have hr0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hraw : (((n + 1 : ℕ) : ℝ)) * Real.log M ≤
            (((n + 1 : ℕ) : ℝ) + 1) / (d : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) * Real.log R -
            Real.log L / ((d : ℝ) * (d : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) + 4 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 +
            hypersurfaceBadPrimeNormalizedError n + hypersurfaceRankLogError (n + 1) +
            (4 * ((n + 1 : ℕ) : ℝ) - 1) * Real.log d + ((n + 1 : ℕ) : ℝ) * Real.log (primeSetFactor bad) := by
          simp only [hypersurfaceBadPrimeNormalizedError, Nat.cast_add, Nat.cast_one] at hh hlogerr ⊢
          linarith only [hh, hlogerr]
        have hdiv := div_le_div_of_nonneg_right hraw hr0.le
        rw [mul_div_cancel_left₀ (Real.log M) hr0.ne'] at hdiv
        have hlogM : Real.log M ≤ hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n) +
            (4 - 1 / (n + 1 : ℝ)) * Real.log d + Real.log (primeSetFactor bad) +
            boxExponent n d * Real.log R - heightExponent n d * Real.log L := by
          convert hdiv using 1; unfold hypersurfaceSmallHeightError boxExponent heightExponent
          push_cast; field_simp; ring
        have hMb : (M : ℝ) ≤ thresh := Real.natCast_le_of_log_le_log (lt_of_lt_of_le hd hdM)
          (by dsimp [thresh, D, primeSetFactor]; positivity) <| by
          dsimp only [thresh, D]
          rw [Real.log_div (by dsimp [primeSetFactor]; positivity) (by positivity),
            Real.log_mul (by dsimp [primeSetFactor]; positivity) (by positivity),
            Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (Real.exp_pos _).ne' (by positivity),
            Real.log_exp, Real.log_rpow hd0, Real.log_rpow hR0, Real.log_rpow hL0]
          exact hlogM
        exact not_lt_of_ge hMb hthreshold
      have hinv : 1 / L ^ (heightExponent n d) ≤ Real.exp (T / (n + 1 : ℝ)) / H ^ (heightExponent n d) := by
        refine (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_
        rw [Real.log_div one_ne_zero (by positivity), Real.log_div (Real.exp_pos _).ne' (by positivity),
          Real.log_one, Real.log_exp, Real.log_rpow hL0, Real.log_rpow (by linarith only [hH])]
        have he : heightExponent n d * (T * d * degreeRoot n d) = T / (n + 1 : ℝ) := by
          unfold heightExponent degreeRoot; field_simp
        nlinarith only [mul_le_mul_of_nonneg_left hpos' (by unfold heightExponent; positivity : 0 ≤ heightExponent n d), he]
      have hp : thresh ≤ Cs * Q := by
        have hm := mul_le_mul_of_nonneg_left hinv
          (show 0 ≤ Real.exp (hypersurfaceSmallHeightError (n + 1) (hypersurfaceBadPrimeNormalizedError n)) *
            D * primeSetFactor bad * R ^ (boxExponent n d) by dsimp [D, primeSetFactor]; positivity)
        convert hm using 1 <;> [dsimp only [thresh]; dsimp only [Cs, Q, auxMainTerm]] <;> ring
      have hCs : Cs ≤ Cpos := by dsimp [Cs, Cpos]; linarith only [hlgpos, Nat.cast_nonneg (α := ℝ) n]
      have hC4 : 4 ≤ Cpos := by dsimp [Cpos]; linarith only [hlgpos, hCspos, Nat.cast_nonneg (α := ℝ) n]
      have hdD : (d : ℝ) ≤ D := le_rpow_four_sub_inv hd
      refine ⟨M, ?_, hex⟩
      change (M : ℝ) ≤ Cpos * (Q + l + D)
      push_cast at hbound
      nlinarith only [hbound, hp, hd1, hdD, mul_le_mul_of_nonneg_right hCs hQ,
        mul_le_mul_of_nonneg_right (show 1 ≤ Cpos by linarith only [hC4]) hl, mul_le_mul_of_nonneg_right hC4 hD]
    · let Rlg := Real.exp (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) T) * D
      obtain ⟨M, hMlarge, _, hthreshold, hbound⟩ := auxiliary_integer_degree_selection (8 * d * (n + 2))
        (le_refl (0 : ℝ)) (show 0 ≤ Rlg by dsimp only [Rlg]; positivity)
      have hex : ∃ g, IsPointAuxiliary model g M w := by_contra fun hnone => by
        have hdM : d ≤ M := by nlinarith
        obtain ⟨s, _, hr, hc⟩ := hypersurface_no_auxiliary_normalized_comparison MonomialOrder.lex model hmhom hd hdM
          hmir H hH hcg ⟨⟨hR, hwz, hwbox⟩, hwprim⟩ (dvd_of_not_exists_isPointAuxiliary hnone)
        have hlog := hypersurface_large_height_log_degree_bound (r := n + 1) (by omega) hd hMlarge hr
          R L H (hypersurfaceNormalizedError n) T hR hL1 hH hT
          (by simpa only [Nat.cast_add, Nat.cast_one, hnR] using le_of_not_ge hsmall)
          (by simpa only [Nat.cast_add, Nat.cast_one] using hpos')
          (by simpa only [Nat.cast_add, Nat.cast_one, hnR] using hc)
        exact not_lt_of_ge (by simpa only [Rlg, D, Nat.cast_add, Nat.cast_one] using
          hypersurface_large_degree_bound_of_log_bound hd (lt_of_lt_of_le hd hdM) hlog) hthreshold
      have hdPow : (d : ℝ) ≤ D := le_rpow_four_sub_inv hd
      have hCl : 8 * (n + 2 : ℝ) + Real.exp (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) T) + 2 ≤ Cpos := by
        dsimp [Cpos]; linarith only [hCspos]
      have hMle : (M : ℝ) ≤ (8 * (n + 2 : ℝ) + Real.exp (hypersurfaceLargeHeightError (n + 1) (hypersurfaceNormalizedError n) T) + 2) * D := by
        dsimp only [Rlg] at hbound; push_cast at hbound
        nlinarith only [hbound, hd1, hdPow, mul_le_mul_of_nonneg_left hdPow (show 0 ≤ 8 * (n + 2 : ℝ) by positivity)]
      refine ⟨M, hMle.trans ?_, hex⟩
      change _ ≤ Cpos * (Q + l + D)
      nlinarith only [mul_le_mul_of_nonneg_right hCl hD, mul_nonneg (show 0 ≤ Cpos by dsimp [Cpos]; positivity) (add_nonneg hQ hl)]
  obtain ⟨M, hbound, g, hg0, hgh, hgz, hgnd⟩ := hpos_M
  let α := boxExponent n d
  let q := heightExponent n d
  let b := primeSetFactor bad
  let h := (integerCoefficientHeight f : ℝ)
  let E := Real.exp ((n + 2 : ℝ) ^ 2 / (n + 1 : ℝ))
  have hh0 : 0 < h := by dsimp [h]; exact_mod_cast integerCoefficientHeight_pos f hf0
  have hhH : h ≤ H := integerCoefficientHeight_le f (by linarith only [hH]) hcf
  have hlogd : Real.log ((d : ℝ) + 1) ≤ (n + 2 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, hnR] using log_nat_add_one_le_root (r := n + 1) (by omega) hd
  have hfac : ((d : ℝ) + 1) ^ α ≤ E := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hlogd (by dsimp [α, boxExponent]; positivity : 0 ≤ α)
    convert this using 1; dsimp [α, boxExponent]; field_simp
  have hRpow : R ^ α ≤ E * B ^ α := by
    rw [show R = ((d : ℝ) + 1) * B from rfl, Real.mul_rpow (by positivity) (by linarith only [hB])]
    exact mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (by linarith only [hB]) _)
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hQ' : D * b * R ^ α / H ^ q ≤ E * (D * b * B ^ α / h ^ q) :=
    (div_le_div_of_nonneg_left (by dsimp [D]; positivity) (by positivity)
      (Real.rpow_le_rpow hh0.le hhH (by dsimp [q, heightExponent]; positivity))).trans <|
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow (by dsimp [D]; positivity)) (by positivity)).trans_eq (by ring)
  have hlc : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log ((d : ℝ) + 1) ≤ (n + 2 : ℝ) * D := by
    have h1 := mul_le_mul_of_nonneg_left hlogd (Real.rpow_nonneg hd0.le (1 - 1 / (n + 1 : ℝ)))
    have h2 : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * ((n + 2 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ))) = (n + 2 : ℝ) * d := by
      rw [mul_left_comm, ← Real.rpow_add hd0, sub_add_cancel, Real.rpow_one]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (le_rpow_four_sub_inv hd) (by positivity))
  have hl' : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log R ≤
      (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (n + 2 : ℝ) * D := by
    dsimp only [R]; rw [Real.log_mul (by positivity) (by linarith only [hB]), mul_add]; linarith only [hlc]
  have htr : auxDegreeBound n d R b H ≤ (E + (n + 3 : ℝ)) * auxDegreeBound n d B b h := by
    unfold auxDegreeBound auxMainTerm
    have hlogB := Real.log_nonneg hB
    have h1 : 0 ≤ (n + 3 : ℝ) * (D * b * B ^ α / h ^ q) := by dsimp [D]; positivity
    have h2 : 0 ≤ (E + (n + 2 : ℝ)) * ((d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B) := by dsimp [E]; positivity
    have h3 : 0 ≤ E * D := by dsimp [E, D]; positivity
    dsimp only [D, α, q] at hQ' hl' h1 h2 h3
    linarith only [hQ', hl', h1, h2, h3]
  have hCpos : 0 ≤ Cpos := by dsimp [Cpos]; positivity
  refine ⟨bad, M, hbad, hbound.trans ((mul_le_mul_of_nonneg_left htr hCpos).trans_eq <| by
    unfold hypersurfaceAuxiliaryDegreeBound hypersurfaceAbsoluteAuxiliaryConstant; dsimp only [Cpos, T, E]; ring),
    homogeneousTranslation ℤ (-a) g,
    (homogeneousTranslation ℤ (-a)).injective.ne (by simpa using hg0),
    homogeneousTranslation_homogeneous (-a) hgh,
    fun i => by rw [homogeneousTranslation_eval]; exact hgz i,
    fun hdvd => hgnd (by
      have hh := map_dvd (homogeneousTranslation ℤ a).toRingHom hdvd
      rwa [show (homogeneousTranslation ℤ a).toRingHom (homogeneousTranslation ℤ (-a) g) = g from
        (homogeneousTranslation ℤ a).apply_symm_apply g] at hh)⟩

end
end CCDN
