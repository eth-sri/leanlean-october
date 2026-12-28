module

public import OAI.NumberTheory.DirichletL.RayQuotient
public import OAI.NumberTheory.DirichletL.IdealLogDerivative
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace OAI.SevenEighths.PNT.RayAsymptotic

open ActualEisensteinCubic RayOrthogonality Filter

open scoped Classical Topology

noncomputable section

variable (M : Ideal O) [Finite (O ⧸ M)]

section
variable (F : ℂ → ℂ)

section
variable (residue : ℂ)

def principalRegularization  :=
  Function.update (fun s => (s - 1) * F s) 1 residue

omit [Finite (O ⧸ M)] in
theorem principalRegularization_eventuallyEq
    {s } (hs : s ≠ 1) :
    principalRegularization F residue =ᶠ[𝓝 s] fun z => (z - 1) * F z := by
  refine eventuallyEq_iff_exists_mem.mpr ?_
  exact ⟨_, isOpen_ne.mem_nhds hs, fun z hz => Function.update_of_ne (Set.mem_ofPred.mp hz) ..⟩

end

omit [Finite (O ⧸ M)] in

theorem principalRegularization_analyticAt_of_local (R)
    (hR : AnalyticAt ℂ R 1)
    (hFR : ∀ᶠ s in 𝓝 1, s ≠ 1 → (s - 1) * F s = R s) :
    AnalyticAt ℂ (principalRegularization F (R 1)) 1 := by
  apply hR.congr
  filter_upwards [hFR] with s hs
  by_cases hs1 : s = 1
  · subst s
    simp only [principalRegularization, Function.update_self]
  · rw [principalRegularization, Function.update_of_ne hs1]
    grind

omit [Finite (O ⧸ M)] in
theorem principalRegularization_logDeriv (residue)
    {s } (hs : s ≠ 1) (hF : AnalyticAt ℂ F s) (hF0 : F s ≠ 0) :
    -deriv (principalRegularization F residue) s / principalRegularization F residue s =
      -deriv F s / F s - 1 / (s - 1) := by
  rw [(principalRegularization_eventuallyEq F residue hs).deriv_eq, principalRegularization, Function.update_of_ne hs,
    deriv_fun_mul (by fun_prop) hF.differentiableAt, deriv_sub_const, deriv_id'', one_mul]
  field_simp
  ring

end

def regularizedFamily (F : rayCharacters M → ℂ → ℂ) (residue)
    (χ)  :=
  if χ = 1 then principalRegularization (F χ) residue else F χ

structure AnalyticFamily (F : rayCharacters M → ℂ → ℂ) (residue : ℂ) : Prop where
  eq_series : ∀ (χ : rayCharacters M) (s : ℂ), 1 < s.re →
    F χ s = IdealEuler.series (idealCharacter M χ) s
  analytic : ∀ (χ : rayCharacters M) (s : ℂ), 1 ≤ s.re →
    χ ≠ 1 ∨ s ≠ 1 → AnalyticAt ℂ (F χ) s
  nonzero : ∀ (χ : rayCharacters M) (s : ℂ), 1 ≤ s.re →
    χ ≠ 1 ∨ s ≠ 1 → F χ s ≠ 0
  pole_analytic : AnalyticAt ℂ (principalRegularization (F 1) residue) 1
  residue_ne_zero : residue ≠ 0

section
variable {F : rayCharacters M → ℂ → ℂ} {residue : ℂ} (hF : AnalyticFamily M F residue) (χ : rayCharacters M) (s : ℂ)
include hF

section
variable (hs : 1 ≤ s.re)
include hs

theorem regularizedFamily_analyticAt :
    AnalyticAt ℂ (regularizedFamily M F residue χ) s := by
  by_cases hχ : χ = 1
  · subst χ
    rw [regularizedFamily, ite_eq_left rfl]
    by_cases hs1 : s = 1
    · subst s
      exact hF.pole_analytic
    · exact ((analyticAt_id.sub analyticAt_const).mul (hF.analytic 1 s hs (Or.inr hs1))).congr
        (principalRegularization_eventuallyEq (F 1) residue hs1).symm
  · rw [regularizedFamily, ite_eq_right hχ]
    exact hF.analytic χ s hs (Or.inl hχ)

theorem regularizedFamily_ne_zero :
    regularizedFamily M F residue χ s ≠ 0 := by
  by_cases hχ : χ = 1
  · subst χ
    rw [regularizedFamily, ite_eq_left rfl]
    by_cases hs1 : s = 1
    · subst s
      simpa only [principalRegularization, Function.update_self] using hF.residue_ne_zero
    · rw [principalRegularization, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (hF.nonzero 1 s hs (Or.inr hs1))
  · rw [regularizedFamily, ite_eq_right hχ]
    exact hF.nonzero χ s hs (Or.inl hχ)

end

theorem regularizedFamily_logDeriv (hs : 1 < s.re) :
    -deriv (regularizedFamily M F residue χ) s / regularizedFamily M F residue χ s =
      -deriv (F χ) s / F χ s - if χ = 1 then 1 / (s - 1) else 0 := by
  by_cases hχ : χ = 1
  · rw [regularizedFamily, ite_eq_left hχ, ite_eq_left hχ]
    have hs1 : s ≠ 1 := by intro heq; simp only [heq, Complex.one_re] at hs; linarith
    exact principalRegularization_logDeriv _ _ hs1
      (hF.analytic χ s hs.le (Or.inr hs1)) (hF.nonzero χ s hs.le (Or.inr hs1))
  · simp only [regularizedFamily, hχ, ite_false, sub_zero]

end

section

variable (H : Subgroup (O ⧸ M)ˣ) (hH : globalUnits M ≤ H)

def quotientClassCoeff (n)  := IdealMangoldt.classCoeff (RayQuotient.identityClass M H) n

theorem quotient_sum_coeff (n) :
    ∑ χ : RayQuotient.Characters M H,
      IdealLogDerivative.coeff (RayQuotient.idealCharacter M H hH χ) n =
      RayQuotient.classNumber M H * quotientClassCoeff M H n := by
  unfold IdealLogDerivative.coeff ShortDraftHeckeBridge.normFiberCoeff
  rw [Finset.sum_comm]
  unfold quotientClassCoeff IdealMangoldt.classCoeff IdealMangoldt.coeff IdealMangoldt.normFiber
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [← Finset.mul_sum, RayQuotient.sum_idealCharacters]
  by_cases hI : I ∈ RayQuotient.identityClass M H
  · grind
  · simp only [hI, ite_false, zero_mul, Complex.ofReal_zero, mul_zero]

theorem quotient_average_coeff (n) :
    quotientClassCoeff M H n =
      (∑ χ : RayQuotient.Characters M H,
        IdealLogDerivative.coeff (RayQuotient.idealCharacter M H hH χ) n) /
          RayQuotient.classNumber M H := by
  rw [quotient_sum_coeff]
  have hc : (RayQuotient.classNumber M H : ℂ) ≠ 0 := by
    exact_mod_cast (RayQuotient.classNumber_pos M H).ne'
  grind

def quotientRemainder (F) (residue s)  :=
  (∑ χ : RayQuotient.Characters M H,
    -deriv (regularizedFamily M F residue (RayQuotient.toFullRay M H hH χ)) s /
      regularizedFamily M F residue (RayQuotient.toFullRay M H hH χ) s) /
        RayQuotient.classNumber M H

include hH in

theorem quotientClassCoeff_ratio_tendsto {F } {residue }
    (hF : AnalyticFamily M F residue) :
    Tendsto (fun N => cumsum (quotientClassCoeff M H) N / N)
      atTop (𝓝 ((RayQuotient.classNumber M H)⁻¹)) := by
  apply WienerIkeharaTheorem'
    (IdealMangoldt.classCoeff_nonneg (RayQuotient.identityClass M H))
    (fun σ hσ => OAI.SevenEighths.IdealMangoldt.coeff_summable_nterm _ (fun _ => by positivity)
        (fun _ => by grind) hσ)
    (IdealMangoldt.classCoeff_chebyshev (RayQuotient.identityClass M H))
    (by
        intro s hs
        apply ContinuousAt.continuousWithinAt
        apply ContinuousAt.div_const
        apply tendsto_finsetSum
        intro χ _
        have h := regularizedFamily_analyticAt M hF (RayQuotient.toFullRay M H hH χ) s hs
        exact h.deriv.continuousAt.neg.div h.continuousAt
          (regularizedFamily_ne_zero M hF _ s hs))
  simpa only [quotientClassCoeff, Complex.ofReal_inv, Complex.ofReal_natCast]
    using by
        intro s hs
        change quotientRemainder M H hH F residue s =
          LSeries (fun n => (quotientClassCoeff M H n)) s -
            (RayQuotient.classNumber M H : ℂ)⁻¹ / (s - 1)
        rw [quotientRemainder, show LSeries (fun n => (quotientClassCoeff M H n : ℂ)) s = (∑ χ : RayQuotient.Characters M H, LSeries (IdealLogDerivative.coeff (RayQuotient.idealCharacter M H hH χ)) s) / (RayQuotient.classNumber M H : ℂ) by
            rw [show (fun n => (quotientClassCoeff M H n : ℂ)) = (RayQuotient.classNumber M H : ℂ)⁻¹ • ∑ χ : RayQuotient.Characters M H, IdealLogDerivative.coeff (RayQuotient.idealCharacter M H hH χ) by
                funext n
                rw [quotient_average_coeff M H hH]
                simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_mul_inv, mul_comm], LSeries_smul, LSeries_sum]
            · ring
            · intro χ _
              apply Summable.of_norm
              have h := (IdealMangoldt.coeff_LSeriesSummable (fun _ => 1)
                (fun _ => zero_le_one) (fun _ => le_refl _) hs).norm
              apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
              intro n
              apply LSeries.norm_term_le
              simpa only [Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (IdealMangoldt.coeff_nonneg (fun _ => 1) (fun _ => zero_le_one) n)]
                using by
                    apply (norm_sum_le _ _).trans
                    apply Finset.sum_le_sum
                    intro I hI
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg (IdealMangoldt.value_nonneg I), one_mul]
                    exact mul_le_of_le_one_right (IdealMangoldt.value_nonneg I) ((fun I => IdealCharacter.norm_ofResidue_le_one M χ _ I) I)]
        simp_rw [regularizedFamily_logDeriv M hF _ s hs, RayQuotient.toFullRay_eq_one]
        rw [Finset.sum_sub_distrib, show (∑ χ : RayQuotient.Characters M H, if χ = 1 then 1 / (s - 1) else 0) = 1 / (s - 1) by simp]
        have hlog (χ : RayQuotient.Characters M H) :
            -deriv (F (RayQuotient.toFullRay M H hH χ)) s / F (RayQuotient.toFullRay M H hH χ) s =
              LSeries (IdealLogDerivative.coeff (RayQuotient.idealCharacter M H hH χ)) s := by
          rw [RayQuotient.idealCharacter_eq_fullRay]
          exact (IdealLogDerivative.coeff_LSeries_eq_neg_logDeriv_of_eq _
            (fun I => IdealCharacter.norm_ofResidue_le_one M ((OAI.SevenEighths.RayQuotient.toFullRay M H hH) χ) _ I) (F _) (hF.eq_series _) s hs).symm
        grind
