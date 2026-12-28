module

public import OAI.NumberTheory.DirichletL.Detector.MellinBoundary
public import OAI.NumberTheory.DirichletL.Hecke.LogarithmicInput
public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds

@[expose] public noncomputable section

namespace OAI

open Complex Set

open scoped Classical

namespace SevenEighths.PrincipalMellinGrowth

open HeckeFamily PrincipalMellinResidues ProbeMellinBoundary

section
variable (M : Ideal HeckeFamily.O)

def principalConstant  :=
  (1+HeckeLogarithmicInput.uniformConstant)* M.absNorm ^(3/5 : ℝ)*
    HeckeDeletionBounds.localBound (19/20)^(IdealMobiusDivisorSum.primeSupport M).card

theorem principalConstant_pos [NeZero M] :
    0<principalConstant M := mul_pos (mul_pos (by linarith [HeckeLogarithmicInput.uniformConstant_nonneg])
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne M))) _)) (pow_pos (HeckeDeletionBounds.localBound_pos (by norm_num)) _)

end

theorem principal_poleRemoved_growth (χ) (hχ : χ.residue=1)
    {s } (hs : 19/20 ≤s.re) :
    ‖HeckeOrigin.poleRemoved χ s‖≤principalConstant χ.modulus*‖s+1‖*(3+|s.im|)^2 := by
  obtain ⟨ψ,_,hp,hQ,hmask⟩ := exists_primitive_character χ
  have hψ : ψ.residue=1 := (HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask).mp hχ
  have hs0 : 0<s.re := by linarith
  have h0 : s≠0 := by intro hh; norm_num [hh] at hs
  have hplus : s+1≠0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp only [add_re,one_re,zero_re] at hr
    linarith
  have hg := HeckeLogarithmicInput.regular_right_growth ψ hp (by linarith : -(1/10 : ℝ)≤s.re)
  have hd := (HeckeDeletionBounds.factors_bound_pow (19/20) (by norm_num)
    χ.modulus ψ hs).1
  have hQ' : ψ.modulus.absNorm^(3/5)≤χ.modulus.absNorm^(3/5) :=
    by gcongr
  have hC := HeckeLogarithmicInput.uniformConstant_nonneg
  have hD := (HeckeDeletionBounds.localBound_pos (by norm_num : (0 : ℝ)<19/20)).le
  rw [show HeckeOrigin.poleRemoved χ s= (s+1)*HeckeLogarithmicInput.regular ψ s *HeckeFiniteDeletion.factors χ.modulus ψ s by
      rw [← show HeckeOrigin.poleRemoved ψ s=(s+1)*HeckeLogarithmicInput.regular ψ s by
          simp only [HeckeLogarithmicInput.regular,ite_eq_left hψ,HeckePrincipalStrip.sourceNormalized]
          field_simp]
      by_cases h1 : s=1
      · subst s
        rw [HeckeOrigin.poleRemoved_one,HeckeOrigin.poleRemoved_one]
        exact HeckeFiniteDeletion.regularizedL_eq_of_mask χ ψ hmask (by norm_num)
      · rw [HeckeOrigin.poleRemoved_eq χ h0 h1,HeckeOrigin.poleRemoved_eq ψ h0 h1,
          HeckeFiniteDeletion.LFunction_eq_of_mask χ ψ hmask hs0 h1]
        ring,norm_mul,norm_mul]
  calc
    _ ≤ ‖s+1‖*(HeckeLogarithmicInput.uniformConstant*ψ.modulus.absNorm^(3/5 : ℝ)*
          (3+|s.im|)^2) *
        HeckeDeletionBounds.localBound (19/20)^(IdealMobiusDivisorSum.primeSupport χ.modulus).card := by
      gcongr
    _ ≤ ‖s+1‖*((1+HeckeLogarithmicInput.uniformConstant)*χ.modulus.absNorm^(3/5 : ℝ)*
          (3+|s.im|)^2) *
        HeckeDeletionBounds.localBound (19/20)^(IdealMobiusDivisorSum.primeSupport χ.modulus).card := by
      gcongr
      linarith
    _ = _ := by unfold principalConstant; ring

section
variable (M : Ideal HeckeFamily.O)

def wAmplitude (cw)  := 9*(cw+2)*principalConstant M

section
variable [NeZero M] {cw : ℝ} (hcw : 1<cw)
include hcw

theorem wAmplitude_pos :
    0<wAmplitude M cw := by
  unfold wAmplitude
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (principalConstant_pos M)

theorem fixed_principal_w_growth {x } (hx : x∈Icc (19/20) cw) (t : ℝ) :
    ‖HeckeOrigin.poleRemoved (fixedPrincipal M) ((x:ℂ)+t*I)‖≤wAmplitude M cw*height t^3 := by
  have hb := principal_poleRemoved_growth (fixedPrincipal M) rfl
    (show (19/20 : ℝ)≤((x:ℂ)+t*I : ℂ).re by simpa using hx.1)
  have hn : ‖ x+t*I +1‖≤(cw+2)*height t := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
      mul_zero,sub_zero,add_zero,zero_add,mul_one,one_re,one_im]
    rw [abs_of_pos (by grind)]
    unfold height
    have hmul : 0≤(cw+1)*|t| := by positivity
    grind
  have hheight : (3+|t|)^2≤9*height t^2 := by
    have hp := pow_le_pow_left₀ (by positivity : 0≤3+|t|) (show 3+|t|≤3*height t by
        unfold height
        grind) 2
    linarith
  have hC := (principalConstant_pos M).le
  have ht0 := (height_pos t).le
  change ‖HeckeOrigin.poleRemoved (fixedPrincipal M) (x+t*I)‖≤
    principalConstant M*‖ x+t*I +1‖*(3+|(x+t*I).im|)^2 at hb
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hb
  calc
    _ ≤ _ := hb
    _ ≤ principalConstant M*((cw+2)*height t)*(9*height t^2) := by
      gcongr
    _ = _ := by unfold wAmplitude; ring

end

end

theorem source_w_boundary (W0 W1 : SchwartzMap ℝ ℂ) (a1 b1)
    (ha1 : 0<a1) (hW1 : Function.support W1⊆Icc a1 b1)
    (M) [NeZero M] (X Y Z) (hY : 0<Y)
    (eta) (s z) (hEta : LFunction eta s≠0) (H B) {cw AH }
    (hcw : 1<cw) (hAH : 0≤AH) (JH)
    (hHB : ContinuousOn (fun w => H w z*B w z) {w : ℂ | 19/20 ≤w.re ∧ w.re≤cw})
    (hHBbd : ∀x∈Icc (19/20) cw, ∀t, x=19/20 ∨ x=cw ∨ 1≤|t| →
      ‖H (x +t*I) z * B (x +t*I) z‖≤AH*height t^JH) :
    BoundaryControl (fun w => sourceMultiplier W0 W1 X Y Z eta s H B w z *
      LFunction (fixedPrincipal M) w) (19/20) cw := by
  apply ProbeMellinBoundary.source_w_boundary W0 W1 a1 b1 ha1 hW1 M X Y Z hY eta s z hEta H B
    (AL:=wAmplitude M cw) hcw hAH (wAmplitude_pos M hcw).le JH 3 hHB hHBbd
  intro x hx t _
  exact fixed_principal_w_growth M hcw hx t
