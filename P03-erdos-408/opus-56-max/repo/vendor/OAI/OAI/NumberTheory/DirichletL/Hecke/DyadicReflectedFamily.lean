module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicReflection
public import OAI.NumberTheory.DirichletL.Hecke.Conjugation
public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds

public section

namespace OAI

open Complex Set

open scoped Classical ComplexConjugate

namespace SevenEighths.HeckeDyadicReflection

open HeckeFamily HeckePresentation HeckeFiniteDeletion

theorem LFunction_eq_of_mask_entire (χ ψ) (hχ : χ.residue≠1)
    (hmask : ∀ J, idealCoeff χ J=
      if IsCoprime J χ.modulus then idealCoeff ψ J else 0) (s) :
    LFunction χ s=LFunction ψ s*factors χ.modulus ψ s := by
  have he : LFunction χ= fun z => LFunction ψ z*factors χ.modulus ψ z := by
    apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr (LFunction_entire_nonprincipal χ hχ)).eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr ((LFunction_entire_nonprincipal ψ (fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h))).mul (factors_differentiable _ _))) (z₀ := 2)
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num)] with z hz
    exact LFunction_eq_of_mask_right χ ψ hmask hz
  grind

theorem original_reflected_bound : ∃ C, 0<C ∧ ∀ χ ψ,
    FiniteFourier.IsPrimitiveOnIdeals ψ.residue → χ.residue≠1 →
    (∀ J, idealCoeff χ J=
      if IsCoprime J χ.modulus then idealCoeff ψ J else 0) →
    ∀ s, -(1/10)≤s.re → s.re≤1/2 →
    ‖LFunction χ s‖≤C* ψ.modulus.absNorm ^(1/2-s.re)*(3+|s.im|)^2*
      ‖LFunction χ (1-conj s)‖*
      (‖factors χ.modulus ψ s‖*‖(factors χ.modulus ψ (1-conj s))⁻¹‖) := by
  obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ, 0<C ∧ ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → η.residue≠1 → ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 → ‖LFunction η s‖≤C*(η.modulus.absNorm : ℝ)^(1/2-s.re)*(3+|s.im|)^2* ‖LFunction η (1-conj s)‖ by
      obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ, 0<C ∧ ∀ (c : O) [NeZero c] (χ : MulChar (O ⧸ Ideal.span {c}) ℂ) (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk (Ideal.span {c}) (u : O))=1) (_hp : FiniteFourier.IsPrimitiveOnIdeals χ), χ≠1 → ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 → ‖LFunction (OAI.SevenEighths.HeckePrimitive.character c χ hu) s‖≤ C* OAI.SevenEighths.HeckeStripActual.conductor c ^(1/2-s.re)*(3+|s.im|)^2* ‖LFunction (OAI.SevenEighths.HeckePrimitive.character c χ⁻¹ (OAI.SevenEighths.HeckePrimitive.inverse_unit_trivial c χ hu)) (1-s)‖ by
          obtain ⟨C,hC,hgamma⟩ := show ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, -(1/10 : ℝ)≤s.re → s.re≤1/2 → ‖Complex.Gamma (1-s)/Complex.Gamma s‖≤C*(3+|s.im|)^2 by
              obtain ⟨C,hC,hreal⟩ := show ∃ C : ℝ, 0<C ∧ ∀ x ∈ Icc (-(1/10 : ℝ)) (1/2), Real.Gamma (1-x)/Real.Gamma (x+2)≤C by
                  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (show ContinuousOn (fun x : ℝ => Real.Gamma (1-x)/Real.Gamma (x+2)) (Icc (-(1/10 : ℝ)) (1/2)) by
                      intro x hx
                      have hnum : DifferentiableAt ℝ Real.Gamma (1-x) :=
                        Real.differentiableAt_Gamma (by grind)
                      have hden : DifferentiableAt ℝ Real.Gamma (x+2) :=
                        Real.differentiableAt_Gamma (by grind)
                      exact ((hnum.continuousAt.comp (g := Real.Gamma) (f := fun y : ℝ => 1-y) (show ContinuousAt (fun y : ℝ => 1-y) x by fun_prop)).div
                        (hden.continuousAt.comp (g := Real.Gamma) (f := fun y : ℝ => y+2) (show ContinuousAt (fun y : ℝ => y+2) x by fun_prop))
                        (Real.Gamma_pos_of_pos (show 0<x+2 by grind)).ne').continuousWithinAt)
                  refine ⟨|C|+1,by positivity,?_⟩
                  intro x hx
                  exact (le_abs_self _).trans ((hC x hx).trans (by grind))
              refine ⟨C,hC,?_⟩
              intro s hl hr
              have hb := CubicReflectionKernel.Gamma_shifted_pair_bound
                (1/2) (1/2-s.re) (-s.im) 2 (by linarith) (by norm_num; linarith)
              have hnum : ((1/2 : ℝ) : ℂ)+((1/2-s.re : ℝ)+ -s.im *I)=1-s := by
                apply Complex.ext <;> simp; ring
              simp only [ofReal_neg] at hb
              rw [hnum,show ((1/2 : ℝ) : ℂ)-((1/2-s.re : ℝ)+ -s.im *I)+(2 : ℕ)=s+2 by apply Complex.ext <;> simp] at hb
              have hs : ‖s‖≤1+|s.im| := by
                have hsr : |s.re|≤1 := by grind
                linarith [Complex.norm_le_abs_re_add_abs_im s]
              have hf := CubicReflectionKernel.norm_Gamma_shift_factor s 2
              norm_num only [Nat.cast_ofNat] at hf
              rw [show Complex.Gamma (1-s)/Complex.Gamma s = (∏ k ∈ Finset.range 2, (s+k))*(Complex.Gamma (1-s)/Complex.Gamma (s+2)) by
                  rw [div_eq_mul_inv,CubicReflectionKernel.inverse_Gamma_shift s 2]
                  ring,norm_mul]
              exact (mul_le_mul (hf.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)) (by
                  apply hb.trans
                  convert hreal s.re ⟨hl,hr⟩ using 1
                  congr 1 <;> ring_nf) (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _)
          refine ⟨C,hC,?_⟩
          intro c _ χ hu hp hχ s hl hr
          rw [functional_equation c χ hu hp hχ (by linarith),norm_mul,norm_mul,norm_mul,
            TraceCharacter.normalizedGauss_norm c χ hp,one_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (HeckeStrip.completionScale_pos _
              (lt_of_lt_of_le zero_lt_one (OAI.SevenEighths.HeckeStripActual.conductor_ge_one c)))]
          have hscale := completionScale_rpow_le
            (lt_of_lt_of_le zero_lt_one (OAI.SevenEighths.HeckeStripActual.conductor_ge_one c)) (show 0≤1-2*s.re by linarith)
          rw [show (1-2*s).re=1-2*s.re by simp]
          rw [show (1-2*s.re)/2=1/2-s.re by ring] at hscale
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hscale (hgamma s hl hr)
                (norm_nonneg _) (Real.rpow_nonneg (by exact_mod_cast (OAI.SevenEighths.HeckeStripActual.conductor_ge_one c).trans' zero_le_one) _))
                (norm_nonneg _)
            _ = _ := by ring
      refine ⟨C,hC,?_⟩
      intro η hp hη s hl hr
      have h := hbound (generator η) (principalResidue η) (principalResidue_unit η)
        (principalResidue_primitive η hp) (principalResidue_ne_one η hη) s hl hr
      have hi : HeckePrimitive.character (generator η) (principalResidue η)⁻¹
          (HeckePrimitive.inverse_unit_trivial (generator η) (principalResidue η) (principalResidue_unit η)) =
          (principalCharacter η).inverse := rfl
      rw [hi,LFunction_inverse_conj (principalCharacter η) (principalResidue_ne_one η hη),
        norm_conj,map_sub,map_one] at h
      change ‖LFunction (principalCharacter η) s‖≤_ at h
      rw [LFunction_principalCharacter η hη,LFunction_principalCharacter η hη] at h
      simpa only [HeckeStripActual.conductor,span_generator] using h
  refine ⟨C,hC,?_⟩
  intro χ ψ hp hχ hmask s hl hr
  have h := hbound ψ hp (fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h)) s hl hr
  have hd : factors χ.modulus ψ (1-conj s)≠0 := factors_ne_zero _ _ (by simp; linarith)
  rw [show LFunction ψ (1-conj s)=LFunction χ (1-conj s)*(factors χ.modulus ψ (1-conj s))⁻¹ by
      rw [LFunction_eq_of_mask_entire χ ψ hχ hmask]
      field_simp,norm_mul] at h
  rw [LFunction_eq_of_mask_entire χ ψ hχ hmask,norm_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring
