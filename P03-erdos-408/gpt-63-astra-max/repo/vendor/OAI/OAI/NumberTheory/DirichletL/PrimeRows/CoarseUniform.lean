module

public import OAI.NumberTheory.DirichletL.PrimeRows.ZGrowth

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical

lemma selectedFirstBound_polynomial {Q : ℝ} (hQ : 1≤Q) : selectedFirstBound Q 2≤8192*Q^3 := by
  have hQ0 : 0≤Q := by linarith
  have hsmall : Q ^ᵣ (1/100)≤Q := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ (by norm_num : (1/100:ℝ)≤1)
  have hsmall0 : 0≤Q ^ᵣ (1/100) := Real.rpow_nonneg hQ0 _
  have hQQ : Q≤Q^2 := by nlinarith
  have hQ3 : Q^2≤Q^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg Q)]
  unfold selectedFirstBound
  rw [Real.rpow_two]
  nlinarith

theorem nonprincipal_first_uniform_growth :
    ∃C : ℝ,0<C ∧ ∀χ : Character,χ.residue≠1 → ∀s : ℂ,-(1/100:ℝ)≤s.re →
      ‖HeckeOrigin.continued χ s‖≤C*(χ.modulus.absNorm:ℝ)^3*(3+|s.im|)^2 := by
  obtain ⟨Cd,hCd,hd⟩ := HeckeDeletionBounds.factors_any_re_subpower_bound 1 <| by norm_num
  let U := HeckeLogarithmicInput.uniformConstant
  have hU := HeckeLogarithmicInput.uniformConstant_nonneg
  refine ⟨1+U*Cd,by positivity,?_⟩
  intro χ hχ s hs
  obtain ⟨ψ,_,hp,hQ,hmask⟩ := exists_primitive_character χ
  have hψ := fun h=>hχ <| HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask |>.mpr h
  have hN := HeckeLogarithmicInput.modulus_norm_ge_one χ
  have hQ' : (ψ.modulus.absNorm:ℝ)≤χ.modulus.absNorm := by exact_mod_cast hQ
  have hpow : (ψ.modulus.absNorm:ℝ) ^ᵣ (3/5)≤χ.modulus.absNorm := by
    apply le_trans _ hQ'
    simpa using Real.rpow_le_rpow_of_exponent_le (HeckeLogarithmicInput.modulus_norm_ge_one ψ) (by norm_num : (3/5:ℝ)≤1)
  have hg := HeckeLogarithmicInput.regular_right_growth ψ hp (by linarith : -(1/10:ℝ)≤s.re)
  rw [HeckeLogarithmicInput.regular_eq_nonprincipal ψ hψ] at hg
  have hl := hg.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hU) <| sq_nonneg _
  have hdel : ‖HeckeFiniteDeletion.factors χ.modulus ψ s‖≤Cd*(χ.modulus.absNorm:ℝ)^2 := by
    apply hd χ.modulus ψ s |>.trans
    apply mul_le_mul_of_nonneg_left _ hCd.le
    exact le_trans
      (Real.rpow_le_rpow (by positivity)
        (HeckeDyadic.radical_norm_le_modulus χ) <| by positivity)
      <| le_of_le_of_eq
        (Real.rpow_le_rpow_of_exponent_le hN
        <| by grind)
        <| Real.rpow_two _
  rw [HeckeOrigin.continued,ite_eq_right hχ,HeckeDyadicReflection.LFunction_eq_of_mask_entire χ ψ hχ hmask,norm_mul]
  exact le_trans (mul_le_mul hl hdel (norm_nonneg _) <| by positivity) <| by nlinarith [mul_nonneg (pow_nonneg (by positivity : (0:ℝ)≤χ.modulus.absNorm) 3) (sq_nonneg <| 3+|s.im|)]

theorem calibrated_numerator_first_uniform_growth
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal) :
    ∃C : ℝ,0<C ∧ ∀u : FreeRow,u.val≠1 → ∀s : ℂ,-(1/100:ℝ)≤s.re →
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        HeckeOrigin.continued (rowCharacter S hS.prime u) s‖≤
        C*𝒩 (⟮u.val⟯:HeckeIdeal)^3*(3+|s.im|)^2 := by
  obtain ⟨C,hC,hmain⟩ := nonprincipal_first_uniform_growth
  let A := (conductorConstant:ℝ)*𝒩 (∏P∈S,P)
  refine ⟨C*(1+A^3),by positivity,?_⟩
  intro u hu s hs
  by_cases hc : (calibrationForSet S hmax).residueMonoid u.val=0
  · simp only [hc,star_zero,zero_mul,norm_zero]
    positivity
  · have hg := hmain (rowCharacter S hS.prime u) (calibrated_row_nonprincipal S hS.prime hmax hS.bad u hu hc) s hs
    have hcal : ‖star <| calibrationForSet S hmax |>.residueMonoid u.val‖≤1 := by
      rw [norm_star]
      exact calibrationForSet S hmax |>.residueMonoid_norm_le_one _
    have hQ : (rowCharacter S hS.prime u |>.modulus.absNorm:ℝ)≤
        A*𝒩 (⟮u.val⟯:HeckeIdeal) := by
      have h := rowCharacter_conductor S hS.prime u
      dsimp [A]
      exact_mod_cast (by simpa only [mul_right_comm] using h)
    rw [norm_mul]
    calc
      _ ≤ _ :=
        mul_le_of_le_one_left (norm_nonneg _) hcal
      _ ≤ C*(A*𝒩 (⟮u.val⟯:HeckeIdeal))^3*(3+|s.im|)^2 :=
        le_trans hg <| by gcongr
      _ ≤ _ := by
        rw [mul_pow]
        nlinarith [mul_nonneg (pow_nonneg (by positivity : (0:ℝ)≤(⟮u.val⟯:HeckeIdeal).absNorm) 3)
          (sq_nonneg <| 3+|s.im|)]

end OAI.SevenEighths.ProbeHighRowFamily
