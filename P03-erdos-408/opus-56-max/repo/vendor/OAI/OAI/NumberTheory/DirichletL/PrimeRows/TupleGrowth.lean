module

public import OAI.NumberTheory.DirichletL.PrimeRows.PrincipalMask
public import OAI.NumberTheory.DirichletL.PrimeRows.Conductor
public import OAI.NumberTheory.DirichletL.Hecke.LogarithmicInput
public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

theorem calibrated_numerator_positive_growth (σ δ : ℝ) (hσ : 0<σ) (hδ : 0<δ)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal) :
    ∃C,0<C ∧ ∀ u,u.val≠1 → ∀s,σ≤s.re →
      ‖star ((calibrationForSet S hmax).residueMonoid u.val)*
        HeckeOrigin.continued (rowCharacter S hS.prime u) s‖≤
        C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(3/5+δ)*(3+|s.im|)^2 := by
  obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀χ : Character,χ.residue≠1 → ∀s : ℂ,σ≤s.re → ‖HeckeOrigin.continued χ s‖≤C*(χ.modulus.absNorm:ℝ)^(3/5+δ)*(3+|s.im|)^2 by
      obtain ⟨Cd,hCd,hdel⟩ := HeckeDeletionBounds.factors_subpower_bound σ δ hσ hδ
      refine ⟨(1+HeckeLogarithmicInput.uniformConstant)*Cd,
        mul_pos (by linarith [HeckeLogarithmicInput.uniformConstant_nonneg]) hCd,?_⟩
      intro χ hχ s hs
      obtain ⟨ψ,_,hp,hQ,hmask⟩ := exists_primitive_character χ
      have hg := HeckeLogarithmicInput.regular_right_growth ψ hp (by linarith : -(1/10)≤s.re)
      rw [HeckeLogarithmicInput.regular_eq_nonprincipal ψ (fun h=>hχ ((HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask).mpr h))] at hg
      have hU := HeckeLogarithmicInput.uniformConstant_nonneg
      rw [HeckeOrigin.continued,ite_eq_right hχ,
        HeckeFiniteDeletion.LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ (by linarith),norm_mul]
      calc
        _ ≤ _ := mul_le_mul hg ((le_add_of_nonneg_right (norm_nonneg _)).trans (hdel χ.modulus χ.modulus_ne_bot ψ s hs)) (norm_nonneg _) (by positivity)
        _ ≤ (1+HeckeLogarithmicInput.uniformConstant)*χ.modulus.absNorm^(3/5:ℝ)*(3+|s.im|)^2 *
            (Cd*(χ.modulus.absNorm:ℝ)^δ) := by gcongr;linarith
        _ = _ := by rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot))];ring
  let A : ℝ := conductorConstant* (∏P∈S,P).absNorm
  refine ⟨C*(1+A^(3/5+δ)),mul_pos hC (by positivity),?_⟩
  intro u hu s hs
  by_cases hc : (calibrationForSet S hmax).residueMonoid u.val=0
  · simp only [hc,star_zero,zero_mul,norm_zero]
    positivity
  · have hQ : (rowCharacter S hS.prime u).modulus.absNorm ≤
        A* (Ideal.span {u.val}).absNorm := by
      have h := rowCharacter_conductor S hS.prime u
      dsimp [A]
      exact_mod_cast by linarith
    rw [norm_mul]
    calc
      _ ≤ _ :=
        mul_le_of_le_one_left (norm_nonneg _) (by
            rw [norm_star]
            exact (calibrationForSet S hmax).residueMonoid_norm_le_one _)
      _ ≤ _ := hmain _ (calibrated_row_nonprincipal S hS.prime hmax hS.bad u hu hc) s hs
      _ ≤ C*(A* (Ideal.span {u.val}).absNorm)^(3/5+δ)*(3+|s.im|)^2 := by
        gcongr
      _ ≤ C*(1+A^(3/5+δ))* (Ideal.span {u.val}).absNorm ^(3/5+δ)*(3+|s.im|)^2 := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        calc
          _ = C*A^(3/5+δ)* (Ideal.span {u.val}).absNorm ^(3/5+δ)*(3+|s.im|)^2 := by ring
          _ ≤ _ := by gcongr;linarith
