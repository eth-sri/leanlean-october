module

public import OAI.NumberTheory.DirichletL.PrimeRows.Principal
public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedHolomorphic
public import OAI.NumberTheory.DirichletL.PrimeRows.ReciprocalGrowth

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalQuadraticSieve

variable (S : HeckeIdeals)

lemma calibration_nonzero_supported (hS : ∀P∈S,P.IsMaximal)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (a : HeckeO)
    (ha : (calibrationForSet S hS).residueMonoid a≠0) : Supported ⟮a⟯ := by
  have hc := CubicEisenstein.isUnit_quotient_span_iff _ _ |>.mp <| calibrationForSet S hS |>.residue.apply_ne_zero_iff.mp ha
  have havoid := calibrationForSet_coprime_iff S hS a |>.mp hc
  rw [supported_span_iff]
  constructor
  · intro hd
    exact havoid ⟮λ₀⟯ (hbad <| Finset.mem_insert_self _ _)
      <| Ideal.mem_span_singleton.mpr hd
  · intro hd
    exact havoid ⟮(2:HeckeO)⟯ (hbad <| by simp [CanonicalQuadraticSieve.fixedBadPrimes])
      <| Ideal.mem_span_singleton.mpr hd

theorem calibrated_row_nonprincipal (hS : ∀P∈S,Prime P)
    (hmax : ∀P∈S,P.IsMaximal) (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S)
    (u : FreeRow) (hu : u.val≠1)
    (hcal : (calibrationForSet S hmax).residueMonoid u.val≠0) :
    (rowCharacter S hS u).residue≠1 := fun hp=>hu
      <| rowCharacter_principal_supported_eq_one S hS hbad u
        (calibration_nonzero_supported S hmax hbad u.val hcal) hp

end
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical

variable (σ δ : ℝ) (hσ : 0<σ) (hδ : 0<δ)
include hσ hδ

theorem nonprincipal_positive_growth :
    ∃C : ℝ,0<C ∧ ∀χ : Character,χ.residue≠1 → ∀s : ℂ,σ≤s.re →
      ‖HeckeOrigin.continued χ s‖≤C*(χ.modulus.absNorm:ℝ)^(3/5+δ)*(3+|s.im|)^2 := by
  obtain ⟨Cd,hCd,hdel⟩ := HeckeDeletionBounds.factors_subpower_bound σ δ hσ hδ
  refine ⟨(1+HeckeLogarithmicInput.uniformConstant)*Cd,
    mul_pos (by linarith [HeckeLogarithmicInput.uniformConstant_nonneg]) hCd,?_⟩
  intro χ hχ s hs
  obtain ⟨ψ,_,hp,hQ,hmask⟩ := exists_primitive_character χ
  have hψ := fun h=>hχ <| HeckeFiniteDeletion.principal_iff_of_mask χ ψ hmask |>.mpr h
  have hg := HeckeLogarithmicInput.regular_right_growth ψ hp (by linarith : -(1/10:ℝ)≤s.re)
  rw [HeckeLogarithmicInput.regular_eq_nonprincipal ψ hψ] at hg
  have hd :=
    le_add_of_nonneg_right (norm_nonneg _) |>.trans <| hdel χ.modulus χ.modulus_ne_bot ψ s hs
  have hQ' : (ψ.modulus.absNorm:ℝ) ^ᵣ (3/5)≤(χ.modulus.absNorm:ℝ) ^ᵣ (3/5) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) <| by norm_num
  have hU := HeckeLogarithmicInput.uniformConstant_nonneg
  have hN : (0:ℝ)<χ.modulus.absNorm := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot
  rw [HeckeOrigin.continued,ite_eq_right hχ,
    HeckeFiniteDeletion.LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ <| by linarith,norm_mul]
  calc
    _ ≤ (1+HeckeLogarithmicInput.uniformConstant)*(χ.modulus.absNorm:ℝ) ^ᵣ (3/5)*(3+|s.im|)^2*
        (Cd*(χ.modulus.absNorm:ℝ)^δ) :=
      le_trans (mul_le_mul hg hd (norm_nonneg _) <| by positivity) <| by gcongr;linarith
    _ = _ := by rw [Real.rpow_add hN];ring

theorem calibrated_numerator_positive_growth
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal) :
    ∃C : ℝ,0<C ∧ ∀(u : FreeRow),u.val≠1 → ∀s : ℂ,σ≤s.re →
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        HeckeOrigin.continued (rowCharacter S hS.prime u) s‖≤
        C*𝒩 (⟮u.val⟯:HeckeIdeal)^(3/5+δ)*(3+|s.im|)^2 := by
  obtain ⟨C,hC,hmain⟩ := nonprincipal_positive_growth σ δ hσ hδ
  let A := (conductorConstant:ℝ)*𝒩 (∏P∈S,P)
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨C*(1+A^(3/5+δ)),mul_pos hC <| by positivity,?_⟩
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
      _ ≤ C*(A*𝒩 (⟮u.val⟯:HeckeIdeal))^(3/5+δ)*(3+|s.im|)^2 :=
        le_trans hg <| by
        gcongr
      _ ≤ _ := by
        rw [Real.mul_rpow hA <| by positivity]
        calc
          _ = C*A^(3/5+δ)*𝒩 (⟮u.val⟯:HeckeIdeal)^(3/5+δ)*(3+|s.im|)^2 := by ring
          _ ≤ _ := by gcongr;linarith

end OAI.SevenEighths.ProbeHighRowFamily
