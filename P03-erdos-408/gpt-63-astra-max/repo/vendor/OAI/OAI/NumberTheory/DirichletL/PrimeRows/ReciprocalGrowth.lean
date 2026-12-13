module

public import OAI.NumberTheory.DirichletL.PrimeRows.Euler
public import OAI.NumberTheory.DirichletL.Hecke.DyadicScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification HeckeRowClosure ProbePhysical

def conductorConstant : ℕ :=
  (⟮rowMaskElement⟯:HeckeIdeal).absNorm*(⟮(72 : HeckeO)⟯:HeckeIdeal).absNorm

theorem rawRow_conductor (u : FreeRow) :
    (rawRow u).modulus.absNorm≤conductorConstant*(⟮u.val⟯:HeckeIdeal).absNorm := by
  have hb := Classical.choose_spec
    (exists_row_character_with_conductor (fixedSourcePrincipal ∅ <| by simp) rowMaskElement 1 u.val
      rowMaskElement_ne_zero one_ne_zero u.property.1 (dvd_mul_left _ _) <| dvd_mul_right _ _) |>.1
  change (rawRow u).modulus.absNorm≤_ at hb
  simpa [rowConductorBound,conductorConstant,fixedSourcePrincipal,HeckeRayFamily.character,
    Character.ofResidue] using hb

theorem rowCharacter_conductor (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (u : FreeRow) :
    (rowCharacter S hS u).modulus.absNorm≤
      conductorConstant*(⟮u.val⟯:HeckeIdeal).absNorm*(∏P∈S,P).absNorm := by
  change ((rawRow u).modulus*(∏P∈S,P)).absNorm≤_
  rw [map_mul]
  exact Nat.mul_le_mul_right _ <| rawRow_conductor u

theorem targetRow_conductor (η : Character) (u : FreeRow) :
    (targetRow η u).modulus.absNorm≤η.modulus.absNorm*conductorConstant*(⟮u.val⟯:HeckeIdeal).absNorm := by
  let := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let := Ring.HasFiniteQuotients.finiteQuotient (rawRow u).modulus_ne_bot
  change (η.modulus⊓(rawRow u).modulus).absNorm≤_
  exact le_trans (FiniteConductor.absNorm_inf_le_mul _ _) <| by simpa only [mul_assoc] using Nat.mul_le_mul_left η.modulus.absNorm <| rawRow_conductor u

theorem targetRow_excluded_conductor (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (η : Character) (u : FreeRow) :
    (targetRow η u |>.excludePrimes S hS).modulus.absNorm≤
      η.modulus.absNorm*conductorConstant*(⟮u.val⟯:HeckeIdeal).absNorm*(∏P∈S,P).absNorm := by
  change ((targetRow η u).modulus*(∏P∈S,P)).absNorm≤_
  rw [map_mul]
  exact Nat.mul_le_mul_right _ <| targetRow_conductor η u

theorem targetRow_reciprocal_growth (e δ : ℝ) (he : 0<e) (he' : e<1/1000)
    (hδ : 0<δ) (hδ' : δ≤2) (S : HeckeIdeals) (hS : ∀P∈S,Prime P) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) (x : ℂ),
      HeckeZeroSupremum.beta+8*e≤x.re →
      ‖HeckeReciprocal.reciprocal (targetRow η u |>.excludePrimes S hS) x‖≤
        C*(η.modulus.absNorm:ℝ)^δ*𝒩 (⟮u.val⟯:HeckeIdeal)^δ*(3+|x.im|)^2 := by
  obtain ⟨D,hD,hmain⟩ := HeckeReciprocalGrowth.reciprocal_subpower e (δ/2) he he' <| by linarith
  let A := (conductorConstant:ℝ)*𝒩 (∏P∈S,P)
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨D*(2:ℝ)^(δ/2)*(1+A^δ),by positivity,?_⟩
  intro η u x hx
  let q : ℝ := η.modulus.absNorm
  let N := 𝒩 (⟮u.val⟯:HeckeIdeal)
  have hq : 0≤q := by dsimp [q];positivity
  have hN : 0≤N := by dsimp [N];positivity
  have hQ : (targetRow η u |>.excludePrimes S hS |>.modulus.absNorm:ℝ)≤A*q*N := by
    have hh := targetRow_excluded_conductor S hS η u
    dsimp [A,q,N]
    exact_mod_cast (by linarith)
  have hc := HeckeDyadic.presentationComplexity_le_of_modulus_le
    (targetRow η u |>.excludePrimes S hS) (A*q*N) x.im hQ
  have ht : 0≤3+|x.im| := by positivity
  have hpow : (2*(A*q*N)^2*(3+|x.im|)^2)^(δ/2)=
      (2:ℝ)^(δ/2)*A^δ*q^δ*N^δ*(3+|x.im|)^δ := by
    rw [Real.mul_rpow (by positivity) <| by positivity,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) <| by positivity,
      ←Real.rpow_natCast_mul <| mul_nonneg (mul_nonneg hA hq) hN,
      ←Real.rpow_natCast_mul ht]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(δ/2)=δ by ring,
      Real.mul_rpow (mul_nonneg hA hq) hN,Real.mul_rpow hA hq]
    ring
  calc
    _ ≤ D*(2*(A*q*N)^2*(3+|x.im|)^2)^(δ/2) := by
      apply hmain (targetRow η u |>.excludePrimes S hS) x hx |>.trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Real.rpow_le_rpow (by unfold HeckeReciprocalGrowth.presentationComplexity HeckeLogarithmic.complexity;positivity) hc <| by linarith
    _ = D*(2:ℝ)^(δ/2)*A^δ*q^δ*N^δ*(3+|x.im|)^δ := by rw [hpow];ring
    _ ≤ _ := by
      apply mul_le_mul _ (by
        simpa only [Real.rpow_ofNat] using
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x.im] : (1:ℝ)≤3+|x.im|) hδ')) (Real.rpow_nonneg ht δ) <| by positivity
      gcongr
      linarith

end OAI.SevenEighths.ProbeHighRowFamily
