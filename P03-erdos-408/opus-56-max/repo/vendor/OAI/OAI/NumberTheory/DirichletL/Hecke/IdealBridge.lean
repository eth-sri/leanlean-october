module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Hecke.FamilySeries
public import OAI.NumberTheory.DirichletL.Hecke.CharacterAnalytic
public import OAI.NumberTheory.DirichletL.IdealCharacter

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeFamily

private instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

section
variable (χ : Character)

def idealCoeff  :=
  IdealCharacter.ofResidue χ.modulus χ.residue χ.unit_trivial

@[simp] theorem idealCoeff_zero : idealCoeff χ 0 = 0 := map_zero _

theorem idealCoeff_span {z } (hz : z ≠ 0) :
    idealCoeff χ (Ideal.span {z}) = elementCoeff χ z :=
  IdealCharacter.ofResidue_span χ.modulus χ.residue χ.unit_trivial hz

end

theorem coordinateElement_eq_baseline (a b) :
    coordinateElement a b = ActualEisensteinCoordinates.eval a b := rfl

def coordinateEquiv : ℤ × ℤ ≃ O :=
  Equiv.ofBijective (fun n => coordinateElement n.1 n.2)
    ⟨fun _ _ h => Prod.ext
      (ActualEisensteinCoordinates.unique_coordinates h).1
      (ActualEisensteinCoordinates.unique_coordinates h).2,
      HeckeCoordinates.coordinateElement_surjective⟩

theorem normForm_eq_absNorm_span (n : ℤ × ℤ) :
    EisensteinTheta.normForm n.1 n.2 =
      (Ideal.absNorm (Ideal.span {coordinateElement n.1 n.2}) : ℝ) := by
  rw [coordinateElement_eq_baseline,
    ← ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,
    ActualEisensteinCubic.eisEmbedding_eval_norm_sq]
  simp only [EisensteinTheta.normForm, Int.cast_add, Int.cast_sub, Int.cast_mul, pow_two]

variable (χ : Character)

section
variable (s : ℂ)

def elementTerm (z)  :=
  elementCoeff χ z / Ideal.absNorm (Ideal.span {z}) ^ s

def idealTerm (I)  :=
  idealCoeff χ I / Ideal.absNorm I ^ s

theorem elementTerm_coordinate (n) :
    elementTerm χ s (coordinateEquiv n) =
      elementCoeff χ (coordinateElement n.1 n.2) /
        EisensteinTheta.normForm n.1 n.2 ^ s := by
  change elementCoeff χ (coordinateElement n.1 n.2) /
    Ideal.absNorm (Ideal.span {coordinateElement n.1 n.2}) ^ s = _
  rw [normForm_eq_absNorm_span, Complex.ofReal_natCast]

end

theorem elementTerm_hasSum {s } (hs : 1 < s.re) :
    HasSum (elementTerm χ s) (continuedLattice χ s) := by
  apply coordinateEquiv.hasSum_iff.mp
  change HasSum (fun n => elementTerm χ s (coordinateEquiv n)) _
  simpa only [elementTerm_coordinate] using show HasSum (fun n : ℤ × ℤ => elementCoeff χ (coordinateElement n.1 n.2) / (OAI.SevenEighths.EisensteinTheta.normForm n.1 n.2 : ℂ) ^ s) (continuedLattice χ s) by simpa only [periodicCoeff_eq_elementCoeff, continuedLattice] using HeckeTheta.latticeL_hasSum (coefficients χ) hs

section
variable (s : ℂ)

theorem elementTerm_idealGenerator
    (I : UnrestrictedIdealReindex.NonzeroIdeal) :
    elementTerm χ s (ConcretePrimeRowBridge.idealGenerator I.val) = idealTerm χ s I.val := by
  unfold elementTerm idealTerm
  rw [ConcretePrimeRowBridge.span_idealGenerator]
  congr 1
  exact (IdealCharacter.ofResidue_of_generator χ.modulus χ.residue χ.unit_trivial
    I.property (ConcretePrimeRowBridge.span_idealGenerator I.val)).symm

def LFunction  := continuedLattice χ s / 6

end

section
variable {s : ℂ}

theorem LFunction_eq_ideal_tsum (hs : 1 < s.re) :
    LFunction χ s = ∑' I : Ideal O, idealTerm χ s I := by
  rw [LFunction, show continuedLattice χ s = 6 * ∑' I : Ideal O, idealTerm χ s I by
      have h := UnrestrictedIdealReindex.tsum_unit_invariant_of_zero (elementTerm χ s)
        (elementTerm_hasSum χ hs).summable (by
            have hs : s ≠ 0 := (by
                  intro h
                  norm_num [h] at hs)
            simp [elementTerm, Complex.zero_cpow hs])
        (by
            intro u z
            unfold elementTerm
            rw [elementCoeff_unit_mul, Ideal.span_singleton_mul_left_unit u.isUnit])
      rw [(elementTerm_hasSum χ hs).tsum_eq] at h
      simp_rw [elementTerm_idealGenerator] at h
      have hsum : ∑' I : UnrestrictedIdealReindex.NonzeroIdeal, idealTerm χ s I.val =
          ∑' I : Ideal O, idealTerm χ s I := by
        apply tsum_subtype_eq_of_support_subset
        intro I hI hzero
        exact hI (by rw [hzero]; unfold idealTerm; grind)
      grind]
  ring

theorem LFunction_differentiableAt
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ χ.residue ≠ 1) :
    DifferentiableAt ℂ (LFunction χ) s := by
  apply DifferentiableAt.div_const
  rcases hs₁ with hs₁ | hχ
  · exact continuedLattice_differentiableAt χ hs₀ (Or.inl hs₁)
  · exact HeckeFamily.continuedLattice_differentiableAt χ hs₀
      (Or.inr (OAI.SevenEighths.HeckeCharacterAnalytic.coefficients_sum_eq_zero χ hχ))

end

theorem LFunction_entire_nonprincipal (hχ : χ.residue ≠ 1) :
    Differentiable ℂ (LFunction χ) :=
  (HeckeCharacterAnalytic.continuedLattice_entire_nonprincipal χ hχ).div_const 6
