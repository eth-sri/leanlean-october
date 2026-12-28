module

public import OAI.NumberTheory.DirichletL.Moments.FirstNormalization
public import OAI.NumberTheory.DirichletL.Moments.FixedRay
public import OAI.NumberTheory.DirichletL.Moments.ChildAssembly

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstColumns

open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSupportedCorrelation RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

section
variable (e r : O) (ρ : O → ℂ)

def leftCoefficient (a)  :=
  idealRowHom (e*r) (Ideal.span {a})*ρ a

def rightCoefficient (b)  :=
  idealRowHom (e*r) (Ideal.span {b})*star (ρ b)

end

theorem first_phase_columns (e r a b : O) (ρ)
    (hρ : ∀ x y,ρ (x*y)=ρ x*ρ y)
    (ha : Supported (Ideal.span {a})) (hb : Supported (Ideal.span {b}))
    (hpa : ConcretePrimeRowBridge.goodLambda^2∣a-1)
    (hpb : ConcretePrimeRowBridge.goodLambda^2∣b-1) (hab : IsCoprime a b) :
    idealRowHom e (Ideal.span {a})*star (idealRowHom e (Ideal.span {b}))*ρ e *
      (idealRowHom (b*r) (Ideal.span {a})*star (idealRowHom (a*r) (Ideal.span {b}))*ρ (a*b)) =
      ρ e*sexticReciprocityPhase a b*leftCoefficient e r ρ a*star (rightCoefficient e r ρ b) := by
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero a ha)
  let : Fintype (CenteredMomentCommonSupport.Residue a) := Fintype.ofFinite _
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero b hb)
  let : Fintype (CenteredMomentCommonSupport.Residue b) := Fintype.ofFinite _
  have hp := supported_opposite_phase b a hb ha hpb hpa hab.symm
  rw [sexticReciprocityPhase_symm b a] at hp
  calc
    _ = ρ e*(idealRowHom b (Ideal.span {a})*star (idealRowHom a (Ideal.span {b})))*
        leftCoefficient e r ρ a*star (rightCoefficient e r ρ b) := by
      simp only [leftCoefficient,rightCoefficient,idealRowHom_argument_mul,hρ,star_mul,star_star]
      ring
    _ = _ := by grind

def firstPhaseTable (r s : RayRing)  :=
  (QuadraticAllOddCRT.quadraticRaySign (QuadraticGaussRay.residueQuotientFour r)
    (QuadraticGaussRay.residueQuotientFour s):ℂ)

theorem firstPhaseTable_mk (a b : O) :
    firstPhaseTable (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b)=sexticReciprocityPhase a b := by
  simp only [firstPhaseTable,QuadraticGaussRay.residueQuotientFour_mk,sexticReciprocityPhase]

theorem firstPhaseTable_mass :
    ∑ χ : RayCharacter,∑ ξ : RayCharacter,‖pairCoeff firstPhaseTable χ ξ‖ ≤256 := by
  simpa  using pairCoeff_sum_norm_le firstPhaseTable 1 (by
      intro u v
      unfold firstPhaseTable QuadraticAllOddCRT.quadraticRaySign
      split_ifs <;> norm_num)

def firstExtension (e r) (ρ) (a b)  :=
  ρ e*sexticReciprocityPhase a b*leftCoefficient e r ρ a*star (rightCoefficient e r ρ b)
