module

public import OAI.NumberTheory.DirichletL.Moments.FirstSourceConductorCaps
public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalPrefactor

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource
open scoped Classical ContDiff
open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve
open CenteredMomentSecondHeightFamily CenteredMomentCanonicalFirst CenteredMomentFirstColumns
open CenteredMomentHeckeColumnWindow CenteredMomentFirstAmplificationChoice
open CenteredMomentChildAssembly RayFourExpansion
variable {ι:Type*}[Fintype ι]
variable {η:Character}{C D:EisIdeal}{hC:Supported C}
  {E:Finset <| CommonIndex C D}{ξ₁ ξ₂:RayCharacter}

section
variable (F:FixedPair η C D hC E ξ₁ ξ₂) (hD:Supported D) (s:OriginalData ι) (t:ℝ) (L:EisIdeal)

theorem FixedPair.left_column (I:columns C C hC.1 s.columns):
    divisorCoefficient L (element C C hC.1 s.columns)
      (fun a=>coefficient η (fixedBadMask*idealGenerator s.R) 1 t s.beta C a*
        leftCoefficient (primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)
          (activeConductor C D) (finiteSexticRow (activePrime C D) (activeGood C D hC)
            <| activeExponent C D) (element C C hC.1 s.columns a)) ξ₁ I=
      (if L∣(I:EisIdeal) then s.beta <| C*I else 0)*heightCoeff F.left t I:=
  fixed_divisor_column s η F.left C _ ξ₁ F.left_height L I
    (column_supported C C hC.1 s.columns I) t

theorem FixedPair.right_column (I:columns C D hD.1 s.columns):
    divisorCoefficient L (element C D hD.1 s.columns)
      (fun a=>coefficient η (fixedBadMask*idealGenerator s.R) 1 t s.beta D a*
        rightCoefficient (primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)
          (activeConductor C D) (finiteSexticRow (activePrime C D) (activeGood C D hC)
            <| activeExponent C D) (element C D hD.1 s.columns a)) ξ₂ I=
      (if L∣(I:EisIdeal) then s.beta <| D*I else 0)*heightCoeff F.right t I:=
  fixed_divisor_column s η F.right D _ ξ₂ F.right_height L I
    (column_supported C D hD.1 s.columns I) t

end
open scoped SchwartzMap
open ConcreteTraceCRT CenteredMomentLogDyadic CenteredMomentSecondWindowBudget CompletedGauss

variable (F:FixedPair η C D hC E ξ₁ ξ₂) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
  (s:OriginalData ι) (t θ X:ℝ) (hX:0<X) (L:EisIdeal) (U:𝒮ℂ) (K:ℝ) (hK:0<K)
  (hU:∀z:Eis,0≤(U <| ‖eisEmbedding z‖^2/K).re) (J:ℕ) (B:ℝ) (hB:0≤B)
include hX hK hU hB

theorem FixedPair.left_window_energy
    (hsource:∀v:ℝ,(commonEnergy s C hC F.left v L U K).re≤B*(1+‖v‖)^(2*J)):
    (∑'z:Eis,((‖leftWindowChild s η (fixedBadMask*idealGenerator s.R) t C D hC E ξ₁ L θ X logAnnulus z‖^2:ℝ):ℂ)*
      U (‖eisEmbedding z‖^2/K)).re≤(windowBudget J t B*(1+‖θ‖)^J)^2:=column_dyadic_window_energy s C C hC.1 hC rfl F.left t θ X hX L _
    (F.left_column s t L) U K hK hU J B hB hsource

include hCD in
theorem FixedPair.right_window_energy
    (hsource:∀v:ℝ,(commonEnergy s D hD F.right v L U K).re≤B*(1+‖v‖)^(2*J)):
    (∑'z:Eis,((‖rightWindowChild s η (fixedBadMask*idealGenerator s.R) t C D hC hD E ξ₂ L θ X logAnnulus z‖^2:ℝ):ℂ)*
      U (‖eisEmbedding z‖^2/K)).re≤(windowBudget J t B*(1+‖θ‖)^J)^2:=column_star_dyadic_window_energy s C D hC.1 hD hCD F.right t θ X hX L _
    (F.right_column hD s t L) U K hK hU J B hB hsource

end OAI.SevenEighths.CenteredMomentFirstPhysicalSource
