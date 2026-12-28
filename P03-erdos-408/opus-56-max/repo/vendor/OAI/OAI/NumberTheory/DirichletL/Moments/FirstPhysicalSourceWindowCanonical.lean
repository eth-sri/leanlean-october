module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceWindowColumns

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource

open ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstAmplificationChoice CenteredMomentGaussEnergy CenteredMomentSmooth CenteredMomentFirstColumns CenteredMomentChildAssembly CenteredMomentCanonicalFirst RayFourExpansion

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι]

variable (s : OriginalData ι) (η : Character) (m : O) (t : ℝ) (C D : Ideal O) (hC : Supported C)

def leftWindowChild(E)
    (χ)(L)(θ X)(V)(z) :=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let r:=activeConductor C D
  let ρ:=finiteSexticRow (activePrime C D) (activeGood C D hC) (activeExponent C D)
  gaussPolynomial Finset.univ (element C C hC.1 s.columns) (element_supported C C hC.1 s.columns)
    (fun I=>divisorCoefficient L (element C C hC.1 s.columns)
      (fun a=>coefficient η m 1 t s.beta C a*leftCoefficient e r ρ (element C C hC.1 s.columns a)) χ I*
      columnPhase V (Real.log (‖eisEmbedding (element C C hC.1 s.columns I)‖^2/X)) θ) z

def rightWindowChild(hD:Supported D)(E)
    (χ)(L)(θ X)(V)(z) :=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let r:=activeConductor C D
  let ρ:=finiteSexticRow (activePrime C D) (activeGood C D hC) (activeExponent C D)
  gaussPolynomial Finset.univ (element C D hD.1 s.columns) (element_supported C D hD.1 s.columns)
    (fun I=>divisorCoefficient L (element C D hD.1 s.columns)
      (fun a=>coefficient η m 1 t s.beta D a*rightCoefficient e r ρ (element C D hD.1 s.columns a)) χ I*
      star (columnPhase V (Real.log (‖eisEmbedding (element C D hD.1 s.columns I)‖^2/X)) θ)) z
