module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedSource
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceDyadicWindowEnergy

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstPhysicalSource

open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondHeightFamily CenteredMomentFirstAmplificationChoice CenteredMomentCanonicalFirst CenteredMomentLogDyadic CenteredMomentSecondWindowBudget RayFourExpansion CompletedGauss

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι]

variable {η:Character}{C D:Ideal O}{hC:Supported C}
  {E:Finset (CommonIndex C D)}{ξ₁ ξ₂:RayCharacter}

variable (F : FixedPair η C D hC E ξ₁ ξ₂)

theorem FixedPair.left_window_energy(s:OriginalData ι)
    (t θ X)(hX:0<X)(L)(U)(K)(hK:0<K)
    (hU:∀z:O,0≤(U (‖eisEmbedding z‖^2/K)).re)(J)(B)(hB:0≤B)
    (hsource:∀v,(commonEnergy s C hC F.left v L U K).re≤B*(1+‖v‖)^(2*J)):
    (∑'z:O,((‖leftWindowChild s η (fixedBadMask*idealGenerator s.R) t C D hC E ξ₁ L θ X logAnnulus z‖^2:ℝ):ℂ)*
      U (‖eisEmbedding z‖^2/K)).re≤(windowBudget J t B*(1+‖θ‖)^J)^2 :=column_dyadic_window_energy s C C hC.1 hC rfl F.left t θ X hX L _
    (F.left_column s t L) U K hK hU J B hB hsource

theorem FixedPair.right_window_energy(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(s:OriginalData ι)(t θ X)(hX:0<X)(L)
    (U)(K)(hK:0<K)(hU:∀z:O,0≤(U (‖eisEmbedding z‖^2/K)).re)
    (J)(B)(hB:0≤B)
    (hsource:∀v,(commonEnergy s D hD F.right v L U K).re≤B*(1+‖v‖)^(2*J)):
    (∑'z:O,((‖rightWindowChild s η (fixedBadMask*idealGenerator s.R) t C D hC hD E ξ₂ L θ X logAnnulus z‖^2:ℝ):ℂ)*
      U (‖eisEmbedding z‖^2/K)).re≤(windowBudget J t B*(1+‖θ‖)^J)^2 :=column_star_dyadic_window_energy s C D hC.1 hD hCD F.right t θ X hX L _
    (F.right_column hD s t L) U K hK hU J B hB hsource
