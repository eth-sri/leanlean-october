module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPairDictionary
public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalWindow
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalWindowHeight

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalPairBound

open HeckeFamily CanonicalQuadraticSieve UniqueFactorizationMonoid CenteredMomentCommonRadialData CenteredMomentCommonWindowColumn CenteredMomentSecondSectorColumns CenteredMomentSecondScaled CenteredMomentChildAssembly CenteredMomentRowNorm CenteredMomentHeckeColumnWindow CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentLogDyadic RayFourExpansion CenteredMomentSmooth CenteredMomentCommonHeightEnvelope

local notation "O" => HeckeFamily.O

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u

variable {ι:Type u}[Fintype ι][DecidableEq ι]

def originalPair (s:Input ι)(η)(χ ξ)(A:O)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O)
    (t w X Y)(Ds:Finset (Ideal O))(rows:Finset O) :=
    let S:=finiteColumns (Fintype.piFinset s.pools)
    let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
      (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed)
    ∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
      ‖rowPolynomial Finset.univ (sectorElement C hC.1 S)
        (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
          (movingCoefficient A (sectorElement C hC.1 S)
            (fun I =>β (C*I)*heightCoeff η t I)) χ I*
          columnPhase logAnnulus (Real.log (Ideal.absNorm (I:Ideal O) /X)) w) z‖*
      ‖rowPolynomial Finset.univ (sectorElement D hD.1 S)
        (fun I=>divisorCoefficient L (sectorElement D hD.1 S)
          (movingCoefficient A (sectorElement D hD.1 S)
            (fun I =>β (D*I)*heightCoeff η t I)) ξ I*
          star (columnPhase logAnnulus (Real.log (Ideal.absNorm (I:Ideal O) /Y)) w)) (-z)‖

omit [DecidableEq ι] in
lemma window_withHeight (s:Input ι)(τ η)(v t θ X)(C:Ideal O)(hC:Supported C)
    (R seed L)(V)(z):
    windowColumn (withHeight s τ v) C hC R seed L η t θ X V z=
      windowColumn s C hC R seed L η t θ X V z :=rfl
