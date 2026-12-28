module

public import OAI.NumberTheory.DirichletL.Descent.FirstCommonProfile

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels FirstCauchyArithmetic RayFourExpansion

open scoped SchwartzMap

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal] (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

def firstCommonCoefficient (C₁ C₂ : Finset ι → ℂ)
    (r : RayCharacter × RayCharacter) (D U V) (h : Eis)  :=
  star (supportMobius (fun i => Ideal.span {p i}) U *
    (star (supportRay p r.1 (D ∪ U))*C₁ (D ∪ U)) *
      star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg U h)) *
  (supportMobius (fun i => Ideal.span {p i}) V *
    (supportRay p r.2 (D ∪ V)*C₂ (D ∪ V)) *
      star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg V h))

def firstPhysicalCommonRows (F) (C₁ C₂)
    (W₁ W₂) (Φ) (A₁ A₂ C R K) (d h : Eis)  :=
  ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2 *
    ∑ D ∈ F.powerset, supportMobius (fun i => Ideal.span {p i}) D *
      rowCoprimeMask (fun i => Ideal.span {p i}) D h *
      ∑ U ∈ (F \ D).powerset, ∑ V ∈ (F \ D).powerset,
        firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
          ![A₁,A₂,C,‖eisEmbedding d‖^2,R,primeProductNorm p D,
            ‖eisEmbedding h‖^2,primeProductNorm p U,primeProductNorm p V] *
          firstCommonCoefficient p hg C₁ C₂ r D U V h
