module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalRows

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeRow CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

abbrev PhysicalRayElement := {s : O // Supported (Ideal.span {s})}

def physicalRay (s : O) : RayRing := Ideal.Quotient.mk (Ideal.span {(4:O)}) s

def physicalRayRepresentative (σ : RayRing) : PhysicalRayElement :=
  if h : ∃s : PhysicalRayElement,physicalRay s.val=σ then Classical.choose h
  else ⟨1,by
    simp [Supported,Ideal.span_singleton_one,←Ideal.one_eq_top]
    positivity⟩

lemma physicalRayRepresentative_spec (s : PhysicalRayElement) :
    physicalRay (physicalRayRepresentative (physicalRay s.val)).val=physicalRay s.val := by
  have hh : ∃r : PhysicalRayElement,physicalRay r.val=physicalRay s.val := by simp
  simp only [physicalRayRepresentative,dite_eq_left hh]
  exact Classical.choose_spec hh

def physicalRayRowMonoid (η) (C : CalibrationData)
    (σ) (m)  :=
  rowCoefficient η C.Xi (physicalRayRepresentative σ).val (physicalRayRepresentative σ).property m

def physicalIdealRay (s : {I : Id // Supported I})  := physicalRay (primaryGenerator s.val)

variable (η : HeckeFamily.Character)

lemma physicalRowMonoid_eq_ray (C) (r) :
    physicalRowMonoid η C r=physicalRayRowMonoid η C (physicalIdealRay r.1) r.2 := by
  let s : PhysicalRayElement :=
    ⟨primaryGenerator r.1.val,(supported_span_primaryGenerator_iff r.1.val).mpr r.1.property⟩
  exact show rowCoefficient η C.Xi s.val s.property r.2=rowCoefficient η C.Xi (OAI.SevenEighths.ProbePhysical.physicalRayRepresentative (OAI.SevenEighths.ProbePhysical.physicalRay ↑s)).val (OAI.SevenEighths.ProbePhysical.physicalRayRepresentative (OAI.SevenEighths.ProbePhysical.physicalRay ↑s)).property r.2 by
      apply MonoidHom.ext
      intro n
      rw [rowCoefficient_apply,rowCoefficient_apply]
      have he : sexticReciprocityPhase s.val n=sexticReciprocityPhase (OAI.SevenEighths.ProbePhysical.physicalRayRepresentative (OAI.SevenEighths.ProbePhysical.physicalRay ↑s)).val n := by
        unfold sexticReciprocityPhase
        rw [QuadraticGaussRay.residue_eq_of_four_dvd_sub s.val (OAI.SevenEighths.ProbePhysical.physicalRayRepresentative (OAI.SevenEighths.ProbePhysical.physicalRay ↑s)).val (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ((physicalRayRepresentative_spec s).symm)))]
      grind

def physicalRayPeriodicBase (S : Finset Id)
    (hS : ∀P∈S,P.IsMaximal) (σ) (χ)  :=
  lowPeriodicBase η (calibrationForSet S hS) (calibrationForSet S hS).generator
    (calibrationLowData S hS) (physicalRayRepresentative σ).val
      (physicalRayRepresentative σ).property χ
