module

public import OAI.NumberTheory.DirichletL.Inversion.FirstGlobalCaps
public import OAI.NumberTheory.DirichletL.Descent.FirstLiveNorms
public import OAI.NumberTheory.DirichletL.Descent.FirstFullRapidTail

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic InverseFirstGlobalCaps InverseSecondSourceBlocks

open ConcreteTraceCRT (eisEmbedding)

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[DecidableEq ι]

def firstDyadicExponent (Z x) :=dyadicExponent Z (dyadIndex x)

theorem first_dyadic_bounds (Z eta x)(hZ:1<Z)(hbin:2≤Z^eta)(hx:1≤x):
    0≤firstDyadicExponent Z x ∧ Z^firstDyadicExponent Z x≤x ∧ x≤Z^(firstDyadicExponent Z x+eta) :=by
  have hd:=dyadIndex_bounds x hx
  refine ⟨?_,dyad_power_bounds Z eta x hZ hbin (dyadIndex x) ⟨hd.1,hd.2.le⟩⟩
  apply (Real.rpow_le_rpow_left_iff hZ).mp
  rw [Real.rpow_zero,firstDyadicExponent,rpow_dyadicExponent Z hZ]
  exact one_le_pow₀ (by norm_num)

variable (p : ι→O) (b : CubeCoordinates ι) (C : Finset ι)

def firstDyadicRadius (D)
    (Z M r ell V eta tau) :=
  Z^(firstPhysicalHeight M r ell V (firstDyadicExponent Z (primeProductNorm p D))
    (firstDyadicExponent Z (primeProductNorm p C))
    (firstDyadicExponent Z (‖eisEmbedding (jLabel p b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit)‖^2))+12*eta+tau)

def firstDyadicPhysicalCutoff(I)
    (Z M r ell V eta tau)(D) :=
  childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit I)
    (firstDyadicRadius p b C D Z M r ell V eta tau)
