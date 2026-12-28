module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalCRT
public import OAI.NumberTheory.DirichletL.CubicSieve.Gauss
public import OAI.NumberTheory.DirichletL.Detector.PairPhase

public section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss ConcreteTraceCRT GaussianShiftedPartition CenteredMomentCommonSupport CenteredMomentFourier

local notation "O" => ActualEisensteinCubic.O

variable (I : Ideal O) (hI : CubicSieve.Admissible I)

lemma gaussTwo_eq_elementFourier :
    gaussTwo I hI.2 =
      elementFourier (primaryGenerator I) hI.2 (CubicSieve.cubicRow I) 1 /
        ‖eisEmbedding (primaryGenerator I)‖ := by
  let := finite_quotient_span hI.2
  let : Fintype (Residue (primaryGenerator I)) := Fintype.ofFinite _
  rw [CubicSieve.gaussTwo_eq_gaussSum I hI]
  unfold gaussSum elementFourier
  rw [tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hc := CubicSieve.principalCubicCharacter_mk I hI (representative (primaryGenerator I) x)
  rw [representative_spec] at hc
  rw [hc]
  simp only [map_one, one_mul]
  rfl

lemma residueGauss_principalCubicCharacter
    [Fintype (Residue (primaryGenerator I))] :
    residueGauss (primaryGenerator I) hI.2 (CubicSieve.principalCubicCharacter I hI) 1 =
      elementFourier (primaryGenerator I) hI.2 (CubicSieve.cubicRow I) 1 := by
  simp only [residueGauss, elementFourier, tsum_fintype, map_one, one_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hc := CubicSieve.principalCubicCharacter_mk I hI (representative (primaryGenerator I) x)
  rw [representative_spec] at hc
  grind
