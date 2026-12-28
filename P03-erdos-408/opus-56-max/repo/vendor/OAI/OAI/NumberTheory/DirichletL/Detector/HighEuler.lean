module

public import OAI.NumberTheory.DirichletL.Detector.HighValuations
public import OAI.NumberTheory.DirichletL.Detector.EulerFinsupp
public import OAI.NumberTheory.DirichletL.Detector.IdealLocalEuler

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ActualEisensteinCubic

local notation "Id" => Ideal O

lemma bareIdealHighSummand_support (η) (u) (x w z)
    (I J K L) (h : bareIdealHighSummand η u x w z I J K L≠0) :
    highSupport I J K L := by
  by_contra hn
  apply h
  unfold highSupport at hn
  simp only [bareIdealHighSummand,bareIdealHighCoefficient,dite_eq_right hn,zero_mul]
