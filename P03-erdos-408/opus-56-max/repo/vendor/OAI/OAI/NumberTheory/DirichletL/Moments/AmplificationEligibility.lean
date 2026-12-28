module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationEnergy
public import OAI.NumberTheory.DirichletL.Moments.AmplificationMask
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationMask

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAmplificationEligibility

local notation "O" => ActualEisensteinCubic.O

variable (R s : Ideal O) (h : O)

def exclusionIdeal  := R*s*Ideal.span {h}

variable (p : O)

def eligible  := ¬Ideal.span {p}∣exclusionIdeal R s h

theorem eligible_not_dvd_row (he : eligible R s h p) : ¬p∣h := by
  intro hd
  apply he
  exact (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr hd)).trans
    (dvd_mul_left (Ideal.span {h}) (R*s))
