module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CubicEisenstein GaussianShiftedPartition CanonicalRowCompletion

local notation "O" => ActualEisensteinCubic.O

section
variable (C : CalibrationData) (A : O)

def calibratedNumerator (m)  :=
  C.residueMonoid m * idealRowHom m (Ideal.span {A})

lemma calibratedNumerator_congr (m n)
    (h : m-n ∈ Ideal.span {C.generator*A}) :
    calibratedNumerator C A m = calibratedNumerator C A n := by
  have hd := Ideal.mem_span_singleton.mp h
  unfold calibratedNumerator CalibrationData.residueMonoid
  simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, show Ideal.Quotient.mk (Ideal.span {C.generator}) m = Ideal.Quotient.mk (Ideal.span {C.generator}) n by
        apply Ideal.Quotient.eq.mpr
        exact Ideal.mem_span_singleton.mpr ((dvd_mul_right C.generator A).trans hd), idealRowHom_congr_mod (Ideal.span {A}) m n (Ideal.mem_span_singleton.mpr ((dvd_mul_left A C.generator).trans hd))]

def calibratedQuotient
    (m)  :=
  calibratedNumerator C A (representative (C.generator*A) m)

lemma calibratedQuotient_mk (m) :
    calibratedQuotient C A (Ideal.Quotient.mk _ m) = calibratedNumerator C A m := by
  apply calibratedNumerator_congr
  exact Ideal.Quotient.eq.mp (representative_spec _ _)

end

section
variable (s : O)

def outerQuotient (d)  :=
  idealRowHom (representative s d) (Ideal.span {s})

lemma rawFourier_outer (hs : s≠0) (h : O) :
    rawFourier s hs (outerQuotient s) h = sexticGauss s hs h := rfl

end

variable (C : CalibrationData) (A s : O) (hA : A≠0)

def actualCongruenceCoefficient (H)  :=
  congruenceCoefficient (C.generator*A) s (mul_ne_zero C.generator_ne_zero hA)
    (calibratedQuotient C A) (outerQuotient s) H

variable (hs : s≠0) (H : O)

def actualPhysicalFourier  :=
  ∑' m : O ⧸ Ideal.span { C.generator*A *s},
    calibratedNumerator C A (representative (C.generator*A *s) m) *
    sexticGauss s hs (-representative (C.generator*A *s) m) *
    quotientTrace (C.generator*A *s) (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
      (Ideal.Quotient.mk _ H*m)

theorem actualPhysicalFourier_eq :
    actualPhysicalFourier C A s hA hs H =
      Ideal.absNorm (Ideal.span {s}) * actualCongruenceCoefficient C A s hA H := by
  unfold actualCongruenceCoefficient
  rw [← fullFourier_eq_congruence (C.generator*A) s (mul_ne_zero C.generator_ne_zero hA) hs]
  unfold actualPhysicalFourier fullFourier
  apply tsum_congr
  intro m
  rw [rawFourier_outer, show conductorReduction (C.generator*A) s m = Ideal.Quotient.mk (Ideal.span {C.generator*A}) (representative (C.generator*A *s) m) by
      conv_lhs => rw [← representative_spec (C.generator*A *s) m]
      rfl, calibratedQuotient_mk]
