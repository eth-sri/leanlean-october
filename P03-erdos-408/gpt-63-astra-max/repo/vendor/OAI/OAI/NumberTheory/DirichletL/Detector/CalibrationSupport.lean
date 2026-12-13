module

public import OAI.NumberTheory.DirichletL.Detector.CalibrationFourier
public import OAI.NumberTheory.DirichletL.Detector.PhysicalAnalytic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic

variable (S : EisIdeals) (hS : ∀ P ∈ S, P.IsMaximal) (a : Eis)

theorem calibrationForSet_coprime_iff : IsCoprime (calibrationForSet S hS).generator a ↔ ∀ P ∈ S, a ∉ P := by
  rw [← Ideal.isCoprime_span_singleton_iff, calibrationForSet_span, IsCoprime.prod_left_iff]
  constructor
  · intro h P hP
    let := hS P hP
    exact SixthPowerAverage.prime_coprime_span_iff P a |>.mp <| h P hP
  · intro h P hP
    let := hS P hP
    exact SixthPowerAverage.prime_coprime_span_iff P a |>.mpr <| h P hP

theorem calibrationForSet_coprime_of_excluded
    (hmask : ∀ P ∈ S, ¬P ∣ ⟮a⟯) :
    IsCoprime (calibrationForSet S hS).generator a := by
  apply calibrationForSet_coprime_iff S hS a |>.mpr
  intro P hP ha
  apply hmask P hP
  exact Ideal.dvd_iff_le.mpr <| Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ha

end OAI.SevenEighths.ProbePhysical
