module

public import OAI.NumberTheory.DirichletL.Detector.RadialSpectral
public import OAI.NumberTheory.DirichletL.Detector.Transformed

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical ContDiff
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve

variable (η : HeckeFamily.Character) (C : CalibrationData) (S : EisIdeals)
  (hS : ∀P∈S,P.IsMaximal) (hSne : S.Nonempty) (D : EisIdeal) (W0 : 𝒮ℂ) (W1 : ℝ→ℂ)

def radialMellinPhysicalProbe (X Y Z σ : ℝ) : ℂ :=
  (Y:ℂ)⁻¹*∑'s : {I : EisIdeal // Supported I},
    if ∀P∈C.excluded,¬P∣s.val then
      let a := primaryGenerator s.val
      let has := supported_span_primaryGenerator_iff s.val |>.mpr s.property
      let qs : ℝ := Ideal.absNorm s.val
      W1 (qs/Y)*CanonicalRowCompletion.idealRowHom C.generator s.val /
        (C.tau*C.residueMonoid a*(Real.sqrt <| elementNorm C.generator*qs*X:ℂ))*
      verticalIntegral 4 (fun t=>(Real.sqrt qs:ℂ)⁻¹*((Z:ℂ)^t*Complex.exp (t^2))*
        ∑'p : EisIdeal×EisIdeal,radialMellinSpectralTerm η C C.excluded D a has W0
          (elementNorm C.generator*qs*X) σ t p.1 p.2)
    else 0

include hSne in
theorem markedPhysicalProbe_eq_radial_mellin
    (a b : ℝ) (ha : 0<a) (hW : Function.support W0⊆Set.Icc a b)
    (X Y Z σ : ℝ) (hX : 0<X) (hZ : 0<Z) (hσ : 1<σ) :
    markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z=
      radialMellinPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z σ := by
  rw [markedPhysicalProbe_eq_poisson η (calibrationForSet S hS) D W0 W1 (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW) (W0.smooth (⊤:ℕ∞)) X Y Z hX hZ]
  unfold poissonPhysicalProbe radialMellinPhysicalProbe
  congr 1
  apply tsum_congr
  intro s
  split_ifs with hs
  · dsimp only
    congr 1
    unfold verticalIntegral
    congr 1
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    congr 1
    apply tsum_congr
    intro p
    have hcs : IsCoprime (calibrationForSet S hS).generator <| primaryGenerator s.val := by
      apply calibrationForSet_coprime_of_excluded S hS
      rw [primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property) |>.1]
      simpa only [calibrationForSet_excluded] using hs
    simpa only [calibrationForSet_excluded] using transformedSpectralTerm_radial_mellin η S hS hSne D
      (primaryGenerator s.val) (supported_span_primaryGenerator_iff s.val |>.mpr s.property) hcs
      W0 a b ha hW _ σ (mul_pos (mul_pos (elementNorm_pos _ (calibrationForSet S hS).generator_ne_zero)
          <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr s.property.1) hX) hσ _ p.1 p.2
  · rfl

end OAI.SevenEighths.ProbePhysical
