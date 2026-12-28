module

public import OAI.NumberTheory.DirichletL.Detector.RawSourceIntegral
public import OAI.NumberTheory.DirichletL.Detector.SixthSeries

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary HeckeInverseAmplification CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

variable (η : HeckeFamily.Character) (S : Finset (Ideal O))

def sourceRowSeries
    (C : CalibrationData) (D) (x w z)  :=
  ∑'u : FreeRow,star (C.residueMonoid u.val)*frequencyWeight z ⟨u.val,u.property.1⟩*
    markedIdealHighSeries S D η u.val x w z

variable (hS : ∀P∈S,P.IsMaximal)

def sourceTripleIntegral (D) (W0 W1) (X Y Z)  :=
  (1/(2*Real.pi):ℝ) ^3*∫p : HeightSpace,
    sourceMellinWeight W0 W1 X Y Z (3 +p.1.1*Complex.I)
      (3 +p.2*Complex.I) (2 +p.1.2*Complex.I)*
    sourceRowSeries η S (calibrationForSet S hS) D (3 +p.1.1*Complex.I)
      (3 +p.2*Complex.I) (2 +p.1.2*Complex.I) ∂heightMeasure

theorem markedPhysicalProbe_eq_source_triple (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) (hSne : S.Nonempty) (D) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z=
      sourceTripleIntegral η S hS D W0 W1 X Y Z := by
  rw [show markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z= rawSourceTripleIntegral η S hS D W0 W1 X Y Z by
      rw [show markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z= rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z by
          rw [show markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z= nestedMellinPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z 2 3 by
              rw [show markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z= radialMellinPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z 2 by
                  rw [markedPhysicalProbe_eq_poisson η (calibrationForSet S hS) D W0 W1 (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW0) (W0.smooth (⊤:ℕ∞)) X Y Z hX hZ]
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
                    have hcs : IsCoprime (calibrationForSet S hS).generator (OAI.CompletedGauss.primaryGenerator s.val) := by
                      apply calibrationForSet_coprime_of_excluded S hS
                      rw [(OAI.CompletedGauss.primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1]
                      simpa only [calibrationForSet_excluded] using hs
                    simpa only [calibrationForSet_excluded] using transformedSpectralTerm_radial_mellin η S hS hSne D
                      (OAI.CompletedGauss.primaryGenerator s.val) ((supported_span_primaryGenerator_iff s.val).mpr s.property) hcs
                      W0 a0 b0 ha0 hW0 _ 2 (mul_pos (mul_pos (elementNorm_pos _ (calibrationForSet S hS).generator_ne_zero)
                            (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr s.property.1))) hX) (by norm_num) _ p.1 p.2
                  · rfl]
              unfold radialMellinPhysicalProbe nestedMellinPhysicalProbe
              rw [←tsum_mul_left]
              apply tsum_congr
              intro s
              split_ifs with hs
              · dsimp only
                rw [verticalIntegral_mul_const,verticalIntegral_mul_const,
                  ←outer_source_scaled_inverse W1 a1 b1 ha1 hW1 3 (Ideal.absNorm s.val) Y
                    (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr s.property.1)) hY]
                ring
              simp,nestedMellinPhysicalProbe_eq_raw]
          grind [rawNestedPhysicalProbe_eq_integral]]
      grind [rawPhysicalTotalIntegral_eq_triple]]
  unfold rawSourceTripleIntegral sourceTripleIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  congr 1
  unfold sourceRowSeries
  exact rawArithmeticSeries_eq_sixth_high S hS hpS hbad D η
    (3+p.1.1*Complex.I) (3+p.2*Complex.I) (2+p.1.2*Complex.I)
    (by simp)
    (by norm_num [Complex.add_re,Complex.mul_re])
    (by simp)
