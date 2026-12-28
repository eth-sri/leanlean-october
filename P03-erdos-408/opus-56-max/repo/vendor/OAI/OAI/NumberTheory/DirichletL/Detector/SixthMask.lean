module

public import OAI.NumberTheory.DirichletL.Detector.SixthDecomposition
public import OAI.NumberTheory.DirichletL.Detector.SpectralSupport

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ConcretePrimeRowBridge CubicEisenstein HeckeInverseAmplification

local notation "O" => ActualEisensteinCubic.O

section
variable (S : Finset (Ideal O)) (hS : ∀P∈S,P.IsMaximal)

lemma calibration_sixth_ideal_mask
    (L : Ideal O) :
    (calibrationForSet S hS).residueMonoid (idealGenerator L)^6=
      if ∀P∈S,¬P∣L then 1 else 0 := by
  by_cases hL : ∀P∈S,¬P∣L
  · rw [ite_eq_left hL]
    apply calibrationForSet_residue_sixth
    apply calibrationForSet_coprime_of_excluded
    simpa only [span_idealGenerator] using hL
  · rw [ite_eq_right hL]
    have hz : (calibrationForSet S hS).residueMonoid (idealGenerator L)=0 := by
      by_contra hn
      apply hL
      intro P hP hd
      apply ((calibrationForSet_coprime_iff S hS (idealGenerator L)).mp ((isUnit_quotient_span_iff (calibrationForSet S hS).generator (idealGenerator L)).mp ((calibrationForSet S hS).residue.apply_ne_zero_iff.mp hn))) P hP
      apply Ideal.dvd_iff_le.mp hd
      have hm : idealGenerator L∈Ideal.span ({idealGenerator L}) := by simp
      rwa [span_idealGenerator L] at hm
    grind

lemma calibration_sixth_frequency_mask
    (u) (L : Ideal O) :
    star ((calibrationForSet S hS).residueMonoid (u*idealGenerator L^6))=
      star ((calibrationForSet S hS).residueMonoid u)* if ∀P∈S,¬P∣L then 1 else 0 := by
  grind [calibration_sixth_ideal_mask]

end

lemma sixthFrequencyWeight (p) (z) :
    frequencyWeight z (sixthFrequencyEquiv p)=
      frequencyWeight z ⟨p.1.val,p.1.property.1⟩*fullIdealWeight (6*z) p.2.val := by
  have hu : 0<elementNorm p.1.val := elementNorm_pos _ p.1.property.1
  have hl : 0<(Ideal.absNorm p.2.val:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr p.2.property)
  have hn : elementNorm (sixthFrequencyEquiv p).val=
      elementNorm p.1.val*(Ideal.absNorm p.2.val:ℝ)^6 := by
    unfold elementNorm
    exact_mod_cast rowMap_norm p
  simp only [frequencyWeight,fullIdealWeight,ite_eq_right p.2.property,hn,Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg hu.le (pow_nonneg hl.le 6)]
  congr 1
  have he := Complex.cpow_mul_ofReal_nonneg hl.le 6 (-z)
  simp only [Real.rpow_ofNat,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_natCast] at he
  simp only [Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [←he]
  congr 1
  ring
