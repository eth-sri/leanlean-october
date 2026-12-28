module

public import OAI.NumberTheory.DirichletL.Detector.LowMellin

@[expose] public noncomputable section

namespace OAI

open MeasureTheory CompletedGauss

open scoped Classical ContDiff

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve CanonicalRowCompletion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (C : CalibrationData)

def lowAdditiveCoefficient (W1 : ℝ→ℂ) (Y : ℝ)
    (s : {I : Id // Supported I}) (m) (v : ℝ)  :=
  if ∀P∈C.excluded,¬P∣s.val then
    let a := primaryGenerator s.val
    let ha := supported_primaryGenerator_ne_zero s.val s.property
    let q : ℝ := Ideal.absNorm s.val
    (Y:ℂ)⁻¹*W1 (q/Y)*idealRowHom C.generator s.val/(C.tau*C.residueMonoid a)*
      (q/Y:ℝ) ^(-(1/2)+ v *Complex.I)*(Real.sqrt q:ℂ)⁻¹*sexticGauss a ha (-m)
  else 0

def lowPhysicalScale (X Y)  := elementNorm C.generator*X*Y

def lowRowMellinIntegrand (W0 W1 Ω : ℝ→ℂ)
    (X Y) (r : PhysicalRowIndex) (v : ℝ)  :=
  mellin W0 (v *Complex.I)*Ω (elementNorm r.2/lowPhysicalScale C X Y)*C.residueMonoid r.2*
    (elementNorm r.2/lowPhysicalScale C X Y:ℝ) ^(-(v *Complex.I))*
      lowAdditiveCoefficient C W1 Y r.1 r.2 v

lemma calibration_elementNorm_pos : 0<elementNorm C.generator := by
  unfold elementNorm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero))

lemma lowPhysicalScale_pos (X Y) (hX : 0<X) (hY : 0<Y) :
    0<lowPhysicalScale C X Y := mul_pos (mul_pos (calibration_elementNorm_pos C) hX) hY

lemma lowAdditiveCoefficient_outer_zero (W1) (Y)
    (s) (m) (v) (h : W1 (Ideal.absNorm s.val /Y)=0) :
    lowAdditiveCoefficient C W1 Y s m v=0 := by
  unfold lowAdditiveCoefficient
  grind

section
variable (W0 W1 Ω : ℝ→ℂ)

lemma lowRowMellinIntegrand_nonzero_form
    (X Y) (hY : 0<Y) (r) (v)
    (hc : ∀P∈C.excluded,¬P∣r.1.val) :
    lowRowMellinIntegrand C W0 W1 Ω X Y r v=
      (Y:ℂ)⁻¹*W1 (Ideal.absNorm r.1.val /Y)*idealRowHom C.generator r.1.val/
        (C.tau*C.residueMonoid (primaryGenerator r.1.val))*
          (Ideal.absNorm r.1.val /Y:ℝ) ^(-(1/2:ℂ))*
          (Real.sqrt (Ideal.absNorm r.1.val):ℂ)⁻¹*
          sexticGauss (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2)*
          Ω (elementNorm r.2/lowPhysicalScale C X Y)*C.residueMonoid r.2 *
        ((elementNorm r.2/lowPhysicalScale C X Y:ℝ) ^(-(v *Complex.I))*
          (Ideal.absNorm r.1.val /Y:ℝ) ^(v *Complex.I)*mellin W0 (v *Complex.I)) := by
  unfold lowRowMellinIntegrand lowAdditiveCoefficient
  rw [ite_eq_left hc]
  dsimp only
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1)) hY).ne')]
  ring

lemma lowRowMellinIntegrand_integrable
    (a0 b0) (ha0 : 0<a0) (hW0 : Function.support W0⊆Set.Icc a0 b0)
    (hWs : ContDiff ℝ ∞ W0) (hΩ : Ω 0=0) (X Y) (hX : 0<X) (hY : 0<Y)
    (r) : Integrable (lowRowMellinIntegrand C W0 W1 Ω X Y r) := by
  by_cases hm : r.2=0
  · rw [show lowRowMellinIntegrand C W0 W1 Ω X Y r=0 by
        funext v
        simp [lowRowMellinIntegrand,hm,elementNorm,hΩ]]
    simp
  by_cases hc : ∀P∈C.excluded,¬P∣r.1.val
  · change Integrable (fun v=>lowRowMellinIntegrand C W0 W1 Ω X Y r v)
    simp_rw [lowRowMellinIntegrand_nonzero_form C W0 W1 Ω X Y hY r _ hc]
    exact (low_mellin_ratio_integrable W0 a0 b0 ha0 hW0 hWs _ _
      (div_pos (by
          unfold elementNorm
          exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hm))) (lowPhysicalScale_pos C X Y hX hY)) (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1)) hY)).const_mul _
  · rw [show lowRowMellinIntegrand C W0 W1 Ω X Y r=0 by
        funext v
        simp [lowRowMellinIntegrand,lowAdditiveCoefficient,hc]]
    simp

end

theorem physicalRowWeight_low_mellin (W0 W1)
    (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y) (hX : 0<X) (hY : 0<Y) (r) :
    physicalRowWeight C W0 W1 X Y r=
      (Real.sqrt (lowPhysicalScale C X Y):ℂ)⁻¹*(1/(2*Real.pi))*
        ∫v : ℝ,lowRowMellinIntegrand C W0 W1 (lowOuterCutoff (a0*a1) (max 1 (b0*b1))) X Y r v := by
  let Ω := lowOuterCutoff (a0*a1) (max 1 (b0*b1))
  by_cases hm : r.2=0
  · simp [physicalRowWeight,lowRowMellinIntegrand,hm,elementNorm,show W0 0=0 by
        by_contra hh
        linarith [(hW0 hh).1],show Ω 0=0 from lowOuterCutoff_small _ _ (mul_pos ha0 ha1) 0 (by positivity),Ω]
  by_cases hc : ∀P∈C.excluded,¬P∣r.1.val
  · rw [physicalRowWeight_insert_cutoff C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y hY r]
    unfold physicalRowWeight lowRowMellinIntegrand lowAdditiveCoefficient lowPhysicalScale
    dsimp only
    simp only [ite_eq_left hc]
    calc
      _ = Ω (elementNorm r.2/(elementNorm C.generator*X*Y))*(Y:ℂ)⁻¹*
        W1 (Ideal.absNorm r.1.val /Y)*idealRowHom C.generator r.1.val*
        (C.tau*C.residueMonoid (primaryGenerator r.1.val))⁻¹*C.residueMonoid r.2*
        (Real.sqrt (Ideal.absNorm r.1.val):ℂ)⁻¹*
        sexticGauss (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2) *
        ((Real.sqrt (elementNorm C.generator* Ideal.absNorm r.1.val *X):ℂ)⁻¹*
          W0 (elementNorm r.2/(elementNorm C.generator* Ideal.absNorm r.1.val *X))) := by grind
      _ = _ := by
        rw [physical_radial_low_mellin W0 a0 b0 ha0 hW0 hWs
              (elementNorm C.generator) (Ideal.absNorm r.1.val) X Y (elementNorm r.2)
              (calibration_elementNorm_pos C) (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1)) hX hY (by
                  unfold elementNorm
                  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hm)))]
        repeat rw [←integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun v=>by ring)
  · simp [physicalRowWeight,lowRowMellinIntegrand,lowAdditiveCoefficient,hc]

section
variable (s : {I : Id // Supported I})

def lowArithmeticCoefficient  :=
  if ∀P∈C.excluded,¬P∣s.val then
    idealRowHom C.generator s.val/(C.tau*C.residueMonoid (primaryGenerator s.val))
  else 0

lemma lowArithmeticCoefficient_norm :
    ‖lowArithmeticCoefficient C s‖≤‖C.tau‖⁻¹ := by
  unfold lowArithmeticCoefficient
  split_ifs
  · simp only [div_eq_mul_inv,mul_inv_rev,norm_mul,norm_inv]
    have hi := show ‖(C.residueMonoid (primaryGenerator s.val))⁻¹‖≤1 by
        let : Finite (O ⧸ Ideal.span {C.generator}) := Ring.HasFiniteQuotients.finiteQuotient
          (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero)
        let : Fintype (O ⧸ Ideal.span {C.generator}) := Fintype.ofFinite _
        change ‖(C.residue (Ideal.Quotient.mk (Ideal.span {C.generator}) (primaryGenerator s.val)))⁻¹‖≤1
        simpa only [MulChar.inv_apply_eq_inv'] using
          FiniteRayExpansion.norm_char_le_one C.residue⁻¹ (Ideal.Quotient.mk (Ideal.span {C.generator}) (primaryGenerator s.val))
    rw [norm_inv] at hi
    have hh := (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) (idealRowHom_norm C.generator s.val)).trans hi
    simpa only [mul_assoc] using mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg C.tau)) hh
  · simp

end

lemma lowAdditiveCoefficient_eq (W1) (Y)
    (s) (m) (v) :
    lowAdditiveCoefficient C W1 Y s m v=
      (Y:ℂ)⁻¹*W1 (Ideal.absNorm s.val /Y)*lowArithmeticCoefficient C s*
        (Ideal.absNorm s.val /Y:ℝ) ^(-(1/2)+ v *Complex.I)*
          (Real.sqrt (Ideal.absNorm s.val):ℂ)⁻¹*
            sexticGauss (primaryGenerator s.val) (supported_primaryGenerator_ne_zero s.val s.property) (-m) := by
  unfold lowAdditiveCoefficient lowArithmeticCoefficient
  grind
