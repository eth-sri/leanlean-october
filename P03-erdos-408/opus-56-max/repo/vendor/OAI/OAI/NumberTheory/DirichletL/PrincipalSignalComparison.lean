module

public import OAI.NumberTheory.DirichletL.PrincipalSlotEstimate
public import OAI.NumberTheory.DirichletL.PrincipalMellinResidues
public import OAI.NumberTheory.DirichletL.Hecke.SignalBounds
public import OAI.NumberTheory.DirichletL.Detector.SourceExclusions
public import OAI.NumberTheory.DirichletL.Detector.CompensationActual
public import OAI.NumberTheory.DirichletL.Detector.Basic

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.PrincipalSignalComparison

open HeckeFamily PrincipalSlotEstimate ProbeEuler ProbeLocal Continuation HeckeSignal

theorem raw_inverse_ae_reciprocal (χ) (a : ℝ) :
    (fun t : ℝ => (LFunction χ (a +t*I))⁻¹) =ᵐ[volume]
      fun t => HeckeReciprocal.reciprocal χ (a +t*I) := by
  filter_upwards [Measure.ae_ne volume 0] with t ht
  apply (HeckeReciprocal.reciprocal_eq_inv χ ?_ ?_).symm
  · intro h
    exact ht (by simpa using congrArg Complex.im h)
  · intro h
    exact ht (by simpa using congrArg Complex.im h)

variable {κ ι : Type*}

def slotMass (T : κ → Finset ι) (w : κ → ι → ℝ) (j)  := ∑ p ∈ T j, w j p

section
variable (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ) (s : ℂ)

def slotProduct  :=
  ∏ j ∈ S, ∑ p ∈ T j, w j p * principalSlot (Q j p) (A j p) (η j p) s

def slotRatio  :=
  slotProduct S T w Q A η s / PrincipalSlotEstimate.principalScalar S (slotMass T w)

end

structure SlotBounds (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ)
    (A η : κ → ι → ℂ) (P : ℝ) : Prop where
  lower : 480 ≤ P
  small : 1440 * P ^ (-(7/8 : ℝ)) ≤ 1
  weight_nonneg : ∀ j ∈ S, ∀ p ∈ T j, 0 ≤ w j p
  norm_lower : ∀ j ∈ S, ∀ p ∈ T j, P ≤ Q j p
  phase_bound : ∀ j ∈ S, ∀ p ∈ T j, ‖A j p‖ ≤ 1
  target_unit : ∀ j ∈ S, ∀ p ∈ T j, ‖η j p‖ = 1
  mass_pos : ∀ j ∈ S, 0 < slotMass T w j

section
variable (S : Finset κ)

def slotErrorConstant : ℝ := S.card * 2 ^ S.card * 1440

section
variable (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ) {P : ℝ} (h : SlotBounds S T w Q A η P) {s : ℂ} (hs : 7/8 ≤ s.re)
include h hs

theorem slotRatio_error :
    ‖slotRatio S T w Q A η s - 1‖ ≤ slotErrorConstant S * P ^ (-(7/8 : ℝ)) := by
  change ‖(∏ j ∈ S, ∑ p ∈ T j, (w j p : ℂ) * principalSlot (Q j p) (A j p) (η j p) s) /
    PrincipalSlotEstimate.principalScalar S (fun j => ∑ p ∈ T j, w j p) - 1‖ ≤ _
  simpa only [slotErrorConstant, mul_assoc] using
    weighted_principal_product_error_linear S T w Q A η s P h.lower hs h.small
      h.weight_nonneg h.norm_lower h.phase_bound h.target_unit h.mass_pos

theorem slotRatio_bound :
    ‖slotRatio S T w Q A η s‖ ≤ 1 + slotErrorConstant S * P ^ (-(7/8 : ℝ)) := by
  have hn := norm_add_le (slotRatio S T w Q A η s - 1) 1
  rw [sub_add_cancel, norm_one] at hn
  linarith [slotRatio_error S T w Q A η h hs]

end

end

theorem principalSlot_differentiableAt {Q } {A η s }
    (hQ : 480 ≤ Q) (hA : ‖A‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hs : 7/8 ≤ s.re) :
    DifferentiableAt ℂ (principalSlot Q A η) s := by
  have hQ0 : 0 < Q := by linarith
  have hQslit : (Q : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.mpr hQ0
  have hg := show ‖coordV Q (1 / 6)‖ ≤ 1 / 2 ∧ ‖coordW Q 1 1‖ ≤ 1 / 2 ∧ ‖coordD Q η 1 s‖ ≤ 1 / 2 by
      have hQ0 : 0 < Q := by linarith
      have hQ4 : 4 ≤ Q := by linarith
      have hV : ‖coordV Q (1 / 6)‖ ≤ 1 / 2 := by
        rw [coordV_norm Q hQ0]
        norm_num
        exact rpow_le_half Q (-1) hQ4 (by norm_num)
      refine ⟨hV, ?_, ?_⟩
      · rwa [show coordW Q 1 1 = (Q : ℂ)⁻¹ by simp [coordW, Complex.cpow_neg_one], ← principal_V]
      · exact (coordD_norm_le Q hQ0 η 1 s hη (by simp)).trans
          (rpow_le_half Q (-s.re) hQ4 (by linarith))
  have hD := one_sub_ne_zero_of_norm_le_half _ hg.2.2
  have hR : 1-coordR Q A s (1/6) ≠ 0 := by
    apply one_sub_ne_zero_of_norm_le_half
    apply (coordR_norm_le Q hQ0 A s (1/6) hA).trans
    apply rpow_le_half Q _ (by linarith)
    norm_num
    linarith
  have hr := coordR_differentiable Q hQ0 A (1/6)
  have hd := coordD_differentiable Q hQ0 η 1
  have hk := coordK_differentiable Q hQ0 η 1
  have hp : DifferentiableAt ℂ (principalMarked Q A η) s := by
    unfold principalMarked markedFactor
    fun_prop
  have hb : Differentiable ℂ (fun s : ℂ => star η * (Q : ℂ)^s) :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hQ0.ne'))).const_mul _
  have hrep : DifferentiableAt ℂ (principalReplacement Q A η) s := by
    unfold principalReplacement compensatedReplacement
    fun_prop
  exact hrep.div (unramifiedClosed_differentiableAt Q hQ0 A η 1 s 1 (1/6) hR (one_sub_ne_zero_of_norm_le_half _ hg.1) hD)
    (principal_correction_ne_zero hQ hA hη hs)

theorem slotRatio_continuous_line (S : Finset κ) (T : κ → Finset ι)
    (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ) {P }
    (h : SlotBounds S T w Q A η P) {a : ℝ} (ha : 7/8 ≤ a) :
    Continuous (fun t : ℝ => slotRatio S T w Q A η ((a : ℂ)+t*I)) := by
  have hc (j : κ) (hj : j ∈ S) (p : ι) (hp : p ∈ T j) :
      Continuous (fun t : ℝ => principalSlot (Q j p) (A j p) (η j p) (a+t*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (principalSlot_differentiableAt (h.lower.trans (h.norm_lower j hj p hp))
      (h.phase_bound j hj p hp) (h.target_unit j hj p hp).le
      (by simpa using ha)).continuousAt.comp (by fun_prop)
  unfold slotRatio slotProduct
  fun_prop

section
variable (χ : Character) (H : ℂ → ℂ) (a Z : ℝ)

section
variable (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)

def slotResidue  :=
  1/(2*Real.pi) * ∫ t : ℝ,
    Z ^(a +t*I -11/16) * Complex.exp ((a +t*I -5/6)^2) *
      H (a +t*I) / LFunction χ (a +t*I) *
        slotRatio S T w Q A η (a +t*I)

theorem slotResidue_eq_reciprocal :
    slotResidue χ H a Z S T w Q A η = 1/(2*Real.pi) * ∫ t : ℝ,
      gaussianContourIntegrand (quotient χ H) (-11/16) Z (a +t*I) *
        slotRatio S T w Q A η (a +t*I) := by
  unfold slotResidue
  congr 1
  apply integral_congr_ae
  filter_upwards [raw_inverse_ae_reciprocal χ a] with t ht
  simp only [gaussianContourIntegrand, quotient, div_eq_mul_inv]
  rw [ht]
  push_cast
  ring_nf

end

def kernel (t : ℝ)  :=
  gaussianContourIntegrand (quotient χ H) (-11/16) Z (a +t*I)

end

def kernelEnvelope (a C Z)  :=
  Z^(a-11/16) * Real.exp ((a-5/6)^2) * (3/2 *C)

section
variable (χ : Character) (H : ℂ → ℂ)

theorem kernel_norm_bound
    (hb : ∀ s, 7/8 < s.re → ‖H s-1‖ ≤ 1/2)
    {a C Z } (ha : 7/8 < a) (ha2 : a ≤ 2) (hC : 0 ≤ C) (hZ : 0 < Z)
    (hR : ∀ s, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2))
    (t) : ‖kernel χ H a Z t‖ ≤ kernelEnvelope a C Z * polynomialGaussian 2 t := by
  have hq := HeckeSignalShift.quotient_polynomial_bound χ H hb 2 ha hC
    (fun s hs _ => hR s hs) (s := a+t*I) (by simpa using And.intro (le_refl a) ha2)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hq
  unfold kernel
  rw [norm_gaussianContourIntegrand _ _ _ _ hZ]
  calc
    _ ≤ Z^(a+ -11/16)*Real.exp ((a-5/6)^2) *
        (3/2 *C *(1+|t|^2))*Real.exp (- t^2) := by gcongr
    _ = _ := by unfold kernelEnvelope polynomialGaussian; ring_nf

section
variable (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re}) (hb : ∀ s : ℂ, 7/8 < s.re → ‖H s-1‖ ≤ 1/2) {a : ℝ}
include hH hb

theorem kernel_integrable {C Z } (ha : 7/8 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (hC : 0 ≤ C) (hZ : 0 < Z)
    (hR : ∀ s, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2)) :
    Integrable (kernel χ H a Z) :=
  ((polynomialGaussian_integrable 2).const_mul (kernelEnvelope a C Z)).mono'
    ((gaussianContourIntegrand_differentiableOn
            (HeckeSignalShift.quotient_holomorphic χ H hH ha hβ) (-11/16) hZ).continuousOn.comp_continuous (by fun_prop)
        (by intro t; simpa using And.intro (le_refl a) ha2)).aestronglyMeasurable
    (ae_of_all _ (kernel_norm_bound χ H hb ha ha2 hC hZ hR))

theorem slotResidue_bound_of_reciprocal_bound {C } (ha : 7/8 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (hC : 0 ≤ C)
    (hR : ∀ s, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2))
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    {P Z } (h : SlotBounds S T w Q A η P) (hZ : 1 ≤ Z) :
    Integrable (fun t => kernel χ H a Z t * slotRatio S T w Q A η ((a : ℂ)+t*I)) ∧
      ‖slotResidue χ H a Z S T w Q A η - signal χ H (-11/16) Z‖ ≤
        HeckeSignalShift.infinityConstant a C 2 * slotErrorConstant S *
          Z^(a-11/16) * P^(-(7/8 : ℝ)) := by
  have hZ0 : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith [h.lower]
  have hg := kernel_integrable χ H hH hb ha ha2 hβ hC hZ0 hR
  have hbound (t : ℝ) := slotRatio_bound S T w Q A η h
    (s := (a : ℂ)+t*I) (by simpa using ha.le)
  have hint := hg.mul_bdd (slotRatio_continuous_line S T w Q A η h ha.le).aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨hint, ?_⟩
  have herror (t : ℝ) := slotRatio_error S T w Q A η h
    (s := (a : ℂ)+t*I) (by simpa using ha.le)
  rw [show slotResidue χ H a Z S T w Q A η - signal χ H (-11/16) Z = (1/(2*Real.pi) : ℂ) * ∫ t : ℝ, kernel χ H a Z t * (slotRatio S T w Q A η ((a : ℂ)+t*I) - 1) by
      rw [slotResidue_eq_reciprocal,
        HeckeSignalBounds.contour_shift_left χ H hH hb (-11/16) a ha ha2 hβ hZ,
        ← mul_sub]
      change (1/(2*Real.pi) : ℂ) *
        ((∫ t : ℝ, kernel χ H a Z t * slotRatio S T w Q A η ((a : ℂ)+t*I)) -
          ∫ t : ℝ, kernel χ H a Z t) = _
      rw [← integral_sub hint hg]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      ring_nf, norm_mul]
  have he0 : 0 ≤ slotErrorConstant S * P^(-(7/8 : ℝ)) := by
    unfold slotErrorConstant
    positivity
  have hbnd (t : ℝ) :
      ‖kernel χ H a Z t * (slotRatio S T w Q A η ((a : ℂ)+t*I)-1)‖ ≤
        kernelEnvelope a C Z * (slotErrorConstant S * P^(-(7/8 : ℝ))) *
          polynomialGaussian 2 t := by
    rw [norm_mul]
    calc
      _ ≤ kernelEnvelope a C Z * polynomialGaussian 2 t *
          (slotErrorConstant S * P^(-(7/8 : ℝ))) :=
        mul_le_mul (kernel_norm_bound χ H hb ha ha2 hC hZ0 hR t) (herror t)
          (norm_nonneg _) (mul_nonneg (by unfold kernelEnvelope; positivity)
            (polynomialGaussian_nonneg 2 t))
      _ = _ := by ring_nf
  have hn := norm_integral_le_of_norm_le
    ((polynomialGaussian_integrable 2).const_mul
      (kernelEnvelope a C Z * (slotErrorConstant S * P^(-(7/8 : ℝ)))))
    (ae_of_all _ hbnd)
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (1/(2*Real.pi) : ℂ))
  rw [integral_const_mul] at hm
  convert hm using 1
  unfold kernelEnvelope HeckeSignalShift.infinityConstant
  ring_nf

theorem exists_slotResidue_bound (ha : 7/8 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : κ → Finset ι) (w Q : κ → ι → ℝ)
      (A η : κ → ι → ℂ) (P Z : ℝ), SlotBounds S T w Q A η P → 1 ≤ Z →
      Integrable (fun t : ℝ => kernel χ H a Z t * slotRatio S T w Q A η (a +t*I)) ∧
        ‖slotResidue χ H a Z S T w Q A η - signal χ H (-11/16) Z‖ ≤
          D * Z^(a-11/16) * P^(-(7/8 : ℝ)) := by
  obtain ⟨C, hC, hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound χ a hβ
  refine ⟨HeckeSignalShift.infinityConstant a C 2 * slotErrorConstant S, ?_, ?_⟩
  · have hi : 0 ≤ ∫ t : ℝ, polynomialGaussian 2 t :=
      integral_nonneg (polynomialGaussian_nonneg 2)
    unfold HeckeSignalShift.infinityConstant slotErrorConstant
    positivity
  grind [slotResidue_bound_of_reciprocal_bound]

end

theorem raw_slot_integrable (a Z)
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (hi : Integrable (fun t => kernel χ H a Z t * slotRatio S T w Q A η ((a : ℂ)+t*I))) :
    Integrable (fun t : ℝ =>
      Z ^(a +t*I -11/16) * Complex.exp ((a +t*I -5/6)^2) *
        H (a +t*I) / LFunction χ (a +t*I) *
          slotRatio S T w Q A η (a +t*I)) := by
  apply hi.congr
  filter_upwards [raw_inverse_ae_reciprocal χ a] with t ht
  unfold kernel gaussianContourIntegrand quotient
  simp only [div_eq_mul_inv, ht]
  push_cast
  ring_nf

end

private instance : IsPrincipalIdealRing HeckeFamily.O := IsCyclotomicExtension.Rat.three_pid K

theorem idealCoeff_norm_one_of_coprime (χ) (J)
    (hJ : J ≠ ⊥) (hc : IsCoprime J χ.modulus) : ‖idealCoeff χ J‖ = 1 := by
  let := Ring.HasFiniteQuotients.finiteQuotient χ.modulus_ne_bot
  let : Fintype (HeckeFamily.O ⧸ χ.modulus) := Fintype.ofFinite _
  have hu : IsUnit (Ideal.Quotient.mk χ.modulus (Submodule.IsPrincipal.generator J)) :=
    (IdealCharacter.isUnit_mk_iff_isCoprime χ.modulus _).mpr (by
      simpa  using hc)
  obtain ⟨u, hu⟩ := hu
  change ‖IdealCharacter.value χ.modulus χ.residue J‖ = 1
  rw [IdealCharacter.value, ite_eq_right hJ, ← hu]
  exact FiniteRayExpansion.norm_char_unit χ.residue u

open ProbePhysical CompletedGauss

section
variable (η : Character) (E : Finset (Ideal HeckeFamily.O))

def sourceCorrection (s)  :=
  globalClosedCorrection η E s 1 (1/6)

section
variable (hE : SourceExclusions E)
include hE

theorem sourceCorrection_differentiable :
    DifferentiableOn ℂ (sourceCorrection η E) {s : ℂ | 7/8 < s.re} :=
  (globalClosedCorrection_analytic_x η E hE.tail 1 (1/6) (by norm_num) (by norm_num)).differentiableOn

theorem sourceCorrection_bound (s) (hs : 7/8 < s.re) :
    ‖sourceCorrection η E s - 1‖ ≤ 1/2 :=
  globalClosedCorrection_bound η E hE.tail s 1 (1/6) hs.le (by norm_num) (by norm_num)

end

end

open PrincipalMellinResidues

theorem source_normalizer_ne_zero (S : Finset κ) (T : κ → Finset ι)
    (w : κ → ι → ℝ) {Z ℓ } (hZ : 0 < Z)
    (hm : ∀ j ∈ S, 0 < slotMass T w j) :
    (Probe.principalScalar S Z ℓ (slotMass T w) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Probe.principalScalar_ne_zero S hZ hm)

section
variable (W0 W1 : SchwartzMap ℝ ℂ) (M : Ideal HeckeFamily.O) [NeZero M] (χ : Character)

theorem normalized_source_double_residue
    (Y Z) (hZ : 0 < Z) (s) (H B)
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (hc : sourceResidueConstant W0 W1 M ≠ 0)
    (hB : B 1 (1/6) = slotProduct S T w Q A η s) :
    fixedPrincipalResidue M ^ 2 / 6 *
      sourceMultiplier W0 W1 (Z^(17/48 : ℝ)) Y Z χ s H B 1 (1/6) /
        (sourceResidueConstant W0 W1 M * Probe.principalScalar S Z (1/6) (slotMass T w)) =
      Z ^(s-11/16) * Complex.exp ((s-5/6)^2) * H 1 (1/6) / LFunction χ s *
        slotRatio S T w Q A η s := by
  rw [source_double_residue, show (Probe.principalScalar S Z (1 / 6) (slotMass T w) : ℂ) = (Z : ℂ)^ ((-(1 / 6)/6 : ℝ) : ℂ) * PrincipalSlotEstimate.principalScalar S (slotMass T w) by
      simp only [Probe.principalScalar, PrincipalSlotEstimate.principalScalar,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_cpow hZ.le]
      ring_nf, hB]
  have hp := show ((Z^(17/48 : ℝ) : ℝ) : ℂ)^(1/3 : ℂ) * (Z : ℂ)^(s-5/6) = (Z : ℂ)^ ((-(1/6 : ℝ)/6 : ℝ) : ℂ) * (Z : ℂ)^(s-11/16) by
      have hz := Complex.ofReal_ne_zero.mpr hZ.ne'
      rw [← Complex.cpow_mul_ofReal_nonneg hZ.le (17/48) (1/3),
        ← Complex.cpow_add _ _ hz, ← Complex.cpow_add _ _ hz]
      congr 1
      push_cast
      ring_nf
  have hz : (Z : ℂ)^ ((-(1/6)/6 : ℝ) : ℂ) ≠ 0 :=
    (Complex.cpow_eq_zero_iff _ _).not.mpr (by simp [hZ.ne'])
  rw [hp]
  simp only [slotRatio, div_eq_mul_inv, mul_inv_rev]
  grind

def sourceResidueIntegral (a X Y Z) (H B : ℂ → ℂ → ℂ → ℂ)  :=
  verticalIntegral a (fun s => fixedPrincipalResidue M ^ 2 / 6 *
    sourceMultiplier W0 W1 X Y Z χ s (H s) (B s) 1 (1/6))

section
variable (a Y Z : ℝ) (hZ : 0 < Z) (H B : ℂ → ℂ → ℂ → ℂ) (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ) (hc : sourceResidueConstant W0 W1 M ≠ 0) (hm : ∀ j ∈ S, 0 < slotMass T w j) (hB : ∀ t : ℝ, B ((a : ℂ)+t*I) 1 (1/6) = slotProduct S T w Q A η ((a : ℂ)+t*I))
include hZ hc hm hB

theorem sourceResidueIntegral_normalized :
    sourceResidueConstant W0 W1 M * Probe.principalScalar S Z (1/6) (slotMass T w) ≠ 0 ∧
    sourceResidueIntegral W0 W1 M χ a (Z^(17/48 : ℝ)) Y Z H B /
      (sourceResidueConstant W0 W1 M * Probe.principalScalar S Z (1/6) (slotMass T w)) =
        slotResidue χ (fun s => H s 1 (1/6)) a Z S T w Q A η := by
  refine ⟨mul_ne_zero hc (source_normalizer_ne_zero S T w hZ hm), ?_⟩
  unfold sourceResidueIntegral verticalIntegral slotResidue
  norm_num only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [mul_div_assoc, ← integral_div]
  grind [normalized_source_double_residue]

theorem source_double_residue_integrable
    (hi : Integrable (fun t => kernel χ (fun s => H s 1 (1/6)) a Z t *
      slotRatio S T w Q A η (a +t*I))) :
    Integrable (fun t : ℝ => fixedPrincipalResidue M ^ 2 / 6 *
      sourceMultiplier W0 W1 (Z^(17/48 : ℝ)) Y Z χ (a +t*I)
        (H (a +t*I)) (B (a +t*I)) 1 (1/6)) := by
  apply ((raw_slot_integrable χ _ a Z S T w Q A η hi).mul_const
    (sourceResidueConstant W0 W1 M * Probe.principalScalar S Z (1/6) (slotMass T w))).congr
  filter_upwards [] with t
  exact ((div_eq_iff (mul_ne_zero hc (source_normalizer_ne_zero S T w hZ hm (ℓ := 1/6)))).mp (normalized_source_double_residue W0 W1 M χ Y Z hZ _
    _ _ S T w Q A η hc (hB _))).symm

end

end

theorem exists_normalized_actual_source_bound (E : Finset (Ideal HeckeFamily.O))
    (hE : SourceExclusions E) (η) {a }
    (ha : 7/8 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a) (S) :
    letI : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W0 W1 : SchwartzMap ℝ ℂ) (T : κ → Finset PrimeIdeal)
      (w : κ → PrimeIdeal → ℝ) (P Y Z : ℝ) (B : ℂ → ℂ → ℂ → ℂ),
      480 ≤ P → 1440 * P^(-(7/8 : ℝ)) ≤ 1 →
      (∀ j ∈ S, ∀ p ∈ T j, 0 ≤ w j p) →
      (∀ j ∈ S, ∀ p ∈ T j, P ≤ (Ideal.absNorm p.val : ℝ)) →
      (∀ j ∈ S, ∀ p ∈ T j, IsCoprime p.val η.modulus) →
      (∀ j ∈ S, 0 < slotMass T w j) → 1 ≤ Z →
      sourceResidueConstant W0 W1 (∏ p ∈ E, p) ≠ 0 →
      (∀ t : ℝ, B (a +t*I) 1 (1/6) = slotProduct S T w (fun _ p => Ideal.absNorm p.val)
        (fun _ p => actualAPhase η (primaryGenerator p.val)) (fun _ p => idealCoeff η p.val)
          (a +t*I)) →
      let normer := sourceResidueConstant W0 W1 (∏ p ∈ E, p) *
        Probe.principalScalar S Z (1/6) (slotMass T w)
      normer ≠ 0 ∧
      Integrable (fun t : ℝ => fixedPrincipalResidue (∏ p ∈ E, p) ^ 2 / 6 *
        sourceMultiplier W0 W1 (Z^(17/48 : ℝ)) Y Z (η.excludePrimes E hE.prime)
          (a +t*I) (globalClosedCorrection η E (a +t*I)) (B (a +t*I)) 1 (1/6)) ∧
      ‖sourceResidueIntegral W0 W1 (∏ p ∈ E, p) (η.excludePrimes E hE.prime)
          a (Z^(17/48 : ℝ)) Y Z (globalClosedCorrection η E) B / normer -
          signal (η.excludePrimes E hE.prime) (sourceCorrection η E) (-11/16) Z‖ ≤
        D * Z^(a-11/16) * P^(-(7/8 : ℝ)) := by
  dsimp only
  let : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
  obtain ⟨D, hD, hb⟩ := exists_slotResidue_bound (ι := PrimeIdeal)
    (η.excludePrimes E hE.prime) _
    (sourceCorrection_differentiable η E hE) (sourceCorrection_bound η E hE) ha ha2 hβ S
  refine ⟨D, hD, ?_⟩
  intro W0 W1 T w P Y Z B hP hsmall hw hnorm hcop hmass hZ hc hB
  have he := sourceResidueIntegral_normalized W0 W1 _
    (η.excludePrimes E hE.prime) a Y Z (by linarith) (globalClosedCorrection η E) B S T w
    _ _
    _ hc hmass hB
  have hbnd := hb T w _
    (fun _ p => actualAPhase η (primaryGenerator p.val)) _ P Z (⟨hP, hsmall, hw, hnorm, fun _ _ p _ => actualAPhase_norm_le_one η _,
          fun j hj p hp => idealCoeff_norm_one_of_coprime η p.val p.property.ne_zero (hcop j hj p hp), hmass⟩) hZ
  refine ⟨he.1, ?_, ?_⟩
  · exact source_double_residue_integrable W0 W1 _ _
      a Y Z (by linarith) _ B S T w
      _ _
      _ hc hmass hB hbnd.1
  rw [he.2]
  exact hbnd.2
