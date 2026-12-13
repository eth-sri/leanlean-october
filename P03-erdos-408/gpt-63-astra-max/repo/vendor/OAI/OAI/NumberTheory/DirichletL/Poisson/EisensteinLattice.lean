module

public import OAI.NumberTheory.DirichletL.GaussSum.SecondPoissonScale

@[expose] public noncomputable section

namespace OAI
open MulChar AddChar Filter Asymptotics MeasureTheory
open scoped Topology
open Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open scoped ContDiff

namespace EisensteinSchwartzPoisson

section
open scoped RealInnerProductSpace

section
variable (A : ℂ ≃L[ℝ] ℂ)

def inverseJacobian : ℝ :=
  |(LinearMap.det (A : ℂ →ₗ[ℝ] ℂ))⁻¹|

theorem integral_comp_linearEquiv (f : ℂ → ℂ) :
    (∫ x : ℂ, f (A x)) = inverseJacobian A • ∫ x : ℂ, f x := by
  have h := integral_map_equiv («μ» := (volume : Measure ℂ))
    A.toHomeomorph.toMeasurableEquiv f
  have hm : Measure.map A (volume : Measure ℂ) =
      ENNReal.ofReal (inverseJacobian A) • volume := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      A.toLinearEquiv.isUnit_det'.ne_zero
  change (∫ y : ℂ, f y ∂Measure.map A volume) = (∫ x : ℂ, f (A x)) at h
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal <| show 0 ≤ inverseJacobian A from abs_nonneg _] at h
  exact h.symm

def dualMap : ℂ →L[ℝ] ℂ :=
  A.symm.toContinuousLinearMap.adjoint

theorem inner_linear_dual (x y : ℂ) :
    inner ℝ (A x) (dualMap A y) = inner ℝ x y := by
  rw [dualMap, ContinuousLinearMap.adjoint_inner_right]
  simp

theorem fourier_comp_linearEquiv (f : ℂ → ℂ) (w : ℂ) :
    𝓕 (f ∘ A) w = inverseJacobian A • 𝓕 f (dualMap A w) := by
  let H := fun z => Real.fourierChar (-inner ℝ z (dualMap A w)) • f z
  calc
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [H, inner_linear_dual, Function.comp_apply]
        rfl
    _ = inverseJacobian A • 𝓕 f (dualMap A w) := Eq.trans (integral_comp_linearEquiv A H) rfl

end

def translateSchwartz (f : 𝓢(ℂ, ℂ)) (b : ℂ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun z : ℂ => z + b)
    (by fun_prop) (isometry_add_right b).antilipschitzWith f

theorem fourier_translate (f : ℂ → ℂ) (b w : ℂ) :
    𝓕 (fun z => f <| z + b) w =
      Real.fourierChar (inner ℝ b w) • 𝓕 f w := congrFun
    (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure ℂ) (innerₗ ℂ) f b) w

variable (f : 𝓢(ℂ, ℂ)) (A : ℂ ≃L[ℝ] ℂ)

def affinePullback (b : ℂ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A <| translateSchwartz f b

@[simp] theorem affinePullback_apply (b z : ℂ) :
    affinePullback f A b z = f (A z + b) := rfl

theorem fourier_affinePullback (b w : ℂ) :
    (𝓕 <| affinePullback f A b) w =
      inverseJacobian A •
        (Real.fourierChar (inner ℝ b <| dualMap A w) • (𝓕 f) (dualMap A w)) := by
  rw [congrFun (SchwartzMap.fourier_coe _) w]
  change 𝓕 ((fun z => f <| z + b) ∘ A) w = _
  rw [fourier_comp_linearEquiv, fourier_translate]
  rfl

theorem affine_lattice_poisson (b : ℂ) :
    (∑' p : ℤ × ℤ, f (A (complexPoint (p.1 : ℝ) (p.2 : ℝ)) + b)) =
      inverseJacobian A • ∑' p : ℤ × ℤ,
        Real.fourierChar (inner ℝ b <| dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)) •
          𝓕 f (dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)) := by
  have h := integer_pair_poisson <| affinePullback f A b
  simp only [affinePullback_apply, fourier_affinePullback] at h
  rw [tsum_const_smul''] at h
  exact h

end

section
open scoped RealInnerProductSpace

def basisMap (w : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    w • Complex.ofRealCLM.comp Complex.imCLM

@[simp] theorem basisMap_apply (w z : ℂ) :
    basisMap w z = (z.re : ℂ) + w * (z.im : ℂ) := rfl

section
variable (w : ℂ) (hw : w.im ≠ 0)

def basisEquiv : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toLinearMap := basisMap w |>.toLinearMap
      invFun z := complexPoint (z.re - z.im * w.re / w.im) <| z.im / w.im
      left_inv z := by
        change complexPoint ((basisMap w z).re - (basisMap w z).im * w.re / w.im)
          ((basisMap w z).im / w.im) = z
        apply Complex.ext
        · simp only [basisMap_apply, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.add_im, Complex.mul_im,  zero_add, complexPoint]
          field_simp [hw]
          ring
        · simp [basisMap_apply, complexPoint, hw]
      right_inv z := by
        change basisMap w (complexPoint (z.re - z.im * w.re / w.im)
          <| z.im / w.im) = z
        apply Complex.ext
        · simp only [basisMap_apply, complexPoint, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
          field_simp [hw]
          ring
        · simp only [basisMap_apply, complexPoint, Complex.add_im,
            Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
          field_simp [hw] }
  continuous_toFun := basisMap w |>.continuous
  continuous_invFun := by
    simp only [complexPoint_eq]
    fun_prop

@[simp] theorem basisEquiv_apply (z : ℂ) :
    basisEquiv w hw z = (z.re : ℂ) + w * (z.im : ℂ) := rfl

@[simp] theorem basisEquiv_symm_apply (z : ℂ) :
    (basisEquiv w hw).symm z =
      complexPoint (z.re - z.im * w.re / w.im) (z.im / w.im) := rfl

theorem basisEquiv_det :
    LinearMap.det ((basisEquiv w hw) : ℂ →ₗ[ℝ] ℂ) = w.im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, basisEquiv_apply]

end

section
variable (c : ℂ) (hc : c ≠ 0)

def complexMulEquiv : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) <| Units.mk0 c hc

@[simp] theorem complexMulEquiv_apply (z : ℂ) :
    complexMulEquiv c hc z = c * z := rfl

theorem complexMulEquiv_det :
    LinearMap.det ((complexMulEquiv c hc) : ℂ →ₗ[ℝ] ℂ) = Complex.normSq c := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, complexMulEquiv_apply, Complex.normSq_apply]

end

variable (w : ℂ) (hw : w.im ≠ 0) (c : ℂ) (hc : c ≠ 0)

def scaledBasisEquiv : ℂ ≃L[ℝ] ℂ :=
  basisEquiv w hw |>.trans <| complexMulEquiv c hc

@[simp] theorem scaledBasisEquiv_apply (z : ℂ) :
    scaledBasisEquiv w hw c hc z = c * ((z.re : ℂ) + w * (z.im : ℂ)) := rfl

theorem scaledBasisEquiv_det :
    LinearMap.det ((scaledBasisEquiv w hw c hc) : ℂ →ₗ[ℝ] ℂ) =
      Complex.normSq c * w.im := by
  change LinearMap.det
    (((complexMulEquiv c hc) : ℂ →ₗ[ℝ] ℂ).comp ((basisEquiv w hw) : ℂ →ₗ[ℝ] ℂ)) = _
  rw [LinearMap.det_comp, complexMulEquiv_det, basisEquiv_det]

end

section
open scoped RealInnerProductSpace

abbrev O := ActualEisensteinCubic.O

section
variable (c : ℂ) (hc : c ≠ 0)

def eisensteinLatticeMap : ℂ ≃L[ℝ] ℂ :=
  scaledBasisEquiv omega3 omega3_im_ne_zero c hc

theorem eisensteinLatticeMap_point (p : ℤ × ℤ) :
    eisensteinLatticeMap c hc (complexPoint (p.1 : ℝ) (p.2 : ℝ)) =
      c * eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) := by
  simp [eisensteinLatticeMap, complexPoint, eisEmbedding_eval, mul_comm]

theorem eisenstein_inverseJacobian :
    inverseJacobian (eisensteinLatticeMap c hc) = 2 / (Real.sqrt 3 * ‖c‖ ^ 2) := by
  unfold inverseJacobian eisensteinLatticeMap
  rw [scaledBasisEquiv_det, omega3_im, Complex.normSq_eq_norm_sq,
    abs_of_pos <| inv_pos.mpr <| mul_pos (sq_pos_of_pos <| norm_pos_iff.mpr hc) <| div_pos (Real.sqrt_pos.mpr <| by norm_num) <| by norm_num]
  field_simp

def eisensteinDualFrequency (p : ℤ × ℤ) : ℂ :=
  dualMap (eisensteinLatticeMap c hc) <| complexPoint (p.1 : ℝ) (p.2 : ℝ)

end

section
variable (f : 𝓢(ℂ, ℂ))

section
variable (b c : O) (hc : c ≠ 0)
include hc

theorem actual_eisenstein_coset_poisson :
    (∑' z : O, f (eisEmbedding <| b + c * z)) =
      (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
        Real.fourierChar (inner ℝ (eisEmbedding b)
          <| eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) •
        𝓕 f (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) := by
  let A := eisensteinLatticeMap (eisEmbedding c) <| eisEmbedding_ne_zero hc
  have h := affine_lattice_poisson f A <| eisEmbedding b
  rw [eisenstein_inverseJacobian] at h
  calc
    _ =
        _ :=
      latticeCoordEquiv.symm.tsum_eq _ |>.symm
    _ = _ :=
      Eq.trans (by
      apply tsum_congr
      intro p
      congr 1
      rw [map_add, map_mul]
      change eisEmbedding b + eisEmbedding c *
          eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) = _
      rw [← eisensteinLatticeMap_point]
      exact add_comm _ _) h

theorem actual_eisenstein_coset_summable_norm :
    Summable fun z : O => ‖f <| eisEmbedding <| b + c * z‖ := by
  let A := eisensteinLatticeMap (eisEmbedding c) <| eisEmbedding_ne_zero hc
  have hp := plane_lattice_summable_norm <| affinePullback f A <| eisEmbedding b
  exact (latticeCoordEquiv.symm.summable_iff).mp <| by
    convert hp using 1
    funext p
    rw [affinePullback_apply]
    apply congrArg norm
    apply congrArg f
    rw [map_add, map_mul]
    change eisEmbedding b + eisEmbedding c *
        eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) = _
    rw [← eisensteinLatticeMap_point]
    exact add_comm _ _

end

theorem actual_eisenstein_summable_norm :
    Summable fun z : O => ‖f <| eisEmbedding z‖ := by
  simpa using actual_eisenstein_coset_summable_norm f 0 1 one_ne_zero

theorem actual_eisenstein_periodic_summable
    {R : Type*} [Fintype R] (q : O → R) (P : R → ℂ) :
    Summable fun z : O => P (q z) * f (eisEmbedding z) := by
  classical
  let C := ∑ r : R, ‖P r‖
  have hP (r : R) : ‖P r‖ ≤ C :=
    Finset.single_le_sum (fun a _ => norm_nonneg <| P a) <| Finset.mem_univ r
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun z => norm_nonneg _) _
    <| actual_eisenstein_summable_norm f |>.mul_left C
  intro z
  rw [norm_mul]
  bound

theorem actual_eisenstein_periodic_poisson (c : O) (hc : c ≠ 0)
    (P : O ⧸ ⟮c⟯ → ℂ) :
    letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
    (∑' z : O, P (Ideal.Quotient.mk ⟮c⟯ z) * f (eisEmbedding z)) =
      ∑ r : O ⧸ ⟮c⟯, P r *
        (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
          Real.fourierChar (inner ℝ
            (eisEmbedding <| GaussianShiftedPartition.representative c r)
            <| eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) •
          𝓕 f (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) := by
  classical
  let := finite_quotient_span hc
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  rw [GaussianAbelPartition.tsum_periodic_weighted_partition
    (Ideal.Quotient.mk ⟮c⟯) P (fun z => f <| eisEmbedding z)
    <| actual_eisenstein_periodic_summable f _ P]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  exact GaussianFiberEquiv.fiber_tsum c hc r
    (GaussianShiftedPartition.representative c r)
    (GaussianShiftedPartition.representative_spec c r)
    (fun z => f <| eisEmbedding z) |>.trans
      <| actual_eisenstein_coset_poisson f _ c hc

end

theorem inverseJacobian_pos (A : ℂ ≃L[ℝ] ℂ) : 0 < inverseJacobian A :=
  abs_pos.mpr <| inv_ne_zero A.toLinearEquiv.isUnit_det'.ne_zero

theorem dual_lattice_summable_norm (f : 𝓢(ℂ, ℂ)) (A : ℂ ≃L[ℝ] ℂ) :
    Summable fun p : ℤ × ℤ =>
      ‖(𝓕 f) <| dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)‖ := by
  have hJ := inverseJacobian_pos A
  have hp := plane_lattice_summable_norm <| 𝓕 <| affinePullback f A 0
  have hn (p : ℤ × ℤ) :
      ‖(𝓕 <| affinePullback f A 0) <| complexPoint (p.1 : ℝ) (p.2 : ℝ)‖ =
      inverseJacobian A * ‖(𝓕 f) <| dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)‖ := by
    rw [fourier_affinePullback]
    simp [ abs_of_pos hJ]
  simp_rw [hn] at hp
  simpa only [← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul] using (hp.mul_left (inverseJacobian A)⁻¹)

theorem finite_phase_sum {R : Type*} [Fintype R]
    (f : 𝓢(ℂ, ℂ)) (A : ℂ ≃L[ℝ] ℂ) (b P : R → ℂ) :
    (∑ r : R, P r * inverseJacobian A • ∑' p : ℤ × ℤ,
      Real.fourierChar (inner ℝ (b r) <| dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)) •
        𝓕 f (dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ))) =
    inverseJacobian A • ∑' p : ℤ × ℤ,
      (∑ r : R, P r * (Real.fourierChar <| inner ℝ (b r)
        <| dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ) : ℂ)) *
        𝓕 f (dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)) := by
  classical
  have hs (r : R) : Summable fun p : ℤ × ℤ =>
      P r * Real.fourierChar (inner ℝ (b r)
        <| dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)) •
        𝓕 f (dualMap A <| complexPoint (p.1 : ℝ) (p.2 : ℝ)) := by
    apply Summable.mul_left
    apply Summable.of_norm
    simpa only [Circle.norm_smul] using dual_lattice_summable_norm f A
  simp_rw [mul_smul_comm, ← tsum_mul_left]
  rw [← Finset.smul_sum, ← Summable.tsum_finsetSum fun r _ => hs r]
  congr 1
  apply tsum_congr
  intro p
  simp only [Circle.smul_def, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem actual_eisenstein_periodic_fourier (f : 𝓢(ℂ, ℂ)) (c : O) (hc : c ≠ 0)
    (P : O ⧸ ⟮c⟯ → ℂ) :
    letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
    (∑' z : O, P (Ideal.Quotient.mk ⟮c⟯ z) * f (eisEmbedding z)) =
      (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
        (∑ r : O ⧸ ⟮c⟯, P r *
          (Real.fourierChar <| inner ℝ
            (eisEmbedding <| GaussianShiftedPartition.representative c r)
            <| eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p : ℂ)) *
          𝓕 f (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) := by
  classical
  let := finite_quotient_span hc
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  rw [actual_eisenstein_periodic_poisson f c hc P]
  have h := finite_phase_sum f
    (eisensteinLatticeMap (eisEmbedding c) <| eisEmbedding_ne_zero hc)
    (fun r => eisEmbedding <| GaussianShiftedPartition.representative c r) P
  rw [eisenstein_inverseJacobian] at h
  exact h

end
open scoped RealInnerProductSpace

theorem dualMap_trans (A B : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    dualMap (A.trans B) z = dualMap B (dualMap A z) := by
  change (ContinuousLinearMap.adjoint
    <| A.symm.toContinuousLinearMap.comp B.symm.toContinuousLinearMap) z = _
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

theorem dual_basis_apply (w : ℂ) (hw : w.im ≠ 0) (z : ℂ) :
    dualMap (basisEquiv w hw) z =
      complexPoint z.re ((z.im - w.re * z.re) / w.im) := by
  apply ext_inner_left ℝ
  intro v
  rw [dualMap, ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (basisEquiv w hw |>.symm v) z = _
  simp only [basisEquiv_symm_apply, Complex.inner, complexPoint,
    Complex.mul_re,  Complex.conj_re, Complex.conj_im]
  field_simp [hw]
  ring

section
variable (c : ℂ)

section
variable (hc : c ≠ 0)

theorem dual_mul_apply (z : ℂ) :
    dualMap (complexMulEquiv c hc) z = (starRingEnd ℂ c)⁻¹ * z := by
  apply ext_inner_left ℝ
  intro v
  rw [dualMap, ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (c⁻¹ * v) z = _
  simp only [Complex.inner, map_mul, map_inv₀]
  congr 1
  ring

theorem eisensteinDualFrequency_explicit (p : ℤ × ℤ) :
    eisensteinDualFrequency c hc p =
      complexPoint (p.1 : ℝ) (((p.1 : ℝ) + 2 * (p.2 : ℝ)) / Real.sqrt 3) /
        starRingEnd ℂ c := by
  unfold eisensteinDualFrequency eisensteinLatticeMap scaledBasisEquiv
  rw [dualMap_trans, dual_basis_apply, dual_mul_apply]
  have he : complexPoint (complexPoint (p.1 : ℝ) (p.2 : ℝ)).re
      (((complexPoint (p.1 : ℝ) (p.2 : ℝ)).im - omega3.re *
        (complexPoint (p.1 : ℝ) (p.2 : ℝ)).re) / omega3.im) =
      complexPoint (p.1 : ℝ) (((p.1 : ℝ) + 2 * (p.2 : ℝ)) / Real.sqrt 3) := by
    apply Complex.ext
    · rfl
    · simp only [complexPoint, omega3_im]
      rw [show omega3.re = -(1 / 2 : ℝ) by norm_num [omega3]]
      ring
  rw [he]
  ring

end

def explicitDualFrequency (p : ℤ × ℤ) : ℂ :=
  complexPoint (p.1 : ℝ) (((p.1 : ℝ) + 2 * (p.2 : ℝ)) / Real.sqrt 3) /
    starRingEnd ℂ c

end

theorem actual_eisenstein_poisson_explicit (f : 𝓢(ℂ, ℂ)) (c : O) (hc : c ≠ 0)
    (P : O ⧸ ⟮c⟯ → ℂ) :
    letI : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
    (∑' z : O, P (Ideal.Quotient.mk ⟮c⟯ z) * f (eisEmbedding z)) =
      (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
        (∑ r : O ⧸ ⟮c⟯, P r *
          (Real.fourierChar <| inner ℝ
            (eisEmbedding <| GaussianShiftedPartition.representative c r)
            <| explicitDualFrequency (eisEmbedding c) p : ℂ)) *
          𝓕 f (explicitDualFrequency (eisEmbedding c) p) := by
  simpa only [eisensteinDualFrequency_explicit, explicitDualFrequency] using
    actual_eisenstein_periodic_fourier f c hc P

variable (W : 𝒮ℂ)

def radialTest : 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLM ℂ (Function.hasTemperateGrowth_norm_sq ℂ)
    ⟨1, 1, fun z => by
      simp only [pow_one, one_mul, norm_pow, Real.norm_of_nonneg <| norm_nonneg z]
      nlinarith [sq_nonneg (‖z‖ - 1)]⟩ W

@[simp] theorem radialTest_apply (z : ℂ) :
    radialTest W z = W (‖z‖ ^ 2) := rfl

end EisensteinSchwartzPoisson

namespace IdealGaussCRT

section
variable {ι T : Type*}

noncomputable def coordinateAddChar [Fintype ι]
    (R : ι → Type*) [CommRing T] [∀ i, CommRing <| R i]
    (e : T ≃+* ∀ i, R i) (ψ : AddChar T ℂ) (i : ι) : AddChar (R i) ℂ := by
  classical
  exact {
    toFun := fun z => ψ <| e.symm <| Pi.single i z
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro z w
      rw [Pi.single_add, map_add, AddChar.map_add_eq_mul] }

private theorem addChar_finite_sum [AddCommMonoid T]
    (ψ : AddChar T ℂ) (s : Finset ι) (f : ι → T) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]

variable [Fintype ι] (R : ι → Type*) [CommRing T]

theorem addChar_finite_crt_factor [∀ i, CommRing <| R i]
    (e : T ≃+* ∀ i, R i) (ψ : AddChar T ℂ) (x : T) :
    ψ x = ∏ i, coordinateAddChar R e ψ i (e x i) := by
  classical
  have hx : (∑ i, e.symm (Pi.single i <| e x i)) = x := by
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]
  exact Eq.trans (congrArg ψ hx.symm) <| Eq.trans (addChar_finite_sum ψ _ _) rfl

variable [∀ i, Field <| R i] [Fintype T] [∀ i, Fintype <| R i] (e : T ≃+* ∀ i, R i)
  (χ : ∀ i, MulChar (R i) ℂ) (ψ : AddChar T ℂ) (hχ : ∀ i, χ i ≠ 1) (h : T)
include hχ

theorem gauss_transform_finite_crt :
    (∑ x : T, (∏ i, χ i (e x i)) * ψ (h * x)) =
      ∏ i, if e h i = 0 then 0 else
        (χ i <| e h i)⁻¹ * gaussSum (χ i) (coordinateAddChar R e ψ i) := by
  classical
  calc
    _ =
        ∑ x : T, ∏ i, χ i (e x i) *
          coordinateAddChar R e ψ i (e h i * e x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [addChar_finite_crt_factor R e ψ <| h * x]
      simp only [map_mul, Pi.mul_apply, Finset.prod_mul_distrib]
    _ = _ :=
      Eq.trans (Equiv.sum_comp e.toEquiv fun z : ∀ i, R i =>
        ∏ i, χ i (z i) * coordinateAddChar R e ψ i (e h i * z i)) <| ShortDraftFiniteGaussFourier.product_gauss_transform
      R χ (coordinateAddChar R e ψ) hχ <| e h

theorem gauss_transform_finite_crt_scalar :
    (∑ x : T, (∏ i, χ i (e x i)) * ψ (h * x)) =
      (∏ i, χ i (e h i))⁻¹ *
        ∑ x : T, (∏ i, χ i (e x i)) * ψ x := by
  classical
  have hbase := gauss_transform_finite_crt R e χ ψ hχ (1 : T)
  simp only [one_mul, map_one, Pi.one_apply, one_ne_zero, ↓reduceIte,
    inv_one, one_mul] at hbase
  rw [gauss_transform_finite_crt R e χ ψ hχ h, hbase]
  have hlocal (i : ι) :
      (if e h i = 0 then 0 else
        (χ i <| e h i)⁻¹ * gaussSum (χ i) (coordinateAddChar R e ψ i)) =
      (χ i <| e h i)⁻¹ * gaussSum (χ i) (coordinateAddChar R e ψ i) := by
    split_ifs with hi
    · simp [hi]
    · rfl
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end

variable {ι A : Type*} [Fintype ι] [CommRing A] (P : ι → Ideal A)
  (hc : Pairwise <| Function.onFun IsCoprime P)
include hc

theorem finite_prod_eq_iInf :
    (∏ i, P i) = ⨅ i, P i := by
  simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (s := Finset.univ) (J := P) fun i _ j _ hij => hc hij)

noncomputable def quotientProdEquivPi :
    (A ⧸ ∏ i, P i) ≃+* ∀ i, A ⧸ P i :=
  Ideal.quotEquivOfEq (finite_prod_eq_iInf P hc) |>.trans
    <| Ideal.quotientInfRingEquivPiQuotient P hc

@[simp] theorem quotientProdEquivPi_mk (a : A) (i : ι) :
    quotientProdEquivPi P hc (Ideal.Quotient.mk (∏ j, P j) a) i =
      Ideal.Quotient.mk (P i) a := by
  rfl

end IdealGaussCRT

end OAI
