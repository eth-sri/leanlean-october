module

public import OAI.NumberTheory.DirichletL.GaussSum.SecondPoissonScale

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers

open scoped FourierTransform SchwartzMap Classical

namespace EisensteinSchwartzPoisson

section
variable (A : ℂ ≃L[ℝ] ℂ)

def inverseJacobian  :=
  |(LinearMap.det (A : ℂ →ₗ[ℝ] ℂ))⁻¹|

def dualMap : ℂ →L[ℝ] ℂ :=
  A.symm.toContinuousLinearMap.adjoint

theorem inner_linear_dual (x y) :
    inner ℝ (A x) (dualMap A y) = inner ℝ x y := by
  rw [dualMap, ContinuousLinearMap.adjoint_inner_right]
  simp

theorem fourier_comp_linearEquiv (f : ℂ → ℂ) (w) :
    𝓕 (f ∘ A) w = inverseJacobian A • 𝓕 f (dualMap A w) := by
  let H : ℂ → ℂ := fun z => Real.fourierChar (-inner ℝ z (dualMap A w)) • f z
  calc
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [H, inner_linear_dual, Function.comp_apply]
        rfl
    _ = _ := show ∫ x : ℂ, H (A x) = inverseJacobian A • ∫ x : ℂ, H x by
        have h := integral_map_equiv («μ» := (volume : Measure ℂ))
          A.toHomeomorph.toMeasurableEquiv H
        change ∫ y : ℂ, H y ∂Measure.map A volume = ∫ x : ℂ, H (A x) at h
        rw [show Measure.map A (volume : Measure ℂ) = ENNReal.ofReal (inverseJacobian A) • volume from Measure.map_linearMap_addHaar_eq_smul_addHaar volume
            A.toLinearEquiv.isUnit_det'.ne_zero, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ inverseJacobian A from abs_nonneg _)] at h
        exact h.symm
    _ = _ := rfl

end

def translateSchwartz (f : 𝓢(ℂ, ℂ)) (b : ℂ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun z : ℂ => z + b)
    (by fun_prop) (isometry_add_right b).antilipschitzWith f

theorem fourier_translate (f : ℂ → ℂ) (b w) :
    𝓕 (fun z => f (z + b)) w =
      Real.fourierChar (inner ℝ b w) • 𝓕 f w := congrFun
    (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ ℂ) f b) w

section
variable (f : 𝓢(ℂ, ℂ)) (A : ℂ ≃L[ℝ] ℂ) (b : ℂ)

def affinePullback  :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (translateSchwartz f b)

@[simp] theorem affinePullback_apply (z : ℂ) :
    affinePullback f A b z = f (A z + b) := rfl

theorem fourier_affinePullback (w) :
    (𝓕 (affinePullback f A b)) w =
      inverseJacobian A •
        Real.fourierChar (inner ℝ b (dualMap A w)) • (𝓕 f) (dualMap A w) := by
  rw [congrFun (SchwartzMap.fourier_coe _) w]
  change 𝓕 ((fun z => f (z + b)) ∘ A) w = _
  rw [fourier_comp_linearEquiv, fourier_translate, congrFun (SchwartzMap.fourier_coe f) (dualMap A w)]

end

def basisMap (w : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    w • Complex.ofRealCLM.comp Complex.imCLM

@[simp] theorem basisMap_apply (w z : ℂ) :
    basisMap w z = (z.re : ℂ) + w * (z.im : ℂ) := rfl

def basisEquiv (w : ℂ) (hw : w.im ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toLinearMap := (basisMap w).toLinearMap
      invFun z := complexPoint (z.re - z.im * w.re / w.im) (z.im / w.im)
      left_inv z := by
        change complexPoint ((basisMap w z).re - (basisMap w z).im * w.re / w.im)
          ((basisMap w z).im / w.im) = z
        apply Complex.ext
        · simp only [basisMap_apply, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.add_im, Complex.mul_im,  zero_add, complexPoint]
          grind
        · simp [basisMap_apply, complexPoint, hw]
      right_inv z := by
        change basisMap w (complexPoint (z.re - z.im * w.re / w.im)
          (z.im / w.im)) = z
        apply Complex.ext
        · simp only [basisMap_apply, complexPoint, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
          ring
        · simp only [basisMap_apply, complexPoint, Complex.add_im,
            Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
          grind }
  continuous_toFun := (basisMap w).continuous
  continuous_invFun := by
    simp only [complexPoint_eq]
    fun_prop

section
variable (w : ℂ) (hw : w.im ≠ 0)

section
variable (z : ℂ)

@[simp] theorem basisEquiv_apply :
    basisEquiv w hw z = (z.re : ℂ) + w * (z.im : ℂ) := rfl

@[simp] theorem basisEquiv_symm_apply :
    (basisEquiv w hw).symm z =
      complexPoint (z.re - z.im * w.re / w.im) (z.im / w.im) := rfl

end

theorem basisEquiv_det :
    LinearMap.det (basisEquiv w hw : ℂ →ₗ[ℝ] ℂ) = w.im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, basisEquiv_apply]

end

section
variable (c : ℂ) (hc : c ≠ 0)

def complexMulEquiv  :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 c hc)

@[simp] theorem complexMulEquiv_apply (z : ℂ) :
    complexMulEquiv c hc z = c * z := rfl

theorem complexMulEquiv_det :
    LinearMap.det (complexMulEquiv c hc : ℂ →ₗ[ℝ] ℂ) = Complex.normSq c := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, complexMulEquiv_apply, Complex.normSq_apply]

end

section
variable (w : ℂ) (hw : w.im ≠ 0) (c : ℂ) (hc : c ≠ 0)

def scaledBasisEquiv  :=
  (basisEquiv w hw).trans (complexMulEquiv c hc)

@[simp] theorem scaledBasisEquiv_apply (z : ℂ) :
    scaledBasisEquiv w hw c hc z = c * ((z.re : ℂ) + w * (z.im : ℂ)) := rfl

theorem scaledBasisEquiv_det :
    LinearMap.det (scaledBasisEquiv w hw c hc : ℂ →ₗ[ℝ] ℂ) =
      Complex.normSq c * w.im := by
  change LinearMap.det
    ((complexMulEquiv c hc).comp (basisEquiv w hw : ℂ →ₗ[ℝ] ℂ)) = _
  rw [LinearMap.det_comp, complexMulEquiv_det, basisEquiv_det]

end

abbrev O := ActualEisensteinCubic.O

section
variable (c : ℂ) (hc : c ≠ 0)

def eisensteinLatticeMap  :=
  scaledBasisEquiv omega3 omega3_im_ne_zero c hc

theorem eisensteinLatticeMap_point (p : ℤ × ℤ) :
    eisensteinLatticeMap c hc (complexPoint (p.1 : ℝ) (p.2 : ℝ)) =
      c * eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) := by
  simp [eisensteinLatticeMap, complexPoint, eisEmbedding_eval, mul_comm]

theorem eisenstein_inverseJacobian :
    inverseJacobian (eisensteinLatticeMap c hc) = 2 / (Real.sqrt 3 * ‖c‖ ^ 2) := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hn : 0 < ‖c‖ ^ 2 := by positivity
  unfold inverseJacobian eisensteinLatticeMap
  rw [scaledBasisEquiv_det, omega3_im, Complex.normSq_eq_norm_sq]
  grind

def eisensteinDualFrequency (p : ℤ × ℤ)  :=
  dualMap (eisensteinLatticeMap c hc) (complexPoint p.1 p.2)

end

section
variable (f : 𝓢(ℂ, ℂ))

theorem actual_eisenstein_summable_norm :
    Summable (fun z : O => ‖f (eisEmbedding z)‖) := by
  simpa using show Summable (fun z : O => ‖f (eisEmbedding (0 + 1 * z))‖) by
      let A := eisensteinLatticeMap (eisEmbedding 1) (eisEmbedding_ne_zero one_ne_zero)
      exact (latticeCoordEquiv.symm.summable_iff).mp (by
          convert plane_lattice_summable_norm (affinePullback f A (eisEmbedding 0)) using 1
          funext p
          rw [affinePullback_apply]
          apply congrArg norm
          apply congrArg f
          rw [map_add, map_mul]
          change eisEmbedding 0 + eisEmbedding 1 *
              eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) = _
          rw [← eisensteinLatticeMap_point]
          exact add_comm _ _)

theorem actual_eisenstein_periodic_summable
    {R } [Fintype R] (q : O → R) (P : R → ℂ) :
    Summable (fun z : O => P (q z) * f (eisEmbedding z)) := by
  classical
  let C : ℝ := ∑ r : R, ‖P r‖
  have hP (r : R) : ‖P r‖ ≤ C :=
    Finset.single_le_sum (fun a _ => norm_nonneg (P a)) (Finset.mem_univ r)
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun z => norm_nonneg _) _
    ((actual_eisenstein_summable_norm f).mul_left C)
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hP _) (norm_nonneg _)

theorem actual_eisenstein_periodic_poisson (c : O) (hc : c ≠ 0)
    (P : O ⧸ Ideal.span {c} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) * f (eisEmbedding z) =
      ∑ r : O ⧸ Ideal.span {c}, P r *
        (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
          Real.fourierChar (inner ℝ
            (eisEmbedding (GaussianShiftedPartition.representative c r))
            (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p)) •
          (𝓕 f) (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) := by
  classical
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  rw [GaussianAbelPartition.tsum_periodic_weighted_partition
    (Ideal.Quotient.mk (Ideal.span {c})) P (fun z => f _)
    (actual_eisenstein_periodic_summable f _ P)]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  exact (GaussianFiberEquiv.fiber_tsum c hc r
    (GaussianShiftedPartition.representative c r)
    (GaussianShiftedPartition.representative_spec c r)
    (fun z => f _)).trans
      (by
          let A := eisensteinLatticeMap (eisEmbedding c) (eisEmbedding_ne_zero hc)
          have h := by
              have h := integer_pair_poisson (affinePullback f A (eisEmbedding (OAI.GaussianShiftedPartition.representative c r)))
              simp only [affinePullback_apply, fourier_affinePullback] at h
              rwa [tsum_const_smul''] at h
          rw [eisenstein_inverseJacobian] at h
          calc
            _ =
                _ :=
              (latticeCoordEquiv.symm.tsum_eq _).symm
            _ = _ := by
              apply tsum_congr
              intro p
              congr 1
              rw [map_add, map_mul]
              change eisEmbedding (OAI.GaussianShiftedPartition.representative c r) + eisEmbedding c *
                  eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2) = _
              rw [← eisensteinLatticeMap_point]
              exact add_comm _ _
            _ = _ := h)

end

theorem finite_phase_sum {R } [Fintype R]
    (f : 𝓢(ℂ, ℂ)) (A) (b P : R → ℂ) :
    ∑ r : R, P r * inverseJacobian A • ∑' p : ℤ × ℤ,
      Real.fourierChar (inner ℝ (b r) (dualMap A (complexPoint (p.1 : ℝ) (p.2 : ℝ)))) •
        (𝓕 f) (dualMap A (complexPoint (p.1 : ℝ) (p.2 : ℝ))) =
    inverseJacobian A • ∑' p : ℤ × ℤ,
      (∑ r : R, P r * (Real.fourierChar (inner ℝ (b r)
        (dualMap A (complexPoint (p.1 : ℝ) (p.2 : ℝ)))) : ℂ)) *
        (𝓕 f) (dualMap A (complexPoint (p.1 : ℝ) (p.2 : ℝ))) := by
  classical
  have hs (r : R) : Summable (fun p : ℤ × ℤ =>
      P r * Real.fourierChar (inner ℝ (b r)
        (dualMap A (complexPoint (p.1 : ℝ) (p.2 : ℝ)))) •
        (𝓕 f) (dualMap A (complexPoint (p.1 : ℝ) (p.2 : ℝ)))) := by
    apply Summable.mul_left
    apply Summable.of_norm
    simpa  using by
        have hJ := show 0 < inverseJacobian A from abs_pos.mpr (inv_ne_zero A.toLinearEquiv.isUnit_det'.ne_zero)
        have hp := plane_lattice_summable_norm (𝓕 (affinePullback f A 0))
        have hn (p : ℤ × ℤ) :
            ‖(𝓕 (affinePullback f A 0)) (complexPoint p.1 p.2)‖ =
            inverseJacobian A * ‖(𝓕 f) (dualMap A (complexPoint p.1 p.2))‖ := by
          rw [fourier_affinePullback]
          simp [ abs_of_pos hJ]
        simp_rw [hn] at hp
        have hi := hp.mul_left (inverseJacobian A)⁻¹
        grind
  simp_rw [mul_smul_comm, ← tsum_mul_left]
  rw [← Finset.smul_sum, ← Summable.tsum_finsetSum (fun r _ => hs r)]
  congr 1
  apply tsum_congr
  intro p
  simp only [Circle.smul_def, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem actual_eisenstein_periodic_fourier (f : 𝓢(ℂ, ℂ)) (c : O) (hc : c ≠ 0)
    (P : O ⧸ Ideal.span {c} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) * f (eisEmbedding z) =
      (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
        (∑ r : O ⧸ Ideal.span {c}, P r *
          (Real.fourierChar (inner ℝ
            (eisEmbedding (GaussianShiftedPartition.representative c r))
            (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p)) : ℂ)) *
          (𝓕 f) (eisensteinDualFrequency (eisEmbedding c) (eisEmbedding_ne_zero hc) p) := by
  classical
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  rw [actual_eisenstein_periodic_poisson f c hc P]
  have h := finite_phase_sum f
    (eisensteinLatticeMap (eisEmbedding c) (eisEmbedding_ne_zero hc))
    (fun r => eisEmbedding (GaussianShiftedPartition.representative c r)) P
  rwa [eisenstein_inverseJacobian] at h

theorem dualMap_trans (A B) (z) :
    dualMap (A.trans B) z = dualMap B (dualMap A z) := by
  change (ContinuousLinearMap.adjoint
    (A.symm.toContinuousLinearMap.comp B.symm.toContinuousLinearMap)) z = _
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

theorem dual_basis_apply (w) (hw : w.im ≠ 0) (z) :
    dualMap (basisEquiv w hw) z =
      complexPoint z.re ((z.im - w.re * z.re) / w.im) := by
  apply ext_inner_left ℝ
  intro v
  rw [dualMap, ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ ((basisEquiv w hw).symm v) z = _
  simp only [basisEquiv_symm_apply, Complex.inner, complexPoint,
    Complex.mul_re,  Complex.conj_re, Complex.conj_im]
  ring

section
variable (c : ℂ)

section
variable (hc : c ≠ 0)

theorem dual_mul_apply (z) :
    dualMap (complexMulEquiv c hc) z = (starRingEnd ℂ c)⁻¹ * z := by
  apply ext_inner_left ℝ
  intro v
  rw [dualMap, ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (c⁻¹ * v) z = _
  simp only [Complex.inner, map_mul, map_inv₀]
  congr 1
  ring

theorem eisensteinDualFrequency_explicit (p) :
    eisensteinDualFrequency c hc p =
      complexPoint p.1 ((p.1 + 2 * p.2) / Real.sqrt 3) /
        starRingEnd ℂ c := by
  unfold eisensteinDualFrequency eisensteinLatticeMap scaledBasisEquiv
  rw [dualMap_trans, dual_basis_apply, dual_mul_apply]
  have he : complexPoint (complexPoint p.1 p.2).re
      (((complexPoint p.1 p.2).im - omega3.re *
        (complexPoint p.1 p.2).re) / omega3.im) =
      complexPoint p.1 ((p.1 + 2 * p.2) / Real.sqrt 3) := by
    apply Complex.ext
    · rfl
    · simp only [complexPoint, omega3_im]
      have hr : omega3.re = -(1 / 2) := by norm_num [omega3]
      grind
  grind

end

def explicitDualFrequency (p : ℤ × ℤ)  :=
  complexPoint p.1 ((p.1 + 2 * p.2) / Real.sqrt 3) /
    starRingEnd ℂ c

end

theorem actual_eisenstein_poisson_explicit (f : 𝓢(ℂ, ℂ)) (c : O) (hc : c ≠ 0)
    (P : O ⧸ Ideal.span {c} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
    letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    ∑' z : O, P (Ideal.Quotient.mk (Ideal.span {c}) z) * f (eisEmbedding z) =
      (2 / (Real.sqrt 3 * ‖eisEmbedding c‖ ^ 2)) • ∑' p : ℤ × ℤ,
        (∑ r : O ⧸ Ideal.span {c}, P r *
          (Real.fourierChar (inner ℝ
            (eisEmbedding (GaussianShiftedPartition.representative c r))
            (explicitDualFrequency (eisEmbedding c) p)) : ℂ)) *
          (𝓕 f) (explicitDualFrequency (eisEmbedding c) p) := by
  simpa only [eisensteinDualFrequency_explicit, explicitDualFrequency] using
    actual_eisenstein_periodic_fourier f c hc P

variable (W : 𝓢(ℝ, ℂ))

def radialTest : 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLM ℂ (Function.hasTemperateGrowth_norm_sq ℂ)
    ⟨1, 1, fun z => by
      simp only [pow_one, one_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg z)]
      nlinarith⟩ W

@[simp] theorem radialTest_apply (z : ℂ) :
    radialTest W z = W (‖z‖ ^ 2) := rfl

end EisensteinSchwartzPoisson

namespace IdealGaussCRT

section
variable {ι T : Type*}

noncomputable def coordinateAddChar [Fintype ι]
    (R : ι → Type*) [CommRing T] [∀ i, CommRing (R i)]
    (e : T ≃+* ∀ i, R i) (ψ : AddChar T ℂ) (i : ι) : AddChar (R i) ℂ := by
  classical
  exact {
    toFun := fun z => ψ (e.symm (Pi.single i z))
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro z w
      rw [Pi.single_add, map_add, AddChar.map_add_eq_mul] }

private theorem addChar_finite_sum [AddCommMonoid T]
    (ψ : AddChar T ℂ) (s) (f : ι → T) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]

section
variable [Fintype ι] (R : ι → Type*) [CommRing T]

theorem addChar_finite_crt_factor [∀ i, CommRing (R i)]
    (e : T ≃+* ∀ i, R i) (ψ) (x) :
    ψ x = ∏ i, coordinateAddChar R e ψ i (e x i) := by
  classical
  calc
    _ = _ := congrArg ψ (show ∑ i, e.symm (Pi.single i (e x i)) = x by rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]).symm
    _ = _ := addChar_finite_sum ψ _ _
    _ = _ := rfl

section
variable [∀ i, Field (R i)] [Fintype T] [∀ i, Fintype (R i)] (e : T ≃+* ∀ i, R i) (χ : ∀ i, MulChar (R i) ℂ) (ψ : AddChar T ℂ) (hχ : ∀ i, χ i ≠ 1) (h : T)
include hχ

theorem gauss_transform_finite_crt :
    ∑ x : T, (∏ i, χ i (e x i)) * ψ (h * x) =
      ∏ i, if e h i = 0 then 0 else
        (χ i (e h i))⁻¹ * gaussSum (χ i) (coordinateAddChar R e ψ i) := by
  classical
  calc
    _ =
        ∑ x : T, ∏ i, χ i (e x i) *
          coordinateAddChar R e ψ i (e h i * e x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [addChar_finite_crt_factor R e ψ (h * x)]
      simp only [map_mul, Pi.mul_apply, Finset.prod_mul_distrib]
    _ = _ :=
      Equiv.sum_comp e.toEquiv (fun z : ∀ i, R i =>
        ∏ i, χ i (z i) * coordinateAddChar R e ψ i (e h i * z i))
    _ = _ := by
        classical
        calc
          _ =
              _ := by
            simpa using (Fintype.prod_sum
              (fun i x => χ i x * (coordinateAddChar R e ψ) i _)).symm
          _ = _ := by
            apply Finset.prod_congr rfl
            intro i _
            exact OAI.ShortDraftFiniteGaussFourier.gauss_transform _ _ (hχ i) _

theorem gauss_transform_finite_crt_scalar :
    ∑ x : T, (∏ i, χ i (e x i)) * ψ (h * x) =
      (∏ i, χ i (e h i))⁻¹ *
        ∑ x : T, (∏ i, χ i (e x i)) * ψ x := by
  classical
  have hbase := gauss_transform_finite_crt R e χ ψ hχ (1 : T)
  simp only [one_mul, map_one, Pi.one_apply, one_ne_zero, ↓reduceIte,
    inv_one, one_mul] at hbase
  rw [gauss_transform_finite_crt R e χ ψ hχ h, hbase]
  have hlocal (i : ι) :
      (if e h i = 0 then 0 else
        (χ i (e h i))⁻¹ * gaussSum (χ i) (coordinateAddChar R e ψ i)) =
      (χ i (e h i))⁻¹ * gaussSum (χ i) (coordinateAddChar R e ψ i) := by
    split_ifs with hi
    · simp [hi]
    · rfl
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end

end

end

variable {ι A : Type*} [Fintype ι] [CommRing A] (P : ι → Ideal A) (hc : Pairwise (Function.onFun IsCoprime P))

noncomputable def quotientProdEquivPi :
    (A ⧸ ∏ i, P i) ≃+* ∀ i, A ⧸ P i :=
  (Ideal.quotEquivOfEq (by
      simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
        (s := Finset.univ) (J := P) (by
          intro i _ j _ hij
          exact hc hij)))).trans
    (Ideal.quotientInfRingEquivPiQuotient P hc)

@[simp] theorem quotientProdEquivPi_mk
    (a : A) (i : ι) :
    quotientProdEquivPi P hc (Ideal.Quotient.mk (∏ j, P j) a) i =
      Ideal.Quotient.mk (P i) a := by
  rfl
