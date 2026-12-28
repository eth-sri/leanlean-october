module

public import OAI.NumberTheory.DirichletL.Eisenstein.CorrespondenceEnergy

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace CubicEisenstein

lemma cubicBesselNormalizer_mul_cube (h p:Eis) (hp:p≠0) :
    cubicBesselNormalizer (h*p^3)= ‖eisEmbedding p‖ *cubicBesselNormalizer h := by
  have hr := norm_pos_iff.mpr (eisEmbedding_ne_zero hp)
  have hf:‖cuspFrequency (h*p^3)‖=‖cuspFrequency h‖*‖eisEmbedding p‖^3:=by
    rw [cuspFrequency_mul_right,norm_mul,map_pow,norm_pow]
  unfold cubicBesselNormalizer
  rw [show (2*Real.pi*‖cuspFrequency (h*p^3)‖:ℂ)= (‖eisEmbedding p‖^3:ℝ)*(2*Real.pi*‖cuspFrequency h‖:ℝ) by
      rw [hf]
      push_cast
      ring,Complex.mul_cpow_ofReal_nonneg (pow_nonneg hr.le 3) (by positivity),
    show ((‖OAI.ConcreteTraceCRT.eisEmbedding p‖ ^3:ℝ):ℂ)^(1/3:ℂ)=(‖OAI.ConcreteTraceCRT.eisEmbedding p‖ :ℂ) by
        calc
          _=_:=by
            simpa  using
              (Complex.ofReal_cpow (pow_nonneg hr.le 3) (1/3)).symm
          _=_:=by
            congr 1
            rw [←Real.rpow_natCast_mul hr.le 3]
            norm_num]
  push_cast
  ring

variable (p : Eis) (hp : p≠0)

theorem sourceArithmeticResidue_cube_of_eigenrelation
    (hU:∀w,cubeAverage p hp cubicSourceResidualFunction w=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*cubicSourceResidualFunction w)
    (h:Eis) (hh:h≠0) : sourceArithmeticResidue (h*p^3)=sourceArithmeticResidue h := by
  have ht:=show sourceResidualFourierCoefficient (h*p^3)=(‖eisEmbedding p‖:ℂ)*sourceResidualFourierCoefficient h by
      have hhp:h*p^3≠0:=by positivity
      have hr:0<‖eisEmbedding p‖:=norm_pos_iff.mpr (eisEmbedding_ne_zero hp)
      have hrC:(‖eisEmbedding p‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
      have hf:‖cuspFrequency (h*p^3)‖=‖cuspFrequency h‖*‖eisEmbedding p‖^3:=by
        rw [cuspFrequency_mul_right,norm_mul,map_pow,norm_pow]
      have hK:=schlafliBesselK_cubic_ne_zero _ (show 0<4*Real.pi*‖cuspFrequency h‖ from mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)))
      have he:=cubeSource_amplitude_of_eigenrelation p hp hU h 1 (by norm_num)
      simp only [sourceResidualFullModeAmplitude,ite_eq_right hhp,ite_eq_right hh,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_pow,mul_one,hf] at he
      have harg:4*Real.pi*(‖cuspFrequency h‖*‖eisEmbedding p‖^3)*(1/‖eisEmbedding p‖^3)=
          4*Real.pi*‖cuspFrequency h‖:=by field_simp
      rw [harg] at he
      have he':sourceResidualFourierCoefficient (h*p^3)/ ‖eisEmbedding p‖ ^3=
          (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceResidualFourierCoefficient h:=by
        grind
      have hn: Ideal.absNorm (Ideal.span {p}) =(‖eisEmbedding p‖:ℂ)^2:=by
        exact_mod_cast (eisEmbedding_norm_sq_eq_absNorm_span p).symm
      grind
  unfold sourceResidualFourierCoefficient at ht
  rw [cubicBesselNormalizer_mul_cube h p hp] at ht
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp))) (cubicBesselNormalizer_ne_zero h hh))
  grind

def cubeSourceDifference (w)  :=
  cubeAverage p hp cubicSourceResidualFunction w-
    (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*cubicSourceResidualFunction w

end CubicEisenstein

namespace FiniteAutomorphismCover

variable {G : Type*} [Group G] {ι : Type*}

section
variable (K R : Subgroup G) (a : ι → G ≃* G)

def common  :=
  K ⊓ ⨅i, R.comap (a i).toMonoidHom

lemma common_le_preimage (i) :
    common K R a ≤ R.comap (a i).toMonoidHom :=
  inf_le_right.trans (iInf_le _ i)

end

instance common_finiteIndex [Finite ι] (K R : Subgroup G) (a : ι → G ≃* G)
    [K.FiniteIndex] [R.FiniteIndex] : (common K R a).FiniteIndex := by
  let : (⨅i, R.comap (a i).toMonoidHom).FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun i => inferInstance)
  unfold common
  infer_instance

section
variable (K R : Subgroup G) (a : ι → G ≃* G) (i : ι)

def toSource : common K R a →* R where
  toFun h := ⟨a i h, common_le_preimage K R a i h.property⟩
  map_one' := Subtype.ext (map_one (a i))
  map_mul' x y := Subtype.ext (map_mul (a i) (x : G) y)

lemma toSource_range :
    (toSource K R a i).range =
      (common K R a).comap ((a i).symm.toMonoidHom.comp R.subtype) := by
  ext r
  constructor
  · rintro ⟨h,rfl⟩
    change (a i).symm (a i _) ∈ common K R a
    simp
  · intro hr
    refine ⟨⟨(a i).symm r,hr⟩,?_⟩
    apply Subtype.ext
    exact (a i).apply_symm_apply r

end

instance toSource_range_finiteIndex [Finite ι] (K R : Subgroup G) (a : ι → G ≃* G)
    [K.FiniteIndex] [R.FiniteIndex] (i : ι) : (toSource K R a i).range.FiniteIndex := by
  rw [toSource_range]
  infer_instance

variable (K R lengthScale : Subgroup G) (a : ι → G ≃* G) (e : R ≃* lengthScale) (i : ι)

def hom  :=
  lengthScale.subtype.comp (e.toMonoidHom.comp (toSource K R a i))

def target  :=
  (hom K R lengthScale a e i).range

lemma target_eq_map :
    target K R lengthScale a e i = ((toSource K R a i).range.map e.toMonoidHom).map lengthScale.subtype := by
  rw [target,hom,MonoidHom.range_comp,MonoidHom.range_comp]

def equiv :
    common K R a ≃* target K R lengthScale a e i :=
  MonoidHom.ofInjective (lengthScale.subtype_injective.comp (e.injective.comp (by
        intro x y hxy
        apply Subtype.ext
        exact (a i).injective (congrArg (fun r : R => (r : G)) hxy))))

end FiniteAutomorphismCover

namespace CubicKubota

open CubicEisenstein

open scoped MatrixGroups

theorem literalCube_zero_intertwines (p) (hp : p≠0) :
    IntegralCoverIntertwines (cubeKernelRangeEquiv p hp).symm (cubeAverageMatrix p hp 0) := by
  intro r
  let x := (MonoidHom.ofInjective (cubeKernelRightGlobal_injective p hp)).symm r
  rw [←MonoidHom.apply_ofInjective_symm (cubeKernelRightGlobal_injective p hp) r]
  let M := cubeKernelLeftGlobal p x
  let N := cubeKernelRightGlobal p hp x
  let z := cubeDilationRoot p
  have hz : z^2=eisEmbedding p^3 := cubeDilationRoot_sq p
  have hz0 : z≠0 := cubeDilationRoot_ne_zero p hp
  have he := cubeCorrespondence_entries p x.1
  change p^3*M 0 0=N 0 0*p^3 ∧ p^3*M 0 1=N 0 1 ∧
    M 1 0=N 1 0*p^3 ∧ M 1 1=N 1 1 at he
  have h01 := congrArg eisEmbedding he.2.1
  have h10 := congrArg eisEmbedding he.2.2.1
  simp only [map_mul,map_pow] at h01 h10
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      cubeAverageMatrix_entries,integralComplexMatrix_apply]
  · change z⁻¹*eisEmbedding (N 0 0)+ z⁻¹*(3*eisEmbedding 0) *eisEmbedding (N 1 0)=
      eisEmbedding (M 0 0)*z⁻¹+eisEmbedding (M 0 1)*0
    rw [congrArg eisEmbedding (mul_left_cancel₀ (pow_ne_zero 3 hp) (he.1.trans (mul_comm _ _))),map_zero]
    ring
  · change z⁻¹*eisEmbedding (N 0 1)+ z⁻¹*(3*eisEmbedding 0) *eisEmbedding (N 1 1)=
      eisEmbedding (M 0 0)*(z⁻¹*(3*eisEmbedding 0))+eisEmbedding (M 0 1)*z
    rw [←h01,←hz,map_zero]
    grind
  · change 0*eisEmbedding (N 0 0)+z*eisEmbedding (N 1 0)=
      eisEmbedding (M 1 0)*z⁻¹+eisEmbedding (M 1 1)*0
    grind
  · change 0*eisEmbedding (N 0 1)+z*eisEmbedding (N 1 1)=
      eisEmbedding (M 1 0)*(z⁻¹*(3*eisEmbedding 0))+eisEmbedding (M 1 1)*z
    rw [congrArg eisEmbedding he.2.2.2,map_zero]
    ring

lemma cubeTranslation_complex (q : ActualEisensteinCubic.O) :
    integralComplexMatrix (upperTranslation q)=complexTranslation (3*eisEmbedding q) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [integralComplexMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [upperTranslation, complexTranslation, map_ofNat]

lemma cubeAverageMatrix_factor_zero (p) (hp : p≠0) (q) :
    cubeAverageMatrix p hp q=cubeAverageMatrix p hp 0*
      integralComplexMatrix (upperTranslation q) := by
  rw [cubeTranslation_complex]
  simp only [cubeAverageMatrix,map_zero,mul_zero,show complexTranslation 0=1 by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [complexTranslation],mul_one]

end CubicKubota

namespace CubicEisenstein

open scoped MatrixGroups

section
variable {H J K : Subgroup (SL(2,ActualEisensteinCubic.O))} (e : H≃*J) (f : J≃*K) (g h : SL(2,ℂ)) (he : IntegralCoverIntertwines e g) (hf : IntegralCoverIntertwines f h)
include he hf

lemma integralCoverIntertwines_trans :
    IntegralCoverIntertwines (e.trans f) (h*g) := by
  intro x
  change h*g *integralComplexMatrix x=
    integralComplexMatrix (f (e x))*(h*g)
  rw [mul_assoc,he x,←mul_assoc,hf _,mul_assoc]

lemma integralConjugateMap_trans
    (q) :
    integralConjugateMap f h hf (integralConjugateMap e g he q)=
      integralConjugateMap (e.trans f) (h*g) (integralCoverIntertwines_trans e f g h he hf) q := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change integralOrbitProjection K (h• g•w)=integralOrbitProjection K ((h*g)•w)
    rw [mul_smul]

lemma integralConjugatePullback_trans
    (hH : H≤CubicKubota.levelThree) (hJ : J≤CubicKubota.levelThree)
    (hK : K≤CubicKubota.levelThree) (F : IntegralQuotientL2 K) :
    integralConjugatePullback e g he hH hJ (integralConjugatePullback f h hf hJ hK F)=
      integralConjugatePullback (e.trans f) (h*g) (integralCoverIntertwines_trans e f g h he hf) hH hK F := by
  apply Lp.ext
  filter_upwards [integralConjugatePullback_ae e g he hH hJ (integralConjugatePullback f h hf hJ hK F),
    (integralConjugateMap_measurePreserving e g he hH hJ).quasiMeasurePreserving.ae_eq_comp
          (integralConjugatePullback_ae f h hf hJ hK F),integralConjugatePullback_ae (e.trans f) (h*g)
      (integralCoverIntertwines_trans e f g h he hf) hH hK F] with q ho hi ht
  dsimp only [Function.comp_def] at hi
  rw [ho,hi,ht,integralConjugateMap_trans]

end

section
variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel) [J.IsFiniteRelIndex globalKubotaKernel] (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

def kernelCoverLeg :
    KernelQuotientL2→L[ℂ]IntegralQuotientL2 H :=
  (integralConjugatePullback e g he (hHK.trans globalKubotaKernel_le_levelThree)
    (hJK.trans globalKubotaKernel_le_levelThree)).toContinuousLinearMap.comp
      (integralCoverPullback hJK globalKubotaKernel_le_levelThree)

lemma kernelCoverLeg_adjoint_apply
    (F) :
    ContinuousLinearMap.adjoint (kernelCoverLeg hHK hJK e g he) F=
      integralCoverTrace hJK globalKubotaKernel_le_levelThree
        (integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he)
          (hJK.trans globalKubotaKernel_le_levelThree) (hHK.trans globalKubotaKernel_le_levelThree) F) := by
  apply ext_inner_right ℂ
  intro G
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ F (integralConjugatePullback e g he
    (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree)
    (integralCoverPullback hJK globalKubotaKernel_le_levelThree G))=_
  rw [integralConjugatePullback_pairing]
  exact (ContinuousLinearMap.adjoint_inner_left (integralCoverPullback hJK globalKubotaKernel_le_levelThree) G _).symm

end

theorem kernelCoverLeg_adjoint_comp {H Ji Jj }
    (hHK : H≤globalKubotaKernel) (hiK : Ji≤globalKubotaKernel) (hjK : Jj≤globalKubotaKernel)
    [Ji.IsFiniteRelIndex globalKubotaKernel] [Jj.IsFiniteRelIndex globalKubotaKernel]
    (ei) (ej) (gi gj)
    (hei : IntegralCoverIntertwines ei gi) (hej : IntegralCoverIntertwines ej gj) :
    (ContinuousLinearMap.adjoint (kernelCoverLeg hHK hjK ej gj hej)).comp
      (kernelCoverLeg hHK hiK ei gi hei)=
        kernelCorrespondenceL2 hjK hiK (ej.symm.trans ei) (gi*gj⁻¹)
          (integralCoverIntertwines_trans ej.symm ei gj⁻¹ gi
            (integralCoverIntertwines_inverse ej gj hej) hei) := by
  apply ContinuousLinearMap.ext
  intro F
  change ContinuousLinearMap.adjoint (kernelCoverLeg hHK hjK ej gj hej)
    (kernelCoverLeg hHK hiK ei gi hei F)=_
  rw [kernelCoverLeg_adjoint_apply]
  change integralCoverTrace hjK globalKubotaKernel_le_levelThree
    (integralConjugatePullback ej.symm gj⁻¹ (integralCoverIntertwines_inverse ej gj hej)
      (hjK.trans globalKubotaKernel_le_levelThree) (hHK.trans globalKubotaKernel_le_levelThree)
      (integralConjugatePullback ei gi hei
        (hHK.trans globalKubotaKernel_le_levelThree) (hiK.trans globalKubotaKernel_le_levelThree)
        (integralCoverPullback hiK globalKubotaKernel_le_levelThree F)))=_
  rw [integralConjugatePullback_trans]
  rfl

end CubicEisenstein

open scoped MatrixGroups

namespace CubicKubota

open CubicEisenstein

abbrev CubeResidues (p : ActualEisensteinCubic.O) := ActualEisensteinCubic.O ⧸ Ideal.span {p^3}

variable (p : ActualEisensteinCubic.O)

def cubeCommonAutomorphism (r : CubeResidues p) : SL(2,ActualEisensteinCubic.O) ≃* SL(2,ActualEisensteinCubic.O) :=
  MulAut.conj (upperTranslation (GaussianShiftedPartition.representative (p^3) r))

variable (hp : p≠0)

def cubeCommonCover  :=
  FiniteAutomorphismCover.common globalKubotaKernel
    (cubeKernelRightGlobal p hp).range (cubeCommonAutomorphism p)

lemma cubeCommonCover_le : cubeCommonCover p hp≤globalKubotaKernel :=
  inf_le_left

variable (r : CubeResidues p)

def cubeCommonTarget  :=
  FiniteAutomorphismCover.target globalKubotaKernel
    (cubeKernelRightGlobal p hp).range (cubeKernelLeftGlobal p).range
    (cubeCommonAutomorphism p) (cubeKernelRangeEquiv p hp).symm r

def cubeCommonEquiv :
    cubeCommonCover p hp≃*cubeCommonTarget p hp r :=
  FiniteAutomorphismCover.equiv globalKubotaKernel
    (cubeKernelRightGlobal p hp).range (cubeKernelLeftGlobal p).range
    (cubeCommonAutomorphism p) (cubeKernelRangeEquiv p hp).symm r
