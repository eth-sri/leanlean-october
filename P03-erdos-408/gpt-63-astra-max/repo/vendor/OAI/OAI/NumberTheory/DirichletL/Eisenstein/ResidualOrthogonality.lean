module

public import OAI.NumberTheory.DirichletL.Eisenstein.CorrespondenceEnergy

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace CubicEisenstein

section
open scoped MatrixGroups
open CubicKubota

lemma positive_cube_cpow_third (r:ℝ) (hr:0<r) :
    ((r^3:ℝ):ℂ)^(1/3:ℂ)=(r:ℂ) := by
  calc
    _=(((r^3) ^ᵣ (1/3):ℝ):ℂ):=by
      simpa using Complex.ofReal_cpow (pow_nonneg hr.le 3) (1/3) |>.symm
    _=_:=by
      congr 1
      rw [←Real.rpow_natCast_mul hr.le 3]
      norm_num

lemma cubicBesselNormalizer_mul_cube (h p:Eis) (hp:p≠0) :
    cubicBesselNormalizer (h*p^3)=(‖eisEmbedding p‖:ℂ)*cubicBesselNormalizer h := by
  have hr :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hp
  have hf:‖cuspFrequency <| h*p^3‖=‖cuspFrequency h‖*‖eisEmbedding p‖^3:=by
    rw [cuspFrequency_mul_right,norm_mul,map_pow,norm_pow]
  have ha:0≤2*Real.pi*‖cuspFrequency h‖:=by positivity
  have he:(2*Real.pi*‖cuspFrequency <| h*p^3‖:ℂ)=
      ((‖eisEmbedding p‖^3:ℝ):ℂ)*((2*Real.pi*‖cuspFrequency h‖:ℝ):ℂ):=by
    rw [hf]
    push_cast
    ring
  unfold cubicBesselNormalizer
  rw [he,Complex.mul_cpow_ofReal_nonneg (pow_nonneg hr.le 3) ha,
    positive_cube_cpow_third _ hr]
  push_cast
  ring

theorem sourceArithmeticResidue_cube_of_eigenrelation (p:Eis) (hp:p≠0)
    (hU:∀w:HyperbolicSpace,cubeAverage p hp cubicSourceResidualFunction w=
      (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*cubicSourceResidualFunction w)
    (h:Eis) (hh:h≠0) : sourceArithmeticResidue (h*p^3)=sourceArithmeticResidue h := by
  have ht:=sourceResidualFourierCoefficient_cube_of_eigenrelation p hp hU h hh
  unfold sourceResidualFourierCoefficient at ht
  rw [cubicBesselNormalizer_mul_cube h p hp] at ht
  apply mul_left_cancel₀ <| mul_ne_zero (Complex.ofReal_ne_zero.mpr <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hp) <| cubicBesselNormalizer_ne_zero h hh
  simpa only [mul_assoc] using ht

end
open scoped MatrixGroups
open CubicKubota EisensteinCuspModThree

variable (p:Eis)

section
variable (hp:p≠0)

def cubeSourceDifference (w:HyperbolicSpace) : ℂ :=
  cubeAverage p hp cubicSourceResidualFunction w-
    (Ideal.absNorm ⟮p⟯:ℂ)⁻¹*cubicSourceResidualFunction w

lemma cubeSourceDifference_continuous :
    Continuous <| cubeSourceDifference p hp :=
  cubeAverage_continuous p hp cubicSourceResidualFunction cubicSourceResidualFunction_continuous |>.sub
    <| continuous_const.mul cubicSourceResidualFunction_continuous

end

lemma cubeSourceDifference_decay (hp:Prime p) (hprimary:lambda^2∣p-1)
    (K:ℝ) (hK:0≤K)
    (hrep:∀j:Fin 3,∀z:ℂ,∀v:ℝ,∀hv:0<v,(‖eisEmbedding p‖^3)⁻¹≤v→
      ‖sourceCuspRemainder (cuspRepresentative j) z v hv‖≤K/v^3)
    (M:SL(2,Eis)) (z:ℂ) (v:ℝ) (hv:0<v) (hv1:1≤v) :
    ‖cubeSourceDifference p hp.ne_zero <| integralComplexMatrix M • upperPoint z v hv‖≤
      K*(‖eisEmbedding p‖^9+(Ideal.absNorm <| Ideal.span {p}:ℝ)⁻¹)/v^3 :=
  cubeSource_difference_decay_from_representatives p hp hprimary K hK hrep M z v hv hv1

end CubicEisenstein

namespace FiniteAutomorphismCover
variable {G : Type*} [Group G] {ι : Type*}

section
variable (K R : Subgroup G) (a : ι → G ≃* G)

def common : Subgroup G :=
  K ⊓ ⨅i, R.comap (a i).toMonoidHom

lemma common_le : common K R a ≤ K :=
  inf_le_left

lemma common_le_preimage (i : ι) :
    common K R a ≤ R.comap (a i).toMonoidHom :=
  inf_le_right.trans <| iInf_le _ i

end

instance common_finiteIndex [Finite ι] (K R : Subgroup G) (a : ι → G ≃* G)
    [K.FiniteIndex] [R.FiniteIndex] : common K R a |>.FiniteIndex := by
  let : (⨅i, R.comap (a i).toMonoidHom).FiniteIndex :=
    Subgroup.finiteIndex_iInf fun i => inferInstance
  unfold common
  infer_instance

section
variable (K R : Subgroup G) (a : ι → G ≃* G) (i : ι)

def toSource : common K R a →* R where
  toFun h := ⟨a i (h : G), common_le_preimage K R a i h.property⟩
  map_one' := Subtype.ext <| map_one <| a i
  map_mul' x y := Subtype.ext <| map_mul (a i) (x : G) (y : G)

lemma toSource_injective :
    Function.Injective <| toSource K R a i := by
  intro x y hxy
  apply Subtype.ext
  exact a i |>.injective <| congrArg (fun r : R => (r : G)) hxy

lemma toSource_range :
    (toSource K R a i).range =
      (common K R a).comap (a i |>.symm.toMonoidHom.comp R.subtype) := by
  ext r
  constructor
  · rintro ⟨h,rfl⟩
    change (a i).symm (a i (h : G)) ∈ common K R a
    simpa only [MulEquiv.symm_apply_apply] using h.property
  · intro hr
    refine ⟨⟨a i |>.symm (r : G),hr⟩,?_⟩
    apply Subtype.ext
    exact a i |>.apply_symm_apply (r : G)

end

instance toSource_range_finiteIndex [Finite ι] (K R : Subgroup G) (a : ι → G ≃* G)
    [K.FiniteIndex] [R.FiniteIndex] (i : ι) : toSource K R a i |>.range.FiniteIndex := by
  rw [toSource_range]
  infer_instance

section
variable (K R lengthScale : Subgroup G) (a : ι → G ≃* G) (e : R ≃* lengthScale)

section
variable (i : ι)

def hom :
    common K R a →* G :=
  lengthScale.subtype.comp <| e.toMonoidHom.comp <| toSource K R a i

lemma hom_injective :
    Function.Injective <| hom K R lengthScale a e i :=
  lengthScale.subtype_injective.comp <| e.injective.comp <| toSource_injective K R a i

def target : Subgroup G :=
  hom K R lengthScale a e i |>.range

lemma target_le :
    target K R lengthScale a e i ≤ lengthScale := by
  rintro x ⟨h,rfl⟩
  exact e (toSource K R a i h) |>.property

end

lemma target_le_common_ambient (hLK : lengthScale ≤ K) (i : ι) : target K R lengthScale a e i ≤ K :=
  target_le K R lengthScale a e i |>.trans hLK

lemma target_eq_map (i : ι) :
    target K R lengthScale a e i = (toSource K R a i |>.range.map e.toMonoidHom).map lengthScale.subtype := by
  rw [target,hom,MonoidHom.range_comp,MonoidHom.range_comp]

end

instance target_finiteIndex [Finite ι] (K R lengthScale : Subgroup G) (a : ι → G ≃* G)
    (e : R ≃* lengthScale) [K.FiniteIndex] [R.FiniteIndex] [lengthScale.FiniteIndex] (i : ι) :
    target K R lengthScale a e i |>.FiniteIndex := by
  let : toSource K R a i |>.range.map e.toMonoidHom |>.FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective _ e.surjective
  constructor
  rw [target_eq_map,Subgroup.index_map_subtype]
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

def equiv (K R lengthScale : Subgroup G) (a : ι → G ≃* G) (e : R ≃* lengthScale) (i : ι) :
    common K R a ≃* target K R lengthScale a e i :=
  MonoidHom.ofInjective <| hom_injective K R lengthScale a e i

end FiniteAutomorphismCover

namespace CubicKubota
open scoped MatrixGroups
open CubicEisenstein

section
variable (p : ActualEisensteinCubic.O) (hp : p≠0)

lemma literalCube_zero_pair (x : cubeKernelCorrespondence p) :
    cubeAverageMatrix p hp 0*integralComplexMatrix (cubeKernelRightGlobal p hp x)=
      integralComplexMatrix (cubeKernelLeftGlobal p x)*cubeAverageMatrix p hp 0 := by
  let M := cubeKernelLeftGlobal p x
  let N := cubeKernelRightGlobal p hp x
  let z := cubeDilationRoot p
  have hz := cubeDilationRoot_sq p
  have hz0 : z≠0 := cubeDilationRoot_ne_zero p hp
  have he := cubeCorrespondence_entries p x.1
  change p^3*M 0 0=N 0 0*p^3 ∧ p^3*M 0 1=N 0 1 ∧
    M 1 0=N 1 0*p^3 ∧ M 1 1=N 1 1 at he
  have h00 :=
    congrArg eisEmbedding <| mul_left_cancel₀ (pow_ne_zero 3 hp) <| he.1.trans <| mul_comm _ _
  have h01 := congrArg eisEmbedding he.2.1
  have h10 := congrArg eisEmbedding he.2.2.1
  have h11 := congrArg eisEmbedding he.2.2.2
  simp only [map_mul,map_pow] at h01 h10
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      cubeAverageMatrix_entries,integralComplexMatrix_apply]
  · change z⁻¹*eisEmbedding (N 0 0)+z⁻¹*(3*eisEmbedding 0)*eisEmbedding (N 1 0)=
      eisEmbedding (M 0 0)*z⁻¹+eisEmbedding (M 0 1)*0
    rw [h00,map_zero]
    ring
  · change z⁻¹*eisEmbedding (N 0 1)+z⁻¹*(3*eisEmbedding 0)*eisEmbedding (N 1 1)=
      eisEmbedding (M 0 0)*(z⁻¹*(3*eisEmbedding 0))+eisEmbedding (M 0 1)*z
    rw [←h01,←hz,map_zero]
    field_simp [hz0]
    ; ring
  · change 0*eisEmbedding (N 0 0)+z*eisEmbedding (N 1 0)=
      eisEmbedding (M 1 0)*z⁻¹+eisEmbedding (M 1 1)*0
    rw [h10,←hz]
    field_simp [hz0]
    ; ring
  · change 0*eisEmbedding (N 0 1)+z*eisEmbedding (N 1 1)=
      eisEmbedding (M 1 0)*(z⁻¹*(3*eisEmbedding 0))+eisEmbedding (M 1 1)*z
    rw [h11,map_zero]
    ring

theorem literalCube_zero_intertwines :
    IntegralCoverIntertwines (cubeKernelRangeEquiv p hp).symm <| cubeAverageMatrix p hp 0 := by
  intro r
  let x := MonoidHom.ofInjective (cubeKernelRightGlobal_injective p hp) |>.symm r
  change cubeAverageMatrix p hp 0*integralComplexMatrix (r:SL(2,ActualEisensteinCubic.O))=
    integralComplexMatrix (cubeKernelLeftGlobal p x)*cubeAverageMatrix p hp 0
  rw [←MonoidHom.apply_ofInjective_symm (cubeKernelRightGlobal_injective p hp) r]
  exact literalCube_zero_pair p hp x

end

lemma cubeTranslation_complex (q : ActualEisensteinCubic.O) :
    integralComplexMatrix (upperTranslation q:SL(2,ActualEisensteinCubic.O))=complexTranslation (3*eisEmbedding q) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [integralComplexMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [upperTranslation, complexTranslation, map_ofNat]

variable (p : ActualEisensteinCubic.O) (hp : p≠0) (q : ActualEisensteinCubic.O)

lemma cubeAverageMatrix_factor_zero :
    cubeAverageMatrix p hp q=cubeAverageMatrix p hp 0*
      integralComplexMatrix (upperTranslation q:SL(2,ActualEisensteinCubic.O)) := by
  rw [cubeTranslation_complex]
  simp only [cubeAverageMatrix,map_zero,mul_zero,show complexTranslation 0=1 by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [complexTranslation],mul_one]

theorem literalCube_summand_intertwines
    (A : SL(2,ActualEisensteinCubic.O)) (r : cubeKernelRightGlobal p hp |>.range)
    (hA : (upperTranslation q:SL(2,ActualEisensteinCubic.O))*A=(r:SL(2,ActualEisensteinCubic.O))*(upperTranslation q:SL(2,ActualEisensteinCubic.O))) :
    cubeAverageMatrix p hp q*integralComplexMatrix A=
      integralComplexMatrix (cubeKernelRangeEquiv p hp |>.symm r:SL(2,ActualEisensteinCubic.O))*cubeAverageMatrix p hp q := by
  have hAc := congrArg integralComplexMatrix hA
  simp only [map_mul] at hAc
  rw [cubeAverageMatrix_factor_zero,mul_assoc,hAc,←mul_assoc,
    literalCube_zero_intertwines p hp r,mul_assoc]

end CubicKubota

namespace CubicEisenstein
open scoped MatrixGroups InnerProductSpace

section
variable {H J K : Subgroup (SL(2,ActualEisensteinCubic.O))} (e : H≃*J) (f : J≃*K) (g h : SL(2,ℂ))
  (he : IntegralCoverIntertwines e g) (hf : IntegralCoverIntertwines f h)
include he hf

lemma integralCoverIntertwines_trans :
    IntegralCoverIntertwines (e.trans f) <| h*g := by
  intro x
  change h*g*integralComplexMatrix (x:SL(2,ActualEisensteinCubic.O))=
    integralComplexMatrix (f <| e x:SL(2,ActualEisensteinCubic.O))*(h*g)
  rw [mul_assoc,he x,←mul_assoc,hf <| e x,mul_assoc]

lemma integralConjugateMap_trans (q : IntegralOrbitQuotient H) :
    integralConjugateMap f h hf (integralConjugateMap e g he q)=
      integralConjugateMap (e.trans f) (h*g) (integralCoverIntertwines_trans e f g h he hf) q := by
  induction q using Quotient.inductionOn with
  | _ w =>
    change integralOrbitProjection K (h•(g•w))=integralOrbitProjection K ((h*g)•w)
    rw [mul_smul]

lemma integralConjugatePullback_trans
    (hH : H≤CubicKubota.levelThree) (hJ : J≤CubicKubota.levelThree)
    (hK : K≤CubicKubota.levelThree) (F : IntegralQuotientL2 K) :
    integralConjugatePullback e g he hH hJ (integralConjugatePullback f h hf hJ hK F)=
      integralConjugatePullback (e.trans f) (h*g) (integralCoverIntertwines_trans e f g h he hf) hH hK F := by
  apply Lp.ext
  filter_upwards [integralConjugatePullback_ae e g he hH hJ (integralConjugatePullback f h hf hJ hK F),
    (integralConjugateMap_measurePreserving e g he hH hJ |>.quasiMeasurePreserving.ae_eq_comp
      <| integralConjugatePullback_ae f h hf hJ hK F),integralConjugatePullback_ae (e.trans f) (h*g)
      (integralCoverIntertwines_trans e f g h he hf) hH hK F] with q ho hi ht
  dsimp only [Function.comp_def] at hi
  rw [ho,hi,ht,integralConjugateMap_trans]

end

section
variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤globalKubotaKernel)
  (hJK : J≤globalKubotaKernel) [J.IsFiniteRelIndex globalKubotaKernel] (e : H≃*J) (g : SL(2,ℂ))
  (he : IntegralCoverIntertwines e g)

def kernelCoverLeg :
    KernelQuotientL2→L[ℂ]IntegralQuotientL2 H :=
  integralConjugatePullback e g he (hHK.trans globalKubotaKernel_le_levelThree)
    (hJK.trans globalKubotaKernel_le_levelThree) |>.toContinuousLinearMap.comp
      <| integralCoverPullback hJK globalKubotaKernel_le_levelThree

lemma kernelCoverLeg_representative
    (F : KernelQuotientL2) (f : KernelQuotient→ℂ)
    (hrep : F=ᵐ[integralQuotientVolume globalKubotaKernel]f) :
    kernelCoverLeg hHK hJK e g he F=ᵐ[integralQuotientVolume H]
      fun q=>f <| integralCoverMap hJK <| integralConjugateMap e g he q := by
  exact integralConjugatePullback_ae e g he
    (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree) _ |>.trans
    <| integralConjugateMap_measurePreserving e g he
      (hHK.trans globalKubotaKernel_le_levelThree)
      (hJK.trans globalKubotaKernel_le_levelThree) |>.quasiMeasurePreserving.ae_eq_comp <| integralCoverPullback_ae hJK globalKubotaKernel_le_levelThree F |>.trans
        <| integralCoverMap_quasiMeasurePreserving hJK globalKubotaKernel_le_levelThree |>.ae_eq_comp hrep

lemma kernelCoverLeg_adjoint_apply (F : IntegralQuotientL2 H) :
    ContinuousLinearMap.adjoint (kernelCoverLeg hHK hJK e g he) F=
      integralCoverTrace hJK globalKubotaKernel_le_levelThree
        (integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he)
          (hJK.trans globalKubotaKernel_le_levelThree) (hHK.trans globalKubotaKernel_le_levelThree) F) := by
  apply ext_inner_right ℂ
  intro G
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ F (integralConjugatePullback e g he
    (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree)
    <| integralCoverPullback hJK globalKubotaKernel_le_levelThree G)=_
  rw [integralConjugatePullback_pairing]
  exact ContinuousLinearMap.adjoint_inner_left (integralCoverPullback hJK globalKubotaKernel_le_levelThree) G _ |>.symm

end

theorem kernelCoverLeg_adjoint_comp {H Ji Jj : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hiK : Ji≤globalKubotaKernel) (hjK : Jj≤globalKubotaKernel)
    [Ji.IsFiniteRelIndex globalKubotaKernel] [Jj.IsFiniteRelIndex globalKubotaKernel]
    (ei : H≃*Ji) (ej : H≃*Jj) (gi gj : SL(2,ℂ))
    (hei : IntegralCoverIntertwines ei gi) (hej : IntegralCoverIntertwines ej gj) :
    (ContinuousLinearMap.adjoint <| kernelCoverLeg hHK hjK ej gj hej).comp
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
      <| integralConjugatePullback ei gi hei
        (hHK.trans globalKubotaKernel_le_levelThree) (hiK.trans globalKubotaKernel_le_levelThree)
        <| integralCoverPullback hiK globalKubotaKernel_le_levelThree F)=_
  rw [integralConjugatePullback_trans]
  rfl

end CubicEisenstein
open scoped MatrixGroups

namespace CubicKubota
open CubicEisenstein

variable (p : ActualEisensteinCubic.O)

abbrev CubeResidues := ActualEisensteinCubic.O ⧸ ⟮p^3⟯

def cubeCommonAutomorphism (r : CubeResidues p) : SL(2,ActualEisensteinCubic.O) ≃* SL(2,ActualEisensteinCubic.O) :=
  MulAut.conj (upperTranslation <| GaussianShiftedPartition.representative (p^3) r:SL(2,ActualEisensteinCubic.O))

variable (hp : p≠0)

def cubeCommonCover : Subgroup (SL(2,ActualEisensteinCubic.O)) :=
  FiniteAutomorphismCover.common globalKubotaKernel
    (cubeKernelRightGlobal p hp).range <| cubeCommonAutomorphism p

lemma cubeCommonCover_le : cubeCommonCover p hp≤globalKubotaKernel :=
  FiniteAutomorphismCover.common_le _ _ _

lemma cubeCommonCover_finiteIndex : cubeCommonCover p hp |>.FiniteIndex := by
  let := globalKubotaKernel_finiteIndex
  let := finite_quotient_span <| pow_ne_zero 3 hp
  let := cubeKernelGlobal_finite_covers p hp |>.2
  exact FiniteAutomorphismCover.common_finiteIndex _ _ _

variable (r : CubeResidues p)

def cubeCommonTarget : Subgroup (SL(2,ActualEisensteinCubic.O)) :=
  FiniteAutomorphismCover.target globalKubotaKernel
    (cubeKernelRightGlobal p hp).range (cubeKernelLeftGlobal p).range
    (cubeCommonAutomorphism p) (cubeKernelRangeEquiv p hp).symm r

lemma cubeCommonTarget_le :
    cubeCommonTarget p hp r≤globalKubotaKernel :=
  FiniteAutomorphismCover.target_le_common_ambient _ _ _ _ _ (cubeKernelLeftGlobal_le p) r

lemma cubeCommonTarget_finiteIndex :
    cubeCommonTarget p hp r |>.FiniteIndex := by
  let := globalKubotaKernel_finiteIndex
  let := finite_quotient_span <| pow_ne_zero 3 hp
  let := cubeKernelGlobal_finite_covers p hp |>.1
  let := cubeKernelGlobal_finite_covers p hp |>.2
  apply FiniteAutomorphismCover.target_finiteIndex

def cubeCommonEquiv :
    cubeCommonCover p hp≃*cubeCommonTarget p hp r :=
  FiniteAutomorphismCover.equiv globalKubotaKernel
    (cubeKernelRightGlobal p hp).range (cubeKernelLeftGlobal p).range
    (cubeCommonAutomorphism p) (cubeKernelRangeEquiv p hp).symm r

lemma cubeCommon_intertwines :
    IntegralCoverIntertwines (cubeCommonEquiv p hp r)
      <| cubeAverageMatrix p hp <| GaussianShiftedPartition.representative (p^3) r := by
  intro h
  let q := GaussianShiftedPartition.representative (p^3) r
  let rh := FiniteAutomorphismCover.toSource globalKubotaKernel
    (cubeKernelRightGlobal p hp).range (cubeCommonAutomorphism p) r h
  have hA : (upperTranslation q:SL(2,ActualEisensteinCubic.O))*(h:SL(2,ActualEisensteinCubic.O))=
      (rh:SL(2,ActualEisensteinCubic.O))*(upperTranslation q:SL(2,ActualEisensteinCubic.O)) := by
    change (upperTranslation q:SL(2,ActualEisensteinCubic.O))*(h:SL(2,ActualEisensteinCubic.O))=
      (upperTranslation q:SL(2,ActualEisensteinCubic.O))*(h:SL(2,ActualEisensteinCubic.O))*(upperTranslation q:SL(2,ActualEisensteinCubic.O))⁻¹*
        (upperTranslation q:SL(2,ActualEisensteinCubic.O))
    simp only [mul_assoc,inv_mul_cancel,mul_one]
  apply literalCube_summand_intertwines <;> assumption

end CubicKubota

section

namespace CubicEisenstein
open CubicKubota

lemma cubicSourceResidualFunction_kernel_invariant (M : globalKubotaKernel)
    (w : HyperbolicSpace) :
    cubicSourceResidualFunction (integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • w)=
      cubicSourceResidualFunction w := by
  obtain ⟨hM,hchar⟩ := globalKubotaKernel_mem (M:SL(2,ActualEisensteinCubic.O)) |>.mp M.property
  have h := cubicSourceResidualFunction_automorphy
    ⟨(M:SL(2,ActualEisensteinCubic.O)),levelThree_le_levelTwo hM⟩ w
  rw [levelTwoComplexCharacter_restrict ⟨(M:SL(2,ActualEisensteinCubic.O)),hM⟩,hchar,one_mul] at h
  exact h

def cubicSourceQuotientFunction : KernelQuotient→ℂ :=
  Quotient.lift cubicSourceResidualFunction <| by
    rintro w u ⟨h,rfl⟩
    exact cubicSourceResidualFunction_kernel_invariant h w |>.symm

lemma cubicSourceQuotientFunction_measurable : Measurable cubicSourceQuotientFunction := by
  exact cubicSourceResidualFunction_continuous.measurable

lemma cubicSourceQuotientFunction_represents :
    kernelSourceProjection cubicEisensteinResidue=ᵐ[integralQuotientVolume globalKubotaKernel]
      cubicSourceQuotientFunction := by
  unfold integralQuotientVolume
  apply ae_map_iff (measurable_integralOrbitProjection _).aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      cubicSourceQuotientFunction_measurable) |>.mpr
  exact ae_restrict_of_ae cubicSourceResidualFunction_represents_projection

end CubicEisenstein

namespace CubicKubota
open CubicEisenstein

variable (p : ActualEisensteinCubic.O)

abbrev CubeLegIndex := Option <| CubeResidues p

section
variable (hp : p≠0)

def cubeLegTarget : CubeLegIndex p→Subgroup (SL(2,ActualEisensteinCubic.O))
  | none => cubeCommonCover p hp
  | some r => cubeCommonTarget p hp r

lemma cubeLegTarget_le (i : CubeLegIndex p) :
    cubeLegTarget p hp i≤globalKubotaKernel := by
  cases i with
  | none => exact cubeCommonCover_le p hp
  | some r => exact cubeCommonTarget_le p hp r

lemma cubeLegTarget_finiteIndex (i : CubeLegIndex p) :
    cubeLegTarget p hp i |>.FiniteIndex := by
  cases i with
  | none => exact cubeCommonCover_finiteIndex p hp
  | some r => exact cubeCommonTarget_finiteIndex p hp r

def cubeLegEquiv : (i : CubeLegIndex p)→
    cubeCommonCover p hp≃*cubeLegTarget p hp i
  | none => MulEquiv.refl _
  | some r => cubeCommonEquiv p hp r

def cubeLegMatrix : CubeLegIndex p→SL(2,ℂ)
  | none => 1
  | some r => cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r)

lemma cubeLeg_intertwines (i : CubeLegIndex p) :
    IntegralCoverIntertwines (cubeLegEquiv p hp i) <| cubeLegMatrix p hp i := by
  cases i with
  | none =>
    intro h
    change 1*integralComplexMatrix (h:SL(2,ActualEisensteinCubic.O))=integralComplexMatrix (h:SL(2,ActualEisensteinCubic.O))*1
    simp
  | some r => exact cubeCommon_intertwines p hp r

def cubeLeg (i : CubeLegIndex p) :
    KernelQuotientL2→L[ℂ]IntegralQuotientL2 (cubeCommonCover p hp) := by
  letI := cubeLegTarget_finiteIndex p hp i
  letI : cubeLegTarget p hp i |>.IsFiniteRelIndex globalKubotaKernel :=
    Subgroup.isFiniteRelIndex_of_finiteIndex
  exact kernelCoverLeg (cubeCommonCover_le p hp) (cubeLegTarget_le p hp i)
    (cubeLegEquiv p hp i) (cubeLegMatrix p hp i) <| cubeLeg_intertwines p hp i

end

def cubeLegCoefficient : CubeLegIndex p→ℂ
  | none => -(Ideal.absNorm ⟮p⟯:ℂ)⁻¹
  | some _ => (Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3

variable (hp : p≠0)

section
variable (i : CubeLegIndex p)

def cubeLegQuotientFunction :
    IntegralOrbitQuotient (cubeCommonCover p hp)→ℂ :=
  fun q=>cubicSourceQuotientFunction
    <| integralCoverMap (cubeLegTarget_le p hp i)
      <| integralConjugateMap (cubeLegEquiv p hp i) (cubeLegMatrix p hp i)
        (cubeLeg_intertwines p hp i) q

lemma cubeLegQuotientFunction_projection (w : HyperbolicSpace) :
    cubeLegQuotientFunction p hp i (integralOrbitProjection (cubeCommonCover p hp) w)=
      cubicSourceResidualFunction (cubeLegMatrix p hp i • w) := rfl

lemma cubeLegQuotientFunction_measurable :
    Measurable <| cubeLegQuotientFunction p hp i :=
  cubicSourceQuotientFunction_measurable.comp
    <| integralCoverMap_measurable (cubeLegTarget_le p hp i) |>.comp
      <| integralConjugateMap_measurable _ _ _

lemma cubeLeg_representative :
    cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue)
      =ᵐ[integralQuotientVolume (cubeCommonCover p hp)]cubeLegQuotientFunction p hp i := by
  let := cubeLegTarget_finiteIndex p hp i
  let : cubeLegTarget p hp i |>.IsFiniteRelIndex globalKubotaKernel :=
    Subgroup.isFiniteRelIndex_of_finiteIndex
  exact kernelCoverLeg_representative (cubeCommonCover_le p hp) (cubeLegTarget_le p hp i)
    (cubeLegEquiv p hp i) (cubeLegMatrix p hp i) (cubeLeg_intertwines p hp i)
    _ _ cubicSourceQuotientFunction_represents

end

def cubeDifferenceL2 : IntegralQuotientL2 <| cubeCommonCover p hp :=
  ∑' i:CubeLegIndex p,cubeLegCoefficient p i •
    cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue)

def cubeDifferenceQuotientFunction :
    IntegralOrbitQuotient (cubeCommonCover p hp)→ℂ :=
  fun q=>∑' i:CubeLegIndex p,cubeLegCoefficient p i*cubeLegQuotientFunction p hp i q

lemma cubeDifferenceQuotientFunction_projection (w : HyperbolicSpace) :
    cubeDifferenceQuotientFunction p hp (integralOrbitProjection (cubeCommonCover p hp) w)=
      cubeSourceDifference p hp w := by
  let := finite_quotient_span <| pow_ne_zero 3 hp
  let : Fintype <| CubeResidues p := Fintype.ofFinite _
  simp only [cubeDifferenceQuotientFunction,tsum_fintype,Fintype.sum_option,
    cubeLegCoefficient,cubeLegQuotientFunction_projection,cubeLegMatrix,one_smul,
    cubeSourceDifference,cubeAverage,Finset.mul_sum]
  ring

lemma cubeDifferenceQuotientFunction_measurable :
    Measurable <| cubeDifferenceQuotientFunction p hp := by
  let := finite_quotient_span <| pow_ne_zero 3 hp
  let : Fintype <| CubeResidues p := Fintype.ofFinite _
  unfold cubeDifferenceQuotientFunction
  simp only [tsum_fintype]
  exact Finset.measurable_sum _ fun i _=>measurable_const.mul <| cubeLegQuotientFunction_measurable p hp i

lemma cubeDifferenceL2_representative :
    cubeDifferenceL2 p hp=ᵐ[integralQuotientVolume (cubeCommonCover p hp)]
      cubeDifferenceQuotientFunction p hp := by
  let := finite_quotient_span <| pow_ne_zero 3 hp
  let : Fintype <| CubeResidues p := Fintype.ofFinite _
  unfold cubeDifferenceL2 cubeDifferenceQuotientFunction
  simp only [tsum_fintype]
  apply Lp.coeFn_finsetSum _ _ |>.trans
  have hh (i : CubeLegIndex p) :
      ((cubeLegCoefficient p i • cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue) :
        IntegralQuotientL2 (cubeCommonCover p hp)) : IntegralOrbitQuotient (cubeCommonCover p hp)→ℂ)
      =ᵐ[integralQuotientVolume (cubeCommonCover p hp)]
      (cubeLegCoefficient p i*cubeLegQuotientFunction p hp i ·) :=
    by
      filter_upwards [Lp.coeFn_smul (cubeLegCoefficient p i)
        (cubeLeg p hp i <| kernelSourceProjection cubicEisensteinResidue),
        cubeLeg_representative p hp i] with q hq hr
      simpa only [Pi.smul_apply,smul_eq_mul,hr] using hq
  filter_upwards [eventuallyEq_sum (fun i (_ : i∈Finset.univ)=>hh i)] with q hq
  simpa only [Finset.sum_apply] using hq

end CubicKubota

end

namespace CubicEisenstein

section
open CubicKubota EisensteinCuspModThree

lemma sourceCuspLeadingCoefficient_ramified (j:Fin 3) (hj:j≠0) :
    sourceCuspLeadingCoefficient (cuspRepresentative j)=0 := by
  unfold sourceCuspLeadingCoefficient sourceCuspConstant
  rw [sourceCuspRepresentative_average]
  simp [*]

theorem sourceCuspRemainder_representatives_decay (a:ℝ) (ha:0<a) :
    ∃K:ℝ,0≤K∧∀j:Fin 3,∀z:ℂ,∀v:ℝ,∀hv:0<v,a≤v→
      ‖sourceCuspRemainder (cuspRepresentative j) z v hv‖≤K/v^3 := by
  obtain ⟨K0,hK0,h0⟩:=sourceCuspRemainder_principal_cubic_decay a ha
  obtain ⟨K1,hK1,h1⟩:=ramifiedSource_cubic_decay false a ha
  obtain ⟨K2,hK2,h2⟩:=ramifiedSource_cubic_decay true a ha
  refine ⟨K0+K1+K2,by positivity,?_⟩
  intro j z v hv hav
  have hD :=pow_nonneg hv.le 3
  fin_cases j
  · have hb:‖sourceCuspRemainder (cuspRepresentative 0) z v hv‖≤K0/v^3:=by
      simpa [cuspRepresentative,cuspParameter,lowerCuspMatrix_zero] using h0 z v hv hav
    exact hb.trans <| div_le_div_of_nonneg_right (by linarith) hD
  · have he:sourceCuspRemainder (cuspRepresentative 1) z v hv=
        ramifiedSourceFunction (ramifiedCuspRoot false:Eis) (upperPoint z v hv):=by
      rw [sourceCuspRemainder,sourceCuspLeadingCoefficient_ramified 1 <| by decide,zero_mul,sub_zero]
      simp [cuspRepresentative,cuspParameter,ramifiedSourceFunction,ramifiedCuspRoot,ramifiedOmegaUnit_val]
    change ‖sourceCuspRemainder (cuspRepresentative 1) z v hv‖≤_
    rw [he]
    exact h1 v hv z hav |>.trans <| div_le_div_of_nonneg_right (by linarith) hD
  · have he:sourceCuspRemainder (cuspRepresentative 2) z v hv=
        ramifiedSourceFunction (ramifiedCuspRoot true:Eis) (upperPoint z v hv):=by
      rw [sourceCuspRemainder,sourceCuspLeadingCoefficient_ramified 2 <| by decide,zero_mul,sub_zero]
      simp [cuspRepresentative,cuspParameter,ramifiedSourceFunction,ramifiedCuspRoot,
        Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
    change ‖sourceCuspRemainder (cuspRepresentative 2) z v hv‖≤_
    rw [he]
    exact h2 v hv z hav |>.trans <| div_le_div_of_nonneg_right (by linarith) hD

theorem cubeSourceDifference_cubic_decay (p:Eis) (hp:Prime p) (hprimary:lambda^2∣p-1) :
    ∃C:ℝ,0≤C∧∀M:SL(2,Eis),∀z:ℂ,∀v:ℝ,∀hv:0<v,1≤v→
      ‖cubeSourceDifference p hp.ne_zero <| integralComplexMatrix M • upperPoint z v hv‖≤C/v^3 := by
  have hr :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hp.ne_zero
  obtain ⟨K,hK,hrep⟩:=sourceCuspRemainder_representatives_decay (‖eisEmbedding p‖^3)⁻¹ <| by positivity
  refine ⟨K*(‖eisEmbedding p‖^9+(Ideal.absNorm <| Ideal.span {p}:ℝ)⁻¹),by positivity,?_⟩
  intro M z v hv hv1
  apply cubeSourceDifference_decay <;> assumption

end

section
open CubicKubota EisensteinCuspModThree

section
variable {M:SL(2,Eis)} {p q:Eis} (d:CubeCuspData M p q) (hp:p≠0)

lemma cubeCuspTriangular_norm_sq_le :
    ‖cubeCuspTriangular d hp 1 1‖^2≤‖eisEmbedding p‖^3 := by
  rw [cubeCuspTriangular_norm_sq d hp,←Real.rpow_natCast ‖eisEmbedding p‖ 3]
  apply Real.rpow_le_rpow_of_exponent_le <| cubePrime_norm_ge_one p hp
  norm_num only [Nat.cast_ofNat]
  linarith

lemma cubeReducedRemainder_bound_from_height (a K:ℝ) (ha:0<a) (hK:0≤K)
    (hrep:∀j:Fin 3,∀z:ℂ,∀v:ℝ,∀hv:0<v,a/‖eisEmbedding p‖^3≤v→
      ‖sourceCuspRemainder (cuspRepresentative j) z v hv‖≤K/v^3)
    (z:ℂ) (v:ℝ) (hv:0<v) (hav:a≤v) :
    ‖cubeReducedRemainder d hp z v hv‖≤K*‖eisEmbedding p‖^9/v^3 := by
  let D:=‖cubeCuspTriangular d hp 1 1‖^2
  have hD :=cubeCuspTriangular_norm_sq_pos d hp
  have hd :=cubeCuspTriangular_norm_sq_le d hp
  have hlow:a/‖eisEmbedding p‖^3≤v/D:=by
    apply le_div_iff₀ hD |>.mpr
    exact le_trans (mul_le_mul_of_nonneg_left hd <| by positivity) <| le_of_eq_of_le (div_mul_cancel₀ a <| pow_ne_zero 3 (norm_pos_iff.mpr <| eisEmbedding_ne_zero hp).ne') hav
  have hb:=sourceCuspRemainder_bound_all K (a/‖eisEmbedding p‖^3) hrep
    d.matrix ((cubeCuspTriangular d hp 0 0*z+cubeCuspTriangular d hp 0 1)/cubeCuspTriangular d hp 1 1)
    (v/D) (div_pos hv hD) hlow
  refine hb.trans ?_
  have hd3:D^3≤‖eisEmbedding p‖^9:=le_of_le_of_eq (pow_le_pow_left₀ hD.le hd 3) <| by ring
  exact le_of_eq_of_le (by field_simp)
    <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 hK) <| pow_nonneg hv.le 3

end

theorem cubeSourceDifference_cubic_decay_from_height (p:Eis) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (a:ℝ) (ha:0<a) :
    ∃C:ℝ,0≤C∧∀M:SL(2,Eis),∀z:ℂ,∀v:ℝ,∀hv:0<v,a≤v→
      ‖cubeSourceDifference p hp.ne_zero <| integralComplexMatrix M • upperPoint z v hv‖≤C/v^3 := by
  have hr :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hp.ne_zero
  have hr1 :=cubePrime_norm_ge_one p hp.ne_zero
  obtain ⟨K,hK,hrep⟩:=sourceCuspRemainder_representatives_decay
    (a/‖eisEmbedding p‖^3) <| by positivity
  refine ⟨K*(‖eisEmbedding p‖^9+(Ideal.absNorm <| Ideal.span {p}:ℝ)⁻¹),by positivity,?_⟩
  intro M z v hv hav
  have hbase:=sourceCuspRemainder_bound_all K _ hrep M z v hv <| by
    calc
      _≤a:=div_le_self ha.le <| one_le_pow₀ hr1
      _≤v:=hav
  let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData M p
    (GaussianShiftedPartition.representative (p^3) r) hp hprimary
  have hsum:=cube_normalized_sum_bound p hp.ne_zero
    (fun r=>cubeReducedRemainder (d r) hp.ne_zero z v hv) (K*‖eisEmbedding p‖^9/v^3)
    (by positivity) fun r=>cubeReducedRemainder_bound_from_height (d r) hp.ne_zero a K ha hK hrep z v hv hav
  have hrest:‖(Ideal.absNorm <| Ideal.span {p}:ℂ)⁻¹*sourceCuspRemainder M z v hv‖≤
      (Ideal.absNorm <| Ideal.span {p}:ℝ)⁻¹*(K/v^3):=by
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hbase <| inv_nonneg.mpr <| Nat.cast_nonneg _
  unfold cubeSourceDifference
  rw [cubeSource_difference_eq_remainders M p hp hprimary z v hv]
  refine norm_sub_le _ _ |>.trans ?_
  grind

end

section
open CubicKubota EisensteinCuspModThree

def cubeInverseLeftMatrix (q:Eis) : SL(2,Eis) :=
  ⟨!![3*q,1;-1,0],by simp⟩

lemma cubeAverageMatrix_inverse_factor (p:Eis) (hp:p≠0) (q:Eis) :
    (cubeAverageMatrix p hp q)⁻¹=
      integralComplexMatrix (cubeInverseLeftMatrix q)*cubeAverageMatrix p hp 0*
        integralComplexMatrix (rationalEmbedding ModularGroup.S) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul,
    cubeAverageMatrix_entries]
  apply Matrix.ext
  intro i j
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    integralComplexMatrix_apply, rationalEmbedding, Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;>
    simp [cubeInverseLeftMatrix, ModularGroup.S, map_ofNat]
  ring

lemma cubeAverageMatrix_inverse_cusp_factor (M:SL(2,Eis)) (p q:Eis)
    (hp:Prime p) (hprimary:lambda^2∣p-1) :
    let d:=actualCubeCuspData (rationalEmbedding ModularGroup.S*M) p 0 hp hprimary
    (cubeAverageMatrix p hp.ne_zero q)⁻¹*integralComplexMatrix M=
      integralComplexMatrix (cubeInverseLeftMatrix q*d.matrix)*cubeCuspTriangular d hp.ne_zero := by
  dsimp only
  let d:=actualCubeCuspData (rationalEmbedding ModularGroup.S*M) p 0 hp hprimary
  calc
    _=integralComplexMatrix (cubeInverseLeftMatrix q)*
        (cubeAverageMatrix p hp.ne_zero 0*integralComplexMatrix (rationalEmbedding ModularGroup.S*M)):=by
      rw [cubeAverageMatrix_inverse_factor,map_mul]
      group
    _=integralComplexMatrix (cubeInverseLeftMatrix q)*
        (integralComplexMatrix d.matrix*cubeCuspTriangular d hp.ne_zero):=by
      rw [cubeCuspTriangular_factor d hp.ne_zero]
  rw [map_mul,mul_assoc]

end
open CubicKubota EisensteinCuspModThree

theorem cubeSourceDifference_inverse_cubic_decay (p:Eis) (hp:Prime p)
    (hprimary:lambda^2∣p-1) :
    ∃C:ℝ,0≤C∧∀q:Eis,∀M:SL(2,Eis),∀z:ℂ,∀v:ℝ,∀hv:0<v,1≤v→
      ‖cubeSourceDifference p hp.ne_zero <| (cubeAverageMatrix p hp.ne_zero q)⁻¹ •
        (integralComplexMatrix M • upperPoint z v hv)‖≤C/v^3 := by
  have hr :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hp.ne_zero
  obtain ⟨K,hK,hdecay⟩:=cubeSourceDifference_cubic_decay_from_height p hp hprimary
    (‖eisEmbedding p‖^3)⁻¹ <| by positivity
  refine ⟨K*‖eisEmbedding p‖^9,by positivity,?_⟩
  intro q M z v hv hv1
  let d:=actualCubeCuspData (rationalEmbedding ModularGroup.S*M) p 0 hp hprimary
  let T:=cubeCuspTriangular d hp.ne_zero
  let D:=‖T 1 1‖^2
  have hD :=cubeCuspTriangular_norm_sq_pos d hp.ne_zero
  have hDle :=cubeCuspTriangular_norm_sq_le d hp.ne_zero
  have hlow:(‖eisEmbedding p‖^3)⁻¹≤v/D:=by
    apply le_div_iff₀ hD |>.mpr
    exact le_trans (mul_le_mul_of_nonneg_left hDle <| by positivity) <| le_of_eq_of_le (inv_mul_cancel₀ <| pow_ne_zero 3 hr.ne') hv1
  have hact: (cubeAverageMatrix p hp.ne_zero q)⁻¹ •
      (integralComplexMatrix M • upperPoint z v hv)=
      integralComplexMatrix (cubeInverseLeftMatrix q*d.matrix) •
        upperPoint ((T 0 0*z+T 0 1)/T 1 1) (v/D) (div_pos hv hD) := by
    rw [←mul_smul,cubeAverageMatrix_inverse_cusp_factor M p q hp hprimary,mul_smul,complex_upper_triangular_action T (cubeCuspTriangular_entries d hp.ne_zero).2.1 z v hv]
  rw [hact]
  refine hdecay (cubeInverseLeftMatrix q*d.matrix) _ _ _ hlow |>.trans ?_
  have hd3:D^3≤‖eisEmbedding p‖^9:=le_of_le_of_eq (pow_le_pow_left₀ hD.le hDle 3) <| by ring
  exact le_of_eq_of_le (by field_simp)
    <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 hK) <| pow_nonneg hv.le 3

end CubicEisenstein
open scoped InnerProductSpace

namespace CubicEisenstein

lemma kernelSourcePullback_pairing_inverse (M : CubicKubota.levelTwo) (F G : KernelQuotientL2) :
    inner ℂ F (kernelSourcePullback M G)=inner ℂ (kernelSourcePullback M⁻¹ F) G := Eq.trans (by
      rw [kernelSourcePullback_comp,inv_mul_cancel,kernelSourcePullback_one])
    <| LinearIsometry.inner_map_map _ _ _

lemma kernelSourcePullback_integral_cusp_decay (M : CubicKubota.levelTwo)
    (f : KernelQuotient→ℂ) (C : ℝ)
    (hdec : ∀N : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f <| integralOrbitProjection globalKubotaKernel
        <| integralComplexMatrix N•upperPoint z v hv‖≤C/v^3)
    (N : SL(2,ActualEisensteinCubic.O)) (z : ℂ) (v : ℝ) (hv : 0<v) (hlarge : 1<v) :
    ‖f <| kernelSourceAction M <| integralOrbitProjection globalKubotaKernel
      <| integralComplexMatrix N•upperPoint z v hv‖≤C/v^3 := by
  rw [kernelSourceAction_mk]
  change ‖f <| integralOrbitProjection globalKubotaKernel
    <| integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O))•(integralComplexMatrix N•upperPoint z v hv)‖≤C/v^3
  simpa only [map_mul,mul_smul] using (hdec ((M:SL(2,ActualEisensteinCubic.O))*N) z v hv hlarge)

section
variable (F : KernelQuotientL2) (hF : (F,(8/9:ℂ)•F)∈kernelEnergyLaplacian.graph)
  (f : KernelQuotient→ℂ) (hrep : F=ᵐ[integralQuotientVolume globalKubotaKernel]f) (C : ℝ)
  (hC : 0≤C)
  (hdec : ∀N : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
    ‖f <| integralOrbitProjection globalKubotaKernel
      <| integralComplexMatrix N•upperPoint z v hv‖≤C/v^3)
include hF hrep hC hdec

lemma cubicEisensteinResidue_source_translate_orthogonal
    (M : CubicKubota.levelTwo) :
    inner ℂ F (kernelSourcePullback M cubicEisensteinResidue)=0 := by
  rw [kernelSourcePullback_pairing_inverse]
  apply cubicEisensteinResidue_orthogonal_of_cusp_chart_decay _
    (kernelSource_eigenvector M⁻¹ F (8/9:ℂ) hF) _ (kernelSourcePullback_ae_eq M⁻¹ F |>.trans
        <| kernelSourceAction_measurePreserving M⁻¹ |>.quasiMeasurePreserving.ae_eq_comp hrep) C hC
  intro N z v hv hlarge
  exact kernelSourcePullback_integral_cusp_decay M⁻¹ f C hdec (N:SL(2,ActualEisensteinCubic.O)) z v hv hlarge

theorem cubicSourceResidue_orthogonal_of_integral_cusp_decay :
    inner ℂ F (kernelSourceProjection cubicEisensteinResidue)=0 := by
  rw [kernelSourceProjection_apply,inner_smul_right,inner_sum]
  simp only [cubicEisensteinResidue_source_translate_orthogonal F hF f hrep C hC hdec,
    Finset.sum_const_zero,mul_zero]

end

theorem commonCover_source_span_vanish {H : Subgroup (SL(2,ActualEisensteinCubic.O))} {ι : Type*} [Fintype ι]
    (leg : ι→KernelQuotientL2→L[ℂ]IntegralQuotientL2 H) (c : ι→ℂ)
    (D : IntegralQuotientL2 H)
    (hD : D=∑i,c i • leg i (kernelSourceProjection cubicEisensteinResidue))
    (hEig : ∀i,(ContinuousLinearMap.adjoint (leg i) D,
      (8/9:ℂ)•ContinuousLinearMap.adjoint (leg i) D)∈kernelEnergyLaplacian.graph)
    (f : ι→KernelQuotient→ℂ)
    (hrep : ∀i,ContinuousLinearMap.adjoint (leg i) D=ᵐ[integralQuotientVolume globalKubotaKernel]f i)
    (C : ι→ℝ) (hC : ∀i,0≤C i)
    (hdec : ∀i,∀N : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f i <| integralOrbitProjection globalKubotaKernel
        <| integralComplexMatrix N•upperPoint z v hv‖≤C i/v^3) : D=0 := by
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  calc
    _ = ∑i,c i * inner ℂ D (leg i <| kernelSourceProjection cubicEisensteinResidue) :=
      Eq.trans (congrArg (inner ℂ D) hD) <| by
      simp only [inner_sum,inner_smul_right]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [←ContinuousLinearMap.adjoint_inner_left,
        cubicSourceResidue_orthogonal_of_integral_cusp_decay _ (hEig i) (f i) (hrep i) (C i) (hC i) <| hdec i,mul_zero]

end CubicEisenstein

namespace CubicEisenstein

theorem kernelCoverLeg_adjoint_sum_eigenvector
    {H : Subgroup (SL(2,ActualEisensteinCubic.O))} {ι : Type*} [Fintype ι]
    (J : ι→Subgroup (SL(2,ActualEisensteinCubic.O)))
    (hHK : H≤globalKubotaKernel) (hJK : ∀i,J i≤globalKubotaKernel)
    [∀i,(J i).IsFiniteRelIndex globalKubotaKernel]
    (e : ∀i,H≃*J i) (g : ι→SL(2,ℂ)) (he : ∀i,IntegralCoverIntertwines (e i) <| g i)
    (F : KernelQuotientL2) (eigenvalue : ℂ)
    (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph)
    (c : ι→ℂ) (j : ι) :
    let D := ∑i,c i • kernelCoverLeg hHK (hJK i) (e i) (g i) (he i) F
    (ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) <| he j) D,
      eigenvalue • ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) <| he j) D)
      ∈kernelEnergyLaplacian.graph := by
  let traced (i : ι) :=
    ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) <| he j)
      <| kernelCoverLeg hHK (hJK i) (e i) (g i) (he i) F
  have hi (i : ι) : (traced i,eigenvalue • traced i)∈kernelEnergyLaplacian.graph := by
    change (((ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) <| he j)).comp
      <| kernelCoverLeg hHK (hJK i) (e i) (g i) <| he i) F,
      eigenvalue • ((ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) <| he j)).comp
      <| kernelCoverLeg hHK (hJK i) (e i) (g i) <| he i) F)∈kernelEnergyLaplacian.graph
    rw [kernelCoverLeg_adjoint_comp]
    exact kernelCorrespondence_eigenvector _ _ _ _ _ F eigenvalue hF
  have hsum : (∑i,c i • (traced i,eigenvalue • traced i))∈kernelEnergyLaplacian.graph :=
    kernelEnergyLaplacian.graph.sum_mem fun i _=>kernelEnergyLaplacian.graph.smul_mem (c i) <| hi i
  rw [show (∑i,c i • (traced i,eigenvalue • traced i))=
      (∑i,c i • traced i,eigenvalue • ∑i,c i • traced i) by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.smul_sum,smul_smul,mul_comm]] at hsum
  simpa only [map_sum,map_smul] using hsum

end CubicEisenstein

end OAI
