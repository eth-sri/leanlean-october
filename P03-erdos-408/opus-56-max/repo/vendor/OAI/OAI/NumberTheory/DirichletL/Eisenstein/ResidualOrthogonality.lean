module

public import OAI.NumberTheory.DirichletL.Eisenstein.CubeEigenrelation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

section

open scoped MatrixGroups

namespace CubicEisenstein

open CubicKubota

lemma cubicSourceResidualFunction_kernel_invariant (M : globalKubotaKernel)
    (w) :
    cubicSourceResidualFunction (integralComplexMatrix (M:SL(2,ActualEisensteinCubic.O)) • w)=
      cubicSourceResidualFunction w := by
  obtain ⟨hM,hchar⟩ := (globalKubotaKernel_mem M).mp M.property
  have h := cubicSourceResidualFunction_automorphy
    ⟨M,levelThree_le_levelTwo hM⟩ w
  rwa [levelTwoComplexCharacter_restrict ⟨M,hM⟩,hchar,one_mul] at h

def cubicSourceQuotientFunction : KernelQuotient→ℂ :=
  Quotient.lift cubicSourceResidualFunction (by
    rintro w u ⟨h,rfl⟩
    exact (cubicSourceResidualFunction_kernel_invariant h w).symm)

lemma cubicSourceQuotientFunction_measurable : Measurable cubicSourceQuotientFunction := measurable_from_quotient.mpr cubicSourceResidualFunction_continuous.measurable

end CubicEisenstein

namespace CubicKubota

open CubicEisenstein

abbrev CubeLegIndex (p) := Option (CubeResidues p)

variable (p : ActualEisensteinCubic.O)

section
variable (hp : p≠0)

def cubeLegTarget : CubeLegIndex p→Subgroup (SL(2,ActualEisensteinCubic.O))
  | none => cubeCommonCover p hp
  | some r => cubeCommonTarget p hp r

section
variable (i : CubeLegIndex p)

lemma cubeLegTarget_le :
    cubeLegTarget p hp i≤globalKubotaKernel := by
  cases i with
  | none => exact cubeCommonCover_le p hp
  | some r => exact (show OAI.FiniteAutomorphismCover.target OAI.CubicEisenstein.globalKubotaKernel ((OAI.CubicKubota.cubeKernelRightGlobal p hp).range) ((OAI.CubicKubota.cubeKernelLeftGlobal p).range) (OAI.CubicKubota.cubeCommonAutomorphism p) ((OAI.CubicKubota.cubeKernelRangeEquiv p hp).symm) r ≤ (OAI.CubicKubota.cubeKernelLeftGlobal p).range by
          rintro x ⟨h,rfl⟩
          exact (((OAI.CubicKubota.cubeKernelRangeEquiv p hp).symm) _).property).trans (by
              rintro M ⟨x,rfl⟩
              exact ⟨(cubeKernelLeft p x).1,(cubeKernelLeft p x).property,rfl⟩)

lemma cubeLegTarget_finiteIndex :
    (cubeLegTarget p hp i).FiniteIndex := by
  cases i with
  | none => let : globalKubotaKernel.FiniteIndex := globalKubotaKernel_finiteIndex
            let : Finite (CubeResidues p) := finite_quotient_span (pow_ne_zero 3 hp)
            let := (cubeKernelGlobal_finite_covers p hp).2
            exact FiniteAutomorphismCover.common_finiteIndex _ _ _
  | some r => let : globalKubotaKernel.FiniteIndex := globalKubotaKernel_finiteIndex
              let : Finite (CubeResidues p) := finite_quotient_span (pow_ne_zero 3 hp)
              let := (cubeKernelGlobal_finite_covers p hp).1
              let := (cubeKernelGlobal_finite_covers p hp).2
              exact show (OAI.FiniteAutomorphismCover.target OAI.CubicEisenstein.globalKubotaKernel ((OAI.CubicKubota.cubeKernelRightGlobal p hp).range) ((OAI.CubicKubota.cubeKernelLeftGlobal p).range) (OAI.CubicKubota.cubeCommonAutomorphism p) ((OAI.CubicKubota.cubeKernelRangeEquiv p hp).symm) r).FiniteIndex by
                  let : ((OAI.FiniteAutomorphismCover.toSource OAI.CubicEisenstein.globalKubotaKernel ((OAI.CubicKubota.cubeKernelRightGlobal p hp).range) (OAI.CubicKubota.cubeCommonAutomorphism p) r).range.map ((OAI.CubicKubota.cubeKernelRangeEquiv p hp).symm).toMonoidHom).FiniteIndex :=
                    Subgroup.FiniteIndex.map_of_surjective _ ((OAI.CubicKubota.cubeKernelRangeEquiv p hp).symm).surjective
                  constructor
                  rw [OAI.FiniteAutomorphismCover.target_eq_map,Subgroup.index_map_subtype]
                  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

end

def cubeLegEquiv : (i : CubeLegIndex p)→
    cubeCommonCover p hp≃*cubeLegTarget p hp i
  | none => MulEquiv.refl _
  | some r => cubeCommonEquiv p hp r

def cubeLegMatrix : CubeLegIndex p→SL(2,ℂ)
  | none => 1
  | some r => cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r)

section
variable (i : CubeLegIndex p)

lemma cubeLeg_intertwines :
    IntegralCoverIntertwines (cubeLegEquiv p hp i) (cubeLegMatrix p hp i) := by
  cases i with
  | none =>
    intro h
    change 1*integralComplexMatrix h=integralComplexMatrix h*1
    simp
  | some r => intro h
              let q := GaussianShiftedPartition.representative (p^3) r
              let rh := FiniteAutomorphismCover.toSource globalKubotaKernel
                (cubeKernelRightGlobal p hp).range (cubeCommonAutomorphism p) r h
              exact show cubeAverageMatrix p hp q*integralComplexMatrix h= integralComplexMatrix ((cubeKernelRangeEquiv p hp).symm rh:SL(2,ActualEisensteinCubic.O))*cubeAverageMatrix p hp q by
                  have hA : (upperTranslation q:SL(2,ActualEisensteinCubic.O))*h=(rh:SL(2,ActualEisensteinCubic.O))*(upperTranslation q:SL(2,ActualEisensteinCubic.O)) := (by
                        change (upperTranslation q:SL(2,ActualEisensteinCubic.O))*(h:SL(2,ActualEisensteinCubic.O))=
                          (upperTranslation q:SL(2,ActualEisensteinCubic.O))*(h:SL(2,ActualEisensteinCubic.O))*(upperTranslation q:SL(2,ActualEisensteinCubic.O))⁻¹ *
                            (upperTranslation q:SL(2,ActualEisensteinCubic.O))
                        simp)
                  have hAc := congrArg integralComplexMatrix hA
                  simp only [map_mul] at hAc
                  rw [cubeAverageMatrix_factor_zero,mul_assoc,hAc,←mul_assoc,
                    literalCube_zero_intertwines p hp rh,mul_assoc]

def cubeLeg :
    KernelQuotientL2→L[ℂ]IntegralQuotientL2 (cubeCommonCover p hp) := by
  letI := cubeLegTarget_finiteIndex p hp i
  letI : (cubeLegTarget p hp i).IsFiniteRelIndex globalKubotaKernel :=
    Subgroup.isFiniteRelIndex_of_finiteIndex
  exact kernelCoverLeg (cubeCommonCover_le p hp) (cubeLegTarget_le p hp i)
    (cubeLegEquiv p hp i) (cubeLegMatrix p hp i) (cubeLeg_intertwines p hp i)

end

end

def cubeLegCoefficient : CubeLegIndex p→ℂ
  | none => -(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹
  | some _ => (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3

variable (hp : p≠0)

section
variable (i : CubeLegIndex p)

def cubeLegQuotientFunction  :=
  fun q=>cubicSourceQuotientFunction
    (integralCoverMap (cubeLegTarget_le p hp i)
      (integralConjugateMap (cubeLegEquiv p hp i) (cubeLegMatrix p hp i)
        (cubeLeg_intertwines p hp i) q))

lemma cubeLegQuotientFunction_projection
    (w) :
    cubeLegQuotientFunction p hp i (integralOrbitProjection (cubeCommonCover p hp) w)=
      cubicSourceResidualFunction (cubeLegMatrix p hp i • w) := rfl

end

def cubeDifferenceL2  :=
  ∑' i:CubeLegIndex p,cubeLegCoefficient p i •
    cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue)

def cubeDifferenceQuotientFunction  :=
  fun q=>∑' i:CubeLegIndex p,cubeLegCoefficient p i*cubeLegQuotientFunction p hp i q

lemma cubeDifferenceQuotientFunction_projection
    (w) :
    cubeDifferenceQuotientFunction p hp (integralOrbitProjection (cubeCommonCover p hp) w)=
      cubeSourceDifference p hp w := by
  let : Finite (CubeResidues p) := finite_quotient_span (pow_ne_zero 3 hp)
  let : Fintype (CubeResidues p) := Fintype.ofFinite _
  simp only [cubeDifferenceQuotientFunction,tsum_fintype,Fintype.sum_option,
    cubeLegCoefficient,cubeLegQuotientFunction_projection,cubeLegMatrix,one_smul,
    cubeSourceDifference,cubeAverage,Finset.mul_sum]
  ring

lemma cubeDifferenceL2_representative :
    cubeDifferenceL2 p hp=ᵐ[integralQuotientVolume (cubeCommonCover p hp)]
      cubeDifferenceQuotientFunction p hp := by
  let : Finite (CubeResidues p) := finite_quotient_span (pow_ne_zero 3 hp)
  let : Fintype (CubeResidues p) := Fintype.ofFinite _
  unfold cubeDifferenceL2 cubeDifferenceQuotientFunction
  simp only [tsum_fintype]
  apply (Lp.coeFn_finsetSum _ _).trans
  have hh (i : CubeLegIndex p) :
      ((cubeLegCoefficient p i • cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue) :
        IntegralQuotientL2 (cubeCommonCover p hp)) : IntegralOrbitQuotient (cubeCommonCover p hp)→ℂ)
      =ᵐ[integralQuotientVolume (cubeCommonCover p hp)]
      fun q=>cubeLegCoefficient p i*cubeLegQuotientFunction p hp i q :=
    by
      filter_upwards [Lp.coeFn_smul (cubeLegCoefficient p i)
        (cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue)),
        show cubeLeg p hp i (kernelSourceProjection cubicEisensteinResidue) =ᵐ[integralQuotientVolume (cubeCommonCover p hp)]cubeLegQuotientFunction p hp i by
            let := cubeLegTarget_finiteIndex p hp i
            let : (cubeLegTarget p hp i).IsFiniteRelIndex globalKubotaKernel :=
              Subgroup.isFiniteRelIndex_of_finiteIndex
            exact (integralConjugatePullback_ae (cubeLegEquiv p hp i) (cubeLegMatrix p hp i) (cubeLeg_intertwines p hp i)
                ((cubeCommonCover_le p hp).trans globalKubotaKernel_le_levelThree) ((cubeLegTarget_le p hp i).trans globalKubotaKernel_le_levelThree) _).trans
                ((integralConjugateMap_measurePreserving (cubeLegEquiv p hp i) (cubeLegMatrix p hp i) (cubeLeg_intertwines p hp i)
                  ((cubeCommonCover_le p hp).trans globalKubotaKernel_le_levelThree)
                  ((cubeLegTarget_le p hp i).trans globalKubotaKernel_le_levelThree)).quasiMeasurePreserving.ae_eq_comp ((integralCoverPullback_ae (cubeLegTarget_le p hp i) globalKubotaKernel_le_levelThree (OAI.CubicEisenstein.kernelSourceProjection OAI.CubicEisenstein.cubicEisensteinResidue)).trans
                        ((integralCoverMap_quasiMeasurePreserving (cubeLegTarget_le p hp i) globalKubotaKernel_le_levelThree).ae_eq_comp (by
                            unfold integralQuotientVolume
                            apply (ae_map_iff (measurable_integralOrbitProjection _).aemeasurable
                              (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
                                cubicSourceQuotientFunction_measurable)).mpr
                            exact ae_restrict_of_ae cubicSourceResidualFunction_represents_projection))))] with q hq hr
      simpa only [Pi.smul_apply,smul_eq_mul,hr] using hq
  filter_upwards [eventuallyEq_sum (fun i (_ : i∈Finset.univ)=>hh i)] with q hq
  simpa  using hq

end CubicKubota

end

namespace CubicEisenstein

open scoped MatrixGroups

section

open CubicJacobiGlobal EisensteinCuspModThree

lemma sourceCuspLeadingCoefficient_ramified (j) (hj:j≠0) :
    sourceCuspLeadingCoefficient (cuspRepresentative j)=0 := by
  unfold sourceCuspLeadingCoefficient sourceCuspConstant
  rw [sourceCuspRepresentative_average]
  grind

theorem sourceCuspRemainder_representatives_decay (a) (ha:0<a) :
    ∃K,0≤K∧∀j,∀z,∀v,∀hv,a≤v→
      ‖sourceCuspRemainder (cuspRepresentative j) z v hv‖≤K/v^3 := by
  obtain ⟨K0,hK0,h0⟩:=show ∃K : ℝ,0≤K ∧ ∀z : ℂ,∀v : ℝ,∀hv : 0<v,a≤v→ ‖sourceCuspRemainder (1:SL(2,ActualEisensteinCubic.O)) z v hv‖≤K/v^3 by
      obtain ⟨K,hK,hbound⟩ := sourceBesselCoefficients.fullFunction_zero_cubic_decay a ha
      grind [sourceCuspRemainder_one]
  obtain ⟨K1,hK1,h1⟩:=ramifiedSource_cubic_decay false a ha
  obtain ⟨K2,hK2,h2⟩:=ramifiedSource_cubic_decay true a ha
  refine ⟨K0+K1+K2,by positivity,?_⟩
  intro j z v hv hav
  have hD := pow_nonneg hv.le 3
  fin_cases j
  · exact (show ‖sourceCuspRemainder (cuspRepresentative 0) z v hv‖≤K0/v^3 by simpa [cuspRepresentative,cuspParameter,lowerCuspMatrix_zero] using h0 z v hv hav).trans (div_le_div_of_nonneg_right (by linarith) hD)
  · change ‖sourceCuspRemainder (cuspRepresentative 1) z v hv‖≤_
    rw [show sourceCuspRemainder (cuspRepresentative 1) z v hv= ramifiedSourceFunction (ramifiedCuspRoot false) (upperPoint z v hv) by
        rw [sourceCuspRemainder,sourceCuspLeadingCoefficient_ramified 1 (by decide),zero_mul,sub_zero]
        simp [cuspRepresentative,cuspParameter,ramifiedSourceFunction,ramifiedCuspRoot,ramifiedOmegaUnit_val]]
    exact (h1 v hv z hav).trans (div_le_div_of_nonneg_right (by linarith) hD)
  · change ‖sourceCuspRemainder (cuspRepresentative 2) z v hv‖≤_
    rw [show sourceCuspRemainder (cuspRepresentative 2) z v hv= ramifiedSourceFunction (ramifiedCuspRoot true) (upperPoint z v hv) by
        rw [sourceCuspRemainder,sourceCuspLeadingCoefficient_ramified 2 (by decide),zero_mul,sub_zero]
        simp [cuspRepresentative,cuspParameter,ramifiedSourceFunction,ramifiedCuspRoot,
          Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]]
    exact (h2 v hv z hav).trans (div_le_div_of_nonneg_right (by linarith) hD)

theorem cubeSourceDifference_cubic_decay (p) (hp:Prime p) (hprimary:lambda^2∣p-1) :
    ∃C:ℝ,0≤C∧∀M:SL(2,Eis),∀z:ℂ,∀v:ℝ,∀hv:0<v,1≤v→
      ‖cubeSourceDifference p hp.ne_zero (integralComplexMatrix M • upperPoint z v hv)‖≤C/v^3 := by
  have hr:0<‖eisEmbedding p‖:=norm_pos_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)
  obtain ⟨K,hK,hrep⟩:=sourceCuspRemainder_representatives_decay (‖eisEmbedding p‖^3)⁻¹ (by positivity)
  refine ⟨K*(‖eisEmbedding p‖^9+(Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹),by positivity,?_⟩
  exact fun M z v hv hv1 => show ‖cubeAverage p hp.ne_zero cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)- (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)‖≤ K*(‖eisEmbedding p‖^9+(Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹) /v^3 by
        have hr:0<‖eisEmbedding p‖:=norm_pos_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)
        have hbase:=sourceCuspRemainder_bound_all K _ hrep M z v hv (by
            calc
              _≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ (cubePrime_norm_ge_one p hp.ne_zero))
              _≤v:=hv1)
        let d (r:Eis⧸Ideal.span {p^3}):=OAI.CubicKubota.actualCubeCuspData M p
          (GaussianShiftedPartition.representative (p^3) r) hp hprimary
        have hsum:=cube_normalized_sum_bound p hp.ne_zero
          (fun r=>cubeReducedRemainder (d r) hp.ne_zero z v hv) (K*‖eisEmbedding p‖^9/v^3)
          (by positivity) (fun r=>by
              have hp := hp.ne_zero
              let D:=‖cubeCuspTriangular (d r) hp 1 1‖^2
              have hD := cubeCuspTriangular_norm_sq_pos (d r) hp
              have hr := norm_pos_iff.mpr (eisEmbedding_ne_zero hp)
              have hd:D≤‖eisEmbedding p‖^3:=by
                rw [show D=‖eisEmbedding p‖^(3-2*((d r).exponent.val:ℝ)) from cubeCuspTriangular_norm_sq (d r) hp, ←Real.rpow_natCast ‖eisEmbedding p‖ 3]
                apply Real.rpow_le_rpow_of_exponent_le (cubePrime_norm_ge_one p hp)
                simp
              have hb:=sourceCuspRemainder_bound_all K (‖eisEmbedding p‖^3)⁻¹ hrep
                (d r).matrix ((cubeCuspTriangular (d r) hp 0 0*z+cubeCuspTriangular (d r) hp 0 1)/cubeCuspTriangular (d r) hp 1 1)
                (v/D) (div_pos hv hD) (by
                    apply (le_div_iff₀ hD).mpr
                    calc
                      _≤_:=
                        mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (pow_nonneg hr.le 3))
                      _=1:=inv_mul_cancel₀ (pow_ne_zero 3 hr.ne')
                      _≤v:=hv1)
              refine hb.trans ?_
              calc
                _=K*D^3/v^3:=by field_simp
                _≤_:=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
                      calc
                        _≤_:=pow_le_pow_left₀ hD.le hd 3
                        _=_:=by ring) hK) (pow_nonneg hv.le 3))
        have hrest:‖(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspRemainder M z v hv‖≤
            (Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹*(K/v^3):=by
          rw [norm_mul,norm_inv,Complex.norm_natCast]
          gcongr
        rw [cubeSource_difference_eq_remainders M p hp hprimary z v hv]
        refine (norm_sub_le _ _).trans ?_
        grind

end

section

open CubicJacobiGlobal CubicKubota

lemma cubeCuspTriangular_norm_sq_le {M:SL(2,Eis)} {p q:Eis}
    (d:CubeCuspData M p q) (hp:p≠0) :
    ‖cubeCuspTriangular d hp 1 1‖^2≤‖eisEmbedding p‖^3 := by
  rw [cubeCuspTriangular_norm_sq d hp,←Real.rpow_natCast ‖eisEmbedding p‖ 3]
  apply Real.rpow_le_rpow_of_exponent_le (cubePrime_norm_ge_one p hp)
  simp

theorem cubeSourceDifference_cubic_decay_from_height (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (a) (ha:0<a) :
    ∃C:ℝ,0≤C∧∀M:SL(2,Eis),∀z:ℂ,∀v:ℝ,∀hv:0<v,a≤v→
      ‖cubeSourceDifference p hp.ne_zero (integralComplexMatrix M • upperPoint z v hv)‖≤C/v^3 := by
  have hr:0<‖eisEmbedding p‖:=norm_pos_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)
  obtain ⟨K,hK,hrep⟩:=sourceCuspRemainder_representatives_decay
    (a/‖eisEmbedding p‖^3) (by positivity)
  refine ⟨K*(‖eisEmbedding p‖^9+(Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹),by positivity,?_⟩
  intro M z v hv hav
  have hbase:=sourceCuspRemainder_bound_all K _ hrep M z v hv (by
      calc
        _≤a:=div_le_self ha.le (one_le_pow₀ (cubePrime_norm_ge_one p hp.ne_zero))
        _≤v:=hav)
  let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData M p
    (GaussianShiftedPartition.representative (p^3) r) hp hprimary
  have hsum:=cube_normalized_sum_bound p hp.ne_zero
    (fun r=>cubeReducedRemainder (d r) hp.ne_zero z v hv) (K*‖eisEmbedding p‖^9/v^3)
    (by positivity) (fun r=>by
        have hp := hp.ne_zero
        let D:=‖cubeCuspTriangular (d r) hp 1 1‖^2
        have hD := cubeCuspTriangular_norm_sq_pos (d r) hp
        have hd := cubeCuspTriangular_norm_sq_le (d r) hp
        have hb:=sourceCuspRemainder_bound_all K (a/‖eisEmbedding p‖^3) hrep
          (d r).matrix ((cubeCuspTriangular (d r) hp 0 0*z+cubeCuspTriangular (d r) hp 0 1)/cubeCuspTriangular (d r) hp 1 1)
          (v/D) (div_pos hv hD) (by
              apply (le_div_iff₀ hD).mpr
              calc
                _≤_:=
                  mul_le_mul_of_nonneg_left hd (by positivity)
                _=a:=div_mul_cancel₀ a (pow_ne_zero 3 (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)).ne')
                _≤v:=hav)
        refine hb.trans ?_
        calc
          _=K*D^3/v^3:=by field_simp
          _≤_:=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
                calc
                  _≤_:=pow_le_pow_left₀ hD.le hd 3
                  _=_:=by ring) hK) (pow_nonneg hv.le 3))
  have hrest:‖(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspRemainder M z v hv‖≤
      (Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹*(K/v^3):=by
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    gcongr
  unfold cubeSourceDifference
  rw [cubeSource_difference_eq_remainders M p hp hprimary z v hv]
  refine (norm_sub_le _ _).trans ?_
  grind

end

section

open CubicKubota

def cubeInverseLeftMatrix (q:Eis) : SL(2,Eis) :=
  ⟨!![3*q,1;-1,0],by simp⟩

lemma cubeAverageMatrix_inverse_factor (p) (hp:p≠0) (q) :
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

lemma cubeAverageMatrix_inverse_cusp_factor (M) (p q)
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
    _=_:=by
      rw [cubeCuspTriangular_factor d hp.ne_zero]
    _=integralComplexMatrix (cubeInverseLeftMatrix q*d.matrix)*cubeCuspTriangular d hp.ne_zero:=by
      grind

end

open CubicJacobiGlobal CubicKubota

theorem cubeSourceDifference_inverse_cubic_decay (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) :
    ∃C:ℝ,0≤C∧∀q:Eis,∀M:SL(2,Eis),∀z:ℂ,∀v:ℝ,∀hv:0<v,1≤v→
      ‖cubeSourceDifference p hp.ne_zero ((cubeAverageMatrix p hp.ne_zero q)⁻¹ •
        integralComplexMatrix M • upperPoint z v hv)‖≤C/v^3 := by
  have hr:0<‖eisEmbedding p‖:=norm_pos_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)
  obtain ⟨K,hK,hdecay⟩:=cubeSourceDifference_cubic_decay_from_height p hp hprimary
    (‖eisEmbedding p‖^3)⁻¹ (by positivity)
  refine ⟨K*‖eisEmbedding p‖^9,by positivity,?_⟩
  intro q M z v hv hv1
  let d:=actualCubeCuspData (rationalEmbedding ModularGroup.S*M) p 0 hp hprimary
  let T:=cubeCuspTriangular d hp.ne_zero
  let D:=‖T 1 1‖^2
  have hD := cubeCuspTriangular_norm_sq_pos d hp.ne_zero
  have hDle := cubeCuspTriangular_norm_sq_le d hp.ne_zero
  rw [show (cubeAverageMatrix p hp.ne_zero q)⁻¹ • integralComplexMatrix M • upperPoint z v hv = integralComplexMatrix (cubeInverseLeftMatrix q*d.matrix) • upperPoint ((T 0 0*z+T 0 1)/T 1 1) (v/D) (div_pos hv hD) by rw [←mul_smul,cubeAverageMatrix_inverse_cusp_factor M p q hp hprimary,mul_smul,complex_upper_triangular_action T ((cubeCuspTriangular_entries d hp.ne_zero).2.1) z v hv]]
  refine (hdecay _ _ _ _ (by
      apply (le_div_iff₀ hD).mpr
      calc
        _≤_:=
          mul_le_mul_of_nonneg_left hDle (by positivity)
        _=1:=inv_mul_cancel₀ (pow_ne_zero 3 hr.ne')
        _≤v:=hv1)).trans ?_
  calc
    _=K*D^3/v^3:=by field_simp
    _≤_:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          calc
            _≤_:=pow_le_pow_left₀ hD.le hDle 3
            _=_:=by ring) hK) (pow_nonneg hv.le 3)

end CubicEisenstein

open scoped MatrixGroups

namespace CubicEisenstein

section
variable (M : CubicKubota.levelTwo)

lemma kernelSourcePullback_pairing_inverse (F G) :
    inner ℂ F (kernelSourcePullback M G)=inner ℂ (kernelSourcePullback M⁻¹ F) G := by
  calc
    _ = _ := by
      rw [kernelSourcePullback_comp,inv_mul_cancel,kernelSourcePullback_one]
    _ = _ := LinearIsometry.inner_map_map _ _ _

lemma kernelSourcePullback_integral_cusp_decay
    (f : KernelQuotient→ℂ) (C)
    (hdec : ∀N : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f (integralOrbitProjection globalKubotaKernel
        (integralComplexMatrix N•upperPoint z v hv))‖≤C/v^3)
    (N : SL(2,ActualEisensteinCubic.O)) (z) (v) (hv : 0<v) (hlarge : 1<v) :
    ‖f (kernelSourceAction M (integralOrbitProjection globalKubotaKernel
      (integralComplexMatrix N•upperPoint z v hv)))‖≤C/v^3 := by
  rw [kernelSourceAction_mk]
  change ‖f (integralOrbitProjection globalKubotaKernel
    (integralComplexMatrix M• integralComplexMatrix N•upperPoint z v hv))‖≤C/v^3
  simpa only [map_mul,mul_smul] using hdec (M*N) z v hv hlarge

end

lemma cubicEisensteinResidue_source_translate_orthogonal
    (F) (hF : (F,(8/9:ℂ)•F)∈kernelEnergyLaplacian.graph)
    (f : KernelQuotient→ℂ) (hrep : F=ᵐ[integralQuotientVolume globalKubotaKernel]f)
    (C) (hC : 0≤C)
    (hdec : ∀N : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f (integralOrbitProjection globalKubotaKernel
        (integralComplexMatrix N•upperPoint z v hv))‖≤C/v^3)
    (M) :
    inner ℂ F (kernelSourcePullback M cubicEisensteinResidue)=0 := by
  rw [kernelSourcePullback_pairing_inverse]
  apply cubicEisensteinResidue_orthogonal_of_cusp_chart_decay _
    (kernelSource_eigenvector M⁻¹ F (8/9) hF) _ ((kernelSourcePullback_ae_eq M⁻¹ F).trans
          ((kernelSourceAction_measurePreserving M⁻¹).quasiMeasurePreserving.ae_eq_comp hrep)) C hC
  intro N z v hv hlarge
  exact kernelSourcePullback_integral_cusp_decay M⁻¹ f C hdec N z v hv hlarge

variable {H : Subgroup (SL(2,ActualEisensteinCubic.O))} {ι : Type*} [Fintype ι]

theorem commonCover_source_span_vanish
    (leg : ι→KernelQuotientL2→L[ℂ]IntegralQuotientL2 H) (c : ι→ℂ)
    (D)
    (hD : D=∑i,c i • leg i (kernelSourceProjection cubicEisensteinResidue))
    (hEig : ∀i,(ContinuousLinearMap.adjoint (leg i) D,
      (8/9:ℂ)•ContinuousLinearMap.adjoint (leg i) D)∈kernelEnergyLaplacian.graph)
    (f : ι→KernelQuotient→ℂ)
    (hrep : ∀i,ContinuousLinearMap.adjoint (leg i) D=ᵐ[integralQuotientVolume globalKubotaKernel]f i)
    (C : ι→ℝ) (hC : ∀i,0≤C i)
    (hdec : ∀i,∀N : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f i (integralOrbitProjection globalKubotaKernel
        (integralComplexMatrix N•upperPoint z v hv))‖≤C i/v^3) : D=0 := by
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  calc
    inner ℂ D D=_ :=
      congrArg (inner ℂ D) hD
    _ = ∑i,c i * inner ℂ D (leg i (kernelSourceProjection cubicEisensteinResidue)) := by
      simp only [inner_sum,inner_smul_right]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [←ContinuousLinearMap.adjoint_inner_left, show inner ℂ ((ContinuousLinearMap.adjoint (leg i)) D) (kernelSourceProjection cubicEisensteinResidue)=0 by
          rw [kernelSourceProjection_apply,inner_smul_right,inner_sum]
          simp only [cubicEisensteinResidue_source_translate_orthogonal ((ContinuousLinearMap.adjoint (leg i)) D) (hEig i) (f i) (hrep i) (C i) (hC i) (hdec i),
            Finset.sum_const_zero,mul_zero],mul_zero]

theorem kernelCoverLeg_adjoint_sum_eigenvector
    (J : ι→Subgroup (SL(2,ActualEisensteinCubic.O)))
    (hHK : H≤globalKubotaKernel) (hJK : ∀i,J i≤globalKubotaKernel)
    [∀i,(J i).IsFiniteRelIndex globalKubotaKernel]
    (e : ∀i,H≃*J i) (g : ι→SL(2,ℂ)) (he : ∀i,IntegralCoverIntertwines (e i) (g i))
    (F) (eigenvalue : ℂ)
    (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph)
    (c : ι→ℂ) (j) :
    let D := ∑i,c i • kernelCoverLeg hHK (hJK i) (e i) (g i) (he i) F
    (ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) (he j)) D,
      eigenvalue • ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) (he j)) D)
      ∈kernelEnergyLaplacian.graph := by
  let traced (i : ι) :=
    ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) (he j))
      (kernelCoverLeg hHK (hJK i) (e i) (g i) (he i) F)
  have hi (i : ι) : (traced i,eigenvalue • traced i)∈kernelEnergyLaplacian.graph := by
    change (((ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) (he j))).comp
      (kernelCoverLeg hHK (hJK i) (e i) (g i) (he i))) F,
      eigenvalue • ((ContinuousLinearMap.adjoint (kernelCoverLeg hHK (hJK j) (e j) (g j) (he j))).comp
      (kernelCoverLeg hHK (hJK i) (e i) (g i) (he i))) F)∈kernelEnergyLaplacian.graph
    rw [kernelCoverLeg_adjoint_comp]
    exact kernelCorrespondence_eigenvector _ _ _ _ _ F eigenvalue hF
  have hsum : ∑i,c i • (traced i,eigenvalue • traced i) ∈kernelEnergyLaplacian.graph :=
    kernelEnergyLaplacian.graph.sum_mem (fun i _=>kernelEnergyLaplacian.graph.smul_mem (c i) (hi i))
  rw [show ∑i,c i • (traced i,eigenvalue • traced i) = (∑i,c i • traced i,eigenvalue • ∑i,c i • traced i) by apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.smul_sum,smul_smul,mul_comm]] at hsum
  simpa  using hsum
