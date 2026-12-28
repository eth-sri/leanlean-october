module

public import OAI.NumberTheory.DirichletL.Eisenstein.InverseCorrespondence

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

section
variable (p : Eis) (hp : p≠0)

lemma cubeAverageMatrix_translate_lattice (q n:Eis) :
    cubeAverageMatrix p hp q*complexTranslation (3*eisEmbedding n)=cubeAverageMatrix p hp (q+n) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, cubeAverageMatrix_entries, cubeAverageMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, complexTranslation, map_add]
  ring

lemma cubeAverage_period_three (F)
    (hF:∀n:Eis,∀w:HyperbolicSpace,F (complexTranslation (3*eisEmbedding n) • w)=F w)
    (n:Eis) (w) :
    cubeAverage p hp F (complexTranslation (3*eisEmbedding n) • w)=cubeAverage p hp F w := by
  let a: Eis⧸Ideal.span {p^3} ≃ Eis⧸Ideal.span {p^3} :=
    { toFun:=fun r=>r+Ideal.Quotient.mk _ n
      invFun:=fun r=>r-Ideal.Quotient.mk _ n
      left_inv:=fun r=>add_sub_cancel_right r _
      right_inv:=fun r=>sub_add_cancel r _ }
  let f (r:Eis⧸Ideal.span {p^3}):=
    F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) • w)
  have hpoint (r:Eis⧸Ideal.span {p^3}):
      F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
        complexTranslation (3*eisEmbedding n) • w)=f (a r) := by
    rw [←mul_smul,cubeAverageMatrix_translate_lattice]
    apply cubeAverage_summand_congr p hp F hF
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    rw [map_add,GaussianShiftedPartition.representative_spec,
      GaussianShiftedPartition.representative_spec]
    rfl
  unfold cubeAverage
  congr 1
  calc
    _ = _:=tsum_congr hpoint
    _ = _:=a.tsum_eq f

end

section

open scoped MatrixGroups

section

open CubicKubota

lemma cubicSource_period_three (n:Eis) (w) :
    cubicSourceResidualFunction (complexTranslation (3*eisEmbedding n) • w)=
      cubicSourceResidualFunction w := by
  obtain ⟨z,v,hv,rfl⟩:=upperPoint_surjective w
  rw [complexTranslation_action]
  simp only [cubicSourceResidualFunction_eq_bessel]
  exact sourceBesselFunction_period v hv z n

lemma cubicSource_period_one (w) :
    cubicSourceResidualFunction (complexTranslation 1 • w)=cubicSourceResidualFunction w := by
  have h:=cubicSourceResidualFunction_rational_invariant ModularGroup.T w
  change cubicSourceResidualFunction (rationalComplex ModularGroup.T • w)=_ at h
  rwa [rationalComplex_T_eq] at h

lemma cubicSource_period_finTwo (t:Fin 2) (w) :
    cubicSourceResidualFunction (complexTranslation (t.val:ℂ) • w)=cubicSourceResidualFunction w := by
  fin_cases t
  · simp only [Nat.cast_zero,show complexTranslation 0=1 by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [complexTranslation],one_smul]
  · simpa using cubicSource_period_one w

lemma cubicSource_cube_period_finTwo (p) (hp:p≠0) (hprimary:lambda^2∣p-1)
    (t:Fin 2) (w) :
    cubeAverage p hp cubicSourceResidualFunction (complexTranslation (t.val:ℂ) • w)=
      cubeAverage p hp cubicSourceResidualFunction w := by
  fin_cases t
  · simp only [Nat.cast_zero,show complexTranslation 0=1 by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [complexTranslation],one_smul]
  · simpa using by
      obtain ⟨t,ht⟩:=by
          simpa  using dvd_neg.mpr ((OAI.CubicJacobiGlobal.three_dvd_primary_sub_one p hprimary).trans (sub_one_dvd_pow_sub_one p 3))
      let a: Eis⧸Ideal.span {p^3} ≃ Eis⧸Ideal.span {p^3} :=
        { toFun:=fun r=>r+Ideal.Quotient.mk _ t
          invFun:=fun r=>r-Ideal.Quotient.mk _ t
          left_inv:=fun r=>add_sub_cancel_right r _
          right_inv:=fun r=>sub_add_cancel r _ }
      let f (r:Eis⧸Ideal.span {p^3}):=
        cubicSourceResidualFunction (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) • w)
      have hpoint (r:Eis⧸Ideal.span {p^3}):
          cubicSourceResidualFunction (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
            complexTranslation 1 • w)=f (a r) := by
        rw [←mul_smul, show cubeAverageMatrix p hp (OAI.GaussianShiftedPartition.representative (p ^ 3) r)*complexTranslation 1= complexTranslation 1*cubeAverageMatrix p hp (OAI.GaussianShiftedPartition.representative (p ^ 3) r +t) by
            have ht':3*eisEmbedding t=1-eisEmbedding p^3:=by
              simpa only [map_mul,map_sub,map_one,map_ofNat,map_pow] using congrArg eisEmbedding ht.symm
            have hz:=cubeDilationRoot_ne_zero p hp
            have he:=cubeDilationRoot_sq p
            apply Subtype.ext
            simp only [Matrix.SpecialLinearGroup.coe_mul, cubeAverageMatrix_entries]
            apply Matrix.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, complexTranslation, map_add]
            grind,mul_smul,cubicSource_period_one]
        apply cubeAverage_summand_congr p hp cubicSourceResidualFunction cubicSource_period_three
        apply Ideal.mem_span_singleton.mp
        apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
        rw [map_add,GaussianShiftedPartition.representative_spec,
          GaussianShiftedPartition.representative_spec]
        rfl
      unfold cubeAverage
      congr 1
      calc
        _ = _:=tsum_congr hpoint
        _ = _:=a.tsum_eq f

theorem cubeSource_summand_average {M } {p q }
    (d:CubeCuspData M p q) (hp:p≠0) (v) (hv:0<v) :
    ∫z in periodDomain,cubicSourceResidualFunction
      (cubeAverageMatrix p hp q •
        integralComplexMatrix M • upperPoint (3*(eisEmbedding (p^3)*z)) v hv) =
      complexCharacter ⟨d.matrix*M⁻¹,d.congruent⟩*sourceCuspConstant M*
        (v:ℂ)^(2/3:ℂ)*cubeCuspHeightWeight p d.exponent := by
  have hpoint (z:ℂ):cubeAverageMatrix p hp q •
      integralComplexMatrix M • upperPoint (3*(eisEmbedding (p^3)*z)) v hv =
        integralComplexMatrix d.matrix •
          cubeCuspTriangular d hp • upperPoint (3*(eisEmbedding (p^3)*z)) v hv :=by
    rw [←mul_smul,cubeCuspTriangular_factor d hp,mul_smul]
  simp_rw [hpoint]
  rw [sourceCusp_average_complex_upper d.matrix (cubeCuspTriangular d hp)
    (cubeCuspTriangular_entries d hp).2.1 (p^3) (p^(2*d.exponent.val))
    (pow_ne_zero _ hp) (by
        obtain ⟨h00,_,h11⟩:=cubeCuspTriangular_entries d hp
        rw [h00,h11,map_pow,map_pow]
        have he:eisEmbedding p≠0:=eisEmbedding_ne_zero hp
        have hz:=cubeDilationRoot_ne_zero p hp
        have hpow:eisEmbedding p^3=eisEmbedding p^d.exponent.val*eisEmbedding p^(3-d.exponent.val):=by
          rw [←pow_add,Nat.add_sub_of_le (by omega)]
        rw [hpow]
        have htwo:eisEmbedding p^(2*d.exponent.val)=(eisEmbedding p^d.exponent.val)^2:=by
          ring
        grind) v hv,
    cubeCuspTriangular_height d hp v hv,sourceCuspConstant_congruent M d.matrix d.congruent]
  ring

theorem cubeSource_average_zero (M) (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (hM:sourceCuspConstant M=0) (v) (hv:0<v) :
    ∫z in periodDomain,cubeAverage p hp.ne_zero cubicSourceResidualFunction
      (integralComplexMatrix M • upperPoint (3*(eisEmbedding (p^3)*z)) v hv) =0 := by
  rw [cubeAverage_cusp_integral p hp.ne_zero cubicSourceResidualFunction
    cubicSourceResidualFunction_continuous M (p^3) v hv]
  have hz (r:Eis⧸Ideal.span {p^3}):
      ∫z in periodDomain,cubicSourceResidualFunction
        (cubeAverageMatrix p hp.ne_zero (GaussianShiftedPartition.representative (p^3) r) •
          integralComplexMatrix M • upperPoint (3*(eisEmbedding (p^3)*z)) v hv) =0:=by
    rw [cubeSource_summand_average
      (actualCubeCuspData M p (GaussianShiftedPartition.representative (p^3) r) hp hprimary)
      hp.ne_zero v hv,hM]
    ring
  simp_rw [hz]
  simp

end

open CubicKubota EisensteinCuspModThree

theorem cubeSource_average_all_cusps (M:SL(2,Eis)) (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (v) (hv:0<v) :
    ∫z in periodDomain,cubeAverage p hp.ne_zero cubicSourceResidualFunction
      (integralComplexMatrix M • upperPoint (3*(eisEmbedding (p^3)*z)) v hv) =
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspConstant M* v ^(2/3:ℂ) := by
  by_cases hz:sourceCuspConstant M=0
  · grind [cubeSource_average_zero]
  · obtain ⟨G,j,T,hT,_,_,hM⟩:=three_cusp_decomposition M
    have hj:j=0:=by
      by_contra h
      exact hz ((show sourceCuspConstant M=0 ↔ j≠0 by
          have hG : levelTwoComplexCharacter G≠0 := by
            intro hz
            have hn := norm_levelTwoComplexCharacter G
            rw [hz,norm_zero] at hn
            exact zero_ne_one hn
          rw [sourceCuspConstant_decomposition M G j T hT hM]
          grind [sourcePrincipalCuspConstant_ne_zero]).mpr h)
    rw [show M=G*T by simpa [hj,cuspRepresentative,cuspParameter,lowerCuspMatrix_zero] using hM]
    obtain ⟨B,hB,t,ht⟩:=show ∃B:levelTwo, lambda^2∣ (B:SL(2,Eis)) 0 0 -1 ∧ ∃t:Fin 2,∀w:HyperbolicSpace, integralComplexMatrix (B:SL(2,Eis)) • w= complexTranslation (t.val:ℂ) • integralComplexMatrix (G:SL(2,Eis)) • w by
        obtain ⟨t,ht⟩:=levelTwo_primary_shift_cases G
        let T:levelTwo:=⟨rationalEmbedding (ModularGroup.T^t.val),rational_mem_levelTwo _⟩
        let S:levelTwo:=⟨rationalEmbedding (ModularGroup.S^2),rational_mem_levelTwo _⟩
        have hT:((T*G:levelTwo):SL(2,Eis)) 0 0=
            (G:SL(2,Eis)) 0 0+t.val*(G:SL(2,Eis)) 1 0:=by
          have hmatrix : ((ModularGroup.T ^ t.val : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
              !![1, (t.val : ℤ); 0, 1] := by
            fin_cases t <;> decide
          change (((ModularGroup.T ^ t.val : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
            (Int.castRingHom Eis) * ((G : SL(2, Eis)) : Matrix (Fin 2) (Fin 2) Eis)) 0 0 = _
          rw [hmatrix]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hact (w:HyperbolicSpace):integralComplexMatrix (T*G:levelTwo) • w=
            complexTranslation t.val • integralComplexMatrix G • w :=by
          change integralComplexMatrix (rationalEmbedding (ModularGroup.T^t.val)*G) • w=_
          rw [map_mul,mul_smul]
          change rationalComplex (ModularGroup.T^t.val) • integralComplexMatrix (G:SL(2,Eis)) • w =_
          fin_cases t
          · simp only [pow_zero,map_one,one_smul,Nat.cast_zero,show complexTranslation 0=1 by
              apply Matrix.SpecialLinearGroup.ext
              intro i j
              fin_cases i <;> fin_cases j <;> simp [complexTranslation]]
          · simp only [pow_one,rationalComplex_T_eq,Nat.cast_one]
        rcases ht with ht|ht
        · exact ⟨T*G,by rwa [hT],t,hact⟩
        · refine ⟨S*(T*G),by rwa [show ((S*(T*G):levelTwo):SL(2,Eis)) 0 0= -((G:SL(2,Eis)) 0 0+t.val*(G:SL(2,Eis)) 1 0) by
            have hneg (M:SL(2,Eis)) : (rationalEmbedding (ModularGroup.S^2)*M) 0 0= -M 0 0:=by
              have hmatrix : (ModularGroup.S ^ 2 : Matrix (Fin 2) (Fin 2) ℤ) =
                  !![-1, 0; 0, -1] := by decide
              change ((ModularGroup.S ^ 2 : Matrix (Fin 2) (Fin 2) ℤ).map
                (Int.castRingHom Eis) * (M : Matrix (Fin 2) (Fin 2) Eis)) 0 0 = _
              rw [hmatrix]
              simp [Matrix.mul_apply, Fin.sum_univ_two]
            exact (hneg _).trans (congrArg (fun x=> -x) hT)],t,?_⟩
          intro w
          change integralComplexMatrix (rationalEmbedding (ModularGroup.S^2)*(T*G)) • w=_
          rw [map_mul,mul_smul]
          change rationalComplex (ModularGroup.S^2) • integralComplexMatrix (T*G:levelTwo) • w =_
          rw [rationalComplex_S_sq_action,hact]
    have hm (w:HyperbolicSpace):integralComplexMatrix (B*T) • w=
        complexTranslation t.val • integralComplexMatrix (G*T) • w :=by
      simp only [map_mul,mul_smul]
      grind
    calc
      _=∫z in periodDomain,cubeAverage p hp.ne_zero cubicSourceResidualFunction
          (integralComplexMatrix (B*T) • upperPoint (3*(eisEmbedding (p^3)*z)) v hv):=by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hm,cubicSource_cube_period_finTwo p hp.ne_zero hprimary]
      _=_:=by rw [show ∫z in periodDomain,cubeAverage p hp.ne_zero cubicSourceResidualFunction (integralComplexMatrix ((B:SL(2,Eis))*T) • upperPoint (3*(eisEmbedding (p^3)*z)) v hv) = (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspConstant ((B:SL(2,Eis))*T)*(v:ℂ)^(2/3:ℂ) by
          let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData (B:SL(2,Eis)) p
            (GaussianShiftedPartition.representative (p^3) r) hp hprimary
          rw [cubeAverage_cusp_integral p hp.ne_zero cubicSourceResidualFunction
            cubicSourceResidualFunction_continuous (B*T) (p^3) v hv]
          have hpoint (r:Eis⧸Ideal.span {p^3}):
              ∫z in periodDomain,cubicSourceResidualFunction
                (cubeAverageMatrix p hp.ne_zero (GaussianShiftedPartition.representative (p^3) r) •
                  integralComplexMatrix (B*T) • upperPoint (3*(eisEmbedding (p^3)*z)) v hv) =
              complexCharacter ⟨(d r).matrix*(B:SL(2,Eis))⁻¹,(d r).congruent⟩*
                sourceCuspConstant ((B:SL(2,Eis))*T)*(v:ℂ)^(2/3:ℂ)*cubeCuspHeightWeight p (d r).exponent:=by
            rw [cubeSource_summand_average ((d r).right_upper T hT) hp.ne_zero v hv,
              CubeCuspData.right_upper_character,CubeCuspData.right_upper_exponent]
          simp_rw [hpoint]
          rw [show ∑' r:Eis⧸Ideal.span {p^3}, complexCharacter ⟨(d r).matrix*(B:SL(2,Eis))⁻¹,(d r).congruent⟩* sourceCuspConstant ((B:SL(2,Eis))*T)*v^(2/3:ℂ)*cubeCuspHeightWeight p (d r).exponent = sourceCuspConstant ((B:SL(2,Eis))*T)*(v:ℂ)^(2/3:ℂ) * actualCubeCuspPhaseSum B p hp hprimary (cubeCuspHeightWeight p) by
              unfold actualCubeCuspPhaseSum
              rw [←tsum_mul_left]
              apply tsum_congr
              grind]
          calc
            _= (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3*
              actualCubeCuspPhaseSum B p hp hprimary (cubeCuspHeightWeight p) *
                (sourceCuspConstant ((B:SL(2,Eis))*T)*(v:ℂ)^(2/3:ℂ)):=by ring
            _=_:=by rw [show (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 * actualCubeCuspPhaseSum B p hp hprimary (cubeCuspHeightWeight p)= (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹ by grind [actualCubeCuspPhaseSum_height]];ring,show sourceCuspConstant (B*T)=sourceCuspConstant (G*T) by
          unfold sourceCuspConstant
          apply integral_congr_ae
          filter_upwards [] with z
          rw [hm,cubicSource_period_finTwo]]

end

section

open scoped MatrixGroups

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)

lemma integralCoverMap_fiber
    (w) :
    integralCoverMap hHK ⁻¹' {integralOrbitProjection K w}=
      Set.range (fun q =>integralCoverFiberPoint H K q w) := by
  ext u
  constructor
  · intro hu
    induction u using Quotient.inductionOn with
    | _ z =>
      obtain ⟨k,hk⟩ := Quotient.exact hu
      refine ⟨k,?_⟩
      change integralCoverFiberPoint H K k w=integralOrbitProjection H z
      rw [integralCoverFiberPoint_mk]
      congr 1
      rw [←hk]
      exact inv_smul_smul k z
  · rintro ⟨q,rfl⟩
    exact integralCoverMap_fiberPoint hHK q w

lemma integralCoverMap_preimage_image (S) :
    integralOrbitProjection K ⁻¹' integralCoverMap hHK '' S =
      ⋃q : IntegralCoverCosets H K, integralCoverFiberPoint H K q ⁻¹' S := by
  ext w
  constructor
  · rintro ⟨u,hu,huw⟩
    have hh : u∈ integralCoverMap hHK ⁻¹' {integralOrbitProjection K w} := huw
    rw [integralCoverMap_fiber hHK w] at hh
    obtain ⟨q,rfl⟩ := hh
    exact Set.mem_iUnion.mpr ⟨q,hu⟩
  · intro hw
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hw
    exact ⟨integralCoverFiberPoint H K q w,hq,integralCoverMap_fiberPoint hHK q w⟩

theorem integralCoverMap_compact_preimage [H.IsFiniteRelIndex K]
    (S) (hS : IsCompact S) :
    IsCompact (integralCoverMap hHK ⁻¹' S) :=
  (show IsProperMap (integralCoverMap hHK) by
      let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
      apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      refine ⟨integralCoverMap_continuous hHK,by
          let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
          intro S hS
          have hq : Topology.IsQuotientMap (integralOrbitProjection K) := isQuotientMap_quotient_mk'
          apply hq.isCoinducing.isClosed_preimage.mp
          rw [integralCoverMap_preimage_image]
          exact isClosed_iUnion_of_finite (fun q=>hS.preimage (by
              rw [funext (integralCoverFiberPoint_rep H K q)]
              exact (continuous_integralOrbitProjection H).comp
                (continuous_hyperbolic_action (integralComplexMatrix ((integralCoverRep H K q)⁻¹))))),?_⟩
      intro q
      induction q using Quotient.inductionOn with
      | _ w =>
        change IsCompact (integralCoverMap hHK ⁻¹' {integralOrbitProjection K w})
        rw [integralCoverMap_fiber hHK w]
        exact (Set.finite_range _).isCompact).isCompact_preimage hS

end

section

open scoped MatrixGroups

section

open CubicKubota

section
variable {M : SL(2,Eis)} {p q : Eis} (d : CubeCuspData M p q) (hp : p≠0)

lemma cubeCuspTriangular_norm_sq_pos : 0<‖cubeCuspTriangular d hp 1 1‖^2 := by
  rw [cubeCuspTriangular_norm_sq]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)) _

section
variable (z : ℂ) (v : ℝ) (hv : 0<v)

def cubeReducedRemainder  :=
  sourceCuspRemainder d.matrix
    ((cubeCuspTriangular d hp 0 0*z+cubeCuspTriangular d hp 0 1)/cubeCuspTriangular d hp 1 1)
    (v/‖cubeCuspTriangular d hp 1 1‖^2) (div_pos hv (cubeCuspTriangular_norm_sq_pos d hp))

lemma cubeSource_remainder_summand :
    cubicSourceResidualFunction (cubeAverageMatrix p hp q • integralComplexMatrix M • upperPoint z v hv)=
      cubeReducedRemainder d hp z v hv+
        sourceCuspLeadingCoefficient d.matrix* v ^(2/3:ℂ)*cubeCuspHeightWeight p d.exponent := by
  rw [←mul_smul,cubeCuspTriangular_factor d hp,mul_smul,
    complex_upper_triangular_action (cubeCuspTriangular d hp) (cubeCuspTriangular_entries d hp).2.1]
  unfold cubeReducedRemainder sourceCuspRemainder
  rw [cubeCuspTriangular_height d hp v hv]
  ring

end

end

variable (M : SL(2,Eis)) (p : Eis) (hp : Prime p) (hprimary : lambda^2∣p-1)

lemma cubeSource_leading_sum :
    (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
      (∑' r:Eis⧸Ideal.span {p^3},
        let d:=actualCubeCuspData M p (GaussianShiftedPartition.representative (p^3) r) hp hprimary
        sourceCuspLeadingCoefficient d.matrix*cubeCuspHeightWeight p d.exponent)=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspLeadingCoefficient M := by
  let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData M p
    (GaussianShiftedPartition.representative (p^3) r) hp hprimary
  have h:=cubeSource_average_all_cusps M p hp hprimary 1 (by norm_num)
  rw [cubeAverage_cusp_integral p hp.ne_zero cubicSourceResidualFunction
    cubicSourceResidualFunction_continuous M (p^3) 1 (by norm_num)] at h
  have hpoint (r:Eis⧸Ideal.span {p^3}):
      ∫z in periodDomain,cubicSourceResidualFunction
        (cubeAverageMatrix p hp.ne_zero (GaussianShiftedPartition.representative (p^3) r) •
          integralComplexMatrix M • upperPoint (3*(eisEmbedding (p^3)*z)) 1 (by norm_num)) =
      sourceCuspConstant (d r).matrix*cubeCuspHeightWeight p (d r).exponent:=by
    rw [cubeSource_summand_average _ hp.ne_zero 1 _,
      ←sourceCuspConstant_congruent M (d r).matrix (d r).congruent]
    simp
  rw [tsum_congr hpoint] at h
  simp only [Complex.ofReal_one,Complex.one_cpow,mul_one] at h
  change (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
      ∑' r:Eis⧸Ideal.span {p^3}, sourceCuspLeadingCoefficient (d r).matrix*cubeCuspHeightWeight p (d r).exponent =_
  unfold sourceCuspLeadingCoefficient
  simp_rw [div_mul_eq_mul_div]
  rw [tsum_div_const]
  grind

theorem cubeSource_difference_eq_remainders (z) (v) (hv:0<v) :
    cubeAverage p hp.ne_zero cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)-
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)=
    (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
      (∑' r:Eis⧸Ideal.span {p^3},
        let d:=actualCubeCuspData M p (GaussianShiftedPartition.representative (p^3) r) hp hprimary
        cubeReducedRemainder d hp.ne_zero z v hv)-
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspRemainder M z v hv := by
  let d (r:Eis⧸Ideal.span {p^3}):=actualCubeCuspData M p
    (GaussianShiftedPartition.representative (p^3) r) hp hprimary
  let:Finite (Eis⧸Ideal.span {p^3}):=finite_quotient_span (pow_ne_zero 3 hp.ne_zero)
  have hpoint (r:Eis⧸Ideal.span {p^3}):
      cubicSourceResidualFunction (cubeAverageMatrix p hp.ne_zero
        (GaussianShiftedPartition.representative (p^3) r) • integralComplexMatrix M • upperPoint z v hv)=
      cubeReducedRemainder (d r) hp.ne_zero z v hv+(v:ℂ)^(2/3:ℂ)*
        (sourceCuspLeadingCoefficient (d r).matrix*cubeCuspHeightWeight p (d r).exponent):=by
    rw [cubeSource_remainder_summand _ hp.ne_zero z v hv]
    ring
  rw [show cubeAverage p hp.ne_zero cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)= (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 * ∑' r:Eis⧸Ideal.span {p^3},cubeReducedRemainder (d r) hp.ne_zero z v hv + (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceCuspLeadingCoefficient M*(v:ℂ)^(2/3:ℂ) by
      unfold cubeAverage
      rw [tsum_congr hpoint,Summable.of_finite.tsum_add Summable.of_finite,tsum_mul_left]
      calc
        _=(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
            ∑' r:Eis⧸Ideal.span {p^3},cubeReducedRemainder (d r) hp.ne_zero z v hv +
          (v:ℂ)^(2/3:ℂ)*((Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
            ∑' r:Eis⧸Ideal.span {p^3},sourceCuspLeadingCoefficient (d r).matrix*cubeCuspHeightWeight p (d r).exponent):=by ring
        _=_:=by rw [cubeSource_leading_sum M p hp hprimary];ring]
  unfold sourceCuspRemainder
  ring

end

variable (p : Eis) (hp : p≠0)
include hp

lemma cubePrime_norm_ge_one : 1≤‖eisEmbedding p‖ := by
  have hn:1≤‖eisEmbedding p‖^2:=by
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((Ideal.absNorm_ne_zero_iff _).mpr (finite_quotient_span hp))
  nlinarith [norm_nonneg (eisEmbedding p)]

lemma cube_normalized_sum_bound
    (f: Eis⧸Ideal.span {p^3} →ℂ) (B) (_hB:0≤B) (hf:∀r,‖f r‖≤B) :
    ‖(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3*(∑' r,f r)‖≤B := by
  let:Finite (Eis⧸Ideal.span {p^3}):=finite_quotient_span (pow_ne_zero 3 hp)
  have hq: Ideal.absNorm (Ideal.span {p}) ≠0:=by exact_mod_cast (Ideal.absNorm_ne_zero_iff _).mpr (finite_quotient_span hp)
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  calc
    _≤_:=
      mul_le_mul_of_nonneg_left (show ‖∑' r,f r‖≤(Ideal.absNorm (Ideal.span {p}):ℝ)^3*B by
          calc
            _≤∑' r,‖f r‖:=norm_tsum_le_tsum_norm Summable.of_finite
            _≤∑' (_:Eis⧸Ideal.span {p^3}),B:=(Summable.of_finite).tsum_le_tsum hf Summable.of_finite
            _=_:=by
              rw [tsum_const,nsmul_eq_mul]
              change (Ideal.absNorm (Ideal.span {p^3}):ℝ)*B=_
              simp) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) 3)
    _=B:=by field_simp

end

open scoped MatrixGroups

lemma integralCoverTraceFunction_hasCompactSupport {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) [H.IsFiniteRelIndex K] (f)
    (hf : HasCompactSupport f) : HasCompactSupport (integralCoverTraceFunction H K f) := by
  let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
  apply HasCompactSupport.of_support_subset_isCompact
    (hf.isCompact.image (integralCoverMap_continuous hHK))
  intro q hq
  induction q using Quotient.inductionOn with
  | _ w =>
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    exact ⟨integralCoverFiberPoint H K r w,subset_tsupport f hr,
      integralCoverMap_fiberPoint hHK r w⟩

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

section
variable (f : KernelQuotient→ℂ)

def kernelCorrespondenceFunction : KernelQuotient→ℂ :=
  integralCoverTraceFunction H globalKubotaKernel
    (fun q=>f (integralCoverMap hJK (integralConjugateMap e g he q)))

omit [J.IsFiniteRelIndex globalKubotaKernel] in
lemma kernelCorrespondenceFunction_lift (w) :
    kernelCorrespondenceFunction hJK e g he f (integralOrbitProjection globalKubotaKernel w)=
      letI : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
      ∑q : IntegralCoverCosets H globalKubotaKernel,
        f (integralOrbitProjection globalKubotaKernel
          ((g*integralComplexMatrix ((integralCoverRep H globalKubotaKernel q)⁻¹:
              globalKubotaKernel))•w)) := by
  let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
  change ∑q : IntegralCoverCosets H globalKubotaKernel,
    f _ =_
  apply Finset.sum_congr rfl
  intro q _
  rw [integralCoverFiberPoint_rep,integralSubgroup_smul,
    integralConjugateMap_projection,integralCoverMap_projection,mul_smul]

end

def kernelCorrespondenceTest (f : kernelSmoothTests) : kernelSmoothTests :=
  ⟨kernelCorrespondenceFunction hJK e g he f.1,
    by
        let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
        apply kernel_contMDiff_of_lift
        simp_rw [kernelCorrespondenceFunction_lift]
        apply ContMDiff.sum
        intro q _
        exact (f.2.1.comp kernelProjection_contMDiff).comp
          (hyperbolicAction_contMDiff (g*integralComplexMatrix
            ((integralCoverRep H globalKubotaKernel q)⁻¹))),
    by
        apply integralCoverTraceFunction_hasCompactSupport hHK
        exact (show HasCompactSupport (fun q=>f.1 (integralCoverMap hJK q)) by
            apply HasCompactSupport.of_support_subset_isCompact
              (integralCoverMap_compact_preimage hJK _ f.2.2.isCompact)
            intro q hq
            exact subset_tsupport f.1 hq).comp_homeomorph
          (integralConjugateHomeomorph e g he)⟩
