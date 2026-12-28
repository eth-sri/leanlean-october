module

public import OAI.NumberTheory.DirichletL.Eisenstein.CoverTrace

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

namespace CubicEisenstein

open scoped MatrixGroups

variable (M : SL(2,ActualEisensteinCubic.O))

theorem sourceCusp_average_enlarged_affine (b : ActualEisensteinCubic.O) (hb : b≠0)
    (c) (v) (hv : 0<v) :
    ∫z in periodDomain,cubicSourceResidualFunction
      (integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z+c)) v hv) =
      sourceCuspConstant M* v ^(2/3:ℂ) := (period_integral_eisenstein_affine
    (fun z=>cubicSourceResidualFunction (integralComplexMatrix M • upperPoint (3*z) v hv))
    (show Continuous (fun z : ℂ=>cubicSourceResidualFunction (integralComplexMatrix M • upperPoint (3*z) v hv)) by
        let c : ℂ→UpperCoordinates := fun z=>⟨(3*z,v),hv⟩
        have ht := (continuous_translatedUpperCoordinates (integralComplexMatrix M)).comp (show Continuous c by fun_prop)
        exact cubicSourceResidualFunction_continuous.comp (by fun_prop)).measurable
    (by
        intro n z
        obtain ⟨G,j,T,hT,_,_,hM⟩ := OAI.EisensteinCuspModThree.three_cusp_decomposition M
        have he (w : HyperbolicSpace) : cubicSourceResidualFunction (integralComplexMatrix M • w)=
            OAI.CubicKubota.levelTwoComplexCharacter G*cubicSourceResidualFunction
              (integralComplexMatrix (OAI.EisensteinCuspModThree.cuspRepresentative j) • integralComplexMatrix T • w) := by
          rw [hM,map_mul,map_mul,mul_smul,mul_smul,cubicSourceResidualFunction_automorphy]
        calc
          _ = OAI.CubicKubota.levelTwoComplexCharacter G*cubicSourceResidualFunction
              (integralComplexMatrix (OAI.EisensteinCuspModThree.cuspRepresentative j) •
                integralComplexMatrix T • upperPoint (3*(z+3*eisEmbedding n)) v hv) := he _
          _ = OAI.CubicKubota.levelTwoComplexCharacter G*cubicSourceResidualFunction
              (integralComplexMatrix (OAI.EisensteinCuspModThree.cuspRepresentative j) •
                integralComplexMatrix T • upperPoint (3*z) v hv) :=
            congrArg (fun w : ℂ=>OAI.CubicKubota.levelTwoComplexCharacter G*w)
              (by
                  have hp := (sourceCuspRepresentative_periodic j v hv)
                  rw [integral_upper_triangular_action T hT,integral_upper_triangular_action T hT]
                  have hleft : eisEmbedding (T 0 0)^2*(3*(z+3*eisEmbedding n))+
                      eisEmbedding (T 0 0*T 0 1)=
                      3*(eisEmbedding (T 0 0)^2*z+eisEmbedding (T 0 0*T 0 1)/3 +
                        3*eisEmbedding (T 0 0 ^2*n)) := by
                    grind
                  grind)
          _ = _ := (he _).symm) b hb c).trans (sourceCusp_average_all M v hv)

theorem sourceCusp_average_complex_upper (T : SL(2,ℂ))
    (hT : T 1 0=0) (b d : ActualEisensteinCubic.O) (hd : d≠0)
    (hscale : T 0 0/T 1 1 *eisEmbedding b=eisEmbedding d)
    (v) (hv : 0<v) :
    ∫z in periodDomain,cubicSourceResidualFunction
      (integralComplexMatrix M • T • upperPoint (3*(eisEmbedding b*z)) v hv) =
      sourceCuspConstant M* (v/‖T 1 1‖^2:ℝ) ^(2/3:ℂ) := by
  have hcoord (z : ℂ) : (T 0 0*(3*(eisEmbedding b*z))+T 0 1)/T 1 1=
      3*(eisEmbedding d*z+ T 0 1/T 1 1 /3) := by
    grind
  simp_rw [complex_upper_triangular_action T hT,hcoord]
  exact sourceCusp_average_enlarged_affine M d hd _ _ _

lemma sourceCuspConstant_congruent (N)
    (h : N*M⁻¹∈CubicKubota.levelThree) :
    sourceCuspConstant N=
      CubicKubota.complexCharacter ⟨N*M⁻¹,h⟩*sourceCuspConstant M := by
  let g : CubicKubota.levelThree := ⟨N*M⁻¹,h⟩
  let g₂ : CubicKubota.levelTwo :=
    ⟨g,CubicKubota.levelThree_le_levelTwo g.property⟩
  have hh := sourceCuspConstant_left g₂ M
  rw [show g₂*M=N by
      change N*M⁻¹ *M=N
      group] at hh
  rwa [CubicKubota.levelTwoComplexCharacter_restrict] at hh

end CubicEisenstein

section

open scoped MatrixGroups

namespace CubicEisenstein

section

open CubicKubota

variable {A : SL(2,Eis)} {p q : Eis} (d : CubeCuspData A p q) (hp : p≠0)

def cubeCuspTriangular  :=
  (integralComplexMatrix d.matrix)⁻¹*cubeAverageMatrix p hp q*integralComplexMatrix A

lemma cubeCuspTriangular_factor :
    cubeAverageMatrix p hp q*integralComplexMatrix A=
      integralComplexMatrix d.matrix*cubeCuspTriangular d hp := by
  unfold cubeCuspTriangular
  group

lemma cubeCuspTriangular_entries :
    cubeCuspTriangular d hp 0 0=(cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val ∧
    cubeCuspTriangular d hp 1 0=0 ∧
    cubeCuspTriangular d hp 1 1=(cubeDilationRoot p)⁻¹*eisEmbedding p^(3-d.exponent.val) := by
  let B:=cubeAverageMatrix p hp q*integralComplexMatrix A
  have hz:=cubeDilationRoot_ne_zero p hp
  have he:=cubeDilationRoot_sq p
  have hx:eisEmbedding (A 0 0)+3*eisEmbedding q*eisEmbedding (A 1 0)=
      eisEmbedding p^d.exponent.val*eisEmbedding (d.matrix 0 0):=by
    simpa only [map_add,map_mul,map_pow,map_ofNat] using congrArg eisEmbedding d.first
  have hy:eisEmbedding p^3*eisEmbedding (A 1 0)=
      eisEmbedding p^d.exponent.val*eisEmbedding (d.matrix 1 0):=by
    simpa only [map_mul,map_pow] using congrArg eisEmbedding d.second
  have hB0:B 0 0=(cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val*eisEmbedding (d.matrix 0 0):=by
    change ∑k:Fin 2,cubeAverageMatrix p hp q 0 k*integralComplexMatrix A k 0 =_
    rw [Fin.sum_univ_two]
    simp only [cubeAverageMatrix_entries,integralComplexMatrix_apply,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    grind
  have hB1:B 1 0=(cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val*eisEmbedding (d.matrix 1 0):=by
    change ∑k:Fin 2,cubeAverageMatrix p hp q 1 k*integralComplexMatrix A k 0 =_
    rw [Fin.sum_univ_two]
    simp only [cubeAverageMatrix_entries,integralComplexMatrix_apply,Matrix.cons_val_one,
      Matrix.cons_val_zero,Matrix.cons_val_fin_one,Matrix.of_apply,zero_mul,zero_add]
    grind
  have hinv:(integralComplexMatrix d.matrix : Matrix (Fin 2) (Fin 2) ℂ)⁻¹=
      !![eisEmbedding (d.matrix 1 1),-eisEmbedding (d.matrix 0 1);
        -eisEmbedding (d.matrix 1 0),eisEmbedding (d.matrix 0 0)] := by
    rw [Matrix.inv_def,Matrix.SpecialLinearGroup.det_coe,Ring.inverse_one,one_smul,Matrix.adjugate_fin_two]
    rfl
  have hT:cubeCuspTriangular d hp=(integralComplexMatrix d.matrix)⁻¹*B:=by
    dsimp [cubeCuspTriangular,B]
    group
  have hdet:eisEmbedding (d.matrix 0 0)*eisEmbedding (d.matrix 1 1)-
      eisEmbedding (d.matrix 0 1)*eisEmbedding (d.matrix 1 0)=1:=by
    have hd:d.matrix 0 0*d.matrix 1 1-d.matrix 0 1*d.matrix 1 0=1:=by
      simpa only [Matrix.det_fin_two] using d.matrix.property
    simpa only [map_sub,map_mul,map_one] using congrArg eisEmbedding hd
  have h00:cubeCuspTriangular d hp 0 0=(cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val:=by
    rw [hT]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,integralComplexMatrix_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.of_apply,hB0,hB1]
    grind
  have h10:cubeCuspTriangular d hp 1 0=0:=by
    rw [hT]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,integralComplexMatrix_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.of_apply,hB0,hB1]
    ring
  refine ⟨h00,h10,?_⟩
  have hd:cubeCuspTriangular d hp 0 0*cubeCuspTriangular d hp 1 1=1:=by
    simpa only [Matrix.det_fin_two,h10,mul_zero,sub_zero] using (cubeCuspTriangular d hp).property
  rw [h00] at hd
  apply mul_left_cancel₀ (show (cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val≠0 by grind)
  rw [hd]
  have hpow:eisEmbedding p^d.exponent.val*eisEmbedding p^(3-d.exponent.val)=eisEmbedding p^3:=by
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
  grind

end

open CubicKubota

private lemma cube_scale_norm_real (r:ℝ) (hr:0<r) (j:Fin 4) :
    (r^3)⁻¹*(r^(3-j.val))^2=r^(3-2*(j.val:ℝ)) := by
  fin_cases j <;> norm_num [Real.rpow_neg_natCast,Real.rpow_neg_one]
  all_goals field_simp

variable {A : SL(2,Eis)} {p q : Eis} (d : CubeCuspData A p q) (hp : p≠0)

lemma cubeCuspTriangular_norm_sq :
    ‖cubeCuspTriangular d hp 1 1‖^2 =
      ‖eisEmbedding p‖^(3-2*(d.exponent.val:ℝ)) := by
  obtain ⟨_,_,h11⟩:=cubeCuspTriangular_entries d hp
  rw [h11,norm_mul,norm_inv,norm_pow,mul_pow,inv_pow, show ‖cubeDilationRoot p‖^2=‖eisEmbedding p‖^3 by rw [←norm_pow,cubeDilationRoot_sq,norm_pow]]
  exact cube_scale_norm_real _ (norm_pos_iff.mpr (eisEmbedding_ne_zero hp)) d.exponent

lemma cubeCuspTriangular_height (v:ℝ) (hv:0<v) :
    (v/‖cubeCuspTriangular d hp 1 1‖^2:ℝ) ^(2/3:ℂ)=
      v ^(2/3:ℂ)*cubeCuspHeightWeight p d.exponent := by
  have hr:0<‖eisEmbedding p‖:=norm_pos_iff.mpr (eisEmbedding_ne_zero hp)
  rw [cubeCuspTriangular_norm_sq]
  have hnon:0<‖eisEmbedding p‖^(3-2*(d.exponent.val:ℝ)):=Real.rpow_pos_of_pos hr _
  rw [←show ((2/3:ℝ):ℂ)= 2/3 by norm_num,←Complex.ofReal_cpow (le_of_lt (div_pos hv hnon)),
    ←Complex.ofReal_cpow hv.le]
  unfold cubeCuspHeightWeight
  rw [←eisEmbedding_norm_sq_eq_absNorm_span, ←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Real.div_rpow hv.le hnon.le,←Real.rpow_mul hr.le, show (‖eisEmbedding p‖^2)^((2*(d.exponent.val:ℝ)-3)/3)= ‖eisEmbedding p‖^((2*(d.exponent.val:ℝ)-3)/3 *2) by
      rw [←Real.rpow_natCast_mul hr.le 2]
      congr 1
      ring,div_eq_mul_inv,←Real.rpow_neg hr.le]
  congr 1
  ring_nf

end CubicEisenstein

namespace CubicKubota

open CubicEisenstein CubicJacobiGlobal

lemma levelTwo_primary_shift_cases (A:levelTwo) :
    ∃t:Fin 2, lambda^2∣ (A:SL(2,Eis)) 0 0+ t.val *(A:SL(2,Eis)) 1 0 -1 ∨
      lambda^2∣ -((A:SL(2,Eis)) 0 0+ t.val *(A:SL(2,Eis)) 1 0) -1 := by
  rcases integer_congruence_primary_cases ((A:SL(2,Eis)) 0 0)
    (levelTwoRight A 0 0) (levelTwo_entry_integer A 0 0) with ha|ha|ha
  · rcases integer_congruence_primary_cases ((A:SL(2,Eis)) 1 0)
      (levelTwoRight A 1 0) (levelTwo_entry_integer A 1 0) with hc|hc|hc
    · exact (residue_lambda_prime.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self lambda (by decide)).trans
              (lambda_sq_dvd_three.trans (by
                  rw [←show (A:SL(2,Eis)) 0 0*(A:SL(2,Eis)) 1 1- (A:SL(2,Eis)) 0 1*(A:SL(2,Eis)) 1 0=1 by simpa only [Matrix.det_fin_two] using (A:SL(2,Eis)).property]
                  exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hc _)))))).elim
    · refine ⟨1,Or.inl ?_⟩
      convert dvd_add (lambda_sq_dvd_three.trans ha) hc using 1 ; norm_num ; ring
    · refine ⟨1,Or.inr ?_⟩
      convert dvd_add (dvd_neg.mpr (lambda_sq_dvd_three.trans ha)) hc using 1 ; norm_num ; ring
  · exact ⟨0,Or.inl (by simpa using ha)⟩
  · exact ⟨0,Or.inr (by simpa using ha)⟩

end CubicKubota

namespace CubicEisenstein

lemma rationalComplex_S_sq_action (w:HyperbolicSpace) :
    rationalComplex (ModularGroup.S^2) • w=w := by
  obtain ⟨z,v,hv,rfl⟩:=upperPoint_surjective w
  rw [show rationalComplex (ModularGroup.S^2)=complexDiagonal (-1) (by norm_num) by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      change eisEmbedding ((Int.castRingHom Eis) ((ModularGroup.S ^ 2 : SL(2,ℤ)) i j)) = _
      rw [congrFun (congrFun (show ((ModularGroup.S ^ 2 : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, -1] by decide) i) j]
      fin_cases i <;> fin_cases j <;> simp [complexDiagonal],complexDiagonal_action]
  simp

lemma rationalComplex_T_eq : rationalComplex ModularGroup.T=complexTranslation 1 := by
  rw [← rationalUnipotent_one]
  apply Subtype.ext
  rw [rationalComplex_unipotent_coe]
  norm_num [complexTranslation]

end CubicEisenstein

namespace CubicKubota

lemma matrix_mul_upper_first_column (A T:SL(2,Eis)) (hT:T 1 0=0) (i) :
    (A*T) i 0=A i 0*T 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,hT,mul_zero,add_zero]

namespace CubeCuspData

variable {A:SL(2,Eis)} {p q:Eis}

def right_upper (d:CubeCuspData A p q) (T:SL(2,Eis)) (hT:T 1 0=0) :
    CubeCuspData (A*T) p q where
  exponent:=d.exponent
  matrix:=d.matrix*T
  first:=by
    simp only [matrix_mul_upper_first_column _ T hT]
    linear_combination d.first*(T 0 0)
  second:=by
    simp only [matrix_mul_upper_first_column _ T hT]
    linear_combination d.second*(T 0 0)
  congruent:=by
    have he:(d.matrix*T)*(A*T)⁻¹=d.matrix*A⁻¹:=by group
    rw [he]
    exact d.congruent

variable (d : CubeCuspData A p q) (T : SL(2,Eis)) (hT : T 1 0=0)

lemma right_upper_exponent :
    (d.right_upper T hT).exponent=d.exponent := rfl

lemma right_upper_character :
    complexCharacter ⟨(d.right_upper T hT).matrix*(A*T)⁻¹,(d.right_upper T hT).congruent⟩=
      complexCharacter ⟨d.matrix*A⁻¹,d.congruent⟩ := by
  apply congrArg complexCharacter
  apply Subtype.ext
  change d.matrix*T *(A*T)⁻¹=d.matrix*A⁻¹
  group

end CubeCuspData

end CubicKubota

end

namespace CubicEisenstein

section

open scoped MatrixGroups

variable (p : Eis) (hp : p≠0) (F : HyperbolicSpace→ℂ) (hF : Continuous F)
include hF

lemma cubeAverage_continuous :
    Continuous (cubeAverage p hp F) := by
  let:Finite (Eis⧸Ideal.span {p^3}):=finite_quotient_span (pow_ne_zero 3 hp)
  let:Fintype (Eis⧸Ideal.span {p^3}):=Fintype.ofFinite _
  unfold cubeAverage
  simp only [tsum_fintype]
  fun_prop

lemma cubeAverage_cusp_integral
    (M:SL(2,Eis)) (b:Eis) (v) (hv:0<v) :
    ∫z in periodDomain,cubeAverage p hp F
      (integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z)) v hv) =
    (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹^3 *
      ∑' r:Eis⧸Ideal.span {p^3}, ∫z in periodDomain,
        F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
          integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z)) v hv) := by
  let:Finite (Eis⧸Ideal.span {p^3}):=finite_quotient_span (pow_ne_zero 3 hp)
  let:Fintype (Eis⧸Ideal.span {p^3}):=Fintype.ofFinite _
  let c:ℂ→UpperCoordinates:=fun z=>⟨(3*(eisEmbedding b*z),v),hv⟩
  have hc:Continuous c:=by
    fun_prop
  have hi (r:Eis⧸Ideal.span {p^3}):IntegrableOn (fun z=>
        F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
          integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z)) v hv)) periodDomain:=by
    apply periodDomain_integrable_of_continuous
    simpa only [Function.comp_def,c,mul_smul] using hF.comp ((continuous_translatedUpperCoordinates
          (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r)*integralComplexMatrix M)).comp hc)
  unfold cubeAverage
  simp only [tsum_fintype]
  rw [integral_const_mul]
  congr 1
  exact integral_finsetSum _ (fun r _=>hi r)

end

variable (F : KernelQuotientL2)

theorem kernelSourceProjection_variationalResolvent :
    kernelVariationalResolvent (kernelSourceProjection F)=
      kernelSourceProjection (kernelVariationalResolvent F) := by
  rw [kernelSourceProjection_apply,kernelSourceProjection_apply,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact kernelSource_variationalResolvent _ F

theorem kernelSourceProjection_eigenvector
    (eigenvalue : ℂ) (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph) :
    (kernelSourceProjection F,eigenvalue • kernelSourceProjection F)∈kernelEnergyLaplacian.graph := by
  simpa  using show (kernelSourceProjection F,kernelSourceProjection (eigenvalue • F))∈kernelEnergyLaplacian.graph by
      rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hF ⊢
      rw [←map_add,kernelSourceProjection_variationalResolvent,hF]

end CubicEisenstein

open scoped MatrixGroups

namespace CubicEisenstein

open CubicKubota EisensteinCuspModThree

section
variable (M : SL(2,ActualEisensteinCubic.O))

def sourceCuspLeadingCoefficient  :=
  sourceCuspConstant M / (9*Real.sqrt 3/2:ℝ)

def sourceCuspRemainder (z) (v : ℝ) (hv : 0<v)  :=
  cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)-
    sourceCuspLeadingCoefficient M* v ^(2/3:ℂ)

end

theorem sourceCuspRemainder_bound_all (K a)
    (hK : ∀j,∀z,∀v,∀hv,a≤v→
      ‖sourceCuspRemainder (cuspRepresentative j) z v hv‖≤K/v^3)
    (M) (z) (v) (hv : 0<v) (hav : a≤v) :
    ‖sourceCuspRemainder M z v hv‖≤K/v^3 := by
  obtain ⟨G,j,T,hT,_,_,hM⟩ := three_cusp_decomposition M
  rw [show sourceCuspRemainder M z v hv= levelTwoComplexCharacter G*sourceCuspRemainder (cuspRepresentative j) (eisEmbedding (T 0 0)^2*z+eisEmbedding (T 0 0*T 0 1)) v hv by
      unfold sourceCuspRemainder
      rw [show cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)= levelTwoComplexCharacter G*cubicSourceResidualFunction (integralComplexMatrix (cuspRepresentative j) • upperPoint (eisEmbedding (T 0 0)^2*z+eisEmbedding (T 0 0*T 0 1)) v hv) by
          rw [hM,map_mul,map_mul,mul_smul,mul_smul,cubicSourceResidualFunction_automorphy,
            integral_upper_triangular_action T hT], show sourceCuspLeadingCoefficient M= levelTwoComplexCharacter G*sourceCuspLeadingCoefficient (cuspRepresentative j) by
                unfold sourceCuspLeadingCoefficient
                rw [hM,sourceCuspConstant_upper_right _ T hT,sourceCuspConstant_left]
                ring]
      ring,norm_mul,
    norm_levelTwoComplexCharacter,one_mul]
  grind

lemma sourceCuspConstant_one : sourceCuspConstant 1 =sourcePrincipalCuspConstant := by
  simpa only [sourceCuspConstant,cuspRepresentative,cuspParameter,lowerCuspMatrix_zero,
    ite_true,Complex.ofReal_one,Complex.one_cpow,mul_one] using sourceCuspRepresentative_average (0:Fin 3) 1 (by norm_num)

lemma sourceCuspLeadingCoefficient_one :
    sourceCuspLeadingCoefficient 1 = 3* Real.pi *constantArithmeticResidue := by
  rw [sourceCuspLeadingCoefficient,sourceCuspConstant_one,sourcePrincipalCuspConstant]
  simp

lemma sourceCuspRemainder_one (z) (v) (hv : 0<v) :
    sourceCuspRemainder 1 z v hv=
      sourceBesselCoefficients.fullFunction 0 (upperPoint z v hv) := by
  rw [sourceCuspRemainder,sourceCuspLeadingCoefficient_one,map_one,one_smul,
    cubicSourceResidualFunction_eq_bessel]
  simp only [sourceBesselFunction,SubexponentialBesselCoefficients.fullFunction,
    hyperbolicHeight_upperPoint,zero_mul,zero_add]
  ring

end CubicEisenstein

namespace CubicEisenstein

lemma integralCoverDomain_projection_measurePreserving {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] :
    MeasurePreserving (integralOrbitProjection H)
      (hyperbolicVolume.restrict (integralCoverDomain H K)) (integralQuotientVolume H) :=
  ⟨measurable_integralOrbitProjection H,integralQuotientVolume_independent H (hHK.trans hK) _
    (integralCoverDomain_isFundamentalDomain hHK hK)⟩

section
variable (H K : Subgroup (SL(2,ActualEisensteinCubic.O))) (q : IntegralCoverCosets H K)

lemma integralCoverSheet_measurePreserving :
    MeasurePreserving (fun w =>integralCoverRep H K q•w)
      (hyperbolicVolume.restrict (integralCoverSheet H K q))
      (hyperbolicVolume.restrict (hyperbolicFundamentalSet K)) :=
  (measurePreserving_smul (integralCoverRep H K q) hyperbolicVolume).restrict_preimage
    (hyperbolicFundamentalSet_measurable K)

lemma integralCoverFiberPoint_rep_smul (w) :
    integralCoverFiberPoint H K q (integralCoverRep H K q•w)=integralOrbitProjection H w := by
  rw [integralCoverFiberPoint_rep,inv_smul_smul]

end

lemma integralCoverFiber_integrable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]
    (f : IntegralOrbitQuotient H→ℂ) (hmeas : Measurable f)
    (hf : Integrable f (integralQuotientVolume H)) (q) :
    IntegrableOn (fun w=>f (integralCoverFiberPoint H K q w))
      (hyperbolicFundamentalSet K) hyperbolicVolume := by
  apply ((integralCoverSheet_measurePreserving H K q).integrable_comp
    (hmeas.comp (integralCoverFiberPoint_measurable H K q)).aestronglyMeasurable).mp
  simpa only [IntegrableOn,Function.comp_def,integralCoverFiberPoint_rep_smul] using IntegrableOn.mono_set ((integralCoverDomain_projection_measurePreserving hHK hK).integrable_comp_of_integrable hf) (Set.subset_iUnion (integralCoverSheet H K) q)

lemma integralCoverFiber_integral (H K)
    (q) (f : IntegralOrbitQuotient H→ℂ) :
    ∫w in hyperbolicFundamentalSet K,f (integralCoverFiberPoint H K q w)∂hyperbolicVolume =
      ∫w in integralCoverSheet H K q,f (integralOrbitProjection H w)∂hyperbolicVolume := by
  simpa only [integralCoverSheet,integralCoverFiberPoint_rep_smul] using ((measurePreserving_smul (integralCoverRep H K q) hyperbolicVolume).setIntegral_preimage_emb
        (measurableEmbedding_const_smul (integralCoverRep H K q))
        (fun w=>f (integralCoverFiberPoint H K q w)) (hyperbolicFundamentalSet K)).symm

theorem integralCoverTraceFunction_integral {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]
    (f) (hmeas : Measurable f)
    (hf : Integrable f (integralQuotientVolume H)) :
    ∫q,integralCoverTraceFunction H K f q∂integralQuotientVolume K =
      ∫q,f q∂integralQuotientVolume H := by
  let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
  have hS (q : IntegralCoverCosets H K) : IntegrableOn (fun w=>f _)
      (integralCoverSheet H K q) hyperbolicVolume :=
    IntegrableOn.mono_set ((integralCoverDomain_projection_measurePreserving hHK hK).integrable_comp_of_integrable hf) (Set.subset_iUnion (integralCoverSheet H K) q)
  rw [integralQuotientVolume_integral K _
    (integralCoverTraceFunction_measurable H K f hmeas).aestronglyMeasurable]
  change ∫w in hyperbolicFundamentalSet K,
    ∑q : IntegralCoverCosets H K,f _∂hyperbolicVolume =_
  rw [integral_finsetSum Finset.univ (fun q _=>integralCoverFiber_integrable hHK hK f hmeas hf q)]
  simp_rw [integralCoverFiber_integral H K]
  rw [←integral_iUnion_fintype (integralCoverSheet_measurable H K)
    (integralCoverSheet_pairwiseDisjoint H K hK) hS]
  rw [←(integralCoverDomain_projection_measurePreserving hHK hK).map_eq]
  exact (integral_map (measurable_integralOrbitProjection H).aemeasurable hmeas.aestronglyMeasurable).symm
