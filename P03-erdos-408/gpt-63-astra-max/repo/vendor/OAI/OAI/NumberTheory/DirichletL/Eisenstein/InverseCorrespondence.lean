module

public import OAI.NumberTheory.DirichletL.Eisenstein.CoverTrace

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace CubicEisenstein
open scoped MatrixGroups

section
variable (M : SL(2,ActualEisensteinCubic.O))

theorem sourceCusp_average_enlarged_affine (b : ActualEisensteinCubic.O) (hb : b≠0)
    (c : ℂ) (v : ℝ) (hv : 0<v) :
    (∫z in periodDomain,cubicSourceResidualFunction
      (integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z+c)) v hv))=
      sourceCuspConstant M*(v:ℂ)^(2/3:ℂ) := period_integral_eisenstein_affine
    (fun z=>cubicSourceResidualFunction <| integralComplexMatrix M • upperPoint (3*z) v hv)
    (sourceCusp_scaled_continuous M v hv).measurable
    (sourceCusp_scaled_periodic M v hv) b hb c |>.trans <| sourceCusp_average_all M v hv

theorem sourceCusp_average_complex_upper (T : SL(2,ℂ))
    (hT : T 1 0=0) (b d : ActualEisensteinCubic.O) (hd : d≠0)
    (hscale : T 0 0/T 1 1*eisEmbedding b=eisEmbedding d)
    (v : ℝ) (hv : 0<v) :
    (∫z in periodDomain,cubicSourceResidualFunction
      (integralComplexMatrix M • (T • upperPoint (3*(eisEmbedding b*z)) v hv)))=
      sourceCuspConstant M*((v/‖T 1 1‖^2:ℝ):ℂ)^(2/3:ℂ) := by
  have hcoord (z : ℂ) : (T 0 0*(3*(eisEmbedding b*z))+T 0 1)/T 1 1=
      3*(eisEmbedding d*z+T 0 1/T 1 1/3) := by
    rw [add_div,
      show T 0 0*(3*(eisEmbedding b*z))/T 1 1=
      3*(T 0 0/T 1 1*eisEmbedding b)*z by ring,hscale]
    ring
  simp_rw [complex_upper_triangular_action T hT,hcoord]
  exact sourceCusp_average_enlarged_affine M d hd _ _ _

end

lemma sourceCuspConstant_congruent (M N : SL(2,ActualEisensteinCubic.O))
    (h : N*M⁻¹∈CubicKubota.levelThree) :
    sourceCuspConstant N=
      CubicKubota.complexCharacter ⟨N*M⁻¹,h⟩*sourceCuspConstant M := by
  let g : CubicKubota.levelThree := ⟨N*M⁻¹,h⟩
  let g₂ : CubicKubota.levelTwo :=
    ⟨(g:SL(2,ActualEisensteinCubic.O)),CubicKubota.levelThree_le_levelTwo g.property⟩
  have hg : (g₂:SL(2,ActualEisensteinCubic.O))*M=N := by
    change N*M⁻¹*M=N
    group
  have hh := sourceCuspConstant_left g₂ M
  rw [hg] at hh
  rw [CubicKubota.levelTwoComplexCharacter_restrict] at hh
  exact hh

end CubicEisenstein

section
open scoped MatrixGroups

namespace CubicEisenstein

section
open CubicJacobiGlobal CubicKubota

variable {A:SL(2,Eis)} {p q:Eis} (d:CubeCuspData A p q) (hp:p≠0)

def cubeCuspTriangular : SL(2,ℂ) :=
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
    change (∑k:Fin 2,cubeAverageMatrix p hp q 0 k*integralComplexMatrix A k 0)=_
    rw [Fin.sum_univ_two]
    simp only [cubeAverageMatrix_entries,integralComplexMatrix_apply,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    linear_combination (cubeDilationRoot p)⁻¹*hx
  have hB1:B 1 0=(cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val*eisEmbedding (d.matrix 1 0):=by
    change (∑k:Fin 2,cubeAverageMatrix p hp q 1 k*integralComplexMatrix A k 0)=_
    rw [Fin.sum_univ_two]
    simp only [cubeAverageMatrix_entries,integralComplexMatrix_apply,Matrix.cons_val_one,
      Matrix.cons_val_zero,Matrix.cons_val_fin_one,Matrix.of_apply,zero_mul,zero_add]
    rw [mul_assoc,←hy,←he]
    field_simp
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
    linear_combination (cubeDilationRoot p)⁻¹*eisEmbedding p^d.exponent.val*hdet
  have h10:cubeCuspTriangular d hp 1 0=0:=by
    rw [hT]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,integralComplexMatrix_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.of_apply,hB0,hB1]
    ring
  refine ⟨h00,h10,?_⟩
  have hd:cubeCuspTriangular d hp 0 0*cubeCuspTriangular d hp 1 1=1:=by
    simpa only [Matrix.det_fin_two,h10,mul_zero,sub_zero] using cubeCuspTriangular d hp |>.property
  rw [h00] at hd
  apply mul_left_cancel₀ <| mul_ne_zero (inv_ne_zero hz) <| pow_ne_zero _ <| eisEmbedding_ne_zero hp
  rw [hd]
  have hpow:eisEmbedding p^d.exponent.val*eisEmbedding p^(3-d.exponent.val)=eisEmbedding p^3:=by
    rw [←pow_add,Nat.add_sub_of_le (by omega:d.exponent.val≤3)]
  grind

end
open CubicJacobiGlobal CubicKubota

lemma cubeCuspTriangular_integral_scale {A:SL(2,Eis)} {p q:Eis}
    (d:CubeCuspData A p q) (hp:p≠0) :
    cubeCuspTriangular d hp 0 0/cubeCuspTriangular d hp 1 1*eisEmbedding (p^3)=
      eisEmbedding (p^(2*d.exponent.val)) := by
  obtain ⟨h00,_,h11⟩:=cubeCuspTriangular_entries d hp
  rw [h00,h11,map_pow,map_pow]
  have he :=eisEmbedding_ne_zero hp
  have hz:=cubeDilationRoot_ne_zero p hp
  rw [show eisEmbedding p^3=eisEmbedding p^d.exponent.val*eisEmbedding p^(3-d.exponent.val) by
    rw [←pow_add,Nat.add_sub_of_le (by omega:d.exponent.val≤3)]]
  field_simp <;> ring

private lemma cube_scale_norm_real (r:ℝ) (hr:0<r) (j:Fin 4) :
    (r^3)⁻¹*(r^(3-j.val))^2=r^(3-2*(j.val:ℝ)) := by
  fin_cases j <;> norm_num [Real.rpow_neg_natCast,Real.rpow_neg_one]
  all_goals field_simp

variable {A:SL(2,Eis)} {p q:Eis} (d:CubeCuspData A p q) (hp:p≠0)

lemma cubeCuspTriangular_norm_sq :
    ‖cubeCuspTriangular d hp 1 1‖^2 =
      ‖eisEmbedding p‖^(3-2*(d.exponent.val:ℝ)) := by
  obtain ⟨_,_,h11⟩:=cubeCuspTriangular_entries d hp
  rw [h11,norm_mul,norm_inv,norm_pow,mul_pow,inv_pow]
  rw [show ‖cubeDilationRoot p‖^2=‖eisEmbedding p‖^3 by
    rw [←norm_pow,cubeDilationRoot_sq,norm_pow]]
  exact cube_scale_norm_real _ (norm_pos_iff.mpr <| eisEmbedding_ne_zero hp) d.exponent

lemma cubeCuspTriangular_height (v:ℝ) (hv:0<v) :
    ((v/‖cubeCuspTriangular d hp 1 1‖^2:ℝ):ℂ)^(2/3:ℂ)=
      (v:ℂ)^(2/3:ℂ)*cubeCuspHeightWeight p d.exponent := by
  have hr :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hp
  rw [cubeCuspTriangular_norm_sq]
  have hnon:0<‖eisEmbedding p‖^(3-2*(d.exponent.val:ℝ)):=Real.rpow_pos_of_pos hr _
  rw [←show ((2/3:ℝ):ℂ)=(2/3:ℂ) by norm_num,←Complex.ofReal_cpow <| le_of_lt <| div_pos hv hnon,
    ←Complex.ofReal_cpow hv.le]
  unfold cubeCuspHeightWeight
  rw [←eisEmbedding_norm_sq_eq_absNorm_span, ←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Real.div_rpow hv.le hnon.le,←Real.rpow_mul hr.le]
  have hp2:(‖eisEmbedding p‖^2)^((2*(d.exponent.val:ℝ)-3)/3)=
      ‖eisEmbedding p‖^((2*(d.exponent.val:ℝ)-3)/3*2):=by
    rw [←Real.rpow_natCast_mul hr.le 2]
    congr 1
    ring
  rw [hp2,div_eq_mul_inv,←Real.rpow_neg hr.le]
  congr 1
  ring_nf

end CubicEisenstein

namespace CubicKubota
open CubicEisenstein CubicJacobiGlobal

lemma levelTwo_primary_shift_cases (A:levelTwo) :
    ∃t:Fin 2, lambda^2∣(A:SL(2,Eis)) 0 0+(t.val:Eis)*(A:SL(2,Eis)) 1 0-1 ∨
      lambda^2∣(-((A:SL(2,Eis)) 0 0+(t.val:Eis)*(A:SL(2,Eis)) 1 0))-1 := by
  rcases integer_congruence_primary_cases ((A:SL(2,Eis)) 0 0)
    (levelTwoRight A 0 0) <| levelTwo_entry_integer A 0 0 with ha|ha|ha
  · rcases integer_congruence_primary_cases ((A:SL(2,Eis)) 1 0)
      (levelTwoRight A 1 0) <| levelTwo_entry_integer A 1 0 with hc|hc|hc
    · have h1:(3:Eis)∣1:=by
        have hd:(A:SL(2,Eis)) 0 0*(A:SL(2,Eis)) 1 1-
          (A:SL(2,Eis)) 0 1*(A:SL(2,Eis)) 1 0=1:=by
            simpa only [Matrix.det_fin_two] using (A:SL(2,Eis)).property
        rw [←hd]
        exact dvd_sub (dvd_mul_of_dvd_left ha _) <| dvd_mul_of_dvd_right hc _
      exact residue_lambda_prime.not_isUnit (isUnit_of_dvd_one <| dvd_pow_self lambda (by decide:2≠0) |>.trans
        <| lambda_sq_dvd_three.trans h1) |>.elim
    · refine ⟨1,Or.inl ?_⟩
      convert dvd_add (lambda_sq_dvd_three.trans ha) hc using 1 ; norm_num ; ring
    · refine ⟨1,Or.inr ?_⟩
      convert dvd_add (dvd_neg.mpr <| lambda_sq_dvd_three.trans ha) hc using 1 ; norm_num ; ring
  · exact ⟨0,Or.inl <| by simpa using ha⟩
  · exact ⟨0,Or.inr <| by simpa using ha⟩

end CubicKubota

namespace CubicEisenstein
open CubicJacobiGlobal CubicKubota

lemma rationalComplex_S_sq_action (w:HyperbolicSpace) :
    rationalComplex (ModularGroup.S^2) • w=w := by
  have he:rationalComplex (ModularGroup.S^2)=complexDiagonal (-1) (by norm_num):=by
    have hS : ((ModularGroup.S ^ 2 : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![-1, 0; 0, -1] := by decide
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change eisEmbedding (Int.castRingHom Eis <| (ModularGroup.S ^ 2 : SL(2,ℤ)) i j) = _
    rw [congrFun (congrFun hS i) j]
    fin_cases i <;> fin_cases j <;> simp [complexDiagonal]
  obtain ⟨z,v,hv,rfl⟩:=upperPoint_surjective w
  rw [he,complexDiagonal_action]
  apply upperPoint_congr <;> norm_num

lemma rationalComplex_T_eq : rationalComplex ModularGroup.T=complexTranslation 1 := by
  rw [← rationalUnipotent_one]
  apply Subtype.ext
  rw [rationalComplex_unipotent_coe]
  norm_num [complexTranslation]

theorem exists_primary_cusp_shift (A:levelTwo) :
    ∃B:levelTwo, lambda^2∣((B:SL(2,Eis)) 0 0)-1 ∧
      ∃t:Fin 2,∀w:HyperbolicSpace,
        integralComplexMatrix (B:SL(2,Eis)) • w=
          complexTranslation (t.val:ℂ) • (integralComplexMatrix (A:SL(2,Eis)) • w) := by
  obtain ⟨t,ht⟩:=levelTwo_primary_shift_cases A
  let T:levelTwo:=⟨rationalEmbedding <| ModularGroup.T^t.val,rational_mem_levelTwo _⟩
  let S:levelTwo:=⟨rationalEmbedding <| ModularGroup.S^2,rational_mem_levelTwo _⟩
  have hT:((T*A:levelTwo):SL(2,Eis)) 0 0=
      (A:SL(2,Eis)) 0 0+(t.val:Eis)*(A:SL(2,Eis)) 1 0:=by
    have hmatrix : ((ModularGroup.T ^ t.val : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, (t.val : ℤ); 0, 1] := by
      fin_cases t <;> decide
    change ((((ModularGroup.T ^ t.val : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
      <| Int.castRingHom Eis) * ((A : SL(2, Eis)) : Matrix (Fin 2) (Fin 2) Eis)) 0 0 = _
    rw [hmatrix]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hST:((S*(T*A):levelTwo):SL(2,Eis)) 0 0=
      -((A:SL(2,Eis)) 0 0+(t.val:Eis)*(A:SL(2,Eis)) 1 0):=by
    have hneg (M:SL(2,Eis)) : (rationalEmbedding (ModularGroup.S^2)*M) 0 0= -M 0 0:=by
      have hmatrix : ((ModularGroup.S ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          !![-1, 0; 0, -1] := by decide
      change ((((ModularGroup.S ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
        <| Int.castRingHom Eis) * (M : Matrix (Fin 2) (Fin 2) Eis)) 0 0 = _
      rw [hmatrix]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact (hneg ((T*A:levelTwo):SL(2,Eis))).trans <| congrArg (fun x => -x) hT
  have hzero:complexTranslation 0=1:=by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [complexTranslation]
  have hact (w:HyperbolicSpace):integralComplexMatrix ((T*A:levelTwo):SL(2,Eis)) • w=
      complexTranslation (t.val:ℂ) • (integralComplexMatrix (A:SL(2,Eis)) • w):=by
    change integralComplexMatrix (rationalEmbedding (ModularGroup.T^t.val)*(A:SL(2,Eis))) • w=_
    rw [map_mul,mul_smul]
    change rationalComplex (ModularGroup.T^t.val) • (integralComplexMatrix (A:SL(2,Eis)) • w)=_
    fin_cases t
    · simp [*]
    · simp only [pow_one,rationalComplex_T_eq,Nat.cast_one]
  rcases ht with ht|ht
  · exact ⟨T*A,by rwa [hT],t,hact⟩
  · refine ⟨S*(T*A),by rwa [hST],t,?_⟩
    intro w
    change integralComplexMatrix (rationalEmbedding (ModularGroup.S^2)*((T*A:levelTwo):SL(2,Eis))) • w=_
    rw [map_mul,mul_smul]
    change rationalComplex (ModularGroup.S^2) • (integralComplexMatrix ((T*A:levelTwo):SL(2,Eis)) • w)=_
    rw [rationalComplex_S_sq_action,hact]

end CubicEisenstein

namespace CubicKubota
open CubicEisenstein CubicJacobiGlobal

lemma matrix_mul_upper_first_column (A T:SL(2,Eis)) (hT:T 1 0=0) (i:Fin 2) :
    (A*T) i 0=A i 0*T 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,hT,mul_zero,add_zero]

namespace CubeCuspData
variable {A:SL(2,Eis)} {p q:Eis}

variable (d:CubeCuspData A p q) (T:SL(2,Eis)) (hT:T 1 0=0)

def right_upper :
    CubeCuspData (A*T) p q where
  exponent:=d.exponent
  matrix:=d.matrix*T
  first:=by
    simp only [matrix_mul_upper_first_column _ T hT]
    linear_combination d.first*T 0 0
  second:=by
    simp only [matrix_mul_upper_first_column _ T hT]
    linear_combination d.second*T 0 0
  congruent:=by
    have he:d.matrix*T*(A*T)⁻¹=d.matrix*A⁻¹:=by group
    rw [he]
    exact d.congruent

lemma right_upper_exponent :
    (d.right_upper T hT).exponent=d.exponent := rfl

lemma right_upper_character :
    complexCharacter ⟨(d.right_upper T hT).matrix*(A*T)⁻¹,d.right_upper T hT |>.congruent⟩=
      complexCharacter ⟨d.matrix*A⁻¹,d.congruent⟩ := by
  apply congrArg complexCharacter
  apply Subtype.ext
  change d.matrix*T*(A*T)⁻¹=d.matrix*A⁻¹
  group

end CubeCuspData

end CubicKubota

end

namespace CubicEisenstein

section
open scoped MatrixGroups
open CubicJacobiGlobal CubicKubota

variable (p:Eis) (hp:p≠0) (F:HyperbolicSpace→ℂ) (hF:Continuous F)
include hF

lemma cubeAverage_continuous :
    Continuous <| cubeAverage p hp F := by
  let :=finite_quotient_span <| pow_ne_zero 3 hp
  let:Fintype <| Eis⧸⟮p^3⟯:=Fintype.ofFinite _
  unfold cubeAverage
  simp only [tsum_fintype]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro r hr
  fun_prop

lemma cubeAverage_cusp_integral (M:SL(2,Eis)) (b:Eis) (v:ℝ) (hv:0<v) :
    (∫z in periodDomain,cubeAverage p hp F
      (integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z)) v hv))=
    (Ideal.absNorm ⟮p⟯:ℂ)⁻¹^3 *
      ∑' r:Eis⧸⟮p^3⟯, ∫z in periodDomain,
        F (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
          (integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z)) v hv)) := by
  let :=finite_quotient_span <| pow_ne_zero 3 hp
  let:Fintype <| Eis⧸⟮p^3⟯:=Fintype.ofFinite _
  let c:ℂ→UpperCoordinates:=fun z=>⟨(3*(eisEmbedding b*z),v),hv⟩
  have hc:Continuous c:=by
    apply Continuous.subtype_mk
    exact continuous_const.mul (continuous_const.mul continuous_id) |>.prodMk continuous_const
  have hi (r:Eis⧸⟮p^3⟯):IntegrableOn (fun z=>
        F <| cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r) •
          (integralComplexMatrix M • upperPoint (3*(eisEmbedding b*z)) v hv)) periodDomain:=by
    apply periodDomain_integrable_of_continuous
    simpa only [Function.comp_def,c,mul_smul] using hF.comp <| continuous_translatedUpperCoordinates
      (cubeAverageMatrix p hp (GaussianShiftedPartition.representative (p^3) r)*integralComplexMatrix M) |>.comp hc
  unfold cubeAverage
  simp only [tsum_fintype]
  rw [integral_const_mul]
  congr 1
  exact integral_finsetSum _ fun r _=>hi r

end
open scoped MatrixGroups InnerProductSpace

theorem kernelSourceProjection_variationalResolvent (F : KernelQuotientL2) :
    kernelVariationalResolvent (kernelSourceProjection F)=
      kernelSourceProjection (kernelVariationalResolvent F) := by
  rw [kernelSourceProjection_apply,kernelSourceProjection_apply,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact kernelSource_variationalResolvent _ F

theorem kernelSourceProjection_operatorGraph (F G : KernelQuotientL2)
    (hFG : (F,G)∈kernelEnergyLaplacian.graph) :
    (kernelSourceProjection F,kernelSourceProjection G)∈kernelEnergyLaplacian.graph := by
  rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph] at hFG ⊢
  rw [←map_add,kernelSourceProjection_variationalResolvent,hFG]

theorem kernelSourceProjection_eigenvector (F : KernelQuotientL2)
    (eigenvalue : ℂ) (hF : (F,eigenvalue • F)∈kernelEnergyLaplacian.graph) :
    (kernelSourceProjection F,eigenvalue • kernelSourceProjection F)∈kernelEnergyLaplacian.graph := by
  simpa only [map_smul] using kernelSourceProjection_operatorGraph F (eigenvalue • F) hF

theorem kernelSourceProjection_cubicEisensteinResidue_eigenvector :
    (kernelSourceProjection cubicEisensteinResidue,
      (8/9:ℂ) • kernelSourceProjection cubicEisensteinResidue)∈kernelEnergyLaplacian.graph :=
  kernelSourceProjection_eigenvector _ _ cubicEisensteinResidue_eigenvector

end CubicEisenstein
open scoped MatrixGroups

namespace CubicEisenstein
open CubicKubota EisensteinCuspModThree

section
variable (M : SL(2,ActualEisensteinCubic.O))

def sourceCuspLeadingCoefficient : ℂ :=
  sourceCuspConstant M / ((9*Real.sqrt 3/2:ℝ):ℂ)

def sourceCuspRemainder (z : ℂ) (v : ℝ) (hv : 0<v) : ℂ :=
  cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)-
    sourceCuspLeadingCoefficient M*(v:ℂ)^(2/3:ℂ)

variable (G : levelTwo) (j : Fin 3) (T : SL(2,ActualEisensteinCubic.O)) (hT : T 1 0=0)
  (hM : M=(G:SL(2,ActualEisensteinCubic.O))*cuspRepresentative j*T)
include hT hM

lemma sourceCuspLeadingCoefficient_decomposition :
    sourceCuspLeadingCoefficient M=
      levelTwoComplexCharacter G*sourceCuspLeadingCoefficient (cuspRepresentative j) := by
  unfold sourceCuspLeadingCoefficient
  rw [hM,sourceCuspConstant_upper_right _ T hT,sourceCuspConstant_left]
  ring

lemma sourceCuspRemainder_decomposition (z : ℂ) (v : ℝ) (hv : 0<v) :
    sourceCuspRemainder M z v hv=
      levelTwoComplexCharacter G*sourceCuspRemainder (cuspRepresentative j)
        (eisEmbedding (T 0 0)^2*z+eisEmbedding (T 0 0*T 0 1)) v hv := by
  have hF : cubicSourceResidualFunction (integralComplexMatrix M • upperPoint z v hv)=
      levelTwoComplexCharacter G*cubicSourceResidualFunction
        (integralComplexMatrix (cuspRepresentative j) •
          upperPoint (eisEmbedding (T 0 0)^2*z+eisEmbedding (T 0 0*T 0 1)) v hv) := by
    rw [hM,map_mul,map_mul,mul_smul,mul_smul,cubicSourceResidualFunction_automorphy,
      integral_upper_triangular_action T hT]
  unfold sourceCuspRemainder
  rw [hF,sourceCuspLeadingCoefficient_decomposition M G j T hT hM]
  ring

end

theorem sourceCuspRemainder_bound_all (K a : ℝ)
    (hK : ∀j : Fin 3,∀z : ℂ,∀v : ℝ,∀hv : 0<v,a≤v→
      ‖sourceCuspRemainder (cuspRepresentative j) z v hv‖≤K/v^3)
    (M : SL(2,ActualEisensteinCubic.O)) (z : ℂ) (v : ℝ) (hv : 0<v) (hav : a≤v) :
    ‖sourceCuspRemainder M z v hv‖≤K/v^3 := by
  obtain ⟨G,j,T,hT,_,_,hM⟩ := three_cusp_decomposition M
  rw [sourceCuspRemainder_decomposition M G j T hT hM z v hv,norm_mul,
    norm_levelTwoComplexCharacter,one_mul]
  exact hK j _ v hv hav

lemma sourceCuspConstant_one : sourceCuspConstant (1:SL(2,ActualEisensteinCubic.O))=sourcePrincipalCuspConstant := by
  simpa only [sourceCuspConstant,cuspRepresentative,cuspParameter,lowerCuspMatrix_zero,
    ite_true,Complex.ofReal_one,Complex.one_cpow,mul_one] using (sourceCuspRepresentative_average (0:Fin 3) 1 <| by norm_num)

lemma sourceCuspLeadingCoefficient_one :
    sourceCuspLeadingCoefficient (1:SL(2,ActualEisensteinCubic.O))=3*(Real.pi:ℂ)*constantArithmeticResidue := by
  rw [sourceCuspLeadingCoefficient,sourceCuspConstant_one,sourcePrincipalCuspConstant]
  simp

lemma sourceCuspRemainder_one (z : ℂ) (v : ℝ) (hv : 0<v) :
    sourceCuspRemainder (1:SL(2,ActualEisensteinCubic.O)) z v hv=
      sourceBesselCoefficients.fullFunction 0 (upperPoint z v hv) := by
  rw [sourceCuspRemainder,sourceCuspLeadingCoefficient_one,map_one,one_smul,
    cubicSourceResidualFunction_eq_bessel]
  simp only [sourceBesselFunction,SubexponentialBesselCoefficients.fullFunction,
    hyperbolicHeight_upperPoint,zero_mul,zero_add]
  ring

theorem sourceCuspRemainder_principal_cubic_decay (a : ℝ) (ha : 0<a) :
    ∃K : ℝ,0≤K ∧ ∀z : ℂ,∀v : ℝ,∀hv : 0<v,a≤v→
      ‖sourceCuspRemainder (1:SL(2,ActualEisensteinCubic.O)) z v hv‖≤K/v^3 := by
  obtain ⟨K,hK,hbound⟩ := sourceBesselCoefficients.fullFunction_zero_cubic_decay a ha
  refine ⟨K,hK,?_⟩
  intro z v hv hav
  rw [sourceCuspRemainder_one]
  exact hbound v hv z hav

end CubicEisenstein
open scoped Pointwise ENNReal InnerProductSpace

namespace CubicEisenstein

lemma integralCoverDomain_projection_measurePreserving {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] :
    MeasurePreserving (integralOrbitProjection H)
      (hyperbolicVolume.restrict <| integralCoverDomain H K) <| integralQuotientVolume H :=
  ⟨measurable_integralOrbitProjection H,integralQuotientVolume_independent H (hHK.trans hK) _
    <| integralCoverDomain_isFundamentalDomain hHK hK⟩

section
variable (H K : Subgroup (SL(2,ActualEisensteinCubic.O))) (q : IntegralCoverCosets H K)

lemma integralCoverSheet_measurePreserving :
    MeasurePreserving (integralCoverRep H K q•·)
      (hyperbolicVolume.restrict <| integralCoverSheet H K q)
      <| hyperbolicVolume.restrict <| hyperbolicFundamentalSet K :=
  measurePreserving_smul (integralCoverRep H K q) hyperbolicVolume |>.restrict_preimage
    <| hyperbolicFundamentalSet_measurable K

lemma integralCoverFiberPoint_rep_smul (w : HyperbolicSpace) :
    integralCoverFiberPoint H K q (integralCoverRep H K q•w)=integralOrbitProjection H w := by
  rw [integralCoverFiberPoint_rep,inv_smul_smul]

end

section
variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
  (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] (f : IntegralOrbitQuotient H→ℂ)
  (hmeas : Measurable f) (hf : Integrable f <| integralQuotientVolume H)
include hHK hK hmeas hf

lemma integralCoverFiber_integrable (q : IntegralCoverCosets H K) :
    IntegrableOn (fun w=>f <| integralCoverFiberPoint H K q w)
      (hyperbolicFundamentalSet K) hyperbolicVolume := by
  have hS :=
    IntegrableOn.mono_set (integralCoverDomain_projection_measurePreserving hHK hK |>.integrable_comp_of_integrable hf) <| Set.subset_iUnion (integralCoverSheet H K) q
  apply integralCoverSheet_measurePreserving H K q |>.integrable_comp
    (hmeas.comp <| integralCoverFiberPoint_measurable H K q).aestronglyMeasurable |>.mp
  simpa only [IntegrableOn,Function.comp_def,integralCoverFiberPoint_rep_smul] using hS

theorem integralCoverTraceFunction_integrable :
    Integrable (integralCoverTraceFunction H K f) <| integralQuotientVolume K := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  apply quotient_projection_measurePreserving K |>.integrable_comp
    (integralCoverTraceFunction_measurable H K f hmeas).aestronglyMeasurable |>.mp
  change Integrable (fun w=>∑q : IntegralCoverCosets H K,f (integralCoverFiberPoint H K q w)) _
  exact integrable_finsetSum Finset.univ fun q _=>integralCoverFiber_integrable hHK hK f hmeas hf q

end

lemma integralCoverFiber_integral (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))
    (q : IntegralCoverCosets H K) (f : IntegralOrbitQuotient H→ℂ) :
    (∫w in hyperbolicFundamentalSet K,f (integralCoverFiberPoint H K q w)∂hyperbolicVolume)=
      ∫w in integralCoverSheet H K q,f (integralOrbitProjection H w)∂hyperbolicVolume := by
  simpa only [integralCoverSheet,integralCoverFiberPoint_rep_smul] using measurePreserving_smul (integralCoverRep H K q) hyperbolicVolume |>.setIntegral_preimage_emb
    (measurableEmbedding_const_smul <| integralCoverRep H K q)
    (fun w=>f <| integralCoverFiberPoint H K q w) (hyperbolicFundamentalSet K) |>.symm

theorem integralCoverTraceFunction_integral {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K]
    (f : IntegralOrbitQuotient H→ℂ) (hmeas : Measurable f)
    (hf : Integrable f <| integralQuotientVolume H) :
    (∫q,integralCoverTraceFunction H K f q∂integralQuotientVolume K)=
      ∫q,f q∂integralQuotientVolume H := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  have hS (q : IntegralCoverCosets H K) : IntegrableOn (fun w=>f <| integralOrbitProjection H w)
      (integralCoverSheet H K q) hyperbolicVolume :=
    IntegrableOn.mono_set (integralCoverDomain_projection_measurePreserving hHK hK |>.integrable_comp_of_integrable hf) <| Set.subset_iUnion (integralCoverSheet H K) q
  rw [integralQuotientVolume_integral K _
    (integralCoverTraceFunction_measurable H K f hmeas).aestronglyMeasurable]
  change (∫w in hyperbolicFundamentalSet K,
    ∑q : IntegralCoverCosets H K,f (integralCoverFiberPoint H K q w)∂hyperbolicVolume)=_
  rw [integral_finsetSum Finset.univ fun q _=>integralCoverFiber_integrable hHK hK f hmeas hf q]
  simp_rw [integralCoverFiber_integral H K]
  rw [←integral_iUnion_fintype (integralCoverSheet_measurable H K)
    (integralCoverSheet_pairwiseDisjoint H K hK) hS]
  rw [←integralCoverDomain_projection_measurePreserving hHK hK |>.map_eq]
  exact integral_map (measurable_integralOrbitProjection H).aemeasurable hmeas.aestronglyMeasurable |>.symm

end CubicEisenstein
open Filter
open scoped FourierTransform
open Complex

namespace CubicEisenstein

section

variable {H K : Subgroup (SL(2,ActualEisensteinCubic.O))} (hHK : H≤K)
include hHK

section
variable (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] (f : IntegralOrbitQuotient H→ℂ)
  (hmeas : Measurable f) (hf : MemLp f 2 <| integralQuotientVolume H)
include hK hmeas hf

lemma integralCoverFiber_memLp (q : IntegralCoverCosets H K) :
    MemLp (fun w=>f <| integralCoverFiberPoint H K q w) 2
      <| hyperbolicVolume.restrict <| hyperbolicFundamentalSet K := by
  have hS := MemLp.mono_measure
    (Measure.restrict_mono_set hyperbolicVolume <| Set.subset_iUnion (integralCoverSheet H K) q) <| hf.comp_measurePreserving <| integralCoverDomain_projection_measurePreserving hHK hK
  have hm := integralCoverSheet_measurePreserving H K q
  have hi := memLp_map_measure_iff (p:=2)
    (hmeas.comp <| integralCoverFiberPoint_measurable H K q).aestronglyMeasurable hm.aemeasurable
  rw [hm.map_eq] at hi
  apply hi.mpr
  simpa only [Function.comp_def,integralCoverFiberPoint_rep_smul] using hS

theorem integralCoverTraceFunction_memLp :
    MemLp (integralCoverTraceFunction H K f) 2 <| integralQuotientVolume K := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  have hm := quotient_projection_measurePreserving K
  have hi := memLp_map_measure_iff (p:=2)
    (integralCoverTraceFunction_measurable H K f hmeas).aestronglyMeasurable hm.aemeasurable
  rw [hm.map_eq] at hi
  apply hi.mpr
  change MemLp (fun w=>∑q : IntegralCoverCosets H K,f (integralCoverFiberPoint H K q w)) 2 _
  exact memLp_finsetSum Finset.univ fun q _=>integralCoverFiber_memLp hHK hK f hmeas hf q

end

lemma integralCoverMap_fiberPoint
    (q : IntegralCoverCosets H K) (w : HyperbolicSpace) :
    integralCoverMap hHK (integralCoverFiberPoint H K q w)=integralOrbitProjection K w := by
  rw [integralCoverFiberPoint_rep,integralCoverMap_projection,integralSubgroup_smul,
    integralOrbitProjection_eq]

lemma integralCoverTraceFunction_pairing [H.IsFiniteRelIndex K] (F : IntegralOrbitQuotient K→ℂ)
    (f : IntegralOrbitQuotient H→ℂ) (q : IntegralOrbitQuotient K) :
    integralCoverTraceFunction H K (fun r=>inner ℂ (F <| integralCoverMap hHK r) <| f r) q=
      inner ℂ (F q) (integralCoverTraceFunction H K f q) := by
  let : Fintype <| IntegralCoverCosets H K := Fintype.ofFinite _
  induction q using Quotient.inductionOn with
  | _ w =>
    change (∑r : IntegralCoverCosets H K,inner ℂ
      (F <| integralCoverMap hHK <| integralCoverFiberPoint H K r w)
      (f <| integralCoverFiberPoint H K r w))=
      inner ℂ (F <| integralOrbitProjection K w) (∑r : IntegralCoverCosets H K,f (integralCoverFiberPoint H K r w))
    simp only [integralCoverMap_fiberPoint,inner_sum]

variable (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] (G : IntegralQuotientL2 H)
  (f : IntegralOrbitQuotient H→ℂ) (hmeas : Measurable f)
include hmeas

theorem integralCoverTrace_toLp_ae (hf : MemLp f 2 <| integralQuotientVolume H) :
    integralCoverTrace hHK hK (hf.toLp f)=ᵐ[integralQuotientVolume K]
      integralCoverTraceFunction H K f := by
  let htr := integralCoverTraceFunction_memLp hHK hK f hmeas hf
  let Tf := htr.toLp <| integralCoverTraceFunction H K f
  have he : Tf=integralCoverTrace hHK hK (hf.toLp f) := by
    apply ext_inner_left ℂ
    intro F
    let pair : IntegralOrbitQuotient H→ℂ := fun r=>inner ℂ (F <| integralCoverMap hHK r) <| f r
    have hpm : Measurable pair := by
      have hFm : Measurable fun r=>F <| integralCoverMap hHK r :=
        Lp.stronglyMeasurable F |>.measurable.comp <| integralCoverMap_measurable hHK
      have hm := hmeas.mul <| continuous_star.measurable.comp hFm
      change Measurable fun r=>f r*star (F <| integralCoverMap hHK r) at hm
      simpa only [pair,RCLike.inner_apply,starRingEnd_apply] using hm
    have hae : (fun r=>inner ℂ (integralCoverPullback hHK hK F r) <| hf.toLp f r)
        =ᵐ[integralQuotientVolume H]pair := by
      filter_upwards [integralCoverPullback_ae hHK hK F,hf.coeFn_toLp] with r hr hfR
      dsimp [pair]
      rw [hr,hfR]
    calc
      _ = ∫q,inner ℂ (F q) (integralCoverTraceFunction H K f q)∂integralQuotientVolume K := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [htr.coeFn_toLp] with q hq
        rw [hq]
      _ = ∫r,pair r∂integralQuotientVolume H :=
        Eq.trans (by
        apply integral_congr_ae
        exact Eventually.of_forall fun q=>integralCoverTraceFunction_pairing hHK F f q |>.symm) <| integralCoverTraceFunction_integral hHK hK pair hpm <| L2.integrable_inner (integralCoverPullback hHK hK F) (hf.toLp f) |>.congr hae
      _ = inner ℂ F (integralCoverTrace hHK hK <| hf.toLp f) :=
        Eq.trans (integral_congr_ae hae).symm (integralCoverTrace_pairing hHK hK F <| hf.toLp f).symm
  rw [←he]
  exact htr.coeFn_toLp

theorem integralCoverTrace_representative
    (hrep : G=ᵐ[integralQuotientVolume H]f) :
    integralCoverTrace hHK hK G=ᵐ[integralQuotientVolume K]integralCoverTraceFunction H K f := by
  have hf := memLp_congr_ae hrep |>.mp <| Lp.memLp G
  rw [Lp.ext <| hrep.trans hf.coeFn_toLp.symm]
  apply integralCoverTrace_toLp_ae <;> assumption

end

end CubicEisenstein

namespace CubicEisenstein

section

def primaryDenominatorShift (a:PrimaryLower) (m:Eis) : PrimaryCoprimeDenominator a≃PrimaryCoprimeDenominator a where
  toFun d:=⟨⟨d.val.val+3*a.val*m,by
    convert dvd_add d.val.2 <| show (3:Eis)∣3*a.val*m from ⟨a.val*m,by ring⟩ using 1 ;ring⟩,by
      exact isCoprime_right_congr_of_dvd a.val (d.val.val+3*a.val*m) d.val.val ⟨3*m,by ring⟩ |>.mpr d.2⟩
  invFun d:=⟨⟨d.val.val-3*a.val*m,by
    convert dvd_sub d.val.2 <| show (3:Eis)∣3*a.val*m from ⟨a.val*m,by ring⟩ using 1 ;ring⟩,by
      exact isCoprime_right_congr_of_dvd a.val (d.val.val-3*a.val*m) d.val.val ⟨-(3*m),by ring⟩ |>.mpr d.2⟩
  left_inv d:=by apply Subtype.ext;apply Subtype.ext;dsimp;ring
  right_inv d:=by apply Subtype.ext;apply Subtype.ext;dsimp;ring

def unitLowerDataShift (m:Eis) : UnitLowerData≃UnitLowerData :=
  Equiv.sigmaCongrRight fun a=>primaryDenominatorShift a m

lemma affineCusp_term_weighted_period (h q r:Eis) (j n:ℕ) (a d:PrimaryLower) (m:Eis)
    (hq:q≠0) (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hbase:(3:Eis)∣h+ramifiedAffineParameter j n*q) (z:ℂ) (v:ℝ) (s:ℂ) :
    affineLowerTerm q r z v s a.val (d.val+3*a.val*(q*m))*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)=
      affineLowerTerm q r (z+3*eisEmbedding m) v s a.val d.val*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m)) := by
  have hd:(3:Eis)∣d.val-a.val:=by simpa only [sub_sub_sub_cancel_right] using dvd_sub d.2 a.2
  obtain ⟨x,hx⟩:=hd
  have hdx:d.val=a.val+3*x:=by linear_combination hx
  have hb:(3:Eis)∣h+ramifiedAffineParameter j n*q*a.val:=by
    convert dvd_add hbase <| a.2.mul_left <| ramifiedAffineParameter j n*q using 1 ;ring
  obtain ⟨ell,hell⟩:=hb
  have he:=affineCusp_general_weighted_translate h q r a.val ell x (q*m) j n
    (primaryLower_primary a) hq hr hell.symm z v s
  have hqm:Ideal.Quotient.mk ⟮q⟯ (q*m)=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr <| dvd_mul_right q m
  rw [hqm,AddChar.map_zero_eq_one,one_mul] at he
  have hshift:3*eisEmbedding (q*m)/eisEmbedding q=3*eisEmbedding m:=by
    rw [map_mul]
    field_simp [eisEmbedding_ne_zero hq]
  grind

def affineCuspBlock (q r:Eis) (z:ℂ) (v:ℝ) (s:ℂ) : ℂ :=
  ∑'p:UnitLowerData,affineLowerTerm q r z v s p.1.val p.2.val.val

lemma affineCuspBlock_weighted_periodic (h q r:Eis) (j n:ℕ)
    (hq:q≠0) (hr:r=omega^j*ramifiedTraceLambda^n ∨ r=-(omega^j*ramifiedTraceLambda^n))
    (hbase:(3:Eis)∣h+ramifiedAffineParameter j n*q) (v:ℝ) (s:ℂ) (m:Eis) (z:ℂ) :
    affineCuspBlock q r (z+3*eisEmbedding m) v s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m))=
      affineCuspBlock q r z v s*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
  rw [affineCuspBlock,affineCuspBlock,←tsum_mul_right,←tsum_mul_right]
  exact Eq.trans (by
      apply tsum_congr
      intro p
      exact affineCusp_term_weighted_period h q r j n p.1 p.2.val m hq hr hbase z v s |>.symm)
    <| unitLowerDataShift (q*m) |>.tsum_eq
      fun p =>affineLowerTerm q r z v s p.1.val p.2.val.val*ShortDraftTrace.breveE (-ninthCuspFrequency h*z)

lemma period_integral_twisted_translation (f:ℂ→ℂ) (freq:ℂ)
    (hp:∀(n:Eis)(z:ℂ),f (z+3*eisEmbedding n)*ShortDraftTrace.breveE (-freq*(z+3*eisEmbedding n))=
      f z*ShortDraftTrace.breveE (-freq*z)) (b:ℂ) :
    (∫z in periodDomain,f (z+b)*ShortDraftTrace.breveE (-freq*z))=
      ShortDraftTrace.breveE (freq*b)*∫z in periodDomain,f z*ShortDraftTrace.breveE (-freq*z) := by
  let g :=fun z=>f z*ShortDraftTrace.breveE (-freq*z)
  have he (z:ℂ):f (z+b)*ShortDraftTrace.breveE (-freq*z)=ShortDraftTrace.breveE (freq*b)*g (b+z):=by
    dsimp only [g]
    rw [mul_left_comm,←AddChar.map_add_eq_mul]
    congr 1
    · rw [add_comm]
    · ring
  simp_rw [he]
  rw [integral_const_mul,period_integral_translation g hp b]

end

section

variable (u t:Eisˣ)

lemma diagonal_unit_weighted_periodic (j:ℕ) (h:Eis)
    (hr:(↑u⁻¹:Eis)^2*(t:Eis)=omega^j ∨ (↑u⁻¹:Eis)^2*(t:Eis)=-(omega^j))
    (hbase:(3:Eis)∣h+ramifiedAffineParameter j 0*(t:Eis))
    (v:ℝ) (hv:0<v) (s:ℂ) (m:Eis) (z:ℂ) :
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix (t:Eis))*
      upperSection (z+3*eisEmbedding m) v hv) s*ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m))=
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix (t:Eis))*
      upperSection z v hv) s*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
  simpa only [diagonal_unit_eisenstein_rows,affineCuspBlock] using
    affineCuspBlock_weighted_periodic h (t:Eis) ((↑u⁻¹:Eis)^2*(t:Eis)) j 0 t.ne_zero
      (by simpa using hr) hbase v s m z

lemma diagonal_once_block_expansion (z:ℂ) (v:ℝ) (hv:0<v) (s:ℂ) (hs:2<s.re) :
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*
      upperSection z v hv) s=
    ∑l:Fin 3,affineCuspBlock (onceCuspScale t*omega^l.val)
      ((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)) z v s := by
  have ht :=
    diagonalOnceCuspIndex u t |>.summable_iff.mpr
      (summable_summand (integralComplexMatrix (unitCuspDiagonal u)*
        (integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*upperSection z v hv)) s hs) |>.congr <| diagonal_once_summand u t z v hv s
  rw [mul_assoc,diagonal_once_eisenstein_rows,ht.tsum_prod,tsum_fintype]
  rfl

lemma diagonal_once_weighted_periodic (h:Eis)
    (hfreq:(3:Eis)∣h-onceCuspScale t) (v:ℝ) (hv:0<v) (s:ℂ) (hs:2<s.re) (m:Eis) (z:ℂ) :
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*
      upperSection (z+3*eisEmbedding m) v hv) s*ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding m))=
    eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*
      upperSection z v hv) s*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
  rw [diagonal_once_block_expansion u t _ v hv s hs,diagonal_once_block_expansion u t _ v hv s hs,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  exact affineCuspBlock_weighted_periodic h (onceCuspScale t*omega^l.val)
    ((↑u⁻¹:Eis)^2*(onceCuspScale t*omega^l.val)) (onceCuspRayIndex u t l).val 1
      (mul_ne_zero (onceCusp_scale_ne_zero t) <| pow_ne_zero _ (omega_primitive.isUnit <| by decide).ne_zero)
      (by simpa using onceCuspRayIndex_spec u t l)
      (onceCusp_period_congruence t l h _ hfreq) v s m z

lemma diagonal_unit_fourier_shift (j:ℕ) (h:Eis)
    (hr:(↑u⁻¹:Eis)^2*(t:Eis)=omega^j ∨ (↑u⁻¹:Eis)^2*(t:Eis)=-(omega^j))
    (hbase:(3:Eis)∣h+ramifiedAffineParameter j 0*(t:Eis))
    (v:ℝ) (hv:0<v) (s b:ℂ) :
    (∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection (z+b) v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      ShortDraftTrace.breveE (ninthCuspFrequency h*b)*
        ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
          integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection z v hv) s*
            ShortDraftTrace.breveE (-ninthCuspFrequency h*z) :=
  period_integral_twisted_translation
    (fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection z v hv) s)
    (ninthCuspFrequency h) (diagonal_unit_weighted_periodic u t j h hr hbase v hv s) b

lemma diagonal_once_fourier_shift (h:Eis)
    (hfreq:(3:Eis)∣h-onceCuspScale t) (v:ℝ) (hv:0<v) (s b:ℂ) (hs:2<s.re) :
    (∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*upperSection (z+b) v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      ShortDraftTrace.breveE (ninthCuspFrequency h*b)*
        ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
          integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*upperSection z v hv) s*
            ShortDraftTrace.breveE (-ninthCuspFrequency h*z) :=
  period_integral_twisted_translation
    (fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal u)*integralComplexMatrix (lowerCuspMatrix <| onceCuspScale t)*upperSection z v hv) s)
    (ninthCuspFrequency h) (diagonal_once_weighted_periodic u t h hfreq v hv s hs) b

end

section

section
variable (b:Bool)

def ramifiedCuspRoot : Eisˣ := if b then ramifiedOmegaUnit^2 else ramifiedOmegaUnit
def ramifiedCuspScaleUnit : Eisˣ := if b then ramifiedOmegaUnit^2 else -ramifiedOmegaUnit
def ramifiedCuspDirectIndex : ℕ := if b then 2 else 1
def ramifiedCuspOppositeIndex : ℕ := if b then 1 else 2

end

lemma ramified_omega_four : omega^4=omega := by
  rw [show (4:ℕ)=3+1 from rfl,pow_add,omega_primitive.pow_eq_one,pow_one,one_mul]

variable (b:Bool)

lemma ramifiedCuspRoot_val : (ramifiedCuspRoot b:Eis)=omega^ramifiedCuspDirectIndex b := by
  cases b <;>simp [ramifiedCuspRoot,ramifiedCuspDirectIndex,ramifiedOmegaUnit_val]

lemma ramifiedCuspRoot_cube : (ramifiedCuspRoot b:Eis)^3=1 := by
  rw [ramifiedCuspRoot_val,←pow_mul,Nat.mul_comm,pow_mul,omega_primitive.pow_eq_one,one_pow]

lemma ramifiedCuspRoot_primitive :
    (ramifiedCuspRoot b:Eis)^2+(ramifiedCuspRoot b:Eis)+1=0 := by
  cases b
  · exact ramified_omega_relation
  · simp only [ramifiedCuspRoot,ite_true,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,←pow_mul]
    rw [show 2*2=4 from rfl,ramified_omega_four]
    linear_combination ramified_omega_relation

lemma ramifiedCuspScaleUnit_spec :
    -(ramifiedCuspRoot b:Eis)*(1+2*(ramifiedCuspRoot b:Eis))=onceCuspScale (ramifiedCuspScaleUnit b) := by
  cases b
  · rfl
  · simp only [ramifiedCuspRoot,ramifiedCuspScaleUnit,ite_true,onceCuspScale,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,
      ramifiedTraceLambda]
    linear_combination -(2*omega^2)*ramified_omega_relation

lemma ramifiedCusp_neg_inv_square :
    (↑(-(ramifiedCuspRoot b))⁻¹:Eis)^2=(ramifiedCuspRoot b:Eis) := by
  have hi:(↑(-(ramifiedCuspRoot b))⁻¹:Eis)=-(ramifiedCuspRoot b:Eis)^2:=by
    apply (-(ramifiedCuspRoot b)).inv_eq_of_mul_eq_one_right
    change -(ramifiedCuspRoot b:Eis)*(-(ramifiedCuspRoot b:Eis)^2)=1
    convert ramifiedCuspRoot_cube b using 1 ;ring
  rw [hi]
  linear_combination (ramifiedCuspRoot b:Eis)*ramifiedCuspRoot_cube b

lemma ramifiedCusp_opposite_character :
    (↑(-(ramifiedCuspRoot b))⁻¹:Eis)^2*(-(ramifiedCuspRoot b:Eis))=
      -(omega^ramifiedCuspOppositeIndex b) := by
  rw [ramifiedCusp_neg_inv_square,ramifiedCuspRoot_val]
  cases b
  · simp [ramifiedCuspDirectIndex,ramifiedCuspOppositeIndex,pow_two]
  · simp only [ramifiedCuspDirectIndex,ramifiedCuspOppositeIndex,ite_true,pow_one]
    rw [mul_neg,←pow_add,show 2+2=4 from rfl,ramified_omega_four]

lemma ramifiedCusp_direct_period_constant :
    (3:Eis)∣onceCuspScale (ramifiedCuspScaleUnit b)+
      ramifiedAffineParameter (ramifiedCuspDirectIndex b) 0*(ramifiedCuspRoot b:Eis) := by
  cases b
  · refine ⟨0,?_⟩
    simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspDirectIndex,
      ramifiedAffineParameter,ramifiedOmegaUnit_val]
    ring
  · refine ⟨ramifiedTraceLambda*omega^2,?_⟩
    simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspDirectIndex,
      ramifiedAffineParameter,ramifiedOmegaUnit_val]
    ring

lemma ramifiedCusp_opposite_period_constant :
    (3:Eis)∣onceCuspScale (ramifiedCuspScaleUnit b)+
      ramifiedAffineParameter (ramifiedCuspOppositeIndex b) 0*(-(ramifiedCuspRoot b:Eis)) := by
  cases b
  · refine ⟨-(omega*ramifiedTraceLambda),?_⟩
    simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspOppositeIndex,
      ramifiedAffineParameter,ramifiedOmegaUnit_val]
    ring
  · refine ⟨0,?_⟩
    simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspOppositeIndex,
      ramifiedAffineParameter,ramifiedOmegaUnit_val]
    ring

lemma ramifiedCusp_unit_period_constant :
    (3:Eis)∣onceCuspScale (ramifiedCuspScaleUnit b)+
      ramifiedAffineParameter (ramifiedCuspDirectIndex b) 0 := by
  cases b
  · refine ⟨-omega^2,?_⟩
    simp [ramifiedCuspScaleUnit,ramifiedCuspDirectIndex,onceCuspScale,Units.val_neg,
      ramifiedOmegaUnit_val,ramifiedAffineParameter,Nat.cast_one,one_mul,sub_zero,
      ramifiedTraceLambda]
    linear_combination ramified_omega_relation
  · refine ⟨-omega^2,?_⟩
    simp only [ramifiedCuspScaleUnit,ramifiedCuspDirectIndex,ite_true,onceCuspScale,Units.val_pow_eq_pow_val,
      ramifiedOmegaUnit_val,ramifiedAffineParameter,Nat.cast_ofNat,Nat.cast_zero,sub_zero,
      ramifiedTraceLambda]
    linear_combination (2*omega+2)*ramified_omega_relation

end

section
variable (u t:Eisˣ)

def unitCuspGaussSeries (h:Eis) (s:ℂ) : ℂ :=
  ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (t:Eis))*
    unramifiedCubicGaussSeries s (3*((↑u⁻¹:Eis)^2*(t:Eis))^2*((↑t⁻¹:Eis)*h))

lemma unitCusp_eisenstein_fourier_base (j:ℕ) (h:Eis)
    (hr:(↑u⁻¹:Eis)^2*(t:Eis)=omega^j ∨ (↑u⁻¹:Eis)^2*(t:Eis)=-(omega^j))
    (hbase:(3:Eis)∣h+ramifiedAffineParameter j 0*(t:Eis))
    (v:ℝ) (hv:0<v) (s:ℂ) (hs:2<s.re) :
    (∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal u)*
      integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection z v hv) s*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
      (v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v)*unitCuspGaussSeries u t h s := by
  have hh:h=(t:Eis)*((↑t⁻¹:Eis)*h):=by simp [←mul_assoc]
  have hf:(3:Eis)∣(↑t⁻¹:Eis)*h+ramifiedAffineParameter j 0:=by
    have he:(↑t⁻¹:Eis)*(h+ramifiedAffineParameter j 0*(t:Eis))=
        (↑t⁻¹:Eis)*h+ramifiedAffineParameter j 0:=by
      rw [mul_add]
      congr 1
      trans (↑t⁻¹:Eis)*(t:Eis)*ramifiedAffineParameter j 0
      · ring
      · simp
    rw [←he]
    exact hbase.mul_left _
  rw [diagonal_unit_eisenstein_fourier u t j h ((↑t⁻¹:Eis)*h) hr hh hf v hv s hs,
    unitCuspGaussSeries]
  ring

end

lemma unitCuspDiagonal_one : unitCuspDiagonal (1:Eisˣ)=1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;>fin_cases j <;>simp [unitCuspDiagonal]

variable (b:Bool) (h:Eis) (hf:(3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit b))
include hf

lemma ramifiedCusp_direct_base :
    (3:Eis)∣h+ramifiedAffineParameter (ramifiedCuspDirectIndex b) 0*(ramifiedCuspRoot b:Eis) := by
  convert dvd_add hf <| ramifiedCusp_direct_period_constant b using 1 ;ring

lemma ramifiedCusp_opposite_base :
    (3:Eis)∣h+ramifiedAffineParameter (ramifiedCuspOppositeIndex b) 0*(-(ramifiedCuspRoot b:Eis)) := by
  convert dvd_add hf <| ramifiedCusp_opposite_period_constant b using 1 ;ring

lemma ramifiedCusp_unit_base :
    (3:Eis)∣h+ramifiedAffineParameter (ramifiedCuspDirectIndex b) 0 := by
  convert dvd_add hf <| ramifiedCusp_unit_period_constant b using 1 ;ring

end CubicEisenstein

namespace CubicKubota
open CubicEisenstein

variable (p : ActualEisensteinCubic.O) (hp : p≠0)
include hp

lemma cubeKernelLeftGlobal_injective :
    Function.Injective <| cubeKernelLeftGlobal p := by
  intro x y hxy
  apply cubeKernel_finite_covers p hp |>.1
  apply Subtype.ext
  apply Subtype.ext
  exact hxy

lemma cubeKernelRightGlobal_injective :
    Function.Injective <| cubeKernelRightGlobal p hp := by
  intro x y hxy
  apply cubeKernel_finite_covers p hp |>.2.1
  apply Subtype.ext
  apply Subtype.ext
  exact hxy

def cubeKernelRangeEquiv :
    (cubeKernelLeftGlobal p).range≃*(cubeKernelRightGlobal p hp).range :=
  MonoidHom.ofInjective (cubeKernelLeftGlobal_injective p hp) |>.symm.trans
    <| MonoidHom.ofInjective <| cubeKernelRightGlobal_injective p hp

end CubicKubota

end OAI
