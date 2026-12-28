module

public import OAI.NumberTheory.DirichletL.Eisenstein.SourceQuotient

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

section

open CubicJacobiGlobal CompletedGauss

open scoped MatrixGroups

open PrimaryIdealUnitReindex (GoodIdeal)

abbrev PrimaryLower:={c:Eis// 3 ∣c-1}

abbrev OppositeData:=Σc:PrimaryLower,{x:Eis//IsCoprime c.val x}

section
variable (c : PrimaryLower)

lemma primaryLower_primary:lambda^2∣c.val-1:=lambda_sq_dvd_three.trans c.2

lemma primaryLower_ne_zero:c.val≠0:=primary_ne_zero c.val (primaryLower_primary c)

end

def oppositeDataToPrimitive (p:OppositeData):PrimitiveRow:=
  ⟨![-3*p.2.val,p.1.val],by
    change IsCoprime (-3*p.2.val) p.1.val ∧ (3:Eis)∣-3*p.2.val ∧ (3:Eis)∣p.1.val-1
    refine ⟨?_,⟨-p.2.val,by ring⟩,p.1.2⟩
    simpa only [neg_mul] using
      ((primary_coprime_three p.1.val (primaryLower_primary p.1)).mul_right p.2.2).symm.neg_left⟩

lemma oppositeDataToPrimitive_bijective:Function.Bijective oppositeDataToPrimitive:=by
  constructor
  · rintro ⟨c,x,hx⟩ ⟨d,y,hy⟩ h
    have hrow:=congrArg Subtype.val h
    have hcd:c=d:=by
      apply Subtype.ext
      exact congrFun hrow 1
    subst d
    have hxy:x=y:=by
      have he:-3*x=-3*y:=congrFun hrow 0
      grind
    subst y
    rfl
  · intro r
    obtain ⟨t,ht⟩:=r.2.2.1
    let c:PrimaryLower:=⟨r.1 1,r.2.2.2⟩
    refine ⟨⟨c,-t,by
        exact ((show IsCoprime c.val (3*t) by simpa only [c,ht] using r.2.1.symm).of_isCoprime_of_dvd_right (dvd_mul_left t 3)).neg_right⟩,Subtype.ext ?_⟩
    funext i
    fin_cases i
    · change -3* -t =r.1 0
      grind
    · rfl

def oppositeDataEquiv :=
  Equiv.ofBijective oppositeDataToPrimitive oppositeDataToPrimitive_bijective

def oppositeMatrix:SL(2,ℂ):=⟨!![0,-1;1,0],by simp⟩

lemma rowOperator_opposite (v):rowOperator oppositeMatrix v=![v 1,-v 0] :=by
  rw [rowOperator_apply]
  funext i
  fin_cases i <;> simp [oppositeMatrix,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

section
variable (z : ℂ) (v : ℝ)

def oppositeEisenstein (hv:0<v) (s) :=
  eisenstein (oppositeMatrix*upperSection z v hv) s

lemma rowHeight_eq_shiftedHeightKernel (hv:0<v) (s)
    (c d:Eis) (hc:c≠0):
    (v/(‖eisEmbedding c*z+eisEmbedding d‖^2+‖eisEmbedding c‖^2*v^2):ℝ) ^s=
      (‖eisEmbedding c‖^2:ℝ) ^(-s)*
        shiftedHeightKernel v s (eisEmbedding d/eisEmbedding c) z :=by
  have hc':=eisEmbedding_ne_zero hc
  have hnorm:0<‖eisEmbedding c‖^2:=by positivity
  unfold shiftedHeightKernel hyperbolicKernel
  rw [show v/(‖eisEmbedding c*z+eisEmbedding d‖^2+‖eisEmbedding c‖^2*v^2)= (‖eisEmbedding c‖^2*v *(1+‖(z+eisEmbedding d/eisEmbedding c)/v‖^2))⁻¹ by
      rw [show eisEmbedding c*z+eisEmbedding d=eisEmbedding c*(z+eisEmbedding d/eisEmbedding c) by field_simp,norm_mul,mul_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le]
      field_simp
      ring,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg (by positivity),←Complex.cpow_neg, Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (mul_nonneg hnorm.le hv.le) (by positivity),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hnorm.le hv.le]
  ring

def oppositeTerm (s:ℂ) (c x:Eis) :=
  eisEmbedding (symbol (3*x) c)*
    (v/(‖eisEmbedding c*z+eisEmbedding (3*x)‖^2+‖eisEmbedding c‖^2*v^2):ℝ) ^s

section
variable (hv : 0<v) (s : ℂ)
include hv

lemma oppositeTerm_eq_shifted
    (c x) (hc:c≠0):
    oppositeTerm z v s c x=
      eisEmbedding (symbol (3*x) c)* (‖eisEmbedding c‖^2:ℝ) ^(-s) *
        shiftedHeightKernel v s (eisEmbedding (3*x)/eisEmbedding c) z :=by
  rw [oppositeTerm,rowHeight_eq_shiftedHeightKernel z v hv s c _ hc]
  ring

lemma opposite_summand (p):
    summand (oppositeMatrix*upperSection z v hv) s
      (primitiveRowEquiv.symm (oppositeDataEquiv p))=
      oppositeTerm z v s p.1.val p.2.val :=by
  let r:Fin 2→ℂ:=![eisEmbedding p.1.val,eisEmbedding (3*p.2.val)]
  have hr0:r≠0:=by
    intro hh
    exact eisEmbedding_ne_zero (primaryLower_ne_zero p.1) (congrFun hh 0)
  rw [summand,←rowOperator_mul,show rowOperator oppositeMatrix (embeddedRow (primitiveRowEquiv.symm (oppositeDataEquiv p)))=r by
      rw [embeddedRow, primitiveRowEquiv_symm_row, rowOperator_opposite]
      funext i
      fin_cases i <;>
        simp [oppositeDataEquiv, Equiv.ofBijective_apply, oppositeDataToPrimitive, r, map_mul],rowEnergy_upperSection,show (cosetCharacter (primitiveRowEquiv.symm (oppositeDataEquiv p)))⁻¹= eisEmbedding (symbol (3*p.2.val) p.1.val) by
      rw [inverse_cosetCharacter_eq_row_symbol,primitiveRowEquiv_symm_row]
      change eisEmbedding (symbol (-3*p.2.val) p.1.val)=_
      rw [neg_mul,symbol_neg_numerator _ _ (primaryLower_primary p.1)]]
  change _=eisEmbedding (symbol (3*p.2.val) p.1.val)*
    (v/heightDenominator z v r:ℝ)^s
  rw [show (v/heightDenominator z v r:ℝ)= ((heightDenominator z v r/v:ℝ):ℂ) ⁻¹ by simp,Complex.inv_cpow_ofReal_nonneg (div_nonneg (heightDenominator_pos z v hv r hr0).le hv.le),Complex.cpow_neg]

end

end

def primaryLowerIdealEquiv:PrimaryLower≃GoodIdeal where
  toFun c:=⟨Ideal.span {c.val},by rw [primaryGenerator_span c.val (primaryLower_ne_zero c) (primaryLower_primary c)];exact primaryLower_ne_zero c⟩
  invFun I:=⟨primaryGenerator I.val,three_dvd_primary_sub_one _ (primaryGenerator_spec I.val I.2).2⟩
  left_inv c:=Subtype.ext (primaryGenerator_span c.val (primaryLower_ne_zero c) (primaryLower_primary c))
  right_inv I:=Subtype.ext (primaryGenerator_spec I.val I.2).1

end

section

open CubicJacobiGlobal CompletedGauss

abbrev CoprimeElement (c):={x:Eis//IsCoprime c x}

section
variable (c : Eis)

def cubicResidueElementMap (p:CubicUnitResidue c×Eis):CoprimeElement c:=
  ⟨GaussianShiftedPartition.representative c p.1.val+c*p.2,by
    apply (isUnit_quotient_span_iff c _).mp
    have hc:Ideal.Quotient.mk (Ideal.span {c}) c=0:=
      by simp
    simpa only [map_add,map_mul,hc,zero_mul,add_zero,
      GaussianShiftedPartition.representative_spec] using p.1.2⟩

lemma cubicResidueElementMap_bijective (hc:c≠0):
    Function.Bijective (cubicResidueElementMap c):=by
  have hmod (r:CubicUnitResidue c) (n:Eis):
      Ideal.Quotient.mk (Ideal.span {c})
        (GaussianShiftedPartition.representative c r.val+c*n)=r.val:=by
    have hzero:Ideal.Quotient.mk (Ideal.span {c}) c=0:=
      by simp
    rw [map_add,map_mul,hzero,zero_mul,add_zero,GaussianShiftedPartition.representative_spec]
  constructor
  · rintro ⟨r,n⟩ ⟨t,m⟩ h
    have he:=congrArg Subtype.val h
    change GaussianShiftedPartition.representative c r.val+c*n=
      GaussianShiftedPartition.representative c t.val+c*m at he
    have hrt:r=t:=Subtype.ext (by
      simpa only [hmod] using congrArg (Ideal.Quotient.mk (Ideal.span {c})) he)
    subst t
    have hnm:n=m:=mul_left_cancel₀ hc (add_left_cancel he)
    subst m
    rfl
  · intro x
    let r:CubicUnitResidue c:=⟨Ideal.Quotient.mk (Ideal.span {c}) x.val,
      (isUnit_quotient_span_iff c x.val).mpr x.2⟩
    obtain ⟨n,hn⟩:=show c∣x.val-GaussianShiftedPartition.representative c r.val by
        apply Ideal.mem_span_singleton.mp
        apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
        exact (GaussianShiftedPartition.representative_spec c r.val).symm
    refine ⟨(r,n),Subtype.ext ?_⟩
    change GaussianShiftedPartition.representative c r.val+c*n=x.val
    linear_combination -hn

def cubicResidueElementEquiv (hc:c≠0) :=
  Equiv.ofBijective (cubicResidueElementMap c) (cubicResidueElementMap_bijective c hc)

end

lemma oppositeTerm_shift (z) (v) (s) (c x n):
    oppositeTerm z v s c (x+c*n)=oppositeTerm (z+3*eisEmbedding n) v s c x :=by
  rw [oppositeTerm,oppositeTerm,show symbol (3*(x+c*n)) c=symbol (3*x) c from symbol_congr ⟨3*n,by ring⟩,show eisEmbedding c*z+eisEmbedding (3*(x+c*n))= eisEmbedding c*(z+3*eisEmbedding n)+eisEmbedding (3*x) by
      simp only [map_mul,map_add,map_ofNat]
      ring]

def oppositeGaussSum (h c:Eis) :=
  ∑'r:CubicUnitResidue c,
    eisEmbedding (symbol (3*GaussianShiftedPartition.representative c r.val) c)*
      residueAdditive h c (3*GaussianShiftedPartition.representative c r.val)

theorem oppositeGaussSum_eq (h:Eis) (c:PrimaryLower):
    oppositeGaussSum h c.val=cubicUnitGaussSum (9*h) c.val:=by
  have hp:=primaryLower_primary c
  have hc:=primaryLower_ne_zero c
  have he:oppositeGaussSum h c.val=
      eisEmbedding (symbol 3 c.val)*cubicUnitGaussSum h c.val:=by
    rw [oppositeGaussSum,cubicUnitGaussSum,←tsum_mul_left]
    apply tsum_congr
    intro r
    rw [symbol_mul_numerator _ _ _ hp,map_mul]
    have hadd:residueAdditive h c.val (3*GaussianShiftedPartition.representative c.val r.val)=
        residueAdditive (3*h) c.val (GaussianShiftedPartition.representative c.val r.val):=by
      unfold residueAdditive cuspFrequency
      grind
    grind
  rw [he]
  simpa only [symbol_one_numerator c.val hp,map_one,one_mul,mul_one,mul_comm h 9] using cubicUnitGaussSum_phase_shift h 1 c.val hc hp (by
        simpa only [mul_one] using (primary_coprime_three c.val hp).symm)

variable (s : ℂ) (h : Eis)

def oppositeArithmeticSeries :=
  ∑'c:PrimaryLower, (‖eisEmbedding c.val‖^2:ℝ) ^(-s)*oppositeGaussSum h c.val

theorem oppositeArithmeticSeries_eq:
    oppositeArithmeticSeries s h=unramifiedCubicGaussSeries s (9*h):=by
  rw [oppositeArithmeticSeries,←primaryLowerIdealEquiv.symm.tsum_eq,unramifiedCubicGaussSeries]
  apply tsum_congr
  intro I
  rw [oppositeGaussSum_eq]
  change (‖eisEmbedding (primaryGenerator I.val)‖^2:ℝ)^(-s)*
    cubicUnitGaussSum (9*h) (primaryGenerator I.val)=_
  rw [eisEmbedding_norm_sq_eq_absNorm_span,(primaryGenerator_spec I.val I.2).1,
    Complex.ofReal_natCast]

end

section

open scoped MatrixGroups

variable (a : SL(2,ℂ)) (v : ℝ) (hv : 0<v)

lemma continuous_inverse_fixed_left_operator:
    Continuous (fun z =>rowOperator (a*upperSection z v hv)⁻¹) :=by
  have he (z:ℂ):rowOperator (a*upperSection z v hv)⁻¹=
      (rowOperator a⁻¹).comp (rowOperator (upperSection z v hv)⁻¹):=by
    ext u
    simp
  simp_rw [he]
  exact continuous_const.clm_comp (continuous_inverse_upper_operator v hv)

lemma exists_fixed_left_rowBound:
    ∃C,0<C ∧ ∀z∈periodDomain,rowBound (a*upperSection z v hv)≤C :=by
  let R:ℝ:=∑i:Fin 2,‖periodBasis i‖
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:ℂ) R).bddAbove_image (continuous_const.mul (continuous_const.add (continuous_inverse_fixed_left_operator a v hv).norm)).continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro z hz
  apply (hC ?_).trans (le_max_right _ _)
  exact ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain z hz,rfl⟩

variable (s : ℂ)

lemma continuous_fixed_left_summand (x):
    Continuous (fun z =>summand (a*upperSection z v hv) s x) :=by
  simp_rw [summand,←rowOperator_mul,rowEnergy_upperSection]
  apply continuous_const.mul
  apply Continuous.cpow
  · apply Complex.continuous_ofReal.comp
    unfold heightDenominator
    fun_prop
  · exact continuous_const
  · intro z
    apply Complex.ofReal_mem_slitPlane.mpr
    exact div_pos (heightDenominator_pos z v hv _
      (rowOperator_ne_zero a _ (embeddedRow_ne_zero x))) hv

lemma fixed_left_summable_majorant (hs:2<s.re):
    ∃M,Summable M ∧ (∀x,0≤M x) ∧
      ∀z∈periodDomain,∀x,‖summand (a*upperSection z v hv) s x‖≤M x :=by
  obtain ⟨C,hC,hbound⟩:=exists_fixed_left_rowBound a v hv
  refine ⟨fun x=>C^(2*s.re)*‖rowCoordinates (cosetRow x)‖^(-(2*s.re)), ((summable_integer_four_rpow (2*s.re) (by linarith)).comp_injective (rowCoordinates_injective.comp cosetRow_injective)).mul_left _,?_,?_⟩
  · intro x
    positivity
  · intro z hz x
    apply (norm_summand_bound (a*upperSection z v hv) s (by linarith) x).trans
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (rowBound_pos _).le (hbound z hz) (by linarith)) (by positivity)

theorem hasSum_integral_fixed_left_Eisenstein (freq) (hs:2<s.re):
    HasSum (fun x =>∫z in periodDomain,
      summand (a*upperSection z v hv) s x*ShortDraftTrace.breveE (-freq*z))
      (∫z in periodDomain,eisenstein (a*upperSection z v hv) s*ShortDraftTrace.breveE (-freq*z)) :=by
  let:Countable CuspCosets:=(rowCoordinates_injective.comp cosetRow_injective).countable
  let:=periodDomain_finiteMeasure
  obtain ⟨M,hM,hMnonneg,hbound⟩:=fixed_left_summable_majorant a v hv s hs
  exact hasSum_integral_of_dominated_convergence
    («μ»:=volume.restrict periodDomain)
    (fun x _=>M x)
    (fun x=>((continuous_fixed_left_summand a v hv s x).mul (by
        change Continuous (fun z=>Complex.exp (2*Real.pi*Complex.I*(-freq*z +starRingEnd ℂ (-freq*z))))
        fun_prop)).aestronglyMeasurable.restrict)
    (fun x=>(ae_restrict_mem periodDomain_measurable).mono fun z hz=>by
      simpa only [Pi.mul_apply,norm_mul,breveE_norm,mul_one] using hbound z hz x)
    (Eventually.of_forall fun _=>hM)
    (integrable_const (∑'x,M x))
    (Eventually.of_forall fun z=>(summable_summand (a*upperSection z v hv) s hs).hasSum.mul_right
      (ShortDraftTrace.breveE (-freq*z)))

end

section

open CubicJacobiGlobal CompletedGauss

section
variable (v : ℝ)

def oppositeIntegral (s freq) (c x) :=
  ∫z in periodDomain,oppositeTerm z v s c x*ShortDraftTrace.breveE (-freq*z)

section
variable (hv : 0<v) (s : ℂ)
include hv

theorem hasSum_oppositeIntegrals (freq) (hs:2<s.re):
    HasSum (fun p:OppositeData=>oppositeIntegral v s freq p.1.val p.2.val)
      (∫z in periodDomain,oppositeEisenstein z v hv s*ShortDraftTrace.breveE (-freq*z)) :=by
  apply ((oppositeDataEquiv.trans primitiveRowEquiv.symm).hasSum_iff.mpr
        (hasSum_integral_fixed_left_Eisenstein oppositeMatrix v hv s freq hs)).congr_fun
  intro p
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    dsimp only [Equiv.trans_apply]
    rw [opposite_summand]

section
variable (hs : 1<s.re)
include hs

lemma oppositeTerm_integrable
    (c x) (hc:c≠0):Integrable (fun z=>oppositeTerm z v s c x) :=by
  simp_rw [oppositeTerm_eq_shifted _ v hv s c x hc]
  exact (shiftedHeightKernel_integrable v hv s _ hs).const_mul _

lemma oppositeIntegral_sum_translate
    (h c x:Eis) (hc:c≠0):
    ∑'n:Eis,oppositeIntegral v s (cuspFrequency h) c (x+c*n) =
      ∫z:ℂ,oppositeTerm z v s c x*ShortDraftTrace.breveE (-cuspFrequency h*z):=by
  rw [integral_eq_period_integrals _ (trace_mul_integrable (fun z=>oppositeTerm z v s c x)
        (oppositeTerm_integrable v hv s hs c x hc) (cuspFrequency h))]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    dsimp only [oppositeIntegral]
    rw [oppositeTerm_shift,cuspFrequency_negative_period]

end

lemma oppositeTerm_fourier_integral (freq)
    (c x) (hc:c≠0):
    ∫z:ℂ,oppositeTerm z v s c x*ShortDraftTrace.breveE (-freq*z) =
      v ^(2-s)*sourceFourierKernel s (freq*v) *
        (‖eisEmbedding c‖^2:ℝ) ^(-s)*
        (eisEmbedding (symbol (3*x) c)*
          ShortDraftTrace.breveE (freq*eisEmbedding (3*x)/eisEmbedding c)) :=by
  simp_rw [oppositeTerm_eq_shifted _ v hv s c x hc,mul_assoc]
  rw [integral_const_mul,integral_const_mul,
    traceIntegral_shiftedHeightKernel v hv s (eisEmbedding (3*x)/eisEmbedding c) freq]
  ring_nf

lemma oppositeDenominator_integral_formula (hs:2<s.re)
    (h:Eis) (c:PrimaryLower):
    ∑'x:CoprimeElement c.val,oppositeIntegral v s (cuspFrequency h) c.val x.val =
      (v:ℂ)^(2-s)*sourceFourierKernel s (cuspFrequency h*v) *
        ((‖eisEmbedding c.val‖^2:ℝ):ℂ)^(-s)*oppositeGaussSum h c.val:=by
  have hsum:=(cubicResidueElementEquiv c.val (primaryLower_ne_zero c)).summable_iff.mpr (show Summable (fun x=>oppositeIntegral v s (cuspFrequency h) c.val x.val) from (hasSum_oppositeIntegrals v hv s _ hs).summable.sigma_factor c)
  change Summable (fun q:CubicUnitResidue c.val×Eis=>
    oppositeIntegral v s (cuspFrequency h) c.val
      (GaussianShiftedPartition.representative c.val q.1.val+c.val*q.2)) at hsum
  rw [←(cubicResidueElementEquiv c.val (primaryLower_ne_zero c)).tsum_eq]
  change ∑'q:CubicUnitResidue c.val×Eis,
    oppositeIntegral v s (cuspFrequency h) c.val
      (GaussianShiftedPartition.representative c.val q.1.val+c.val*q.2) =_
  rw [hsum.tsum_prod]
  change ∑'r:CubicUnitResidue c.val,∑'n:Eis,
    oppositeIntegral v s (cuspFrequency h) c.val
      (GaussianShiftedPartition.representative c.val r.val+c.val*n) =_
  simp_rw [oppositeIntegral_sum_translate v hv s (by linarith) h c.val _ (primaryLower_ne_zero c),
    oppositeTerm_fourier_integral v hv s _ c.val _ (primaryLower_ne_zero c)]
  exact tsum_mul_left

end

end

lemma unramifiedCubicGaussSeries_twentySeven (s) (h:Eis):
    unramifiedCubicGaussSeries s (27*h)=unramifiedCubicGaussSeries s h :=by
  apply tsum_congr
  intro I
  congr 1
  have hp:lambda^2∣primaryGenerator I.val-1:=(primaryGenerator_spec I.val I.2).2
  simpa only [show (3:Eis)^3=27 by norm_num,mul_comm h 27] using
    cubicUnitGaussSum_cube_shift h (primaryGenerator I.val) 3 I.2 hp
      (primary_coprime_three _ hp)

theorem oppositeEisenstein_fourier (v) (hv:0<v) (s) (hs:2<s.re) (h:Eis):
    ∫z in periodDomain,oppositeEisenstein z v hv s*
      ShortDraftTrace.breveE (-cuspFrequency h*z) =
      v ^(2-s)*sourceFourierKernel s (cuspFrequency h*v) *
        unramifiedCubicGaussSeries s (9*h) :=by
  have hh:=hasSum_oppositeIntegrals v hv s (cuspFrequency h) hs
  rw [←hh.tsum_eq,hh.summable.tsum_sigma]
  simp_rw [oppositeDenominator_integral_formula v hv s hs h]
  rw [←oppositeArithmeticSeries_eq s h,oppositeArithmeticSeries]
  have he (c:PrimaryLower):
      v^(2-s)*sourceFourierKernel s (cuspFrequency h*v)*
        (‖eisEmbedding c.val‖^2:ℝ)^(-s)*oppositeGaussSum h c.val=
      v^(2-s)*sourceFourierKernel s (cuspFrequency h*v) *
        ((‖eisEmbedding c.val‖^2:ℝ)^(-s)*oppositeGaussSum h c.val):=by ring
  simp_rw [he]
  exact tsum_mul_left

end

open scoped ENNReal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev PeriodTorusL2 := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

def periodIocCube : Set (Fin 2→ℝ) := {x | ∀i,x i∈Set.Ioc 0 (0+1)}

def periodCovolumeDensity  := ENNReal.ofReal (2/(9*Real.sqrt 3))

lemma periodCovolumeDensity_ne_zero : periodCovolumeDensity≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))

lemma periodIocCube_measurable : MeasurableSet periodIocCube :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

lemma periodIocCube_ae : periodCube=ᵐ[volume]periodIocCube := by
  simpa only [periodIocCube,zero_add] using periodCube_ae_Ioc

def periodSection (t)  :=
  periodVector ((UnitAddTorus.measurableEquivPiIoc (fun _ => 0) t).val)

lemma periodSection_measurableEmbedding : MeasurableEmbedding periodSection :=
  periodVector.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe periodIocCube_measurable).comp
      (UnitAddTorus.measurableEquivPiIoc (fun _ => 0)).measurableEmbedding)

lemma periodTorus_measurable : Measurable periodTorus := by
  apply Measurable.of_eval
  intro i
  exact AddCircle.measurable_mk'.comp
    ((measurable_pi_apply i).comp periodBasis.equivFunL.continuous.measurable)

lemma periodTorus_section (t) : periodTorus (periodSection t)=t := by
  rw [periodSection,periodTorus_periodVector]
  simp

lemma periodVector_Ioc_measurePreserving :
    MeasurePreserving periodVector (volume.restrict periodIocCube)
      (periodCovolumeDensity • volume.restrict periodDomain) := by
  refine ⟨periodVector.continuous.measurable,?_⟩
  rw [←Measure.restrict_congr_set periodIocCube_ae,←periodVector_preimage_domain,
    ←Measure.restrict_map periodVector.continuous.measurable periodDomain_measurable,
    periodVector_map_volume,Measure.restrict_smul]
  rfl

lemma periodSection_measurePreserving :
    MeasurePreserving periodSection volume
      (periodCovolumeDensity • volume.restrict periodDomain) :=
  periodVector_Ioc_measurePreserving.comp
    ((measurePreserving_subtype_coe periodIocCube_measurable).comp
      (UnitAddTorus.measurePreserving_equivPiIoc (fun _ => 0)))

lemma periodTorus_measurePreserving :
    MeasurePreserving periodTorus (periodCovolumeDensity • volume.restrict periodDomain) volume := by
  refine ⟨periodTorus_measurable,?_⟩
  rw [←periodSection_measurePreserving.map_eq,
    Measure.map_map periodTorus_measurable periodSection_measurableEmbedding.measurable, show periodTorus ∘ periodSection=id from funext periodTorus_section,Measure.map_id]

lemma periodSection_torus_ae :
    (fun z => periodSection (periodTorus z))=ᵐ[volume.restrict periodDomain] fun z => z := by
  apply (Measure.ae_ennreal_smul_measure_iff periodCovolumeDensity_ne_zero).mp
  rw [←periodSection_measurePreserving.map_eq]
  apply periodSection_measurableEmbedding.ae_map_iff.mpr
  exact Eventually.of_forall (fun t => by dsimp only; rw [periodTorus_section])

lemma periodSection_memLp (f : ℂ→ℂ) (hf : MemLp f 2 (volume.restrict periodDomain)) :
    MemLp (f ∘ periodSection) 2 volume :=
  (hf.smul_measure (by simp [periodCovolumeDensity])).comp_measurePreserving
    periodSection_measurePreserving

def periodTorusL2Lift (f : ℂ→ℂ) (hf : MemLp f 2 (volume.restrict periodDomain)) : PeriodTorusL2 :=
  (periodSection_memLp f hf).toLp (f ∘ periodSection)

lemma periodTorusL2Lift_ae (f) (hf : MemLp f 2 (volume.restrict periodDomain)) :
    periodTorusL2Lift f hf=ᵐ[volume]f ∘ periodSection :=
  MemLp.coeFn_toLp (periodSection_memLp f hf)

section
variable (f : ℂ→ℂ) (hf : MemLp f 2 (volume.restrict periodDomain))

lemma periodTorusL2Lift_pullback :
    (fun z => periodTorusL2Lift f hf (periodTorus z))=ᵐ[volume.restrict periodDomain]f := by
  filter_upwards [(Measure.ae_ennreal_smul_measure_iff periodCovolumeDensity_ne_zero).mp (periodTorus_measurePreserving.quasiMeasurePreserving.ae_eq_comp (periodTorusL2Lift_ae f hf)),periodSection_torus_ae] with z hz hsec
  grind

lemma periodTorusL2Lift_frequency_integral (h : ActualEisensteinCubic.O) :
    ∫z in periodDomain,periodTorusL2Lift f hf (periodTorus z)*
      ShortDraftTrace.breveE (-cuspFrequency h*z) =
    ∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency h*z) := by
  apply integral_congr_ae
  filter_upwards [periodTorusL2Lift_pullback f hf] with z hz
  grind

end

theorem periodDomain_L2_ext (f g)
    (hf : MemLp f 2 (volume.restrict periodDomain))
    (hg : MemLp g 2 (volume.restrict periodDomain))
    (h : ∀h : ActualEisensteinCubic.O,
      ∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency h*z) =
        ∫z in periodDomain,g z*ShortDraftTrace.breveE (-cuspFrequency h*z)) :
    f=ᵐ[volume.restrict periodDomain]g := by
  have he : periodTorusL2Lift f hf=periodTorusL2Lift g hg := by
    apply periodTorus_L2_ext
    intro hfreq
    rw [periodTorusL2Lift_frequency_integral,periodTorusL2Lift_frequency_integral,h]
  filter_upwards [periodTorusL2Lift_pullback f hf,periodTorusL2Lift_pullback g hg] with z hz hz'
  grind
