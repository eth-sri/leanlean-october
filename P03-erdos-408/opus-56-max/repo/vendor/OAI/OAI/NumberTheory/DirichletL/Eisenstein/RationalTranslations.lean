module

public import OAI.NumberTheory.DirichletL.Eisenstein.ResidualFourierExpansion

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField Set

open scoped Topology Classical

section

open CubicKubota

open scoped MatrixGroups

local notation "O" => ActualEisensteinCubic.O

def rationalComplex  := integralComplexMatrix.comp rationalEmbedding

lemma rationalUnipotent_nat (n : ℕ) : rationalUnipotent (n:ℤ)=ModularGroup.T^n := by
  induction n with
  | zero => simpa using rationalUnipotent_zero
  | succ n ih => rw [Nat.cast_add,Nat.cast_one,rationalUnipotent_add,ih,rationalUnipotent_one,pow_succ]

lemma rationalComplex_S_sq_row (v) :
    rowOperator (rationalComplex (ModularGroup.S^2)) v = -v := by
  rw [rowOperator_apply,show (rationalComplex (ModularGroup.S ^ 2) : Matrix (Fin 2) (Fin 2) ℂ) = !![-1,0;0,-1] by
      apply Matrix.ext
      intro i j
      change eisEmbedding ((Int.castRingHom O) ((ModularGroup.S ^ 2 : SL(2,ℤ)) i j)) = _
      rw [congrFun (congrFun (show ((ModularGroup.S ^ 2 : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1,0;0,-1] by decide) i) j]
      fin_cases i <;> fin_cases j <;> simp]
  funext j
  fin_cases j <;> simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two]

section
variable (s : ℂ)

lemma hyperbolicEisenstein_T_pow (n : ℕ) (w : HyperbolicSpace) :
    hyperbolicEisenstein s (rationalComplex (ModularGroup.T^n) • w)=hyperbolicEisenstein s w := by
  simpa only [rationalUnipotent_nat,rationalComplex,MonoidHom.comp_apply] using show hyperbolicEisenstein s (integralComplexMatrix (rationalEmbedding (rationalUnipotent n)) • w)= hyperbolicEisenstein s w by
      induction w using Quotient.inductionOn with
      | _ g => exact eisenstein_unipotent n g s

lemma hyperbolicEisenstein_S_even (e : Fin 2) (w) :
    hyperbolicEisenstein s (rationalComplex (ModularGroup.S^(2*e.val)) • w)=hyperbolicEisenstein s w := by
  fin_cases e
  · simp
  · induction w using Quotient.inductionOn with
    | _ g =>
      change eisenstein (rationalComplex (ModularGroup.S^2)*g) s=eisenstein g s
      apply tsum_congr
      intro x
      unfold summand
      rw [←rowOperator_mul,rationalComplex_S_sq_row,map_neg]
      simp [rowEnergy]

end

lemma hyperbolicEisenstein_bruhat (s) (e) (a) (w) :
    hyperbolicEisenstein s (rationalComplex (rationalBruhatRep (e,a)) • w)=
      match a with
      | Sum.inl _ => hyperbolicEisenstein s w
      | Sum.inr ab => hyperbolicEisenstein s
          (rationalComplex ModularGroup.S • rationalComplex (ModularGroup.T^ab.2.val) • w) := by
  simp only [rationalBruhatRep,map_mul,mul_smul,hyperbolicEisenstein_S_even]
  cases a with
  | inl a => exact hyperbolicEisenstein_T_pow s a.val w
  | inr ab => simp only [map_mul,mul_smul,hyperbolicEisenstein_T_pow]

theorem sourceEisenstein_four_cusps (s) (w) :
    sourceEisenstein s w = 4 ⁻¹ * (hyperbolicEisenstein s w +
      ∑ b : Fin 3, hyperbolicEisenstein s
        (rationalComplex ModularGroup.S • rationalComplex (ModularGroup.T^b.val) • w)) := by
  rw [sourceEisenstein,sourceProjection_eq_twentyFour]
  change 24⁻¹ * ∑ i : RationalBruhatIndex,
    hyperbolicEisenstein s (rationalComplex (rationalBruhatRep i) • w) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hyperbolicEisenstein_bruhat]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end

section

open CubicKubota

section
variable (M : levelTwo)

def translatedCuspCompact:Set KernelQuotient:=
  kernelSourceAction M '' kernelCuspAverageCompact

lemma translatedCuspCompact_isCompact:IsCompact (translatedCuspCompact M):=
  kernelCuspAverageCompact_isCompact.image (kernelSourceAction_continuous M)

end

variable (h : Eis) (M : levelTwo)

def translatedCuspFourier:KernelQuotientL2→L[ℂ]ℂ:=
  (kernelCuspFourier h).comp (kernelSourcePullback M).toContinuousLinearMap

section
variable (F : KernelQuotientL2)

lemma translatedCuspFourier_integral:
    translatedCuspFourier h M F=∫w in cuspPeriodStrip 5 6,
      F (kernelSourceAction M (integralOrbitProjection globalKubotaKernel w))*
        cuspFourierPhase h w∂hyperbolicVolume:=by
  rw [translatedCuspFourier,ContinuousLinearMap.comp_apply,kernelCuspFourier_integral]
  apply integral_congr_ae
  filter_upwards [(kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae
        (kernelSourcePullback_ae_eq M F) (s:=kernelCuspStripSet))] with w hw
  exact congrArg (fun z=>z*cuspFourierPhase h w) hw

lemma translatedCuspFourier_restrict:
    translatedCuspFourier h M
      (kernelMassRestrictionCLM (translatedCuspCompact M)
        (translatedCuspCompact_isCompact M).measurableSet F)=translatedCuspFourier h M F:=by
  rw [translatedCuspFourier_integral,translatedCuspFourier_integral]
  apply integral_congr_ae
  filter_upwards [(kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae ((kernelSourceAction_measurePreserving M).quasiMeasurePreserving.ae_eq_comp
            (kernelMassRestriction_coe (translatedCuspCompact M)
              (translatedCuspCompact_isCompact M).measurableSet F)) (s:=kernelCuspStripSet)),ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  exact congrArg (fun z=>z*cuspFourierPhase h w)
    (hw.trans (Set.indicator_of_mem (show kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)∈translatedCuspCompact M from ⟨_,kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩,rfl⟩) _))

end

variable (a b : ℝ) (ha : 0<a) (hab : a<b)

section
variable (s : ℂ)

def translatedCuspFamily :=
  translatedCuspFourier h M
    (kernelLocalCorrectedSeed (translatedCuspCompact M) (translatedCuspCompact_isCompact M) a b ha hab s)

lemma translatedCuspFamily_analyticAt_nonreal (hs:s.re≠1) (hi:s.im≠0):
    AnalyticAt ℂ (translatedCuspFamily h M a b ha hab) s:=(ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=KernelQuotientL2) (F:=ℂ)
    (translatedCuspFourier h M) _).comp_of_eq
      (kernelLocalCorrectedSeed_analyticAt_nonreal _ (translatedCuspCompact_isCompact M)
        a b ha hab s hs hi) rfl

end

lemma translatedCuspFamily_residue_limit:
    Tendsto (fun s =>(s-4/3)*translatedCuspFamily h M a b ha hab s)
      (𝓝[≠] (4/3))
      (𝓝 (translatedCuspFourier h M (kernelEisensteinResidueVector a b ha hab))) :=by
  have hh:=(translatedCuspFourier h M).continuous.continuousAt.tendsto.comp
    (kernelLocalCorrectedSeed_residue_limit _ (translatedCuspCompact_isCompact M) a b ha hab)
  simpa only [Function.comp_def,map_smul,smul_eq_mul,translatedCuspFourier_restrict,
    translatedCuspFamily] using hh

lemma translatedCuspFamily_actual_integral (s):
    translatedCuspFamily h M a b ha hab s=∫w in cuspPeriodStrip 5 6,
      kernelCorrectedSeed a b ha hab s
        (kernelSourceAction M (integralOrbitProjection globalKubotaKernel w))*
          cuspFourierPhase h w∂hyperbolicVolume :=by
  rw [translatedCuspFamily,translatedCuspFourier_integral]
  apply integral_congr_ae
  filter_upwards [(kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae ((kernelSourceAction_measurePreserving M).quasiMeasurePreserving.ae_eq_comp
            (kernelLocalCorrectedSeed_ae_eq _ (translatedCuspCompact_isCompact M) a b ha hab s)) (s:=kernelCuspStripSet)),ae_restrict_mem (cuspPeriodStrip_measurable 5 6)] with w hw hwm
  exact congrArg (fun z=>z*cuspFourierPhase h w)
    (hw.trans (Set.indicator_of_mem (show kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)∈translatedCuspCompact M from ⟨_,kernelCuspStripSet_subset_compact ⟨w,hwm,rfl⟩,rfl⟩) _))

theorem translatedCuspFamily_initial (ha1:1<a) (s) (hs:4<s.re) (hi:0<s.im):
    translatedCuspFamily h M a b ha hab s=∫w in cuspPeriodStrip 5 6,
      hyperbolicEisenstein s (sourceComplexMatrix M • w)*cuspFourierPhase h w∂hyperbolicVolume :=by
  rw [translatedCuspFamily_actual_integral]
  apply integral_congr_ae
  filter_upwards [(kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae ((kernelSourceAction_measurePreserving M).quasiMeasurePreserving.ae_eq_comp (show kernelCorrectedSeed a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel] kernelQuotientEisenstein s (by linarith) by
          filter_upwards [kernelEisensteinL2Correction_initial_overlap a b ha1 hab s hs hi] with q hq
          change kernelQuotientSeed a b s q+kernelEisensteinL2Correction a b ha hab s q=_
          grind)) (s:=kernelCuspStripSet))] with w hw
  exact congrArg (fun z=>z*cuspFourierPhase h w)
    (hw.trans (by dsimp only [Function.comp_def];rw [kernelSourceAction_mk,kernelQuotientEisenstein_mk]))

end

section

open CubicKubota

def oppositeSource :=rationalLift ModularGroup.S

lemma oppositeSource_matrix:sourceComplexMatrix oppositeSource=oppositeMatrix:=by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositeSource,sourceComplexMatrix,rationalLift,rationalEmbedding,
      integralComplexMatrix,Matrix.SpecialLinearGroup.map_apply_coe,ModularGroup.coe_S,oppositeMatrix]

lemma hyperbolicEisenstein_opposite_upper (s z) (v) (hv:0<v):
    hyperbolicEisenstein s (sourceComplexMatrix oppositeSource • upperPoint z v hv)=
      oppositeEisenstein z v hv s :=by
  rw [oppositeSource_matrix]
  rfl

theorem opposite_cusp_fourier_average (s) (hs:2<s.re) (h:Eis):
    ∫w in cuspPeriodStrip 5 6,
      hyperbolicEisenstein s (sourceComplexMatrix oppositeSource • w)*
        cuspFourierPhase h w∂hyperbolicVolume =
      unramifiedCubicGaussSeries s (9*h)*cuspWhittakerHeightFactor s h :=by
  let g:HyperbolicSpace→ℂ:=fun w=>
    hyperbolicEisenstein s (sourceComplexMatrix oppositeSource • w)*cuspFourierPhase h w
  have hg:Continuous g:=((hyperbolicEisenstein_continuous s hs).comp
    (continuous_hyperbolic_action _)).mul (cuspFourierPhase_continuous h)
  rw [cuspPeriodStrip_integral_coordinates g hg.aestronglyMeasurable
    (cuspCoordinateLift_weighted_integrable g hg), show ∫v in Set.Icc (5:ℝ) 6, (∫z in periodDomain,g (cuspCoordinateLift (v,z)))/(v:ℂ)^3 = ∫v in Set.Icc (5:ℝ) 6,unramifiedCubicGaussSeries s (9*h)* ((v:ℂ)^(-s-1)*sourceFourierKernel s (cuspFrequency h*v)) by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      have hv0:0<v:=by grind
      have hslice: ∫z in periodDomain,g (cuspCoordinateLift (v,z)) =
          v^(2-s)*sourceFourierKernel s (cuspFrequency h*v) *
            unramifiedCubicGaussSeries s (9*h):=by
        simp_rw [g,cuspCoordinateLift_positive v _ hv0,hyperbolicEisenstein_opposite_upper,
          cuspFourierPhase,hyperbolicHorizontal_upperPoint]
        exact oppositeEisenstein_fourier v hv0 s hs h
      have hp:(v:ℂ)^(-s-1)=v^(2-s)/(v:ℂ)^3:=by
        rw [show -s-1= 2-s -3 by ring,Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hv0.ne')]
        simp
      grind,integral_const_mul]
  rfl

lemma translatedCuspFamily_opposite_initial (h:Eis) (s:ℂ)
    (hs:4<s.re) (hi:0<s.im):
    translatedCuspFamily (3*h) oppositeSource 2 3 (by norm_num) (by norm_num) s=
      unramifiedCubicGaussSeries s h*cuspWhittakerHeightFactor s (3*h):=by
  rw [translatedCuspFamily_initial (3*h) oppositeSource 2 3
    (by norm_num) (by norm_num) (by norm_num) s hs hi,
    opposite_cusp_fourier_average s (by linarith),
    show 9*(3*h)=27*h by ring,unramifiedCubicGaussSeries_twentySeven]

def unramifiedGaussResidue (h:Eis) :=
  translatedCuspFourier (3*h) oppositeSource cubicEisensteinResidue/
    cuspWhittakerHeightFactor (4/3) (3*h)

end

section

open CubicJacobiGlobal

lemma gaussRep_mk_congr (c d) :
    c ∣ GaussianShiftedPartition.representative c (Ideal.Quotient.mk (Ideal.span {c}) d)-d := by
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  exact GaussianShiftedPartition.representative_spec c _

section
variable (a b : Eis)

def cubicUnitCRTMap (r : CubicUnitResidue (a*b)) :
    CubicUnitResidue a × CubicUnitResidue b :=
  let d:=GaussianShiftedPartition.representative (a*b) r.1
  let hd:IsCoprime (a*b) d:=by
    apply (isUnit_quotient_span_iff (a*b) d).mp
    simpa only [d,GaussianShiftedPartition.representative_spec] using r.2
  (⟨Ideal.Quotient.mk (Ideal.span {a}) d,
      (isUnit_quotient_span_iff a d).mpr hd.of_mul_left_left⟩,
   ⟨Ideal.Quotient.mk (Ideal.span {b}) d,
      (isUnit_quotient_span_iff b d).mpr hd.of_mul_left_right⟩)

def cubicUnitCRTEquiv (hab:IsCoprime a b):
    CubicUnitResidue (a*b)≃CubicUnitResidue a×CubicUnitResidue b:=
  Equiv.ofBijective (cubicUnitCRTMap a b)
    ⟨by
        intro r t he
        have h1:=congrArg (fun z=>z.1.1) he
        have h2:=congrArg (fun z=>z.2.1) he
        apply Subtype.ext
        rw [←GaussianShiftedPartition.representative_spec (a*b) r.1,
          ←GaussianShiftedPartition.representative_spec (a*b) t.1]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr (hab.mul_dvd
              (Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h1))
              (Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h2)))),by
        rintro ⟨r,t⟩
        obtain ⟨u,v,huv⟩:=hab
        let delta:=GaussianShiftedPartition.representative a r.1
        let xi:=GaussianShiftedPartition.representative b t.1
        let d:=v*b*delta+u*a*xi
        have hda:a∣d-delta:=⟨u*(xi-delta),by grind⟩
        have hdb:b∣d-xi:=⟨v*(delta-xi),by grind⟩
        let q:CubicUnitResidue (a*b):=⟨Ideal.Quotient.mk (Ideal.span {a*b}) d,
          (isUnit_quotient_span_iff (a*b) d).mpr (((isCoprime_right_congr_of_dvd a d delta hda).mpr (by
              apply (isUnit_quotient_span_iff a delta).mp
              simpa only [delta,GaussianShiftedPartition.representative_spec] using r.2)).mul_left
                ((isCoprime_right_congr_of_dvd b d xi hdb).mpr (by
                    apply (isUnit_quotient_span_iff b xi).mp
                    simpa only [xi,GaussianShiftedPartition.representative_spec] using t.2)))⟩
        refine ⟨q,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
        · rw [←GaussianShiftedPartition.representative_spec a r.1]
          apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
          apply Ideal.mem_span_singleton.mpr
          simpa  using dvd_add ((dvd_mul_right a b).trans (gaussRep_mk_congr _ d)) hda
        · rw [←GaussianShiftedPartition.representative_spec b t.1]
          apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
          apply Ideal.mem_span_singleton.mpr
          simpa  using dvd_add ((dvd_mul_left b a).trans (gaussRep_mk_congr _ d)) hdb⟩

end

theorem cubicUnitGaussSum_coprime_product (h a b:Eis) (ha:a≠0) (hb:b≠0)
    (hap:lambda^2∣a-1) (hbp:lambda^2∣b-1) (hab:IsCoprime a b):
    cubicUnitGaussSum h (a*b)=cubicUnitGaussSum h a*cubicUnitGaussSum (h*a) b:=by
  obtain ⟨beta,alpha,hbez⟩:=hab
  have hab':IsCoprime a b:=⟨beta,alpha,hbez⟩
  have hA:=cubicUnitGaussSum_frequency_twist (h*alpha) a b ha hap hab'
  rw [cubicUnitGaussSum_frequency_congr _ h a ha
    (⟨-h*beta,by grind⟩)] at hA
  have hB:=cubicUnitGaussSum_frequency_twist (h*beta) b a hb hbp hab'.symm
  rw [cubicUnitGaussSum_frequency_congr _ h b hb
    (⟨-h*alpha,by grind⟩)] at hB
  rw [show cubicUnitGaussSum h (a*b)= cubicUnitGaussSum (h*alpha) a*cubicUnitGaussSum (h*beta) b by
      have hbez : alpha*b+beta*a=1 := (by linear_combination hbez)
      have hab:IsCoprime a b:=⟨beta,alpha,by linear_combination hbez⟩
      let f:CubicUnitResidue a→ℂ:=fun r=>eisEmbedding
        (symbol (GaussianShiftedPartition.representative a r.1) a)*
        residueAdditive (3*(h*alpha)) a (GaussianShiftedPartition.representative a r.1)
      let g:CubicUnitResidue b→ℂ:=fun r=>eisEmbedding
        (symbol (GaussianShiftedPartition.representative b r.1) b)*
        residueAdditive (3*(h*beta)) b (GaussianShiftedPartition.representative b r.1)
      rw [show cubicUnitGaussSum h (a*b)=∑'r:CubicUnitResidue (a*b), f (cubicUnitCRTEquiv a b hab r).1*g (cubicUnitCRTEquiv a b hab r).2 by
          unfold cubicUnitGaussSum
          apply tsum_congr
          intro r
          exact show eisEmbedding (symbol (GaussianShiftedPartition.representative (a*b) r.1) (a*b))* residueAdditive (3*h) (a*b) (GaussianShiftedPartition.representative (a*b) r.1)= eisEmbedding (symbol (GaussianShiftedPartition.representative a (cubicUnitCRTMap a b r).1.1) a)* residueAdditive (3*(h*alpha)) a (GaussianShiftedPartition.representative a (cubicUnitCRTMap a b r).1.1) * (eisEmbedding (symbol (GaussianShiftedPartition.representative b (cubicUnitCRTMap a b r).2.1) b)* residueAdditive (3*(h*beta)) b (GaussianShiftedPartition.representative b (cubicUnitCRTMap a b r).2.1)) by
              let d:=GaussianShiftedPartition.representative (a*b) r.1
              let delta:=GaussianShiftedPartition.representative a (cubicUnitCRTMap a b r).1.1
              let xi:=GaussianShiftedPartition.representative b (cubicUnitCRTMap a b r).2.1
              have hdelta:a∣delta-d:=gaussRep_mk_congr a d
              have hxi:b∣xi-d:=gaussRep_mk_congr b d
              rw [symbol_mul_denominator,map_mul,symbol_congr hdelta,symbol_congr hxi,
                show residueAdditive (3*h) (a*b) d= residueAdditive (3*(h*alpha)) a d*residueAdditive (3*(h*beta)) b d by
                    unfold residueAdditive
                    rw [←AddChar.map_add_eq_mul]
                    congr 1
                    have hae:=eisEmbedding_ne_zero ha
                    have hbe:=eisEmbedding_ne_zero hb
                    have hbeq:=congrArg eisEmbedding hbez
                    simp only [cuspFrequency,map_mul,map_ofNat]
                    grind,
                residueAdditive_three_congr (h*alpha) a delta d ha hdelta,
                residueAdditive_three_congr (h*beta) b xi d hb hxi]
              ring,(cubicUnitCRTEquiv a b hab).tsum_eq (fun r=>f r.1*g r.2)]
      let:Finite (Eis⧸Ideal.span {a}):=finite_quotient_span ha
      let:Finite (Eis⧸Ideal.span {b}):=finite_quotient_span hb
      let:Fintype (CubicUnitResidue a):=Fintype.ofFinite _
      let:Fintype (CubicUnitResidue b):=Fintype.ofFinite _
      change ∑'r:CubicUnitResidue a×CubicUnitResidue b,f r.1*g r.2 =
        (∑'r:CubicUnitResidue a,f r)* ∑'r:CubicUnitResidue b,g r
      simp only [tsum_fintype,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm,←hA,←hB,
    symbol_reciprocity b a hb ha hbp hap]
  have hshift:=cubicUnitGaussSum_frequency_twist h b a hb hbp hab'.symm
  have hc: eisEmbedding (symbol a b) ^3=1:=by
    rw [←map_pow,symbol_cube_of_isCoprime a b hbp hab',map_one]
  grind

end

open CubicJacobiGlobal CompletedGauss

lemma ramifiedCongruence_zero (j : Fin 3) (n : ℕ) :
    ramifiedCongruence (0:Eis) j.val n ↔ j=0 ∧ 3∣n := by
  simp only [ramifiedCongruence,by
      simpa [ActualEisensteinCoordinates.eval] using ShortDraftLatticeCount.coords_eval 0 0,add_zero,sub_zero]
  omega

lemma arithmeticResidueSum_zero_ramified (u : Eisˣ) (n : ℕ) :
    arithmeticResidueSum 0 (u.val*lambda^(n+2))=
      if u=1 ∨ u= -1 then if 3∣n+2 then ((3^(n+2):ℕ):ℂ) else 0 else 0 := by
  by_cases hu : u=1 ∨ u= -1
  · rw [ramified_arithmetic_explicit_table 0 0 u (n+2) 0 (by omega) (by rcases hu with rfl|rfl <;> simp) (by simp),
      show ramifiedCongruence 0 0 (n+2) ↔ 3∣n+2 by
        simpa using ramifiedCongruence_zero 0 _,show residueAdditive 0 3 1=1 by simp [residueAdditive,cuspFrequency],mul_one,ite_eq_left hu]
    simp
  · obtain ⟨j,hj⟩:=unit_eq_sign_omega u
    have hj0 : j≠0 := by
      intro he
      subst j
      apply hu
      rcases hj with hj|hj
      · left; apply Units.ext; simpa using hj
      · right; apply Units.ext; simpa using hj
    rw [ramified_arithmetic_explicit_table 0 0 u (n+2) j.val (by omega) hj (by simp),
      ramifiedCongruence_zero,ite_eq_right (by omega),ite_eq_right hu]

def ramifiedCubeExponent : ℕ ≃ {n:ℕ // 3∣n+2} :=
  Equiv.ofBijective (fun k=>⟨3*k+1,by simp⟩) ⟨by
    intro a b h
    grind,by
    rintro ⟨n,k,hk⟩
    refine ⟨k-1,Subtype.ext ?_⟩
    dsimp
    omega⟩

theorem arithmeticDirichletSeries_zero_unramified (s) (hs : 2<s.re) :
    arithmeticDirichletSeries s 0=
      2*(3 ^(3*s-3)-1)⁻¹ *unramifiedCubicGaussSeries s 0 := by
  rw [show arithmeticDirichletSeries s 0= (∑'u:Eisˣ,∑'n:ℕ,((3^(n+2):ℕ):ℂ)^(-s)* arithmeticResidueSum 0 (u.val*lambda^(n+2)))*unramifiedCubicGaussSeries s 0 by
      rw [arithmeticDirichletSeries_ramified_reindex s hs 0,←tsum_mul_right]
      apply tsum_congr
      intro u
      rw [←tsum_mul_right]
      apply tsum_congr
      intro n
      rw [unramifiedCubicGaussSeries,←tsum_mul_left]
      apply tsum_congr
      intro I
      change (if ramifiedLower u n I=0 then 0 else
        (‖eisEmbedding (ramifiedLower u n I)‖^2:ℝ)^(-s)*
          arithmeticResidueSum 0 (ramifiedLower u n I))=_
      rw [ite_eq_right (ramifiedLower_ne_zero u n I),eisEmbedding_norm_sq_eq_absNorm_span,
        Complex.ofReal_natCast,ramifiedLower_span,map_mul,map_pow,ramifiedIdeal_absNorm,
        Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
      have hp := (primaryGenerator_spec I.1 I.2).2
      rw [show arithmeticResidueSum 0 (ramifiedLower u n I)=
          eisEmbedding (symbol (u.val*lambda^(n+2)) (primaryGenerator I.1))*
          eisEmbedding (symbol (3*(u.val*lambda^(n+2))) (primaryGenerator I.1))*
          arithmeticResidueSum 0 (u.val*lambda^(n+2))*cubicUnitGaussSum 0 (primaryGenerator I.1) from
        arithmeticResidueSum_ramified_split 0 u (n+2) (by omega) _ hp]
      have hg:=cubicUnitGaussSum_phase_shift 0 (u.val*lambda^(n+2)) (primaryGenerator I.1)
        I.2 hp (ramified_primary_coprime u (n+2) _ hp)
      grind, show ∑'u:Eisˣ,∑'n:ℕ,((3^(n+2):ℕ):ℂ)^(-s)* arithmeticResidueSum 0 (u.val*lambda^(n+2)) = 2*((3:ℂ)^(3*s-3)-1)⁻¹ by
      rw [tsum_eq_sum (s:={1,-1}) (fun u hu=>by
        simp [arithmeticResidueSum_zero_ramified,show ¬(u=1 ∨ u= -1) by simpa using hu])]
      simp only [Finset.sum_insert,Finset.mem_singleton,show (1:Eisˣ)≠ -1 by simp,not_false_eq_true,Finset.sum_singleton]
      simp only [arithmeticResidueSum_zero_ramified,true_or,or_true,ite_true]
      rw [show ∑'n:ℕ,((3^(n+2):ℕ):ℂ)^(-s)* (if 3∣n+2 then ((3^(n+2):ℕ):ℂ) else 0) =((3:ℂ)^(3*s-3)-1)⁻¹ by
          let F : ℕ→ℂ := fun n=>((3^(n+2):ℕ):ℂ)^(-s)*
            if 3∣n+2 then ((3^(n+2):ℕ):ℂ) else 0
          have hsup:Function.support F⊆{n:ℕ|3∣n+2} := by
            intro n hn
            by_contra h
            exact hn (by grind)
          rw [←tsum_subtype_eq_of_support_subset hsup]
          change ∑'n : {n:ℕ // 3∣n+2},F n.val =_
          rw [←ramifiedCubeExponent.tsum_eq]
          have he (k:ℕ) : F (ramifiedCubeExponent k).val=ramifiedRatio s^(k+1) := by
            change ((3^(3*k+1+2):ℕ):ℂ)^(-s)*(if 3∣3*k+1+2 then ((3^(3*k+1+2):ℕ):ℂ) else 0)=_
            rw [ite_eq_left (by simp),show 3*k+1+2=3*(k+1) by omega]
            simpa using cube_norm_weight_algebra s k 1 (by decide)
          simp_rw [he]
          exact ramified_geometric_sum s (by linarith)]
      ring]
