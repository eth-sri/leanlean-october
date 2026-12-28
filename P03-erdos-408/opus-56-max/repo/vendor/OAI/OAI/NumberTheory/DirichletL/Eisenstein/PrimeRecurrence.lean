module

public import OAI.NumberTheory.DirichletL.Eisenstein.ResidualOrthogonality

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

section

open scoped MatrixGroups

section

theorem integralCoverTraceFunction_integral_cusp_decay (H K : Subgroup (SL(2,ActualEisensteinCubic.O)))
    [H.IsFiniteRelIndex K] (f) (C)
    (hdec : ∀M : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f (integralOrbitProjection H (integralComplexMatrix M•upperPoint z v hv))‖≤C/v^3)
    (M : SL(2,ActualEisensteinCubic.O)) (z) (v) (hv : 0<v) (hlarge : 1<v) :
    ‖integralCoverTraceFunction H K f
      (integralOrbitProjection K (integralComplexMatrix M•upperPoint z v hv))‖≤
        H.relIndex K *C/v^3 := by
  let : Fintype (IntegralCoverCosets H K) := Fintype.ofFinite _
  calc
    _ ≤ _ :=
      norm_sum_le _ _
    _ ≤ ∑_q : IntegralCoverCosets H K,C/v^3 := by
      apply Finset.sum_le_sum
      intro q _
      let r := integralCoverRep H K q
      have he : integralCoverFiberPoint H K q (integralComplexMatrix M•upperPoint z v hv)=
          integralOrbitProjection H (integralComplexMatrix ((r:SL(2,ActualEisensteinCubic.O))⁻¹*M)•upperPoint z v hv) := by
        rw [integralCoverFiberPoint_rep,integralSubgroup_smul,map_mul,mul_smul]
        rfl
      grind
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hc : Fintype.card (IntegralCoverCosets H K)=H.relIndex K := by
        rw [Subgroup.relIndex,Subgroup.index,Nat.card_eq_fintype_card]
      grind

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

def kernelCoverLegAdjointFunction (f : IntegralOrbitQuotient H→ℂ) : KernelQuotient→ℂ :=
  integralCoverTraceFunction J globalKubotaKernel
    (fun q=>f (integralConjugateMap e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) q))

theorem kernelCoverLegAdjointFunction_represents (D : IntegralQuotientL2 H)
    (f) (hf : Measurable f)
    (hrep : D=ᵐ[integralQuotientVolume H]f) :
    ContinuousLinearMap.adjoint (kernelCoverLeg hHK hJK e g he) D
      =ᵐ[integralQuotientVolume globalKubotaKernel]kernelCoverLegAdjointFunction e g he f := by
  rw [kernelCoverLeg_adjoint_apply]
  exact integralCoverTrace_representative hJK globalKubotaKernel_le_levelThree _ _
    (hf.comp (integralConjugateMap_measurable _ _ _)) ((integralConjugatePullback_ae e.symm g⁻¹
          (integralCoverIntertwines_inverse e g he)
          (hJK.trans globalKubotaKernel_le_levelThree) (hHK.trans globalKubotaKernel_le_levelThree) D).trans
          ((integralConjugateMap_measurePreserving e.symm g⁻¹
            (integralCoverIntertwines_inverse e g he)
            (hJK.trans globalKubotaKernel_le_levelThree) (hHK.trans globalKubotaKernel_le_levelThree)).quasiMeasurePreserving.ae_eq_comp hrep))

end

theorem commonCover_source_sum_eq_zero_of_inverse_cusp_decay
    {H } {ι } [Fintype ι]
    (J : ι→Subgroup (SL(2,ActualEisensteinCubic.O)))
    (hHK : H≤globalKubotaKernel) (hJK : ∀i,J i≤globalKubotaKernel)
    [∀i,(J i).IsFiniteRelIndex globalKubotaKernel]
    (e : ∀i,H≃*J i) (g : ι→SL(2,ℂ)) (he : ∀i,IntegralCoverIntertwines (e i) (g i))
    (c : ι→ℂ) (D)
    (hD : D=∑i,c i • kernelCoverLeg hHK (hJK i) (e i) (g i) (he i)
      (kernelSourceProjection cubicEisensteinResidue))
    (f) (hf : Measurable f)
    (hrep : D=ᵐ[integralQuotientVolume H]f)
    (C : ι→ℝ) (hC : ∀i,0≤C i)
    (hdec : ∀i,∀M : SL(2,ActualEisensteinCubic.O),∀z : ℂ,∀v : ℝ,∀hv : 0<v,1<v→
      ‖f (integralOrbitProjection H ((g i)⁻¹• integralComplexMatrix M•upperPoint z v hv))‖≤C i/v^3) :
    D=0 := by
  let leg (i : ι) := kernelCoverLeg hHK (hJK i) (e i) (g i) (he i)
  apply commonCover_source_span_vanish leg c D hD
    (f:=fun i=>kernelCoverLegAdjointFunction (e i) (g i) (he i) f)
    (C:=fun i=>(J i).relIndex globalKubotaKernel*C i)
  · intro i
    rw [hD]
    exact kernelCoverLeg_adjoint_sum_eigenvector J hHK hJK e g he
      (kernelSourceProjection cubicEisensteinResidue) (8/9)
      (kernelSourceProjection_eigenvector _ _ (kernelEisensteinResidueVector_graph 2 3 (by norm_num) (by norm_num))) c i
  · intro i
    exact kernelCoverLegAdjointFunction_represents hHK _ _ _ _ D f hf hrep
  · intro i
    exact mul_nonneg (Nat.cast_nonneg _) (hC i)
  · intro i M z v hv hlarge
    apply integralCoverTraceFunction_integral_cusp_decay (J i) globalKubotaKernel _ (C i) _ M z v hv hlarge
    exact hdec i

end

section

open scoped MatrixGroups Pointwise

variable (H : Subgroup (SL(2,Eis))) (hH : H≤CubicKubota.levelThree) (F : IntegralOrbitQuotient H→ℂ)
include hH

theorem integralQuotient_continuous_lifts_eq (G)
    (f g) (hf:Continuous f) (hg:Continuous g)
    (hF:∀w,F (integralOrbitProjection H w)=f w)
    (hG:∀w,G (integralOrbitProjection H w)=g w)
    (he:F=ᵐ[integralQuotientVolume H]G) : f=g := by
  exact Measure.eq_of_ae_eq (by
      have hh:=(show Measure.QuasiMeasurePreserving (integralOrbitProjection H) hyperbolicVolume (integralQuotientVolume H) by
          let proj:=integralOrbitProjection H
          have hp:Measurable proj:=measurable_integralOrbitProjection H
          refine ⟨hp,Measure.AbsolutelyContinuous.mk fun S hS hzero=>?_⟩
          rw [Measure.map_apply hp hS]
          exact (hyperbolicFundamentalSet_isFundamentalDomain H hH).measure_zero_of_invariant
            (proj ⁻¹' S) (by
                intro M
                ext w
                constructor
                · rintro ⟨u,hu,rfl⟩
                  change proj (M • u)∈S
                  change proj u∈S at hu
                  rwa [show proj (M • u)=proj u from integralOrbitProjection_eq H M u]
                · intro hw
                  refine ⟨M⁻¹ • w,?_,smul_inv_smul M w⟩
                  change proj (M⁻¹ • w)∈S
                  rwa [show proj (M⁻¹ • w)=proj w from integralOrbitProjection_eq H M⁻¹ w]) (by
                      simpa only [integralQuotientVolume,proj,
                        Measure.map_apply (measurable_integralOrbitProjection _) hS,
                        Measure.restrict_apply ((measurable_integralOrbitProjection _) hS)] using hzero)).ae_eq_comp he
      simpa only [Function.comp_def,hF,hG] using hh) hf hg

theorem integralQuotient_zero_continuous_lift
    (f) (hf:Continuous f)
    (hF:∀w,F (integralOrbitProjection H w)=f w)
    (hzero:F=ᵐ[integralQuotientVolume H]0) : ∀w,f w=0 := by
  intro w
  exact congrFun (integralQuotient_continuous_lifts_eq H hH F 0 f 0 hf
        continuous_const hF (fun _=>rfl) hzero) w

end

section

open CubicKubota

theorem sourceArithmeticResidue_prime_cube (p) (hp : Prime p)
    (hprimary : ActualEisensteinCubic.lambda^2∣p-1) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    sourceArithmeticResidue (h*p^3)=sourceArithmeticResidue h :=
  sourceArithmeticResidue_cube_of_eigenrelation p hp.ne_zero
    (fun w => sub_eq_zero.mp (integralQuotient_zero_continuous_lift _
          ((cubeCommonCover_le p hp.ne_zero).trans globalKubotaKernel_le_levelThree)
          _ _
          ((cubeAverage_continuous p hp.ne_zero cubicSourceResidualFunction cubicSourceResidualFunction_continuous).sub
              (continuous_const.mul cubicSourceResidualFunction_continuous))
          (cubeDifferenceQuotientFunction_projection p hp.ne_zero) (by
              apply (cubeDifferenceL2_representative p hp.ne_zero).symm.trans
              rw [show cubeDifferenceL2 p hp.ne_zero=0 by
                  let : Finite (CubeResidues p) := finite_quotient_span (pow_ne_zero 3 hp.ne_zero)
                  let : Fintype (CubeResidues p) := Fintype.ofFinite _
                  let : ∀i : CubeLegIndex p,(cubeLegTarget p hp.ne_zero i).FiniteIndex :=
                    cubeLegTarget_finiteIndex p hp.ne_zero
                  let : ∀i : CubeLegIndex p,(cubeLegTarget p hp.ne_zero i).IsFiniteRelIndex globalKubotaKernel :=
                    fun i=>Subgroup.isFiniteRelIndex_of_finiteIndex
                  obtain ⟨C0,hC0,h0⟩ := cubeSourceDifference_cubic_decay p hp hprimary
                  obtain ⟨C1,hC1,h1⟩ := cubeSourceDifference_inverse_cubic_decay p hp hprimary
                  let C : CubeLegIndex p→ℝ := fun i=>i.elim C0 (fun _=>C1)
                  apply commonCover_source_sum_eq_zero_of_inverse_cusp_decay
                    (cubeLegTarget p hp.ne_zero) (cubeCommonCover_le p hp.ne_zero)
                    (cubeLegTarget_le p hp.ne_zero) (cubeLegEquiv p hp.ne_zero)
                    (cubeLegMatrix p hp.ne_zero) (cubeLeg_intertwines p hp.ne_zero)
                    (cubeLegCoefficient p) (cubeDifferenceL2 p hp.ne_zero) ?_
                    (cubeDifferenceQuotientFunction p hp.ne_zero)
                    (by
                        have hp := hp.ne_zero
                        let : Finite (CubeResidues p) := finite_quotient_span (pow_ne_zero 3 hp)
                        let : Fintype (CubeResidues p) := Fintype.ofFinite _
                        unfold cubeDifferenceQuotientFunction
                        simp only [tsum_fintype]
                        exact Finset.measurable_sum _ (fun i _=>measurable_const.mul (cubicSourceQuotientFunction_measurable.comp
                            ((integralCoverMap_measurable (cubeLegTarget_le p hp i)).comp
                              (integralConjugateMap_measurable _ _ _)))))
                    (cubeDifferenceL2_representative p hp.ne_zero) C ?_ ?_
                  · simp only [cubeDifferenceL2,tsum_fintype,cubeLeg]
                  · intro i
                    cases i with
                    | none => exact hC0
                    | some r => exact hC1
                  · intro i M z v hv hlarge
                    rw [cubeDifferenceQuotientFunction_projection]
                    cases i with
                    | none =>
                      simpa only [cubeLegMatrix,inv_one,one_smul,C,Option.elim] using h0 M z v hv hlarge.le
                    | some r =>
                      exact h1 _ M z v hv hlarge.le]
              exact Lp.coeFn_zero ℂ 2 _) w)) h hh

end

section

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

abbrev PrincipalRamifiedIndex (h:Eis) := Eisˣ × Fin (ramifiedFrequencyBound h+1)

section
variable (h : Eis) (i : PrincipalRamifiedIndex h)

def principalRamifiedIndex  :=
  h*(9*(i.1.val*lambda^(i.2.val+2)))

def principalRamifiedWeight (s:ℂ)  :=
  (3^(i.2.val+2):ℕ) ^(-s)*explicitRamifiedCoefficient h i.1 (i.2.val+2)

end

theorem principalArithmeticResidue_eq_ramified_table (h:Eis) (hh:h≠0) :
    principalArithmeticResidue h=
      (∑i:PrincipalRamifiedIndex h,principalRamifiedWeight h i (4/3)*
        unramifiedGaussResidue (principalRamifiedIndex h i))/
        ((9*Real.sqrt 3/2:ℝ):ℂ) := by
  let coeff (i:PrincipalRamifiedIndex h) (s:ℂ) :=
    principalRamifiedWeight h i s*cuspWhittakerHeightFactor s h
  have he:=finite_unramified_residue (principalRamifiedIndex h) coeff
    (fun i s hs=>(show AnalyticAt ℂ (principalRamifiedWeight h i) s by
        apply AnalyticAt.mul _ analyticAt_const
        apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
        exact Eventually.of_forall fun z=>(differentiableAt_id.neg).const_cpow
          (Or.inl (by simp))).mul
      (cuspWhittakerHeightFactor_analyticAt h s hs))
    (kernelCuspFourierFamily h 2 3 (by norm_num) (by norm_num))
    (kernelCuspFourier h cubicEisensteinResidue)
    (fun s hs hi=>kernelCuspFourierFamily_analyticAt_nonreal h 2 3
      (by norm_num) (by norm_num) s hs.ne' hi.ne')
    (kernelCuspFourierFamily_residue_limit h 2 3 (by norm_num) (by norm_num))
    (fun s hs hi=>by
      rw [kernelCuspFourierFamily_eq_upper h hh ⟨by linarith,hi⟩]
      dsimp only
      rw [show scatteringCoefficient s h= (∑i:PrincipalRamifiedIndex h,principalRamifiedWeight h i s* unramifiedCubicGaussSeries s (principalRamifiedIndex h i))/ ((9*Real.sqrt 3/2:ℝ):ℂ) by
          rw [show scatteringCoefficient s h= (∑'u:Eisˣ,∑n∈Finset.range (ramifiedFrequencyBound h+1), ((3^(n+2):ℕ):ℂ)^(-s)*explicitRamifiedCoefficient h u (n+2)* unramifiedCubicGaussSeries s (h*(9*(u.val*lambda^(n+2)))))/ ((9*Real.sqrt 3/2:ℝ):ℂ) by
              rw [show scatteringCoefficient s h= (∑'u:Eisˣ,∑n∈Finset.range (ramifiedFrequencyBound h+1), ((3^(n+2):ℕ):ℂ)^(-s)*arithmeticResidueSum h (u.val*lambda^(n+2))* unramifiedCubicGaussSeries s (h*(9*(u.val*lambda^(n+2)))))/ ((9*Real.sqrt 3/2:ℝ):ℂ) by
                  rw [scatteringCoefficient, show arithmeticDirichletSeries s h= ∑'u:Eisˣ,∑n∈Finset.range (ramifiedFrequencyBound h+1), ((3^(n+2):ℕ):ℂ)^(-s)*arithmeticResidueSum h (u.val*lambda^(n+2))* unramifiedCubicGaussSeries s (h*(9*(u.val*lambda^(n+2)))) by
                      rw [show arithmeticDirichletSeries s h= ∑'u:Eisˣ,∑n∈Finset.range (ramifiedFrequencyBound h+1),∑'I:OAI.PrimaryIdealUnitReindex.GoodIdeal, ((‖eisEmbedding (ramifiedLower u n I)‖^2:ℝ):ℂ)^(-s)* (eisEmbedding (OAI.CubicJacobiGlobal.symbol (u.val*lambda^(n+2)) (OAI.CompletedGauss.primaryGenerator I.1))* eisEmbedding (OAI.CubicJacobiGlobal.symbol (3*(u.val*lambda^(n+2))) (OAI.CompletedGauss.primaryGenerator I.1))* arithmeticResidueSum h (u.val*lambda^(n+2))*cubicUnitGaussSum h (OAI.CompletedGauss.primaryGenerator I.1)) by
                          rw [show arithmeticDirichletSeries s h= ∑'u:Eisˣ,∑n∈Finset.range (ramifiedFrequencyBound h+1),∑'I:OAI.PrimaryIdealUnitReindex.GoodIdeal, arithmeticDirichletTerm s h (ramifiedLowerMap (u,n,I)).1 by
                              rw [arithmeticDirichletSeries_ramified_reindex s (by linarith) h]
                              apply tsum_congr
                              intro u
                              apply tsum_eq_sum
                              intro n hn
                              have hzero (I:OAI.PrimaryIdealUnitReindex.GoodIdeal) : arithmeticDirichletTerm s h (ramifiedLowerMap (u,n,I)).1=0 :=
                                arithmeticDirichletTerm_ramified_vanish s h hh u _ (by omega)
                                  _ (OAI.CompletedGauss.primaryGenerator_spec I.1 I.2).2 (show ramifiedFrequencyBound h<n+2 by grind)
                              simp only [hzero,tsum_zero]]
                          apply tsum_congr
                          intro u
                          apply Finset.sum_congr rfl
                          intro n hn
                          apply tsum_congr
                          intro I
                          rw [arithmeticDirichletTerm, ite_eq_right (ramifiedLowerMap (u,n,I)).2]
                          congr 1
                          exact arithmeticResidueSum_ramified_split h u _ (by omega)
                            _ (OAI.CompletedGauss.primaryGenerator_spec I.1 I.2).2]
                      apply tsum_congr
                      intro u
                      apply Finset.sum_congr rfl
                      intro n hn
                      rw [unramifiedCubicGaussSeries,←tsum_mul_left]
                      apply tsum_congr
                      intro I
                      rw [eisEmbedding_norm_sq_eq_absNorm_span,Complex.ofReal_natCast,ramifiedLower_span,
                        map_mul,map_pow,ramifiedIdeal_absNorm,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
                      have hp:lambda^2∣OAI.CompletedGauss.primaryGenerator I.1-1:=(OAI.CompletedGauss.primaryGenerator_spec I.1 I.2).2
                      rw [←cubicUnitGaussSum_phase_shift h (u.val*lambda^(n+2)) (OAI.CompletedGauss.primaryGenerator I.1)
                        I.2 hp (ramified_primary_coprime u _ _ hp)]
                      ring]]
              grind [arithmeticResidueSum_eq_explicitRamifiedCoefficient],tsum_fintype]
          congr 1
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro u hu
          rw [←Fin.sum_univ_eq_sum_range]
          rfl]
      rw [mul_div_cancel₀ _ cusp_volume_ne_zero,Finset.sum_mul]
      grind)
  rw [kernelCuspFourier_principal_residue] at he
  apply (eq_div_iff cusp_volume_ne_zero).mpr
  apply mul_right_cancel₀ (cuspWhittakerHeightFactor_center_ne_zero h)
  calc
    _
        = kernelCuspFourier h cubicEisensteinResidue := by
          rw [kernelCuspFourier_principal_residue]
          ring
    _ = _ := by
      rw [kernelCuspFourier_principal_residue,he]
      rw [Finset.sum_mul]
      grind

open CubicJacobiGlobal

lemma arithmeticResidueSum_frequency_cube (h c p:Eis) (hc:c≠0)
    (hlevel: 3 ∣c) (hprimary:lambda^2∣p-1) (hcp:IsCoprime c p) :
    arithmeticResidueSum (h*p^3) c=arithmeticResidueSum h c := by
  have ht:denominatorCondition c p:=⟨hcp,three_dvd_lambda_sq.trans hprimary⟩
  have hb: eisEmbedding (symbol c p) ^3=1:=by
    rw [←map_pow,symbol_cube_of_isCoprime c p hprimary hcp,map_one]
  have h1:=arithmeticResidueSum_frequency_twist h c p hc hlevel ht
  have h2:=arithmeticResidueSum_frequency_twist (h*p) c p hc hlevel ht
  have h3:=arithmeticResidueSum_frequency_twist (h*p*p) c p hc hlevel ht
  rw [show h*p^3=h*p*p*p by ring]
  grind

variable (h p : Eis)

lemma ramified_prime_frequency_not_dvd (hp:Prime p)
    (hprimary:lambda^2∣p-1) (hph:¬p∣h) (u:Eisˣ) (n) :
    ¬p∣h*(9*(u.val*lambda^n)) := by
  intro hd
  rcases hp.dvd_mul.mp hd with hh|hc
  · exact hph hh
  exact hp.not_isUnit ((show IsCoprime (9*(u.val*lambda^n)) p by
      have h3: IsCoprime (3:Eis) p:=(primary_coprime_three p hprimary).symm
      have hram: IsCoprime (u.val*lambda^n) p:=
        (ramified_primary_coprime u n p hprimary).of_mul_left_right
      convert h3.pow_left (m:=2) |>.mul_left hram using 1
      norm_num).symm.isUnit_of_dvd hc)

lemma sourceRayPhase_mul_primary (hprimary:lambda^2∣p-1) :
    ShortDraftTrace.breveE (cuspFrequency (h*p))=
      ShortDraftTrace.breveE (cuspFrequency h) := by
  obtain ⟨d,hd⟩:=three_dvd_lambda_sq.trans hprimary
  rw [show cuspFrequency (h*p)=cuspFrequency h+cuspFrequency h*(3*eisEmbedding d) by
      rw [show p=1+3*d by linear_combination hd,cuspFrequency,cuspFrequency,map_mul,map_add,map_mul,map_one,map_ofNat]
      ring,AddChar.map_add_eq_mul,cuspFrequency_period,mul_one]

end

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

section
variable (h : Eis)

def principalResidueTerm (u:Eisˣ) (n:ℕ)  :=
  (3^(n+2):ℕ) ^(-(4/3:ℂ))*arithmeticResidueSum h (u.val*lambda^(n+2))*
    unramifiedGaussResidue (h*(9*(u.val*lambda^(n+2))))

lemma principalResidueTerm_vanish (hh:h≠0) (u) (n)
    (hn:ramifiedFrequencyBound h<n+2) : principalResidueTerm h u n=0 := by
  simp only [principalResidueTerm,show arithmeticResidueSum h (u.val*lambda^(n+2))=0 by
      by_contra hne
      exact (not_le_of_gt hn) (Nat.le_log_of_pow_le (by decide)
            (ramified_arithmetic_norm_bound h hh u (n+2) (by omega) hne)),mul_zero,zero_mul]

end

lemma principalArithmeticResidue_eq_sum (h:Eis) (hh:h≠0) (N:ℕ)
    (hN:ramifiedFrequencyBound h+1≤N) :
    principalArithmeticResidue h=
      (∑u:Eisˣ,∑n∈Finset.range N,principalResidueTerm h u n)/
        ((9*Real.sqrt 3/2:ℝ):ℂ) := by
  rw [principalArithmeticResidue_eq_ramified_table h hh,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hcoeff (n:ℕ) : explicitRamifiedCoefficient h u (n+2)=
      arithmeticResidueSum h (u.val*lambda^(n+2)):=
    (arithmeticResidueSum_eq_explicitRamifiedCoefficient h u (n+2) (by omega)).symm
  simp only [principalRamifiedWeight,principalRamifiedIndex,hcoeff]
  change ∑n:Fin (ramifiedFrequencyBound h+1),principalResidueTerm h u n.val =_
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono hN)
  grind [principalResidueTerm_vanish]

lemma principalResidueTerm_prime_recurrence (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) (u) (n) :
    principalResidueTerm (h*p^3) u n=
      (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*principalResidueTerm h u n-
      Ideal.absNorm (Ideal.span {p}) ^(-(4/3:ℂ))*primeCubicGauss p hp hprimary 1 (9*h)*
        principalResidueTerm (h*p) u n := by
  let c:=u.val*lambda^(n+2)
  have hc := ramifiedElement_ne_zero u (n+2)
  have hlevel := ramifiedElement_level u (n+2) (by omega)
  have hcp := (ramified_primary_coprime u (n+2) p hprimary).of_mul_left_right
  have hG:=show arithmeticResidueSum h c*primeCubicGauss p hp hprimary 1 (h*(9*c))= arithmeticResidueSum (h*p) c*primeCubicGauss p hp hprimary 1 (9*h) by
      have hA:=arithmeticResidueSum_frequency_twist h c p hc hlevel ⟨hcp,three_dvd_lambda_sq.trans hprimary⟩
      have hG:=cubicUnitGaussSum_frequency_twist (9*h) p c hp.ne_zero hprimary hcp.symm
      rw [←primeCubicGauss_one_eq p hp hprimary,←primeCubicGauss_one_eq p hp hprimary, show 9*h *c=h*(9*c) by ring] at hG
      grind
  change _*arithmeticResidueSum (h*p^3) c*unramifiedGaussResidue (h*p^3 *(9*c))=_
  rw [arithmeticResidueSum_frequency_cube h c p hc hlevel hprimary hcp,show h*p^3 *(9*c)= h*(9*c) *p^3 by ring,
    unramifiedGaussResidue_prime_recurrence p hp hprimary (h*(9*c)) (ramified_prime_frequency_not_dvd h p hp hprimary hph u _)]
  change _=(1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*
    (((3^(n+2):ℕ):ℂ)^(-(4/3))*arithmeticResidueSum h c*unramifiedGaussResidue (h*(9*c)))-
    (Ideal.absNorm (Ideal.span {p}):ℂ)^(-(4/3))*primeCubicGauss p hp hprimary 1 (9*h)*
    (((3^(n+2):ℕ):ℂ)^(-(4/3))*arithmeticResidueSum (h*p) c*unramifiedGaussResidue (h*p *(9*c)))
  grind
