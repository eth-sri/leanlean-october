module

public import OAI.NumberTheory.DirichletL.Eisenstein.RamifiedSixBranches

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

section

open scoped MatrixGroups InnerProductSpace

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}

section
variable (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g) (hH : H≤CubicKubota.levelThree) (hJ : J≤CubicKubota.levelThree) (F : IntegralQuotientL2 H)

lemma integralConjugatePullback_inverse_left :
    integralConjugatePullback e g he hH hJ
      (integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F)=F := by
  apply Lp.ext
  filter_upwards [integralConjugatePullback_ae e g he hH hJ
    (integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F), (integralConjugateMap_measurePreserving e g he hH hJ).quasiMeasurePreserving.ae_eq_comp (integralConjugatePullback_ae e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F)]
    with q hq hqi
  dsimp only [Function.comp_def] at hqi
  rw [hq,hqi,integralConjugateMap_inverse]

lemma integralConjugatePullback_pairing (G : IntegralQuotientL2 J) :
    ⟪F,integralConjugatePullback e g he hH hJ G⟫_ℂ=
      ⟪integralConjugatePullback e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) hJ hH F,G⟫_ℂ := by
  calc
    _ = _ := by
        rw [integralConjugatePullback_inverse_left]
    _ = _ := LinearIsometry.inner_map_map _ _ _

end

theorem kernelCorrespondenceL2_pairing
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e) (g) (he : IntegralCoverIntertwines e g)
    (F G) :
    ⟪F,kernelCorrespondenceL2 hHK hJK e g he G⟫_ℂ=
      ⟪kernelCorrespondenceL2 hJK hHK e.symm g⁻¹ (integralCoverIntertwines_inverse e g he) F,G⟫_ℂ := by
  change ⟪F,integralCoverTrace hHK globalKubotaKernel_le_levelThree
    (integralConjugatePullback e g he (hHK.trans globalKubotaKernel_le_levelThree)
      (hJK.trans globalKubotaKernel_le_levelThree)
      (integralCoverPullback hJK globalKubotaKernel_le_levelThree G))⟫_ℂ=_
  rw [integralCoverTrace_pairing,integralConjugatePullback_pairing]
  exact (ContinuousLinearMap.adjoint_inner_left
    (integralCoverPullback hJK globalKubotaKernel_le_levelThree) G _).symm

end

lemma continuous_period_integral {X } [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    (f:X→ℂ→ℂ) (hf:Continuous f.uncurry) :
    Continuous (fun x=>∫z in periodDomain,f x z) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨U,hUc,hUn⟩:=exists_compact_mem_nhds x0
  let radius:ℝ:=∑i,‖periodBasis i‖
  obtain ⟨C,hC⟩:=(hUc.prod (isCompact_closedBall (0:ℂ) radius)).bddAbove_image hf.norm.continuousOn
  apply continuousAt_of_dominated
  · filter_upwards with x using (show Continuous (f x) from hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hUn] with x hx
    filter_upwards [ae_restrict_mem periodDomain_measurable] with z hz
    apply hC
    exact ⟨(x,z),⟨hx,by simpa only [Metric.mem_closedBall,dist_zero_right,radius] using norm_mem_periodDomain z hz⟩,rfl⟩
  · let:=periodDomain_finiteMeasure
    exact integrable_const C
  · filter_upwards with z using (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

section
variable (f : HyperbolicSpace→ℂ)

def continuousCuspSlice (freq) (v) :=
  (∫z in periodDomain,f (cuspCoordinateLift (v,z))*ShortDraftTrace.breveE (-freq*z))/ v ^3

section
variable (hf : Continuous f) (freq : ℂ)
include hf

lemma continuousCuspSlice_continuousOn (a b) (ha:0<a) :
    ContinuousOn (continuousCuspSlice f freq) (Set.Icc a b) := by
  let coord: ℝ × ℂ →UpperCoordinates:=fun q=>⟨(q.2,max a q.1),ha.trans_le (le_max_left _ _)⟩
  exact (show ContinuousOn (fun v=>∫z in periodDomain,f _* ShortDraftTrace.breveE (-freq*z)) (Set.Icc a b) by
      apply (continuous_period_integral (fun v z=>f (upperPoint z (max a v) (ha.trans_le (le_max_left _ _)))*
              ShortDraftTrace.breveE (-freq*z)) ((hf.comp (continuous_upperCoordinates.comp (show Continuous coord by fun_prop))).mul (by
                  change Continuous (fun q:(ℝ × ℂ)=>Complex.exp (2*Real.pi*Complex.I*(-freq*q.2 +starRingEnd ℂ (-freq*q.2))))
                  fun_prop))).continuousOn.congr
      intro v hv
      simp only [max_eq_right hv.1,cuspCoordinateLift_positive v _ (ha.trans_le hv.1)]).div (Complex.continuous_ofReal.pow 3).continuousOn
    (fun v hv=>pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (ha.trans_le hv.1).ne'))

theorem continuousCuspSlice_eq_of_tests (g)
    (hg:∀a b,0<a→ContinuousOn g (Set.Icc a b))
    (ht:∀a b:ℝ,∀_ha:0<a,∀ρ:BoundedContinuousFunction ℝ ℂ,
      ∫w in cuspPeriodStrip a b,f w*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume =
        ∫v in Set.Icc a b,ρ v*g v) (v) (hv:0<v) :
    continuousCuspSlice f freq v=g v := by
  have ha := half_pos hv
  exact Measure.eqOn_Icc_of_ae_eq volume (show v/2≠2*v by linarith) (by
      apply interval_ae_eq_of_boundedContinuous_height_tests (v/2) (2*v) _ _
        (by
            let g:HyperbolicSpace→ℂ:=fun w=>f w*arbitraryCuspWeightedPhase 1 freq w
            have hg:Continuous g:=hf.mul (arbitraryCuspWeightedPhase_continuous 1 freq)
            have hi:=cuspCoordinateLift_weighted_integrable_of_pos (v / 2) (2 * v) ha g hg
            rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
            apply hi.integral_prod_left.congr
            filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
            have hp:0<v:=ha.trans_le hv.1
            rw [integral_div,continuousCuspSlice]
            apply congrArg (fun c:ℂ=>c/v^3)
            apply integral_congr_ae
            exact Eventually.of_forall (fun z=>by
              dsimp only [g]
              rw [arbitraryCuspWeightedPhase,cuspCoordinateLift_positive v z hp,
                hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
              simp)) ((hg _ _ ha).integrableOn_Icc)
      intro ρ
      rw [← show ∫w in cuspPeriodStrip (v / 2) (2 * v),f w*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume = ∫v in Set.Icc (v / 2) (2 * v),ρ v*continuousCuspSlice f freq v by
          have hg:Continuous (fun w=>f w*arbitraryCuspWeightedPhase ρ freq w):=
            hf.mul (arbitraryCuspWeightedPhase_continuous ρ freq)
          rw [cuspPeriodStrip_integral_coordinates_of_pos (v / 2) (2 * v) ha _ hg.aestronglyMeasurable
            (cuspCoordinateLift_weighted_integrable_of_pos (v / 2) (2 * v) ha _ hg)]
          apply setIntegral_congr_fun measurableSet_Icc
          intro v hv
          dsimp only
          rw [continuousCuspSlice,←mul_div_assoc]
          congr 1
          rw [←integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall (fun z=>by
            dsimp only
            rw [arbitraryCuspWeightedPhase,cuspCoordinateLift_positive v z (ha.trans_le hv.1),
              hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
            ring)]
      exact ht _ _ ha ρ)
    (continuousCuspSlice_continuousOn f hf freq _ _ ha) (hg _ _ ha)
      (by grind)

end

end

theorem ramifiedSource_fourier_all_heights (side) (h:Eis)
    (hf: 3 ∣h-onceCuspScale (ramifiedCuspScaleUnit side))
    (v) (hv:0<v) :
    ∫z in periodDomain,ramifiedSourceFunction (ramifiedCuspRoot side) (upperPoint z v hv)*
      ShortDraftTrace.breveE (-ninthCuspFrequency h*z) =
      ramifiedArithmeticResidue side h hf* v ^(2/3:ℂ)*
        sourceFourierKernel (4/3) (ninthCuspFrequency h*v) := by
  let R:=ramifiedArithmeticResidue side h hf
  let g:ℝ→ℂ:=fun v=>R*(v:ℂ)^(-(4/3:ℂ)-1)*
    sourceFourierKernel (4/3) (ninthCuspFrequency h*v)
  have he:=continuousCuspSlice_eq_of_tests
    _ (ramifiedSourceFunction_continuous _)
    _ g (by
        intro a b ha x hx
        exact ((continuousAt_const.mul
          (Complex.continuousAt_ofReal_cpow_const x (-(4/3)-1) (Or.inr (ha.trans_le hx.1).ne'))).mul
            ((sourceFourierKernel_continuous_freq (4/3) (by norm_num)).continuousAt.comp
              ((Complex.continuous_ofReal.const_mul (ninthCuspFrequency h)).continuousAt))).continuousWithinAt) (by
                  intro a b ha ρ
                  rw [show ∫w in cuspPeriodStrip a b, ramifiedSourceFunction (ramifiedCuspRoot side:Eis) w* arbitraryCuspWeightedPhase ρ (ninthCuspFrequency h) w∂hyperbolicVolume = ramifiedArithmeticResidue side h hf* arbitraryIntervalWhittaker a b ρ (ninthCuspFrequency h) (4/3) by
                      unfold ramifiedSourceFunction
                      rw [←sourceArbitraryHeightFourier_residue_integral
                        (integralComplexMatrix (lowerCuspMatrix (ramifiedCuspRoot side))) a b ha ρ (ninthCuspFrequency h)]
                      let M:=integralComplexMatrix (lowerCuspMatrix (ramifiedCuspRoot side:Eis))
                      let coeff:RamifiedSixBranch→ℂ→ℂ:=fun i s=>
                        ramifiedSixWeight side h hf i s*arbitraryIntervalWhittaker a b ρ (ninthCuspFrequency h) s
                      refine (finite_unramified_residue (ramifiedSixIndex side h hf) coeff (fun i s hs=>
                            (show AnalyticAt ℂ (ramifiedSixWeight side h hf i) s by
                                rcases i with i|i
                                · exact analyticAt_const
                                rcases i with i|i
                                · exact analyticAt_const
                                rcases i with i|i
                                · exact analyticAt_const
                                unfold ramifiedSixWeight
                                dsimp only
                                split_ifs
                                · apply analyticAt_const.mul
                                  apply AnalyticAt.mul _ analyticAt_const
                                  apply analyticAt_const.mul
                                  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
                                  exact Eventually.of_forall (fun z=>(differentiableAt_id.neg).const_cpow (Or.inl (by norm_num)))
                                · exact analyticAt_const).mul
                              (by
                                  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
                                  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
                                  exact cuspWeightedWhittakerInterval_differentiableAt ρ a b ha (OAI.CubicEisenstein.ninthCuspFrequency h) w hw))
                            (sourceArbitraryHeightFamily M a b ha ρ (ninthCuspFrequency h))
                            (sourceArbitraryHeightFourier M a b ha ρ (ninthCuspFrequency h) cubicEisensteinResidue)
                            (sourceArbitraryHeightFamily_analyticAt M a b ha ρ (ninthCuspFrequency h))
                            (sourceArbitraryHeightFamily_residue_limit M a b ha ρ (ninthCuspFrequency h)) (by
                              intro s hs hi
                              rw [sourceArbitraryHeightFamily_initial M a b ha ρ (ninthCuspFrequency h) s hs hi,
                                show ∫w in cuspPeriodStrip a b,OAI.CubicKubota.sourceEisenstein s (integralComplexMatrix (lowerCuspMatrix (ramifiedCuspRoot side:Eis))•w)* arbitraryCuspWeightedPhase ρ (ninthCuspFrequency h) w∂hyperbolicVolume = ramifiedCuspGaussSeries side h hf s*arbitraryIntervalWhittaker a b ρ (ninthCuspFrequency h) s by
                                    have hs : 2<s.re := (by linarith)
                                    let M:=integralComplexMatrix (lowerCuspMatrix (ramifiedCuspRoot side))
                                    let g:HyperbolicSpace→ℂ:=fun w=>OAI.CubicKubota.sourceEisenstein s (M•w)*
                                      arbitraryCuspWeightedPhase ρ (ninthCuspFrequency h) w
                                    have hg:Continuous g:=((sourceProjection_continuous _ (hyperbolicEisenstein_continuous s hs)).comp
                                      (continuous_hyperbolic_action M)).mul (arbitraryCuspWeightedPhase_continuous ρ _)
                                    rw [cuspPeriodStrip_integral_coordinates_of_pos a b ha g hg.aestronglyMeasurable
                                      (cuspCoordinateLift_weighted_integrable_of_pos a b ha g hg), arbitraryIntervalWhittaker,←integral_const_mul]
                                    apply setIntegral_congr_fun measurableSet_Icc
                                    intro v hv
                                    have hv0 := ha.trans_le hv.1
                                    have hinner: ∫z in periodDomain,g (cuspCoordinateLift (v,z)) =
                                        ρ v*(v^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v))*
                                          ramifiedCuspGaussSeries side h hf s:=by
                                      simp only [g,cuspCoordinateLift_positive v _ hv0,arbitraryCuspWeightedPhase,
                                        hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
                                      have he (z:ℂ):OAI.CubicKubota.sourceEisenstein s (M•upperPoint z v hv0)*
                                          (ρ v*ShortDraftTrace.breveE (-ninthCuspFrequency h*z))=
                                        ρ v*(OAI.CubicKubota.sourceEisenstein s (M•upperPoint z v hv0)*
                                          ShortDraftTrace.breveE (-ninthCuspFrequency h*z)):=by ring
                                      simp_rw [he]
                                      rw [integral_const_mul, show ∫z in periodDomain,OAI.CubicKubota.sourceEisenstein s (integralComplexMatrix (lowerCuspMatrix (ramifiedCuspRoot side:Eis)) • upperPoint z v hv0)* ShortDraftTrace.breveE (-ninthCuspFrequency h*z) = (v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v) *ramifiedCuspGaussSeries side h hf s by
                                          let t:=ramifiedCuspRoot side
                                          let shift:=eisEmbedding (↑t⁻¹:Eis)
                                          let arch:=(v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v)
                                          let f0:ℂ→ℂ:=fun z=>eisenstein (integralComplexMatrix (lowerCuspMatrix (t:Eis))*upperSection z v hv0) s*
                                            ShortDraftTrace.breveE (-ninthCuspFrequency h*z)
                                          let f1:ℂ→ℂ:=fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal (-t))*
                                            integralComplexMatrix (lowerCuspMatrix (-(t:Eis)))*upperSection (z+shift) v hv0) s*
                                              ShortDraftTrace.breveE (-ninthCuspFrequency h*z)
                                          let f2:ℂ→ℂ:=fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal (-t))*
                                            integralComplexMatrix (lowerCuspMatrix 1)*upperSection (z+shift) v hv0) s*
                                              ShortDraftTrace.breveE (-ninthCuspFrequency h*z)
                                          let f3:ℂ→ℂ:=fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal (-t))*
                                            integralComplexMatrix (lowerCuspMatrix (onceCuspScale (ramifiedCuspScaleUnit side)))*upperSection (z+shift) v hv0) s*
                                              ShortDraftTrace.breveE (-ninthCuspFrequency h*z)
                                          have hi0:IntegrableOn f0 periodDomain:=by
                                            simpa only [f0,add_zero] using integrable_fixed_left_Eisenstein_fourier
                                              (integralComplexMatrix (lowerCuspMatrix (t:Eis))) v hv0 s hs 0 (ninthCuspFrequency h)
                                          have hi1:IntegrableOn f1 periodDomain:=integrable_fixed_left_Eisenstein_fourier _ v hv0 s hs shift _
                                          have hi2:IntegrableOn f2 periodDomain:=integrable_fixed_left_Eisenstein_fourier _ v hv0 s hs shift _
                                          have hi3:IntegrableOn f3 periodDomain:=integrable_fixed_left_Eisenstein_fourier _ v hv0 s hs shift _
                                          have hr1 := show (↑(- ramifiedCuspRoot side)⁻¹:Eis)^2* -(ramifiedCuspRoot side:Eis) = - OAI.ActualEisensteinCubic.omega^ ramifiedCuspOppositeIndex side by
                                              rw [ramifiedCusp_neg_inv_square,ramifiedCuspRoot_val]
                                              cases side
                                              · simp [ramifiedCuspDirectIndex,ramifiedCuspOppositeIndex,pow_two]
                                              · simp only [ramifiedCuspDirectIndex,ramifiedCuspOppositeIndex,ite_true,pow_one]
                                                grind [ramified_omega_four]
                                          have hr2:(↑(-t)⁻¹:Eis)^2*((1:Eisˣ):Eis)=OAI.ActualEisensteinCubic.omega^ ramifiedCuspDirectIndex side :=by
                                            rw [Units.val_one,mul_one,ramifiedCusp_neg_inv_square,ramifiedCuspRoot_val]
                                          have hb2:(3:Eis)∣h+ramifiedAffineParameter (ramifiedCuspDirectIndex side) 0*((1:Eisˣ):Eis):=by
                                            simpa using by
                                                convert dvd_add hf (show (3:Eis)∣onceCuspScale (ramifiedCuspScaleUnit side)+ ramifiedAffineParameter (ramifiedCuspDirectIndex side) 0 by
                                                    cases side
                                                    · refine ⟨-OAI.ActualEisensteinCubic.omega^2,?_⟩
                                                      simp [ramifiedCuspScaleUnit,ramifiedCuspDirectIndex,onceCuspScale,Units.val_neg,
                                                        ramifiedOmegaUnit_val,ramifiedAffineParameter,Nat.cast_one,one_mul,sub_zero,
                                                        ramifiedTraceLambda]
                                                      linear_combination ramified_omega_relation
                                                    · refine ⟨-OAI.ActualEisensteinCubic.omega^2,?_⟩
                                                      simp only [ramifiedCuspScaleUnit,ramifiedCuspDirectIndex,ite_true,onceCuspScale,Units.val_pow_eq_pow_val,
                                                        ramifiedOmegaUnit_val,ramifiedAffineParameter,Nat.cast_ofNat,Nat.cast_zero,sub_zero,
                                                        ramifiedTraceLambda]
                                                      linear_combination (2*OAI.ActualEisensteinCubic.omega+2)*ramified_omega_relation) using 1
                                                ring
                                          rw [show ∫z in periodDomain,OAI.CubicKubota.sourceEisenstein s (integralComplexMatrix (lowerCuspMatrix (t:Eis)) • upperPoint z v hv0)*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) = (4:ℂ)⁻¹*((∫z in periodDomain,f0 z)+(∫z in periodDomain,f1 z)+ (∫z in periodDomain,f2 z)+ ∫z in periodDomain,f3 z) by
                                              calc
                                                _ = ∫z in periodDomain,(4:ℂ)⁻¹*(f0 z+f1 z+f2 z+f3 z) := by
                                                  apply integral_congr_ae
                                                  exact Filter.Eventually.of_forall (fun z=>by
                                                    dsimp only
                                                    rw [sourceEisenstein_primitive_lower_four t _
                                                      (show (ramifiedCuspRoot side:Eis)^2+(ramifiedCuspRoot side:Eis)+1=0 by
                                                          cases side
                                                          · simpa [ramifiedCuspRoot,ramifiedOmegaUnit_val] using ramified_omega_relation
                                                          · simp only [ramifiedCuspRoot,ite_true,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,←pow_mul]
                                                            rw [show 2*2=4 from rfl,ramified_omega_four]
                                                            linear_combination ramified_omega_relation) (show -(ramifiedCuspRoot side:Eis)*(1+2*(ramifiedCuspRoot side:Eis))=onceCuspScale (ramifiedCuspScaleUnit side) by
                                                          cases side
                                                          · simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedTraceLambda,ramifiedOmegaUnit_val]
                                                          · simp only [ramifiedCuspRoot,ramifiedCuspScaleUnit,ite_true,onceCuspScale,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,
                                                              ramifiedTraceLambda]
                                                            linear_combination -(2*OAI.ActualEisensteinCubic.omega^2)*ramified_omega_relation)]
                                                    ring)
                                                _ = _ := by
                                                  rw [integral_const_mul, integral_add (f:=fun z=>f0 z+f1 z+f2 z) (g:=f3) ((hi0.add hi1).add hi2) hi3,
                                                    integral_add (f:=fun z=>f0 z+f1 z) (g:=f2) (hi0.add hi1) hi2,
                                                    integral_add (f:=f0) (g:=f1) hi0 hi1],show ∫z in periodDomain,f0 z =arch*unitCuspGaussSeries 1 t h s by
                                              simpa only [unitCuspDiagonal_one,map_one,one_mul,f0,arch] using
                                                unitCusp_eisenstein_fourier_base 1 t (ramifiedCuspDirectIndex side) h (Or.inl (by simpa [t] using ramifiedCuspRoot_val side))
                                                  (by
                                                      convert dvd_add hf (show (3:Eis)∣onceCuspScale (ramifiedCuspScaleUnit side)+ ramifiedAffineParameter (ramifiedCuspDirectIndex side) 0*(ramifiedCuspRoot side:Eis) by
                                                          cases side
                                                          · refine ⟨0,?_⟩
                                                            simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspDirectIndex,
                                                              ramifiedAffineParameter,ramifiedOmegaUnit_val]
                                                            ring
                                                          · refine ⟨ramifiedTraceLambda*OAI.ActualEisensteinCubic.omega^2,?_⟩
                                                            simp [ramifiedCuspRoot,ramifiedCuspScaleUnit,onceCuspScale,ramifiedCuspDirectIndex,
                                                              ramifiedAffineParameter,ramifiedOmegaUnit_val]
                                                            ring) using 1
                                                      ring) v hv0 s hs,show ∫z in periodDomain,f1 z =ShortDraftTrace.breveE (ninthCuspFrequency h*shift)* (arch*unitCuspGaussSeries (-t) (-t) h s) by
                                              have he:=diagonal_unit_fourier_shift (-t) (-t) (ramifiedCuspOppositeIndex side) h (Or.inr hr1)
                                                (ramifiedCusp_opposite_base side h hf) v hv0 s shift
                                              rw [unitCusp_eisenstein_fourier_base (-t) (-t) (ramifiedCuspOppositeIndex side) h (Or.inr hr1)
                                                  (ramifiedCusp_opposite_base side h hf) v hv0 s hs] at he
                                              omega,show ∫z in periodDomain,f2 z =ShortDraftTrace.breveE (ninthCuspFrequency h*shift)* (arch*unitCuspGaussSeries (-t) 1 h s) by
                                              have he:=diagonal_unit_fourier_shift (-t) 1 (ramifiedCuspDirectIndex side) h (Or.inl hr2)
                                                hb2 v hv0 s shift
                                              rw [unitCusp_eisenstein_fourier_base (-t) 1 (ramifiedCuspDirectIndex side) h (Or.inl hr2)
                                                  hb2 v hv0 s hs] at he
                                              omega,show ∫z in periodDomain,f3 z =ShortDraftTrace.breveE (ninthCuspFrequency h*shift)* (arch*onceCuspGaussSeries (-t) (ramifiedCuspScaleUnit side) h hf s) by
                                              dsimp only [f3]
                                              rw [period_integral_twisted_translation
                                                  (fun z=>eisenstein (integralComplexMatrix (unitCuspDiagonal (-t))*integralComplexMatrix (lowerCuspMatrix (onceCuspScale (ramifiedCuspScaleUnit side)))*upperSection z v hv0) s)
                                                  _ (by
                                                      intro m z
                                                      rw [diagonal_once_block_expansion (-t) (ramifiedCuspScaleUnit side) _ v hv0 s hs,diagonal_once_block_expansion (-t) (ramifiedCuspScaleUnit side) _ v hv0 s hs,
                                                        Finset.sum_mul,Finset.sum_mul]
                                                      apply Finset.sum_congr rfl
                                                      intro l hl
                                                      exact affineCuspBlock_weighted_periodic h _
                                                        _ (onceCuspRayIndex (-t) (ramifiedCuspScaleUnit side) l).val 1
                                                          (mul_ne_zero (onceCusp_scale_ne_zero (ramifiedCuspScaleUnit side)) (pow_ne_zero _ (OAI.ActualEisensteinCubic.omega_primitive.isUnit (by decide)).ne_zero))
                                                          (by simpa  using onceCuspRayIndex_spec (-t) (ramifiedCuspScaleUnit side) l)
                                                          (onceCusp_period_congruence (ramifiedCuspScaleUnit side) l h _ hf) v s m z) shift,
                                                show ∫z in periodDomain,eisenstein (integralComplexMatrix (unitCuspDiagonal (-t))* integralComplexMatrix (lowerCuspMatrix (onceCuspScale (ramifiedCuspScaleUnit side)))*upperSection z v hv0) s* ShortDraftTrace.breveE (-ninthCuspFrequency h*z) = (v:ℂ)^(2-s)*sourceFourierKernel s (ninthCuspFrequency h*v) *onceCuspGaussSeries (-t) (ramifiedCuspScaleUnit side) h hf s by
                                                    rw [diagonal_once_eisenstein_fourier (-t) (ramifiedCuspScaleUnit side) (fun l=>(onceCuspRayIndex (-t) (ramifiedCuspScaleUnit side) l).val) h
                                                      (onceCuspFrequencyQuotient (ramifiedCuspScaleUnit side) h hf) (onceCuspRayIndex_spec (-t) (ramifiedCuspScaleUnit side))
                                                        (onceCuspFrequencyQuotient_spec (ramifiedCuspScaleUnit side) h hf)
                                                          (fun l=>onceCusp_period_congruence (ramifiedCuspScaleUnit side) l h _ hf) v hv0 s hs,
                                                      onceCuspGaussSeries,Finset.mul_sum]
                                                    grind]]
                                          dsimp only [ramifiedCuspGaussSeries,arch,shift,t]
                                          ring]
                                      ring
                                    have hp:(v:ℂ)^(-s-1)=v^(2-s)/v^3:=by
                                      rw [show -s-1= 2-s -3 by ring,Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hv0.ne')]
                                      simp
                                    grind,
                                ramifiedCuspGaussSeries_eq_six,Finset.sum_mul]
                              grind)).trans ?_
                      rw [ramifiedArithmeticResidue,Finset.sum_mul]
                      grind,
                    arbitraryIntervalWhittaker,←integral_const_mul]
                  grind) v hv
  have hvn:(v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hv.ne'
  dsimp only [continuousCuspSlice,g,R] at he
  simp only [cuspCoordinateLift_positive v _ hv,show (v:ℂ)^(-(4/3:ℂ)-1)=(v:ℂ)^(2/3:ℂ)/(v:ℂ)^3 by
      rw [show -(4/3)-1=(2/3:ℂ)-3 by ring,Complex.cpow_sub _ _ hvn]
      simp] at he
  grind

theorem continuous_fourier_bessel_subexponential (f:ℝ→ℂ→ℂ) (c:Eis→ℂ)
    (hf:∀v:ℝ,0<v→Continuous (f v))
    (hfour:∀v:ℝ,∀_hv:0<v,∀h:Eis,h≠0→
      ∫z in periodDomain,f v z*ShortDraftTrace.breveE (-cuspFrequency h*z) =
        (9*Real.sqrt 3/2:ℝ) *c h* v *
          schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v))
    (ε) (hε:0<ε) :
    ∃C:ℝ,0≤C∧∀h:Eis,h≠0→‖c h‖≤C*Real.exp (ε*‖cuspFrequency h‖) := by
  let v:ℝ:=ε/(9*Real.pi)
  have hv:0<v:=by positivity
  let area:ℂ:=(9*Real.sqrt 3/2:ℝ)
  obtain ⟨B,hB,hbound⟩:=show ∃C:ℝ,0≤C∧∀freq:ℂ,‖∫z in periodDomain,(f v) z*ShortDraftTrace.breveE (-freq*z)‖≤C by
      let radius:ℝ:=∑i,‖periodBasis i‖
      obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) radius).bddAbove_image (hf v hv).norm.continuousOn
      refine ⟨max 0 B*(volume.restrict periodDomain).real Set.univ,mul_nonneg (le_max_left _ _) measureReal_nonneg,?_⟩
      intro freq
      let:=periodDomain_finiteMeasure
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ae_restrict_mem periodDomain_measurable] with z hz
      rw [norm_mul,breveE_norm,mul_one]
      apply le_trans _ (le_max_right _ _)
      exact hB ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right,radius] using norm_mem_periodDomain z hz,rfl⟩
  let D:ℝ:=‖area‖*v*cubicBesselLowerConstant
  have hD := mul_pos (mul_pos (show 0<‖area‖ from norm_pos_iff.mpr cusp_volume_ne_zero) hv) cubicBesselLowerConstant_pos
  refine ⟨B/D,div_nonneg hB hD.le,?_⟩
  intro h hh
  have hb:=hbound (cuspFrequency h)
  rw [hfour v hv h hh,norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg hv.le] at hb
  have hm:‖c h‖*(D*Real.exp (-(ε*‖cuspFrequency h‖)))≤B:=by
    calc
      _ = _ := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show cubicBesselLowerConstant*Real.exp (-(ε*‖cuspFrequency h‖))≤ ‖schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)‖ by
            have hb:=(schlafliBesselK_cubic_lower (4*Real.pi*‖cuspFrequency h‖*v) (by
                have hr:=norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)
                positivity)).trans (Complex.re_le_norm _)
            grind) (by positivity)
      _ ≤ B := hb
  apply (le_div_iff₀ (mul_pos hD (Real.exp_pos _))).mpr at hm
  calc
    _ ≤ B/(D*Real.exp (-(ε*‖cuspFrequency h‖))) := hm
    _ = B/D *Real.exp (ε*‖cuspFrequency h‖) := by rw [Real.exp_neg];field_simp

theorem continuous_periodic_eq_bessel (c:SubexponentialBesselCoefficients)
    (f) (hf:Continuous f) (v) (hv:0<v)
    (hp:∀n:Eis,∀z:ℂ,f (z+3*ConcreteTraceCRT.eisEmbedding n)=f z)
    (hfour:∀h:Eis, ∫z in periodDomain,f z*ShortDraftTrace.breveE (-cuspFrequency h*z) =
      (9*Real.sqrt 3/2:ℝ) *c.amplitude v h) :
    ∀z:ℂ,f z=c.fullFunction 0 (upperPoint z v hv) := by
  have hc:=c.fullFunction_height_continuous 0 v hv
  exact congrFun (Measure.eq_of_ae_eq (ae_eq_of_periodDomain_eq f _ hp (fun n z=>c.fullFunction_period 0 v hv z n) (by
          apply periodDomain_L2_ext _ _ (periodDomain_memLp_of_continuous f hf)
            (periodDomain_memLp_of_continuous _ hc)
          intro h
          rw [hfour,c.fullFunction_fourier]
          by_cases hh:h=0
          · simp [hh,SubexponentialBesselCoefficients.amplitude]
          grind)) hf hc)

section
variable (h : Eis)

lemma ninthCuspFrequency_three :
    3*ninthCuspFrequency h=cuspFrequency h := by
  unfold ninthCuspFrequency cuspFrequency
  ring

lemma sourceFourierKernel_cubic_amplitude (hh:h≠0) (v:ℝ) (hv:0<v) :
    v ^(2/3:ℂ)*sourceFourierKernel (4/3) (cuspFrequency h*v)=
      cubicBesselNormalizer h* v *schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v) := by
  have hvn:(v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hv.ne'
  have hp:(v:ℂ)^(-(4/3:ℂ)-1)=(v:ℂ)^(2/3:ℂ)/(v:ℂ)^3:=by
    rw [show -(4/3)-1=(2/3:ℂ)-3 by ring,Complex.cpow_sub _ _ hvn]
    simp
  have he:=sourceFourierKernel_cubic_height h hh v hv
  grind

end

section
variable (side : Bool)

def ramifiedScaledRow (v) (z) :=
  ramifiedSourceFunction (ramifiedCuspRoot side) (cuspCoordinateLift (3*v,3*z))

def ramifiedBesselValue (h:Eis) :=
  if hf: 3 ∣h-onceCuspScale (ramifiedCuspScaleUnit side) then
    3 ^(2/3:ℂ)*cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf/
      (9*Real.sqrt 3/2:ℝ)
  else 0

section
variable (v : ℝ) (hv : 0<v)
include hv

lemma ramifiedScaledRow_continuous :
    Continuous (ramifiedScaledRow side v) := by
  have hp:0<3*v:=by positivity
  rw [show ramifiedScaledRow side v= fun z=>ramifiedSourceFunction (ramifiedCuspRoot side) (upperPoint (3*z) (3*v) hp) by
      funext z
      exact congrArg (ramifiedSourceFunction (ramifiedCuspRoot side)) (cuspCoordinateLift_positive (3*v) (3*z) hp)]
  exact (ramifiedSource_height_continuous side (3*v) hp).comp (continuous_const.mul continuous_id)

lemma ramifiedScaledRow_fourier (h:Eis) :
    ∫z in periodDomain,ramifiedScaledRow side v z*ShortDraftTrace.breveE (-cuspFrequency h*z) =
      (9*Real.sqrt 3/2:ℝ) * if h=0 then 0 else ramifiedBesselValue side h* v *
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v) := by
  by_cases hh:h=0
  · subst h
    simp only [cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,AddChar.map_zero_eq_one,
      mul_one]
    simpa  using by
        have hp:0<3*v:=by positivity
        simp only [ramifiedScaledRow,cuspCoordinateLift_positive (3*v) _ hp]
        cases side
        · simpa [ramifiedCuspRoot,ramifiedOmegaUnit_val] using ramifiedSource_zero_mode10 (3*v) hp
        · simpa [ramifiedCuspRoot,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val] using ramifiedSource_zero_mode19 (3*v) hp
  have hp:0<3*v:=by positivity
  rw [ite_eq_right hh]
  simp only [ramifiedScaledRow,cuspCoordinateLift_positive (3*v) _ hp]
  by_cases hf:3∣h-onceCuspScale (ramifiedCuspScaleUnit side)
  · rw [show ∫z in periodDomain,ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint (3*z) (3*v) hp)*ShortDraftTrace.breveE (-cuspFrequency h*z) = ∫z in periodDomain,ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint z (3*v) hp)*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) by
      have he (z : ℂ) : -ninthCuspFrequency h*(3*z)= -cuspFrequency h*z := by
        rw [ninthCuspFrequency]
        ring
      simpa only [map_ofNat,he] using period_integral_eisenstein_mul
            (fun z=>ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint z (3*v) hp)*
              ShortDraftTrace.breveE (-ninthCuspFrequency h*z))
            ((ramifiedSource_height_continuous side (3*v) hp).mul (by
                change Continuous (fun z=>Complex.exp (2*Real.pi*Complex.I*
                  (-ninthCuspFrequency h*z +starRingEnd ℂ (-ninthCuspFrequency h*z))))
                fun_prop)).measurable
            (ramifiedSource_active_weighted_periodic side h hf (3*v) hp) (3:Eis) (by norm_num),
      ramifiedSource_fourier_all_heights side h hf _ hp,
      ramifiedBesselValue,dite_eq_left hf,mul_assoc, show ((3*v:ℝ):ℂ)^(2/3:ℂ)*sourceFourierKernel (4/3) (ninthCuspFrequency h*(3*v:ℝ))= (3:ℂ)^(2/3:ℂ)*cubicBesselNormalizer h*(v:ℂ)* schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v) by
          have hfreq:ninthCuspFrequency h*(3*v:ℝ)=cuspFrequency h*v:=by
            push_cast
            rw [←ninthCuspFrequency_three]
            ring
          have hp:(3*v:ℝ)^(2/3:ℂ)=(3:ℂ)^(2/3:ℂ)*(v:ℂ)^(2/3:ℂ):=by
            simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
              Complex.mul_cpow_ofReal_nonneg (a:=3) (b:=v) (by norm_num) hv.le (2/3:ℂ)
          grind [sourceFourierKernel_cubic_amplitude]]
    field_simp [cusp_volume_ne_zero]

  · rw [show ∫z in periodDomain,ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint (3*z) (3*v) hp)*ShortDraftTrace.breveE (-cuspFrequency h*z) =0 by
      let χ := affinePeriodChar (3:Eis) (by norm_num) (ramifiedCuspShiftNumerator side-h)
      have hex : ∃x : Eis⧸Ideal.span {(3:Eis)},χ x≠1 := by
        by_contra he
        push Not at he
        apply show χ≠1 by
            intro he
            exact hf ((ramifiedCuspShift_support side h).mp
              ((affinePeriodChar_eq_one (3:Eis) (by norm_num) _).mp he))
        ext x
        simpa  using he x
      obtain ⟨x,hx⟩ := hex
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      apply periodic_integral_zero_of_eigen_translation _ (ramifiedScaledMode_periodic side h (3*v) hp)
        (eisEmbedding y) (χ (Ideal.Quotient.mk (Ideal.span {(3:Eis)}) y)) hx
      intro z
      simpa only [add_comm] using ramifiedScaledMode_shift side h y (3*v) hp z,
      ramifiedBesselValue,dite_eq_right hf]
    ring

end

lemma ramifiedBesselValue_subexponential (ε) (hε:0<ε) :
    ∃C,0≤C∧∀h,h≠0→‖ramifiedBesselValue side h‖≤C*Real.exp (ε*‖cuspFrequency h‖) := by
  apply continuous_fourier_bessel_subexponential _ _
    (ramifiedScaledRow_continuous side) _ ε hε
  grind [ramifiedScaledRow_fourier]

def ramifiedBesselCoefficients :SubexponentialBesselCoefficients where
  value:=ramifiedBesselValue side
  growth:=ramifiedBesselValue_subexponential side

theorem ramifiedScaledRow_eq_bessel (v) (hv:0<v) (z) :
    ramifiedScaledRow side v z=(ramifiedBesselCoefficients side).fullFunction 0 (upperPoint z v hv) := by
  apply continuous_periodic_eq_bessel (ramifiedBesselCoefficients side) (ramifiedScaledRow side v)
    (ramifiedScaledRow_continuous side v hv) v hv (by
        intro n z
        have hp:0<3*v:=by positivity
        have he:=ramifiedScaledMode_periodic side 0 (3*v) hp n z
        simpa only [ramifiedScaledMode,cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,
          AddChar.map_zero_eq_one,mul_one,ramifiedScaledRow,cuspCoordinateLift_positive (3*v) _ hp] using he) _ z
  intro h
  simpa only [SubexponentialBesselCoefficients.amplitude,ramifiedBesselCoefficients] using
    ramifiedScaledRow_fourier side v hv h

theorem ramifiedSource_cubic_decay (a) (ha:0<a) :
    ∃C,0≤C∧∀v,∀hv,∀z,a≤v→
      ‖ramifiedSourceFunction (ramifiedCuspRoot side) (upperPoint z v hv)‖≤C/v^3 := by
  obtain ⟨C,hC,hbound⟩:=(ramifiedBesselCoefficients side).fullFunction_zero_cubic_decay
    (a/3) (by positivity)
  refine ⟨27*C,by positivity,?_⟩
  intro v hv z hav
  have hp:0<v/3:=by positivity
  have hb:=hbound _ hp (z/3) (by linarith)
  rw [←ramifiedScaledRow_eq_bessel side _ hp (z/3)] at hb
  simp only [ramifiedScaledRow,show 3*(v/3)=v by ring,show 3*(z/3)=z by ring,cuspCoordinateLift_positive v z hv] at hb
  calc
    _ ≤ _ := hb
    _ = _ := by field_simp;ring

lemma ramifiedSource_eq_series (v) (hv:0<v) (z) :
    ramifiedSourceFunction (ramifiedCuspRoot side) (upperPoint z v hv)=
      (ramifiedBesselCoefficients side).series (v/3,z/3) := by
  have he:=ramifiedScaledRow_eq_bessel side (v/3) (by positivity) (z/3)
  simpa only [ramifiedScaledRow,show 3*(v/3)=v by ring,show (3:ℂ)*(z/3)=z by ring,cuspCoordinateLift_positive v z hv,
    SubexponentialBesselCoefficients.fullFunction,zero_mul,zero_add,
    SubexponentialBesselCoefficients.function,hyperbolicHeight_upperPoint,
    hyperbolicHorizontal_upperPoint] using he

end

open scoped MatrixGroups

section
variable (F G : EuclideanSpatial→ℂ) (p : EuclideanSpatial)

section
variable (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p)
include hF hG

lemma coverGradientAt_add :
    coverGradientAt (F+G) p=coverGradientAt F p+coverGradientAt G p := by
  apply (WithLp.equiv 2 (Fin 3→ℂ)).injective
  funext j
  simp only [coverGradientAt,fderiv_add hF hG,WithLp.equiv_apply,WithLp.ofLp_add,
    Pi.add_apply,_root_.add_apply,mul_add]

lemma coverGradientAt_sub :
    coverGradientAt (F-G) p=coverGradientAt F p-coverGradientAt G p := by
  apply (WithLp.equiv 2 (Fin 3→ℂ)).injective
  funext j
  simp only [coverGradientAt,fderiv_sub hF hG,WithLp.equiv_apply,WithLp.ofLp_sub,
    Pi.sub_apply,_root_.sub_apply,mul_sub]

end

def coverDirichletPair  :=
  inner ℂ (coverGradientAt F p) (coverGradientAt G p)

lemma coverDirichletPair_polarization
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    coverDirichletPair F G p=
      (coverEnergyDensity (F+G) p - coverEnergyDensity (F-G) p +
        (coverEnergyDensity (F-Complex.I•G) p -
          coverEnergyDensity (F+Complex.I•G) p)*Complex.I)/4 := by
  unfold coverDirichletPair
  rw [inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex]
  rw [←coverGradientAt_add F G p hF hG,←coverGradientAt_sub F G p hF hG,
    ← show coverGradientAt (Complex.I•G) p=Complex.I•coverGradientAt G p by
        apply (WithLp.equiv 2 (Fin 3→ℂ)).injective
        funext j
        simp only [coverGradientAt,fderiv_const_smul hG,WithLp.equiv_apply,WithLp.ofLp_smul,
          Pi.smul_apply,_root_.smul_apply,smul_eq_mul,mul_left_comm],
    ←coverGradientAt_sub F (Complex.I•G) p hF (hG.const_smul _),
    ←coverGradientAt_add F (Complex.I•G) p hF (hG.const_smul _)]
  simp only [RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow,
    coverGradientAt_norm_sq _ _ (hF.add hG),coverGradientAt_norm_sq _ _ (hF.sub hG),
    coverGradientAt_norm_sq _ _ (hF.sub (hG.const_smul _)),
    coverGradientAt_norm_sq _ _ (hF.add (hG.const_smul _))]

end

lemma coverDirichletPair_comp (g) (F G)
    (p) (hp : 0<p 2)
    (hF : DifferentiableAt ℝ F (euclideanAction g p))
    (hG : DifferentiableAt ℝ G (euclideanAction g p)) :
    coverDirichletPair (F ∘ euclideanAction g) (G ∘ euclideanAction g) p=
      coverDirichletPair F G (euclideanAction g p) := by
  obtain ⟨der,hder,_⟩ := hyperbolicDifferentialIsometry g p hp
  rw [coverDirichletPair_polarization _ _ p (hF.comp p hder.differentiableAt)
    (hG.comp p hder.differentiableAt),coverDirichletPair_polarization F G _ hF hG, show F ∘ euclideanAction g + G ∘ euclideanAction g =(F+G) ∘ euclideanAction g from rfl,show F ∘ euclideanAction g - G ∘ euclideanAction g =(F-G) ∘ euclideanAction g from rfl,show F ∘ euclideanAction g +Complex.I• G ∘ euclideanAction g = (F+Complex.I•G) ∘ euclideanAction g from rfl,show F ∘ euclideanAction g -Complex.I• G ∘ euclideanAction g = (F-Complex.I•G) ∘ euclideanAction g from rfl,coverEnergyDensity_comp g _ p hp (hF.add hG),
    coverEnergyDensity_comp g _ p hp (hF.sub hG),
    coverEnergyDensity_comp g _ p hp (hF.add (hG.const_smul _)),
    coverEnergyDensity_comp g _ p hp (hF.sub (hG.const_smul _))]

lemma coverDirichletPair_sum_right {ι } (s)
    (F) (G : ι→EuclideanSpatial→ℂ) (p)
    (hG : ∀i∈s,DifferentiableAt ℝ (G i) p) :
    coverDirichletPair F (fun x=>∑i∈s,G i x) p=∑i∈s,coverDirichletPair F (G i) p := by
  simp only [coverDirichletPair,coverGradientAt_sum s G p hG,inner_sum]

lemma coverDirichletPair_norm_le (F G) (p)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    ‖coverDirichletPair F G p‖≤(coverEnergyDensity F p+coverEnergyDensity G p)/2 := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (coverGradientAt F p) (coverGradientAt G p)
  have hs := sq_nonneg (‖coverGradientAt F p‖-‖coverGradientAt G p‖)
  rw [←coverGradientAt_norm_sq F p hF,←coverGradientAt_norm_sq G p hG]
  exact le_trans hh (by nlinarith)

lemma kernelDirichletPairDensity_eq_cover (f h) (w) :
    kernelDirichletPairDensity f h (integralOrbitProjection globalKubotaKernel w)=
      coverDirichletPair (kernelTestField f) (kernelTestField h) (hyperbolicEuclideanCoordinates w) := by
  rw [kernelDirichletPairDensity_coordinate]
  rfl
