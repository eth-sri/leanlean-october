module

public import OAI.NumberTheory.DirichletL.Eisenstein.SourceCuspKernels

@[expose] public noncomputable section

namespace OAI.CubicEisenstein
open MeasureTheory
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

section
open CompletedGauss

theorem thetaFullFrequency_tsum (c w : Eis→ℂ)
    (hsupp : ∀h:Eis,h≠0→c h≠0→∃p:ThetaFullIndex,thetaFullFrequency p=h) :
    (∑'h:{h:Eis // h≠0},w h.val*c h.val)=
      ∑'p:ThetaFullIndex,w (thetaFullFrequency p)*c (thetaFullFrequency p) := by
  let phi : ThetaFullIndex→{h:Eis // h≠0} := fun p=>⟨thetaFullFrequency p,thetaFullFrequency_ne_zero p⟩
  let f : {h:Eis // h≠0}→ℂ := fun h=>w h.val*c h.val
  have hinj : Function.Injective phi := fun p q hpq => thetaFullFrequency_injective <| congrArg Subtype.val hpq
  change (∑'h:{h:Eis // h≠0},f h)=∑'p:ThetaFullIndex,f (phi p)
  apply tsum_eq_tsum_of_ne_zero_bij
    fun p:Function.support fun p:ThetaFullIndex=>f <| phi p=>phi p.val
  · exact hinj.comp Subtype.val_injective
  · intro h hh
    obtain ⟨p,hp⟩:=hsupp h.val h.property <| by
      intro hz
      exact hh <| by simp only [f,hz,mul_zero]
    have hphi : phi p=h := Subtype.ext hp
    have hfp : f (phi p)≠0 := by rwa [hphi]
    exact ⟨⟨p,hfp⟩,hphi⟩
  · intro p
    rfl

end

section
open scoped MatrixGroups

section
open CompletedGauss

lemma squarefreeCube_scale_le_norm_third (I J:EisIdeal)
    (hI:primaryGenerator I≠0) (u:Eisˣ) (m:ℕ) :
    (3:ℝ)^((m:ℝ)/6)*‖eisEmbedding <| primaryGenerator J‖≤
      ‖eisEmbedding <| u.val*lambda^m*primaryGenerator I*primaryGenerator J^3‖ ^ᵣ (1/3) := by
  have hn :=cubePrime_norm_ge_one _ hI
  have he:‖eisEmbedding <| u.val*lambda^m*primaryGenerator I*primaryGenerator J^3‖ ^ᵣ (1/3)=
      (3:ℝ)^((m:ℝ)/6)*‖eisEmbedding <| primaryGenerator I‖ ^ᵣ (1/3)*
        ‖eisEmbedding <| primaryGenerator J‖:=by
    rw [map_mul,map_mul,map_pow,norm_mul,norm_mul,norm_pow,
      Real.mul_rpow (mul_nonneg (norm_nonneg _) <| norm_nonneg _) <| pow_nonneg (norm_nonneg _) _,
      Real.mul_rpow (norm_nonneg _) <| norm_nonneg _,ramified_norm_third,show (‖eisEmbedding <| primaryGenerator J‖^3) ^ᵣ (1/3)=‖eisEmbedding <| primaryGenerator J‖ by
        rw [←Real.rpow_natCast_mul <| norm_nonneg _]
        norm_num]
  rw [he]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _) <| Real.one_le_rpow hn <| by norm_num) <| norm_nonneg _

lemma coefficient_polynomial_of_squarefree_cube_support (F:Eis→ℂ) (C:ℝ) (hC:0≤C)
    (hsupport:∀h:Eis,h≠0→F h≠0→∃(u:Eisˣ) (m:ℕ) (I J:EisIdeal),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=u.val*lambda^m*primaryGenerator I*primaryGenerator J^3)
    (hbound:∀(I J:EisIdeal),primaryGenerator I≠0→primaryGenerator J≠0→Squarefree I→
      ∀(u:Eisˣ) (m:ℕ),
      ‖F <| u.val*lambda^m*primaryGenerator I*primaryGenerator J^3‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding <| primaryGenerator J‖)
    (h:Eis) (hh:h≠0) : ‖F h‖≤C*‖eisEmbedding h‖ ^ᵣ (1/3) := by
  by_cases hz:F h=0
  · rw [hz,norm_zero]
    positivity
  obtain ⟨u,m,I,J,hsq,hI,hJ,rfl⟩:=hsupport h hh hz
  refine hbound I J hI hJ hsq u m |>.trans ?_
  have hb:=mul_le_mul_of_nonneg_left (squarefreeCube_scale_le_norm_third I J hI u m) hC
  linarith

theorem three_cusp_coefficients_polynomial_bound :
    ∃C:ℝ,0<C ∧ ∀h:Eis,h≠0→
      ‖sourceResidualFourierCoefficient h‖≤C*‖eisEmbedding h‖ ^ᵣ (1/3) ∧
      ∀side:Bool,‖ramifiedBesselValue side h‖≤C*‖eisEmbedding h‖ ^ᵣ (1/3) := by
  obtain ⟨C,hC,hbound⟩:=three_cusp_coefficients_squarefree_cube_bound
  refine ⟨C,hC,?_⟩
  intro h hh
  constructor
  · exact coefficient_polynomial_of_squarefree_cube_support sourceResidualFourierCoefficient C hC.le
      sourceResidualFourierCoefficient_full_squarefree_cube_support
      (fun I J hI hJ hsq u m=>hbound I J hI hJ hsq u m |>.1) h hh
  · intro side
    exact coefficient_polynomial_of_squarefree_cube_support (ramifiedBesselValue side) C hC.le
      (ramifiedBesselValue_squarefree_cube_support side)
      (fun I J hI hJ hsq u m=>hbound I J hI hJ hsq u m |>.2 side) h hh

end

section

lemma coefficient_weighted_summable_of_polynomial (F:Eis→ℂ) (C:ℝ) (hC:0≤C)
    (hF:∀h:Eis,h≠0→‖F h‖≤C*‖eisEmbedding h‖ ^ᵣ (1/3)) :
    Summable fun h:Eis=>if h=0 then (0:ℝ) else ‖F h‖*‖cuspFrequency h‖ ^ᵣ (-4) := by
  let D:ℝ:=‖(3:ℂ)*eisLam‖
  have hD:0<D:=norm_pos_iff.mpr <| mul_ne_zero (by norm_num) eisLam_ne_zero
  have hDp:0<D ^ᵣ (-4):=Real.rpow_pos_of_pos hD _
  have hs:Summable fun h:Eis=>C/D ^ᵣ (-4)*‖eisEmbedding h‖ ^ᵣ (-(11/3)):=
    summable_embedding_rpow (-(11/3):ℝ) (by norm_num) |>.mul_left _
  apply Summable.of_nonneg_of_le (fun h=>by split_ifs <;> positivity) _ hs
  intro h
  split_ifs with hh
  · exact mul_nonneg (div_nonneg hC hDp.le) <| Real.rpow_nonneg (norm_nonneg _) _
  · have hx:0<‖eisEmbedding h‖:=norm_pos_iff.mpr <| eisEmbedding_ne_zero hh
    have he:‖eisEmbedding h‖ ^ᵣ (1/3)*‖eisEmbedding h‖ ^ᵣ (-4)=
        ‖eisEmbedding h‖ ^ᵣ (-(11/3)):=by
      rw [←Real.rpow_add hx]
      congr 1
      norm_num
    calc
      _≤C*‖eisEmbedding h‖ ^ᵣ (1/3)*‖cuspFrequency h‖ ^ᵣ (-4):=
        mul_le_mul_of_nonneg_right (hF h hh) <| Real.rpow_nonneg (norm_nonneg _) _
      _=C/D ^ᵣ (-4)*(‖eisEmbedding h‖ ^ᵣ (1/3)*‖eisEmbedding h‖ ^ᵣ (-4)):=by
        rw [cuspFrequency,norm_div,Real.div_rpow (norm_nonneg _) <| norm_nonneg _]
        change C*‖eisEmbedding h‖ ^ᵣ (1/3)*(‖eisEmbedding h‖ ^ᵣ (-4)/D ^ᵣ (-4))=_
        ring
      _=_:=by rw [he]

theorem three_cusp_coefficients_weighted_summable :
    Summable (fun h:Eis=>if h=0 then (0:ℝ) else
      ‖sourceResidualFourierCoefficient h‖*‖cuspFrequency h‖ ^ᵣ (-4)) ∧
    ∀side:Bool,Summable fun h:Eis=>if h=0 then (0:ℝ) else
      ‖ramifiedBesselValue side h‖*‖cuspFrequency h‖ ^ᵣ (-4) := by
  obtain ⟨C,hC,hbound⟩:=three_cusp_coefficients_polynomial_bound
  constructor
  · exact coefficient_weighted_summable_of_polynomial _ C hC.le fun h hh=>hbound h hh |>.1
  · intro side
    exact coefficient_weighted_summable_of_polynomial _ C hC.le fun h hh=>hbound h hh |>.2 side

lemma derivative_coefficient_weighted_summable (F:Eis→ℂ) (A:ℂ)
    (hF:Summable fun h:Eis=>if h=0 then (0:ℝ) else ‖F h‖*‖cuspFrequency h‖ ^ᵣ (-4)) :
    Summable fun h:Eis=>if h=0 then (0:ℝ) else
      ‖A*cuspFrequency h*star (F h)‖*‖cuspFrequency h‖ ^ᵣ (-5) := by
  apply hF.mul_left ‖A‖ |>.congr
  intro h
  split_ifs with hh
  · simp
  · have hp:‖cuspFrequency h‖*‖cuspFrequency h‖ ^ᵣ (-5)=‖cuspFrequency h‖ ^ᵣ (-4):=by
      conv_lhs => lhs; rw [←Real.rpow_one ‖cuspFrequency h‖]
      rw [←Real.rpow_add <| norm_pos_iff.mpr <| cuspFrequency_ne_zero h hh]
      norm_num
    rw [norm_mul,norm_mul,norm_star]
    grind

end

section

lemma radial_inverse_weight (x:ℝ) (hx:0<x) :
    (x^2) ^ᵣ (-(3/2))/x^2=x ^ᵣ (-5) := by
  calc
    _=(x^2) ^ᵣ (-(3/2))*(x^2) ^ᵣ (-1):=by rw [Real.rpow_neg_one];rfl
    _=(x^2) ^ᵣ (-(5/2)):=by
      rw [←Real.rpow_add <| sq_pos_of_pos hx]
      congr 1
      norm_num
    _=_:=by
      rw [←Real.rpow_natCast_mul hx.le]
      congr 1
      norm_num

lemma radialCoefficient_weighted_summable_of_fourth (F:Eis→ℂ) (A:ℂ)
    (hF:Summable fun h:Eis=>if h=0 then (0:ℝ) else ‖F h‖*‖cuspFrequency h‖ ^ᵣ (-4)) :
    Summable fun h:Eis=>if h=0 then (0:ℝ) else
      ‖A*cuspFrequency h*star (F h)/((‖eisEmbedding h‖^2:ℝ):ℂ)‖*
        (‖eisEmbedding h‖^2) ^ᵣ (-(3/2)) := by
  let D :=‖(3:ℂ)*eisLam‖
  have hD:0<D:=norm_pos_iff.mpr <| mul_ne_zero (by norm_num) eisLam_ne_zero
  have hDp:D ^ᵣ (-5)≠0:=Real.rpow_pos_of_pos hD _ |>.ne'
  apply derivative_coefficient_weighted_summable F A hF |>.mul_left (D ^ᵣ (-5)) |>.congr
  intro h
  split_ifs with hh
  · simp
  · have hx :=norm_pos_iff.mpr <| eisEmbedding_ne_zero hh
    have hf:‖cuspFrequency h‖=‖eisEmbedding h‖/D:=by rw [cuspFrequency,norm_div]
    have hw:D ^ᵣ (-5)*(‖eisEmbedding h‖/D) ^ᵣ (-5)=‖eisEmbedding h‖ ^ᵣ (-5):=by
      rw [Real.div_rpow hx.le hD.le]
      field_simp [hDp]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| sq_nonneg _]
    calc
      _=‖A*cuspFrequency h*star (F h)‖*(D ^ᵣ (-5)*(‖eisEmbedding h‖/D) ^ᵣ (-5)):=by rw [hf];ring
      _=‖A*cuspFrequency h*star (F h)‖*‖eisEmbedding h‖ ^ᵣ (-5):=by rw [hw]
    rw [←radial_inverse_weight _ hx];ring

end

lemma sourceCuspCoefficients_weighted_summable (j:Fin 3) :
    Summable fun h:Eis=>if h=0 then (0:ℝ) else
      ‖sourceCuspCoefficients j |>.value h‖*‖cuspFrequency h‖ ^ᵣ (-4) := by
  fin_cases j
  · exact three_cusp_coefficients_weighted_summable.1
  · exact three_cusp_coefficients_weighted_summable.2 false
  · exact three_cusp_coefficients_weighted_summable.2 true

theorem sourceCuspRadialCoefficient_weighted_summable (j:Fin 3) (z:ℂ) :
    Summable fun h:Eis=>‖sourceCuspRadialCoefficient j z h‖*
      (sourceCuspRadialLength h) ^ᵣ (-(3/2)) := by
  let A :=-2*Real.pi*Complex.I/(sourceCuspScale j:ℂ)^2
  apply radialCoefficient_weighted_summable_of_fourth (sourceCuspCoefficients j).value A
    (sourceCuspCoefficients_weighted_summable j) |>.congr
  intro h
  by_cases hh:h=0
  · subst h
    simp only [ite_true,sourceCuspRadialCoefficient_zero,norm_zero,zero_mul]
  · rw [ite_eq_right hh,sourceCuspRadialCoefficient_norm,sourceCuspRadialBaseCoefficient,
      sourceCuspRadialLength,ite_eq_right hh]
    congr 1
    apply congrArg norm
    ring

end

section
open scoped MatrixGroups

section
open CompletedGauss

lemma SourceCuspDatum.cuspBarProfile_mellin_entire (d : SourceCuspDatum) :
    (∀s:ℂ,MellinConvergent (cuspBarProfile cubicSourceConjugateFunction d.point) s) ∧
      Differentiable ℂ (mellin <| cuspBarProfile cubicSourceConjugateFunction d.point) :=
  conjugateSource_levelTwo_three_cusp_mellin_entire d.gamma d.index d.matrix rfl d.lower_ne_zero |>.1

lemma SourceCuspDatum.reflection_radial (d : SourceCuspDatum) (v:ℝ) (hv:0<v) :
    cuspBarProfile cubicSourceConjugateFunction d.point v=
      d.multiplier*((v:ℂ)^(-2:ℂ)*
        radialBesselProfile sourceCuspRadialLength
          (sourceCuspRadialCoefficient d.index d.dualPoint)
          (sourceCuspRadialScale d.index) ((d.heightScale*v)⁻¹)) := by
  rw [d.reflection v hv,sourceCuspZFamily_eq_radialBesselProfile _ _ _
    <| inv_pos.mpr <| mul_pos d.heightScale_pos hv,Complex.cpow_neg,Complex.cpow_ofNat]
  ring

theorem completedBesselProfile_eq_finite_cuspProfiles
    (Ψ:Eis→*ℂ) (Q:EisIdeal) (hperiod:CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c:Eis) (hc:c≠0) [Fintype <| Eis⧸⟮c⟯]
    (hcQ:⟮c⟯≤⟮(9:Eis)⟯*Q)
    (d:Eis⧸⟮c⟯→SourceCuspDatum)
    (hd:∀h,(d h).point=thetaFourierTranslation c h) (v:ℝ) (hv:0<v) :
    completedBesselProfile Ψ thetaBesselScale v=
      ∑h:Eis⧸⟮c⟯,
        thetaDerivativeScalar⁻¹*
          finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
        cuspBarProfile cubicSourceConjugateFunction (d h).point v := by
  calc
    _=thetaDerivativeScalar⁻¹*thetaTwistedCuspProfile Ψ c hc v:=by
      rw [thetaTwistedCuspProfile_eq_completedBesselProfile Ψ Q hperiod c hc hcQ v hv,
        ←mul_assoc,inv_mul_cancel₀ thetaDerivativeScalar_ne_zero,one_mul]
    _=_:=by
      simp only [thetaTwistedCuspProfile,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [hd h]
      ring

def SourceCuspDatum.smoothedKernel (d:SourceCuspDatum) (W:ℝ→ℂ) (X:ℝ) : ℂ :=
  d.multiplier*(d.heightScale:ℂ)*
      ((thetaBesselScale/sourceCuspRadialScale d.index:ℝ):ℂ)^2*
    ∑'n:Eis,sourceCuspRadialCoefficient d.index d.dualPoint n*
      CubicReflectionKernel.paperKernel (Vstar W)
        (27*thetaBesselScale^2*sourceCuspRadialScale d.index^2*X*
          sourceCuspRadialLength n/d.heightScale^2)

end

section
open CompletedGauss

lemma thetaBesselScale_square : thetaBesselScale^2=(1/27:ℝ) := by
  rw [thetaBesselScale_eq,div_pow,one_pow,Real.sq_sqrt <| by norm_num]

lemma sourceCuspRadialScale_ratio (j:Fin 3) :
    thetaBesselScale/sourceCuspRadialScale j=sourceCuspScale j := by
  rw [sourceCuspRadialScale]
  field_simp [thetaBesselScale_pos.ne']

lemma sourceCuspKernel_argument (j:Fin 3) (X r Q:ℝ) :
    27*thetaBesselScale^2*sourceCuspRadialScale j^2*X*r/Q^2=
      X*r/(27*sourceCuspScale j^2*Q^2) := by
  rw [sourceCuspRadialScale,div_pow,thetaBesselScale_square]
  ring

lemma SourceCuspDatum.smoothedKernel_eq (d:SourceCuspDatum) (W:ℝ→ℂ) (X:ℝ) :
    d.smoothedKernel W X=
      d.multiplier*(d.heightScale:ℂ)*(sourceCuspScale d.index:ℂ)^2*
        ∑'n:Eis,sourceCuspRadialCoefficient d.index d.dualPoint n*
          CubicReflectionKernel.paperKernel (Vstar W)
            (X*sourceCuspRadialLength n/(27*sourceCuspScale d.index^2*d.heightScale^2)) := by
  simp only [SourceCuspDatum.smoothedKernel,sourceCuspRadialScale_ratio,sourceCuspKernel_argument]

end
open CompletedGauss

variable (Ψ:Eis→*ℂ) (hΨ:∀x,‖Ψ x‖≤1) (Q:EisIdeal)
  (hperiod:CanonicalCoefficientClass.FactorsModulo Q Ψ) (c:Eis) (hc:c≠0)
  [Fintype <| Eis⧸⟮c⟯] (hcQ:⟮c⟯≤⟮(9:Eis)⟯*Q)
  (d:Eis⧸⟮c⟯→SourceCuspDatum) (hd:∀h,(d h).point=thetaFourierTranslation c h)
  (W:ℝ→ℂ) (v0 v1:ℝ) (hv0:0<v0) (hWs:Function.support W⊆Set.Icc v0 v1) (hW:ContDiff ℝ ∞ W) (X:ℝ)
  (hX:0<X)
include hΨ hperiod hcQ hv0 hWs hW hX

include hd in
theorem completedT_finite_smoothed_reflection :
    completedT Ψ W X=thetaDerivativeScalar⁻¹*
      ∑h:Eis⧸⟮c⟯,
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
          (d h).smoothedKernel W X := by
  let := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let G :=fun h=>
    cuspBarProfile cubicSourceConjugateFunction (d h).point
  let w :=fun h=>thetaDerivativeScalar⁻¹*
    finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h
  have hFG :=
    completedBesselProfile_eq_finite_cuspProfiles Ψ Q hperiod c hc hcQ d hd
  have hG (h:Eis⧸⟮c⟯) : ∀s:ℂ,MellinConvergent (G h) s:=
    d h |>.cuspBarProfile_mellin_entire.1
  have hF:=completedBesselProfile_mellin_entire_of_periodic Ψ Q hperiod c hc hcQ
  have hVs:=Vstar_support W v0 v1 hWs
  have hV:=Vstar_contDiff W v0 v1 hv0 hWs hW
  let J:Eis⧸⟮c⟯→ℝ→ℂ:=fun h t=>
    besselSmoothingIntegrand (G h) thetaBesselScale (Vstar W) X <| (-1:ℂ)+t*Complex.I
  have hi (h:Eis⧸⟮c⟯) : Integrable <| J h:=
    besselSmoothingIntegrand_reflected_integrable (G h) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d h).index (d h).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d h).index) (d h).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d h).heightScale_pos
      (d h).multiplier (d h).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) v0 v1 hv0 hVs hV X hX
  have hireal (h:Eis⧸⟮c⟯) : Integrable fun t:ℝ=>
      besselSmoothingIntegrand (G h) thetaBesselScale (Vstar W) X <| ((-1:ℝ):ℂ)+t*Complex.I:=by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,J] using hi h
  have hshift:=completedT_mellin_shift Ψ hΨ thetaBesselScale thetaBesselScale_pos hF.1 hF.2
    W v0 v1 hv0 hWs hW X hX (-1) (by norm_num) <| besselSmoothingIntegrand_finite_integrable
      (completedBesselProfile Ψ thetaBesselScale) G w hFG thetaBesselScale (Vstar W) X (-1)
      (fun h t=>hG h _) hireal
  have hline (h:Eis⧸⟮c⟯) : (1/(2*Real.pi):ℂ)*(∫t:ℝ,J h t)=(d h).smoothedKernel W X:=besselSmoothingIntegral_reflected_kernel (G h) sourceCuspRadialLength
      sourceCuspRadialLength_pos (sourceCuspRadialCoefficient (d h).index (d h).dualPoint)
      thetaBesselScale (sourceCuspRadialScale (d h).index) (d h).heightScale
      thetaBesselScale_pos (sourceCuspRadialScale_pos _) (d h).heightScale_pos
      (d h).multiplier (d h).reflection_radial
      (sourceCuspRadialCoefficient_weighted_summable _ _) (Vstar W) v0 v1 hv0 hVs hV X hX
  calc
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,
        besselSmoothingIntegrand (completedBesselProfile Ψ thetaBesselScale)
          thetaBesselScale (Vstar W) X ((-1:ℂ)+t*Complex.I):=by
      simpa using hshift
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,∑h,w h*J h t:=by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      exact besselSmoothingIntegrand_finite_sum
        (completedBesselProfile Ψ thetaBesselScale) G w hFG thetaBesselScale (Vstar W) X _
        (hG · _)
    _=∑h,w h*((1/(2*Real.pi):ℂ)*∫t:ℝ,J h t):=by
      rw [integral_finsetSum Finset.univ fun h _=>hi h |>.const_mul <| w h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [integral_const_mul]
      ring
    _=∑h,w h*(d h).smoothedKernel W X:=by simp_rw [hline]
    _=_:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring

theorem completedT_canonical_smoothed_reflection :
    completedT Ψ W X=thetaDerivativeScalar⁻¹*
      ∑h:Eis⧸⟮c⟯,
        finiteAdditiveFourierCoeff (quotientTrace c hc) (fixedThetaQuotient Ψ c) h*
          (finiteTwistCusp c hc h).smoothedKernel W X :=
  completedT_finite_smoothed_reflection Ψ hΨ Q hperiod c hc hcQ
    (finiteTwistCusp c hc) (finiteTwistCusp_point c hc) W v0 v1 hv0 hWs hW X hX

end

end OAI.CubicEisenstein

namespace OAI
open AddChar
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicEisenstein

section
open scoped MatrixGroups
open CompletedGauss

section
variable (j:Fin 3)

lemma sourceCuspCoefficients_full_support (h:Eis) (hh:h≠0)
    (hc:(sourceCuspCoefficients j).value h≠0) :
    ∃p:ThetaFullIndex,thetaFullFrequency p=h := by
  have hs : ∃u:Eisˣ,∃m:ℕ,∃I J:EisIdeal,Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=(u:Eis)*ActualEisensteinCubic.lambda^m*primaryGenerator I*primaryGenerator J^3 := by
    fin_cases j
    · exact sourceResidualFourierCoefficient_full_squarefree_cube_support h hh hc
    · exact ramifiedBesselValue_squarefree_cube_support false h hh hc
    · exact ramifiedBesselValue_squarefree_cube_support true h hh hc
  obtain ⟨u,m,I,J,hI,hIg,hJg,he⟩:=hs
  exact ⟨(u,m,(⟨I,hI,hIg⟩,⟨J,hJg⟩)),he.symm⟩

lemma sourceCuspRadialCoefficient_full_support (z:ℂ) (h:Eis)
    (hh:h≠0) (hc:sourceCuspRadialCoefficient j z h≠0) :
    ∃p:ThetaFullIndex,thetaFullFrequency p=h := by
  apply sourceCuspCoefficients_full_support j h hh
  intro hz
  apply hc
  simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,hz,
    star_zero,mul_zero,zero_div,zero_mul]

theorem sourceCuspRadialCoefficient_tsum_full_index (z:ℂ) (w:Eis→ℂ) :
    (∑'h:Eis,w h*sourceCuspRadialCoefficient j z h)=
      ∑'p:ThetaFullIndex,w (thetaFullFrequency p)*
        sourceCuspRadialCoefficient j z (thetaFullFrequency p) := by
  exact Eq.trans (tsum_subtype_eq_of_support_subset <| by
        intro h hh hz
        subst h
        exact hh <| by
          change w 0*sourceCuspRadialCoefficient j z 0=0
          rw [sourceCuspRadialCoefficient_zero,mul_zero]).symm
    <| thetaFullFrequency_tsum (sourceCuspRadialCoefficient j z) w
      <| sourceCuspRadialCoefficient_full_support j z

end

variable (d:SourceCuspDatum) (W:ℝ→ℂ)

lemma SourceCuspDatum.smoothedKernel_full_index (X:ℝ) :
    d.smoothedKernel W X=
      d.multiplier*(d.heightScale:ℂ)*(sourceCuspScale d.index:ℂ)^2*
        ∑'p:ThetaFullIndex,sourceCuspRadialCoefficient d.index d.dualPoint (thetaFullFrequency p)*
          CubicReflectionKernel.paperKernel (Vstar W)
            (X*sourceCuspRadialLength (thetaFullFrequency p)/
              (27*sourceCuspScale d.index^2*d.heightScale^2)) := by
  rw [d.smoothedKernel_eq]
  congr 1
  simpa only [mul_comm] using (sourceCuspRadialCoefficient_tsum_full_index d.index d.dualPoint
    fun h=>CubicReflectionKernel.paperKernel (Vstar W)
      <| X*sourceCuspRadialLength h/(27*sourceCuspScale d.index^2*d.heightScale^2))

lemma SourceCuspDatum.smoothedKernel_full_index_norm_summable (v0 v1:ℝ) (hv0:0<v0)
    (hWs:Function.support W⊆Set.Icc v0 v1) (hW:ContDiff ℝ ∞ W)
    (X:ℝ) (hX:0<X) :
    Summable fun p:ThetaFullIndex=>
      ‖sourceCuspRadialCoefficient d.index d.dualPoint (thetaFullFrequency p)*
        CubicReflectionKernel.paperKernel (Vstar W)
          (X*sourceCuspRadialLength (thetaFullFrequency p)/
            (27*sourceCuspScale d.index^2*d.heightScale^2))‖ := by
  have hs:=paperKernel_weighted_norm_summable sourceCuspRadialLength sourceCuspRadialLength_pos
    (sourceCuspRadialCoefficient d.index d.dualPoint)
    (sourceCuspRadialCoefficient_weighted_summable _ _)
    (Vstar W) v0 v1 hv0 (Vstar_support W v0 v1 hWs) (Vstar_contDiff W v0 v1 hv0 hWs hW)
    (X/(27*sourceCuspScale d.index^2*d.heightScale^2))
    <| by have := sourceCuspScale_pos d.index; have := d.heightScale_pos; positivity
  apply hs.comp_injective thetaFullFrequency_injective |>.congr
  grind

end
open scoped MatrixGroups
open CompletedGauss

def fixedCuspCoefficientBound : ℝ :=
  Classical.choose three_cusp_coefficients_squarefree_cube_bound

lemma fixedCuspCoefficientBound_pos : 0<fixedCuspCoefficientBound :=
  Classical.choose_spec three_cusp_coefficients_squarefree_cube_bound |>.1

def fixedCuspArrayIndex (u:Eisˣ) (m:ℕ) (I J:EisIdeal) : Eis :=
  u.val*lambda^m*primaryGenerator I*primaryGenerator J^3

def fixedCuspArrayEligible (I J:EisIdeal) : Prop :=
  Squarefree I ∧ primaryGenerator I≠0 ∧ primaryGenerator J≠0

section
variable (m:ℕ) (J:EisIdeal)

def fixedCuspArrayWeight : ℝ :=
  (3:ℝ)^((m:ℝ)/6)*Real.sqrt 𝒩 J

lemma fixedCuspArrayWeight_pos (hJ:primaryGenerator J≠0) :
    0<fixedCuspArrayWeight m J := by
  rw [fixedCuspArrayWeight,←primaryGenerator_norm J hJ]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hJ

end

variable (j:Fin 3) (u:Eisˣ) (m:ℕ) (I J:EisIdeal)

lemma sourceCuspCoefficients_squarefree_cube_bound (helig:fixedCuspArrayEligible I J) :
    ‖sourceCuspCoefficients j |>.value <| fixedCuspArrayIndex u m I J‖≤
      fixedCuspCoefficientBound*fixedCuspArrayWeight m J := by
  rcases helig with ⟨hsq,hI,hJ⟩
  have hb:=Classical.choose_spec three_cusp_coefficients_squarefree_cube_bound |>.2
    I J hI hJ hsq u m
  rw [primaryGenerator_norm J hJ] at hb
  fin_cases j
  · simpa [sourceCuspCoefficients,sourceBesselCoefficients,ramifiedBesselCoefficients,fixedCuspCoefficientBound,fixedCuspArrayWeight,fixedCuspArrayIndex,mul_assoc] using hb.1
  · simpa [sourceCuspCoefficients,sourceBesselCoefficients,ramifiedBesselCoefficients,fixedCuspCoefficientBound,fixedCuspArrayWeight,fixedCuspArrayIndex,mul_assoc] using hb.2 false
  · simpa [sourceCuspCoefficients,sourceBesselCoefficients,ramifiedBesselCoefficients,fixedCuspCoefficientBound,fixedCuspArrayWeight,fixedCuspArrayIndex,mul_assoc] using hb.2 true

def fixedCuspArray : ℂ :=
  if fixedCuspArrayEligible I J then
    (sourceCuspCoefficients j).value (fixedCuspArrayIndex u m I J) /
      ((fixedCuspCoefficientBound*fixedCuspArrayWeight m J:ℝ):ℂ)
  else 0

lemma fixedCuspArray_zero_of_ineligible
    (h:¬fixedCuspArrayEligible I J) : fixedCuspArray j u m I J=0 := by
  simp only [fixedCuspArray,ite_eq_right h]

lemma fixedCuspArray_norm_le_one :
    ‖fixedCuspArray j u m I J‖≤1 := by
  by_cases h:fixedCuspArrayEligible I J
  · have hpos:=mul_pos fixedCuspCoefficientBound_pos <| fixedCuspArrayWeight_pos m J h.2.2
    rw [fixedCuspArray,ite_eq_left h,norm_div,Complex.norm_real,Real.norm_of_nonneg hpos.le]
    exact div_le_one hpos |>.mpr <| sourceCuspCoefficients_squarefree_cube_bound j u m I J h
  · simp only [fixedCuspArray,ite_eq_right h,norm_zero,zero_le_one]

lemma fixedCuspArray_reconstruct (h:fixedCuspArrayEligible I J) :
    (sourceCuspCoefficients j).value (fixedCuspArrayIndex u m I J)=
      ((fixedCuspCoefficientBound*fixedCuspArrayWeight m J:ℝ):ℂ)*fixedCuspArray j u m I J := by
  rw [fixedCuspArray,ite_eq_left h,mul_div_cancel₀ _ <| Complex.ofReal_ne_zero.mpr (mul_pos fixedCuspCoefficientBound_pos <| fixedCuspArrayWeight_pos m J h.2.2).ne']

def fixedConjugateCuspArray : ℂ :=
  star <| fixedCuspArray j u m I J

lemma fixedConjugateCuspArray_norm_le_one :
    ‖fixedConjugateCuspArray j u m I J‖≤1 := by
  simpa only [fixedConjugateCuspArray,norm_star] using fixedCuspArray_norm_le_one j u m I J

lemma fixedConjugateCuspArray_reconstruct (h:fixedCuspArrayEligible I J) :
    star (sourceCuspCoefficients j |>.value <| fixedCuspArrayIndex u m I J)=
      ((fixedCuspCoefficientBound*fixedCuspArrayWeight m J:ℝ):ℂ)*fixedConjugateCuspArray j u m I J := by
  rw [fixedCuspArray_reconstruct j u m I J h,star_mul]
  simp only [fixedConjugateCuspArray,Complex.star_def,Complex.conj_ofReal]
  ring

end CubicEisenstein

section

namespace LocalReflectionBrackets

section
open CubicEisenstein
variable {F : Type*} [Field F] [Fintype F]

section
variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ)

def frequencyMultiplier (σ ε : Fˣ) (x h : F) : ℂ :=
  if h=0 then 1 else (((χ⁻¹)^2) <| (σ:F)*h)*ψ (((ε:F)*x)*h⁻¹)

variable (j : ℕ) (σ ε : Fˣ)

def frequencyRow (x h : F) : ℂ :=
  finiteAdditiveFourierCoeff ψ (fun t=>(χ^j) t) h*frequencyMultiplier χ ψ σ ε x h

lemma frequencyRow_units (x : F) :
    (∑h:Fˣ,frequencyRow χ ψ j σ ε x h)=activeRow χ ψ j σ ε x := by
  unfold frequencyRow finiteAdditiveFourierCoeff frequencyMultiplier activeRow
  simp only [Units.ne_zero,ite_false,Units.val_inv_eq_inv_val,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  ring_nf

end
open CompletedGauss

noncomputable local instance quotientFieldFrequency (P : EisIdeal) [P.IsMaximal] :
    Field <| ActualEisensteinCubic.O⧸P := Ideal.Quotient.field P

noncomputable local instance quotientFintypeFrequency (P : EisIdeal) [P.IsMaximal] :
    Fintype <| ActualEisensteinCubic.O⧸P := Fintype.ofFinite _

theorem canonical_frequencyRow_units (P : EisIdeal) [P.IsMaximal]
    (hgood : lambda∉P) (hchar : ringChar (ActualEisensteinCubic.O⧸P)≠2) (ψ : AddChar (ActualEisensteinCubic.O⧸P) ℂ)
    (hψ : ψ.IsPrimitive) (j : ℕ) (hj : j<6) (σ ε : (ActualEisensteinCubic.O⧸P)ˣ) (x : ActualEisensteinCubic.O⧸P) :
    (∑h:(ActualEisensteinCubic.O⧸P)ˣ,frequencyRow (actualSextic P hgood) ψ j σ ε x h)=
      (((actualSextic P hgood)⁻¹)^2) σ *
        phase (actualSextic P hgood) ψ j ε*bracket (actualSextic P hgood) j x := by
  rw [frequencyRow_units]
  exact canonical_A5_normalized P hgood hchar ψ hψ j hj σ ε x

end

end LocalReflectionBrackets

end

namespace CubicEisenstein
open scoped MatrixGroups
open CubicKubota EisensteinCuspModThree

section
variable (M T:SL(2,Eis))

section
variable (hT:T 1 0=0)
include hT

lemma upper_right_removed_bottom :
    (M*T⁻¹) 1 0=M 1 0*T 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hT]

lemma upper_right_removed_top :
    (M*T⁻¹) 0 0=M 0 0*T 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hT]

end

lemma upper_right_removed_last :
    (M*T⁻¹) 1 1= -M 1 0*T 0 1+M 1 1*T 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

end

lemma upper_diagonal_product (T:SL(2,Eis)) (hT:T 1 0=0) : T 0 0*T 1 1=1 := by
  simpa only [Matrix.det_fin_two,hT,mul_zero,sub_zero] using T.property

structure FixedCuspShape (H:SL(2,Eis)) where
  gamma : levelTwo
  index : Fin 3
  upper : SL(2,Eis)
  lower_zero : upper 1 0=0
  upper_unit : IsUnit <| upper 0 0
  lower_unit : IsUnit <| upper 1 1
  factorization : H=(gamma:SL(2,Eis))*cuspRepresentative index*upper

lemma exists_fixedCuspShape (H:SL(2,Eis)) : Nonempty <| FixedCuspShape H := by
  obtain ⟨G,j,T,hT,hT0,hT1,he⟩:=three_cusp_decomposition H
  exact ⟨⟨G,j,T,hT,hT0,hT1,he⟩⟩

namespace FixedCuspShape
variable {H:SL(2,Eis)} (s:FixedCuspShape H) (g:levelTwo)

lemma removed_eq : (g:SL(2,Eis))*H*s.upper⁻¹=
    ((g*s.gamma:levelTwo):SL(2,Eis))*cuspRepresentative s.index := Eq.trans (congrArg ((g:SL(2,Eis))*·*s.upper⁻¹) s.factorization) <| by simp only [Subgroup.coe_mul]; group

variable (h:((g:SL(2,Eis))*H) 1 0≠0)

def datum : SourceCuspDatum where
  gamma := g*s.gamma
  index := s.index
  lower_ne_zero := by
    rw [←map_mul,←s.removed_eq g,integralComplexMatrix_apply,
      upper_right_removed_bottom _ _ s.lower_zero,map_mul]
    exact mul_ne_zero (eisEmbedding_ne_zero h) <| eisEmbedding_ne_zero s.lower_unit.ne_zero

lemma datum_matrix :
    (s.datum g h).matrix=integralComplexMatrix ((g:SL(2,Eis))*H*s.upper⁻¹) := by
  rw [s.removed_eq g,map_mul]
  rfl

lemma datum_point :
    (s.datum g h).point=
      eisEmbedding (((g:SL(2,Eis))*H) 0 0)/eisEmbedding (((g:SL(2,Eis))*H) 1 0) := by
  rw [SourceCuspDatum.point,s.datum_matrix,
    integralComplexMatrix_apply,integralComplexMatrix_apply,
    upper_right_removed_top _ _ s.lower_zero,upper_right_removed_bottom _ _ s.lower_zero]
  simp only [map_mul]
  exact mul_div_mul_right _ _ <| eisEmbedding_ne_zero s.lower_unit.ne_zero

lemma datum_heightScale :
    (s.datum g h).heightScale=‖eisEmbedding <| ((g:SL(2,Eis))*H) 1 0‖^2 := by
  rw [SourceCuspDatum.heightScale,s.datum_matrix,integralComplexMatrix_apply,
    upper_right_removed_bottom _ _ s.lower_zero,map_mul,norm_mul]
  rw [show ‖eisEmbedding <| s.upper 1 1‖=1 by
    rcases s.lower_unit with ⟨u,hu⟩
    rw [←hu]
    exact GaussGeneratorTransport.norm_eisEmbedding_unit u,mul_one]

lemma datum_dualPoint :
    (s.datum g h).dualPoint=
      eisEmbedding (s.upper 0 0*s.upper 0 1)-
        eisEmbedding (s.upper 0 0)^2*
          (eisEmbedding (((g:SL(2,Eis))*H) 1 1)/eisEmbedding (((g:SL(2,Eis))*H) 1 0)) := by
  rw [SourceCuspDatum.dualPoint,s.datum_matrix,
    integralComplexMatrix_apply,integralComplexMatrix_apply,upper_right_removed_last,
    upper_right_removed_bottom _ _ s.lower_zero]
  simp only [map_add,map_neg,map_mul]
  have hd:eisEmbedding (s.upper 0 0)*eisEmbedding (s.upper 1 1)=1 := by
    rw [←map_mul,upper_diagonal_product _ s.lower_zero,map_one]
  have hc:=eisEmbedding_ne_zero h
  grind

lemma datum_multiplier :
    (s.datum g h).multiplier=
      -star (levelTwoComplexCharacter g)*star (levelTwoComplexCharacter s.gamma)*
        eisEmbedding (s.upper 0 0)^2/eisEmbedding (((g:SL(2,Eis))*H) 1 0)^2 := by
  rw [SourceCuspDatum.multiplier,s.datum_matrix,integralComplexMatrix_apply,
    upper_right_removed_bottom _ _ s.lower_zero,map_mul]
  change -star (levelTwoComplexCharacter <| g*s.gamma)/
    (eisEmbedding (((g:SL(2,Eis))*H) 1 0)*eisEmbedding (s.upper 1 1))^2=_
  rw [map_mul,star_mul]
  have hc:=eisEmbedding_ne_zero h
  have ht:=eisEmbedding_ne_zero s.lower_unit.ne_zero
  have hd:eisEmbedding (s.upper 0 0)*eisEmbedding (s.upper 1 1)=1 := by
    rw [←map_mul,upper_diagonal_product _ s.lower_zero,map_one]
  grind

lemma datum_additive_phase (freq scale:ℂ) :
    ShortDraftTrace.breveE (-freq*(s.datum g h).dualPoint/scale)=
      ShortDraftTrace.breveE (-freq*eisEmbedding (s.upper 0 0*s.upper 0 1)/scale)*
      ShortDraftTrace.breveE (freq*eisEmbedding (s.upper 0 0)^2*
        (eisEmbedding (((g:SL(2,Eis))*H) 1 1)/eisEmbedding (((g:SL(2,Eis))*H) 1 0))/scale) := by
  rw [s.datum_dualPoint,
    show -freq*(eisEmbedding (s.upper 0 0*s.upper 0 1)-
      eisEmbedding (s.upper 0 0)^2*(eisEmbedding (((g:SL(2,Eis))*H) 1 1)/
        eisEmbedding (((g:SL(2,Eis))*H) 1 0)))/scale=
    -freq*eisEmbedding (s.upper 0 0*s.upper 0 1)/scale+
      freq*eisEmbedding (s.upper 0 0)^2*eisEmbedding (((g:SL(2,Eis))*H) 1 1)/
        eisEmbedding (((g:SL(2,Eis))*H) 1 0)/scale by ring]
  simp only [AddChar.map_add_eq_mul,mul_div_assoc]

end FixedCuspShape

end CubicEisenstein

end OAI
