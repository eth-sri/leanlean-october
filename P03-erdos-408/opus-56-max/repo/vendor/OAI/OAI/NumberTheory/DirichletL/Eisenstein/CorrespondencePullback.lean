module

public import OAI.NumberTheory.DirichletL.Eisenstein.CorrespondenceTests

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Topology Classical

section

open scoped MatrixGroups

section

lemma integralCoverMap_quasiMeasurePreserving {H K : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤K) (hK : K≤CubicKubota.levelThree) [H.IsFiniteRelIndex K] :
    Measure.QuasiMeasurePreserving (integralCoverMap hHK)
      (integralQuotientVolume H) (integralQuotientVolume K) := by
  refine ⟨integralCoverMap_measurable hHK,?_⟩
  rw [integralCoverMap_measure hHK hK]
  exact Measure.smul_absolutelyContinuous

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

def kernelCorrespondenceL2 : KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  (integralCoverTrace hHK globalKubotaKernel_le_levelThree).comp
    ((integralConjugatePullback e g he
      (hHK.trans globalKubotaKernel_le_levelThree)
      (hJK.trans globalKubotaKernel_le_levelThree)).toContinuousLinearMap.comp
      (integralCoverPullback hJK globalKubotaKernel_le_levelThree))

lemma kernelCorrespondenceTest_mass (f) :
    kernelSmoothTestsToL2 (kernelCorrespondenceTest hHK hJK e g he f)=
      kernelCorrespondenceL2 hHK hJK e g he (kernelSmoothTestsToL2 f) := by
  apply Lp.ext
  exact (kernelSmoothTests_memLp (kernelCorrespondenceTest hHK hJK e g he f)).coeFn_toLp.trans
    (integralCoverTrace_representative hHK globalKubotaKernel_le_levelThree _ _
        ((f.2.1.continuous.measurable.comp (integralCoverMap_measurable hJK)).comp (integralConjugateMap_measurable e g he)) ((integralConjugatePullback_ae e g he
              (hHK.trans globalKubotaKernel_le_levelThree)
              (hJK.trans globalKubotaKernel_le_levelThree) _).trans
              ((integralConjugateMap_measurePreserving e g he
                (hHK.trans globalKubotaKernel_le_levelThree)
                (hJK.trans globalKubotaKernel_le_levelThree)).quasiMeasurePreserving.ae_eq_comp ((integralCoverPullback_ae hJK globalKubotaKernel_le_levelThree (MeasureTheory.MemLp.toLp ↑f ⋯)).trans
                      ((integralCoverMap_quasiMeasurePreserving hJK
                        globalKubotaKernel_le_levelThree).ae_eq_comp ((kernelSmoothTests_memLp f).coeFn_toLp)))))).symm

include hHK in
lemma kernelCorrespondenceFunction_integral (f : KernelQuotient→ℂ) (hf : Measurable f)
    (hi : Integrable f (integralQuotientVolume globalKubotaKernel)) :
    ∫q,kernelCorrespondenceFunction hJK e g he f q∂integralQuotientVolume globalKubotaKernel =
      J.relIndex globalKubotaKernel * ∫q,f q∂integralQuotientVolume globalKubotaKernel := by
  have hconj := (integralConjugateMap_measurePreserving e g he
    (hHK.trans globalKubotaKernel_le_levelThree)
    (hJK.trans globalKubotaKernel_le_levelThree)).integrable_comp_of_integrable ((integralCoverMap_measurePreserving hJK
          globalKubotaKernel_le_levelThree).integrable_comp_of_integrable
          (hi.smul_measure (c:=(J.relIndex globalKubotaKernel)) (by simp)))
  have hm := integralConjugateMap_measurePreserving e g he
    (hHK.trans globalKubotaKernel_le_levelThree)
    (hJK.trans globalKubotaKernel_le_levelThree)
  calc
    _ = _ :=
      integralCoverTraceFunction_integral hHK globalKubotaKernel_le_levelThree _
        ((hf.comp (integralCoverMap_measurable hJK)).comp (integralConjugateMap_measurable e g he)) hconj
    _ = _ := by
      have hh := integral_map («μ»:=integralQuotientVolume H) hm.measurable.aemeasurable
        (hf.comp (integralCoverMap_measurable hJK)).aestronglyMeasurable
      rw [hm.map_eq] at hh
      exact hh.symm
    _ = _ :=
      (integral_map (integralCoverMap_measurable hJK).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [integralCoverMap_measure hJK globalKubotaKernel_le_levelThree,
        integral_smul_measure]
      simp

end

section
variable (F : EuclideanSpatial→ℂ) (p : EuclideanSpatial)

def coverEnergyDensity  :=
  euclideanScalarDirichletDensity (fun x=>(F x).re) p+
    euclideanScalarDirichletDensity (fun x=>(F x).im) p

def coverGradientAt :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun j=> p 2 *fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ j))

lemma coverGradientAt_norm_sq
    (hF : DifferentiableAt ℝ F p) :
    ‖coverGradientAt F p‖^2=coverEnergyDensity F p := by
  have hr := (Complex.reCLM.hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  have hi := (Complex.imCLM.hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun x=>(F x).re) p=_ at hr
  change fderiv ℝ (fun x=>(F x).im) p=_ at hi
  unfold coverEnergyDensity euclideanScalarDirichletDensity
  rw [hr,hi,(EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual,
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual,←mul_add,←Finset.sum_add_distrib]
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑j:Fin 3,‖(p 2:ℂ)*fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2 =_
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change ‖fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖^2=
    (fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ j)).re^2+
      (fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ j)).im^2
  simpa only [Complex.normSq_apply,pow_two] using
    (Complex.normSq_eq_norm_sq (fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ j))).symm

end

lemma coverEnergyDensity_comp (g) (F)
    (p) (hp : 0<p 2)
    (hF : DifferentiableAt ℝ F (euclideanAction g p)) :
    coverEnergyDensity (F ∘ euclideanAction g) p=coverEnergyDensity F (euclideanAction g p) := congrArg₂ (fun x y=>x+y) (hyperbolic_cotangent_energy_comp g (fun p=>(F p).re) p hp
        (Complex.reCLM.differentiableAt.comp _ hF)) (hyperbolic_cotangent_energy_comp g (fun p=>(F p).im) p hp
        (Complex.imCLM.differentiableAt.comp _ hF))

section
variable {ι : Type*}

lemma coverGradientAt_sum (s) (F : ι→EuclideanSpatial→ℂ)
    (p) (hF : ∀i∈s,DifferentiableAt ℝ (F i) p) :
    coverGradientAt (fun x=>∑i∈s,F i x) p=∑i∈s,coverGradientAt (F i) p := by
  apply (WithLp.equiv 2 (Fin 3→ℂ)).injective
  funext j
  simp only [coverGradientAt,fderiv_fun_sum hF,_root_.sum_apply,
    WithLp.equiv_apply,Finset.mul_sum,WithLp.ofLp_sum,Finset.sum_apply]

lemma norm_sum_sq_le_card {E } [NormedAddCommGroup E]
    (s) (f : ι→E) :
    ‖∑i∈s,f i‖^2≤(s.card:ℝ)*∑i∈s,‖f i‖^2 := by
  calc
    _ ≤ _ := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))).mpr
      (norm_sum_le _ _)
    _ ≤ _ := by
      simpa  using
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _=> 1) (fun i=>‖f i‖)

lemma coverEnergyDensity_sum_le (s) (F : ι→EuclideanSpatial→ℂ)
    (p) (hF : ∀i∈s,DifferentiableAt ℝ (F i) p) :
    coverEnergyDensity (fun x=>∑i∈s,F i x) p≤(s.card:ℝ)*∑i∈s,coverEnergyDensity (F i) p := by
  rw [←coverGradientAt_norm_sq _ _ (DifferentiableAt.fun_sum hF),coverGradientAt_sum s F p hF]
  calc
    _ ≤ _ := norm_sum_sq_le_card s (fun i=>coverGradientAt (F i) p)
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      grind [coverGradientAt_norm_sq]

end

lemma kernelTestEnergyDensity_eq_cover (f) (w) :
    kernelTestEnergyDensity f w=coverEnergyDensity (kernelTestField f) (hyperbolicEuclideanCoordinates w) := rfl

end

section

open CubicKubota

open scoped MatrixGroups

lemma rational_unipotent_upper (n:ℕ) :
    rationalEmbedding (ModularGroup.T^n)=unitCuspUpper (n:Eis) := by
  rw [←rationalUnipotent_nat]
  apply Subtype.ext
  change ( !![(1 : ℤ), (n : ℤ); 0, 1]).map (Int.castRingHom Eis) =
    !![1, (n : Eis); 0, 1]
  apply Matrix.ext
  simp

lemma rational_cusp_lower_section (u:Eisˣ) (n:ℕ) (z) (v:ℝ) (hv:0<v) :
    rationalComplex ModularGroup.S*rationalComplex (ModularGroup.T^n)*
      integralComplexMatrix (lowerCuspMatrix (u:Eis))*upperSection z v hv=
      integralComplexMatrix (unitCuspDiagonal (-u))*
        integralComplexMatrix (lowerCuspMatrix (-(u:Eis)*(1+(n:Eis)*(u:Eis))))*
          upperSection (z+eisEmbedding (↑u⁻¹:Eis)) v hv := by
  have hm:=congrArg integralComplexMatrix (show rationalEmbedding ModularGroup.S*unitCuspUpper (n:Eis)*lowerCuspMatrix (u:Eis)= unitCuspDiagonal (-u)*lowerCuspMatrix (-(u:Eis)*(1+(n:Eis)*(u:Eis)))* unitCuspUpper (↑u⁻¹:Eis) by
      apply Subtype.ext
      change (!![(0 : ℤ), -1; 1, 0]).map (Int.castRingHom Eis) *
        !![1, (n : Eis); 0, 1] * !![1, 0; (u : Eis), 1] =
        !![(↑(-u) : Eis), 0; 0, ↑(-u)⁻¹] *
          !![1, 0; -u * (1 + (n : Eis) * u), 1] *
          !![1, (↑u⁻¹ : Eis); 0, 1]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, neg_mul, Units.val_neg,
          mul_add, add_mul, mul_assoc, add_comm])
  simp only [map_mul,Int.cast_natCast] at hm
  rw [show integralComplexMatrix (unitCuspUpper n)=rationalComplex (ModularGroup.T^n) by
      rw [←rational_unipotent_upper]
      rfl] at hm
  change rationalComplex ModularGroup.S*rationalComplex (ModularGroup.T^n)*
    integralComplexMatrix (lowerCuspMatrix u)=_ at hm
  rw [hm,mul_assoc,unitCuspUpper_section]

lemma hyperbolicEisenstein_fixed_upper (g) (z) (v) (hv:0<v) (s) :
    hyperbolicEisenstein s (g • upperPoint z v hv)=eisenstein (g*upperSection z v hv) s :=rfl

theorem sourceEisenstein_unit_lower (u:Eisˣ) (z) (v:ℝ) (hv:0<v) (s) :
    sourceEisenstein s (integralComplexMatrix (lowerCuspMatrix (u:Eis)) • upperPoint z v hv)=
      (4:ℂ)⁻¹*(eisenstein (integralComplexMatrix (lowerCuspMatrix (u:Eis))*upperSection z v hv) s+
        ∑n:Fin 3,eisenstein (integralComplexMatrix (unitCuspDiagonal (-u))*
          integralComplexMatrix (lowerCuspMatrix (-(u:Eis)*(1+(n.val:Eis)*(u:Eis))))*
            upperSection (z+eisEmbedding (↑u⁻¹:Eis)) v hv) s) := by
  rw [sourceEisenstein_four_cusps]
  simp only [←mul_smul,hyperbolicEisenstein_fixed_upper]
  apply congrArg (fun c=>4⁻¹*(eisenstein
    (integralComplexMatrix (lowerCuspMatrix u)*upperSection z v hv) s+c))
  apply Finset.sum_congr rfl
  intro n hn
  rw [←mul_assoc,rational_cusp_lower_section]

theorem sourceEisenstein_primitive_lower_four (u t:Eisˣ)
    (hu: u ^2+(u:Eis)+1=0)
    (ht:- u *(1+2* u)=onceCuspScale t)
    (z) (v:ℝ) (hv:0<v) (s) :
    sourceEisenstein s (integralComplexMatrix (lowerCuspMatrix (u:Eis)) • upperPoint z v hv)=
      (4:ℂ)⁻¹*(eisenstein (integralComplexMatrix (lowerCuspMatrix (u:Eis))*upperSection z v hv) s+
        eisenstein (integralComplexMatrix (unitCuspDiagonal (-u))*
          integralComplexMatrix (lowerCuspMatrix (-(u:Eis)))*upperSection (z+eisEmbedding (↑u⁻¹:Eis)) v hv) s+
        eisenstein (integralComplexMatrix (unitCuspDiagonal (-u))*
          integralComplexMatrix (lowerCuspMatrix 1)*upperSection (z+eisEmbedding (↑u⁻¹:Eis)) v hv) s+
        eisenstein (integralComplexMatrix (unitCuspDiagonal (-u))*
          integralComplexMatrix (lowerCuspMatrix (onceCuspScale t))*
            upperSection (z+eisEmbedding (↑u⁻¹:Eis)) v hv) s) := by
  rw [sourceEisenstein_unit_lower,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    zero_mul,add_zero,mul_one,show -(u:Eis)*(1+1*(u:Eis))=1 by linear_combination -hu,ht]
  ring

lemma integrable_fixed_left_Eisenstein_fourier (g) (v) (hv:0<v) (s) (hs:2<s.re) (b freq) :
    IntegrableOn (fun z =>eisenstein (g*upperSection (z+b) v hv) s*ShortDraftTrace.breveE (-freq*z)) periodDomain := by
  apply periodDomain_integrable_of_continuous
  apply (show Continuous (fun z:ℂ=>eisenstein (g*upperSection (z+b) v hv) s) by
      have hc:Continuous (fun z:ℂ=>(⟨(z+b,v),hv⟩:UpperCoordinates)):=by fun_prop
      simpa only [hyperbolicEisenstein_fixed_upper] using show Continuous (fun z:ℂ=>hyperbolicEisenstein s (g • upperPoint (z+b) v hv)) by
          simpa only [Function.comp_def] using
            ((hyperbolicEisenstein_continuous s hs).comp (continuous_translatedUpperCoordinates g)).comp hc).mul
  change Continuous (fun z=>Complex.exp (2*Real.pi*Complex.I*(-freq*z +starRingEnd ℂ (-freq*z))))
  fun_prop

end

def ramifiedCuspGaussSeries (b) (h:Eis)
    (hf: 3 ∣h-onceCuspScale (ramifiedCuspScaleUnit b)) (s)  :=
  4 ⁻¹*(unitCuspGaussSeries 1 (ramifiedCuspRoot b) h s+
    ShortDraftTrace.breveE (ninthCuspFrequency h*eisEmbedding (↑(ramifiedCuspRoot b)⁻¹))*
      (unitCuspGaussSeries (- ramifiedCuspRoot b) (- ramifiedCuspRoot b) h s+
        unitCuspGaussSeries (- ramifiedCuspRoot b) 1 h s+
          onceCuspGaussSeries (- ramifiedCuspRoot b) (ramifiedCuspScaleUnit b) h hf s))

theorem finite_unramified_residue {ι } [Fintype ι] [DecidableEq ι]
    (index:ι→Eis) (coefficient:ι→ℂ→ℂ)
    (hc:∀i s,1<s.re→AnalyticAt ℂ (coefficient i) s)
    (f) (R)
    (hf:∀s,1<s.re→0<s.im→AnalyticAt ℂ f s)
    (hlim:Tendsto (fun s =>(s-4/3)*f s) (𝓝[≠] (4/3)) (𝓝 R))
    (hinit:∀s:ℂ,4<s.re→0<s.im→
      f s=∑i,coefficient i s*unramifiedCubicGaussSeries s (index i)) :
    R=∑i,coefficient i (4/3)*unramifiedGaussResidue (index i) := by
  let H:ι→ℂ→ℂ:=fun i s=>cuspWhittakerHeightFactor s (3*index i)
  let G:ι→ℂ→ℂ:=fun i s=>translatedCuspFamily (3*index i) oppositeSource 2 3
    (by norm_num) (by norm_num) s
  let D:ℂ→ℂ:=fun s=>∏i,H i s
  let E:ι→ℂ→ℂ:=fun i s=>∏j∈Finset.univ.erase i,H j s
  have hH:∀i s,1<s.re→AnalyticAt ℂ (H i) s:=fun i s hs=>
    cuspWhittakerHeightFactor_analyticAt (3*index i) s hs
  have hD:∀s,1<s.re→AnalyticAt ℂ D s:=by fun_prop
  have hE:∀i s,1<s.re→AnalyticAt ℂ (E i) s:=by fun_prop
  have hprod (i:ι) (s:ℂ):H i s*E i s=D s:=by
    exact Finset.mul_prod_erase Finset.univ (fun j=>H j s) (Finset.mem_univ i)
  let domain:Set ℂ:={s|1<s.re∧0<s.im}
  have ha:AnalyticOnNhd ℂ (fun s=>f s*D s) domain:=fun s hs=>(hf s hs.1 hs.2).mul (hD s hs.1)
  have hopen:IsOpen {s:ℂ|4<s.re∧0<s.im}:=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have heq:=ha.eqOn_of_preconnected_of_eventuallyEq (by
      intro s hs
      apply Finset.analyticAt_fun_sum
      intro i hi
      exact ((hc i s hs.1).mul (translatedCuspFamily_analyticAt_nonreal (3*index i)
        oppositeSource 2 3 (by norm_num) (by norm_num) s hs.1.ne' hs.2.ne')).mul (hE i s hs.1)) (((convex_Ioi 1).linear_preimage Complex.reCLM.toLinearMap).inter
              ((convex_Ioi 0).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
    (show (5+Complex.I:ℂ)∈domain by norm_num [domain]) (show (fun s=>f s*D s)=ᶠ[𝓝 (5+Complex.I:ℂ)] fun s=>∑i,coefficient i s*G i s*E i s by
        filter_upwards [hopen.mem_nhds (by norm_num)] with s hs
        rw [hinit s hs.1 hs.2,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [G]
        rw [translatedCuspFamily_opposite_initial (index i) s hs.1 hs.2]
        grind)
  have hl:=(hlim.mul ((hD _ (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).comp upperVertical_tendsto_cubic_punctured
  have hres:=tendsto_nhds_unique_of_eventuallyEq hl ((tendsto_finsetSum Finset.univ (fun i hi=>(show ∀i,Tendsto (fun s=>coefficient i s*((s-4/3)*G i s)*E i s) (𝓝[≠] (4/3:ℂ)) (𝓝 (coefficient i (4/3)*translatedCuspFourier (3*index i) oppositeSource cubicEisensteinResidue*E i (4/3))) by
          intro i
          exact (((hc i (4/3) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
            (translatedCuspFamily_residue_limit (3*index i) oppositeSource 2 3
              (by norm_num) (by norm_num))).mul
                ((hE i (4/3) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)) i)).comp upperVertical_tendsto_cubic_punctured) (show (fun t:ℝ=> ((4/3:ℂ)+(t:ℂ)*Complex.I -4/3)*f ((4/3:ℂ)+(t:ℂ)*Complex.I) * D ((4/3:ℂ)+(t:ℂ)*Complex.I))=ᶠ[𝓝[>] 0] fun t:ℝ=>∑i,coefficient i ((4/3:ℂ)+(t:ℂ)*Complex.I)* (((4/3:ℂ)+(t:ℂ)*Complex.I -4/3)*G i ((4/3:ℂ)+(t:ℂ)*Complex.I))* E i ((4/3:ℂ)+(t:ℂ)*Complex.I) by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have he:=heq (show (4/3:ℂ)+(t:ℂ)*Complex.I∈domain by
        constructor
        · norm_num
        · simpa using ht)
      dsimp only at he
      rw [mul_assoc,he,Finset.mul_sum]
      ring)
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i hi=>
        cuspWhittakerHeightFactor_center_ne_zero (3*index i)))
  rw [Finset.sum_mul]
  refine hres.trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  change coefficient i _*translatedCuspFourier (3*index i) oppositeSource
    cubicEisensteinResidue*E i _=coefficient i _*
      (translatedCuspFourier (3*index i) oppositeSource cubicEisensteinResidue/H i _)*D _
  rw [←hprod i _]
  field_simp [show H i _≠0 from cuspWhittakerHeightFactor_center_ne_zero (3*index i)]

open CubicKubota

open scoped MatrixGroups

section
variable (M : SL(2,ℂ)) (a b : ℝ) (ha : 0<a) (ρ : BoundedContinuousFunction ℝ ℂ) (freq : ℂ)

def sourceArbitraryHeightFamily (s)  :=
  24 ⁻¹*∑i:RationalBruhatIndex,arbitraryCuspHeightFamily
    (rationalComplex (rationalBruhatRep i)*M) a b ha ρ freq s

def sourceArbitraryHeightFourier  :=
  (24:ℂ)⁻¹ • ∑i:RationalBruhatIndex,arbitraryCuspHeightFourier
    (rationalComplex (rationalBruhatRep i)*M) a b ha ρ freq

lemma sourceArbitraryHeightFamily_analyticAt (s) (hs:1<s.re) (hi:0<s.im) :
    AnalyticAt ℂ (sourceArbitraryHeightFamily M a b ha ρ freq) s := by
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro i hi'
  exact (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=KernelQuotientL2) (F:=ℂ)
      (arbitraryCuspHeightFourier (OAI.CubicEisenstein.rationalComplex (OAI.CubicKubota.rationalBruhatRep i) * M) a b ha ρ freq) _).comp_of_eq
        (kernelLocalCorrectedSeed_analyticAt_nonreal _
          (arbitraryCuspQuotientCompact_isCompact (OAI.CubicEisenstein.rationalComplex (OAI.CubicKubota.rationalBruhatRep i) * M) a b ha)
          2 3 (by norm_num) (by norm_num) s hs.ne' hi.ne') rfl

lemma sourceArbitraryHeightFamily_residue_limit :
    Tendsto (fun s =>(s-4/3)*sourceArbitraryHeightFamily M a b ha ρ freq s)
      (𝓝[≠] (4/3)) (𝓝 (sourceArbitraryHeightFourier M a b ha ρ freq cubicEisensteinResidue)) := by
  convert (tendsto_finsetSum Finset.univ (fun i hi=>
        show Tendsto (fun s : ℂ => (s-4/3)*arbitraryCuspHeightFamily (rationalComplex (rationalBruhatRep i)*M) a b ha ρ freq s) (𝓝[≠] (4/3:ℂ)) (𝓝 (arbitraryCuspHeightFourier (rationalComplex (rationalBruhatRep i)*M) a b ha ρ freq cubicEisensteinResidue)) by
            have hh := (arbitraryCuspHeightFourier (rationalComplex (rationalBruhatRep i)*M) a b ha ρ freq).continuous.continuousAt.tendsto.comp
              (cubicEisensteinResidue_local_limit _ (arbitraryCuspQuotientCompact_isCompact (rationalComplex (rationalBruhatRep i)*M) a b ha))
            simpa only [Function.comp_def,map_smul,smul_eq_mul,arbitraryCuspHeightFourier_restrict,
              arbitraryCuspHeightFamily] using hh)).const_mul 24⁻¹ using 1
  · funext s
    rw [sourceArbitraryHeightFamily,←Finset.mul_sum]
    ring
  · simp only [sourceArbitraryHeightFourier,_root_.smul_apply,
      _root_.sum_apply,smul_eq_mul]

end

lemma sourceProjection_integral (f) (hf:Continuous f)
    (M) (a b) (ha:0<a) (ρ) (freq) :
    ∫w in cuspPeriodStrip a b,sourceProjection f (M•w)*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume =
      24 ⁻¹*∑i:RationalBruhatIndex,∫w in cuspPeriodStrip a b,
        f ((rationalComplex (rationalBruhatRep i)*M)•w)*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume := by
  have hi (i:RationalBruhatIndex) : IntegrableOn
      (fun w=>f ((rationalComplex (rationalBruhatRep i)*M)•w)*arbitraryCuspWeightedPhase ρ freq w)
      (cuspPeriodStrip a b) hyperbolicVolume :=
    (((hf.comp (continuous_hyperbolic_action _)).mul (arbitraryCuspWeightedPhase_continuous ρ freq)).continuousOn.integrableOn_compact (cuspHeightCompact_isCompact a b ha)).mono_set
        (cuspPeriodStrip_subset_heightCompact a b ha)
  calc
    _ = ∫w in cuspPeriodStrip a b,24⁻¹*∑i:RationalBruhatIndex,
        f ((rationalComplex (rationalBruhatRep i)*M)•w)*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w=>by
        dsimp only
        rw [sourceProjection_eq_twentyFour]
        simp only [rationalComplex,MonoidHom.comp_apply,mul_smul]
        rw [←Finset.sum_mul]
        ring)
    _ = _ := by rw [integral_const_mul,integral_finsetSum _ (fun i hi'=>hi i)]

variable (M : SL(2,ℂ)) (a b : ℝ) (ha : 0<a) (ρ : BoundedContinuousFunction ℝ ℂ) (freq : ℂ)

lemma sourceArbitraryHeightFamily_initial (s) (hs:4<s.re) (hi:0<s.im) :
    sourceArbitraryHeightFamily M a b ha ρ freq s=
      ∫w in cuspPeriodStrip a b,sourceEisenstein s (M•w)*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume := by
  rw [sourceEisenstein,sourceProjection_integral _ (hyperbolicEisenstein_continuous s (by linarith)) M a b ha ρ freq]
  unfold sourceArbitraryHeightFamily
  congr 1
  apply Finset.sum_congr rfl
  intro i hi'
  rw [arbitraryCuspHeightFamily,arbitraryCuspHeightFourier_integral]
  apply integral_congr_ae
  filter_upwards [(arbitraryCusp_quasiMeasurePreserving (OAI.CubicEisenstein.rationalComplex (OAI.CubicKubota.rationalBruhatRep i) * M) a b ha).ae_eq_comp
        (cubicEisensteinLocalFamily_initial_ae (arbitraryCuspQuotientCompact (OAI.CubicEisenstein.rationalComplex (OAI.CubicKubota.rationalBruhatRep i) * M) a b)
          (arbitraryCuspQuotientCompact_isCompact (OAI.CubicEisenstein.rationalComplex (OAI.CubicKubota.rationalBruhatRep i) * M) a b ha) s hs hi),ae_restrict_mem (cuspPeriodStrip_measurable a b)] with w hw hwm
  dsimp only [Function.comp_def] at hw
  rw [hw,Set.indicator_of_mem (arbitraryCusp_mem_compact (OAI.CubicEisenstein.rationalComplex (OAI.CubicKubota.rationalBruhatRep i) * M) a b ha w hwm),kernelQuotientEisenstein_mk]

lemma arbitraryCuspHeightFourier_residue_integral :
    arbitraryCuspHeightFourier M a b ha ρ freq cubicEisensteinResidue=
      ∫w in cuspPeriodStrip a b,cubicResidualFunction (M•w)*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume := by
  rw [arbitraryCuspHeightFourier_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((measurePreserving_smul M hyperbolicVolume).quasiMeasurePreserving.ae_eq_comp
        cubicEisensteinResidue_continuous_representative)] with w hw
  grind

lemma sourceArbitraryHeightFourier_residue_integral :
    sourceArbitraryHeightFourier M a b ha ρ freq cubicEisensteinResidue=
      ∫w in cuspPeriodStrip a b,cubicSourceResidualFunction (M•w)*arbitraryCuspWeightedPhase ρ freq w∂hyperbolicVolume := by
  rw [cubicSourceResidualFunction,sourceProjection_integral _ cubicResidualFunction_continuous M a b ha ρ freq]
  simp only [sourceArbitraryHeightFourier,_root_.smul_apply,
    _root_.sum_apply,smul_eq_mul,arbitraryCuspHeightFourier_residue_integral]
