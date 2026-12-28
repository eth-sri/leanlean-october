module

public import OAI.NumberTheory.DirichletL.RowCompletion.ThetaNonvanishing
public import OAI.NumberTheory.DirichletL.Eisenstein.CuspResidues

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount Ideal NumberField UniqueFactorizationMonoid Set

open scoped Topology Classical

namespace CubicEisenstein

section

open CubicKubota

open scoped MatrixGroups

variable (M : levelThree)

lemma globalKubotaKernel_conjugate_mem (N : globalKubotaKernel) :
    (M:SL(2,ActualEisensteinCubic.O))* N *(M:SL(2,ActualEisensteinCubic.O))⁻¹∈globalKubotaKernel := by
  obtain ⟨n,hn,hnval⟩ := N.property
  change n=(N:SL(2,ActualEisensteinCubic.O)) at hnval
  refine ⟨M*n*M⁻¹,?_,?_⟩
  · change finiteCubicMultiplier (M*n*M⁻¹)=1
    change finiteCubicMultiplier n=1 at hn
    simp only [map_mul,map_inv,hn,mul_one,mul_inv_cancel]
  · change (M:SL(2,ActualEisensteinCubic.O))*n*(M:SL(2,ActualEisensteinCubic.O))⁻¹=_
    grind

def kernelConjugate : globalKubotaKernel ≃* globalKubotaKernel where
  toFun N := ⟨(M:SL(2,ActualEisensteinCubic.O))*(N:SL(2,ActualEisensteinCubic.O))*(M:SL(2,ActualEisensteinCubic.O))⁻¹,globalKubotaKernel_conjugate_mem M N⟩
  invFun N := ⟨(M⁻¹:levelThree)*(N:SL(2,ActualEisensteinCubic.O))*(M⁻¹:levelThree)⁻¹,globalKubotaKernel_conjugate_mem M⁻¹ N⟩
  left_inv N := by apply Subtype.ext; simp [mul_assoc]
  right_inv N := by apply Subtype.ext; simp [mul_assoc]
  map_mul' N P := by simp

lemma level_action_respects_kernel (u v)
    (h : (integralOrbitRel globalKubotaKernel).r u v) :
    (integralOrbitRel globalKubotaKernel).r (complexMatrix M • u) (complexMatrix M • v) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨kernelConjugate M N,?_⟩
  change integralComplexMatrix (M*N*(M:SL(2,ActualEisensteinCubic.O))⁻¹) •
    complexMatrix M • u =complexMatrix M • v
  rw [map_mul,map_mul,map_inv,mul_smul,mul_smul]
  change complexMatrix M • integralComplexMatrix N •
    (complexMatrix M)⁻¹ • complexMatrix M • u =_
  rw [inv_smul_smul,hN]

def kernelLevelAction : KernelQuotient→KernelQuotient :=
  Quotient.map' (fun w => complexMatrix M • w) (level_action_respects_kernel M)

lemma kernelLevelAction_mk (w) :
    kernelLevelAction M (integralOrbitProjection globalKubotaKernel w)=
      integralOrbitProjection globalKubotaKernel (complexMatrix M • w) := rfl

lemma kernelLevelAction_continuous : Continuous (kernelLevelAction M) :=
  (continuous_hyperbolic_action (complexMatrix M)).quotient_map' (level_action_respects_kernel M)

lemma kernelLevelAction_eisenstein (s) (hs : 2<s.re)
    (q) :
    kernelQuotientEisenstein s hs (kernelLevelAction M q)=
      complexCharacter M*kernelQuotientEisenstein s hs q := by
  induction q using Quotient.inductionOn with
  | _ w =>
    exact hyperbolicEisenstein_automorphy M s hs w

lemma kernelLevelAction_seed (a b) (s) (q) :
    kernelQuotientSeed a b s (kernelLevelAction M q)=complexCharacter M*kernelQuotientSeed a b s q := by
  induction q using Quotient.inductionOn with
  | _ w => exact smoothCuspSeed_automorphy a b s M w

lemma kernelLevelAction_measurePreserving :
    MeasurePreserving (kernelLevelAction M) (integralQuotientVolume globalKubotaKernel)
      (integralQuotientVolume globalKubotaKernel) := by
  refine ⟨(kernelLevelAction_continuous M).measurable,?_⟩
  let act : HyperbolicSpace→HyperbolicSpace := fun w => complexMatrix M • w
  change Measure.map (kernelLevelAction M)
    (Measure.map (integralOrbitProjection globalKubotaKernel)
      (hyperbolicVolume.restrict (hyperbolicFundamentalSet globalKubotaKernel)))=_
  rw [Measure.map_map (kernelLevelAction_continuous M).measurable
    (measurable_integralOrbitProjection _),show kernelLevelAction M ∘ integralOrbitProjection globalKubotaKernel= integralOrbitProjection globalKubotaKernel ∘ act by
        ext w
        rfl,
    ←Measure.map_map (measurable_integralOrbitProjection _) (continuous_hyperbolic_action _).measurable]
  rw [((measurePreserving_smul (complexMatrix M) hyperbolicVolume).restrict_image_emb
        (measurableEmbedding_const_smul (complexMatrix M)) (hyperbolicFundamentalSet globalKubotaKernel)).map_eq]
  exact integralQuotientVolume_independent globalKubotaKernel globalKubotaKernel_le_levelThree _
    (by
        apply (hyperbolicFundamentalSet_isFundamentalDomain globalKubotaKernel
          globalKubotaKernel_le_levelThree).image_of_equiv (MulAction.toPerm (complexMatrix M))
          (by
            exact (measurePreserving_smul (complexMatrix M)⁻¹ hyperbolicVolume).quasiMeasurePreserving)
          (kernelConjugate M⁻¹).toEquiv
        intro N w
        change complexMatrix M • integralComplexMatrix
          (M⁻¹*N*M⁻¹⁻¹) • w =
            integralComplexMatrix N • complexMatrix M • w
        simp only [Subgroup.coe_inv,map_mul,map_inv]
        change complexMatrix M • ((complexMatrix M)⁻¹*integralComplexMatrix N*
          (complexMatrix M)⁻¹ ⁻¹) • w =_
        simp only [inv_inv,mul_smul,smul_inv_smul])

end

open CubicKubota

section
variable (M : levelThree)

def kernelLevelPullback : KernelQuotientL2 →ₗᵢ[ℂ] KernelQuotientL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (kernelLevelAction M) (kernelLevelAction_measurePreserving M)

lemma kernelLevelPullback_ae_eq (F) :
    kernelLevelPullback M F=ᵐ[integralQuotientVolume globalKubotaKernel]
      fun q => F (kernelLevelAction M q) :=
  Lp.coeFn_compMeasurePreserving F (kernelLevelAction_measurePreserving M)

end

lemma kernelCorrection_character_of_initial_overlap (M : levelThree) (a b : ℝ)
    (ha : 0<a) (hab : a<b)
    (hoverlap : ∀s : ℂ, ∀hs : 4<s.re, 0<s.im →
      kernelEisensteinL2Correction a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
        fun q => kernelQuotientEisenstein s (by linarith) q-kernelQuotientSeed a b s q) :
    ∀s∈cuspUpperParameterRegion,
      kernelLevelPullback M (kernelEisensteinL2Correction a b ha hab s)=
        complexCharacter M • kernelEisensteinL2Correction a b ha hab s := by
  have hc : AnalyticOnNhd ℂ (kernelEisensteinL2Correction a b ha hab) cuspUpperParameterRegion := by
    intro s hs
    exact kernelEisensteinL2Correction_analyticAt_nonreal a b ha hab s (by linarith [hs.1]) hs.2.ne'
  have hl : AnalyticOnNhd ℂ (fun s => kernelLevelPullback M (kernelEisensteinL2Correction a b ha hab s))
      cuspUpperParameterRegion := by
    intro s hs
    exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2) (F := KernelQuotientL2)
      (kernelLevelPullback M).toContinuousLinearMap _).comp_of_eq (hc s hs) rfl
  have hV : IsOpen {s : ℂ | 4<s.re ∧ 0<s.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  exact hl.eqOn_of_preconnected_of_eventuallyEq (show AnalyticOnNhd ℂ (fun s => complexCharacter M • kernelEisensteinL2Correction a b ha hab s) cuspUpperParameterRegion by fun_prop) cuspUpperParameterRegion_convex.isPreconnected
    (by norm_num [cuspUpperParameterRegion]) (show (fun s => kernelLevelPullback M (kernelEisensteinL2Correction a b ha hab s)) =ᶠ[𝓝 (5+Complex.I)] (fun s => complexCharacter M • kernelEisensteinL2Correction a b ha hab s) by
        filter_upwards [hV.mem_nhds (by norm_num)] with s hs
        have hF := (hoverlap s hs.1 hs.2)
        apply Lp.ext
        filter_upwards [kernelLevelPullback_ae_eq M (OAI.CubicEisenstein.kernelEisensteinL2Correction a b ha hab s),((kernelLevelAction_measurePreserving M).quasiMeasurePreserving.ae_eq_comp hF),hF,Lp.coeFn_smul (complexCharacter M) (OAI.CubicEisenstein.kernelEisensteinL2Correction a b ha hab s)]
          with q hp hc hf hsmul
        change _=complexCharacter M*(OAI.CubicEisenstein.kernelEisensteinL2Correction a b ha hab s) q at hsmul
        rw [hp,hsmul,hf]
        dsimp only [Function.comp_def] at hc
        rw [hc,kernelLevelAction_eisenstein,kernelLevelAction_seed,mul_sub])

lemma thetaApproach_tendsto_complex_punctured :
    Tendsto (fun t : ℝ => 4/3 + t + t *Complex.I)
      (𝓝[>] 0) (𝓝[≠] (4/3)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := ((show Continuous (fun t : ℝ => 4/3 +t+t*Complex.I) by fun_prop).tendsto 0).mono_left (show 𝓝[>] 0≤𝓝 0 from nhdsWithin_le_nhds)
    simpa  using ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    change 4/3 +t+t*Complex.I≠ 4/3
    intro he
    have him := congrArg Complex.im he
    simp at him
    linarith

lemma kernelCuspAverageFamily_eq_of_initial_overlap (a b) (ha : 0<a) (hab : a<b)
    (s) (hs : 2<s.re)
    (hoverlap : kernelEisensteinL2Correction a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
      fun q => kernelQuotientEisenstein s hs q-kernelQuotientSeed a b s q) :
    kernelCuspAverageFamily a b ha hab s=
      ∫w in cuspPeriodStrip 5 6,hyperbolicEisenstein s w∂hyperbolicVolume := by
  rw [kernelCuspAverageFamily_actual_integral]
  apply integral_congr_ae
  filter_upwards [(kernelProjection_cuspPeriodStrip_measurePreserving 5 6 (by norm_num)).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (show kernelCorrectedSeed a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel] kernelQuotientEisenstein s hs by
          filter_upwards [hoverlap] with q hq
          change kernelQuotientSeed a b s q+kernelEisensteinL2Correction a b ha hab s q=_
          grind) (s := kernelCuspStripSet))] with w hw
  exact hw.trans (kernelQuotientEisenstein_mk s hs w)

lemma kernelEisensteinResidueVector_nonzero_character_of_initial_overlap (a b : ℝ)
    (ha : 0<a) (hab : a<b)
    (hoverlap : ∀s : ℂ, ∀hs : 4<s.re, 0<s.im →
      kernelEisensteinL2Correction a b ha hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
        fun q => kernelQuotientEisenstein s (by linarith) q-kernelQuotientSeed a b s q) :
    kernelEisensteinResidueVector a b ha hab≠0 ∧
      ∀M : levelThree,kernelLevelPullback M (kernelEisensteinResidueVector a b ha hab)=
        complexCharacter M • kernelEisensteinResidueVector a b ha hab := by
  constructor
  · apply kernelEisensteinResidueVector_ne_zero_of_overlap a b ha hab
    grind [kernelCuspAverageFamily_eq_of_initial_overlap]
  · intro M
    have hlim := (kernelEisensteinResidueVector_limit a b ha hab).comp thetaApproach_tendsto_complex_punctured
    exact tendsto_nhds_unique_of_eventuallyEq ((kernelLevelPullback M).continuous.continuousAt.tendsto.comp hlim) (hlim.const_smul (complexCharacter M)) (show (fun t : ℝ => kernelLevelPullback M (((4/3:ℂ)+(t:ℂ)+(t:ℂ)*Complex.I-4/3) • kernelEisensteinL2Correction a b ha hab ((4/3:ℂ)+(t:ℂ)+(t:ℂ)*Complex.I))) =ᶠ[𝓝[>] (0:ℝ)] (fun t : ℝ => complexCharacter M • (((4/3:ℂ)+(t:ℂ)+(t:ℂ)*Complex.I-4/3) • kernelEisensteinL2Correction a b ha hab ((4/3:ℂ)+(t:ℂ)+(t:ℂ)*Complex.I))) by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hs : (4/3:ℂ)+(t:ℂ)+(t:ℂ)*Complex.I∈cuspUpperParameterRegion := by
          simp only [cuspUpperParameterRegion,Set.mem_ofPred_eq,Complex.add_re,Complex.add_im,
            Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
            Complex.I_im,mul_zero,mul_one,sub_zero,add_zero]
          norm_num
          exact ht
        rw [map_smul,kernelCorrection_character_of_initial_overlap M a b ha hab hoverlap _ hs]
        exact smul_comm _ _ _)

end CubicEisenstein

namespace QuadraticAllOddCRT

open QuadraticGaussRay hiding O

open ActualEisensteinCoordinates hiding O omega

open EisensteinEPrimaryPhase (Coord odd)

def quadraticRayExponent (r : Coord) : ZMod 4 :=
  if r∈({(0,1),(0,3),(1,0),(1,1),(3,0),(3,3)} : Finset Coord) then 0
  else if r∈({(1,2),(1,3),(2,3)} : Finset Coord) then 1 else 3

def fourthRoot (a : ZMod 4)  := Complex.I^(a.val:ℤ)

lemma fourthRoot_add (a b) : fourthRoot (a+b)=fourthRoot a*fourthRoot b := by
  unfold fourthRoot
  rw [←zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_mod_four
  push_cast
  simp

variable (r : Coord)

lemma quadraticRayValue_eq_fourthRoot (hr : odd r) :
    quadraticRayValue r=fourthRoot (quadraticRayExponent r) := by
  have hcmp (a b : ZMod 4) : a=b ↔ a.val=b.val :=
    (ZMod.val_injective 4).eq_iff.symm
  have hcases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases r with ⟨a,b⟩
  rcases hcases a with rfl | rfl | rfl | rfl <;>
    rcases hcases b with rfl | rfl | rfl | rfl <;>
    norm_num [EisensteinEPrimaryPhase.odd,ZMod.val_zero,ZMod.val_one_eq_one_mod,ZMod.val_ofNat] at hr <;>
    norm_num [quadraticRayExponent,fourthRoot,EisensteinEPrimaryPhase.odd,
      quadraticRayValue,breveGaussianFourTerms_formula,Prod.mk.injEq,hcmp,
      ZMod.val_zero,ZMod.val_one_eq_one_mod,ZMod.val_ofNat,
      Complex.I_sq,Complex.I_pow_three,Complex.inv_I,zpow_neg] <;>
    ring_nf

variable (s : Coord)

def quadraticRaySign  :=
  if odd r ∧ odd s then
    if quadraticRayExponent (EisensteinEPrimaryPhase.mul r s)=
      quadraticRayExponent r+quadraticRayExponent s then 1 else -1
  else 0

section
variable (t : Coord)

lemma quadraticRaySign_mul_left :
    quadraticRaySign (EisensteinEPrimaryPhase.mul r s) t=
      quadraticRaySign r t*quadraticRaySign s t := by
  have h : ∀r s t : Coord,
      quadraticRaySign (EisensteinEPrimaryPhase.mul r s) t=
        quadraticRaySign r t*quadraticRaySign s t := by decide
  grind

lemma quadraticRaySign_mul_right :
    quadraticRaySign r (EisensteinEPrimaryPhase.mul s t)=
      quadraticRaySign r s*quadraticRaySign r t := by
  have h : ∀r s t : Coord,
      quadraticRaySign r (EisensteinEPrimaryPhase.mul s t)=
        quadraticRaySign r s*quadraticRaySign r t := by decide
  grind

end

lemma quadraticRaySign_symm : quadraticRaySign r s=quadraticRaySign s r := by
  have h : ∀r s : Coord,quadraticRaySign r s=quadraticRaySign s r := by decide
  grind

variable (hr : odd r) (hs : odd s)
include hr hs

lemma quadraticRaySign_sq :
    quadraticRaySign r s^2=1 := by
  unfold quadraticRaySign
  grind

lemma quadraticRaySign_exponent :
    quadraticRayExponent (EisensteinEPrimaryPhase.mul r s)=
      (if quadraticRaySign r s=1 then 0 else 2)+quadraticRayExponent r+quadraticRayExponent s := by
  have h : ∀r s : Coord,odd r → odd s →
      quadraticRayExponent (EisensteinEPrimaryPhase.mul r s)=
        (if quadraticRaySign r s=1 then 0 else 2)+quadraticRayExponent r+quadraticRayExponent s := by decide
  grind

lemma quadraticRaySign_root :
    fourthRoot (if quadraticRaySign r s=1 then 0 else 2)= quadraticRaySign r s := by
  by_cases he : quadraticRayExponent (EisensteinEPrimaryPhase.mul r s)=
      quadraticRayExponent r+quadraticRayExponent s
  · norm_num [quadraticRaySign,hr,hs,he,fourthRoot,ZMod.val_zero,ZMod.val_ofNat,Complex.I_sq]
  · norm_num [quadraticRaySign,hr,hs,he,fourthRoot,ZMod.val_zero,ZMod.val_ofNat,Complex.I_sq]

lemma odd_mul : odd (EisensteinEPrimaryPhase.mul r s) := by
  have h : ∀r s : Coord,odd r → odd s → odd (EisensteinEPrimaryPhase.mul r s) := by decide
  grind

theorem quadraticRayValue_mul :
    quadraticRayValue (EisensteinEPrimaryPhase.mul r s)=
      quadraticRaySign r s *quadraticRayValue r*quadraticRayValue s := by
  grind [quadraticRayValue_eq_fourthRoot, odd_mul, quadraticRaySign_exponent, fourthRoot_add, quadraticRaySign_root]

end QuadraticAllOddCRT

namespace CanonicalRowCompletion

section

open CompletedGauss hiding O

open CanonicalQuadraticSieve hiding O

open CubicJacobiGlobal hiding O

open QuadraticGaussRay hiding O

open QuadraticAllOddCRT

open ActualEisensteinCoordinates hiding O omega

section
variable (I : Ideal ActualEisensteinCubic.O) (hI : Supported I)
include hI

lemma supported_factors_good :
    ∀P∈normalizedFactors I,P.IsMaximal ∧ lambda∉P ∧ ringChar (ActualEisensteinCubic.O⧸P)≠2 := by
  intro P hP
  have hp := prime_of_normalized_factor P hP
  exact ⟨(Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero,hI.2 P hP⟩

lemma idealRowHom_one_supported : idealRowHom 1 I=1 := by
  simpa using CanonicalUnitEuler.idealRowHom_unit_norm 1 I hI.1 (supported_factors_good I hI)

end

variable (p : ActualEisensteinCubic.O)

lemma supported_prime_data (hp : Prime p) (hs : Supported (Ideal.span {p})) :
    lambda∉ Ideal.span {p} ∧ ringChar (ActualEisensteinCubic.O⧸Ideal.span {p})≠2 := by
  let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  exact hs.2 _ ((Ideal.mem_normalizedFactors_iff hs.1).mpr ⟨inferInstance,le_rfl⟩)

lemma supported_residue_odd (hs : Supported (Ideal.span {p})) : EisensteinEPrimaryPhase.odd (residue p) :=
  (ActualEisensteinCoordinates.odd_residue_iff_not_two_dvd p).mpr ((supported_span_iff p).mp hs).2

theorem idealRowHom_prime_reciprocity (q) (hp : Prime p) (hq : Prime q)
    (hprimaryP : lambda^2∣p-1) (hprimaryQ : lambda^2∣q-1)
    (hsP : Supported (Ideal.span {p})) (hsQ : Supported (Ideal.span {q})) :
    idealRowHom q (Ideal.span {p})=
      quadraticRaySign (residue p) (residue q) *idealRowHom p (Ideal.span {q}) := by
  let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq.irreducible
  obtain ⟨hgP,hcP⟩ := supported_prime_data p hp hsP
  obtain ⟨hgQ,hcQ⟩ := supported_prime_data q hq hsQ
  by_cases he : (Ideal.span {p}:Ideal ActualEisensteinCubic.O)=Ideal.span {q}
  · have hqp : q∈(Ideal.span {p}:Ideal ActualEisensteinCubic.O) := by rw [he];simp
    rw [idealRowHom_prime q _ hgP,idealRowHom_prime p _ hgQ,
      Ideal.Quotient.eq_zero_iff_mem.mpr hqp,Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [←he]
          simp)]
    simp
  · have hcop : IsCoprime (Ideal.span {p}:Ideal ActualEisensteinCubic.O) (Ideal.span {q}) := Ideal.isCoprime_of_isMaximal he
    have hqp : q∉(Ideal.span {p}:Ideal ActualEisensteinCubic.O) := by
      intro h
      apply he
      exact ((inferInstance : (Ideal.span {q}).IsMaximal).eq_of_le
        (Ideal.IsMaximal.ne_top inferInstance)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))).symm
    have h2 : idealRowHom q (Ideal.span {p})^2=idealRowHom p (Ideal.span {q})^2 := by
      rw [idealRowHom_square,idealRowHom_square]
      exact congrArg ConcreteTraceCRT.eisEmbedding (symbol_reciprocity q p hq.ne_zero hp.ne_zero hprimaryQ hprimaryP)
    have h6 : idealRowHom q (Ideal.span {p})^6=1 := by
      rw [idealRowHom_prime q _ hgP]
      have h := canonicalSextic_sixth_power_mask (Ideal.span {p}) hgP q
      grind
    have hcross := quadratic_ray_cross p q hp.ne_zero hq.ne_zero hcop hcP hcQ
    rw [residue_mul,quadraticRayValue_mul _ _ (supported_residue_odd p hsP) (supported_residue_odd q hsQ)] at hcross
    have h3 (x y : ActualEisensteinCubic.O) (hg : lambda∉ Ideal.span {x}) [(Ideal.span {x}).IsMaximal] :
        idealRowHom y (Ideal.span {x})^3=
          character (Ideal.span {x}) (Ideal.Quotient.mk (Ideal.span {x}) y) := by
      rw [idealRowHom_prime y _ hg,←MulChar.pow_apply' _ (by decide),actualSextic_cube_quadratic]
    have hc : idealRowHom q (Ideal.span {p})^3*idealRowHom p (Ideal.span {q})^3=
        quadraticRaySign (residue p) (residue q) := by
      rw [h3 p q hgP,h3 q p hgQ]
      apply mul_right_cancel₀ (quadraticRayValue_ne_zero_of_odd _ (supported_residue_odd p hsP))
      apply mul_right_cancel₀ (quadraticRayValue_ne_zero_of_odd _ (supported_residue_odd q hsQ))
      grind
    grind

end

open CompletedGauss hiding O

open CanonicalQuadraticSieve hiding O

open CubicJacobiGlobal hiding O

open QuadraticAllOddCRT

open ActualEisensteinCoordinates hiding O omega

def sexticReciprocityPhase (a b : ActualEisensteinCubic.O)  :=
  (quadraticRaySign (residue a) (residue b):ℂ)

section
variable (a b c : ActualEisensteinCubic.O)

lemma sexticReciprocityPhase_mul_left :
    sexticReciprocityPhase (a*b) c=sexticReciprocityPhase a c*sexticReciprocityPhase b c := by
  simp only [sexticReciprocityPhase,residue_mul,quadraticRaySign_mul_left,Int.cast_mul]

lemma sexticReciprocityPhase_mul_right :
    sexticReciprocityPhase a (b*c)=sexticReciprocityPhase a b*sexticReciprocityPhase a c := by
  simp only [sexticReciprocityPhase,residue_mul,quadraticRaySign_mul_right,Int.cast_mul]

end

lemma sexticReciprocityPhase_one_right (a : ActualEisensteinCubic.O) (ha : Supported (Ideal.span {a})) :
    sexticReciprocityPhase a 1=1 := by
  simp only [sexticReciprocityPhase,show residue 1=(1,0) by
      rw [show 1=eval 1 0 by simp [eval],residue_eval]
      norm_num,(show ∀r : EisensteinEPrimaryPhase.Coord,EisensteinEPrimaryPhase.odd r → quadraticRaySign r (1,0)=1 by decide) _ (supported_residue_odd a ha),Int.cast_one]

lemma idealRowHom_prime_primary_reciprocity (p b) (hp : Prime p)
    (hprimaryP : lambda^2∣p-1) (hprimaryB : lambda^2∣b-1)
    (hsP : Supported (Ideal.span {p})) (hsB : Supported (Ideal.span {b})) :
    idealRowHom b (Ideal.span {p})=sexticReciprocityPhase p b*idealRowHom p (Ideal.span {b}) := by
  have hb0 : b≠0 := by
    intro h
    apply hsB.1
    simp [h]
  obtain ⟨s,hprod,hfactors⟩ := exists_primary_prime_factorization b hb0 hprimaryB
  rw [←hprod] at hsB ⊢
  clear hprod hb0 hprimaryB b
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero,Ideal.span_singleton_one,←Ideal.one_eq_top,map_one,
      idealRowHom_one_supported _ hsP,sexticReciprocityPhase_one_right p hsP,mul_one]
  | @cons q s ih =>
    have hq := hfactors q (Multiset.mem_cons_self _ _)
    have htail : ∀r∈s,Prime r ∧ lambda^2∣r-1 := by grind
    have hsplit : Supported (Ideal.span {q}) ∧ Supported (Ideal.span {s.prod}) := by
      simpa only [Multiset.prod_cons,←Ideal.span_singleton_mul_span_singleton,supported_mul_iff] using hsB
    rw [Multiset.prod_cons,idealRowHom_argument_mul,←Ideal.span_singleton_mul_span_singleton,
      map_mul,sexticReciprocityPhase_mul_right,
      idealRowHom_prime_reciprocity p q hp hq.1 hprimaryP hq.2 hsP hsplit.1,
      ih hsplit.2 htail]
    simp only [sexticReciprocityPhase]
    ring

theorem idealRowHom_primary_reciprocity (a b)
    (hprimaryA : lambda^2∣a-1) (hprimaryB : lambda^2∣b-1)
    (hsA : Supported (Ideal.span {a})) (hsB : Supported (Ideal.span {b})) :
    idealRowHom b (Ideal.span {a})=sexticReciprocityPhase a b*idealRowHom a (Ideal.span {b}) := by
  have ha0 : a≠0 := by
    intro h
    apply hsA.1
    simp [h]
  obtain ⟨s,hprod,hfactors⟩ := exists_primary_prime_factorization a ha0 hprimaryA
  rw [←hprod] at hsA ⊢
  clear hprod ha0 hprimaryA a
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero,Ideal.span_singleton_one,←Ideal.one_eq_top,map_one,
      idealRowHom_one_supported _ hsB, show sexticReciprocityPhase 1 b=1 by rw [show sexticReciprocityPhase 1 b=sexticReciprocityPhase b 1 by simp only [sexticReciprocityPhase,quadraticRaySign_symm],sexticReciprocityPhase_one_right b hsB],one_mul]
  | @cons p s ih =>
    have hp := hfactors p (Multiset.mem_cons_self _ _)
    have htail : ∀r∈s,Prime r ∧ lambda^2∣r-1 := by grind
    have hsplit : Supported (Ideal.span {p}) ∧ Supported (Ideal.span {s.prod}) := by
      simpa only [Multiset.prod_cons,←Ideal.span_singleton_mul_span_singleton,supported_mul_iff] using hsA
    rw [Multiset.prod_cons,←Ideal.span_singleton_mul_span_singleton,map_mul,
      idealRowHom_argument_mul,sexticReciprocityPhase_mul_left,
      idealRowHom_prime_primary_reciprocity p b hp.1 hp.2 hprimaryB hsplit.1 hsB,
      ih hsplit.2 htail]
    ring
