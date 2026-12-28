module

public import OAI.NumberTheory.DirichletL.Eisenstein.CorrespondencePullback

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

def arbitraryIntervalWhittaker (a b) (ρ:BoundedContinuousFunction ℝ ℂ) (freq s) :=
  ∫v in Set.Icc a b,ρ v* v ^(-s-1)*sourceFourierKernel s (freq*v)

abbrev RamifiedSixBranch := Unit ⊕ Unit ⊕ Unit ⊕ Fin 3

def unitCuspUnramifiedIndex (u t:Eisˣ) (h:Eis) :=
  3*(↑u⁻¹ ^2* t)^2*(↑t⁻¹ *h)

section
variable (side : Bool) (h : Eis) (hf : (3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit side))

def ramifiedSixIndex :RamifiedSixBranch→Eis
  | .inl _=>unitCuspUnramifiedIndex 1 (ramifiedCuspRoot side) h
  | .inr (.inl _)=>unitCuspUnramifiedIndex (- ramifiedCuspRoot side) (- ramifiedCuspRoot side) h
  | .inr (.inr (.inl _))=>unitCuspUnramifiedIndex (- ramifiedCuspRoot side) 1 h
  | .inr (.inr (.inr l))=>3*(↑(- ramifiedCuspRoot side)⁻¹ ^2*
      (onceCuspScale (ramifiedCuspScaleUnit side)*omega^l.val))^2*
        onceCuspFrequencyQuotient (ramifiedCuspScaleUnit side) h hf l

def ramifiedSixWeight (i:RamifiedSixBranch) (s:ℂ) :=
  let t:=ramifiedCuspRoot side
  let phase:=ShortDraftTrace.breveE (ninthCuspFrequency h*eisEmbedding (↑t⁻¹))
  match i with
  | .inl _=> 4 ⁻¹*ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding t)
  | .inr (.inl _)=> 4 ⁻¹*phase*ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (-t:Eisˣ))
  | .inr (.inr (.inl _))=> 4 ⁻¹*phase*ShortDraftTrace.breveE (ninthCuspFrequency h/eisEmbedding (1:Eisˣ))
  | .inr (.inr (.inr l))=> 4 ⁻¹*phase*
      if 3 ∣onceCuspFrequencyQuotient (ramifiedCuspScaleUnit side) h hf l+
          ramifiedAffineParameter (onceCuspRayIndex (-t) (ramifiedCuspScaleUnit side) l).val 1 then
        3 * 3 ^(-s)*ShortDraftTrace.breveE
          (ninthCuspFrequency h/eisEmbedding (onceCuspScale (ramifiedCuspScaleUnit side)*omega^l.val)) else 0

lemma ramifiedCuspGaussSeries_eq_six (s) :
    ramifiedCuspGaussSeries side h hf s=
      ∑i:RamifiedSixBranch,ramifiedSixWeight side h hf i s*
        unramifiedCubicGaussSeries s (ramifiedSixIndex side h hf i) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,ramifiedSixWeight,ramifiedSixIndex,
    ramifiedCuspGaussSeries,unitCuspGaussSeries,unitCuspUnramifiedIndex,onceCuspGaussSeries]
  simp only [Fin.sum_univ_three]
  split_ifs <;> ring

def ramifiedArithmeticResidue :=
  ∑i:RamifiedSixBranch,ramifiedSixWeight side h hf i (4/3)*
    unramifiedGaussResidue (ramifiedSixIndex side h hf i)

end

section

open scoped MatrixGroups

section

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

def kernelCorrespondenceMatrix (q)  :=
  g*integralComplexMatrix ((integralCoverRep H globalKubotaKernel q)⁻¹:globalKubotaKernel)

variable (f : kernelSmoothTests)

lemma kernelCorrespondenceTest_field (p) :
    kernelTestField (kernelCorrespondenceTest hHK hJK e g he f) p=
      letI : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
      ∑q : IntegralCoverCosets H globalKubotaKernel,
        kernelTestField f (euclideanAction (kernelCorrespondenceMatrix g q) p) := by
  let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
  change kernelCorrespondenceFunction hJK e g he f.1
    (integralOrbitProjection globalKubotaKernel (euclideanToHyperbolic p))=_
  rw [kernelCorrespondenceFunction_lift]
  apply Finset.sum_congr rfl
  intro q _
  change f.1 (integralOrbitProjection globalKubotaKernel
      (kernelCorrespondenceMatrix g q•euclideanToHyperbolic p))=
    f.1 (integralOrbitProjection globalKubotaKernel
      (euclideanToHyperbolic (euclideanAction (kernelCorrespondenceMatrix g q) p)))
  rw [euclideanAction,euclideanToHyperbolic_coordinates]

lemma kernelCorrespondenceTest_energyDensity_le (w) :
    kernelTestEnergyDensity (kernelCorrespondenceTest hHK hJK e g he f) w≤
      H.relIndex globalKubotaKernel *
        (kernelCorrespondenceFunction hJK e g he (fun q=>(kernelQuotientEnergyDensity f q))
          (integralOrbitProjection globalKubotaKernel w)).re := by
  let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
  let p := hyperbolicEuclideanCoordinates w
  let A := kernelCorrespondenceMatrix (H:=H) g
  have hFd (q : IntegralCoverCosets H globalKubotaKernel) :
      DifferentiableAt ℝ (kernelTestField f) (euclideanAction (A q) p) :=
    (kernelTestField_contDiffAt f _ (euclideanAction_positive _ _)).differentiableAt (by simp)
  have hcomp (q : IntegralCoverCosets H globalKubotaKernel) :
      DifferentiableAt ℝ (kernelTestField f ∘ euclideanAction (A q)) p := by
    obtain ⟨der,hder,_⟩ := hyperbolicDifferentialIsometry (A q) p (hyperbolicHeight_pos w)
    fun_prop
  have hh := coverEnergyDensity_sum_le Finset.univ
    (fun q=>kernelTestField f ∘ euclideanAction (A q))
    p (fun q _=>hcomp q)
  rw [kernelTestEnergyDensity_eq_cover,funext (kernelCorrespondenceTest_field hHK hJK e g he f)]
  change coverEnergyDensity (fun p=>∑q : IntegralCoverCosets H globalKubotaKernel,
    kernelTestField f (euclideanAction (A q) p)) p≤_
  calc
    _ ≤ Fintype.card (IntegralCoverCosets H globalKubotaKernel) *
        ∑q : IntegralCoverCosets H globalKubotaKernel,
          coverEnergyDensity (kernelTestField f ∘ euclideanAction (A q)) p := by
      grind
    _ = _ := by
      rw [show Fintype.card (IntegralCoverCosets H globalKubotaKernel)= H.relIndex globalKubotaKernel by rw [Subgroup.relIndex,Subgroup.index,Nat.card_eq_fintype_card],kernelCorrespondenceFunction_lift]
      simp only [Complex.re_sum,Complex.ofReal_re]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      rw [coverEnergyDensity_comp (A q) _ p (hyperbolicHeight_pos w) (hFd q)]
      change coverEnergyDensity (kernelTestField f) (euclideanAction (A q) p)=
        kernelTestEnergyDensity f (A q•w)
      rw [kernelTestEnergyDensity_eq_cover]
      congr 1
      dsimp [p,euclideanAction]
      rw [euclideanToHyperbolic_coordinates]

end

variable {H J : Subgroup (SL(2,ActualEisensteinCubic.O))}
    (hHK : H≤globalKubotaKernel) (hJK : J≤globalKubotaKernel)
    [H.IsFiniteRelIndex globalKubotaKernel] [J.IsFiniteRelIndex globalKubotaKernel]
    (e : H≃*J) (g : SL(2,ℂ)) (he : IntegralCoverIntertwines e g)

def kernelCorrespondenceTestLinear : kernelSmoothTests→ₗ[ℂ]kernelSmoothTests where
  toFun := kernelCorrespondenceTest hHK hJK e g he
  map_add' f h := by
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with
    | _ w =>
      let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
      change kernelCorrespondenceFunction hJK e g he (f+h).1
        (integralOrbitProjection globalKubotaKernel w)=
          kernelCorrespondenceFunction hJK e g he f.1 (integralOrbitProjection globalKubotaKernel w)+
          kernelCorrespondenceFunction hJK e g he h.1 (integralOrbitProjection globalKubotaKernel w)
      simp only [kernelCorrespondenceFunction_lift,Submodule.coe_add,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with
    | _ w =>
      let : Fintype (IntegralCoverCosets H globalKubotaKernel) := Fintype.ofFinite _
      change kernelCorrespondenceFunction hJK e g he (c•f).1
        (integralOrbitProjection globalKubotaKernel w)=
          c • kernelCorrespondenceFunction hJK e g he f.1 (integralOrbitProjection globalKubotaKernel w)
      simp only [kernelCorrespondenceFunction_lift,Submodule.coe_smul,Pi.smul_apply,Finset.smul_sum]

lemma kernelCorrespondenceTest_graph_norm (f) :
    ‖kernelEnergyGraphCore (kernelCorrespondenceTest hHK hJK e g he f)‖≤
      Real.sqrt (H.relIndex globalKubotaKernel * J.relIndex globalKubotaKernel)*
        ‖kernelEnergyGraphCore f‖ := by
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr (show ‖kernelCorrespondenceL2 hHK hJK e g he (kernelSmoothTestsToL2 f)‖≤ Real.sqrt ((H.relIndex globalKubotaKernel:ℝ)*(J.relIndex globalKubotaKernel:ℝ))*‖(kernelSmoothTestsToL2 f)‖ by
      let C := integralConjugatePullback e g he
        (hHK.trans globalKubotaKernel_le_levelThree) (hJK.trans globalKubotaKernel_le_levelThree)
      let P := integralCoverPullback hJK globalKubotaKernel_le_levelThree
      let Tr := integralCoverTrace hHK globalKubotaKernel_le_levelThree
      have hTr := show ‖integralCoverTrace hHK globalKubotaKernel_le_levelThree‖≤(H.relIndex OAI.CubicEisenstein.globalKubotaKernel:ℝ)^((1:ℝ)/2) by
          rw [integralCoverTrace,ContinuousLinearMap.adjoint.norm_map]
          apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact integralCoverPullback_norm_le hHK globalKubotaKernel_le_levelThree
      have hP := integralCoverPullback_norm_le hJK globalKubotaKernel_le_levelThree (kernelSmoothTestsToL2 f)
      rw [←Real.sqrt_eq_rpow] at hTr hP
      calc
        _ ≤ _ := Tr.le_opNorm _
        _ ≤ Real.sqrt (H.relIndex globalKubotaKernel)*‖C (P (kernelSmoothTestsToL2 f))‖ :=
          mul_le_mul_of_nonneg_right hTr (norm_nonneg _)
        _ = Real.sqrt (H.relIndex globalKubotaKernel:ℝ)*‖P (kernelSmoothTestsToL2 f)‖ := by rw [C.norm_map]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring)
  rw [←kernelCorrespondenceTest_mass hHK hJK e g he,mul_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [kernelEnergyGraphCore_norm_sq,mul_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),kernelEnergyGraphCore_norm_sq]
  nlinarith [show kernelDirichletEnergy (kernelCorrespondenceTest hHK hJK e g he f)≤ (H.relIndex globalKubotaKernel:ℝ)*(J.relIndex globalKubotaKernel:ℝ)*kernelDirichletEnergy f by
      let density : KernelQuotient→ℂ := fun q=>(kernelQuotientEnergyDensity f q)
      have hdm := Complex.continuous_ofReal.measurable.comp
        (kernelQuotientEnergyDensity_continuous f).measurable
      have hdi : Integrable density (integralQuotientVolume globalKubotaKernel) :=
        (kernelQuotientEnergyDensity_integrable f).ofReal
      have hTi := show Integrable (kernelCorrespondenceFunction hJK e g he density) (integralQuotientVolume globalKubotaKernel) by
          have hmeas := ((hdm.comp (integralCoverMap_measurable hJK)).comp (integralConjugateMap_measurable e g he))
          let : Fintype (IntegralCoverCosets H OAI.CubicEisenstein.globalKubotaKernel) := Fintype.ofFinite _
          apply ((quotient_projection_measurePreserving OAI.CubicEisenstein.globalKubotaKernel).integrable_comp
            (integralCoverTraceFunction_measurable H OAI.CubicEisenstein.globalKubotaKernel (fun q => density (OAI.CubicEisenstein.integralCoverMap hJK (OAI.CubicEisenstein.integralConjugateMap e g he q))) hmeas).aestronglyMeasurable).mp
          exact integrable_finsetSum Finset.univ (fun q _=>integralCoverFiber_integrable hHK globalKubotaKernel_le_levelThree (fun q => density (OAI.CubicEisenstein.integralCoverMap hJK (OAI.CubicEisenstein.integralConjugateMap e g he q))) hmeas ((integralConjugateMap_measurePreserving e g he
                  (hHK.trans globalKubotaKernel_le_levelThree)
                  (hJK.trans globalKubotaKernel_le_levelThree)).integrable_comp_of_integrable ((integralCoverMap_measurePreserving hJK
                        globalKubotaKernel_le_levelThree).integrable_comp_of_integrable
                        (hdi.smul_measure (c:=(J.relIndex globalKubotaKernel)) (by simp)))) q)
      unfold kernelDirichletEnergy
      calc
        _ ≤ ∫q, H.relIndex globalKubotaKernel *
            (kernelCorrespondenceFunction hJK e g he density q).re
            ∂integralQuotientVolume globalKubotaKernel := by
          apply integral_mono (kernelQuotientEnergyDensity_integrable _) (hTi.re.const_mul _)
          intro q
          induction q using Quotient.inductionOn with
          | _ w => exact kernelCorrespondenceTest_energyDensity_le hHK hJK e g he f w
        _ = _ := by
          rw [integral_const_mul,show ∫q,(kernelCorrespondenceFunction hJK e g he density q).re ∂integralQuotientVolume globalKubotaKernel = J.relIndex globalKubotaKernel *kernelDirichletEnergy f by
              have htr := integral_re hTi
              have hdf := integral_re hdi
              simp only [RCLike.re_to_complex] at htr hdf
              rw [htr,kernelCorrespondenceFunction_integral hHK hJK e g he density hdm hdi]
              simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
              rw [←hdf]
              rfl]
          exact (mul_assoc _ _ _).symm]

def kernelCorrespondenceEnergy : KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  (kernelEnergyGraphCore.comp (kernelCorrespondenceTestLinear hHK hJK e g he)).extendOfNorm
    kernelEnergyGraphCore

lemma kernelCorrespondenceEnergy_core (f) :
    kernelCorrespondenceEnergy hHK hJK e g he (kernelEnergyGraphCore f)=
      kernelEnergyGraphCore (kernelCorrespondenceTest hHK hJK e g he f) :=
  LinearMap.extendOfNorm_eq kernelEnergyGraphCore_dense
    ⟨_,kernelCorrespondenceTest_graph_norm hHK hJK e g he⟩ f

lemma kernelCorrespondenceEnergy_mass (u) :
    kernelEnergyMass (kernelCorrespondenceEnergy hHK hJK e g he u)=
      kernelCorrespondenceL2 hHK hJK e g he (kernelEnergyMass u) := by
  apply congrFun (kernelEnergyGraphCore_dense.equalizer
    (kernelEnergyMass.continuous.comp (kernelCorrespondenceEnergy hHK hJK e g he).continuous)
    ((kernelCorrespondenceL2 hHK hJK e g he).continuous.comp kernelEnergyMass.continuous) ?_) u
  funext f
  change kernelEnergyMass (kernelCorrespondenceEnergy hHK hJK e g he (kernelEnergyGraphCore f))=
    kernelCorrespondenceL2 hHK hJK e g he (kernelEnergyMass (kernelEnergyGraphCore f))
  rw [kernelCorrespondenceEnergy_core,kernelEnergyMass_core,kernelEnergyMass_core,
    kernelCorrespondenceTest_mass]

end

section
variable (b : Bool)

def ramifiedCuspShiftNumerator  :=
  if b then -2-omega else omega-1

lemma ramifiedCuspShift_congr :
    3 ∣ramifiedCuspShiftNumerator b-onceCuspScale (ramifiedCuspScaleUnit b) := by
  refine ⟨-1,?_⟩
  cases b
  · simp [ramifiedCuspShiftNumerator,ramifiedCuspScaleUnit,onceCuspScale,
      Units.val_neg,ramifiedOmegaUnit_val,ramifiedTraceLambda]
    linear_combination 2*ramified_omega_relation
  · simp only [ramifiedCuspShiftNumerator,ramifiedCuspScaleUnit,ite_true,onceCuspScale,
      Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,ramifiedTraceLambda]
    linear_combination -(2*omega-1)*ramified_omega_relation

lemma ramifiedCuspShift_support (h : Eis) :
    3 ∣ramifiedCuspShiftNumerator b-h ↔
      3 ∣h-onceCuspScale (ramifiedCuspScaleUnit b) := by
  constructor
  · intro hh
    convert dvd_sub (ramifiedCuspShift_congr b) hh using 1 ; ring
  · intro hh
    convert dvd_sub (ramifiedCuspShift_congr b) hh using 1 ; ring

end

lemma ramifiedSource_affine_shift (b : Bool) (x : Eis) (z : ℂ)
    (v : ℝ) (hv : 0<v) :
    ramifiedSourceFunction (ramifiedCuspRoot b:Eis) (upperPoint (z+3*eisEmbedding x) v hv)=
      affinePeriodChar (3:Eis) (by norm_num) (ramifiedCuspShiftNumerator b)
        (Ideal.Quotient.mk (Ideal.span {(3:Eis)}) x)*
      ramifiedSourceFunction (ramifiedCuspRoot b:Eis) (upperPoint z v hv) := by
  rw [affinePeriodChar_mk]
  cases b
  · simp only [ramifiedCuspRoot,ramifiedCuspShiftNumerator]
    simp only [Bool.false_eq_true,↓reduceIte,ramifiedOmegaUnit_val]
    rw [ramifiedSourceFunction_upper_shift10]
    congr 2
    simp only [ramifiedShift10,map_mul,map_ofNat]
    ring
  · simp only [ramifiedCuspRoot,ite_true,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,
      ramifiedCuspShiftNumerator]
    rw [ramifiedSourceFunction_upper_shift19]
    congr 2
    simp only [ramifiedShift19,map_mul,map_ofNat]
    ring

lemma ramifiedSource_weighted_shift (b : Bool) (h x : Eis) (z : ℂ)
    (v : ℝ) (hv : 0<v) :
    ramifiedSourceFunction (ramifiedCuspRoot b:Eis) (upperPoint (z+3*eisEmbedding x) v hv)*
      ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding x))=
    affinePeriodChar (3:Eis) (by norm_num) (ramifiedCuspShiftNumerator b-h)
      (Ideal.Quotient.mk (Ideal.span {(3:Eis)}) x)*
      (ramifiedSourceFunction (ramifiedCuspRoot b:Eis) (upperPoint z v hv)*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z)) := by
  rw [ramifiedSource_affine_shift]
  have hphase : affinePeriodChar 3 (by norm_num) (ramifiedCuspShiftNumerator b)
      (Ideal.Quotient.mk (Ideal.span {3}) x)*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding x))=
    affinePeriodChar 3 (by norm_num) (ramifiedCuspShiftNumerator b-h)
      (Ideal.Quotient.mk (Ideal.span {3}) x)*ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
    rw [affinePeriodChar_mk,affinePeriodChar_mk,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
    congr 1
    simp only [ninthCuspFrequency,cuspFrequency,map_mul,map_sub,map_ofNat]
    ring
  grind

section
variable (b : Bool) (h : Eis)

theorem ramifiedSource_active_weighted_periodic
    (hh : 3 ∣h-onceCuspScale (ramifiedCuspScaleUnit b)) (v) (hv : 0<v) :
    ∀x : Eis,∀z : ℂ,
      ramifiedSourceFunction (ramifiedCuspRoot b) (upperPoint (z+3*eisEmbedding x) v hv)*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*(z+3*eisEmbedding x))=
      ramifiedSourceFunction (ramifiedCuspRoot b) (upperPoint z v hv)*
        ShortDraftTrace.breveE (-ninthCuspFrequency h*z) := by
  intro x z
  rw [ramifiedSource_weighted_shift, (affinePeriodChar_eq_one 3 (by norm_num) (ramifiedCuspShiftNumerator b-h)).mpr
        ((ramifiedCuspShift_support b h).mpr hh)]
  simp

def ramifiedScaledMode (v : ℝ) (hv : 0<v) (z)  :=
  ramifiedSourceFunction (ramifiedCuspRoot b) (upperPoint (3*z) v hv)*
    ShortDraftTrace.breveE (-cuspFrequency h*z)

end

lemma ramifiedScaledMode_shift (b : Bool) (h x : Eis) (v : ℝ) (hv : 0<v) (z : ℂ) :
    ramifiedScaledMode b h v hv (z+eisEmbedding x)=
      affinePeriodChar (3:Eis) (by norm_num) (ramifiedCuspShiftNumerator b-h)
        (Ideal.Quotient.mk (Ideal.span {(3:Eis)}) x)*ramifiedScaledMode b h v hv z := by
  unfold ramifiedScaledMode
  rw [show 3*(z+eisEmbedding x)=3*z+3*eisEmbedding x by ring, show -cuspFrequency h*(z+eisEmbedding x)= -ninthCuspFrequency h*(3*z+3*eisEmbedding x) by
      rw [ninthCuspFrequency]
      ring,show -cuspFrequency h*z= -ninthCuspFrequency h*(3*z) by
      rw [ninthCuspFrequency]
      ring]
  exact ramifiedSource_weighted_shift b h x _ v hv

variable (b : Bool)

lemma ramifiedScaledMode_periodic (h : Eis) (v) (hv : 0<v) :
    ∀x : Eis,∀z : ℂ,ramifiedScaledMode b h v hv (z+3*eisEmbedding x)=
      ramifiedScaledMode b h v hv z := by
  intro x z
  have hx : Ideal.Quotient.mk (Ideal.span {(3:Eis)}) (3*x)=0 :=
    by simp
  simpa only [map_mul,map_ofNat,hx,AddChar.map_zero_eq_one,one_mul] using
    ramifiedScaledMode_shift b h (3*x) v hv z

lemma ramifiedSource_height_continuous (v) (hv : 0<v) :
    Continuous (fun z =>ramifiedSourceFunction (ramifiedCuspRoot b) (upperPoint z v hv)) := by
  let c : ℂ→UpperCoordinates := fun z=>⟨(z,v),hv⟩
  have ht := continuous_upperCoordinates.comp (show Continuous c by fun_prop)
  exact (ramifiedSourceFunction_continuous _).comp (by fun_prop)
