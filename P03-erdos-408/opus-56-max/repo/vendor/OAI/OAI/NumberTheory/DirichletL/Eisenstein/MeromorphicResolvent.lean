module

public import OAI.NumberTheory.DirichletL.Eisenstein.FredholmAlternative

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Finset Complex Ideal NumberField Set

open scoped Topology

def kernelMassGram : KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  kernelEnergyMass.adjoint.comp kernelEnergyMass

lemma kernelMassGram_selfAdjoint : IsSelfAdjoint kernelMassGram :=
  show IsSelfAdjoint (kernelEnergyMass.adjoint.comp kernelEnergyMass) by
      rw [ContinuousLinearMap.isSelfAdjoint_iff']
      simp

def kernelThetaNull  :=
  (kernelSpectralFormOperator (8/9)).ker

def kernelThetaRegular : Submodule ℂ KernelEnergyGraph := kernelThetaNullᗮ

instance kernelThetaNull_complete : CompleteSpace kernelThetaNull :=
  (kernelSpectralFormOperator (8/9:ℂ)).isClosed_ker.completeSpace_coe

instance kernelThetaRegular_complete : CompleteSpace kernelThetaRegular :=
  kernelThetaNull.isClosed_orthogonal.completeSpace_coe

lemma kernelThetaNull_gram_eq (u) (hu : u∈kernelThetaNull) :
    kernelMassGram u=(9/17:ℂ)•u := by
  have hh : u-(8/9+1:ℂ)•kernelMassGram u=0 := hu
  calc
    _ = (9/17:ℂ)• (17/9:ℂ)•kernelMassGram u := by rw [smul_smul]; norm_num
    _ = _ := by rw [←show u=(17/9:ℂ)•kernelMassGram u by simpa only [show (8/9+1:ℂ)=17/9 by norm_num] using sub_eq_zero.mp hh]

lemma kernelThetaNull_spectral_eq (z) (u) (hu : u∈kernelThetaNull) :
    kernelSpectralFormOperator z u=((8/9-z)*(9/17))•u := by
  change u-(z+1)•kernelMassGram u=_
  rw [kernelThetaNull_gram_eq u hu,smul_smul]
  calc
    u-((z+1)*(9/17))•u=(1-(z+1)*(9/17))•u := by rw [sub_smul,one_smul]
    _ = _ := by ring

def kernelRegularGram : kernelThetaRegular→L[ℂ]kernelThetaRegular :=
  kernelMassGram.restrict (by
      intro u hu
      apply (kernelThetaNull.mem_orthogonal _).mpr
      intro v hv
      rw [show inner ℂ v (kernelMassGram u)=inner ℂ (kernelMassGram v) u by simpa  using (kernelMassGram_selfAdjoint.isSymmetric v u).symm,kernelThetaNull_gram_eq v hv,inner_smul_left (𝕜 := ℂ) v u (9/17), kernelThetaNull.inner_right_of_mem_orthogonal hv hu,mul_zero])

section
variable (z : ℂ)

def kernelRegularPencil  :=
  ContinuousLinearMap.id ℂ kernelThetaRegular-(z+1)•kernelRegularGram

lemma kernelRegularPencil_apply (u) :
    kernelRegularPencil z u =kernelSpectralFormOperator z u := rfl

end

lemma kernelRegularPencil_center_isUnit : IsUnit (kernelRegularPencil (8/9)) := by
  apply (ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := kernelThetaRegular)).mpr
  constructor
  · intro u v huv
    apply ker_orthogonal_restriction_injective (kernelSpectralFormOperator (8/9))
    exact congrArg (fun w : kernelThetaRegular => (w:KernelEnergyGraph)) huv
  · intro v
    obtain ⟨u,hu⟩ := show (v:KernelEnergyGraph)∈(kernelSpectralFormOperator (8/9)).range by
        rw [selfAdjoint_range_eq_ker_orthogonal _
                (by convert kernelSpectralFormOperator_selfAdjoint (8/9) using 1 ; norm_num)
                kernel_theta_spectral_fredholm.isClosed_range]
        exact v.2
    change kernelSpectralFormOperator (8/9) u=v at hu
    let w : kernelThetaRegular := ⟨u-kernelThetaNull.starProjection u,kernelThetaNull.sub_starProjection_mem_orthogonal u⟩
    refine ⟨w,Subtype.ext ?_⟩
    rw [kernelRegularPencil_apply]
    change kernelSpectralFormOperator (8/9) (u-kernelThetaNull.starProjection u)=v
    rw [map_sub,hu, show kernelSpectralFormOperator (8/9) (kernelThetaNull.starProjection u)=0 from kernelThetaNull.starProjection_apply_mem u,sub_zero]

abbrev endomorphismNormedSpace (E) [NormedAddCommGroup E]
    [NormedSpace ℂ E] : NormedSpace ℂ (E →L[ℂ] E) := inferInstance

local instance : NormedSpace ℂ (kernelThetaRegular →L[ℂ] kernelThetaRegular) :=
  endomorphismNormedSpace kernelThetaRegular

lemma kernelRegularPencil_analyticAt (z : ℂ) :
    AnalyticAt ℂ kernelRegularPencil z := analyticAt_const.sub ((show AnalyticAt ℂ (fun w => w • kernelRegularGram) (z+1) by
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] using!
        ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ)
          (F := kernelThetaRegular→L[ℂ]kernelThetaRegular)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) kernelRegularGram) (z+1)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)

lemma kernelRegularPencil_eventually_isUnit :
    ∀ᶠ z : ℂ in 𝓝 (8/9), IsUnit (kernelRegularPencil z) :=
  (kernelRegularPencil_analyticAt _).continuousAt.eventually
    ((Units.isOpen (R := kernelThetaRegular→L[ℂ]kernelThetaRegular)).mem_nhds
      kernelRegularPencil_center_isUnit)

def continuousLinearSandwich {H G }
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : H →L[ℂ] G) (B : G →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] G →L[ℂ] G :=
  (ContinuousLinearMap.compL ℂ G H G A).comp
    ((ContinuousLinearMap.compL ℂ G H H).flip B)

def kernelRegularLiftCLM :
    (kernelThetaRegular→L[ℂ]kernelThetaRegular)→L[ℂ] KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  continuousLinearSandwich (H := kernelThetaRegular) (G := KernelEnergyGraph)
    kernelThetaRegular.subtypeL
    kernelThetaRegular.orthogonalProjectionOnto

section
variable (z : ℂ)

def kernelRegularInverseLift  :=
  kernelRegularLiftCLM (Ring.inverse (kernelRegularPencil z))

lemma kernelRegularInverseLift_apply (u) :
    kernelRegularInverseLift z u =
      Ring.inverse (kernelRegularPencil z) (kernelThetaRegular.orthogonalProjectionOnto u) := rfl

def kernelLocalEnergyResolvent : KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  (17/9 /(8/9-z)) • kernelThetaNull.starProjection + kernelRegularInverseLift z

lemma kernelSpectralFormOperator_regularInverseLift
    (hz : IsUnit (kernelRegularPencil z)) (u) :
    kernelSpectralFormOperator z (kernelRegularInverseLift z u)=
      kernelThetaRegular.starProjection u := by
  rw [kernelRegularInverseLift_apply,←kernelRegularPencil_apply]
  exact congrArg (fun v : kernelThetaRegular => (v:KernelEnergyGraph)) (congrArg (fun A =>
        A (kernelThetaRegular.orthogonalProjectionOnto u))
          (Ring.mul_inverse_cancel (kernelRegularPencil z) hz))

lemma kernelLocalEnergyResolvent_right_inverse (hne : z≠8/9)
    (hz : IsUnit (kernelRegularPencil z)) (u) :
    kernelSpectralFormOperator z (kernelLocalEnergyResolvent z u)=u := by
  change kernelSpectralFormOperator z
    ((17/9 /(8/9-z):ℂ) • kernelThetaNull.starProjection u + kernelRegularInverseLift z u)=u
  rw [map_add,map_smul,kernelThetaNull_spectral_eq z _
    (kernelThetaNull.starProjection_apply_mem u),smul_smul, show (17/9 /(8/9-z):ℂ)*((8/9-z)*(9/17))=1 by
      calc
        _ = (17/9 /(8/9-z):ℂ)*(8/9-z) *(9/17) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
        _ = 1 := by norm_num,one_smul,kernelSpectralFormOperator_regularInverseLift z hz]
  exact kernelThetaNull.starProjection_add_starProjection_orthogonal u

end

lemma selfAdjoint_one_sub_smul_normal {H } [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H→L[ℂ]H)
    (hS : IsSelfAdjoint S) (z : ℂ) : IsStarNormal (1-z•S) := by
  let : IsStarNormal S := hS.isStarNormal
  infer_instance

lemma kernelSpectralFormOperator_isUnit_near (z) (hne : z≠8/9)
    (hz : IsUnit (kernelRegularPencil z)) : IsUnit (kernelSpectralFormOperator z) := by
  have hsur : Function.Surjective (kernelSpectralFormOperator z) := fun u =>
    ⟨kernelLocalEnergyResolvent z u,kernelLocalEnergyResolvent_right_inverse z hne hz u⟩
  apply (ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := KernelEnergyGraph)).mpr
  refine ⟨?_,hsur⟩
  apply LinearMap.ker_eq_bot.mp
  rw [←ContinuousLinearMap.IsStarNormal.orthogonal_range (show IsStarNormal (kernelSpectralFormOperator z) from selfAdjoint_one_sub_smul_normal kernelMassGram kernelMassGram_selfAdjoint _), LinearMap.range_eq_top.mpr hsur,Submodule.top_orthogonal_eq_bot]

lemma selfAdjoint_pencil_isUnit_nonreal {H } [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H→L[ℂ]H)
    (hS : IsSelfAdjoint S) (z : ℂ) (hz : z.im≠0) : IsUnit (1-z•S) := by
  have hne : z≠0 := fun h => hz (by rw [h]; rfl)
  simpa only [Units.smul_def,Units.val_mk0,Algebra.algebraMap_eq_smul_one,
    smul_sub,smul_smul,mul_inv_cancel₀ hne,one_smul] using ((spectrum.notMem_iff (R := ℂ) (A := H→L[ℂ]H)).mp (fun h => (show z⁻¹.im≠0 by
            rw [Complex.inv_im]
            exact div_ne_zero (neg_ne_zero.mpr hz) (mt Complex.normSq_eq_zero.mp hne)) (hS.im_eq_zero_of_mem_spectrum h))).smul (Units.mk0 z hne)

section
variable (z : ℂ)

lemma kernelSpectralFormOperator_isUnit_nonreal (hz : z.im≠0) :
    IsUnit (kernelSpectralFormOperator z) := selfAdjoint_pencil_isUnit_nonreal kernelMassGram kernelMassGram_selfAdjoint _
    (by simpa using hz)

lemma kernelSpectralFormInverse_analyticAt_of_isUnit
    (hz : IsUnit (kernelSpectralFormOperator z)) :
    AnalyticAt ℂ (fun w => Ring.inverse (kernelSpectralFormOperator w)) z := ((analyticOnNhd_inverse (𝕜 := ℂ)
        (A := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)) (kernelSpectralFormOperator z) hz).comp_of_eq (by
            let S : KernelEnergyGraph→L[ℂ]KernelEnergyGraph := kernelEnergyMass.adjoint.comp kernelEnergyMass
            exact analyticAt_const.sub ((show AnalyticAt ℂ (fun w : ℂ => w • S) (z+1) by
                simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] using!
                  ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ)
                    (F := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
                    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) S) (z+1)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)) rfl

end

def kernelL2SandwichCLM : (KernelEnergyGraph→L[ℂ]KernelEnergyGraph)→L[ℂ]
    KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  continuousLinearSandwich kernelEnergyMass kernelEnergyMass.adjoint

section
variable (z : ℂ)

def kernelSpectralResolvent  :=
  kernelL2SandwichCLM (Ring.inverse (kernelSpectralFormOperator z))

lemma kernelSpectralResolvent_apply (F) :
    kernelSpectralResolvent z F=
      kernelEnergyMass (Ring.inverse (kernelSpectralFormOperator z) (kernelVariationalSolution F)) := rfl

end

section
variable (s : ℂ)

def kernelEisensteinSpectralParameter  := s*(2-s)

def kernelEisensteinResolvent  :=
  kernelSpectralResolvent (kernelEisensteinSpectralParameter s)

end

lemma kernelEisensteinSpectralParameter_center :
    kernelEisensteinSpectralParameter (4/3)=8/9 := by
  norm_num [kernelEisensteinSpectralParameter]

lemma kernelEisensteinSpectralParameter_nonreal (s) (hs : s.re≠1) (hi : s.im≠0) :
    (kernelEisensteinSpectralParameter s).im≠0 := by
  have he : (kernelEisensteinSpectralParameter s).im=2*(1-s.re)*s.im := by
    simp only [kernelEisensteinSpectralParameter,Complex.mul_im,Complex.sub_re,Complex.sub_im]
    norm_num
    ring
  grind

section
variable (a b : ℝ) (ha : 0<a) (hab : a<b) (s : ℂ)

def kernelEisensteinL2Correction  :=
  kernelEisensteinResolvent s (kernelL2Defect a b ha hab s)

lemma kernelEisensteinL2Correction_analyticAt_nonreal (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelEisensteinL2Correction a b ha hab) s := ((ContinuousLinearMap.apply ℂ KernelQuotientL2).analyticAt_bilinear
    (kernelL2Defect a b ha hab s,kernelEisensteinResolvent s)).comp₂
      ((kernelL2Defect_entire a b ha hab).analyticAt s)
      ((show AnalyticAt ℂ kernelSpectralResolvent (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) by
              exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ)
                (E := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
                (F := KernelQuotientL2→L[ℂ]KernelQuotientL2) kernelL2SandwichCLM
                  (Ring.inverse (kernelSpectralFormOperator (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s)))).comp_of_eq
                (kernelSpectralFormInverse_analyticAt_of_isUnit (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) (kernelSpectralFormOperator_isUnit_nonreal (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) (kernelEisensteinSpectralParameter_nonreal s hs hi))) rfl).comp_of_eq
            (by unfold kernelEisensteinSpectralParameter; fun_prop) rfl)

end

def kernelThetaMassProjection  :=
  kernelL2SandwichCLM kernelThetaNull.starProjection

section
variable (z : ℂ)

def kernelRegularL2Resolvent  :=
  kernelL2SandwichCLM (kernelRegularInverseLift z)

lemma kernelSpectralResolvent_decomposition (hne : z≠8/9)
    (hz : IsUnit (kernelRegularPencil z)) (F) :
    kernelSpectralResolvent z F=(17/9 /(8/9-z))•kernelThetaMassProjection F+
      kernelRegularL2Resolvent z F := by
  unfold kernelSpectralResolvent
  rw [← show kernelLocalEnergyResolvent z = Ring.inverse (kernelSpectralFormOperator z) by
      apply ContinuousLinearMap.ext
      intro u
      apply ((ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := KernelEnergyGraph)).mp
        (kernelSpectralFormOperator_isUnit_near z hne hz)).1
      rw [kernelLocalEnergyResolvent_right_inverse z hne hz]
      exact (congrArg (fun A => A u)
            (Ring.mul_inverse_cancel (kernelSpectralFormOperator z) (kernelSpectralFormOperator_isUnit_near z hne hz))).symm]
  simp only [kernelLocalEnergyResolvent,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,kernelThetaMassProjection,kernelRegularL2Resolvent]

end

variable (a b : ℝ) (ha : 0<a) (hab : a<b)

def kernelEisensteinCorrectionNumerator (s)  :=
  (17/9 /(s-2/3))•kernelThetaMassProjection (kernelL2Defect a b ha hab s)+
    (s-4/3)•kernelRegularL2Resolvent (kernelEisensteinSpectralParameter s)
      (kernelL2Defect a b ha hab s)

def kernelEisensteinResidueVector  :=
  (17/6:ℂ)•kernelThetaMassProjection (kernelL2Defect a b ha hab (4/3))

lemma kernelEisensteinResidueVector_limit :
    Tendsto (fun s => (s-4/3)•kernelEisensteinL2Correction a b ha hab s)
      (𝓝[≠] (4/3)) (𝓝 (kernelEisensteinResidueVector a b ha hab)) := by
  apply (tendsto_congr' (show ∀ᶠ s : ℂ in 𝓝[≠] (4/3:ℂ), (s-4/3)•kernelEisensteinL2Correction a b ha hab s= kernelEisensteinCorrectionNumerator a b ha hab s by
      filter_upwards [(show ∀ᶠ s : ℂ in 𝓝 (4/3), IsUnit (kernelRegularPencil (kernelEisensteinSpectralParameter s)) by
          exact (show ContinuousAt kernelEisensteinSpectralParameter (4/3) by
              unfold kernelEisensteinSpectralParameter
              fun_prop).eventually (by
              rw [kernelEisensteinSpectralParameter_center]
              exact kernelRegularPencil_eventually_isUnit)).filter_mono nhdsWithin_le_nhds,
        eventually_ne_nhdsWithin (show (4/3:ℂ)≠2/3 by norm_num),self_mem_nhdsWithin] with s hs htwo hfour
      have hfactor : 8/9 -kernelEisensteinSpectralParameter s=(s-4/3)*(s-2/3) := by
        unfold kernelEisensteinSpectralParameter
        ring
      change (s-4/3)•kernelSpectralResolvent (kernelEisensteinSpectralParameter s)
        (kernelL2Defect a b ha hab s)=_
      rw [kernelSpectralResolvent_decomposition _ (by
          intro he
          have hh := mul_ne_zero (sub_ne_zero.mpr hfour) (sub_ne_zero.mpr htwo)
          rw [←hfactor,he,sub_self] at hh
          exact hh rfl) hs,smul_add,smul_smul, show (s-4/3)*(17/9 /(8/9-kernelEisensteinSpectralParameter s))= 17/9 /(s-2/3) by
          rw [hfactor]
          have hcancel (x y c : ℂ) (hx : x≠0) : x*(c/(x*y))=c/y := by
            rw [div_eq_mul_inv,mul_inv_rev]
            calc
              _ = x*x⁻¹ *(c*y⁻¹) := by ring
              _ = c/y := by rw [mul_inv_cancel₀ hx,one_mul,div_eq_mul_inv]
          exact hcancel _ _ _ (sub_ne_zero.mpr hfour)]
      rfl)).mpr
  rw [← show kernelEisensteinCorrectionNumerator a b ha hab (4/3)=kernelEisensteinResidueVector a b ha hab by
      simp only [kernelEisensteinCorrectionNumerator,kernelEisensteinResidueVector,sub_self,zero_smul,add_zero]
      congr 1
      norm_num]
  exact (show AnalyticAt ℂ (kernelEisensteinCorrectionNumerator a b ha hab) (4/3:ℂ) by
      have hf := (kernelL2Defect_entire a b ha hab).analyticAt (4/3)
      exact ((show AnalyticAt ℂ (fun s => 17/9 /(s-2/3)) (4/3:ℂ) by
          apply AnalyticAt.div analyticAt_const (analyticAt_id.sub analyticAt_const)
          norm_num).smul ((ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2)
            (F := KernelQuotientL2) kernelThetaMassProjection (kernelL2Defect a b ha hab (4/3))).comp_of_eq hf rfl)).add ((analyticAt_id.sub analyticAt_const).smul (((ContinuousLinearMap.apply ℂ KernelQuotientL2).analyticAt_bilinear
                  (kernelL2Defect a b ha hab (4/3),kernelRegularL2Resolvent (kernelEisensteinSpectralParameter (4/3)))).comp₂ hf (by
                      exact (show AnalyticAt ℂ kernelRegularL2Resolvent (kernelEisensteinSpectralParameter (4/3)) by
                          rw [kernelEisensteinSpectralParameter_center]
                          exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ)
                            (E := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
                            (F := KernelQuotientL2→L[ℂ]KernelQuotientL2) kernelL2SandwichCLM
                              (kernelRegularInverseLift (8/9))).comp_of_eq (by
                                  exact (ContinuousLinearMap.analyticAt (𝕜 := ℂ)
                                    (E := kernelThetaRegular→L[ℂ]kernelThetaRegular)
                                    (F := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
                                    kernelRegularLiftCLM (Ring.inverse (kernelRegularPencil (8/9)))).comp_of_eq
                                      (((analyticOnNhd_inverse (𝕜 := ℂ)
                                              (A := kernelThetaRegular→L[ℂ]kernelThetaRegular))
                                              (kernelRegularPencil (8/9)) kernelRegularPencil_center_isUnit).comp_of_eq (kernelRegularPencil_analyticAt _) rfl) rfl) rfl).comp_of_eq (by unfold kernelEisensteinSpectralParameter; fun_prop) rfl)))).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

lemma kernelEisensteinResidueVector_graph :
    (kernelEisensteinResidueVector a b ha hab,(8/9:ℂ)•kernelEisensteinResidueVector a b ha hab)
      ∈kernelEnergyLaplacian.graph := by
  let v : KernelEnergyGraph := (17/6:ℂ)•kernelThetaNull.starProjection
    (kernelVariationalSolution (kernelL2Defect a b ha hab (4/3)))
  simpa only [v,map_smul,zero_add,kernelEisensteinResidueVector,kernelThetaMassProjection,
    kernelL2SandwichCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,kernelVariationalSolution] using! kernelSpectralFormOperator_solution_graph (8/9) 0 v (by
        rw [map_smul, show kernelSpectralFormOperator (8/9) (kernelThetaNull.starProjection (kernelVariationalSolution (kernelL2Defect a b ha hab (4/3))))=0 from kernelThetaNull.starProjection_apply_mem _,smul_zero,map_zero])
