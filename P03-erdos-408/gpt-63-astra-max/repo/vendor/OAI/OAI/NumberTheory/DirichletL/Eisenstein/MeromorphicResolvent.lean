module

public import OAI.NumberTheory.DirichletL.Eisenstein.FredholmAlternative

@[expose] public noncomputable section

namespace OAI.CubicEisenstein
open Filter
open scoped Topology
open Complex
open scoped Classical LSeries.notation ArithmeticFunction.Moebius ContDiff

lemma kernelSpectralFormOperator_analyticAt (z : ℂ) :
    AnalyticAt ℂ kernelSpectralFormOperator z := by
  let S : KernelEnergyGraph→L[ℂ]KernelEnergyGraph := kernelEnergyMass.adjoint.comp kernelEnergyMass
  have hc : AnalyticAt ℂ (· • S) <| z+1 := by
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] using!
      (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ)
        (F := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) S) <| z+1)
  exact analyticAt_const.sub <| hc.comp_of_eq (analyticAt_id.add analyticAt_const) rfl

section
open scoped InnerProductSpace

def kernelMassGram : KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  kernelEnergyMass.adjoint.comp kernelEnergyMass

private lemma selfAdjoint_adjoint_comp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) : IsSelfAdjoint <| A.adjoint.comp A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp

lemma kernelMassGram_selfAdjoint : IsSelfAdjoint kernelMassGram :=
  selfAdjoint_adjoint_comp kernelEnergyMass

def kernelThetaNull : Submodule ℂ KernelEnergyGraph :=
  kernelSpectralFormOperator (8/9:ℂ) |>.ker

def kernelThetaRegular : Submodule ℂ KernelEnergyGraph := kernelThetaNullᗮ

instance kernelThetaNull_complete : CompleteSpace kernelThetaNull :=
  kernelSpectralFormOperator (8/9:ℂ) |>.isClosed_ker.completeSpace_coe

instance kernelThetaRegular_complete : CompleteSpace kernelThetaRegular :=
  kernelThetaNull.isClosed_orthogonal.completeSpace_coe

lemma kernelThetaNull_gram_eq (u : KernelEnergyGraph) (hu : u∈kernelThetaNull) :
    kernelMassGram u=(9/17:ℂ)•u := by
  have hh : u-(8/9+1:ℂ)•kernelMassGram u=0 := hu
  have he : u=(17/9:ℂ)•kernelMassGram u := by
    simpa only [show (8/9+1:ℂ)=17/9 by norm_num] using sub_eq_zero.mp hh
  calc
    _ = (9/17:ℂ)•((17/9:ℂ)•kernelMassGram u) := by rw [smul_smul]; norm_num
    _ = _ := by rw [←he]

lemma kernelThetaNull_spectral_eq (z : ℂ) (u : KernelEnergyGraph) (hu : u∈kernelThetaNull) :
    kernelSpectralFormOperator z u=((8/9-z)*(9/17):ℂ)•u := by
  change u-(z+1)•kernelMassGram u=_
  rw [kernelThetaNull_gram_eq u hu,smul_smul]
  trans (1-(z+1)*(9/17):ℂ)•u
  · rw [sub_smul,one_smul]
  · ring

lemma kernelMassGram_preserves_regular (u : KernelEnergyGraph) (hu : u∈kernelThetaRegular) :
    kernelMassGram u∈kernelThetaRegular := by
  apply kernelThetaNull.mem_orthogonal _ |>.mpr
  intro v hv
  rw [show inner ℂ v (kernelMassGram u)=inner ℂ (kernelMassGram v) u by
    simpa only [ContinuousLinearMap.coe_coe] using kernelMassGram_selfAdjoint.isSymmetric v u |>.symm,kernelThetaNull_gram_eq v hv,inner_smul_left (𝕜 := ℂ) v u (9/17:ℂ),
    kernelThetaNull.inner_right_of_mem_orthogonal hv hu,mul_zero]

def kernelRegularGram : kernelThetaRegular→L[ℂ]kernelThetaRegular :=
  kernelMassGram.restrict kernelMassGram_preserves_regular

def kernelRegularPencil (z : ℂ) : kernelThetaRegular→L[ℂ]kernelThetaRegular :=
  ContinuousLinearMap.id ℂ kernelThetaRegular-(z+1)•kernelRegularGram

lemma kernelRegularPencil_apply (z : ℂ) (u : kernelThetaRegular) :
    (kernelRegularPencil z u:KernelEnergyGraph)=kernelSpectralFormOperator z u := rfl

lemma kernelRegularPencil_center_isUnit : IsUnit <| kernelRegularPencil (8/9:ℂ) := by
  apply ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := kernelThetaRegular) |>.mpr
  constructor
  · intro u v huv
    apply ker_orthogonal_restriction_injective <| kernelSpectralFormOperator (8/9:ℂ)
    exact congrArg (fun w : kernelThetaRegular => (w:KernelEnergyGraph)) huv
  · intro v
    have he : (kernelSpectralFormOperator (8/9:ℂ)).range=kernelThetaRegular := by
      exact selfAdjoint_range_eq_ker_orthogonal _
        (by convert kernelSpectralFormOperator_selfAdjoint <| 8/9 using 1 ; norm_num)
        kernel_theta_spectral_fredholm.isClosed_range
    have hv : (v:KernelEnergyGraph)∈(kernelSpectralFormOperator (8/9:ℂ)).range := by
      rw [he]
      exact v.2
    obtain ⟨u,hu⟩ := hv
    change kernelSpectralFormOperator (8/9:ℂ) u=(v:KernelEnergyGraph) at hu
    let w : kernelThetaRegular := ⟨u-kernelThetaNull.starProjection u,kernelThetaNull.sub_starProjection_mem_orthogonal u⟩
    refine ⟨w,Subtype.ext ?_⟩
    rw [kernelRegularPencil_apply]
    change kernelSpectralFormOperator (8/9:ℂ) (u-kernelThetaNull.starProjection u)=v
    rw [map_sub,hu]
    have hz : kernelSpectralFormOperator (8/9:ℂ) (kernelThetaNull.starProjection u)=0 :=
      kernelThetaNull.starProjection_apply_mem u
    rw [hz,sub_zero]

abbrev endomorphismNormedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] : NormedSpace ℂ (E →L[ℂ] E) := inferInstance

local instance : NormedSpace ℂ (kernelThetaRegular →L[ℂ] kernelThetaRegular) :=
  endomorphismNormedSpace kernelThetaRegular

lemma kernelRegularPencil_analyticAt (z : ℂ) :
    AnalyticAt ℂ kernelRegularPencil z := by
  have hc : AnalyticAt ℂ (· • kernelRegularGram) <| z+1 := by
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] using!
      (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ)
        (F := kernelThetaRegular→L[ℂ]kernelThetaRegular)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) kernelRegularGram) <| z+1)
  exact analyticAt_const.sub <| hc.comp_of_eq (analyticAt_id.add analyticAt_const) rfl

lemma kernelRegularPencil_eventually_isUnit :
    ∀ᶠ z : ℂ in 𝓝 (8/9:ℂ), IsUnit (kernelRegularPencil z) :=
  kernelRegularPencil_analyticAt (8/9) |>.continuousAt.eventually
    <| Units.isOpen (R := kernelThetaRegular→L[ℂ]kernelThetaRegular) |>.mem_nhds
      <| show kernelRegularPencil (8/9)∈{x : kernelThetaRegular→L[ℂ]kernelThetaRegular | IsUnit x} from
        kernelRegularPencil_center_isUnit

lemma kernelRegularInverse_analyticAt :
    AnalyticAt ℂ (fun z : ℂ => Ring.inverse (kernelRegularPencil z)) (8/9:ℂ) := by
  exact ((analyticOnNhd_inverse (𝕜 := ℂ)
    (A := kernelThetaRegular→L[ℂ]kernelThetaRegular))
    (kernelRegularPencil (8/9)) kernelRegularPencil_center_isUnit).comp_of_eq (kernelRegularPencil_analyticAt (8/9)) rfl

def continuousLinearSandwich {H G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : H →L[ℂ] G) (B : G →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (G →L[ℂ] G) :=
  ContinuousLinearMap.compL ℂ G H G A |>.comp
    <| ContinuousLinearMap.compL ℂ G H H |>.flip B

def kernelRegularLiftCLM :
    (kernelThetaRegular→L[ℂ]kernelThetaRegular)→L[ℂ](KernelEnergyGraph→L[ℂ]KernelEnergyGraph) :=
  continuousLinearSandwich (H := kernelThetaRegular) (G := KernelEnergyGraph)
    kernelThetaRegular.subtypeL
    kernelThetaRegular.orthogonalProjectionOnto

def kernelRegularInverseLift (z : ℂ) : KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  kernelRegularLiftCLM <| Ring.inverse <| kernelRegularPencil z

lemma kernelRegularInverseLift_apply (z : ℂ) (u : KernelEnergyGraph) :
    kernelRegularInverseLift z u =
      (Ring.inverse (kernelRegularPencil z) <| kernelThetaRegular.orthogonalProjectionOnto u :
        KernelEnergyGraph) := rfl

lemma kernelRegularInverseLift_analyticAt :
    AnalyticAt ℂ kernelRegularInverseLift (8/9:ℂ) := by
  exact ContinuousLinearMap.analyticAt (𝕜 := ℂ)
    (E := kernelThetaRegular→L[ℂ]kernelThetaRegular)
    (F := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
    kernelRegularLiftCLM (Ring.inverse <| kernelRegularPencil <| 8/9) |>.comp_of_eq
      kernelRegularInverse_analyticAt rfl

section
variable (z : ℂ)

def kernelLocalEnergyResolvent : KernelEnergyGraph→L[ℂ]KernelEnergyGraph :=
  (17/9/(8/9-z):ℂ) • kernelThetaNull.starProjection + kernelRegularInverseLift z

lemma kernelSpectralFormOperator_regularInverseLift
    (hz : IsUnit <| kernelRegularPencil z) (u : KernelEnergyGraph) :
    kernelSpectralFormOperator z (kernelRegularInverseLift z u)=
      kernelThetaRegular.starProjection u := by
  rw [kernelRegularInverseLift_apply,←kernelRegularPencil_apply]
  have he := congrArg (· <| kernelThetaRegular.orthogonalProjectionOnto u)
      <| Ring.mul_inverse_cancel (kernelRegularPencil z) hz
  apply congrArg <;> assumption

lemma kernelLocalEnergyResolvent_right_inverse (hne : z≠8/9)
    (hz : IsUnit <| kernelRegularPencil z) (u : KernelEnergyGraph) :
    kernelSpectralFormOperator z (kernelLocalEnergyResolvent z u)=u := by
  change kernelSpectralFormOperator z
    ((17/9/(8/9-z):ℂ) • kernelThetaNull.starProjection u + kernelRegularInverseLift z u)=u
  rw [map_add,map_smul,kernelThetaNull_spectral_eq z _
    <| kernelThetaNull.starProjection_apply_mem u,smul_smul]
  have hc : (17/9/(8/9-z):ℂ)*((8/9-z)*(9/17))=1 := by
    calc
      _ = (17/9/(8/9-z):ℂ)*(8/9-z)*(9/17) := by ring
      _ = (17/9:ℂ)*(9/17) := by rw [div_mul_cancel₀ _ <| sub_ne_zero.mpr hne.symm]
    norm_num
  rw [hc,one_smul,kernelSpectralFormOperator_regularInverseLift z hz]
  exact kernelThetaNull.starProjection_add_starProjection_orthogonal u

end

lemma selfAdjoint_one_sub_smul_normal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H→L[ℂ]H)
    (hS : IsSelfAdjoint S) (z : ℂ) : IsStarNormal <| 1-z•S := by
  let := hS.isStarNormal
  infer_instance

variable (z : ℂ)

lemma kernelSpectralFormOperator_normal : IsStarNormal <| kernelSpectralFormOperator z := selfAdjoint_one_sub_smul_normal kernelMassGram kernelMassGram_selfAdjoint <| z+1

variable (hne : z≠8/9) (hz : IsUnit <| kernelRegularPencil z)
include hne hz

lemma kernelSpectralFormOperator_isUnit_near : IsUnit <| kernelSpectralFormOperator z := by
  have hsur : Function.Surjective <| kernelSpectralFormOperator z := fun u =>
    ⟨kernelLocalEnergyResolvent z u,kernelLocalEnergyResolvent_right_inverse z hne hz u⟩
  apply ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := KernelEnergyGraph) |>.mpr
  refine ⟨?_,hsur⟩
  change Function.Injective (kernelSpectralFormOperator z).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  rw [←ContinuousLinearMap.IsStarNormal.orthogonal_range <| kernelSpectralFormOperator_normal z]
  rw [LinearMap.range_eq_top.mpr hsur,Submodule.top_orthogonal_eq_bot]

lemma kernelLocalEnergyResolvent_eq_inverse :
    kernelLocalEnergyResolvent z = Ring.inverse (kernelSpectralFormOperator z) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := KernelEnergyGraph) |>.mp
    (kernelSpectralFormOperator_isUnit_near z hne hz) |>.1
  rw [kernelLocalEnergyResolvent_right_inverse z hne hz]
  exact congrArg (fun A : KernelEnergyGraph→L[ℂ]KernelEnergyGraph => A u)
    (Ring.mul_inverse_cancel (kernelSpectralFormOperator z) <| kernelSpectralFormOperator_isUnit_near z hne hz) |>.symm

end

lemma selfAdjoint_pencil_isUnit_nonreal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : H→L[ℂ]H)
    (hS : IsSelfAdjoint S) (z : ℂ) (hz : z.im≠0) : IsUnit <| 1-z•S := by
  have hne : z≠0 := fun h => hz <| by rw [h]; rfl
  have hi : z⁻¹.im≠0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hz) <| mt Complex.normSq_eq_zero.mp hne
  have hu := spectrum.notMem_iff (R := ℂ) (A := H→L[ℂ]H) |>.mp fun h => hi <| hS.im_eq_zero_of_mem_spectrum h
  simpa only [Units.smul_def,Units.val_mk0,Algebra.algebraMap_eq_smul_one,
    smul_sub,smul_smul,mul_inv_cancel₀ hne,one_smul] using (hu.smul <| Units.mk0 z hne)

section
variable (z : ℂ)

lemma kernelSpectralFormOperator_isUnit_nonreal (hz : z.im≠0) :
    IsUnit <| kernelSpectralFormOperator z := selfAdjoint_pencil_isUnit_nonreal kernelMassGram kernelMassGram_selfAdjoint (z+1)
    <| by simpa using hz

lemma kernelSpectralFormInverse_analyticAt_of_isUnit
    (hz : IsUnit (kernelSpectralFormOperator z)) :
    AnalyticAt ℂ (fun w => Ring.inverse (kernelSpectralFormOperator w)) z := by
  exact ((analyticOnNhd_inverse (𝕜 := ℂ)
    (A := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)) (kernelSpectralFormOperator z) hz).comp_of_eq (kernelSpectralFormOperator_analyticAt z) rfl

lemma kernelSpectralFormInverse_analyticAt_nonreal (hz : z.im≠0) :
    AnalyticAt ℂ (fun w => Ring.inverse <| kernelSpectralFormOperator w) z :=
  kernelSpectralFormInverse_analyticAt_of_isUnit z <| kernelSpectralFormOperator_isUnit_nonreal z hz

end
open scoped InnerProductSpace

def kernelL2SandwichCLM : (KernelEnergyGraph→L[ℂ]KernelEnergyGraph)→L[ℂ]
    (KernelQuotientL2→L[ℂ]KernelQuotientL2) :=
  continuousLinearSandwich kernelEnergyMass kernelEnergyMass.adjoint

section
variable (z : ℂ)

def kernelSpectralResolvent : KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  kernelL2SandwichCLM <| Ring.inverse <| kernelSpectralFormOperator z

lemma kernelSpectralResolvent_apply (F : KernelQuotientL2) :
    kernelSpectralResolvent z F=
      kernelEnergyMass (Ring.inverse (kernelSpectralFormOperator z) <| kernelVariationalSolution F) := rfl

lemma kernelSpectralResolvent_analyticAt_nonreal (hz : z.im≠0) :
    AnalyticAt ℂ kernelSpectralResolvent z := by
  exact ContinuousLinearMap.analyticAt (𝕜 := ℂ)
    (E := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
    (F := KernelQuotientL2→L[ℂ]KernelQuotientL2) kernelL2SandwichCLM
      (Ring.inverse <| kernelSpectralFormOperator z) |>.comp_of_eq
    (kernelSpectralFormInverse_analyticAt_nonreal z hz) rfl

variable (hz : IsUnit <| kernelSpectralFormOperator z)
include hz

lemma kernelSpectralResolvent_left_inverse (u : kernelEnergyLaplacian.domain) :
    kernelSpectralResolvent z (kernelEnergyLaplacian u-z•(u:KernelQuotientL2))=u := by
  rw [kernelSpectralResolvent_apply,←kernelSpectralFormOperator_of_domain z u]
  have hi := congrArg (· <| kernelVariationalSolution <| kernelEnergyLaplacian u+u)
      <| Ring.inverse_mul_cancel (kernelSpectralFormOperator z) hz
  change Ring.inverse (kernelSpectralFormOperator z)
    (kernelSpectralFormOperator z <| kernelVariationalSolution <| kernelEnergyLaplacian u+u)=
      kernelVariationalSolution (kernelEnergyLaplacian u+u) at hi
  rw [hi]
  exact kernelEnergyLaplacian_resolvent_relation u

lemma kernelSpectralResolvent_unique
    (u F : KernelQuotientL2) (hu : (u,F+z•u)∈kernelEnergyLaplacian.graph) :
    kernelSpectralResolvent z F=u := by
  let v : kernelEnergyLaplacian.domain := ⟨u,LinearPMap.mem_domain_of_mem_graph hu⟩
  have hh := kernelSpectralResolvent_left_inverse z hz v
  rw [kernelEnergyLaplacian.mem_graph_snd_inj (kernelEnergyLaplacian.mem_graph v) hu rfl] at hh
  simpa only [v,add_sub_cancel_right] using hh

end

def kernelEisensteinSpectralParameter (s : ℂ) : ℂ := s*(2-s)

def kernelEisensteinResolvent (s : ℂ) : KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  kernelSpectralResolvent <| kernelEisensteinSpectralParameter s

lemma kernelEisensteinSpectralParameter_center :
    kernelEisensteinSpectralParameter (4/3)=8/9 := by
  norm_num [kernelEisensteinSpectralParameter]

section
variable (s : ℂ) (hs : s.re≠1) (hi : s.im≠0)
include hs hi

lemma kernelEisensteinSpectralParameter_nonreal :
    (kernelEisensteinSpectralParameter s).im≠0 := by
  have he : (kernelEisensteinSpectralParameter s).im=2*(1-s.re)*s.im := by
    simp only [kernelEisensteinSpectralParameter,Complex.mul_im,Complex.sub_re,Complex.sub_im]
    norm_num
    ring
  grind

lemma kernelEisensteinResolvent_analyticAt_nonreal :
    AnalyticAt ℂ kernelEisensteinResolvent s := kernelSpectralResolvent_analyticAt_nonreal _
    (kernelEisensteinSpectralParameter_nonreal s hs hi) |>.comp_of_eq
      (by unfold kernelEisensteinSpectralParameter; fun_prop) rfl

end

lemma kernelEisensteinPencil_eventually_isUnit :
    ∀ᶠ s : ℂ in 𝓝[≠] (4/3:ℂ), IsUnit (kernelSpectralFormOperator <| kernelEisensteinSpectralParameter s) := by
  have hc : ContinuousAt kernelEisensteinSpectralParameter (4/3:ℂ) := by
    unfold kernelEisensteinSpectralParameter
    fun_prop
  have hp : ∀ᶠ s : ℂ in 𝓝 (4/3:ℂ), IsUnit (kernelRegularPencil <| kernelEisensteinSpectralParameter s) := by
    exact hc.eventually <| by
      rw [kernelEisensteinSpectralParameter_center]
      exact kernelRegularPencil_eventually_isUnit
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
    eventually_ne_nhdsWithin (show (4/3:ℂ)≠2/3 by norm_num),self_mem_nhdsWithin] with s hs htwo hfour
  apply kernelSpectralFormOperator_isUnit_near _ _ hs
  intro he
  rcases mul_eq_zero.mp <| by
    have hid : (s-4/3)*(s-2/3)=(8/9:ℂ)-kernelEisensteinSpectralParameter s := by
      unfold kernelEisensteinSpectralParameter
      ring
    rw [hid,he,sub_self] with h | h
  · exact hfour <| sub_eq_zero.mp h
  · exact htwo <| sub_eq_zero.mp h

section
variable (a b : ℝ) (ha : 0<a) (hab : a<b) (s : ℂ)

def kernelEisensteinL2Correction :
    KernelQuotientL2 :=
  kernelEisensteinResolvent s <| kernelL2Defect a b ha hab s

lemma kernelEisensteinL2Correction_analyticAt_nonreal (hs : s.re≠1) (hi : s.im≠0) :
    AnalyticAt ℂ (kernelEisensteinL2Correction a b ha hab) s := ContinuousLinearMap.apply ℂ KernelQuotientL2 |>.analyticAt_bilinear
    (kernelL2Defect a b ha hab s,kernelEisensteinResolvent s) |>.comp₂
      (kernelL2Defect_entire a b ha hab |>.analyticAt s)
      <| kernelEisensteinResolvent_analyticAt_nonreal s hs hi

lemma kernelEisensteinL2Correction_unique (hs : IsUnit <| kernelSpectralFormOperator <| kernelEisensteinSpectralParameter s)
    (u : KernelQuotientL2)
    (hu : (u,kernelL2Defect a b ha hab s+kernelEisensteinSpectralParameter s•u)∈kernelEnergyLaplacian.graph) :
    kernelEisensteinL2Correction a b ha hab s=u :=
  kernelSpectralResolvent_unique _ hs _ _ hu

end

def kernelThetaMassProjection : KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  kernelL2SandwichCLM kernelThetaNull.starProjection

def kernelRegularL2Resolvent (z : ℂ) : KernelQuotientL2→L[ℂ]KernelQuotientL2 :=
  kernelL2SandwichCLM <| kernelRegularInverseLift z

lemma kernelRegularL2Resolvent_analyticAt :
    AnalyticAt ℂ kernelRegularL2Resolvent (8/9:ℂ) := by
  exact ContinuousLinearMap.analyticAt (𝕜 := ℂ)
    (E := KernelEnergyGraph→L[ℂ]KernelEnergyGraph)
    (F := KernelQuotientL2→L[ℂ]KernelQuotientL2) kernelL2SandwichCLM
      (kernelRegularInverseLift <| 8/9) |>.comp_of_eq kernelRegularInverseLift_analyticAt rfl

lemma kernelSpectralResolvent_decomposition (z : ℂ) (hne : z≠8/9)
    (hz : IsUnit <| kernelRegularPencil z) (F : KernelQuotientL2) :
    kernelSpectralResolvent z F=(17/9/(8/9-z):ℂ)•kernelThetaMassProjection F+
      kernelRegularL2Resolvent z F := by
  unfold kernelSpectralResolvent
  rw [←kernelLocalEnergyResolvent_eq_inverse z hne hz]
  simp only [kernelLocalEnergyResolvent,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,kernelThetaMassProjection,kernelRegularL2Resolvent]

variable (a b : ℝ) (ha : 0<a) (hab : a<b)

def kernelEisensteinCorrectionNumerator (s : ℂ) :
    KernelQuotientL2 :=
  (17/9/(s-2/3):ℂ)•kernelThetaMassProjection (kernelL2Defect a b ha hab s)+
    (s-4/3)•kernelRegularL2Resolvent (kernelEisensteinSpectralParameter s)
      (kernelL2Defect a b ha hab s)

def kernelEisensteinResidueVector : KernelQuotientL2 :=
  (17/6:ℂ)•kernelThetaMassProjection (kernelL2Defect a b ha hab <| 4/3)

lemma kernelEisensteinCorrectionNumerator_center :
    kernelEisensteinCorrectionNumerator a b ha hab (4/3)=kernelEisensteinResidueVector a b ha hab := by
  simp only [kernelEisensteinCorrectionNumerator,kernelEisensteinResidueVector,sub_self,zero_smul,add_zero]
  congr 1
  norm_num

lemma kernelEisensteinCorrectionNumerator_analyticAt :
    AnalyticAt ℂ (kernelEisensteinCorrectionNumerator a b ha hab) (4/3:ℂ) := by
  have hf := kernelL2Defect_entire a b ha hab |>.analyticAt (4/3:ℂ)
  have hp := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := KernelQuotientL2)
    (F := KernelQuotientL2) kernelThetaMassProjection (kernelL2Defect a b ha hab <| 4/3) |>.comp_of_eq hf rfl
  have happ := ContinuousLinearMap.apply ℂ KernelQuotientL2 |>.analyticAt_bilinear
    (kernelL2Defect a b ha hab <| 4/3,kernelRegularL2Resolvent <| kernelEisensteinSpectralParameter <| 4/3) |>.comp₂ hf <| by
      have hreg : AnalyticAt ℂ kernelRegularL2Resolvent <| kernelEisensteinSpectralParameter <| 4/3 := by
        rw [kernelEisensteinSpectralParameter_center]
        exact kernelRegularL2Resolvent_analyticAt
      exact hreg.comp_of_eq (by unfold kernelEisensteinSpectralParameter; fun_prop) rfl
  have hscalar : AnalyticAt ℂ (fun s : ℂ => 17/9/(s-2/3)) (4/3:ℂ) := by
    apply AnalyticAt.div analyticAt_const <| analyticAt_id.sub analyticAt_const
    norm_num
  exact hscalar.smul hp |>.add <| analyticAt_id.sub analyticAt_const |>.smul happ

lemma kernelEisensteinCorrectionNumerator_eventually :
    ∀ᶠ s : ℂ in 𝓝[≠] (4/3:ℂ),
      (s-4/3)•kernelEisensteinL2Correction a b ha hab s=
        kernelEisensteinCorrectionNumerator a b ha hab s := by
  have hc : ContinuousAt kernelEisensteinSpectralParameter (4/3:ℂ) := by
    unfold kernelEisensteinSpectralParameter
    fun_prop
  have hp : ∀ᶠ s : ℂ in 𝓝 (4/3:ℂ), IsUnit (kernelRegularPencil <| kernelEisensteinSpectralParameter s) := by
    exact hc.eventually <| by
      rw [kernelEisensteinSpectralParameter_center]
      exact kernelRegularPencil_eventually_isUnit
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
    eventually_ne_nhdsWithin (show (4/3:ℂ)≠2/3 by norm_num),self_mem_nhdsWithin] with s hs htwo hfour
  have hfactor : (8/9:ℂ)-kernelEisensteinSpectralParameter s=(s-4/3)*(s-2/3) := by
    unfold kernelEisensteinSpectralParameter
    ring
  have hne : kernelEisensteinSpectralParameter s≠8/9 := by
    intro he
    have hh := mul_ne_zero (sub_ne_zero.mpr hfour) <| sub_ne_zero.mpr htwo
    rw [←hfactor,he,sub_self] at hh
    exact hh rfl
  change (s-4/3)•kernelSpectralResolvent (kernelEisensteinSpectralParameter s)
    (kernelL2Defect a b ha hab s)=_
  rw [kernelSpectralResolvent_decomposition _ hne hs,smul_add,smul_smul]
  have hscalar : (s-4/3)*(17/9/(8/9-kernelEisensteinSpectralParameter s))=17/9/(s-2/3) := by
    rw [hfactor]
    have hcancel (x y c : ℂ) (hx : x≠0) : x*(c/(x*y))=c/y := by
      rw [div_eq_mul_inv,mul_inv_rev]
      trans x*x⁻¹*(c*y⁻¹)
      · ring
      · rw [mul_inv_cancel₀ hx,one_mul,div_eq_mul_inv]
    exact hcancel _ _ _ <| sub_ne_zero.mpr hfour
  rw [hscalar]
  rfl

lemma kernelEisensteinResidueVector_limit :
    Tendsto (fun s : ℂ => (s-4/3)•kernelEisensteinL2Correction a b ha hab s)
      (𝓝[≠] (4/3:ℂ)) <| 𝓝 <| kernelEisensteinResidueVector a b ha hab := by
  apply tendsto_congr' (kernelEisensteinCorrectionNumerator_eventually a b ha hab) |>.mpr
  rw [←kernelEisensteinCorrectionNumerator_center a b ha hab]
  exact kernelEisensteinCorrectionNumerator_analyticAt a b ha hab |>.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

lemma kernelEisensteinResidueVector_graph :
    (kernelEisensteinResidueVector a b ha hab,(8/9:ℂ)•kernelEisensteinResidueVector a b ha hab)
      ∈kernelEnergyLaplacian.graph := by
  let v : KernelEnergyGraph := (17/6:ℂ)•kernelThetaNull.starProjection
    (kernelVariationalSolution <| kernelL2Defect a b ha hab <| 4/3)
  have hh := kernelSpectralFormOperator_solution_graph (8/9) 0 v <| by
    change kernelSpectralFormOperator (8/9) ((17/6:ℂ)•kernelThetaNull.starProjection _)=_
    rw [map_smul]
    have hz : kernelSpectralFormOperator (8/9) (kernelThetaNull.starProjection
        <| kernelVariationalSolution <| kernelL2Defect a b ha hab <| 4/3)=0 :=
      kernelThetaNull.starProjection_apply_mem _
    rw [hz,smul_zero,map_zero]
  simpa only [v,map_smul,zero_add,kernelEisensteinResidueVector,kernelThetaMassProjection,
    kernelL2SandwichCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,kernelVariationalSolution] using! hh

end OAI.CubicEisenstein
