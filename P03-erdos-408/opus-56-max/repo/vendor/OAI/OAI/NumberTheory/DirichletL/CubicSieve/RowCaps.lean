module

public import OAI.NumberTheory.DirichletL.GaussSum.PowerfulParts
public import OAI.NumberTheory.DirichletL.MeanSquare.LogarithmicBins

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding NumberField Set

open scoped Topology Classical ContDiff

namespace CompletedGauss

open LocalReflectionBrackets

noncomputable abbrev actualSextic := ActualEisensteinCubic.canonicalSextic

variable (P : Ideal O) [P.IsMaximal]

def exceptionalPiece (e : Fin 3) (n b)  :=
  if e=0 then -(rootCard (O ⧸ P) : ℂ)⁻¹
  else if e=1 then rootCard (O ⧸ P) * if n∈P then 1 else 0
  else rootCard (O ⧸ P) * if n∉P ∧ b∈P then 1 else 0

theorem rootCard_eq_sqrt_absNorm :
    rootCard (O ⧸ P)=Real.sqrt (Ideal.absNorm P) := by
  rw [rootCard,←Nat.card_eq_fintype_card]
  rfl

end CompletedGauss

open scoped MatrixGroups

namespace CubicEisenstein

def spatialHorizontal (p : SpatialCoordinates)  := p 0 + p 1 *Complex.I

section
variable (g : SL(2,ℂ)) (p : SpatialCoordinates)

def mobiusSpatialDenominator  :=
  Complex.normSq (g 1 0*spatialHorizontal p+g 1 1)+Complex.normSq (g 1 0)* p 2 ^2

def mobiusSpatialHorizontal  :=
  ((g 0 0*spatialHorizontal p+g 0 1)*star (g 1 0*spatialHorizontal p+g 1 1)+
    g 0 0*star (g 1 0)* p 2 ^2)/ mobiusSpatialDenominator g p

def mobiusSpatial : SpatialCoordinates :=
  ![(mobiusSpatialHorizontal g p).re,(mobiusSpatialHorizontal g p).im,
    p 2/mobiusSpatialDenominator g p]

section
variable (hp : 0<p 2)
include hp

lemma mobiusSpatialDenominator_pos :
    0<mobiusSpatialDenominator g p := by
  simpa only [mobiusSpatialDenominator,Complex.normSq_eq_norm_sq] using
    mobius_denominator_pos g (spatialHorizontal p) (p 2) hp

lemma mobiusSpatial_positive :
    0<mobiusSpatial g p 2 := div_pos hp (mobiusSpatialDenominator_pos g p hp)

lemma mobiusSpatial_coordinates :
    hyperbolicSpatialCoordinates (g • upperPoint (spatialHorizontal p) (p 2) hp)=mobiusSpatial g p := by
  rw [mobius_upperPoint]
  simp only [hyperbolicSpatialCoordinates,hyperbolicHorizontal_upperPoint,hyperbolicHeight_upperPoint,
    mobiusSpatial,mobiusSpatialHorizontal,mobiusSpatialDenominator,Complex.normSq_eq_norm_sq]

end

end

lemma spatialHorizontal_contDiff : ContDiff ℝ ∞ spatialHorizontal := by
  unfold spatialHorizontal
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)

lemma mobiusSpatial_contDiffAt (g) (p) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (mobiusSpatial g) p := by
  have hD := (show ContDiff ℝ ∞ (mobiusSpatialDenominator g) by
      unfold mobiusSpatialDenominator
      have hz : ContDiff ℝ ∞ (fun p => g 1 0*spatialHorizontal p+g 1 1) :=
        (contDiff_const.mul spatialHorizontal_contDiff).add contDiff_const
      have hre := Complex.reCLM.contDiff.comp hz
      have him := Complex.imCLM.contDiff.comp hz
      exact ((hre.mul hre).add (him.mul him)).add (contDiff_const.mul ((contDiff_apply ℝ ℝ 2).pow 2))).contDiffAt (x := p)
  have hh : ContDiffAt ℝ ∞ (mobiusSpatialHorizontal g) p :=
    by
      unfold mobiusSpatialHorizontal
      exact (show ContDiffAt ℝ ∞ (fun p : SpatialCoordinates => (g 0 0*spatialHorizontal p+g 0 1)*star (g 1 0*spatialHorizontal p+g 1 1)+ g 0 0*star (g 1 0)* p 2 ^2) p by
          have hz := spatialHorizontal_contDiff.contDiffAt (x := p)
          have hcz : ContDiffAt ℝ ∞ (fun p => g 1 0*spatialHorizontal p+g 1 1) p :=
            by fun_prop
          have hc := Complex.conjCLE.contDiff.contDiffAt.comp p hcz
          exact (((contDiffAt_const.mul hz).add contDiffAt_const).mul hc).add
            (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiff_apply ℝ ℝ 2).contDiffAt).pow 2))).mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hD).inv (Complex.ofReal_ne_zero.mpr (mobiusSpatialDenominator_pos g p hp).ne'))
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.contDiffAt.comp p hh
  · exact Complex.imCLM.contDiff.contDiffAt.comp p hh
  · exact (by fun_prop : ContDiffAt ℝ ∞ (fun p => p 2) p).div hD
      (mobiusSpatialDenominator_pos g p hp).ne'

abbrev PositiveSpatial := {p : SpatialCoordinates // 0<p 2}

def positiveSpatialToUpper (p : PositiveSpatial) : UpperCoordinates :=
  ⟨(spatialHorizontal p.1,p.1 2),p.2⟩

def upperToPositiveSpatial (p : UpperCoordinates) : PositiveSpatial :=
  ⟨![p.1.1.re,p.1.1.im,p.1.2],p.2⟩

def positiveSpatialUpperHomeomorph : PositiveSpatial ≃ₜ UpperCoordinates where
  toFun := positiveSpatialToUpper
  invFun := upperToPositiveSpatial
  left_inv p := by
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [upperToPositiveSpatial,positiveSpatialToUpper,spatialHorizontal]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Complex.re_add_im _
    · rfl
  continuous_toFun := (by
      apply Continuous.subtype_mk
      exact (spatialHorizontal_contDiff.continuous.comp continuous_subtype_val).prodMk
        ((continuous_apply 2).comp continuous_subtype_val))
  continuous_invFun := (by
      apply Continuous.subtype_mk
      fun_prop)

def positiveSpatialHomeomorph  :=
  positiveSpatialUpperHomeomorph.trans upperCoordinatesHomeomorph

lemma hyperbolicSpatial_isOpenEmbedding : Topology.IsOpenEmbedding hyperbolicSpatialCoordinates := by
  have ho : IsOpen {p : SpatialCoordinates | 0<p 2} := isOpen_lt continuous_const (by fun_prop)
  have he := ho.isOpenEmbedding_subtypeVal.comp positiveSpatialHomeomorph.symm.isOpenEmbedding
  exact he

abbrev KernelQuotient := IntegralOrbitQuotient globalKubotaKernel

def hyperbolicSpatialChart  :=
  hyperbolicSpatial_isOpenEmbedding.toOpenPartialHomeomorph hyperbolicSpatialCoordinates

@[simp] lemma hyperbolicSpatialChart_apply (w : HyperbolicSpace) :
    hyperbolicSpatialChart w=hyperbolicSpatialCoordinates w := rfl

@[simp] lemma hyperbolicSpatialChart_source : hyperbolicSpatialChart.source=Set.univ := rfl

lemma hyperbolicSpatialChart_target_positive {p }
    (hp : p∈hyperbolicSpatialChart.target) : 0<p 2 := by
  have hh := hyperbolicSpatialCoordinates_positive (hyperbolicSpatialChart.symm p)
  rwa [← hyperbolicSpatialChart_apply,hyperbolicSpatialChart.right_inv hp] at hh

section
variable (w : HyperbolicSpace)

def kernelLocalLift : OpenPartialHomeomorph KernelQuotient HyperbolicSpace :=
  kernelQuotient_localHomeomorph.localInverseAt w

@[simp] lemma kernelLocalLift_symm :
    (kernelLocalLift w).symm=integralOrbitProjection globalKubotaKernel :=
  kernelQuotient_localHomeomorph.localInverseAt_symm w

end

section
variable {X : Type*} [TopologicalSpace X] {f g : X→HyperbolicSpace} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
include hf hg

lemma kernel_lifts_eventually_eq
    (hfg : f x=g x)
    (hproj : (fun y => integralOrbitProjection globalKubotaKernel (f y))=ᶠ[𝓝 x]
      fun y => integralOrbitProjection globalKubotaKernel (g y)) : f=ᶠ[𝓝 x]g := by
  obtain ⟨U,hU,hx,hUinj⟩ := kernelQuotient_localHomeomorph.isLocallyInjective (f x)
  filter_upwards [hf (hU.mem_nhds hx), hg (hU.mem_nhds (hfg ▸ hx)),hproj] with y hyf hyg hye
  exact hUinj hyf hyg hye

lemma kernel_lifts_eventually_deck
    (hproj : (fun y => integralOrbitProjection globalKubotaKernel (f y))=ᶠ[𝓝 x]
      fun y => integralOrbitProjection globalKubotaKernel (g y)) :
    ∃M : globalKubotaKernel, f=ᶠ[𝓝 x] fun y => integralComplexMatrix M • g y := by
  have he := (integralOrbitProjection_eq_iff globalKubotaKernel (f x) (g x)).mp
    hproj.self_of_nhds
  obtain ⟨M,hM⟩ := MulAction.mem_orbit_iff.mp he
  refine ⟨M,kernel_lifts_eventually_eq hf
    ((continuous_hyperbolic_action (integralComplexMatrix M)).continuousAt.comp hg) hM.symm ?_⟩
  filter_upwards [hproj] with y hy
  simpa only [integralOrbitProjection_eq] using hy

end

lemma mobiusSpatial_coordinates_global (g) (w) :
    hyperbolicSpatialCoordinates (g•w)=mobiusSpatial g (hyperbolicSpatialCoordinates w) := by
  nth_rw 1 [← hyperbolicSpatialCoordinates_reconstruct w]
  exact mobiusSpatial_coordinates g _ _

section
variable (w : HyperbolicSpace) (p : SpatialCoordinates)

def kernelCoordinateTransition  :=
  hyperbolicSpatialCoordinates (kernelLocalLift w
    (integralOrbitProjection globalKubotaKernel (hyperbolicSpatialChart.symm p)))

lemma kernelCoordinateTransition_contDiffAt
    (hp : p∈hyperbolicSpatialChart.target)
    (hq : integralOrbitProjection globalKubotaKernel (hyperbolicSpatialChart.symm p)∈
      (kernelLocalLift w).source) : ContDiffAt ℝ ∞ (kernelCoordinateTransition w) p := by
  obtain ⟨M,hM⟩ := show ∃M : globalKubotaKernel,kernelCoordinateTransition w=ᶠ[𝓝 p] mobiusSpatial (integralComplexMatrix M) by
      have hc : ContinuousAt hyperbolicSpatialChart.symm p :=
        hyperbolicSpatialChart.symm.continuousAt hp
      have hπ := (continuous_integralOrbitProjection globalKubotaKernel).continuousAt.comp hc
      have hqn : ∀ᶠ y in 𝓝 p,integralOrbitProjection globalKubotaKernel
          (hyperbolicSpatialChart.symm y)∈(kernelLocalLift w).source :=
        hπ ((kernelLocalLift w).open_source.mem_nhds hq)
      obtain ⟨M,hM⟩ := kernel_lifts_eventually_deck (show ContinuousAt (fun y => kernelLocalLift w (integralOrbitProjection globalKubotaKernel (hyperbolicSpatialChart.symm y))) p from ((kernelLocalLift w).continuousAt hq).comp
            (f := fun y => integralOrbitProjection globalKubotaKernel
              (hyperbolicSpatialChart.symm y)) hπ) hc (by
                  filter_upwards [hqn] with y hy
                  exact kernelQuotient_localHomeomorph.apply_localInverseAt_of_mem hy)
      refine ⟨M,?_⟩
      filter_upwards [hM,hyperbolicSpatialChart.open_target.mem_nhds hp] with y hy hyt
      change hyperbolicSpatialCoordinates _=mobiusSpatial _ y
      rw [hy,mobiusSpatial_coordinates_global]
      exact congrArg _ (hyperbolicSpatialChart.right_inv hyt)
  exact (mobiusSpatial_contDiffAt _ p (hyperbolicSpatialChart_target_positive hp)).congr_of_eventuallyEq hM

end

variable (q : KernelQuotient)

def kernelQuotientChart  :=
  (kernelLocalLift q.out).trans hyperbolicSpatialChart

@[simp] lemma kernelQuotientChart_symm (p : SpatialCoordinates) :
    (kernelQuotientChart q).symm p=
      integralOrbitProjection globalKubotaKernel (hyperbolicSpatialChart.symm p) := by
  change (kernelLocalLift q.out).symm (hyperbolicSpatialChart.symm p)=_
  rw [kernelLocalLift_symm]
