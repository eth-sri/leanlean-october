module

public import OAI.NumberTheory.DirichletL.CubicSieve.RankMargins

@[expose] public noncomputable section

namespace OAI.CompletedUnitRows
open scoped Topology
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius ContDiff
open ConcretePrimeRowBridge hiding O
open UnrestrictedIdealReindex (unitIdealEquiv span_unit_generator)

local instance : Fintype ActualEisensteinCubic.Oˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

section
variable (z : ActualEisensteinCubic.O)

def rowUnit : ActualEisensteinCubic.Oˣ :=
  if hz : z=0 then 1 else (unitIdealEquiv.symm ⟨z,hz⟩).1

lemma rowUnit_spec (hz : z≠0) :
    (rowUnit z).val * idealGenerator ⟮z⟯ = z := by
  let p := unitIdealEquiv.symm ⟨z,hz⟩
  have hp : p.1.val*idealGenerator p.2.val=z :=
    congrArg Subtype.val <| unitIdealEquiv.apply_symm_apply ⟨z,hz⟩
  have hI : p.2.val=⟮z⟯ := by
    rw [←hp,span_unit_generator]
  simpa only [rowUnit,dite_eq_right hz,←hI] using hp

def unitIdealPoint : ActualEisensteinCubic.Oˣ × EisIdeal := (rowUnit z,⟮z⟯)

end

lemma unitIdealPoint_inj (z w : ActualEisensteinCubic.O) (hz : z≠0) (hw : w≠0)
    (h : unitIdealPoint z=unitIdealPoint w) : z=w := by
  have hu : rowUnit z=rowUnit w := congrArg Prod.fst h
  have hI : ⟮z⟯=⟮w⟯ := congrArg Prod.snd h
  rw [←rowUnit_spec z hz,←rowUnit_spec w hw,hu,hI]

theorem sum_nonzero_element_le_units (T : Finset ActualEisensteinCubic.O) (hT : ∀z∈T,z≠0)
    (v : ActualEisensteinCubic.O→ℝ) (hv : ∀z,0≤v z) :
    (∑z∈T,v z) ≤ ∑u : ActualEisensteinCubic.Oˣ,∑I∈T.image (⟮·⟯),
      v (u.val*idealGenerator I) := by
  let f : ActualEisensteinCubic.Oˣ×EisIdeal→ℝ := fun p=>v <| p.1.val*idealGenerator p.2
  have hinj : Set.InjOn unitIdealPoint T := fun z hz w hw he => unitIdealPoint_inj z w (hT z hz) (hT w hw) he
  have he : (∑z∈T,v z)=∑p∈T.image unitIdealPoint,f p := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [f,unitIdealPoint]
    rw [rowUnit_spec z <| hT z hz]
  have hsub : T.image unitIdealPoint ⊆
      (Finset.univ : Finset ActualEisensteinCubic.Oˣ) ×ˢ T.image (⟮·⟯) := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩
  rw [he]
  exact le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _=>hv _) <| by rw [Finset.sum_product]

lemma image_span_nonzero_norm (T : Finset ActualEisensteinCubic.O) (K : ℝ)
    (hT : ∀z∈T,z≠0 ∧ 𝒩 ⟮z⟯≤K) :
    ∀I∈T.image (⟮·⟯),I≠0 ∧ 𝒩 I≤K := by
  intro I hI
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hI
  exact ⟨Ideal.span_singleton_eq_bot.not.mpr (hT z hz).1,hT z hz |>.2⟩

lemma unit_card : Fintype.card ActualEisensteinCubic.Oˣ=6 := by
  simpa using PrimaryIdealUnitReindex.card_units_eq_six

end OAI.CompletedUnitRows

namespace OAI
open Filter MeasureTheory
open scoped Topology Classical
open ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicEisenstein

section
variable (p : EuclideanSpatial) (j : Fin 3)

def euclideanAxisPath (t : ℝ) : EuclideanSpatial :=
  WithLp.toLp 2 <| Function.update p.ofLp j t

lemma euclideanAxisPath_affine (t : ℝ) :
    euclideanAxisPath p j t=p+(t-p j)•euclideanCoordinateVector j := by
  apply WithLp.equiv 2 (Fin 3→ℝ) |>.injective
  funext k
  by_cases hk : k=j
  · subst k
    simp [euclideanAxisPath,euclideanCoordinateVector]
  · simp [euclideanAxisPath,euclideanCoordinateVector,Function.update,hk]

lemma euclideanAxisPath_self :
    euclideanAxisPath p j (p j)=p := by
  rw [euclideanAxisPath_affine,sub_self,zero_smul,add_zero]

lemma euclideanAxisPath_hasDerivAt (t : ℝ) :
    HasDerivAt (euclideanAxisPath p j) (euclideanCoordinateVector j) t := by
  rw [funext <| euclideanAxisPath_affine p j]
  simpa only [sub_zero,one_smul,zero_add,Pi.add_apply,id_eq] using!
    hasDerivAt_const t p |>.add <| hasDerivAt_id t |>.sub_const (p j) |>.smul_const <| euclideanCoordinateVector j

end

section
variable (f : EuclideanSpatial→ℂ)

lemma euclideanAxisSlice_deriv (p : EuclideanSpatial)
    (j : Fin 3) (t : ℝ) (hf : DifferentiableAt ℝ f <| euclideanAxisPath p j t) :
    deriv (axisSlice (fun q => f <| WithLp.toLp 2 q) p.ofLp j) t=
      fderiv ℝ f (euclideanAxisPath p j t) (euclideanCoordinateVector j) :=
  hf.hasFDerivAt.comp_hasDerivAt t (euclideanAxisPath_hasDerivAt p j t) |>.deriv

lemma euclideanAxisSlice_derivatives
    (hf : ∀p,0<p 2→ContDiffAt ℝ ∞ f p) (p : EuclideanSpatial) (hp : 0<p 2) (j : Fin 3) :
    deriv (axisSlice (fun q => f <| WithLp.toLp 2 q) p.ofLp j) (p j)=
      fderiv ℝ f p (euclideanCoordinateVector j) ∧
    deriv (deriv <| axisSlice (fun q => f <| WithLp.toLp 2 q) p.ofLp j) (p j)=
      fderiv ℝ (fderiv ℝ f · <| euclideanCoordinateVector j) p (euclideanCoordinateVector j) := by
  constructor
  · simpa only [euclideanAxisPath_self] using euclideanAxisSlice_deriv f p j (p j)
      <| by simpa only [euclideanAxisPath_self] using hf p hp |>.differentiableAt <| by simp
  · have hc :=
      (by fun_prop : Continuous (fun q => q 2)).continuousAt.comp
        (euclideanAxisPath_hasDerivAt p j <| p j).continuousAt
    have hpos : 0<euclideanAxisPath p j (p j) 2 := by rw [euclideanAxisPath_self]; exact hp
    have he : deriv (axisSlice (fun q => f <| WithLp.toLp 2 q) p.ofLp j)=ᶠ[𝓝 (p j)]
        (fun t => fderiv ℝ f (euclideanAxisPath p j t) <| euclideanCoordinateVector j) := by
      filter_upwards [hc.eventually_const_lt hpos] with t ht
      exact euclideanAxisSlice_deriv f p j t <| hf _ ht |>.differentiableAt <| by simp
    rw [he.deriv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ f · <| euclideanCoordinateVector j) p :=
      hf p hp |>.fderiv_right (m := ∞) (by simp) |>.clm_apply contDiffAt_const |>.differentiableAt <| by simp
    have hd' : DifferentiableAt ℝ (fderiv ℝ f · <| euclideanCoordinateVector j)
        <| euclideanAxisPath p j <| p j := by rwa [euclideanAxisPath_self]
    simpa only [euclideanAxisPath_self,Function.comp_def] using! hd'.hasFDerivAt.comp_hasDerivAt (p j) (euclideanAxisPath_hasDerivAt p j <| p j) |>.deriv

def positiveEuclideanLaplacian (p : EuclideanSpatial) : ℂ :=
  -(p 2:ℂ)^2*(∑j : Fin 3,fderiv ℝ (fun q => fderiv ℝ f q <| euclideanCoordinateVector j) p
    (euclideanCoordinateVector j))+(p 2:ℂ)*fderiv ℝ f p (euclideanCoordinateVector 2)

lemma positiveEuclideanLaplacian_eq_axis
    (hf : ∀p,0<p 2→ContDiffAt ℝ ∞ f p) (p : EuclideanSpatial) (hp : 0<p 2) :
    positiveEuclideanLaplacian f p=-axisLaplacian (fun q => f <| WithLp.toLp 2 q) p.ofLp := by
  unfold positiveEuclideanLaplacian axisLaplacian
  simp only [euclideanAxisSlice_derivatives f hf p hp _ |>.1,euclideanAxisSlice_derivatives f hf p hp _ |>.2]
  ring

end

lemma positiveEuclideanLaplacian_congr (f g : EuclideanSpatial→ℂ) (p : EuclideanSpatial)
    (he : f=ᶠ[𝓝 p]g) : positiveEuclideanLaplacian f p=positiveEuclideanLaplacian g p := by
  have hd (j : Fin 3) : (fderiv ℝ f · <| euclideanCoordinateVector j)=ᶠ[𝓝 p]
      (fderiv ℝ g · <| euclideanCoordinateVector j) :=
    he.fderiv (𝕜 := ℝ) |>.mono (fun q hq => congrArg (· <| euclideanCoordinateVector j) hq)
  simp only [positiveEuclideanLaplacian,he.fderiv_eq,hd _ |>.fderiv_eq]

end CubicEisenstein
open scoped LineDeriv Manifold

namespace CubicEisenstein

lemma kernelTestPartitionTerm_tsupport_right {ι : Type*} {S : Set KernelQuotient}
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,SpatialCoordinates) KernelQuotient S)
    (f : kernelSmoothTests) (i : ι) :
    tsupport (kernelTestPartitionTerm ρ f i).1⊆tsupport f.1 :=
  tsupport_smul_subset_right _ _

lemma kernelSmoothTest_finite_chart_partition_subsupport (f : kernelSmoothTests) :
    ∃t : Finset KernelGoodCutoff,∃g : t→kernelSmoothTests,
      (∑i,g i)=f ∧ ∀i,tsupport (g i).1⊆kernelChartCoreImage i.1.1 ∧
        tsupport (g i).1⊆tsupport f.1 := by
  obtain ⟨t,ht⟩ := kernelCompact_finite_chart_cover (tsupport f.1) f.2.2
  have hc : tsupport f.1⊆⋃χ : t,kernelChartCoreImage χ.1.1 := by
    intro q hq
    obtain ⟨χ,hχ,hqχ⟩ := Set.mem_iUnion₂.mp <| ht hq
    exact Set.mem_iUnion.mpr ⟨⟨χ,hχ⟩,hqχ⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,SpatialCoordinates)
    (isClosed_tsupport f.1) (fun χ : t => kernelChartCoreImage χ.1.1)
    (fun χ => kernelChartCoreImage_open χ.1.1) hc
  refine ⟨t,kernelTestPartitionTerm ρ f,kernelTestPartition_sum f ρ,fun i => ?_⟩
  exact ⟨kernelTestPartitionTerm_tsupport ρ f i |>.trans <| hρ i,
    kernelTestPartitionTerm_tsupport_right ρ f i⟩

variable (χ : PositiveChartCutoff) (hinj : Set.InjOn kernelEuclideanProjection <| tsupport χ.func)
  (f g : kernelSmoothTests) (hg : tsupport g.1⊆kernelChartCoreImage χ) (A : KernelQuotient→ℂ)
  (hA : MemLp A 2 <| integralQuotientVolume globalKubotaKernel)
  (heq : ∀p,0<p 2→kernelEuclideanProjection p∈tsupport g.1→
    kernelCoordinateLaplacian f p=A (kernelEuclideanProjection p))
include hA heq

include hinj hg in
lemma kernelDirichletForm_supported_equation_chart :
    kernelDirichletForm f g=∫q,star (A q)*g.1 q∂integralQuotientVolume globalKubotaKernel := by
  let S := tsupport χ.func
  have hS := χ.compact.measurableSet
  have hi :=
    hA.star.integrable_mul <| kernelSmoothTests_memLp g
  have himg : kernelChartCoreImage χ⊆kernelEuclideanProjection '' S :=
    Set.image_mono <| kernelChartCore_subset χ
  rw [kernelDirichletForm_eq_chart_laplacian χ hinj f g hg]
  calc
    _ = ∫p in S,star (upperPositiveLaplacian (kernelCoreLift χ f) p)*kernelCoreLift χ g p/(p 2:ℂ)^3 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport
        fun h => hp <| kernelCoreLift_tsupport_outer χ g h,mul_zero,zero_div]
    _ = ∫p in S,star (A <| kernelEuclideanProjection p)*g.1 (kernelEuclideanProjection p)
        ∂hyperbolicEuclideanVolume :=
      Eq.trans (by
      apply setIntegral_congr_fun hS
      intro p hp
      dsimp only
      rw [kernelCoreLift_eq_on_outer χ hinj g hg hp]
      by_cases hc : p∈kernelChartCore χ
      · by_cases hgp : kernelEuclideanProjection p∈tsupport g.1
        · rw [kernelCoreLift_laplacian χ f p hc,heq p (χ.positive hp) hgp]
          rfl
        · have hz := image_eq_zero_of_notMem_tsupport hgp
          change star _*g.1 (kernelEuclideanProjection p)/_=star _*g.1 (kernelEuclideanProjection p)/_
          simp [*]
      · have hz := image_eq_zero_of_notMem_tsupport
          fun h => hc <| kernelCoreLift_tsupport χ hinj g hg h
        rw [kernelCoreLift_eq_on_outer χ hinj g hg hp] at hz
        change g.1 (kernelEuclideanProjection p)=0 at hz
        change star _*g.1 (kernelEuclideanProjection p)/_=star _*g.1 (kernelEuclideanProjection p)/_
        simp [*]) (hyperbolicEuclidean_setIntegral_complex S hS χ.positive _).symm
    _ = ∫q in kernelEuclideanProjection '' S,star (A q)*g.1 q∂integralQuotientVolume globalKubotaKernel :=
      kernelEuclideanProjection_integral_complex S hS χ.positive hinj _ hi.aestronglyMeasurable
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro q hq
      have hz := image_eq_zero_of_notMem_tsupport fun h => hq <| himg <| hg h
      rw [hz,mul_zero]

theorem kernelDirichletForm_supported_equation :
    kernelDirichletForm f g=∫q,star (A q)*g.1 q∂integralQuotientVolume globalKubotaKernel := by
  obtain ⟨t,G,hG,hGsupp⟩ := kernelSmoothTest_finite_chart_partition_subsupport g
  calc
    _ = ∑i : t,kernelDirichletForm f (G i) := by
      rw [←hG,kernelDirichletForm_sum_right]
    _ = ∑i : t,∫q,star (A q)*(G i).1 q∂integralQuotientVolume globalKubotaKernel := by
      apply Finset.sum_congr rfl
      intro i hi
      exact kernelDirichletForm_supported_equation_chart i.1.1 i.1.2 f (G i) (hGsupp i).1 A hA fun p hp hgp => heq p hp <| hGsupp i |>.2 hgp
    _ = ∫q,∑i : t,star (A q)*(G i).1 q∂integralQuotientVolume globalKubotaKernel := by
      symm
      exact integral_finsetSum _ fun i hi => hA.star.integrable_mul <| kernelSmoothTests_memLp <| G i
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        have hq := congrArg (·.1 q) hG
        simp only [Submodule.coe_sum,Finset.sum_apply] at hq
        dsimp only
        rw [←Finset.mul_sum,hq])

end CubicEisenstein

end OAI
