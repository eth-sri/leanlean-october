module

public import OAI.NumberTheory.DirichletL.MeanSquare.UniformPolynomialHeight

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Finset Complex ShortDraftLatticeCount Set

open scoped Topology Classical ContDiff

namespace CubicEisenstein

section
variable (p : EuclideanSpatial) (j : Fin 3)

section
variable (t : ℝ)

def euclideanAxisPath : EuclideanSpatial :=
  WithLp.toLp 2 (Function.update p.ofLp j t)

lemma euclideanAxisPath_affine :
    euclideanAxisPath p j t=p+(t-p j)•euclideanCoordinateVector j := by
  apply (WithLp.equiv 2 (Fin 3→ℝ)).injective
  funext k
  by_cases hk : k=j
  · subst k
    simp [euclideanAxisPath,euclideanCoordinateVector]
  · simp [euclideanAxisPath,euclideanCoordinateVector,Function.update,hk]

end

lemma euclideanAxisPath_self :
    euclideanAxisPath p j (p j)=p := by
  rw [euclideanAxisPath_affine,sub_self,zero_smul,add_zero]

end

lemma euclideanAxisPath_hasDerivAt (p) (j) (t) :
    HasDerivAt (euclideanAxisPath p j) (euclideanCoordinateVector j) t := by
  rw [funext (euclideanAxisPath_affine p j)]
  simpa only [sub_zero,one_smul,zero_add,Pi.add_apply,id_eq] using!
    (hasDerivAt_const t p).add (((hasDerivAt_id t).sub_const (p j)).smul_const (euclideanCoordinateVector j))

variable (f : EuclideanSpatial→ℂ)

lemma euclideanAxisSlice_deriv (p)
    (j) (t) (hf : DifferentiableAt ℝ f (euclideanAxisPath p j t)) :
    deriv (axisSlice (fun q => f (WithLp.toLp 2 q)) p.ofLp j) t=
      fderiv ℝ f (euclideanAxisPath p j t) (euclideanCoordinateVector j) :=
  (hf.hasFDerivAt.comp_hasDerivAt t (euclideanAxisPath_hasDerivAt p j t)).deriv

lemma euclideanAxisSlice_derivatives
    (hf : ∀p,0<p 2→ContDiffAt ℝ ∞ f p) (p) (hp : 0<p 2) (j) :
    deriv (axisSlice (fun q => f (WithLp.toLp 2 q)) p.ofLp j) (p j)=
      fderiv ℝ f p (euclideanCoordinateVector j) ∧
    deriv (deriv (axisSlice (fun q => f (WithLp.toLp 2 q)) p.ofLp j)) (p j)=
      fderiv ℝ (fun q => fderiv ℝ f q (euclideanCoordinateVector j)) p (euclideanCoordinateVector j) := by
  constructor
  · simpa only [euclideanAxisPath_self] using euclideanAxisSlice_deriv f p j (p j)
      (by simpa only [euclideanAxisPath_self] using (hf p hp).differentiableAt (by simp))
  · rw [(show deriv (axisSlice (fun q => f _) p.ofLp j)=ᶠ[𝓝 (p j)] fun t => fderiv ℝ f (euclideanAxisPath p j t) (euclideanCoordinateVector j) by
        filter_upwards [(show ContinuousAt (fun t => euclideanAxisPath p j t 2) (p j) by fun_prop).eventually_const_lt (show 0<euclideanAxisPath p j (p j) 2 by rwa [euclideanAxisPath_self])] with t ht
        exact euclideanAxisSlice_deriv f p j t ((hf _ ht).differentiableAt (by simp))).deriv_eq]
    have hd : DifferentiableAt ℝ (fun q => fderiv ℝ f q (euclideanCoordinateVector j)) p :=
      (((hf p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    simpa only [euclideanAxisPath_self,Function.comp_def] using! ((show DifferentiableAt ℝ (fun q => fderiv ℝ f q (euclideanCoordinateVector j)) (euclideanAxisPath p j (p j)) by rwa [euclideanAxisPath_self]).hasFDerivAt.comp_hasDerivAt (p j) (euclideanAxisPath_hasDerivAt p j _)).deriv

def positiveEuclideanLaplacian (p)  :=
  - p 2 ^2* ∑j : Fin 3,fderiv ℝ (fun q => fderiv ℝ f q (euclideanCoordinateVector j)) p
    (euclideanCoordinateVector j) + p 2 *fderiv ℝ f p (euclideanCoordinateVector 2)

lemma positiveEuclideanLaplacian_eq_axis
    (hf : ∀p,0<p 2→ContDiffAt ℝ ∞ f p) (p) (hp : 0<p 2) :
    positiveEuclideanLaplacian f p=-axisLaplacian (fun q => f (WithLp.toLp 2 q)) p.ofLp := by
  unfold positiveEuclideanLaplacian axisLaplacian
  simp only [(euclideanAxisSlice_derivatives f hf p hp _).1,(euclideanAxisSlice_derivatives f hf p hp _).2]
  ring

lemma positiveEuclideanLaplacian_congr (g) (p)
    (he : f=ᶠ[𝓝 p]g) : positiveEuclideanLaplacian f p=positiveEuclideanLaplacian g p := by
  have hd (j : Fin 3) : (fun q => fderiv ℝ f q (euclideanCoordinateVector j))=ᶠ[𝓝 p]
      fun q => fderiv ℝ g q (euclideanCoordinateVector j) :=
    (he.fderiv (𝕜 := ℝ)).mono (fun q hq => congrArg (fun d => d (euclideanCoordinateVector j)) hq)
  simp only [positiveEuclideanLaplacian,he.fderiv_eq,(hd _).fderiv_eq]

end CubicEisenstein

open scoped Manifold

namespace CubicEisenstein

lemma kernelSmoothTest_finite_chart_partition_subsupport (f) :
    ∃t : Finset KernelGoodCutoff,∃g : t→kernelSmoothTests,
      ∑i,g i =f ∧ ∀i,tsupport (g i).1⊆kernelChartCoreImage i.1.1 ∧
        tsupport (g i).1⊆tsupport f.1 := by
  obtain ⟨t,ht⟩ := kernelCompact_finite_chart_cover (tsupport f.1) f.2.2
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,SpatialCoordinates)
    (isClosed_tsupport f.1) (fun χ : t => kernelChartCoreImage χ.1.1)
    (fun χ => kernelChartCoreImage_open χ.1.1) (show tsupport f.1⊆⋃χ : t,kernelChartCoreImage χ.1.1 by
        intro q hq
        obtain ⟨χ,hχ,hqχ⟩ := Set.mem_iUnion₂.mp (ht hq)
        exact Set.mem_iUnion.mpr ⟨⟨χ,hχ⟩,hqχ⟩)
  refine ⟨t,kernelTestPartitionTerm ρ f,by
      apply Subtype.ext
      funext q
      simp only [Submodule.coe_sum,Finset.sum_apply,kernelTestPartitionTerm]
      rw [←Finset.sum_smul]
      by_cases hq : q∈tsupport f.1
      · have hs := ρ.sum_eq_one hq
        rw [finsum_eq_sum_of_fintype] at hs
        rw [hs,one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hq,smul_zero],fun i => ?_⟩
  exact ⟨(tsupport_smul_subset_left _ _).trans (hρ i),
    tsupport_smul_subset_right _ _⟩

theorem kernelDirichletForm_supported_equation (f g)
    (A : KernelQuotient→ℂ) (hA : MemLp A 2 (integralQuotientVolume globalKubotaKernel))
    (heq : ∀p,0<p 2→kernelEuclideanProjection p∈tsupport g.1→
      kernelCoordinateLaplacian f p=A (kernelEuclideanProjection p))
    :
    kernelDirichletForm f g=∫q,star (A q)*g.1 q∂integralQuotientVolume globalKubotaKernel := by
  obtain ⟨t,G,hG,hGsupp⟩ := kernelSmoothTest_finite_chart_partition_subsupport g
  calc
    _ = _ := by
      rw [←hG,kernelDirichletForm_sum_right]
    _ = ∑i : t,∫q,star (A q)*(G i).1 q∂integralQuotientVolume globalKubotaKernel := by
      apply Finset.sum_congr rfl
      intro i hi
      have hinj := i.1.2
      have hg := (hGsupp i).1
      have heq := (fun p hp hgp => heq p hp ((hGsupp i).2 hgp))
      let S := tsupport i.1.1.func
      have hS : MeasurableSet S := i.1.1.compact.measurableSet
      have hi : Integrable (fun q => star (A q)*(G i).1 q) (integralQuotientVolume globalKubotaKernel) :=
        hA.star.integrable_mul (kernelSmoothTests_memLp (G i))
      have himg : kernelChartCoreImage i.1.1⊆kernelEuclideanProjection '' S :=
        Set.image_mono (kernelChartCore_subset i.1.1)
      rw [kernelDirichletForm_eq_chart_laplacian i.1.1 hinj f (G i) hg]
      calc
        _ = _ := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro p hp
          have hz : kernelCoreLift i.1.1 (G i) p=0 := image_eq_zero_of_notMem_tsupport
            (fun h => hp (kernelCoreLift_tsupport_outer i.1.1 (G i) h))
          grind
        _ = _ := by
          apply setIntegral_congr_fun hS
          intro p hp
          dsimp only
          rw [kernelCoreLift_eq_on_outer i.1.1 hinj (G i) hg hp]
          by_cases hc : p∈kernelChartCore i.1.1
          · by_cases hgp : kernelEuclideanProjection p∈tsupport (G i).1
            · rw [kernelCoreLift_laplacian i.1.1 f p hc,heq p (i.1.1.positive hp) hgp]
              rfl
            · have hz : (G i).1 (kernelEuclideanProjection p)=0 := image_eq_zero_of_notMem_tsupport hgp
              change star _*(G i).1 (kernelEuclideanProjection p)/_=star _*(G i).1 (kernelEuclideanProjection p)/_
              grind
          · have hz : kernelCoreLift i.1.1 (G i) p=0 := image_eq_zero_of_notMem_tsupport
              (fun h => hc (kernelCoreLift_tsupport i.1.1 hinj (G i) hg h))
            rw [kernelCoreLift_eq_on_outer i.1.1 hinj (G i) hg hp] at hz
            change (G i).1 (kernelEuclideanProjection p)=0 at hz
            change star _*(G i).1 (kernelEuclideanProjection p)/_=star _*(G i).1 (kernelEuclideanProjection p)/_
            grind
        _ = _ :=
          (hyperbolicEuclidean_setIntegral_complex S hS i.1.1.positive _).symm
        _ = _ :=
          kernelEuclideanProjection_integral_complex S hS i.1.1.positive hinj _ hi.aestronglyMeasurable
        _ = _ := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro q hq
          have hz : (G i).1 q=0 := image_eq_zero_of_notMem_tsupport (fun h => hq (himg (hg h)))
          grind
    _ = _ := by
      symm
      exact integral_finsetSum _ (fun i hi => hA.star.integrable_mul (kernelSmoothTests_memLp (G i)))
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun q => by
        have hq := congrArg (fun k => k.1 q) hG
        simp only [Submodule.coe_sum,Finset.sum_apply] at hq
        dsimp only
        rw [←Finset.mul_sum,hq])
