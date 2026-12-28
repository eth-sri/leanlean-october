module

public import OAI.NumberTheory.DirichletL.MeanSquare.UnitRows
public import OAI.NumberTheory.DirichletL.Eisenstein.CuspHeight

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Real Finset ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal Set

open scoped Classical ContDiff

namespace CubicEisenstein

lemma axisLaplacian_const_add (c) (f) (p) :
    axisLaplacian (fun q => c+f q) p=axisLaplacian f p := by
  unfold axisLaplacian axisSlice
  simp

lemma fullCuspProfileField_summable (F : ℝ→ℝ) (hF : ∀v≤1,F v=0)
    (p : SpatialCoordinates) (hp : 0<p 2) :
    Summable (fun x => F (rowHeight (fullCuspRow x) p)) := by
  simpa only [fullCuspRow_height _ p hp] using
    summable_of_hasFiniteSupport (by
          have hs : Set.Subsingleton {x : FullCuspClasses | 1<fullCuspHeight x (upperPoint (spatialHorizontal p) (p 2) hp)} :=
            fun x hx y hy => fullCuspHeight_high_unique (upperPoint (spatialHorizontal p) (p 2) hp) x y hx hy
          apply hs.finite.subset
          intro x hx
          by_contra hn
          exact hx (hF _ (le_of_not_gt hn)))

variable (a b : ℝ)

section
variable (p : SpatialCoordinates)

def cuspBarrierField  :=
  1+fullCuspProfileField (cuspBarrierProfile a b) p

def cuspBarrierDefectField  :=
  -1+fullCuspProfileField (cuspBarrierDefectProfile a b) p

end

def kernelBarrierPotential (q)  :=
  1+kernelQuotientBarrierDefect a b q/kernelQuotientBarrier a b q

lemma kernelBarrierPotential_lower (ha : 1<a) (hab : a<b) :
    ∃K,IsCompact K ∧ ∃C,0≤C ∧
      ∀q,1-C*(K.indicator (fun _ => 1)) q≤kernelBarrierPotential a b q := by
  let D := kernelQuotientBarrierDefect a b
  let K := tsupport D
  obtain ⟨C,hC⟩ := (kernelQuotientBarrierDefect_hasCompactSupport a b ha hab).exists_bound_of_continuous
    (kernelQuotientBarrierDefect_continuous a b ha hab)
  refine ⟨K,kernelQuotientBarrierDefect_hasCompactSupport a b ha hab,max C 0,le_max_right _ _,fun q => ?_⟩
  have hphi := kernelQuotientBarrier_one_le a b ha.le hab q
  by_cases hq : q∈K
  · rw [Set.indicator_of_mem hq,mul_one,kernelBarrierPotential]
    have hdiv : -max C 0≤D q/kernelQuotientBarrier a b q := by
      apply (le_div_iff₀ (by linarith)).mpr
      exact (show -max C 0*kernelQuotientBarrier a b q≤-max C 0 by nlinarith [mul_nonneg (le_max_right C 0) (sub_nonneg.mpr hphi)]).trans (by
          have hn : -‖D q‖≤D q := neg_abs_le (D q)
          grind)
    linarith
  · rw [Set.indicator_of_notMem hq,mul_zero,sub_zero,kernelBarrierPotential]
    change 1≤1+D q/kernelQuotientBarrier a b q
    rw [image_eq_zero_of_notMem_tsupport hq,zero_div,add_zero]

lemma cuspBarrier_euclidean_eq (p) (hp : 0<p 2) :
    cuspBarrier a b (euclideanToHyperbolic p)=cuspBarrierField a b p.ofLp := by
  rw [show cuspBarrierField a b p.ofLp=cuspBarrier a b (upperPoint (spatialHorizontal p.ofLp) (p.ofLp 2) hp) by rw [cuspBarrierField,cuspBarrier,fullCuspProfileField_eq _ p.ofLp hp],euclideanToHyperbolic_positive p hp]
  congr 1
  simp only [spatialHorizontal,mul_comm]

variable (ha : 1<a) (hab : a<b)
include ha hab

lemma kernelBarrierPotential_continuous :
    Continuous (kernelBarrierPotential a b) := by
  apply continuous_const.add
  exact (kernelQuotientBarrierDefect_continuous a b ha hab).div
    (kernelQuotientBarrier_continuous a b ha.le hab) (fun q => by
      linarith [kernelQuotientBarrier_one_le a b ha.le hab q])

lemma kernelBarrierPotential_equation
    (p) (hp : 0<p 2) :
    positiveEuclideanLaplacian
      (fun q => (kernelQuotientBarrier a b (kernelEuclideanProjection q))) p=
        (kernelBarrierPotential a b (kernelEuclideanProjection p)*
          kernelQuotientBarrier a b (kernelEuclideanProjection p):ℝ) := by
  rw [show positiveEuclideanLaplacian (fun q => (kernelQuotientBarrier a b (kernelEuclideanProjection q):ℂ)) p= ((kernelQuotientBarrier a b (kernelEuclideanProjection p)+ kernelQuotientBarrierDefect a b (kernelEuclideanProjection p):ℝ):ℂ) by
      rw [positiveEuclideanLaplacian_eq_axis _ (show ∀q,0<q 2→ContDiffAt ℝ ∞ (fun q => (kernelQuotientBarrier a b (kernelEuclideanProjection q):ℂ)) q from fun q hq => Complex.ofRealCLM.contDiff.contDiffAt.comp q
            (cuspBarrier_euclidean_contDiffAt a b ha.le hab q hq)) p hp, axisLaplacian_congr_positive _ _ (by
          intro q hq
          exact congrArg Complex.ofReal (cuspBarrier_euclidean_eq a b (WithLp.toLp 2 q) hq)) p.ofLp hp]
      have hh := show -axisLaplacian (fun q => (cuspBarrierField a b q:ℂ)) p.ofLp-(cuspBarrierField a b p.ofLp:ℂ)= (cuspBarrierDefectField a b p.ofLp:ℂ) by
          have hF : ∀v≤1,cuspBarrierProfile a b v=0 :=
            fun v hv => cuspBarrierProfile_zero a b hab v (hv.trans ha.le)
          simp only [cuspBarrierField,Complex.ofReal_add,Complex.ofReal_one,axisLaplacian_const_add]
          rw [fullCuspProfileField_laplacian _ (cuspBarrierProfile_smooth a b) hF
                (fun v hv => by
                    have hh := cuspBarrierDefectProfile_zero a b v hab (hv.trans_lt ha)
                    rwa [cuspBarrierDefectProfile,cuspBarrierProfile_zero a b hab v (hv.trans ha.le),sub_zero] at hh) p.ofLp hp,show positiveHeightLaplacian (cuspBarrierProfile a b)= fun v => cuspBarrierDefectProfile a b v+cuspBarrierProfile a b v by
              funext v
              rw [cuspBarrierDefectProfile,sub_add_cancel], show fullCuspProfileField (fun v => (OAI.CubicEisenstein.cuspBarrierDefectProfile a b) v+(OAI.CubicEisenstein.cuspBarrierProfile a b) v) p.ofLp=fullCuspProfileField (OAI.CubicEisenstein.cuspBarrierDefectProfile a b) p.ofLp+fullCuspProfileField (OAI.CubicEisenstein.cuspBarrierProfile a b) p.ofLp from (fullCuspProfileField_summable (OAI.CubicEisenstein.cuspBarrierDefectProfile a b) (fun v hv => cuspBarrierDefectProfile_zero a b v hab (hv.trans_lt ha)) p.ofLp hp).tsum_add
                  (fullCuspProfileField_summable (OAI.CubicEisenstein.cuspBarrierProfile a b) hF p.ofLp hp)]
          simp only [cuspBarrierDefectField,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one]
          ring
      change -axisLaplacian _ p.ofLp=(cuspBarrier a b (euclideanToHyperbolic p)+
        cuspBarrierDefect a b (euclideanToHyperbolic p):ℝ)
      rw [cuspBarrier_euclidean_eq a b p hp, show cuspBarrierDefect a b (euclideanToHyperbolic p)=cuspBarrierDefectField a b p.ofLp by
          rw [show cuspBarrierDefectField a b p.ofLp=cuspBarrierDefect a b (upperPoint (spatialHorizontal p.ofLp) (p.ofLp 2) hp) by rw [cuspBarrierDefectField,cuspBarrierDefect,fullCuspProfileField_eq _ p.ofLp hp],euclideanToHyperbolic_positive p hp]
          congr 1
          simp only [spatialHorizontal,mul_comm],Complex.ofReal_add]
      grind]
  apply congrArg Complex.ofReal
  rw [kernelBarrierPotential,add_mul,one_mul,div_mul_cancel₀ _ (by
      linarith [kernelQuotientBarrier_one_le a b ha.le hab (kernelEuclideanProjection p)])]
