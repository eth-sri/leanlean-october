module

public import OAI.NumberTheory.DirichletL.RowCompletion.ThetaNonvanishing

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal RingOfIntegers Set

open scoped Topology Classical ContDiff Manifold

section

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] («μ» : Measure α)

omit [CompleteSpace E] in
lemma l2_norm_sq_integral (f : Lp E 2 «μ») : ‖f‖^2=∫a,‖f a‖^2∂«μ» := by
  calc
    _=_ := (real_inner_self_eq_norm_sq f).symm
    _ = _ := L2.inner_def _ _
    _ = _ := by simp

omit [CompleteSpace E] in
lemma l2_toLp_sub_norm_sq (f g : α→E) (hf : MemLp f 2 «μ») (hg : MemLp g 2 «μ») :
    ‖hf.toLp f-hg.toLp g‖^2=∫a,‖f a-g a‖^2∂«μ» := by
  rw [l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp] with a ha hf hg
  rw [ha]
  simp only [Pi.sub_apply,hf,hg]

omit [CompleteSpace E] in
theorem l2_tendsto_of_bounded_eventuallyEq [IsFiniteMeasure «μ»]
    (f : ℕ→α→E) (g) (hf : ∀n,MemLp (f n) 2 «μ») (hg : MemLp g 2 «μ»)
    (B C) (hB : 0≤B) (hC : 0≤C)
    (hfB : ∀n a,‖f n a‖≤B) (hgC : ∀a,‖g a‖≤C)
    (hlim : ∀a,∀ᶠn : ℕ in atTop,f n a=g a) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp (show Tendsto (fun n => ‖(hf n).toLp (f n)-hg.toLp g‖^2) atTop (𝓝 0) by simpa only [l2_toLp_sub_norm_sq] using (by
      have h := tendsto_integral_of_dominated_convergence («μ» := «μ»)
        (F := fun n a => ‖f n a-g a‖^2) (f := fun _ => 0) (fun _ => (B+C)^2)
        (fun n => ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2)
        (integrable_const _) ?_ ?_
      · simpa  using h
      · intro n
        exact Eventually.of_forall (fun a => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hB hC)).mpr
          exact (norm_sub_le _ _).trans (add_le_add (hfB n a) (hgC a)))
      · exact Eventually.of_forall (fun a => by
          apply tendsto_const_nhds.congr'
          filter_upwards [hlim a] with n hn
          simp only [hn,sub_self,norm_zero,zero_pow (by decide : 2≠0)])))
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hsqrt

end

instance kernelFundamentalVolume_finite : IsFiniteMeasure KernelFundamentalVolume := by
  refine ⟨?_⟩
  change (hyperbolicVolume.restrict (hyperbolicFundamentalSet globalKubotaKernel)) Set.univ<⊤
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  let : globalKubotaKernel.FiniteIndex := globalKubotaKernel_finiteIndex
  exact hyperbolicFundamentalSet_volume_lt_top globalKubotaKernel globalKubotaKernel_le_levelThree

section
variable (f : KernelQuotient→ℂ)

def kernelFunctionField (p)  :=
  f (kernelEuclideanProjection p)

lemma kernelFunctionField_smooth
    (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f)
    (p) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (kernelFunctionField f) p :=
  (((hf.comp kernelProjection_contMDiff) (euclideanToHyperbolic p)).comp p
    (euclideanToHyperbolic_contMDiffAt p hp)).contDiffAt

def kernelFunctionGradient (w : HyperbolicSpace) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun j => hyperbolicHeight w *
    fderiv ℝ (kernelFunctionField f) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j))

end

lemma norm_three_vector_bound (v : EuclideanSpace ℂ (Fin 3)) (B) (hB : 0≤B)
    (hv : ∀j,‖v j‖≤B) : ‖v‖≤3*B := by
  have hsq : ‖v‖^2≤3*B^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ _ := Finset.sum_le_sum (fun j hj =>
        (sq_le_sq₀ (norm_nonneg _) hB).mpr (hv j))
      _ = _ := by simp
  nlinarith

lemma kernelFunctionGradient_bound (f) (B) (hB : 0≤B)
    (hgrad : ∀p,0<p 2→∀j,
      ‖ p 2 *fderiv ℝ (kernelFunctionField f) p (euclideanCoordinateVector j)‖≤B)
    (w) : ‖kernelFunctionGradient f w‖≤3*B := by
  apply norm_three_vector_bound _ B hB
  exact hgrad (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w)

section
variable (n : ℕ) (f : KernelQuotient→ℂ) (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f)

def kernelFunctionCutoff : kernelSmoothTests := by
  refine ⟨fun q => (kernelExhaustionCutoff n q:ℂ)*f q,?_,?_⟩
  · have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1*z.2) := contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp
      ((Complex.ofRealCLM.contDiff.contMDiff.comp (kernelExhaustionCutoff_smooth n)).prodMk_space hf)
  · apply HasCompactSupport.of_support_subset_isCompact (show HasCompactSupport (kernelExhaustionCutoff n) by
      apply HasCompactSupport.of_support_subset_isCompact
        (kernelBarrier_sublevel_isCompact _)
      intro q hq
      by_contra h
      exact hq (show kernelExhaustionProfile n (OAI.CubicEisenstein.kernelQuotientBarrier 2 3 q)=0 by
          rw [kernelExhaustionProfile,cuspTransition_one 1 2 _ (by norm_num)
            ((le_div_iff₀ (by positivity)).mpr (le_of_not_ge h)),sub_self]))
    intro q hq
    by_contra hn
    have hz : kernelExhaustionCutoff n q=0 := image_eq_zero_of_notMem_tsupport hn
    exact hq (by simp [hz])

lemma kernelFunctionCutoff_apply (q) :
    (kernelFunctionCutoff n f hf).1 q= kernelExhaustionCutoff n q *f q := rfl

lemma kernelFunctionCutoff_field :
    kernelTestField (kernelFunctionCutoff n f hf)=
      fun p => kernelExhaustionCutoff n (kernelEuclideanProjection p) *kernelFunctionField f p := rfl

end

theorem kernelFunctionCutoff_gradient_tendsto (f)
    (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f)
    (hgL : MemLp (kernelFunctionGradient f) 2 KernelFundamentalVolume)
    (B G) (hB : 0≤B) (hG : 0≤G) (hfB : ∀q,‖f q‖≤B)
    (hgrad : ∀p,0<p 2→∀j,
      ‖ p 2 *fderiv ℝ (kernelFunctionField f) p (euclideanCoordinateVector j)‖≤G) :
    Tendsto (fun n => kernelGradientToL2 (kernelFunctionCutoff n f hf)) atTop
      (𝓝 (hgL.toLp (kernelFunctionGradient f))) := by
  obtain ⟨D,hD,hbound⟩ := show ∃D : ℝ,0≤D ∧ ∀n : ℕ,∀w : HyperbolicSpace,‖kernelGradientAt w (kernelFunctionCutoff n f hf)‖≤D by
      obtain ⟨D,hD,hcut⟩ := show ∃C : ℝ,0≤C ∧ ∀n : ℕ,∀p : EuclideanSpatial,0<p 2→∀j : Fin 3, ‖(p 2:ℂ)*fderiv ℝ (fun q => (kernelExhaustionCutoff n (kernelEuclideanProjection q):ℂ)) p (euclideanCoordinateVector j)‖≤C by
          obtain ⟨D,hD,hgrad⟩ := show ∃D : ℝ,0≤D ∧ ∀p : EuclideanSpatial,0<p 2→∀j : Fin 3, |p 2*fderiv ℝ (fun q => kernelQuotientBarrier 2 3 (kernelEuclideanProjection q)) p (euclideanCoordinateVector j)|≤D*kernelQuotientBarrier 2 3 (kernelEuclideanProjection p) by
              obtain ⟨D,hD,hbound⟩ := show ∃D : ℝ,0≤D ∧ ∀p : EuclideanSpatial,0<p 2→∀j : Fin 3, ‖(p 2:ℂ)*fderiv ℝ (fun q => (kernelQuotientBarrier 2 3 (kernelEuclideanProjection q):ℂ)) p (euclideanCoordinateVector j)‖≤D*kernelQuotientBarrier 2 3 (kernelEuclideanProjection p) by
                  obtain ⟨D,hD,hbound⟩ := show ∃D : ℝ,0≤D ∧ ∀p : SpatialCoordinates,0<p 2→∀j : Fin 3, ‖(p 2:ℂ)*deriv (axisSlice (fun q => (cuspBarrierField 2 3 q:ℂ)) p j) (p j)‖≤ D*cuspBarrierField 2 3 p by
                      obtain ⟨D,hD,hbound⟩ := show ∃D : ℝ,0≤D ∧ ∀v : ℝ,1<v→ |v*deriv (cuspBarrierProfile 2 3) v|≤D*(1+cuspBarrierProfile 2 3 v) by
                          obtain ⟨C,hC⟩ := (isCompact_Icc.image ((contDiff_infty_iff_deriv.mp (cuspBarrierProfile_smooth 2 3)).2.continuous).abs).bddAbove
                          let D := max 1 (3*max C 0)
                          have hD : 0≤D := by positivity
                          refine ⟨D,hD,fun v hv => ?_⟩
                          by_cases hhigh : 3<v
                          · have he : cuspBarrierProfile 2 3 =ᶠ[𝓝 v] fun x => x-1 := by
                              filter_upwards [Ioi_mem_nhds hhigh] with x hx
                              rw [cuspBarrierProfile,cuspTransition_one 2 3 x (by norm_num) hx.le,one_mul]
                            have hder : deriv (cuspBarrierProfile 2 3) v=1 := by rw [he.deriv_eq]; simp
                            rw [hder,mul_one,abs_of_pos (by linarith),he.self_of_nhds]
                            linarith [mul_le_mul_of_nonneg_right (le_max_left 1 (3*max C 0)) (show 0≤v by linarith)]
                          · have hphi := cuspBarrierProfile_nonneg 2 3 (by norm_num) (by norm_num) v
                            exact ((show |v*deriv (cuspBarrierProfile 2 3) v|≤3*max C 0 by
                                rw [abs_mul,abs_of_pos (by linarith)]
                                exact mul_le_mul (not_lt.mp hhigh) ((hC (Set.mem_image_of_mem _ (show v∈Set.Icc (1:ℝ) 3 from ⟨hv.le,not_lt.mp hhigh⟩))).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)).trans (le_max_right _ _)).trans (by nlinarith)
                      refine ⟨D,hD,fun p hp j => ?_⟩
                      have ht : Tendsto (Function.update p j) (𝓝 (p j)) (𝓝 p) := by
                        simpa  using ((continuous_axis_update p j).continuousAt (x := p j)).tendsto
                      rcases show cuspBarrierField 2 3 =ᶠ[𝓝 p] (fun _ => 1) ∨ ∃x : FullCuspClasses,1<rowHeight (fullCuspRow x) p ∧ cuspBarrierField 2 3 =ᶠ[𝓝 p] fun q => 1+cuspBarrierProfile 2 3 (rowHeight (fullCuspRow x) q) by
                          by_cases hx : ∃x : FullCuspClasses,1<rowHeight (fullCuspRow x) p
                          · obtain ⟨x,hx⟩ := hx
                            refine Or.inr ⟨x,hx,?_⟩
                            have hc := (rowHeight_contDiffAt _ (fullCuspRow_ne_zero x) p hp).continuousAt
                            filter_upwards [hc.eventually_const_lt hx,(continuous_apply 2).continuousAt.eventually_const_lt hp] with q hq hpos
                            change 1+fullCuspProfileField (cuspBarrierProfile 2 3) q=_
                            rw [fullCuspProfileField_eq _ q hpos,fullCuspProfileSum_eq_single _
                              (fun v hv => cuspBarrierProfile_zero 2 3 (by norm_num) v (by linarith)) _ x
                                (by rwa [←fullCuspRow_height x q hpos]),←fullCuspRow_height x q hpos]
                          · left
                            obtain ⟨T,hT⟩ := fullCuspRows_locally_finite p hp
                            filter_upwards [hT, show ∀ᶠq in 𝓝 p,∀x∈T,rowHeight (fullCuspRow x) q<2 by
                                rw [eventually_all_finset]
                                intro x hxT
                                apply (rowHeight_contDiffAt _ (fullCuspRow_ne_zero x) p hp).continuousAt.eventually_lt_const
                                grind] with q hq hqT
                            change 1+fullCuspProfileField (cuspBarrierProfile 2 3) q=1
                            simp only [fullCuspProfileField,show ∀x : FullCuspClasses,cuspBarrierProfile 2 3 (rowHeight (fullCuspRow x) q)=0 by
                                intro x
                                apply cuspBarrierProfile_zero 2 3 (by norm_num)
                                grind,tsum_zero,add_zero] with hz | ⟨x,hx,he⟩
                      · have hzCast : (fun q => (cuspBarrierField 2 3 q:ℂ)) =ᶠ[𝓝 p] fun _ => (1:ℂ) :=
                          hz.mono (fun q hq => congrArg (fun v : ℝ => (v:ℂ)) hq)
                        have hzC := hzCast.comp_tendsto ht
                        change axisSlice (fun q => (cuspBarrierField 2 3 q)) p j =ᶠ[𝓝 (p j)] fun _ => 1 at hzC
                        rwa [hzC.deriv_eq,deriv_const,mul_zero,norm_zero,hz.self_of_nhds,mul_one]
                      · have heCast : (fun q => (cuspBarrierField 2 3 q:ℂ)) =ᶠ[𝓝 p]
                            fun q => ((1+cuspBarrierProfile 2 3 (rowHeight (fullCuspRow x) q):ℝ):ℂ) :=
                          he.mono (fun q hq => congrArg (fun v : ℝ => (v:ℂ)) hq)
                        have heC := heCast.comp_tendsto ht
                        change axisSlice (fun q => (cuspBarrierField 2 3 q)) p j =ᶠ[𝓝 (p j)]
                          fun t => (1+cuspBarrierProfile 2 3 (rowHeight (fullCuspRow x) (Function.update p j t)):ℝ) at heC
                        rw [heC.deriv_eq]
                        simp only [Complex.ofReal_add,Complex.ofReal_one]
                        rw [deriv_const_add]
                        have hpF := (rowProfile_axis_derivatives (fun v => (cuspBarrierProfile 2 3 v))
                          (fun v hv => Complex.ofRealCLM.contDiff.contDiffAt.comp v (cuspBarrierProfile_smooth 2 3).contDiffAt)
                          (fullCuspRow x) (fullCuspRow_ne_zero x) p hp j).1
                        change ‖ p 2 *deriv (axisSlice (fun q => (cuspBarrierProfile 2 3 (rowHeight (fullCuspRow x) q))) p j) (p j)‖≤_
                        rw [hpF.deriv,cast_profile_deriv _ ((cuspBarrierProfile_smooth 2 3).differentiable (by simp)), show (p 2:ℂ)*(deriv (cuspBarrierProfile 2 3) (rowHeight (fullCuspRow x) p) * rowHeight (fullCuspRow x) p * rowLogD (fullCuspRow x) p j)= (p 2*rowLogD (fullCuspRow x) p j:ℝ)* (rowHeight (fullCuspRow x) p*deriv (cuspBarrierProfile 2 3) (rowHeight (fullCuspRow x) p):ℝ) by
                            push_cast
                            ring,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
                        apply (mul_le_of_le_one_left (abs_nonneg _) (rowLogD_hyperbolic_bound _ (fullCuspRow_ne_zero x) p hp j)).trans
                        rw [he.self_of_nhds]
                        grind
                  refine ⟨D,hD,fun p hp j => ?_⟩
                  let f : EuclideanSpatial→ℂ := fun q => (kernelQuotientBarrier 2 3 (kernelEuclideanProjection q))
                  have hf : ∀q,0<q 2→ContDiffAt ℝ ∞ f q := fun q hq =>
                    Complex.ofRealCLM.contDiff.contDiffAt.comp q
                      (cuspBarrier_euclidean_contDiffAt 2 3 (by norm_num) (by norm_num) q hq)
                  change ‖(p 2:ℂ)*fderiv ℝ f p (euclideanCoordinateVector j)‖≤_
                  rw [←(euclideanAxisSlice_derivatives f hf p hp j).1,(axisSlice_eventuallyEq_of_positive _ _ (by
                          intro q hq
                          exact congrArg Complex.ofReal (cuspBarrier_euclidean_eq 2 3 (WithLp.toLp 2 q) hq)) p.ofLp hp j).deriv_eq]
                  change _≤D*cuspBarrier 2 3 (euclideanToHyperbolic p)
                  rw [cuspBarrier_euclidean_eq 2 3 p hp]
                  grind
              refine ⟨D,hD,fun p hp j => ?_⟩
              have hh := hbound p hp j
              change ‖ p 2 *fderiv ℝ (Complex.ofRealCLM ∘ fun q => cuspBarrier 2 3 (euclideanToHyperbolic q)) p
                  (euclideanCoordinateVector j)‖≤_ at hh
              rw [(Complex.ofRealCLM.hasFDerivAt.comp p ((cuspBarrier_euclidean_contDiffAt 2 3 (by norm_num) (by norm_num) p hp).differentiableAt (by simp)).hasFDerivAt).fderiv] at hh
              simpa only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,←Complex.ofReal_mul,
                Complex.norm_real,Real.norm_eq_abs] using! hh
          obtain ⟨B,hB,hprofile⟩ := show ∃C : ℝ,0≤C ∧ ∀n : ℕ,∀v : ℝ,|v*deriv (kernelExhaustionProfile n) v|≤C by
              obtain ⟨C,hC,hbound⟩ := cuspTransition_euler_bounded 1 2 (by norm_num)
              refine ⟨C,hC,fun n v => ?_⟩
              let c : ℝ := n+1
              have hd := (hasDerivAt_const v 1).sub
                (((cuspTransition_contDiff 1 2).differentiable (by simp) (v/c)).hasDerivAt.comp v
                  ((hasDerivAt_id v).div_const c))
              change HasDerivAt (kernelExhaustionProfile n) (0-deriv (cuspTransition 1 2) (v/c)*(1/c)) v at hd
              rw [hd.deriv]
              grind
          refine ⟨D*B,mul_nonneg hD hB,fun n p hp j => ?_⟩
          let phi : EuclideanSpatial→ℝ := fun q => kernelQuotientBarrier 2 3 (kernelEuclideanProjection q)
          have hphi : DifferentiableAt ℝ phi p :=
            (cuspBarrier_euclidean_contDiffAt 2 3 (by norm_num) (by norm_num) p hp).differentiableAt (by simp)
          have hP := ((kernelExhaustionProfile_smooth n).differentiable (by simp) (phi p)).hasDerivAt
          change ‖(p 2:ℂ)*fderiv ℝ ((fun v => (kernelExhaustionProfile n v:ℂ)) ∘ phi) p
            (euclideanCoordinateVector j)‖≤D*B
          rw [(hP.ofReal_comp.hasFDerivAt.comp p hphi.hasFDerivAt).fderiv]
          change ‖(p 2:ℂ)*(fderiv ℝ phi p (euclideanCoordinateVector j) •
            deriv (kernelExhaustionProfile n) (phi p))‖≤D*B
          rw [Complex.real_smul,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
          calc
            _
              = |p 2*fderiv ℝ phi p (euclideanCoordinateVector j)| *|deriv (kernelExhaustionProfile n) (phi p)| := by grind
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (hgrad p hp j) (abs_nonneg _)
            _ = D*|phi p*deriv (kernelExhaustionProfile n) (phi p)| := by
              rw [abs_mul,abs_of_nonneg (le_trans zero_le_one (kernelQuotientBarrier_one_le 2 3 (by norm_num) (by norm_num) _))]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hprofile n _) hD
      refine ⟨3*(G+B*D),by positivity,?_⟩
      intro n w
      apply norm_three_vector_bound _ (G+B*D) (by positivity)
      intro j
      change ‖ hyperbolicHeight w *fderiv ℝ (kernelTestField (kernelFunctionCutoff n f hf))
        (hyperbolicEuclideanCoordinates w) (EuclideanSpace.basisFun (Fin 3) ℝ j)‖≤_
      rw [←euclideanCoordinateVector_eq_basis]
      have hp := (hyperbolicHeight_pos w)
      let c : EuclideanSpatial→ℂ:=fun q => (kernelExhaustionCutoff n (kernelEuclideanProjection q):ℂ)
      rw [kernelFunctionCutoff_field,fderiv_fun_mul (show DifferentiableAt ℝ c (hyperbolicEuclideanCoordinates w) from (kernelFunctionField_smooth _
            (Complex.ofRealCLM.contDiff.contMDiff.comp (kernelExhaustionCutoff_smooth n)) (hyperbolicEuclideanCoordinates w) hp).differentiableAt (by simp)) ((kernelFunctionField_smooth f hf (hyperbolicEuclideanCoordinates w) hp).differentiableAt (by simp))]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      change ‖ (hyperbolicEuclideanCoordinates w) 2 *(c (hyperbolicEuclideanCoordinates w)*fderiv ℝ (kernelFunctionField f) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j)+
          kernelFunctionField f (hyperbolicEuclideanCoordinates w)*fderiv ℝ c (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j))‖≤_
      rw [show ((hyperbolicEuclideanCoordinates w) 2:ℂ)*(c (hyperbolicEuclideanCoordinates w)*fderiv ℝ (kernelFunctionField f) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j)+ kernelFunctionField f (hyperbolicEuclideanCoordinates w)*fderiv ℝ c (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j))= c (hyperbolicEuclideanCoordinates w)*(((hyperbolicEuclideanCoordinates w) 2:ℂ)*fderiv ℝ (kernelFunctionField f) (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j))+ kernelFunctionField f (hyperbolicEuclideanCoordinates w)*(((hyperbolicEuclideanCoordinates w) 2:ℂ)*fderiv ℝ c (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j)) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      have hc1 : ‖c (hyperbolicEuclideanCoordinates w)‖≤1 := by
        rw [Complex.norm_of_nonneg (kernelExhaustionCutoff_bounds n _).1]
        exact (kernelExhaustionCutoff_bounds n _).2
      simpa  using add_le_add ((mul_le_mul hc1 (hgrad (hyperbolicEuclideanCoordinates w) hp j) (norm_nonneg _) zero_le_one).trans_eq (one_mul G)) (show ‖kernelFunctionField f (hyperbolicEuclideanCoordinates w)‖*‖((hyperbolicEuclideanCoordinates w) 2:ℂ)*fderiv ℝ c (hyperbolicEuclideanCoordinates w) (euclideanCoordinateVector j)‖≤B*D from mul_le_mul (hfB _) (hcut n (hyperbolicEuclideanCoordinates w) hp j) (norm_nonneg _) hB)
  apply l2_tendsto_of_bounded_eventuallyEq KernelFundamentalVolume
    (fun n w => kernelGradientAt w (kernelFunctionCutoff n f hf)) (kernelFunctionGradient f)
    (fun n => kernelGradientAt_memLp (kernelFunctionCutoff n f hf)) hgL D (3*G) hD (by positivity)
    hbound (kernelFunctionGradient_bound f G hG hgrad)
  intro w
  filter_upwards [show ∀ᶠn : ℕ in atTop,kernelTestField (kernelFunctionCutoff n f hf)=ᶠ[𝓝 (hyperbolicEuclideanCoordinates w)]kernelFunctionField f by
      filter_upwards [kernelExhaustionCutoff_eventually_one_near (kernelEuclideanProjection (hyperbolicEuclideanCoordinates w))] with n hn
      filter_upwards [hn.comp_tendsto ((continuous_integralOrbitProjection globalKubotaKernel).continuousAt.comp
            (euclideanToHyperbolic_contMDiffAt (hyperbolicEuclideanCoordinates w) (hyperbolicHeight_pos w)).continuousAt)] with q hq
      change kernelExhaustionCutoff n (kernelEuclideanProjection q)=1 at hq
      change kernelExhaustionCutoff n (kernelEuclideanProjection q) *kernelFunctionField f q=kernelFunctionField f q
      rw [hq]
      simp] with n hn
  apply (WithLp.equiv 2 (Fin 3→ℂ)).injective
  funext j
  change hyperbolicHeight w *fderiv ℝ (kernelTestField (kernelFunctionCutoff n f hf)) _ _=
    hyperbolicHeight w *fderiv ℝ (kernelFunctionField f) _ _
  rw [hn.fderiv_eq,euclideanCoordinateVector_eq_basis]

def kernelEisensteinRemainderL2 (a b : ℝ) (ha : 1<a) (hab : a<b)
    (s : ℂ) (hs : 4<s.re) : KernelQuotientL2 :=
  (kernel_eisenstein_sub_seed_memLp a b ha.le hab s hs).toLp
    (kernelEisensteinRemainder a b s (by linarith))

section
variable (a b : ℝ) (ha : 1<a) (hab : a<b) (s : ℂ) (hs : 2<s.re)
include ha hab hs

lemma eisensteinRemainder_coordinate_equation (p) (hp : 0<p 2) :
    -axisLaplacian (eisensteinRemainderField a b s) p=
      smoothCuspSeedDefectField a b s p+s*(2-s)*eisensteinRemainderField a b s p := by
  have hD := show axisLaplacian (smoothCuspSeedField a b s) p-s*(s-2)*smoothCuspSeedField a b s p= smoothCuspSeedDefectField a b s p by
      rw [axisLaplacian_congr_positive _ _ (fun q hq => smoothCuspSeedField_eq a b s ha hab q hq) p hp,
        smoothCuspSeedField_eq a b s ha hab p hp, show smoothCuspSeedDefectField a b s p=heightPoincareField (cuspSeedDefectProfile a b s) p by
            rw [smoothCuspSeedDefectField,dite_eq_left hp, show smoothCuspSeedDefect a b s (upperPoint ((p 0:ℂ)+(p 1:ℂ)*Complex.I) (p 2) hp)= heightPoincareField (cuspSeedDefectProfile a b s) p from (heightPoincareField_eq_cuspCorrection _
                (fun v hv => cuspSeedDefectProfile_zero a b s v hab (Or.inl (lt_of_le_of_lt hv ha))) p hp).symm]]
      obtain ⟨U,hU,hpU,S,hrows⟩ := locally_finite_high_rows p hp
      let f : CuspCosets → SpatialCoordinates → ℂ :=
        fun r q => (cosetCharacter r)⁻¹*cuspSeedProfile a b s (rowHeight (embeddedRow r) q)
      have heq : heightPoincareField (cuspSeedProfile a b s) =ᶠ[𝓝 p] fun q => ∑r∈S,f r q := by
        filter_upwards [hU.mem_nhds hpU] with q hq
        apply tsum_eq_sum
        intro r hr
        rw [cuspSeedProfile_zero a b s _ hab (le_trans ((hrows q hq).2 r hr).le ha.le),mul_zero]
      rw [axisLaplacian_congr_eventuallyEq _ _ p heq,axisLaplacian_finset_sum S f (by
          intro r hr q hq j
          have h := rowProfile_axis_derivatives _ (show ∀v,0<v→ContDiffAt ℝ ∞ (fun v => (cosetCharacter r)⁻¹*cuspSeedProfile a b s v) v from fun v hv => contDiffAt_const.mul (cuspSeedProfile_contDiffAt a b s v hv)) (embeddedRow r) (embeddedRow_ne_zero r) q hq j
          exact ⟨h.1.differentiableAt,h.2.differentiableAt⟩) p hp,
        heq.eq_of_nhds,show heightPoincareField (cuspSeedDefectProfile a b s) p= ∑r∈S,(cosetCharacter r)⁻¹*cuspSeedDefectProfile a b s (rowHeight (embeddedRow r) p) by
            apply tsum_eq_sum
            intro r hr
            rw [cuspSeedDefectProfile_zero a b s _ hab (Or.inl (((hrows p hpU).2 r hr).trans ha)),mul_zero],Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hu := (embeddedRow_ne_zero r)
      rw [axisLaplacian_const_mul,rowProfile_laplacian _ (cuspSeedProfile_contDiffAt a b s) (OAI.CubicEisenstein.embeddedRow r) hu p hp]
      have h := cuspSeedProfile_laplace_defect a b s (rowHeight (OAI.CubicEisenstein.embeddedRow r) p) (rowHeight_pos (OAI.CubicEisenstein.embeddedRow r) hu p hp).ne'
      grind
  unfold eisensteinRemainderField
  rw [show axisLaplacian (fun q => (OAI.CubicEisenstein.smoothEisenstein s) q-(OAI.CubicEisenstein.smoothCuspSeedField a b s) q) p=axisLaplacian (OAI.CubicEisenstein.smoothEisenstein s) p-axisLaplacian (OAI.CubicEisenstein.smoothCuspSeedField a b s) p by
      have hf := (smoothEisenstein_contDiffAt s hs)
      let F : Fin 2→SpatialCoordinates→ℂ:=![OAI.CubicEisenstein.smoothEisenstein s,fun q => -1 *(OAI.CubicEisenstein.smoothCuspSeedField a b s) q]
      have hh := axisLaplacian_finset_sum Finset.univ F
        (fun i hi q hq j => by
            have hf : ∀p,0<p 2→ContDiffAt ℝ ∞ (F i) p := ((show ∀i : Fin 2,∀q,0<q 2→ContDiffAt ℝ ∞ (F i) q by
                  intro i q hq
                  fin_cases i
                  · exact hf q hq
                  · exact contDiffAt_const.mul ((actual_smoothCuspSeed_contDiffAt a b s ha hab) q hq)) i)
            have hh : ContDiffAt ℝ ∞ (axisSlice (F i) q j) (q j) := by
              have h := (show ContDiffAt ℝ ∞ (F i) (Function.update q j (q j)) by grind).comp (q j) (show ContDiff ℝ ∞ (fun t => Function.update q j t) by
                  apply contDiff_pi.mpr
                  intro k
                  by_cases h : k=j
                  · subst k
                    simpa only [Function.update_self,id_eq] using! contDiff_id
                  · simpa only [Function.update_of_ne h] using contDiff_const).contDiffAt
              simpa only [axisSlice,Function.comp_def,Function.update_eq_self] using! h
            exact ⟨hh.differentiableAt (by simp),(hh.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)⟩) p hp
      rw [show (fun q => ∑i : Fin 2,F i q)= fun q => (OAI.CubicEisenstein.smoothEisenstein s) q-(OAI.CubicEisenstein.smoothCuspSeedField a b s) q by
          funext q
          simp [F,Fin.sum_univ_two,sub_eq_add_neg]] at hh
      simp only [Fin.sum_univ_two,F,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
      rw [axisLaplacian_const_mul] at hh
      grind, show axisLaplacian (smoothEisenstein s) p = s*(s-2)*smoothEisenstein s p by
        have hterms := eisenstein_axis_termwise s hs p hp
        let second := fun j r =>
          deriv (deriv (axisSlice (smoothSummand s r) p j)) (p j)
        let first := fun r => deriv (axisSlice (smoothSummand s r) p 2) (p 2)
        have hsecond (j : Fin 3) : Summable (second j) := (hterms j).2.1
        have hcomm : ∑ j : Fin 3, ∑'r,second j r = ∑'r,∑ j : Fin 3,second j r := by
          exact (Summable.tsum_finsetSum (fun j _ => hsecond j)).symm
        unfold axisLaplacian
        simp_rw [fun j => (hterms j).2.2.2.deriv]
        rw [(hterms 2).2.2.1.deriv]
        change (p 2:ℂ)^2* ∑j : Fin 3,∑'r,second j r - (p 2:ℂ)* ∑'r,first r = _
        rw [hcomm,← tsum_mul_left,← tsum_mul_left,← ((show Summable (fun r => ∑ j : Fin 3, second j r) by simpa only [Fin.sum_univ_three] using ((hsecond 0).add (hsecond 1)).add (hsecond 2)).mul_left _).tsum_sub (((hterms 2).1).mul_left _)]
        change ∑'r,axisLaplacian (smoothSummand s r) p = _
        simp_rw [smoothSummand_axisLaplacian s _ p hp]
        rw [tsum_mul_left]
        rfl]
  linear_combination hD

theorem kernelEisensteinRemainder_operator_equation (p) (hp : 0<p 2) :
    positiveEuclideanLaplacian (kernelFunctionField (kernelEisensteinRemainder a b s hs)) p=
      kernelQuotientDefect a b s (kernelEuclideanProjection p)+
        kernelEisensteinSpectralParameter s*kernelEisensteinRemainder a b s hs (kernelEuclideanProjection p) := by
  let f := kernelFunctionField (kernelEisensteinRemainder a b s hs)
  rw [positiveEuclideanLaplacian_eq_axis f (kernelEisensteinRemainder_euclidean_smooth a b ha hab s hs) p hp,
    axisLaplacian_congr_positive _ _ (by
        intro q hq
        exact kernelEisensteinRemainder_euclidean_eq a b s hs (WithLp.toLp 2 q) hq) p.ofLp hp,
    eisensteinRemainder_coordinate_equation a b ha hab s hs p.ofLp hp,
    show kernelQuotientDefect a b s (kernelEuclideanProjection p)=smoothCuspSeedDefectField a b s p.ofLp by
        unfold kernelEuclideanProjection
        simp only [Function.comp_apply]
        rw [euclideanToHyperbolic_positive p hp]
        change smoothCuspSeedDefect a b s _=smoothCuspSeedDefectField a b s p.ofLp
        rw [smoothCuspSeedDefectField,dite_eq_left hp]
        ring,kernelEisensteinRemainder_euclidean_eq a b s hs p hp]
  rfl

end

section
variable (f : KernelQuotient→ℂ) (hf : ContMDiff 𝓘(ℝ,SpatialCoordinates) 𝓘(ℝ,ℂ) ∞ f)
include hf

lemma kernelFunctionCutoff_uniform_near
    (K) (hK : IsCompact K) :
    ∃N,∀n≥N,∀p,0<p 2→kernelEuclideanProjection p∈K→
      kernelTestField (kernelFunctionCutoff n f hf)=ᶠ[𝓝 p]kernelFunctionField f := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image
    (kernelQuotientBarrier_continuous 2 3 (by norm_num) (by norm_num)).continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨N,?_⟩
  intro n hn p hp hpK
  have hnear := (kernelQuotientBarrier_continuous 2 3 (by norm_num) (by norm_num)).continuousAt.eventually_lt_const (show kernelQuotientBarrier 2 3 (kernelEuclideanProjection p)<n+1 by
      have hh := hC ⟨kernelEuclideanProjection p,hpK,rfl⟩
      have hcast : (N:ℝ)≤n := by exact_mod_cast hn
      linarith)
  filter_upwards [(show ContinuousAt kernelEuclideanProjection p from (continuous_integralOrbitProjection globalKubotaKernel).continuousAt.comp
        (euclideanToHyperbolic_contMDiffAt p hp).continuousAt) hnear] with q hq
  change (kernelExhaustionProfile n (kernelQuotientBarrier 2 3 (kernelEuclideanProjection q)):ℂ)*
    kernelFunctionField f q=kernelFunctionField f q
  rw [kernelExhaustionProfile_one n _ hq.le]
  simp

theorem kernel_bounded_smooth_operator_graph
    (hfL : MemLp f 2 (integralQuotientVolume globalKubotaKernel))
    (B G) (hB : 0≤B) (hG : 0≤G) (hfB : ∀q,‖f q‖≤B)
    (hgrad : ∀p,0<p 2→∀j,
      ‖ p 2 *fderiv ℝ (kernelFunctionField f) p (euclideanCoordinateVector j)‖≤G)
    (A : KernelQuotient→ℂ) (hA : MemLp A 2 (integralQuotientVolume globalKubotaKernel))
    (hEq : ∀p,0<p 2→
      positiveEuclideanLaplacian (kernelFunctionField f) p=A (kernelEuclideanProjection p)) :
    (hfL.toLp f,hA.toLp A)∈kernelEnergyLaplacian.graph := by
  have hgL := show MemLp (kernelFunctionGradient f) 2 KernelFundamentalVolume from MemLp.of_bound (show Continuous (kernelFunctionGradient f) by
        apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)).symm.continuous.comp
        apply continuous_pi
        intro j
        apply (Complex.continuous_ofReal.comp hyperbolicHeight_continuous).mul
        rw [continuous_iff_continuousAt]
        intro w
        exact (((kernelFunctionField_smooth f hf _ (hyperbolicHeight_pos w)).continuousAt_fderiv
          (by simp)).clm_apply continuousAt_const).comp hyperbolicEuclideanCoordinates_continuous.continuousAt).aestronglyMeasurable (3*G)
      (Eventually.of_forall (kernelFunctionGradient_bound f G hG hgrad))
  obtain ⟨u,hum,hug⟩ := show ∃u : KernelEnergyGraph,kernelEnergyMass u=hfL.toLp f ∧ kernelEnergyGradient u=hgL.toLp (kernelFunctionGradient f) by
      let x : KernelEnergyAmbient:=WithLp.toLp 2 (hfL.toLp f,hgL.toLp (kernelFunctionGradient f))
      exact ⟨⟨x,by
          exact mem_closure_of_tendsto (by
              exact (WithLp.prodContinuousLinearEquiv 2 ℂ KernelQuotientL2 KernelGradientL2).symm.continuous.continuousAt.tendsto.comp ((show Tendsto (fun n => kernelSmoothTestsToL2 (kernelFunctionCutoff n f hf)) atTop (𝓝 (hfL.toLp f)) by
                  apply l2_tendsto_of_bounded_eventuallyEq (integralQuotientVolume globalKubotaKernel)
                    (fun n => (kernelFunctionCutoff n f hf).1) f
                    (fun n => kernelSmoothTests_memLp (kernelFunctionCutoff n f hf)) hfL B B hB hB
                    (by
                        intro n q
                        rw [kernelFunctionCutoff_apply,norm_mul,Complex.norm_of_nonneg (kernelExhaustionCutoff_bounds n q).1]
                        exact (mul_le_mul (kernelExhaustionCutoff_bounds n q).2 (hfB q) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)) hfB
                  intro q
                  filter_upwards [show ∀ᶠn : ℕ in atTop,kernelExhaustionCutoff n q=1 by
                      obtain ⟨N,hN⟩ := exists_nat_gt (kernelQuotientBarrier 2 3 q)
                      filter_upwards [eventually_ge_atTop N] with n hn
                      apply kernelExhaustionProfile_one
                      have hh : (N:ℝ)≤n := by exact_mod_cast hn
                      linarith] with n hn
                  rw [kernelFunctionCutoff_apply,hn]
                  simp).prodMk_nhds (kernelFunctionCutoff_gradient_tendsto f hf hgL B G hB hG hfB hgrad))) (Eventually.of_forall (fun n => ⟨kernelFunctionCutoff n f hf,rfl⟩))⟩,rfl,rfl⟩
  have hform (v : KernelEnergyGraph) :
      inner ℂ (kernelEnergyGradient u) (kernelEnergyGradient v)=inner ℂ (hA.toLp A) (kernelEnergyMass v) := kernelEnergyGraphCore_dense.induction_on v
      (isClosed_eq (by fun_prop)
        (by fun_prop))
      (fun g => by
        rw [hug,kernelEnergyGradient_core,kernelEnergyMass_core]
        obtain ⟨N,hN⟩ := kernelFunctionCutoff_uniform_near f hf _ g.2.2
        exact tendsto_nhds_unique ((kernelFunctionCutoff_gradient_tendsto f hf hgL B G hB hG hfB hgrad).inner
              (tendsto_const_nhds (x := kernelGradientToL2 g))) (tendsto_const_nhds.congr' ((show ∀ᶠn : ℕ in atTop, inner ℂ (kernelGradientToL2 (kernelFunctionCutoff n f hf)) (kernelGradientToL2 g)= inner ℂ (hA.toLp A) (kernelSmoothTestsToL2 g) by
            filter_upwards [eventually_ge_atTop N] with n hn
            rw [kernelGradientToL2_inner,kernelL2_inner_toLp_smooth]
            apply kernelDirichletForm_supported_equation (kernelFunctionCutoff n f hf) g A hA
            intro p hp hpg
            change positiveEuclideanLaplacian (kernelTestField (kernelFunctionCutoff n f hf)) p=A (kernelEuclideanProjection p)
            rw [positiveEuclideanLaplacian_congr _ _ p (hN n hn p hp hpg)]
            grind).mono (fun n hn => hn.symm))))
  have hm := congrArg kernelEnergyMass (by
      apply kernelVariationalSolution_unique
      intro v
      rw [hum,hform v,inner_add_left])
  rw [hum] at hm
  rw [kernelEnergyLaplacian_graph,mem_kernelLaplacianGraph]
  exact hm.symm

end

theorem kernelEisensteinRemainderL2_graph (a b : ℝ) (ha : 1<a) (hab : a<b)
    (s : ℂ) (hs : 4<s.re) :
    (kernelEisensteinRemainderL2 a b ha hab s hs,
      kernelL2Defect a b (by linarith) hab s+kernelEisensteinSpectralParameter s •
        kernelEisensteinRemainderL2 a b ha hab s hs)∈kernelEnergyLaplacian.graph := by
  let f := kernelEisensteinRemainder a b s (by linarith)
  have hf := kernelEisensteinRemainder_smooth a b ha hab s (by linarith)
  have hfL := kernel_eisenstein_sub_seed_memLp a b ha.le hab s hs
  obtain ⟨G,hG,hgrad⟩ := show ∃B : ℝ,0≤B ∧ ∀p : EuclideanSpatial,0<p 2→∀j : Fin 3, ‖(p 2:ℂ)*fderiv ℝ (fun q => kernelEisensteinRemainder a b s (by linarith) (kernelEuclideanProjection q)) p (euclideanCoordinateVector j)‖≤B by
      obtain ⟨B,hB,hbound⟩ := show ∃B : ℝ,0≤B ∧ ∀p : SpatialCoordinates,0<p 2→∀j : Fin 3, ‖(p 2:ℂ)*deriv (axisSlice (eisensteinRemainderField a b s) p j) (p j)‖≤B by
          obtain ⟨C,hC0,hC⟩ := cuspTransition_euler_bounded a b hab
          refine ⟨(‖s‖+C)*eisensteinRemainderBound (b+2) s,
            mul_nonneg (add_nonneg (norm_nonneg s) hC0) (eisensteinRemainderBound_nonneg _ _),?_⟩
          intro p hp j
          have hA : Summable (fun r : CuspCosets =>
              ‖cuspRemainderProfile (b+1) (b+2) s (rowHeight (embeddedRow r) p)‖) ∧
              (∑'r : CuspCosets,‖cuspRemainderProfile (b+1) (b+2) s (rowHeight (embeddedRow r) p)‖)≤
                eisensteinRemainderBound (b+2) s := by
            simpa only [cosetHeight_upperPoint_rowHeight] using
              cuspRemainder_absolute_bound (b+1) (b+2) (by linarith) (by linarith) s hs
                (upperPoint ((p 0)+(p 1)*Complex.I) (p 2) hp)
          have hB := hA.1.mul_left (‖s‖+C)
          have hb (r : CuspCosets) := show ‖(p 2:ℂ)*deriv (axisSlice (weightedHeightProfile (cuspRemainderProfile a b s) r) p j) (p j)‖≤ (‖s‖+C)*‖cuspRemainderProfile (b+1) (b+2) s (rowHeight (embeddedRow r) p)‖ by
              let g : SpatialCoordinates→ℂ:=fun q => cuspRemainderProfile a b s (rowHeight (embeddedRow r) q)
              rw [show deriv (axisSlice (weightedHeightProfile (cuspRemainderProfile a b s) r) p j) (p j)= (cosetCharacter r)⁻¹*deriv (axisSlice g p j) (p j) by
                  change deriv (fun t => (cosetCharacter r)⁻¹*axisSlice g p j t) (p j)=_
                  simp]
              calc
                _
                  = ‖(cosetCharacter r)⁻¹*((p 2)*deriv (axisSlice g p j) (p j))‖ := by ring
                _ = ‖(p 2)*deriv (axisSlice g p j) (p j)‖ := by
                  rw [norm_mul,norm_inv,norm_cosetCharacter,inv_one,one_mul]
                _ ≤ _ := (by
                    have hu := (embeddedRow_ne_zero r)
                    have hh := rowHeight_pos (OAI.CubicEisenstein.embeddedRow r) hu p hp
                    by_cases hb : rowHeight (OAI.CubicEisenstein.embeddedRow r) p≤b
                    · rw [(show ‖cuspRemainderProfile (b+1) (b+2) s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)‖=(OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)^s.re by
                        rw [cuspRemainderProfile,cuspSeedProfile_zero (b+1) (b+2) s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) (by linarith) (by linarith),
                          sub_zero,positiveHeightPower_eq_cpow s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) hh,Complex.norm_cpow_eq_rpow_re_of_pos hh])]
                      rw [((rowProfile_axis_derivatives (cuspRemainderProfile a b s)
                            (cuspRemainderProfile_contDiffAt a b s) (OAI.CubicEisenstein.embeddedRow r) hu p hp j).1).deriv, show (p 2)*(deriv (cuspRemainderProfile a b s) (rowHeight (OAI.CubicEisenstein.embeddedRow r) p)* (rowHeight (OAI.CubicEisenstein.embeddedRow r) p)*(rowLogD (OAI.CubicEisenstein.embeddedRow r) p j))= ((p 2*rowLogD (OAI.CubicEisenstein.embeddedRow r) p j):ℝ)* ((rowHeight (OAI.CubicEisenstein.embeddedRow r) p:ℂ)*deriv (cuspRemainderProfile a b s) (rowHeight (OAI.CubicEisenstein.embeddedRow r) p)) by
                          push_cast
                          ring,norm_mul,Complex.norm_real,Real.norm_eq_abs]
                      apply (mul_le_of_le_one_left (norm_nonneg _) (rowLogD_hyperbolic_bound (OAI.CubicEisenstein.embeddedRow r) hu p hp j)).trans
                      have hv := (rowHeight_pos (OAI.CubicEisenstein.embeddedRow r) hu p hp)
                      rw [(show ((OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p):ℂ)*deriv (cuspRemainderProfile a b s) (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)= positiveHeightPower s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) * (((1-cuspTransition a b (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p):ℝ):ℂ)*s-(((OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)*deriv (cuspTransition a b) (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p):ℝ):ℂ)) by
                          have h := (positiveHeightPower_hasDerivAt s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) hv.ne').sub
                            (cuspSeedProfile_hasDerivAt a b s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) hv.ne')
                          change HasDerivAt (cuspRemainderProfile a b s) _ (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) at h
                          rw [h.deriv]
                          simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
                          field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
                          ring),norm_mul,
                        positiveHeightPower_eq_cpow s (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) hv,Complex.norm_cpow_eq_rpow_re_of_pos hv]
                      have hχ0 : 0≤1-cuspTransition a b (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
                      have hχ1 : 1-cuspTransition a b (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)≤1 := by
                        have h := Real.smoothTransition.nonneg (((OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)-a)/(b-a))
                        change 0≤cuspTransition a b (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) at h
                        linarith
                      have hh := mul_le_mul_of_nonneg_left (show ‖((1-cuspTransition a b (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p):ℝ):ℂ)*s- (((OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)*deriv (cuspTransition a b) (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p):ℝ):ℂ)‖≤‖s‖+C by
                          apply (norm_sub_le _ _).trans
                          rw [norm_mul,Complex.norm_of_nonneg hχ0,Complex.norm_real,Real.norm_eq_abs]
                          have hm := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg s)
                          grind) (Real.rpow_nonneg hv.le s.re)
                      linarith
                    · rw [((rowProfile_axis_derivatives (cuspRemainderProfile a b s)
                              (cuspRemainderProfile_contDiffAt a b s) (OAI.CubicEisenstein.embeddedRow r) hu p hp j).1).deriv,((show cuspRemainderProfile a b s =ᶠ[𝓝 (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p)] (fun _ => 0) by
                                    filter_upwards [Ioi_mem_nhds hh,Ioi_mem_nhds (lt_of_not_ge hb)] with y hy hyb
                                    exact cuspRemainderProfile_zero a b s y hab hy hyb.le).deriv_eq.trans (deriv_const (OAI.CubicEisenstein.rowHeight (OAI.CubicEisenstein.embeddedRow r) p) 0))]
                      simp only [zero_mul,mul_zero,norm_zero]
                      positivity)
          have hnorm := hB.of_nonneg_of_le (fun r => norm_nonneg
            ((p 2)*deriv (axisSlice (weightedHeightProfile (cuspRemainderProfile a b s) r) p j) (p j))) hb
          rw [(show Summable (fun r => deriv (axisSlice (weightedHeightProfile (cuspRemainderProfile a b s) r) p j) (p j)) ∧ HasDerivAt (axisSlice (eisensteinRemainderField a b s) p j) (∑'r,deriv (axisSlice (weightedHeightProfile (cuspRemainderProfile a b s) r) p j) (p j)) (p j) by
              have hE := eisenstein_axis_termwise s (by linarith) p hp j
              have hS := heightPoincare_axis_termwise (cuspSeedProfile a b s)
                (fun v hv => cuspSeedProfile_zero a b s v hab (hv.trans ha.le))
                (cuspSeedProfile_contDiffAt a b s) p hp j
              refine ⟨(hE.1.sub hS.1).congr (fun r => (weightedRemainder_axis_deriv a b s r p hp j).symm),?_⟩
              rw [show (∑'r,deriv (axisSlice (weightedHeightProfile (cuspRemainderProfile a b s) r) p j) (p j))= (∑'r,deriv (axisSlice (smoothSummand s r) p j) (p j))- ∑'r,deriv (axisSlice (weightedHeightProfile (cuspSeedProfile a b s) r) p j) (p j) by
                  simp_rw [weightedRemainder_axis_deriv a b s _ p hp j]
                  exact hE.1.tsum_sub hS.1]
              apply (hE.2.2.1.sub hS.2).congr_of_eventuallyEq
              filter_upwards [(show ∀ᶠt in 𝓝 (p j),0<(Function.update p j t) 2 by
                  apply ((continuous_apply 2).comp (continuous_axis_update p j)).continuousAt.eventually_const_lt
                  grind)] with t ht
              change smoothEisenstein s _-smoothCuspSeedField a b s _=
                smoothEisenstein s _-heightPoincareField (cuspSeedProfile a b s) _
              rw [smoothCuspSeedField_eq a b s ha hab _ ht]).2.deriv,←tsum_mul_left]
          apply (norm_tsum_le_tsum_norm hnorm).trans
          apply (Summable.tsum_le_tsum hb hnorm hB).trans
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left hA.2 (add_nonneg (norm_nonneg s) hC0)
      refine ⟨B,hB,?_⟩
      intro p hp j
      let f : EuclideanSpatial→ℂ:=fun q => kernelEisensteinRemainder a b s (by linarith) (kernelEuclideanProjection q)
      rw [←(euclideanAxisSlice_derivatives f (kernelEisensteinRemainder_euclidean_smooth a b ha hab s _) p hp j).1,(axisSlice_eventuallyEq_of_positive _ _ (show ∀q : SpatialCoordinates,0<q 2→f (WithLp.toLp 2 q)=eisensteinRemainderField a b s q by grind [kernelEisensteinRemainder_euclidean_eq]) p.ofLp hp j).deriv_eq]
      grind
  let A : KernelQuotient→ℂ := fun q => kernelQuotientDefect a b s q+
    kernelEisensteinSpectralParameter s*f q
  have hD := kernelQuotientDefect_memLp a b s (by linarith) hab
  have hA := hD.add (hfL.const_smul (kernelEisensteinSpectralParameter s))
  have hgraph := kernel_bounded_smooth_operator_graph f hf hfL
    _ G (eisensteinRemainderBound_nonneg b s) hG (by
        intro q
        induction q using Quotient.inductionOn with
        | _ w => exact eisenstein_sub_seed_bounded a b ha.le hab s hs w) hgrad A hA (by grind [kernelEisensteinRemainder_operator_equation])
  rwa [show hA.toLp A=kernelL2Defect a b (by linarith) hab s+ kernelEisensteinSpectralParameter s • kernelEisensteinRemainderL2 a b ha hab s hs by
      exact (hD.toLp_add (hfL.const_smul (kernelEisensteinSpectralParameter s))).trans
        (congrArg (fun x => hD.toLp (kernelQuotientDefect a b s)+x)
          (hfL.toLp_const_smul (kernelEisensteinSpectralParameter s)))] at hgraph

theorem kernelEisensteinL2Correction_initial_overlap (a b : ℝ) (ha : 1<a) (hab : a<b)
    (s : ℂ) (hs : 4<s.re) (hi : 0<s.im) :
    kernelEisensteinL2Correction a b (by linarith) hab s=ᵐ[integralQuotientVolume globalKubotaKernel]
      fun q => kernelQuotientEisenstein s (by linarith) q-kernelQuotientSeed a b s q := by
  rw [(show kernelEisensteinL2Correction a b (by linarith) hab s= kernelEisensteinRemainderL2 a b ha hab s hs from show kernelSpectralResolvent (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) (OAI.CubicEisenstein.kernelL2Defect a b (by linarith) hab s)=(OAI.CubicEisenstein.kernelEisensteinRemainderL2 a b ha hab s hs) by
              let v : kernelEnergyLaplacian.domain := ⟨(OAI.CubicEisenstein.kernelEisensteinRemainderL2 a b ha hab s hs),LinearPMap.mem_domain_of_mem_graph (kernelEisensteinRemainderL2_graph a b ha hab s hs)⟩
              have hv : kernelEnergyLaplacian v=(OAI.CubicEisenstein.kernelL2Defect a b (by linarith) hab s)+(OAI.CubicEisenstein.kernelEisensteinSpectralParameter s)•(OAI.CubicEisenstein.kernelEisensteinRemainderL2 a b ha hab s hs) :=
                kernelEnergyLaplacian.mem_graph_snd_inj (kernelEnergyLaplacian.mem_graph v) (kernelEisensteinRemainderL2_graph a b ha hab s hs) rfl
              have hh := show kernelSpectralResolvent (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) (kernelEnergyLaplacian v-(OAI.CubicEisenstein.kernelEisensteinSpectralParameter s)•(v:KernelQuotientL2))=v by
                  rw [kernelSpectralResolvent_apply,←kernelSpectralFormOperator_of_domain (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) v]
                  have hi := congrArg (fun A =>
                    A (kernelVariationalSolution (kernelEnergyLaplacian v+v)))
                      (Ring.inverse_mul_cancel (kernelSpectralFormOperator (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s)) (kernelSpectralFormOperator_isUnit_nonreal _
                          (kernelEisensteinSpectralParameter_nonreal s (by linarith) (by linarith))))
                  change Ring.inverse (kernelSpectralFormOperator (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s))
                    (kernelSpectralFormOperator (OAI.CubicEisenstein.kernelEisensteinSpectralParameter s) (kernelVariationalSolution (kernelEnergyLaplacian v+v)))=
                      kernelVariationalSolution (kernelEnergyLaplacian v+v) at hi
                  rw [hi]
                  exact kernelEnergyLaplacian_resolvent_relation v
              rw [hv] at hh
              simpa only [v,add_sub_cancel_right] using hh)]
  exact (kernel_eisenstein_sub_seed_memLp a b ha.le hab s hs).coeFn_toLp

