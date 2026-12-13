/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.GFFStructure.DirichletCircleLimits
/-!
# Actual Dirichlet circle versions

Interior smooth test limits identify the circle residual in the original L² carrier.
The raw distribution sigma algebra supports a jointly measurable Gaussian version,
and the completed test and circle variables are orthogonal to the harmonic field.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped Topology ENNReal NNReal
namespace DOZZ.Proofs

/-- An interior circle and its closed disk stay in the original harmonic disk. -/
theorem interior_circle_closedBall_subset (c x : ℂ) (ρ r : ℝ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) : closedBall x |Real.exp (-r)| ⊆ ball c ρ := fun z hz => by
  have htri : ‖z-c‖ ≤ ‖z-x‖+‖x-c‖ := by simpa only [sub_add_sub_cancel] using norm_add_le (z-x) (x-c)
  have hn := mem_closedBall_iff_norm.mp hz
  rw [abs_of_pos (Real.exp_pos _)] at hn
  exact mem_ball_iff_norm.mpr (by linarith only [htri,hn,hx])

/-- Circle residuals in the original random L² space, with the literal exterior pin subtracted. -/
noncomputable def dirichletCircleResidualL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (c : ℂ) (R ρ : ℝ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  circleAverageL2 hc (x,r)-poissonFamilyL2 P c ρ V hV x-circleAverageL2 hc (0,-Real.log R)

/-- Coordinatewise versions of convergent L² variables satisfy the literal raw error contract. -/
theorem tendsto_eLpNorm_sub_of_L2_versions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : ℕ → Lp ℝ 2 P) (W : Lp ℝ 2 P)
    (u : ℕ → Ω → ℝ) (w : Ω → ℝ)
    (hu : ∀ n, u n =ᵐ[P] ⇑(U n)) (hw : w =ᵐ[P] ⇑W)
    (hlim : Tendsto U atTop (𝓝 W)) :
    Tendsto (fun n => eLpNorm (fun ω => u n ω-w ω) 2 P) atTop (𝓝 0) := by
  have he n : eLpNorm (fun ω => u n ω-w ω) 2 P = eLpNorm (⇑(U n)-⇑W) 2 P :=
    eLpNorm_congr_ae ((hu n).sub hw)
  simp_rw [he]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U W).mp hlim

private lemma exists_dirichletCompletedL2Map_circle_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (fun ω => V ω z) (fun ω => V ω w) P = Real.log R+Real.log ρ-
        Real.log ‖(ρ : ℂ)^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ))
    (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) :
    ∃ f : ℕ → TestFn,
      Tendsto (fun n => dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
        (diskTestRestrictionL2 c ρ (f n))) atTop
        (𝓝 (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
  let _ := hX.1
  let _ := circleMeasure_isProbability x r
  obtain ⟨b,hxb,hbρ⟩ := exists_between hx
  obtain ⟨d,hbd,hdρ⟩ := exists_between hbρ
  let φ : ContDiffBump c := ⟨b,d,(add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _)).trans hxb,hbd⟩
  let ψ : TestFn := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
  let U := poissonFamilyL2 P c ρ V hV
  let W : ℂ → Lp ℝ 2 P := fun z => ψ z • U z
  have hW : Continuous W := continuous_testFn_smul_on_disk c ρ U hU ψ
    (φ.tsupport_eq.subset.trans (closedBall_subset_ball hdρ))
  obtain ⟨M,hM⟩ := ψ.hasCompactSupport.smul_right.exists_bound_of_continuous hW
  obtain ⟨f,hs,he,hinner⟩ := exists_circleAnnular_testFn_eventually_interior c x b r hxb
  have hδ : Tendsto (fun n : ℕ => 1/((n : ℝ)+2)) atTop (𝓝 (0 : ℝ)) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2) using 1
    ext n; simp
  have hεt : Tendsto (fun n : ℕ => 1/((n : ℝ)+2)^3) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_pow,one_pow,zero_pow (by norm_num : (3 : ℕ) ≠ 0)] using hδ.pow 3
  have hρs n : Function.support (circleAnnularDensity x r n) ⊆
      closedBall (0 : ℂ) (‖x‖+2*Real.exp (-r)+1) :=
    (support_circleAnnularDensity_subset x r n).trans (closedBall_subset_closedBall (by linarith))
  have hsub := interior_circle_closedBall_subset c x ρ r hx
  have hmeanU : Real.circleAverage U x (Real.exp (-r)) = U x := by
    have hae := circleAverage_L2_ae_eq P x (Real.exp (-r)) (Real.exp_pos _).le U
      ((hU.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable')
      (fun z ω => V ω z) (hVm.comp measurable_swap)
      (fun z hz => poissonFamilyL2_ae_eq P c ρ V hV z
        (hsub (by simpa only [abs_of_pos (Real.exp_pos _)] using sphere_subset_closedBall hz)))
    apply Lp.ext
    filter_upwards [hae,poissonFamilyL2_ae_eq P c ρ V hV x
      (mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)])),hVh] with ω hav hxv hω
    rw [hav,hxv]; exact (hω.mono hsub).circleAverage_eq
  have hmeanW : Real.circleAverage W x (Real.exp (-r)) = U x := by
    rw [← hmeanU]
    refine Real.circleAverage_congr_sphere fun z hz => ?_
    have hn : ‖z-x‖ = Real.exp (-r) := by simpa only [mem_sphere_iff_norm,abs_of_pos (Real.exp_pos _)] using hz
    have htri : ‖z-c‖ ≤ ‖z-x‖+‖x-c‖ := by simpa only [sub_add_sub_cancel] using norm_add_le (z-x) (x-c)
    change φ z • U z = U z
    rw [φ.one_of_mem_closedBall (mem_closedBall_iff_norm.mpr (by linarith only [hn,htri,hxb])),one_smul]
  have hJ : Tendsto (fun n => poissonTestIntegralL2 P c ρ V hV (f n)) atTop (𝓝 (U x)) := by
    have ht := tendsto_integral_testFn_smul_of_circleAnnular_approx x r f _ (fun n => by positivity) hεt
      (by positivity : 0 < ‖x‖+2*Real.exp (-r)+1) (fun n => (subset_tsupport _).trans (hs n)) hρs
      (fun n z => (he n z).le) W hW hM
    rw [hmeanW] at ht
    refine ht.congr' (hinner.mono fun n hn => congrArg (fun F : ℂ → Lp ℝ 2 P => ∫ z, F z) (funext fun z => ?_))
    by_cases hz : f n z = 0
    · simp only [hz,zero_smul]
    · change f n z • (φ z • U z) = f n z • U z
      rw [φ.one_of_mem_closedBall (ball_subset_closedBall (hn (subset_closure hz))),one_smul]
  have hmass : Tendsto (fun n => ∫ z : ℂ, f n z) atTop (𝓝 1) := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      tendsto_integral_testFn_mul_of_circleAnnular_approx x r f _ (fun n => by positivity) hεt
        (by positivity : 0 < ‖x‖+2*Real.exp (-r)+1) (fun n => (subset_tsupport _).trans (hs n)) hρs
        (fun n z => (he n z).le) (fun _ => 1) continuous_const
  have hY : Tendsto (fun n => exteriorPinnedTestL2 P X Xc hX hc R (by linarith) (f n)) atTop
      (𝓝 (circleAverageL2 hc (x,r)-circleAverageL2 hc (0,-Real.log R))) := by
    have htest := tendsto_toLp_of_eLpNorm_sub (fun n => equatorGFF_test_memLp X hX (f n))
      (hc.2.1 x r) (hc.2.2 x r f (tendsto_circleEnergyGap_of_cubic_approx x r f hs he))
    have hefn n : exteriorPinnedTestL2 P X Xc hX hc R (by linarith) (f n) =
        (equatorGFF_test_memLp X hX (f n)).toLp (fun ω => X ω (f n))-
          (∫ z : ℂ, f n z) • circleAverageL2 hc (0,-Real.log R) := by
      apply Lp.ext
      filter_upwards [exteriorPinnedTestL2_ae_eq P X Xc hX hc R (by linarith) (f n),
        (equatorGFF_test_memLp X hX (f n)).coeFn_toLp,circleAverageL2_ae_eq hc (0,-Real.log R),
        Lp.coeFn_smul (∫ z : ℂ, f n z) (circleAverageL2 hc (0,-Real.log R)),
        Lp.coeFn_sub ((equatorGFF_test_memLp X hX (f n)).toLp (fun ω => X ω (f n)))
          ((∫ z : ℂ, f n z) • circleAverageL2 hc (0,-Real.log R))] with ω hy ht hp hs' hsub'
      rw [hsub',Pi.sub_apply,hs',Pi.smul_apply,smul_eq_mul,ht,hp,hy]; unfold exteriorPinnedEvaluation; ring
    simp_rw [hefn]
    simpa only [circleAverageL2,one_smul] using
      htest.sub (hmass.smul (tendsto_const_nhds (x := circleAverageL2 hc (0,-Real.log R))))
  have hres : Tendsto (fun n => dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV (f n)) atTop
      (𝓝 (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
    have ht := hY.sub hJ
    rwa [show (circleAverageL2 hc (x,r)-circleAverageL2 hc (0,-Real.log R))-U x =
      dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r by unfold dirichletCircleResidualL2 U; abel] at ht
  refine ⟨f, hres.congr' (hinner.mono fun n hn => ?_)⟩
  exact (dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin
    V hV hmean hU hcov hlim (f n) (hn.trans (ball_subset_ball hbρ.le))).symm

/-- Actual raw-sigma Dirichlet circle versions retain Gaussianity, centering and the literal restored split. -/
theorem exists_dirichletDistribution_circle_gaussian_split {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (fun ω => V ω z) (fun ω => V ω w) P = Real.log R+Real.log ρ-
        Real.log ‖(ρ : ℂ)^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ) ∧ ContinuousOn (V ω) (ball c ρ)) :
    ∃ Dc : Ω → ℂ → ℝ → ℝ,
      Measurable[(MeasurableSpace.comap
        (fun ω => fun f : TestFn => dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f)
        MeasurableSpace.pi).prod inferInstance] (fun p : Ω × (ℂ × ℝ) => Dc p.1 p.2.1 p.2.2) ∧
      IsGaussianProcess (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} => fun ω => Dc ω p.1.1 p.1.2) P ∧
      (∀ x r, ‖x-c‖+Real.exp (-r) < ρ → MemLp (fun ω => Dc ω x r) 2 P ∧
        (∫ ω, Dc ω x r ∂P) = 0 ∧
        (fun ω => Xc ω x r) =ᵐ[P] fun ω => Dc ω x r+V ω x-equatorRestorationScalar Xc R (by linarith) ω) ∧
      (∀ x r, ‖x-c‖+Real.exp (-r) < ρ → (fun ω => Dc ω x r) =ᵐ[P]
        ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
  let _ := hX.1
  have haeRes (x : ℂ) (r : ℝ) (hx : x ∈ ball c ρ) :
      (⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) =ᵐ[P]
        fun ω => Xc ω x r-V ω x+equatorRestorationScalar Xc R (by linarith) ω := by
    filter_upwards [circleAverageL2_ae_eq hc (x,r),circleAverageL2_ae_eq hc (0,-Real.log R),
      poissonFamilyL2_ae_eq P c ρ V hV x hx,equatorRestorationScalar_ae_eq_neg_circle X Xc hc R (by linarith),
      Lp.coeFn_sub (circleAverageL2 hc (x,r)) (poissonFamilyL2 P c ρ V hV x),
      Lp.coeFn_sub (circleAverageL2 hc (x,r)-poissonFamilyL2 P c ρ V hV x) (circleAverageL2 hc (0,-Real.log R))]
      with ω hxc hpin' hVx hrest hsub hsub2
    rw [dirichletCircleResidualL2,hsub2,Pi.sub_apply,hsub,Pi.sub_apply,hxc,hVx,hpin',hrest]; ring
  obtain ⟨Y,_,_,hyc,hye⟩ := exists_continuous_circleAverage P X Xc hX hc
  let F : Ω → ℂ → ℝ → ℝ := fun ω x r => Y ω x r-V ω x+equatorRestorationScalar Xc R (by linarith) ω
  have hcont : ∀ᵐ ω ∂P, Continuous (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} => F ω p.1.1 p.1.2) := by
    filter_upwards [hyc,hVh] with ω hYω hVω
    exact ((hYω.comp continuous_subtype_val).sub
      (hVω.2.comp_continuous (continuous_fst.comp continuous_subtype_val)
        fun p => mem_ball_iff_norm.mpr (by change ‖p.1.1 - c‖ < ρ; linarith [p.2, Real.exp_pos (-p.1.2)]))).add continuous_const
  let D := dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU
  let m0 := MeasurableSpace.comap (fun ω => fun f : TestFn => D ω f) MeasurableSpace.pi
  let : MeasurableSpace Ω := mΩ
  have hFae (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) :
      (fun ω => F ω x r) =ᵐ[P] ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r) := by
    filter_upwards [hye x r, haeRes x r (mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)]))] with ω hY hC
    change Y ω x r-V ω x+equatorRestorationScalar Xc R (by linarith) ω = _; rw [hY,hC]
  have hcoord (p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ}) :
      ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] fun ω => F ω p.1.1 p.1.2 := by
    obtain ⟨f,ht⟩ := exists_dirichletCompletedL2Map_circle_limit P X Xc hX hc c R ρ ε
      hR hρ hε hpin V hV hmean hU hcov hlim hVm (hVh.mono fun _ h => h.1) p.1.1 p.1.2 p.2
    exact exists_raw_distribution_limit_version P D f (fun ω => F ω p.1.1 p.1.2)
      (fun n => dirichletDistribution_apply_memLp P X Xc hX hc c R ρ (by linarith) V hV hU (f n))
      ((Lp.memLp _).ae_eq (hFae p.1.1 p.1.2 p.2).symm)
      (tendsto_eLpNorm_sub_of_L2_versions P _ _ _ _
        (fun n => dirichletDistribution_apply_ae_eq P X Xc hX hc c R ρ (by linarith) V hV hU (f n))
        (hFae p.1.1 p.1.2 p.2) ht)
  obtain ⟨Dc,hDcm,hDce⟩ := exists_raw_joint_circle_modification P m0 c ρ F hcont hcoord
  have hDcae (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) :
      (fun ω => Dc ω x r) =ᵐ[P] ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r) :=
    Filter.EventuallyEq.trans (hDce.mono fun ω hω => hω x r hx) (hFae x r hx)
  refine ⟨Dc,hDcm,?_,?_,hDcae⟩
  · exact (isGaussianProcess_of_mem_gaussianHilbertSpan (gffStructureL2Family_isGaussianProcess X Xc hX hc)
      (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} =>
        dirichletCircleResidualL2 P X Xc hc c R ρ V hV p.1.1 p.1.2) fun p =>
      Submodule.sub_mem _ (Submodule.sub_mem _
        (mem_gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) (Sum.inl (p.1.1,p.1.2)))
        (poissonFamilyL2_mem_original_gaussianHilbertSpan P X Xc hX hc c R ρ ε (by linarith) hρ hε V hV hlim p.1.1))
        (mem_gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) (Sum.inl (0,-Real.log R)))).congr
      (fun p => (hDcae p.1.1 p.1.2 p.2).symm)
  · intro x r hx
    have hx' : x ∈ ball c ρ := mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)])
    refine ⟨(Lp.memLp _).ae_eq (hDcae x r hx).symm,?_,?_⟩
    · rw [integral_congr_ae (hDcae x r hx)]
      have hcircle p : (∫ ω, circleAverageL2 hc p ω ∂P) = 0 := by
        rw [integral_congr_ae (circleAverageL2_ae_eq hc p)]
        exact (circleAverage_isGaussianProcess P X Xc hX hc).2 p.1 p.2
      have hv : (∫ ω, poissonFamilyL2 P c ρ V hV x ω ∂P) = 0 := by
        rw [integral_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV x hx')]; exact hmean x hx'
      have hint (U W : Lp ℝ 2 P) : (∫ ω, (U-W) ω ∂P) = (∫ ω, U ω ∂P)-(∫ ω, W ω ∂P) := by
        rw [integral_congr_ae (Lp.coeFn_sub U W)]
        exact integral_sub ((Lp.memLp U).integrable (by norm_num)) ((Lp.memLp W).integrable (by norm_num))
      rw [dirichletCircleResidualL2,hint,hint,hcircle,hcircle,hv,sub_self,sub_self]
    · filter_upwards [hDcae x r hx,haeRes x r hx'] with ω hDc hC; rw [hDc,hC]; ring

/-- Every interior circle residual is orthogonal to all harmonic point variables. -/
theorem dirichletCircleResidualL2_poisson_covariance_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (fun ω => V ω z) (fun ω => V ω w) P = Real.log R+Real.log ρ-
        Real.log ‖(ρ : ℂ)^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ))
    (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) (z : ℂ) (hz : z ∈ ball c ρ) :
    covariance (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)
      (poissonFamilyL2 P c ρ V hV z) P = 0 := by
  let _ := hX.1
  obtain ⟨f,ht⟩ := exists_dirichletCompletedL2Map_circle_limit P X Xc hX hc c R ρ ε
    hR hρ hε hpin V hV hmean hU hcov hlim hVm hVh x r hx
  rw [covariance_comm]
  refine covariance_L2_limit_right_eq_zero P _ _
    (fun n => dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
      (diskTestRestrictionL2 c ρ (f n))) ht fun n => ?_
  rw [covariance_comm, poissonFamilyL2, dite_eq_left hz]
  refine covariance_L2_limit_right_eq_zero P _ _
    (fun k => exteriorPinnedTestL2 P X Xc hX hc R (by linarith)
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k))
    (tendsto_toLp_of_eLpNorm_sub (fun k => exteriorPinnedEvaluation_memLp X Xc hX hc R (by linarith) _)
      (hV z hz) (hlim z hz)) fun k =>
    dirichletCompletedL2Map_exterior_covariance_zero P X Xc hX hc c R ρ ε hR hρ hε hpin
      V hV hmean hU hcov hlim (f n) _ fun w hw hc' =>
        (tsupport_poissonCollarValue_annulus c z ρ (ε/((k : ℝ)+1)) hρ hz
          (poissonCollarDensity ε hε k) (tsupport_poissonCollarDensity_subset ε hε k) hw).1.not_ge
          (mem_closedBall_iff_norm.mp hc')

end DOZZ.Proofs
