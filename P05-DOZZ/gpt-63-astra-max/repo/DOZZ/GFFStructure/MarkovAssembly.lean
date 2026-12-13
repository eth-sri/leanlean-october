/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.HarmonicMoments

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set TopologicalSpace
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Actual Dirichlet circle versions

Interior smooth test limits identify the circle residual in the original L² carrier.
The raw distribution sigma algebra supports a jointly measurable Gaussian version,
and the completed test and circle variables are orthogonal to the harmonic field.
-/

/-- An interior circle and its closed disk stay in the original harmonic disk. -/
theorem interior_circle_closedBall_subset (c x : ℂ) (ρ r : ℝ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) : closedBall x |Real.exp (-r)| ⊆ ball c ρ := by
  intro z hz
  have htri : ‖z-c‖ ≤ ‖z-x‖+‖x-c‖ := by simpa using norm_add_le (z-x) (x-c)
  have hn := mem_closedBall_iff_norm.mp hz
  rw [abs_of_pos (Real.exp_pos _)] at hn
  exact mem_ball_iff_norm.mpr (by linarith)

/-- Actual harmonic L² test integrals converge along interior smooth approximants to an interior circle value. -/
theorem exists_interior_circle_testFn_poisson_integral_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c x : ℂ) (ρ r : ℝ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ)
    (V : Ω → ℂ → ℝ) (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ)) :
    ∃ f : ℕ → TestFn, (∀ᶠ n in atTop, tsupport (f n) ⊆ ball c ρ) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ z : ℂ, f n z) atTop (𝓝 1) ∧
      Tendsto (fun n => poissonTestIntegralL2 P c ρ V hV (f n)) atTop
        (𝓝 (poissonFamilyL2 P c ρ V hV x)) := by
  obtain ⟨b,hxb,hbρ⟩ := exists_between hx
  obtain ⟨d,hbd,hdρ⟩ := exists_between hbρ
  let φ : ContDiffBump c := ⟨b,d,(add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _)).trans hxb,hbd⟩
  let ψ : TestFn := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
  let U := poissonFamilyL2 P c ρ V hV
  let W : ℂ → Lp ℝ 2 P := fun z => ψ z • U z
  have hW := continuous_testFn_smul_on_disk c ρ U hU ψ (φ.tsupport_eq.subset.trans (closedBall_subset_ball hdρ))
  obtain ⟨M,hM⟩ := ψ.hasCompactSupport.smul_right.exists_bound_of_continuous hW
  obtain ⟨f,hs,he,hinner⟩ := exists_circleAnnular_testFn_eventually_interior c x b r hxb
  have hδ : Tendsto (fun n : ℕ => 1/((n : ℝ)+2)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2) using 1
    ext n
    simp only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat]
  have hε : Tendsto (fun n : ℕ => 1/((n : ℝ)+2)^3) atTop (𝓝 0) := by
    simpa using hδ.pow 3
  have hρs n :=
    (support_circleAnnularDensity_subset x r n).trans
      (closedBall_subset_closedBall (by linarith : ‖x‖+2*Real.exp (-r) ≤ ‖x‖+2*Real.exp (-r)+1))
  have ht := tendsto_integral_testFn_smul_of_circleAnnular_approx x r f _ (fun n => by positivity) hε
    (by positivity) (fun n => (subset_tsupport _).trans (hs n)) hρs
    (fun n z => (he n z).le) W hW hM
  have hmean : Real.circleAverage W x (Real.exp (-r)) = U x := by
    /- Samplewise harmonic mean values reproduce the genuine random L² family on every interior circle. -/
    unfold U
    conv_rhs => equals Real.circleAverage (poissonFamilyL2 P c ρ V hV) x (Real.exp (-r)) =>
      symm
      have hsub := interior_circle_closedBall_subset c x ρ r hx
      apply Lp.ext
      filter_upwards [(circleAverage_L2_ae_eq P x (Real.exp (-r)) (Real.exp_pos _).le _ (hU.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable'
        (fun z ω => V ω z) (hVm.comp measurable_swap)
        (fun z hz => poissonFamilyL2_ae_eq P c ρ V hV z
          (hsub (by simpa using sphere_subset_closedBall hz)))),poissonFamilyL2_ae_eq P c ρ V hV x (mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)])),hVh] with ω hav hxv hω
      rw [hav,hxv]
      exact (hω.mono hsub).circleAverage_eq
    apply Real.circleAverage_congr_sphere
    intro z hz
    change φ z • U z = U z
    rw [φ.one_of_mem_closedBall (by
      have hn : ‖z-x‖ = Real.exp (-r) := by simpa using hz
      have htri : ‖z-c‖ ≤ ‖z-x‖+‖x-c‖ := by simpa using norm_add_le (z-x) (x-c)
      exact mem_closedBall_iff_norm.mpr (by linarith)),one_smul]
  rw [hmean] at ht
  refine ⟨f,hinner.mono (fun n hn => hn.trans (ball_subset_ball hbρ.le)),
    tendsto_circleEnergyGap_of_cubic_approx x r f hs he,?_,ht.congr' (by
      filter_upwards [hinner] with n hn
      apply congrArg (fun F : ℂ → Lp ℝ 2 P => ∫ z, F z)
      funext z
      by_cases hz : f n z = 0
      · simp [hz,zero_smul]
      · change f n z • (φ z • U z) = f n z • U z
        rw [φ.one_of_mem_closedBall (ball_subset_closedBall (hn (subset_closure hz))),one_smul])⟩
  let _ := circleMeasure_isProbability x r
  have hmass := tendsto_integral_testFn_mul_of_circleAnnular_approx x r f _ (fun n => by positivity) hε
    (by positivity : 0 < ‖x‖+2*Real.exp (-r)+1) (fun n => (subset_tsupport _).trans (hs n)) hρs
    (fun n z => (he n z).le) (fun _ => 1) continuous_const
  simpa using hmass
/-- Circle residuals in the original random L² space, with the literal exterior pin subtracted. -/
def dirichletCircleResidualL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (c : ℂ) (R ρ : ℝ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (fun ω => V ω z) 2 P)
    (x : ℂ) (r : ℝ) : Lp ℝ 2 P :=
  circleAverageL2 hc (x,r)-poissonFamilyL2 P c ρ V hV x-circleAverageL2 hc (0,-Real.log R)

/-- The circle residual has exactly the literal restoration formula. -/
theorem dirichletCircleResidualL2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (c : ℂ) (R ρ : ℝ) (hR : 0 < R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (x : ℂ) (r : ℝ) (hx : x ∈ ball c ρ) :
    (⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) =ᵐ[P]
      fun ω => Xc ω x r-V ω x+equatorRestorationScalar Xc R hR ω := by
  filter_upwards [circleAverageL2_ae_eq hc (x,r),circleAverageL2_ae_eq hc (0,-Real.log R),
    poissonFamilyL2_ae_eq P c ρ V hV x hx,equatorRestorationScalar_ae_eq_neg_circle X Xc hc R hR,
    Lp.coeFn_sub (circleAverageL2 hc (x,r)) (poissonFamilyL2 P c ρ V hV x),
    Lp.coeFn_sub (circleAverageL2 hc (x,r)-poissonFamilyL2 P c ρ V hV x) _]
    with ω hxc hpin hVx hrest hsub hsub2
  rw [dirichletCircleResidualL2,hsub2,Pi.sub_apply,hsub,Pi.sub_apply,hxc,hVx,hpin,hrest]
  ring

/-- Actual completed Dirichlet test variables converge to the literal interior circle residual. -/
theorem exists_dirichletCompletedL2Map_circle_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ))
    (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) :
    ∃ f : ℕ → TestFn, (∀ᶠ n in atTop, tsupport (f n) ⊆ ball c ρ) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧
      Tendsto (fun n => dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
        (diskTestRestrictionL2 c ρ (f n))) atTop
        (𝓝 (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
  let _ := hX.1
  obtain ⟨f,hf,henergy,hmass,hJ⟩ := exists_interior_circle_testFn_poisson_integral_limit
    P c x ρ r hx V hVm hV hU hVh
  have hres : Tendsto (fun n => dirichletResidualL2 P X Xc hX hc c R ρ (by linarith) V hV (f n)) atTop
      (𝓝 (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
    /- Exterior-pinned tests approach the actual circle minus the same exterior pin. -/
    have tendsto_exteriorPinnedTestL2_circle (hR : 0 < R) (x : ℂ) (r : ℝ) (f : ℕ → TestFn)
        (henergy : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0))
        (hmass : Tendsto (fun n => ∫ z : ℂ, f n z) atTop (𝓝 1)) :
        Tendsto (fun n => exteriorPinnedTestL2 P X Xc hX hc R hR (f n)) atTop
          (𝓝 (circleAverageL2 hc (x,r)-circleAverageL2 hc (0,-Real.log R))) := by
      let _ := hX.1
      have he n : exteriorPinnedTestL2 P X Xc hX hc R hR (f n) =
          (equatorGFF_test_memLp X hX (f n)).toLp (fun ω => X ω (f n))-
            (∫ z : ℂ, f n z) • circleAverageL2 hc (0,-Real.log R) := by
        apply Lp.ext
        filter_upwards [exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR (f n),
          (equatorGFF_test_memLp X hX (f n)).coeFn_toLp,circleAverageL2_ae_eq hc (0,-Real.log R),
          Lp.coeFn_smul (∫ z : ℂ, f n z) (circleAverageL2 hc (0,-Real.log R)),
          Lp.coeFn_sub ((equatorGFF_test_memLp X hX (f n)).toLp (fun ω => X ω (f n)))
            _] with ω hy ht hp hs hsub
        rw [hsub,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,ht,hp,hy]
        unfold exteriorPinnedEvaluation
        ring
      simp_rw [he]
      simpa [circleAverageL2,one_smul] using (tendsto_toLp_of_eLpNorm_sub _
        _ (hc.2.2 x r f henergy)).sub (hmass.smul
        tendsto_const_nhds)
    have ht := (tendsto_exteriorPinnedTestL2_circle (by linarith) x r f henergy hmass).sub hJ
    convert! ht using 2
    symm
    unfold dirichletCircleResidualL2
    abel
  refine ⟨f,hf,henergy,hres.congr' ?_⟩
  filter_upwards [hf] with n hn
  exact (dirichletCompletedL2Map_apply_interior P X Xc hX hc c R ρ ε hR hρ hε hpin
    V hV hmean hU hcov hlim _ hn).symm

/-- Coordinatewise versions of convergent L² variables satisfy the literal raw error contract. -/
theorem tendsto_eLpNorm_sub_of_L2_versions {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : ℕ → Lp ℝ 2 P) (W : Lp ℝ 2 P)
    (u : ℕ → Ω → ℝ) (w : Ω → ℝ)
    (hu : ∀ n, u n =ᵐ[P] ⇑(U n)) (hw : w =ᵐ[P] ⇑W)
    (hlim : Tendsto U atTop (𝓝 W)) :
    Tendsto (fun n => eLpNorm (fun ω => u n ω-w ω) 2 P) atTop (𝓝 0) := by
  have he n : eLpNorm (fun ω => u n ω-w ω) 2 P = eLpNorm (⇑(U n)-⇑W) 2 P := by
    apply eLpNorm_congr_ae
    exact (hu n).sub hw
  simp_rw [he]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U W).mp hlim

/-- The actual Dirichlet distribution admits a joint circle version for its raw evaluation sigma algebra. -/
theorem exists_dirichletDistribution_raw_circle_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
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
      (∀ x r, ‖x-c‖+Real.exp (-r) < ρ → (fun ω => Dc ω x r) =ᵐ[P]
        ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
  let _ := hX.1
  obtain ⟨Y,hy,hym,hyc,hye⟩ := exists_continuous_circleAverage P X Xc hX hc
  let F : Ω → ℂ → ℝ → ℝ := fun ω x r => Y ω x r-V ω x+equatorRestorationScalar Xc R (by linarith) ω
  have hcont : ∀ᵐ ω ∂P, Continuous (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} => F ω p.1.1 p.1.2) := by
    filter_upwards [hyc,hVh] with ω hYω hVω
    have hm : Continuous (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} => p.1.1) :=
      continuous_fst.comp continuous_subtype_val
    exact ((hYω.comp continuous_subtype_val).sub (hVω.2.comp_continuous hm (fun p => mem_ball_iff_norm.mpr (by linarith [p.2,Real.exp_pos (-p.1.2)])))).add continuous_const
  let D := dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU
  let m0 := MeasurableSpace.comap (fun ω => fun f => D ω f) MeasurableSpace.pi
  let : MeasurableSpace Ω := mΩ
  have hFae (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) :
      (fun ω => F ω x r) =ᵐ[P] ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r) := by
    filter_upwards [hye x r,dirichletCircleResidualL2_ae_eq P X Xc hc c R ρ (by linarith) V hV x r (mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)]))]
      with ω hY hC
    unfold F
    rw [hY,hC]
  have hcoord (p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ}) :
      ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] (F · p.1.1 p.1.2) := by
    obtain ⟨f,_hf,_henergy,ht⟩ := exists_dirichletCompletedL2Map_circle_limit P X Xc hX hc c R ρ ε
      hR hρ hε hpin V hV hmean hU hcov hlim hVm (hVh.mono (fun _ h => h.1)) _ _ p.2
    apply exists_raw_distribution_limit_version P D f (F · p.1.1 p.1.2)
      (fun n => dirichletDistribution_apply_memLp P X Xc hX hc c R ρ (by linarith) V hV hU (f n)) ((Lp.memLp (dirichletCircleResidualL2 P X Xc hc c R ρ V hV p.1.1 p.1.2)).ae_eq
        (hFae p.1.1 p.1.2 p.2).symm)
    exact tendsto_eLpNorm_sub_of_L2_versions P _ _ _ _
      (fun n => dirichletDistribution_apply_ae_eq P X Xc hX hc c R ρ (by linarith) V hV hU (f n))
      (hFae p.1.1 p.1.2 p.2) ht
  obtain ⟨Dc,hDcm,hDce⟩ := exists_raw_joint_circle_modification P m0 c ρ F hcont hcoord
  refine ⟨Dc,hDcm,fun x r hx => ?_⟩
  have he : (Dc · x r) =ᵐ[P] (F · x r) :=
    hDce.mono (fun ω hω => hω x r hx)
  exact he.trans (hFae x r hx)

/-- Interior circle residuals are centered on the original probability space. -/
theorem dirichletCircleResidualL2_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (c : ℂ) (R ρ : ℝ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (x : ℂ) (r : ℝ) (hx : x ∈ ball c ρ) :
    (∫ ω, dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r ω ∂P) = 0 := by
  let _ := hX.1
  have hcircle p := integral_congr_ae (circleAverageL2_ae_eq hc p) ▸ (circleAverage_isGaussianProcess P X Xc hX hc).2 p.1 p.2
  have hv := integral_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV x hx) ▸ hmean x hx
  have integral_sub_L2 (U W : Lp ℝ 2 P) : (∫ ω, (U-W) ω ∂P) = (∫ ω, U ω ∂P)-(∫ ω, W ω ∂P) := by
    rw [integral_congr_ae (Lp.coeFn_sub U W)]
    exact integral_sub (Lp.memLp U |>.integrable (by norm_num)) (Lp.memLp W |>.integrable (by norm_num))
  rw [dirichletCircleResidualL2,integral_sub_L2,integral_sub_L2,hcircle,hcircle,hv,sub_self,sub_self]

/-- Circle residuals are jointly Gaussian at all interior circle parameters. -/
theorem dirichletCircleResidualL2_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R hR ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0)) :
    IsGaussianProcess (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} =>
      ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV p.1.1 p.1.2)) P := by
  let _ := hX.1
  exact isGaussianProcess_of_mem_gaussianHilbertSpan (gffStructureL2Family_isGaussianProcess X Xc hX hc)
    _ (fun p => by
        apply Submodule.sub_mem
        · apply Submodule.sub_mem
          · exact mem_gaussianHilbertSpan _ (Sum.inl (p.1.1,p.1.2))
          · exact poissonFamilyL2_mem_original_gaussianHilbertSpan P X Xc hX hc c R ρ ε hR hρ hε V hV hlim p.1.1
        · exact mem_gaussianHilbertSpan _ (Sum.inl (0,-Real.log R)))

/-- Every interior circle residual is orthogonal to all harmonic point variables. -/
theorem dirichletCircleResidualL2_poisson_covariance_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ))
    (x : ℂ) (r : ℝ) (hx : ‖x-c‖+Real.exp (-r) < ρ) (z : ℂ) (hz : z ∈ ball c ρ) :
    covariance (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)
      (poissonFamilyL2 P c ρ V hV z) P = 0 := by
  /- Every actual completed test is orthogonal to every interior harmonic point. -/
  have dirichletCompletedL2Map_poisson_covariance_zero (f : TestFn) (z : ℂ) (hz : z ∈ ball c ρ) :
      covariance (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
        (diskTestRestrictionL2 c ρ f)) (poissonFamilyL2 P c ρ V hV z) P = 0 := by
    let _ := hX.1
    rw [poissonFamilyL2,dite_eq_left hz]
    apply covariance_L2_limit_right_eq_zero P _ _
      (fun k => exteriorPinnedTestL2 P X Xc hX hc R (by linarith)
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k))
    · exact tendsto_toLp_of_eLpNorm_sub
        _ _ (hlim z hz)
    · intro k
      apply dirichletCompletedL2Map_exterior_covariance_zero P X Xc hX hc c R ρ ε hR hρ hε hpin
        V hV hmean hU hcov hlim f
      intro w hw hc'
      exact (tsupport_poissonCollarValue_annulus c z ρ (ε/(k+1)) hρ hz
        (poissonCollarDensity ε hε k) (tsupport_poissonCollarDensity_subset ε hε k) hw).1.not_ge (mem_closedBall_iff_norm.mp hc')
  let _ := hX.1
  obtain ⟨f,_hf,_henergy,ht⟩ := exists_dirichletCompletedL2Map_circle_limit P X Xc hX hc c R ρ ε
    hR hρ hε hpin V hV hmean hU hcov hlim hVm hVh x r hx
  rw [covariance_comm]
  apply covariance_L2_limit_right_eq_zero P _ _
    (fun n => dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
      (diskTestRestrictionL2 c ρ (f n))) ht
  intro n
  rw [covariance_comm]
  exact dirichletCompletedL2Map_poisson_covariance_zero _ z hz

end DOZZ.Proofs

section

/-!
# Exterior-pinned finite Markov assembly

Harmonic means and exterior pin cancellation identify literal Dirichlet circle Green
covariances. The supported original-space distributions assemble into independent finite
Dirichlet blocks and a harmonic complement, with one common test event, raw circle
versions and an explicit positive uniform bound preceding every realization and center.
-/

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set _root_.Metric
open scoped Topology _root_.ENNReal _root_.NNReal
universe u
namespace DOZZ.Proofs

/-- Conjugation makes the regular Green numerator symmetric. -/
theorem norm_diskGreen_numerator_comm (c z w : ℂ) (ρ : ℝ) :
    ‖ρ^2-(z-c)*star (w-c)‖ = ‖ρ^2-(w-c)*star (z-c)‖ := by
  conv_rhs => arg 1; equals star (ρ^2-(z-c)*star (w-c)) =>
    simp only [Complex.star_def,map_sub,map_pow,map_mul,Complex.conj_conj,Complex.conj_ofReal]
    ring
  rw [norm_star]

/-- The regular logarithm has its harmonic mean value on every strict interior circle. -/
theorem integral_diskGreen_regular_circle (c x w : ℂ) (ρ r : ℝ) (hρ : 0 < ρ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) (hw : w ∈ ball c ρ) :
    (∫ z, Real.log ‖ρ^2-(z-c)*star (w-c)‖ ∂circleMeasure x r) =
      Real.log ‖ρ^2-(x-c)*star (w-c)‖ := by
  rw [integral_circleMeasure_eq_circleAverage x r _ (by fun_prop)]
  exact ((harmonicOnNhd_diskGreen_regular c w ρ hρ hw).mono
    ((interior_circle_closedBall_subset c x ρ r hx).trans ball_subset_closedBall)).circleAverage_eq

/-- The regular logarithm is integrable on any strict interior circle. -/
theorem integrable_diskGreen_regular_circle (c x w : ℂ) (ρ r : ℝ) (hρ : 0 < ρ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) (hw : w ∈ ball c ρ) :
    Integrable (fun z => Real.log ‖ρ^2-(z-c)*star (w-c)‖) (circleMeasure x r) := by
  apply integrable_circleMeasure_of_circleIntegrable x r (by fun_prop)
  exact ((harmonicOnNhd_diskGreen_regular c w ρ hρ hw).continuousOn.mono ((sphere_subset_closedBall.trans (interior_circle_closedBall_subset c x ρ r hx)).trans ball_subset_closedBall)).circleIntegrable'

/-- Interior circle measures stay inside the original disk. -/
theorem ae_mem_ball_of_interior_circle (c x : ℂ) (ρ r : ℝ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) : ∀ᵐ z ∂circleMeasure x r, z ∈ ball c ρ := by
  filter_upwards [ae_mem_sphere_circleMeasure x r] with z hz
  exact interior_circle_closedBall_subset c x ρ r hx
    (by simpa using sphere_subset_closedBall hz)

/-- The literal double-circle Green integral separates its regular and singular parts. -/
theorem integral_integral_diskGreenKernel (c x y : ℂ) (ρ r s : ℝ) (hρ : 0 < ρ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) (hy : ‖y-c‖+Real.exp (-s) < ρ) :
    (∫ v, ∫ w, diskGreenKernel c ρ hρ v w ∂circleMeasure y s ∂circleMeasure x r) =
      Real.log ‖ρ^2-(x-c)*star (y-c)‖-Real.log ρ-
        (∫ v, Real.log (max (Real.exp (-s)) ‖y-v‖) ∂circleMeasure x r) := by
  let _ := circleMeasure_isProbability x r
  have hys : y ∈ ball c ρ := mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-s)])
  have he : (fun v => ∫ w, diskGreenKernel c ρ hρ v w ∂circleMeasure y s) =ᵐ[circleMeasure x r]
      fun v => Real.log ‖ρ^2-(v-c)*star (y-c)‖-Real.log ρ-
        Real.log (max (Real.exp (-s)) ‖y-v‖) := by
    filter_upwards [ae_mem_ball_of_interior_circle c x ρ r hx] with v hv
    /- A Green circle section is its regular harmonic mean minus the logarithmic circle potential. -/
    let _ := circleMeasure_isProbability y s
    let _ := circleMeasure_noAtoms y s
    have he : (diskGreenKernel c ρ hρ v) =ᵐ[circleMeasure y s]
        fun z => Real.log ‖ρ^2-(z-c)*star (v-c)‖-Real.log ρ-Real.log ‖v-z‖ := by
      filter_upwards [ae_mem_ball_of_interior_circle c y ρ s hy,(circleMeasure y s).ae_ne v] with z hz hzw
      rw [diskGreenKernel_eq_log_parts c v z ρ hρ hv hz hzw.symm,
        norm_diskGreen_numerator_comm c v z ρ]
    have hi := integrable_diskGreen_regular_circle c y v ρ s hρ hy hv
    have hl := integrable_log_norm_sub_circleMeasure y v s
    simp [norm_sub_rev] at hl
    have hsub := integral_sub (hi.sub (integrable_const (Real.log ρ))) hl
    have hsub2 := integral_sub hi (integrable_const (Real.log ρ))
    simp only [Pi.sub_apply] at hsub hsub2
    rw [integral_congr_ae he,hsub,hsub2,integral_const,probReal_univ,one_smul,
      integral_diskGreen_regular_circle c y v ρ s hρ hy hv,
      integral_log_norm_rev_sub_circleMeasure,norm_diskGreen_numerator_comm c y v ρ]
  have hi := integrable_diskGreen_regular_circle c x y ρ r hρ hx hys
  have hlog : Continuous (fun v => Real.log (max (Real.exp (-s)) ‖y-v‖)) :=
    (continuous_const.max (continuous_const.sub continuous_id).norm).log
      (fun _ => ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _)))
  have hsub := integral_sub (hi.sub (integrable_const (Real.log ρ))) (integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable')
  have hsub2 := integral_sub hi (integrable_const (Real.log ρ))
  simp only [Pi.sub_apply] at hsub hsub2
  rw [integral_congr_ae he,hsub,hsub2,integral_const,probReal_univ,one_smul,
    integral_diskGreen_regular_circle c x y ρ r hρ hx hys]

/-- Circle points in an interior disk also lie inside its exterior pin. -/
theorem interior_circle_norm_le_pin (c x : ℂ) (R ρ r : ℝ)
    (hpin : ‖c‖+ρ ≤ R) (hx : ‖x-c‖+Real.exp (-r) < ρ) :
    ∀ᵐ z ∂circleMeasure x r, ‖z‖ ≤ R := by
  filter_upwards [ae_mem_ball_of_interior_circle c x ρ r hx] with z hz
  trans ‖z-c‖+‖c‖
  · refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring
  linarith [mem_ball_iff_norm.mp hz]

/-- The covariance with the exterior pin is precisely the regular equator term. -/
theorem circleAverage_pin_covariance_interior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c x : ℂ) (R ρ r : ℝ) (hR : 1 < R) (hpin : ‖c‖+ρ ≤ R)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) :
    covariance (circleAverageL2 hc (x,r)) (circleAverageL2 hc (0,-Real.log R)) P =
      ∫ z, Real.log (normPlus z) ∂circleMeasure x r := by
  rw [covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
    circleAverage_covariance_integral P X Xc hX hc]
  apply integral_congr_ae
  filter_upwards [interior_circle_norm_le_pin c x R ρ r hpin hx] with z hz
  rw [integral_gffKernel_exterior_origin R hR,max_eq_left hz]
  ring

/-- Orthogonal residuals subtract only the regular harmonic covariance. -/
theorem covariance_L2_orthogonal_residuals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B U V : Lp ℝ 2 P)
    (hAV : covariance (⇑(A-U)) V P = 0) (hBU : covariance (⇑(B-V)) U P = 0) :
    covariance (⇑(A-U)) (⇑(B-V)) P = covariance A B P-covariance U V P := by
  rw [covariance_L2_sub_left] at hBU
  rw [covariance_L2_sub_right, covariance_L2_sub_left, show covariance U B P = covariance U V P by
    rw [covariance_comm,covariance_comm U V]
    exact sub_eq_zero.mp hBU,
    hAV]
  ring

/-- The actual Dirichlet circle residual has the exact double-circle Green covariance. -/
theorem dirichletCircleResidualL2_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ))
    (x y : ℂ) (r s : ℝ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) (hy : ‖y-c‖+Real.exp (-s) < ρ) :
    covariance (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)
      (dirichletCircleResidualL2 P X Xc hc c R ρ V hV y s) P =
      ∫ v, ∫ w, diskGreenKernel c ρ hρ v w ∂circleMeasure y s ∂circleMeasure x r := by
  /- The actual pinned circle covariance cancels both equator regular terms. -/
  have pinnedCircleL2_covariance_interior :
      covariance (⇑(circleAverageL2 hc (x,r)-circleAverageL2 hc (0,-Real.log R)))
        (⇑(circleAverageL2 hc (y,s)-circleAverageL2 hc (0,-Real.log R))) P =
        Real.log R-(∫ z, Real.log (max (Real.exp (-s)) ‖y-z‖) ∂circleMeasure x r) := by
    let _ := hX.1
    rw [covariance_L2_sub_left, covariance_L2_sub_right, covariance_L2_sub_right]
    conv_lhs => lhs; lhs; rw [covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
      circleAverage_covariance_integral P X Xc hX hc,integral_integral_gffKernel_eq_logmax]
    rw [circleAverage_pin_covariance_interior P X Xc hX hc c x R ρ r hR hpin hx,
      (covariance_comm _ _).trans (circleAverage_pin_covariance_interior P X Xc hX hc c y R ρ s hR hpin hy),
      covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
      circleAverage_covariance_self X Xc hX hc, circleSelfEnergy_exterior_origin R hR]
    ring
  let _ := hX.1
  have hxs : x ∈ ball c ρ := mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)])
  have hys : y ∈ ball c ρ := mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-s)])
  have hsub (z : ℂ) (t : ℝ) : dirichletCircleResidualL2 P X Xc hc c R ρ V hV z t =
      (circleAverageL2 hc (z,t)-circleAverageL2 hc (0,-Real.log R))-poissonFamilyL2 P c ρ V hV z := by
    unfold dirichletCircleResidualL2
    abel
  have hxU := dirichletCircleResidualL2_poisson_covariance_zero P X Xc hX hc c R ρ ε hR hρ hε hpin
    V hV hmean hU hcov hlim hVm hVh x r hx y hys
  have hyU := dirichletCircleResidualL2_poisson_covariance_zero P X Xc hX hc c R ρ ε hR hρ hε hpin
    V hV hmean hU hcov hlim hVm hVh y s hy x hxs
  rw [hsub] at hxU hyU
  rw [hsub,hsub,covariance_L2_orthogonal_residuals P _ _ _ _ hxU hyU,
    pinnedCircleL2_covariance_interior,
    covariance_congr_ae (poissonFamilyL2_ae_eq P c ρ V hV x hxs) (poissonFamilyL2_ae_eq P c ρ V hV y hys),
    hcov x y hxs hys,integral_integral_diskGreenKernel c x y ρ r s hρ hx hy]
  ring

/-- The actual raw distribution sigma algebra supports every Dirichlet circle clause of
`DOZZ.exists_exteriorPinned_markov_uniform`. -/
theorem exists_dirichletDistribution_circle_green {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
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
      (∀ x r, ‖x-c‖+Real.exp (-r) < ρ → MemLp (Dc · x r) 2 P ∧
        (∫ ω, Dc ω x r ∂P) = 0 ∧
        (Xc · x r) =ᵐ[P] fun ω => Dc ω x r+V ω x-equatorRestorationScalar Xc R (by linarith) ω) ∧
      (∀ x y r s, ‖x-c‖+Real.exp (-r) < ρ → ‖y-c‖+Real.exp (-s) < ρ →
        covariance (Dc · x r) (Dc · y s) P =
          ∫ v, ∫ w, diskGreenKernel c ρ hρ v w ∂circleMeasure y s ∂circleMeasure x r) := by
  /- Actual raw-sigma Dirichlet circle versions retain Gaussianity, centering and the literal restored split. -/
  have exists_dirichletDistribution_circle_gaussian_split :
      ∃ Dc : Ω → ℂ → ℝ → ℝ,
        Measurable[(MeasurableSpace.comap
          (fun ω => fun f : TestFn => dirichletDistribution P X Xc hX hc c R ρ (by linarith) V hV hU ω f)
          MeasurableSpace.pi).prod inferInstance] (fun p : Ω × (ℂ × ℝ) => Dc p.1 p.2.1 p.2.2) ∧
        IsGaussianProcess (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} => fun ω => Dc ω p.1.1 p.1.2) P ∧
        (∀ x r, ‖x-c‖+Real.exp (-r) < ρ → MemLp (Dc · x r) 2 P ∧
          (∫ ω, Dc ω x r ∂P) = 0 ∧
          (Xc · x r) =ᵐ[P] fun ω => Dc ω x r+V ω x-equatorRestorationScalar Xc R (by linarith) ω) ∧
        (∀ x r, ‖x-c‖+Real.exp (-r) < ρ → (fun ω => Dc ω x r) =ᵐ[P]
          ⇑(dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)) := by
    obtain ⟨Dc,hDcm,hDce⟩ := exists_dirichletDistribution_raw_circle_version P X Xc hX hc c R ρ ε
      hR hρ hε hpin V hV hmean hU hcov hlim hVm hVh
    refine ⟨Dc,hDcm,?_,?_,hDce⟩
    · exact (dirichletCircleResidualL2_isGaussianProcess P X Xc hX hc c R ρ ε (by linarith) hρ hε V hV hlim).congr
        (fun p => (hDce p.1.1 p.1.2 p.2).symm)
    · intro x r hx
      have hx' : x ∈ ball c ρ := mem_ball_iff_norm.mpr (by linarith [Real.exp_pos (-r)])
      refine ⟨(Lp.memLp (dirichletCircleResidualL2 P X Xc hc c R ρ V hV x r)).ae_eq (hDce x r hx).symm,?_,?_⟩
      · exact integral_congr_ae (hDce x r hx) ▸ dirichletCircleResidualL2_integral_zero P X Xc hX hc c R ρ V hV hmean x r hx'
      · filter_upwards [hDce x r hx,dirichletCircleResidualL2_ae_eq P X Xc hc c R ρ (by linarith) V hV x r hx']
          with ω hDc hC
        rw [hDc,hC]
        ring
  obtain ⟨Dc,hDcm,hDcg,hDc,hDce⟩ := exists_dirichletDistribution_circle_gaussian_split
  refine ⟨Dc,hDcm,hDcg,hDc,?_⟩
  intro x y r s hx hy
  exact covariance_congr_ae (hDce x r hx) (hDce y s hy) ▸ dirichletCircleResidualL2_covariance P X Xc hX hc c R ρ ε hR hρ hε hpin
    V hV hmean hU hcov hlim hVm (hVh.mono (fun ω hω => hω.1)) x y r s hx hy

/-- The actual harmonic L² family is continuous on its open disk. -/
theorem continuousOn_poissonFamilyL2_of_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (R ρ : ℝ) (hρ : 0 < ρ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖) :
    ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_poisson_gaussian_toLp P c R ρ hρ
    (fun z : {z : ℂ // z ∈ ball c ρ} => fun ω => V ω z.1)
    (fun z => hV z.1 z.2) (fun z => hmean z.1 z.2)
    (fun z w => hcov z.1 w.1 z.2 w.2) using 1
  funext z
  change (if hz : z.1 ∈ ball c ρ then (hV _ hz).toLp (V · z.1) else 0) = _
  simp

/-- Supported versions assemble the jointly Gaussian complement and mutually independent blocks. -/
theorem finiteMarkovComplement_gaussian_independence {Ω I : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R)
    (Z : I → Lp ℝ 2 P) (hZ : IsGaussianProcess (fun i => ⇑(Z i)) P)
    (D : Fin n → Ω → Distr) (T : Fin n → TestFn → Lp ℝ 2 P)
    (hD : ∀ i (f : TestFn), (D i · f) =ᵐ[P] ⇑(T i f))
    (hYspan : ∀ f, exteriorPinnedTestL2 P X Xc hX hc R hR f ∈ gaussianHilbertSpan Z)
    (hTspan : ∀ i f, T i f ∈ gaussianHilbertSpan Z)
    (hself : ∀ i f g, covariance (T i f) (exteriorPinnedTestL2 P X Xc hX hc R hR g) P = covariance (T i f) (T i g) P)
    (hcross : ∀ i j, i ≠ j → ∀ f g, covariance (T i f) (T j g) P = 0) :
    IsGaussianProcess (fun f => (finiteMarkovComplement X Xc R hR D · f)) P ∧
      iIndepFun (fun j => fun ω => fun f : TestFn =>
        match j with | none => finiteMarkovComplement X Xc R hR D ω f | some i => D i ω f) P := by
  let _ := hX.1
  let Y := exteriorPinnedTestL2 P X Xc hX hc R hR
  let U : Option (Fin n) → TestFn → Ω → ℝ := fun j f ω =>
    match j with | none => finiteMarkovComplement X Xc R hR D ω f | some i => D i ω f
  /- All finite Dirichlet blocks and their global complement retain joint Gaussianity in a shared span. -/
  have hG :
      IsGaussianProcess (fun p : (_j : Option (Fin n)) × TestFn => ⇑(finiteMarkovTestL2Family P Y T p.1 p.2)) P := by
    apply isGaussianProcess_of_mem_gaussianHilbertSpan hZ
    intro p
    cases p.1 with
    | none => exact Submodule.sub_mem _ (hYspan _) (Submodule.sum_mem _ (fun i _ => hTspan i _))
    | some i => exact hTspan i _
  have hU : ∀ j f, U j f =ᵐ[P] ⇑(finiteMarkovTestL2Family P Y T j f) := by
    intro j f
    cases j with
    | none => change (fun ω => finiteMarkovComplement X Xc R hR D ω f) =ᵐ[P]
                ⇑(exteriorPinnedTestL2 P X Xc hX hc R hR f-∑ i, T i f)
              filter_upwards [(ae_all_iff.mpr (hD · f)),exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f,
                Lp.coeFn_fun_finsetSum Finset.univ (fun i => T i f),
                Lp.coeFn_sub (exteriorPinnedTestL2 P X Xc hX hc R hR f) _] with ω hd hy hs hsub
              rw [finiteMarkovComplement_apply,hsub,Pi.sub_apply,hs]
              simp [hd,hy]
    | some i => exact hD i f
  exact ⟨(finiteMarkovVersion_isGaussianProcess P Y T U hG hU).comp_right (fun f => ⟨none,f⟩),
    finiteMarkovVersion_iIndepFun P Y T U hG hU hself hcross⟩

/-- Flattened Dirichlet process independence gives the literal nested finite family. -/
theorem IndepFun.dirichlet_curry {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J] {n : ℕ}
    {P : Measure Ω} {D : Fin n → Ω → Distr} {V : Ω → J}
    (h : IndepFun (fun ω (p : Fin n × TestFn) => D p.1 ω p.2) V P) :
    IndepFun (fun ω => fun i => fun f : TestFn => D i ω f) V P := by
  exact h.comp (Measurable.of_eval (fun i => Measurable.of_eval (fun f => measurable_pi_apply (i,f)))) measurable_id
/-- Exterior-pin Markov decomposition with all-order uniform harmonic moments, for the separated
two-insertion joint tail [KRV, Lemma 7.3] (erratum K9, see docs/ERRATA-AND-DEVIATIONS.md). For this
application take `n = 2`, `ρ = 5/4`, `a = 1` and a fixed positive separation margin. The bound
precedes every realization and center choice. Neither the pin scalar nor the exterior field of `X`
is asserted independent. The circle-cutoff conjuncts (with a `σ(Dᵢ) ⊗ Borel`-measurable version
`Dc`) are the form needed for that tail estimate; the test-level conjuncts alone do not reach it. -/
theorem _root_.DOZZ.exists_exteriorPinned_markov_uniform
    (n : ℕ) (R ρ a δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ)
    (haρ : a < ρ) (hδ : 0 < δ) :
    ∃ C : ℝ → ℝ, (∀ l, 0 < l → 0 < C l) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ),
      IsEquatorGFF P X → IsCircleAverage P X Xc →
    ∀ c : Fin n → ℂ,
      (∀ i, ‖c i‖ + ρ + δ ≤ R) →
      (∀ i j, i ≠ j → 2 * ρ + δ ≤ dist (c i) (c j)) →
    ∃ (D : Fin n → Ω → Distr) (H : Ω → Distr)
      (Hi : Fin n → Ω → ℂ → ℝ) (Dc : Fin n → Ω → ℂ → ℝ → ℝ) (ε : ℝ) (q : ℕ → ℝ → ℝ)
      (p : Fin n → ℂ → ℕ → TestFn),
      0 < ε ∧ ε < δ / 2 ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (q k) ∧ HasCompactSupport (q k) ∧
        tsupport (q k) ⊆ Ioo 0 (ε / (k + 1)) ∧
        (∀ t, 0 ≤ q k t) ∧ (∫ t : ℝ, q k t) = 1) ∧
      (∀ i z (hz : z ∈ ball (c i) ρ), ∀ k,
        (∀ w, p i z k w = poissonCollarValue (c i) z ρ hρ hz (q k) w) ∧
        tsupport (p i z k) ⊆ (⋃ j, ball (c j) ρ)ᶜ) ∧
      (∀ i z, z ∈ ball (c i) ρ →
        Tendsto (fun k => eLpNorm
          (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω (p i z k) - Hi i ω z) 2 P)
          atTop (𝓝 0)) ∧
      (∀ i, IsGaussianProcess (fun f => (D i · f)) P ∧
        (∀ f : TestFn, Measurable (fun ω => D i ω f) ∧
          MemLp (fun ω => D i ω f) 2 P ∧ (∫ ω, D i ω f ∂P) = 0) ∧
        (∀ f g : TestFn, covariance (fun ω => D i ω f) (fun ω => D i ω g) P =
          diskGreenCovariance (c i) ρ hρ f g)) ∧
      IsGaussianProcess (fun f => (H · f)) P ∧
      (∀ f : TestFn, Measurable (fun ω => H ω f) ∧
        MemLp (fun ω => H ω f) 2 P ∧ (∫ ω, H ω f ∂P) = 0) ∧
      (∀ i, Measurable (fun w : Ω × ℂ => Hi i w.1 w.2)) ∧
      (∀ i z, z ∈ ball (c i) ρ →
        MemLp (Hi i · z) 2 P ∧ (∫ ω, Hi i ω z ∂P) = 0) ∧
      (∀ i z w, z ∈ ball (c i) ρ → w ∈ ball (c i) ρ →
        covariance (Hi i · z) (Hi i · w) P =
          Real.log R + Real.log ρ -
            Real.log ‖ρ ^ 2 - (z - c i) * star (w - c i)‖) ∧
      (∀ᵐ ω ∂P,
        (∀ f : TestFn, exteriorPinnedEvaluation X Xc R (by linarith) ω f =
          (∑ i, D i ω f) + H ω f) ∧
          (∀ f : TestFn, X ω f = (∑ i, D i ω f) + H ω f -
          equatorRestorationScalar Xc R (by linarith) ω * (∫ z : ℂ, f z)) ∧
        (∀ i, InnerProductSpace.HarmonicOnNhd (Hi i ω) (ball (c i) ρ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Hi i ω) (ball (c i) ρ)) ∧
        (∀ i (f : TestFn), tsupport f ⊆ ball (c i) ρ →
          H ω f = (∫ z : ℂ, f z * Hi i ω z)) ∧
        (∀ i (f : TestFn), tsupport f ⊆ (closedBall (c i) ρ)ᶜ → D i ω f = 0)) ∧
      iIndepFun (fun j => fun ω => fun f : TestFn =>
        match j with | none => H ω f | some i => D i ω f) P ∧
      IndepFun (fun ω => fun i => fun f => D i ω f)
        (fun ω => fun f : {f : TestFn // tsupport f ⊆ (⋃ i, ball (c i) ρ)ᶜ} =>
          exteriorPinnedEvaluation X Xc R (by linarith) ω f.val) P ∧
      (∀ i l, 0 < l →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (l *
            |equatorRestorationScalar Xc R (by linarith) ω|)) *
          ⨆ z ∈ closedBall (c i) a, ENNReal.ofReal (Real.exp (l * |Hi i ω z|)) ∂P
          ≤ ENNReal.ofReal (C l)) ∧
      -- Circle cutoffs of each Dirichlet field, radius `e^{-r}` as in `IsCircleAverage`.
      (∀ i, Measurable[(MeasurableSpace.comap (fun ω => fun f => D i ω f)
          MeasurableSpace.pi).prod inferInstance]
        (fun w : Ω × (ℂ × ℝ) => Dc i w.1 w.2.1 w.2.2)) ∧
      (∀ i, IsGaussianProcess (fun p : {p : ℂ × ℝ // ‖p.1 - c i‖ + Real.exp (-p.2) < ρ} =>
        fun ω => Dc i ω p.1.1 p.1.2) P) ∧
      (∀ i (x : ℂ) (r : ℝ), ‖x - c i‖ + Real.exp (-r) < ρ →
        MemLp (Dc i · x r) 2 P ∧ (∫ ω, Dc i ω x r ∂P) = 0 ∧
        (Xc · x r) =ᵐ[P] fun ω =>
          Dc i ω x r + Hi i ω x - equatorRestorationScalar Xc R (by linarith) ω) ∧
      (∀ i (x y : ℂ) (r s : ℝ), ‖x - c i‖ + Real.exp (-r) < ρ →
        ‖y - c i‖ + Real.exp (-s) < ρ →
        covariance (Dc i · x r) (Dc i · y s) P =
          ∫ v, ∫ w, diskGreenKernel (c i) ρ hρ v w ∂circleMeasure y s ∂circleMeasure x r) := by
  classical
  refine ⟨exteriorPinnedHarmonicMomentBound R ρ a,
    fun l _ => harmonicMomentBound_pos _ _ _ _ _ (harmonicMomentRadius_bounds ρ a hρ haρ).1
      (harmonicMomentRadius_bounds ρ a hρ haρ).2.1,?_⟩
  intro Ω _ P X Xc hX hc c hmargin hsep
  let _ := hX.1
  let ε : ℝ := δ/4
  have hε : 0 < ε := by positivity
  have hεδ2 : ε < δ/2 := by dsimp only [ε]; linarith
  have hεδ : ε < δ := by linarith
  have hRp : 0 < R := by linarith
  have hpin i : ‖c i‖+ρ ≤ R := by linarith [hmargin i]
  have hfamily i := exists_exteriorPinned_harmonic_poisson_family P X Xc hX hc (c i) R ρ ε δ
    hR hρ hε hεδ (hmargin i)
  choose Hi hHim hHih hHiG hHi hHicov using hfamily
  have hHimem i z hz := (hHi i z hz).1
  have hHimean i z hz := (hHi i z hz).2.1
  have hHilim i z hz := (hHi i z hz).2.2
  have hUc i := continuousOn_poissonFamilyL2_of_covariance P (c i) R ρ hρ
    (Hi i) (hHimem i) (hHimean i) (hHicov i)
  let T (i : Fin n) (f : TestFn) :=
    dirichletCompletedL2Map P X Xc hX hc (c i) R ρ hRp (Hi i) (hHimem i) (hUc i)
      (diskTestRestrictionL2 (c i) ρ f)
  let D (i : Fin n) :=
    dirichletDistribution P X Xc hX hc (c i) R ρ hRp (Hi i) (hHimem i) (hUc i)
  have hDversion i f :=
    dirichletDistribution_apply_ae_eq P X Xc hX hc (c i) R ρ hRp (Hi i) (hHimem i) (hUc i) f
  /- Every actual supported Dirichlet test evaluation is measurable. -/
  have hDm i f :=
    measurable_completedDiskDistribution_apply P (c i) ρ (dirichletCompletedL2Map P X Xc hX hc (c i) R ρ hRp (Hi i) (hHimem i) (hUc i)) f
  have hDmem i f :=
    dirichletDistribution_apply_memLp P X Xc hX hc (c i) R ρ hRp (Hi i) (hHimem i) (hUc i) f
  have hDmean i f :=
    dirichletDistribution_apply_integral_zero P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i) f
  have hDcov i f g :=
    dirichletDistribution_covariance P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i) f g
  have hDG i :=
    dirichletDistribution_isGaussianProcess P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i)
  have hTspan i f : T i f ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) :=
    dirichletCompletedL2Map_mem_original_gaussianHilbertSpan P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i) _
  have hself i f g : covariance (T i f) (exteriorPinnedTestL2 P X Xc hX hc R hRp g) P = covariance (T i f) (T i g) P := by
    rw [dirichletCompletedL2Map_test_covariance P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
        (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i),
      dirichletCompletedL2Map_covariance P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
        (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i)]
  have hcross i j (hij : i ≠ j) f g :=
    dirichletCompletedL2Map_separated_covariance_zero P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i)
      (c j) (hpin j) δ hδ hεδ (hsep i j hij)
      (Hi j) (hHimem j) (hHimean j) (hUc j) (hHicov j) (hHilim j) f g
  obtain ⟨hHG,hblocks⟩ := finiteMarkovComplement_gaussian_independence P X Xc hX hc R hRp
    _ (gffStructureL2Family_isGaussianProcess X Xc hX hc)
    D T hDversion (exteriorPinnedTestL2_mem_original_gaussianHilbertSpan P X Xc hX hc R hRp)
    hTspan hself hcross
  let E := {f : TestFn // tsupport f ⊆ (⋃ i, ball (c i) ρ)ᶜ}
  have hDYzero i f (g : E) : covariance (T i f) (exteriorPinnedTestL2 P X Xc hX hc R hRp g.1) P = 0 := by
    rw [dirichletCompletedL2Map_test_covariance P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i)]
    exact diskGreenCovariance_eq_zero_of_exterior_union c ρ hρ i f _ g.2
  /- One event makes the actual supported Dirichlet distribution vanish on every exterior test. -/
  have hDext i :=
    ae_completedDiskDistribution_exterior_tests_zero P (c i) ρ (dirichletCompletedL2Map P X Xc hX hc (c i) R ρ hRp (Hi i) (hHimem i) (hUc i))
  have hlocal i :=
    ae_dirichletDistribution_interior_harmonic_agreement P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
      (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i) (hHim i)
      ((hHih i).mono (fun ω hω => hω.2.continuousOn))
  have hcircle i := exists_dirichletDistribution_circle_green P X Xc hX hc (c i) R ρ ε hR hρ hε (hpin i)
    (Hi i) (hHimem i) (hHimean i) (hUc i) (hHicov i) (hHilim i) (hHim i)
    ((hHih i).mono (fun ω hω => ⟨hω.1,hω.2.continuousOn⟩))
  choose Dc hDcm hDcG hDc hDccov using hcircle
  let p (i : Fin n) (z : ℂ) (k : ℕ) :=
    if hz : z ∈ ball (c i) ρ then canonicalPoissonCollarTest _ z ρ ε hρ hε hz k else 0
  have hp i z (hz : z ∈ ball (c i) ρ) k : p i z k = canonicalPoissonCollarTest _ z ρ ε hρ hε hz k := by
    simp only [p,dite_eq_left hz]
  refine ⟨D,finiteMarkovComplement X Xc R hRp D,Hi,Dc,ε,poissonCollarDensity ε hε,p,hε,hεδ2,?_,?_,?_,?_,hHG,?_,hHim,?_,hHicov,?_,hblocks,(by
    apply IndepFun.dirichlet_curry
    exact finiteDirichletVersion_indep_pinned P (gffStructureL2Family X Xc hX hc)
      (gffStructureL2Family_isGaussianProcess X Xc hX hc) T
      (fun g : E => exteriorPinnedTestL2 P X Xc hX hc R hRp g.1) hTspan
      (fun g => exteriorPinnedTestL2_mem_original_gaussianHilbertSpan P X Xc hX hc R hRp g.1)
      (fun i f ω => D i ω f) (fun g ω => exteriorPinnedEvaluation X Xc R hRp ω g.1)
      hDversion (fun g => (exteriorPinnedTestL2_ae_eq P X Xc hX hc R hRp g.1).symm) hDYzero),?_,hDcm,hDcG,hDc,hDccov⟩
  · intro k
    exact ⟨poissonCollarDensity_contDiff ε hε k,poissonCollarDensity_hasCompactSupport ε hε k,
      tsupport_poissonCollarDensity_subset ε hε k,poissonCollarDensity_nonneg ε hε k,
      integral_poissonCollarDensity ε hε k⟩
  · intro i z hz k
    rw [hp i z hz k]
    refine ⟨fun w => rfl,?_⟩
    exact tsupport_poissonCollarTest_exterior c ρ _ δ hρ
      ((poissonCollarWidth_le ε hε k).trans_lt hεδ2) hsep i z hz _
      _ _
  · intro i z hz
    simpa [hp i z hz] using hHilim i z hz
  · intro i
    exact ⟨hDG i,fun f => ⟨hDm i f,hDmem i f,hDmean i f⟩,hDcov i⟩
  · intro f
    exact ⟨(by
        simp_rw [finiteMarkovComplement_apply]
        exact (exteriorPinnedEvaluation_measurable X Xc hX hc R hRp f).sub
          (Finset.measurable_sum Finset.univ (fun i _ => hDm i f))),
      (by
          simp_rw [finiteMarkovComplement_apply]
          exact (exteriorPinnedEvaluation_memLp X Xc hX hc R hRp f).sub
            (memLp_finsetSum Finset.univ (fun i _ => hDmem i f))),
      finiteMarkovComplement_apply_integral_zero P X Xc hX hc R hRp D hDmem hDmean f⟩
  · intro i z hz
    exact ⟨hHimem i z hz,hHimean i z hz⟩
  · have ae_finiteMarkovComplement_harmonic_agreement
        (hsep : ∀ i j, j ≠ i → ∀ f : TestFn, tsupport f ⊆ ball (c i) ρ → tsupport f ⊆ (closedBall (c j) ρ)ᶜ)
        (hlocal : ∀ i, ∀ᵐ ω ∂P, ∀ f : TestFn, tsupport f ⊆ ball (c i) ρ →
          exteriorPinnedEvaluation X Xc R hRp ω f-D i ω f = ∫ z : ℂ, f z*Hi i ω z)
        (hexterior : ∀ i, ∀ᵐ ω ∂P, ∀ f : TestFn, tsupport f ⊆ (closedBall (c i) ρ)ᶜ → D i ω f = 0) :
        ∀ᵐ ω ∂P, ∀ i (f : TestFn), tsupport f ⊆ ball (c i) ρ →
          finiteMarkovComplement X Xc R hRp D ω f = ∫ z : ℂ, f z*Hi i ω z := by
      classical
      filter_upwards [ae_all_iff.mpr hlocal,ae_all_iff.mpr hexterior] with ω hlocalω hexteriorω
      intro i f hf
      rw [finiteMarkovComplement_apply,Finset.sum_eq_single i (fun j _ hji => hexteriorω j f (hsep i j hji f hf))
        (fun hi => (hi (Finset.mem_univ i)).elim)]
      exact hlocalω i f hf
    filter_upwards [ae_finiteMarkovComplement_restoration P X Xc hc R hRp D,
      ae_all_iff.mpr hHih,(ae_finiteMarkovComplement_harmonic_agreement
        (separated_interior_test_support_exterior c ρ δ hδ hsep) hlocal hDext),ae_all_iff.mpr hDext] with ω hrestore hh hhl hde
    exact ⟨finiteMarkovComplement_decomposition X Xc R hRp D ω,hrestore,hh,hhl,hde⟩
  · intro i l hl
    /- The actual harmonic Poisson family has the all-order uniform moment bound required by
`DOZZ.exists_exteriorPinned_markov_uniform`. -/
    let c := c i
    let _ := hX.1
    obtain ⟨hb,hab,hbρ⟩ := harmonicMomentRadius_bounds ρ a hρ haρ
    obtain ⟨hUg,hUm,hUv⟩ := equatorRestorationScalar_gaussian_mean_variance P X Xc hX hc R hR
    apply harmonic_lintegral_exp_sup_le P c ρ _ a hb hbρ hab
      _
      (equatorRestorationScalar_measurable X Xc hc R (by linarith)) hUg hUm _ hUv.le
      (Hi i) (hHim i) _ _ _ l hl
    · filter_upwards [(hHih i)] with ω hω
      exact ⟨hω.1,hω.2.continuousOn⟩
    · intro w hw
      have hn : ‖c+harmonicMomentRadius ρ a • w-c‖ = harmonicMomentRadius ρ a := by
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hb,hw,mul_one]
      have hz := mem_ball_iff_norm.mpr (hn.trans_lt hbρ)
      exact ⟨(hHiG i).hasGaussianLaw_eval ⟨_,hz⟩,(hHimean i) _ hz,
        (poisson_harmonic_boundary_variance P c R ρ _ hρ hb hbρ (Hi i) (hHimem i) (hHicov i) w hw).le⟩

end DOZZ.Proofs

end
