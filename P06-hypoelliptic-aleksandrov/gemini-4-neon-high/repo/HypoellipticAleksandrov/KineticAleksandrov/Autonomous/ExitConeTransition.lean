module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripCoordinates
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))

section
open Set MeasureTheory HypoellipticAleksandrov Filter Metric SectionTwo TheoremA Evolution
open scoped Topology
/-- A fixed smooth scalar cutoff equal to one on the unit interval. -/
def reconstructionUnitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Rescaled position cutoffs are globally smooth, between zero and one. -/
theorem reconstructionUnitBump_properties :
    ContDiff ℝ (⊤ : ℕ∞) reconstructionUnitBump ∧
      HasCompactSupport reconstructionUnitBump ∧
      (∀ x, 0 ≤ reconstructionUnitBump x ∧ reconstructionUnitBump x ≤ 1) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |deriv reconstructionUnitBump x| ≤ D := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) reconstructionUnitBump := reconstructionUnitBump.contDiff
  obtain ⟨D, hD⟩ := reconstructionUnitBump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  exact ⟨hs, reconstructionUnitBump.hasCompactSupport,
    fun x => ⟨reconstructionUnitBump.nonneg, reconstructionUnitBump.le_one⟩,
    max D 0, le_max_right _ _, fun x => (hD x).trans (le_max_left _ _)⟩

section
variable (R : ℝ) (hR : 0 < R)
include hR

/-- A position cutoff with radius `R` and outer radius `2R`. -/
def reconstructionPositionBump : ContDiffBump (0 : ℝ) :=
  ⟨R, 2 * R, hR, by linarith⟩

/-- Radius rescaling agrees with the previously verified scalar cutoff calculus. -/
theorem reconstructionPositionBump_eq_scaled :
    (reconstructionPositionBump R hR : ℝ → ℝ) =
      scaledScalarCutoff reconstructionUnitBump R := by
  funext x
  simp only [ContDiffBump.apply, reconstructionPositionBump, reconstructionUnitBump,
    scaledScalarCutoff, sub_zero, smul_eq_mul]
  congr 1
  · field_simp
  · simp only [inv_one, one_mul, div_eq_mul_inv]
    ring

/-- The cutoff derivative has a uniform inverse-radius bound. -/
theorem reconstructionPositionBump_deriv_bound (D : ℝ)
    (hD : ∀ x, |deriv reconstructionUnitBump x| ≤ D) (x : ℝ) :
    |deriv (reconstructionPositionBump R hR) x| ≤ D / R := by
  rw [reconstructionPositionBump_eq_scaled]
  exact scaledScalarCutoff_deriv_bound _
    (reconstructionUnitBump_properties.1.of_le (by simp)) hR D hD x

end

/-- Expanding position cutoffs eventually equal one at every fixed position. -/
theorem reconstructionPositionBump_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => reconstructionPositionBump ((n : ℝ) + 1) (by positivity) x)
      atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have hn := (tendsto_natCast_atTop_atTop.eventually_ge_atTop (|x| : ℝ))
  filter_upwards [hn] with n hn
  symm
  apply (reconstructionPositionBump ((n : ℝ) + 1) (by positivity)).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero]
  change |x| ≤ (n : ℝ) + 1
  linarith

/-- The expanding position cutoff derivative converges to zero. -/
theorem reconstructionPositionBump_deriv_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => deriv
      (reconstructionPositionBump ((n : ℝ) + 1) (by positivity)) x) atTop (𝓝 0) := by
  obtain ⟨D, _, hD⟩ := reconstructionUnitBump_properties.2.2.2
  apply squeeze_zero_norm (fun n => ?_)
    (show Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) atTop (𝓝 0) from by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)
  rw [Real.norm_eq_abs]
  exact reconstructionPositionBump_deriv_bound _ (by positivity) D hD x

/-- Coordinatewise smooth cutoffs make an arbitrary smooth test compact. -/
theorem reconstruction_product_cutoff_compact
    (bt bv bx : ContDiffBump (0 : ℝ)) (f : EvolutionVec 1 → ℝ) :
    HasCompactSupport (fun x => bt (timeCoord 1 x) * bv (diffusedCoord 1 x 0) *
      bx (transportedCoord 1 x 0) * f x) := by
  let R := max bt.rOut (max bv.rOut bx.rOut)
  have hR : 0 ≤ R := bt.rOut_pos.le.trans (le_max_left _ _)
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EvolutionVec 1) R)
    (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hn : bt (timeCoord 1 x) ≠ 0 ∧ bv (diffusedCoord 1 x 0) ≠ 0 ∧
      bx (transportedCoord 1 x 0) ≠ 0 := by simp_all
  have ht : |timeCoord 1 x| < bt.rOut := by
    have hh : timeCoord 1 x ∈ Function.support bt := hn.1
    rw [bt.support_eq] at hh
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hh
  have hv : |diffusedCoord 1 x 0| < bv.rOut := by
    have hh : diffusedCoord 1 x 0 ∈ Function.support bv := hn.2.1
    rw [bv.support_eq] at hh
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hh
  have hz : |transportedCoord 1 x 0| < bx.rOut := by
    have hh : transportedCoord 1 x 0 ∈ Function.support bx := hn.2.2
    rw [bx.support_eq] at hh
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hh
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
  intro i
  fin_cases i
  · exact ht.le.trans (le_max_left _ _)
  · exact hv.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hz.le.trans ((le_max_right _ _).trans (le_max_right _ _))
end

section
open HypoellipticAleksandrov Filter SectionTwo TheoremA Evolution
open scoped Topology
/-- Exact derivative of a scalar cutoff depending only on transported position. -/
theorem reconstruction_position_cutoff_fderiv (chi : ℝ → ℝ)
    (hchi : Differentiable ℝ chi) (x w : EvolutionVec 1) :
    fderiv ℝ (fun y => chi (transportedCoord 1 y 0)) x w =
      deriv chi (transportedCoord 1 x 0) * transportedCoord 1 w 0 := by
  let c :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (transportedCoord 1)
  have hc := (hchi (c x)).hasDerivAt.comp_hasFDerivAt x c.hasFDerivAt
  have hh := congrArg (fun L : EvolutionVec 1 →L[ℝ] ℝ => L w) hc.fderiv
  simpa using! hh

/-- Only the transport derivative contributes to a pure position cutoff product. -/
theorem reconstruction_position_cutoff_operator
    (B : FullKineticCoefficient 1) (b : PDE.Vec 1 → PDE.Vec 1)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (f : EvolutionVec 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : EvolutionVec 1) :
    transportedOperator B b (fun y => chi (transportedCoord 1 y 0) * f y) x =
      chi (transportedCoord 1 x 0) * transportedOperator B b f x +
        b (diffusedCoord 1 x) 0 * deriv chi (transportedCoord 1 x 0) * f x := by
  let c : EvolutionVec 1 → ℝ := fun y => chi (transportedCoord 1 y 0)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c :=
    hchi.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp (transportedCoord 1).contDiff)
  have hcd := hc.differentiable (by simp)
  have hfd := hf.differentiable (by simp)
  have hcv (y : EvolutionVec 1) : fderiv ℝ c y (basisV (0 : Fin 1)) = 0 := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisV, transportedCoord_packPoint, Pi.zero_apply, mul_zero]
  have hct : fderiv ℝ c x basisT = 0 := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisT, transportedCoord_packPoint, Pi.zero_apply, mul_zero]
  have hcz : fderiv ℝ c x (basisZ (0 : Fin 1)) = deriv chi (transportedCoord 1 x 0) := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisZ, transportedCoord_packPoint, Pi.single_eq_same, mul_one]
  have hv : (fun y => fderiv ℝ (fun z => c z * f z) y (basisV (0 : Fin 1))) =
      fun y => c y * fderiv ℝ f y (basisV (0 : Fin 1)) := by
    funext y
    rw [fderiv_fun_mul (hcd y) (hfd y)]
    simp only [add_apply, smul_apply,
      smul_eq_mul, hcv, mul_zero, add_zero]
  have hfv : Differentiable ℝ (fun y => fderiv ℝ f y (basisV (0 : Fin 1))) :=
    ((hf.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  change transportedOperator B b (fun y => c y * f y) x = _
  simp only [transportedOperator, Fin.sum_univ_one]
  rw [hv, fderiv_fun_mul (hcd x) (hfd x), fderiv_fun_mul (hcd x) (hfv x)]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hcv, hct, hcz, mul_zero, add_zero]
  dsimp only [c]
  ring

/-- The physical operator of every smooth packed test agrees with the native packed operator. -/
theorem reconstruction_physical_operator_packed {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph)) (p : Point) :
    forwardScalarOperator A.a phi p =
      transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
        (phi ∘ reconstructionPhysicalHomeomorph) (reconstructionPhysicalHomeomorph.symm p) := by
  let x := reconstructionPhysicalHomeomorph.symm p
  have heq : (phi ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 =
      phi ∘ reconstructionPhysicalHomeomorph := rfl
  have hs : ContDiffAt ℝ 2 ((phi ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x := by
    rw [heq]
    exact (hphi.of_le (by simp)).contDiffAt
  have hop := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hs
  rw [heq, reconstruction_scalar_operator_swap] at hop
  have hx : sectionTwoPoint (evolutionHomeomorph 1 x) = p :=
    reconstructionPhysicalHomeomorph.apply_symm_apply p
  rw [hx] at hop
  exact hop.symm
end

section
open Set HypoellipticAleksandrov Filter Metric SectionTwo TheoremA Evolution
open scoped Topology
/-- An arbitrary smooth physical test becomes a compact probe, with no cutoff error
in time or velocity on the specified future closed slab. -/
theorem exists_reconstruction_position_probe {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (a T : ℝ)
    (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (bx : ContDiffBump (0 : ℝ)) :
    ∃ F : exitProbeSubmodule,
      (∀ p, a ≤ p.time → p.time ≤ T → p.velocity 0 ∈ Icc H.lo H.hi →
        exitProbePhysical F p = bx (p.position 0) * phi p) ∧
      ∀ p, a ≤ p.time → p.time ≤ T → p.velocity 0 ∈ Icc H.lo H.hi →
        forwardScalarOperator A.a (exitProbePhysical F) p =
          bx (p.position 0) * forwardScalarOperator A.a phi p +
            p.velocity 0 * deriv bx (p.position 0) * phi p := by
  let Rt := max |a| |T| + 1
  let Rv := max |H.lo| |H.hi| + 1
  have hRt : 0 < Rt := by dsimp [Rt]; positivity
  have hRv : 0 < Rv := by dsimp [Rv]; positivity
  let bt := reconstructionPositionBump Rt hRt
  let bv := reconstructionPositionBump Rv hRv
  let f := phi ∘ reconstructionPhysicalHomeomorph
  let g : EvolutionVec 1 → ℝ := fun x =>
    bt (timeCoord 1 x) * bv (diffusedCoord 1 x 0) * bx (transportedCoord 1 x 0) * f x
  have hg :=
    ((bt.contDiff.comp (timeCoord 1).contDiff).mul
      (bv.contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
        (diffusedCoord 1).contDiff))).mul
      (bx.contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
        (transportedCoord 1).contDiff)) |>.mul hphi
  let F : exitProbeSubmodule := ⟨g, hg, reconstruction_product_cutoff_compact bt bv bx f⟩
  have hloc (p : Point) (ha : a ≤ p.time) (hT : p.time ≤ T)
      (hv : p.velocity 0 ∈ Icc H.lo H.hi) :
      g =ᶠ[𝓝 (reconstructionPhysicalHomeomorph.symm p)]
        (fun x => bx (transportedCoord 1 x 0) * f x) := by
    have ht : |p.time| < Rt := by
      have hh := abs_le.mpr
        ⟨(neg_abs_le a).trans ha |>.trans' (neg_le_neg (le_max_left _ _)),
          hT.trans ((le_abs_self T).trans (le_max_right _ _))⟩
      dsimp only [Rt]
      linarith
    have hv' : |p.velocity 0| < Rv := by
      have hh := abs_le.mpr
        ⟨(neg_abs_le H.lo).trans hv.1 |>.trans' (neg_le_neg (le_max_left _ _)),
          hv.2.trans ((le_abs_self H.hi).trans (le_max_right _ _))⟩
      dsimp only [Rv]
      linarith
    have ht1 := bt.eventuallyEq_one_of_mem_ball
      (show timeCoord 1 (reconstructionPhysicalHomeomorph.symm p) ∈ ball 0 bt.rIn by
        rw [mem_ball, Real.dist_eq, sub_zero]
        change |p.time| < Rt
        exact ht)
    have hv1 := bv.eventuallyEq_one_of_mem_ball
      (show diffusedCoord 1 (reconstructionPhysicalHomeomorph.symm p) 0 ∈ ball 0 bv.rIn by
        rw [mem_ball, Real.dist_eq, sub_zero]
        change |p.velocity 0| < Rv
        exact hv')
    have htt := ht1.comp_tendsto (timeCoord 1).continuous.continuousAt
    have hvv := hv1.comp_tendsto
      (((continuous_apply 0).comp (diffusedCoord 1).continuous).continuousAt)
    filter_upwards [htt, hvv] with x hx hy
    simp only [Function.comp_apply, Pi.one_apply] at hx hy
    dsimp only [g]
    rw [hx, hy]
    simp only [one_mul]
  refine ⟨F, ?_, ?_⟩
  · intro p ha hT hv
    have hh := (hloc p ha hT hv).eq_of_nhds
    change g (reconstructionPhysicalHomeomorph.symm p) = _
    rw [hh]
    simp only [f, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  · intro p ha hT hv
    rw [exitProbePhysical_operator]
    change transportedOperator _ _ g _ = _
    rw [reconstruction_transportedOperator_congr _ _ (hloc p ha hT hv),
      reconstruction_position_cutoff_operator _ _ bx bx.contDiff f hphi]
    rw [← reconstruction_physical_operator_packed A phi hphi p]
    simp only [f, Function.comp_apply, Homeomorph.apply_symm_apply, identityDrift]
    rfl
end

section
open Set HypoellipticAleksandrov SectionTwo TheoremA Evolution
/-- Smoothness in packed coordinates supplies physical continuity. -/
theorem reconstruction_smooth_physical_continuous (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph)) :
    Continuous phi := by
  have hh := hphi.continuous.comp reconstructionPhysicalHomeomorph.symm.continuous
  have heq : (phi ∘ reconstructionPhysicalHomeomorph) ∘
      reconstructionPhysicalHomeomorph.symm = phi := by
    funext p
    exact congrArg phi (reconstructionPhysicalHomeomorph.apply_symm_apply p)
  rwa [heq] at hh

/-- The same endpoint bound needs only the physical time and position slice at the point. -/
theorem reconstruction_closed_velocity_slice_bound
    (H : Interval) (phi : Point → ℝ) (hc : Continuous phi) (M : ℝ)
    (p : Point) (hp : p.velocity 0 ∈ Icc H.lo H.hi)
    (hb : ∀ v ∈ H.carrier, |phi ⟨p.time, p.position, fun _ => v⟩| ≤ M) :
    |phi p| ≤ M := by
  let f : ℝ → ℝ := fun v => |phi ⟨p.time, p.position, fun _ => v⟩|
  have hf : Continuous f :=
    (hc.comp ((KineticPoint.homeomorphProd 1).symm.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_pi fun _ => continuous_id))))).abs
  have hcl : p.velocity 0 ∈ closure (Ioo H.lo H.hi) := by
    rwa [closure_Ioo H.ordered.ne]
  have hh := le_on_closure (f := f) (g := fun _ => M) hb
    hf.continuousOn continuousOn_const hcl
  have he : (fun _ : Fin 1 => p.velocity 0) = p.velocity := by
    ext i
    rw [Fin.eq_zero i]
  simpa only [f, he] using hh
end

section
open Set MeasureTheory HypoellipticAleksandrov Filter SectionTwo TheoremA Evolution
open scoped Topology
section
variable (phi : Point → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
include hphi

/-- The actual identity holds for every globally smooth test bounded, together with its
operator, on the open velocity strip. No derivative of the coefficient enters the bound. -/
theorem strip_identity_bounded_smooth_future_of_realization
    (hb : ∃ M : ℝ, ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization hH hlam hLam A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  obtain ⟨M, hM⟩ := hb
  have hMn := (abs_nonneg (phi e.1)).trans (hM e.1 le_rfl (WithTop.coe_lt_coe.mp
    e.2.1).le e.2.2).1
  have hpc := reconstruction_smooth_physical_continuous phi hphi
  let bx (n : ℕ) := reconstructionPositionBump ((n : ℝ) + 1) (by positivity)
  choose F hF hK using fun n => exists_reconstruction_position_probe A H e.1.time T phi hphi
    (bx n)
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  have hΩ := stripExitOfRealization_ae_closed_future hH hlam hLam A H E hE T e
  have hΓ : ∀ᵐ p ∂Γ, e.1.time ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact ⟨ht.le, hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hval (n : ℕ) : (fun p => exitProbePhysical (F n) p) =ᵐ[Ω]
      fun p => bx n (p.position 0) * phi p := by
    filter_upwards [hΩ] with p hp
    exact hF n p hp.1 hp.2.1 hp.2.2
  have hsrc (n : ℕ) : (fun p => forwardScalarOperator A.a (exitProbePhysical (F n)) p) =ᵐ[Γ]
      fun p => bx n (p.position 0) * forwardScalarOperator A.a phi p +
        p.velocity 0 * deriv (bx n) (p.position 0) * phi p := by
    filter_upwards [hΓ] with p hp
    exact hK n p hp.1 hp.2.1 hp.2.2
  have hvlim : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop
      (𝓝 (∫ p, phi p ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · intro n
      exact (exitProbePhysical_continuous_compact (F n)).1.measurable.aestronglyMeasurable
    · exact integrable_const M
    · intro n
      filter_upwards [hval n, hΩ] with p hp hs
      rw [Real.norm_eq_abs, hp, abs_mul, abs_of_nonneg (bx n).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (bx n).le_one).trans
        (reconstruction_closed_velocity_slice_bound H phi hpc M p hs.2.2
          (fun v hv => (hM ⟨p.time, p.position, fun _ => v⟩ hs.1 hs.2.1 hv).1))
    · filter_upwards [hΩ] with p hp
      have hq := (reconstructionPositionBump_tendsto (p.position 0)).mul_const (phi p)
      simp only [one_mul] at hq
      exact hq.congr (fun n => (hF n p hp.1 hp.2.1 hp.2.2).symm)
  obtain ⟨D, hDn, hD⟩ := reconstructionUnitBump_properties.2.2.2
  let V := max |H.lo| |H.hi|
  have hV : 0 ≤ V := (abs_nonneg H.lo).trans (le_max_left _ _)
  have hvbd (p : Point) (hp : p.velocity 0 ∈ Icc H.lo H.hi) : |p.velocity 0| ≤ V := by grind
  have hsmeas (n : ℕ) : AEStronglyMeasurable
      (forwardScalarOperator A.a (exitProbePhysical (F n))) Γ :=
    (exitProbeOperatorDatum A (F n)).measurable.aestronglyMeasurable
  have hslim : Tendsto
      (fun n => ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ) atTop
      (𝓝 (∫ p, forwardScalarOperator A.a phi p ∂Γ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + V * D * M)
    · exact hsmeas
    · exact integrable_const _
    · intro n
      filter_upwards [hsrc n, stripGreenOfKernel_ae_mem_stripPast H E.2 T e, hΓ]
        with p hp hs ht
      have hv := hvbd p ⟨hs.2.1.le, hs.2.2.le⟩
      have hd : |deriv (bx n) (p.position 0)| ≤ D :=
        (reconstructionPositionBump_deriv_bound _ (by positivity) D hD _).trans (by
          apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
          nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hh := hM p ht.1 ht.2.1 hs.2
      rw [Real.norm_eq_abs, hp]
      calc
        _ ≤ |bx n (p.position 0) * forwardScalarOperator A.a phi p| +
            |p.velocity 0 * deriv (bx n) (p.position 0) * phi p| := abs_add_le _ _
        _ ≤ M + V * D * M := by
          simp only [abs_mul, abs_of_nonneg (bx n).nonneg]
          apply add_le_add
          · exact (mul_le_of_le_one_left (abs_nonneg _) (bx n).le_one).trans hh.2
          · exact mul_le_mul
              (mul_le_mul hv hd (abs_nonneg _) hV) hh.1 (abs_nonneg _)
              (mul_nonneg hV hDn)
    · filter_upwards [hΓ] with p hp
      have hq := ((reconstructionPositionBump_tendsto (p.position 0)).mul_const
        (forwardScalarOperator A.a phi p)).add
        (((reconstructionPositionBump_deriv_tendsto (p.position 0)).const_mul
          (p.velocity 0)).mul_const (phi p))
      simp only [one_mul, mul_zero, zero_mul, add_zero] at hq
      exact hq.congr (fun n => (hK n p hp.1 hp.2.1 hp.2.2).symm)
  have hpole : Tendsto (fun n => exitProbePhysical (F n) e.1) atTop (𝓝 (phi e.1)) := by
    have ht := (WithTop.coe_lt_coe.mp e.2.1).le
    have hv : e.1.velocity 0 ∈ Icc H.lo H.hi := ⟨e.2.2.1.le, e.2.2.2.le⟩
    have hh := (reconstructionPositionBump_tendsto (e.1.position 0)).mul_const (phi e.1)
    simp only [one_mul] at hh
    exact hh.congr (fun n => (hF n e.1 le_rfl ht hv).symm)
  have hi (n : ℕ) : exitProbePhysical (F n) e.1 =
      (∫ p, exitProbePhysical (F n) p ∂Ω) -
        ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ := by
    have hh := stripExitOfRealization_probe_integral hH hlam hLam A H E hE T e (F n)
    change (∫ p, exitProbePhysical (F n) p ∂Ω) =
      exitProbePhysical (F n) e.1 +
        ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ at hh
    linarith
  exact tendsto_nhds_unique hpole ((hvlim.sub hslim).congr (fun n => (hi n).symm))

/-- The bounded smooth identity under the source's time-uniform open-velocity bounds. -/
theorem strip_identity_bounded_smooth_of_realization
    (hb : ∃ M : ℝ, ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization hH hlam hLam A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  apply strip_identity_bounded_smooth_future_of_realization hH hlam hLam A H E hE T e phi hphi
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun p _ _ hp => hM p hp⟩
end

end

section
open Set MeasureTheory HypoellipticAleksandrov SectionTwo TheoremA Evolution Parabolic
open scoped ENNReal
/-- The literal physical kinetic operator annihilates constant tests. -/
theorem reconstruction_forwardScalarOperator_const (a : ℝ → ℝ → ℝ) (c : ℝ) (p : Point) :
    forwardScalarOperator a (fun _ => c) p = 0 := by
  simp [forwardScalarOperator, kineticTimeDerivative, kineticPositionGradient_scalar,
    kineticVelocityHessian_scalar]

/-- The actual finite-horizon exit measure is a probability measure. -/
theorem stripExitOfRealization_mass_one :
    stripExitOfRealization hH hlam hLam A H E hE T e univ = 1 := by
  have hi := strip_identity_bounded_smooth_of_realization hH hlam hLam A H E hE T e
    (fun _ => 1) contDiff_const (by
      refine ⟨1, fun p _ => ?_⟩
      simp only [abs_one, le_refl, reconstruction_forwardScalarOperator_const, abs_zero,
        zero_le_one, and_self])
  simp only [reconstruction_forwardScalarOperator_const, integral_zero, sub_zero,
    integral_const, smul_eq_mul, mul_one, Measure.real] at hi
  exact (ENNReal.toReal_eq_one_iff _).mp hi.symm

/-- The actual exit measure carries the probability instance with no extra hypothesis. -/
instance stripExitOfRealization_isProbabilityMeasure
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    IsProbabilityMeasure (stripExitOfRealization hH hlam hLam A H E hE T e) :=
  ⟨stripExitOfRealization_mass_one hH hlam hLam A H E hE T e⟩
end

section
open HypoellipticAleksandrov Parabolic SectionTwo TheoremA Evolution
/-- An exponential plane depending only on time and physical velocity. -/
def reconstructionExponentialPlane (alpha beta gamma : ℝ) (p : Point) : ℝ :=
  Real.exp (alpha * p.time + beta * p.velocity 0 + gamma)

/-- The exponential plane is smooth in the prescribed packed physical coordinates. -/
theorem reconstructionExponentialPlane_smooth (alpha beta gamma : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (reconstructionExponentialPlane alpha beta gamma ∘ reconstructionPhysicalHomeomorph) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x => Real.exp (alpha * Evolution.timeCoord 1 x + beta * diffusedCoord 1 x 0 + gamma))
  have ht : ContDiff ℝ (⊤ : ℕ∞) (Evolution.timeCoord 1) :=
    (Evolution.timeCoord 1).contDiff
  exact ((contDiff_const.mul ht).add
    (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp
      (diffusedCoord 1).contDiff)) |>.add contDiff_const).exp

private theorem exponentialPlane_second_deriv (c beta : ℝ) (v : ℝ) :
    deriv (deriv (fun w => Real.exp (c + beta * w))) v =
      beta ^ 2 * Real.exp (c + beta * v) := by
  have hd (w : ℝ) : HasDerivAt (fun w => Real.exp (c + beta * w))
      (Real.exp (c + beta * w) * beta) w :=
    by simpa only [id_eq, mul_one] using
      (((hasDerivAt_id w).const_mul beta).const_add c).exp
  have heq := funext (fun w => (hd w).deriv)
  rw [heq, (hd v |>.mul_const beta).deriv]
  ring

/-- No coefficient derivative occurs in the exponential plane operator. -/
theorem reconstructionExponentialPlane_operator (a : ℝ → ℝ → ℝ)
    (alpha beta gamma : ℝ) (p : Point) :
    forwardScalarOperator a (reconstructionExponentialPlane alpha beta gamma) p =
      (alpha + a (p.position 0) (p.velocity 0) * beta ^ 2) *
        reconstructionExponentialPlane alpha beta gamma p := by
  have ht : kineticTimeDerivative (reconstructionExponentialPlane alpha beta gamma) p =
      alpha * reconstructionExponentialPlane alpha beta gamma p := by
    change deriv (fun t => Real.exp (alpha * t + beta * p.velocity 0 + gamma)) p.time = _
    simpa only [id_eq, mul_one, reconstructionExponentialPlane, mul_comm] using
      ((((hasDerivAt_id p.time).const_mul alpha).add_const
        (beta * p.velocity 0)).add_const gamma).exp.deriv
  have hx : kineticPositionGradient (reconstructionExponentialPlane alpha beta gamma) p 0 = 0 := by
    rw [kineticPositionGradient_scalar]
    change deriv (fun _ : ℝ => Real.exp (alpha * p.time + beta * p.velocity 0 + gamma))
      (p.position 0) = 0
    exact deriv_const _ _
  have hv : kineticVelocityHessian (reconstructionExponentialPlane alpha beta gamma) p 0 0 =
      beta ^ 2 * reconstructionExponentialPlane alpha beta gamma p := by
    rw [kineticVelocityHessian_scalar]
    have heq : (fun v => reconstructionExponentialPlane alpha beta gamma
        ⟨p.time, p.position, fun _ => v⟩) =
        fun v => Real.exp ((alpha * p.time + gamma) + beta * v) := by
      funext v
      dsimp only [reconstructionExponentialPlane]
      congr 1
      ring
    rw [heq, exponentialPlane_second_deriv]
    dsimp only [reconstructionExponentialPlane]
    congr 2
    ring
  unfold forwardScalarOperator
  rw [ht, hx, hv]
  ring
end

section
open Real
section
variable (x : ℝ)

/-- The source's cone probe has a uniform unit bound. -/
theorem reconstructionConeTransition_bound :
    0 ≤ expNegInvGlue x ∧ expNegInvGlue x ≤ 1 := by
  refine ⟨expNegInvGlue.nonneg x, ?_⟩
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact zero_le_one
  · rw [expNegInvGlue, ite_eq_right hx]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp hx).le))

/-- The exact derivative of the cone transition. -/
theorem reconstructionConeTransition_deriv :
    deriv expNegInvGlue x = x⁻¹ ^ 2 * expNegInvGlue x := by
  have hh := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x).deriv
  simpa using hh

/-- The derivative is bounded and strictly positive exactly on the positive axis. -/
theorem reconstructionConeTransition_deriv_bounds :
    0 ≤ deriv expNegInvGlue x ∧ deriv expNegInvGlue x ≤ 2 ∧
      (0 < x → 0 < deriv expNegInvGlue x) := by
  rw [reconstructionConeTransition_deriv]
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x), ?_, ?_⟩
  · by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]
      norm_num
    · have hx' : 0 < x := not_le.mp hx
      have hh := Real.pow_div_factorial_le_exp x⁻¹ (inv_pos.mpr hx').le 2
      norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
      have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-x⁻¹)).le
      rw [expNegInvGlue, ite_eq_right hx]
      have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
  · intro hx
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hx)) (expNegInvGlue.pos_of_pos hx)
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
