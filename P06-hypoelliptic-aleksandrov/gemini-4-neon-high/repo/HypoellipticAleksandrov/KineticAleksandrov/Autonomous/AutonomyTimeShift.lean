module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassQuadratic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real
open HypoellipticAleksandrov Set

variable (a : ℝ → ℝ → ℝ)

section
open MeasureTheory Filter Parabolic SectionTwo TheoremA Evolution
open scoped Topology ENNReal
section
variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
include hH hlam hLam hE

/-- Integrating a smooth nonnegative profile against the actual Green measure is bounded
by any smooth native supersolution profile. -/
theorem reconstruction_green_lintegral_le_barrier
    (k q : Point → ℝ)
    (hk : ContDiff ℝ (⊤ : ℕ∞) (rawLift k)) (hkn : ∀ p, 0 ≤ k p)
    (hqc : Continuous q) (hqr : ∀ p, IsSliceRegularAt q p)
    (hqn : ∀ p ∈ evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      q p ≤ -k p) :
    ∫⁻ p, ENNReal.ofReal (k (sectionTwoPoint p)) ∂stripGreenOfKernel H E.2 T e ≤
      ENNReal.ofReal (q (sectionTwoPoint e.1)) := by
  classical
  have hkcont := hk.continuous.comp
    (KineticPoint.homeomorphProd 1).continuous
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD := isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  obtain ⟨χ, hχ, hb, hmono, hcover⟩ := exists_increasing_smooth_interior_cutoffs hU
  let g (n : ℕ) (p : Point) : ℝ :=
    χ n (KineticPoint.equivProd 1 p) * k p
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    ((hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hgs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (rawLift (g n)) :=
    (hχ n).1.mul hk
  have hgcont (n : ℕ) : Continuous (g n) :=
    ((hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous).mul
      hkcont
  have hgn (n : ℕ) (p : Point) : 0 ≤ g n p := mul_nonneg (hb n _).1 (hkn _)
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := by
    intro p hp
    have hx := tsupport_mul_subset_left hp
    have hy := (tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) hx
    have hu := (hχ n).2.2 hy
    change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D at hu
    simpa only [Equiv.symm_apply_apply] using hu
  have hgb (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |g n p| ≤ C := by
    obtain ⟨B, hB⟩ := (hgcont n).bounded_above_of_compact_support (hgc n)
    refine ⟨max B 0, le_max_right _ _, fun p => ?_⟩
    have hh : |g n p| ≤ B := by simpa only [norm_eq_abs] using hB p
    exact hh.trans (le_max_left _ _)
  let F (n : ℕ) : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable, by
        obtain ⟨C, hC, hh⟩ := hgb n
        exact ⟨C, hC, fun p => hh (sectionTwoPoint p)⟩⟩
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q (sectionTwoPoint e.1) := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hp : p ∈ D := ⟨heT, (stripPoleState H T e).2.1⟩
    have hcmp := reconstruction_duhamel_le_barrier hH hlam hLam A H E hE T (g n)
      q (hgn n) (hgs n) (hgc n) (hgD n) hqc hqr hqn
      (fun z hz => (hqo z hz).trans (neg_le_neg
        (mul_le_of_le_one_left (hkn _) (hb n _).2))) p hp
    have hpot := duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
      continuous_const T (g n) (hgn n) (hgcont n) (hgc n)
      e.1.time heT (stripPoleState H T e)
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact hpot.symm
    rw [hIeq]
    exact hcmp
  have hfun : (fun p => ENNReal.ofReal (k (sectionTwoPoint p))) =ᵐ[
      stripGreenOfKernel H E.2 T e] fun p => ⨆ n, ENNReal.ofReal (F n p) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply mem_translateSet_iff_sub_mem.mpr
      simpa only [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
        vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      simpa only [U, mem_preimage, Equiv.symm_apply_apply] using hnp
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply le_antisymm
    · apply le_iSup_of_le N
      change ENNReal.ofReal (k (sectionTwoPoint p)) ≤
        ENNReal.ofReal (χ N (KineticPoint.equivProd 1 (sectionTwoPoint p)) *
          k (sectionTwoPoint p))
      rw [hN N le_rfl, one_mul]
    · apply iSup_le
      intro n
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hkn _) (hb n _).2)
  rw [lintegral_congr_ae hfun, lintegral_iSup]
  · apply iSup_le
    intro n
    have hi := stripGreen_integrable_boundedBorel H E.2 T e (F n)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun p => hgn n (sectionTwoPoint p)))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  · intro n
    exact (F n).measurable.ennreal_ofReal
  · intro i j hij p
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono _ hij) (hkn _))

/-- Integrating a smooth nonnegative profile against the actual Green measure is bounded
by any smooth native supersolution profile. -/
theorem reconstruction_green_le_profile
    (k q : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkn : ∀ v, 0 ≤ k v)
    (hkb : ∀ v ∈ H.carrier, k v ≤ C)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqn : ∀ v, H.lo ≤ v → v ≤ H.hi → 0 ≤ q v)
    (hqo : ∀ p, transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionProfile q) p ≤ -k (p.position 0)) :
    ∫ p, k (p.velocity 0) ∂stripGreenOfKernel H E.2 T e ≤ q (e.1.velocity 0) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD := isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  obtain ⟨χ, hχ, hb, -, hcover⟩ := exists_increasing_smooth_interior_cutoffs hU
  let g (n : ℕ) (p : Point) : ℝ :=
    χ n (KineticPoint.equivProd 1 p) * k (p.position 0)
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    ((hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hgs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (rawLift (g n)) :=
    (hχ n).1.mul (hk.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst))
  have hgcont (n : ℕ) : Continuous (g n) :=
    ((hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous).mul
      (reconstructionProfile_continuous hk.continuous)
  have hgn (n : ℕ) (p : Point) : 0 ≤ g n p := mul_nonneg (hb n _).1 (hkn _)
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := by
    intro p hp
    have hx := tsupport_mul_subset_left hp
    have hy := (tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) hx
    have hu := (hχ n).2.2 hy
    change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D at hu
    simpa only [Equiv.symm_apply_apply] using hu
  have hgb (n : ℕ) (p : Point) : |g n p| ≤ C := by
    rw [abs_of_nonneg (hgn n p)]
    by_cases hz : g n p = 0
    · simpa only [hz] using hC
    · have hp := hgD n (subset_tsupport _ hz)
      have hv : p.position 0 ∈ H.carrier := by
        simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero,
          intervalDomain,
          mem_oneDimensionalAxisBox_iff, vecOneCoordinate, Interval.carrier] using hp.2
      exact (mul_le_of_le_one_left (hkn _) (hb n _).2).trans (hkb _ hv)
  let F (n : ℕ) : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable,
      ⟨C, hC, fun p => hgb n _⟩⟩
  let K : BoundedBorel Point :=
    ⟨fun p => if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0,
      (hk.continuous.measurable.comp ((continuous_apply 0).comp
        continuous_velocity).measurable).piecewise
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable) measurable_const,
      ⟨C, hC, fun p => by
        dsimp only
        split_ifs with hp
        · rw [abs_of_nonneg (hkn _)]
          exact hkb _ hp
        · simpa using hC⟩⟩
  have hlim : ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      Tendsto (fun n => F n p) atTop (𝓝 (K p)) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply mem_translateSet_iff_sub_mem.mpr
      simpa only [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
        vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      simpa only [U, mem_preimage, Equiv.symm_apply_apply] using hnp
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    change K p = χ n (KineticPoint.equivProd 1 (sectionTwoPoint p)) *
      k ((sectionTwoPoint p).position 0)
    change (if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0) =
      χ n (KineticPoint.equivProd 1 (sectionTwoPoint p)) * k (p.velocity 0)
    rw [ite_eq_left hp.2, hN n hn, one_mul]
  have hI := stripPotentialOfKernel_tendsto H E.2 T e F K C
    (fun n p => hgb n _) hlim
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q (e.1.velocity 0) := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hp : p ∈ D := ⟨heT, (stripPoleState H T e).2.1⟩
    have hcmp := reconstruction_duhamel_le_barrier hH hlam hLam A H E hE T (g n)
      (reconstructionProfile q) (hgn n) (hgs n) (hgc n) (hgD n)
      (reconstructionProfile_continuous hq.continuous)
      (reconstructionProfile_regular (hq.of_le (by simp)))
      (fun z hz => by
        have hv := intervalDomain_closure_bounds H
          (by simpa only [mem_closure_movingDomain_iff, sub_zero] using hz.2)
        exact hqn _ hv.1 hv.2)
      (fun z _ => (hqo z).trans (neg_le_neg
        (mul_le_of_le_one_left (hkn _) (hb n _).2))) p hp
    have hpot := duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
      continuous_const T (g n) (hgn n) (hgcont n) (hgc n)
      e.1.time heT (stripPoleState H T e)
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact hpot.symm
    rw [hIeq]
    exact hcmp
  have hle := le_of_tendsto hI (Eventually.of_forall hbound)
  have heq : stripPotentialOfKernel H E.2 T K e =
      ∫ p, k (p.velocity 0) ∂stripGreenOfKernel H E.2 T e := by
    apply integral_congr_ae
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    change (if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0) = _
    exact ite_eq_left hp.2
  rwa [heq] at hle

/-- Exponential collar occupation is uniformly quadratic in the collar width. -/
theorem reconstruction_green_collar_bound
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ p, reconstructionCollarWeight H δ (p.velocity 0) ∂stripGreenOfKernel H E.2 T e ≤
      2 * δ ^ 2 / lam := by
  have h := reconstruction_green_le_profile hH hlam hLam A H E hE T e
    (reconstructionCollarWeight H δ) (reconstructionCollarProfile H lam δ) 2 (by norm_num)
    (reconstructionCollarWeight_smooth H δ) (reconstructionCollarWeight_nonneg H δ)
    (fun v hv => reconstructionCollarWeight_le_two H hδ ⟨hv.1.le, hv.2.le⟩)
    (reconstructionCollarProfile_smooth H lam δ)
    (fun v hlo hhi => (reconstructionCollarProfile_bounds H hlam hδ ⟨hlo, hhi⟩).1)
    (reconstructionCollarProfile_operator_le hlam A H hδ)
  exact h.trans (reconstructionCollarProfile_bounds H hlam hδ ⟨e.2.2.1.le, e.2.2.2.le⟩).2
end

end

section
open MeasureTheory Parabolic SectionTwo Evolution
/-- A proper scalar spatial weight. -/
def reconstructionSpatialWeight (x : ℝ) : ℝ := exp x + exp (-x)

/-- Native spatial supersolution with a backward exponential time factor. -/
def reconstructionSpatialBarrier (B T : ℝ) (p : Point) : ℝ :=
  exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0)

/-- The spatial weight is globally smooth. -/
theorem reconstructionSpatialWeight_smooth :
    ContDiff ℝ (⊤ : ℕ∞) reconstructionSpatialWeight :=
  contDiff_id.exp.add contDiff_id.neg.exp

section
variable (B T : ℝ)

/-- The spatial barrier is globally smooth in native product coordinates. -/
theorem reconstructionSpatialBarrier_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (reconstructionSpatialBarrier B T)) :=
  (contDiff_const.mul (contDiff_const.sub contDiff_fst)).exp.mul
    (reconstructionSpatialWeight_smooth.comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))

/-- The spatial barrier has the required slice regularity. -/
theorem reconstructionSpatialBarrier_regular (p : Point) :
    IsSliceRegularAt (reconstructionSpatialBarrier B T) p :=
  IsSliceRegularAt.of_contDiffAt
    ((reconstructionSpatialBarrier_smooth B T).of_le (by simp)).contDiffAt

/-- The spatial barrier is continuous. -/
theorem reconstructionSpatialBarrier_continuous :
    Continuous (reconstructionSpatialBarrier B T) :=
  (reconstructionSpatialBarrier_smooth B T).continuous.comp
    (KineticPoint.homeomorphProd 1).continuous

end

private theorem spatial_weight_deriv (x : ℝ) :
    HasDerivAt reconstructionSpatialWeight (exp x - exp (-x)) x := by
  simpa [reconstructionSpatialWeight] using!
    (hasDerivAt_id x).exp.add ((hasDerivAt_id x).neg.exp)

/-- The operator of the spatial barrier uses only bounded transport speed. -/
theorem reconstructionSpatialBarrier_operator (B T : ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionSpatialBarrier B T) p =
        exp (B * (T - p.time)) *
          (-B * reconstructionSpatialWeight (p.velocity 0) +
            p.position 0 * (exp (p.velocity 0) - exp (-p.velocity 0))) := by
  have ht : kineticTimeDerivative (reconstructionSpatialBarrier B T) p =
      (-B * exp (B * (T - p.time))) * reconstructionSpatialWeight (p.velocity 0) := by
    have h := (((hasDerivAt_const p.time T).sub (hasDerivAt_id p.time)).const_mul B).exp
    have hh := h.mul_const (reconstructionSpatialWeight (p.velocity 0))
    change HasDerivAt (fun t => reconstructionSpatialBarrier B T
      ⟨t, p.position, p.velocity⟩) _ p.time at hh
    rw [kineticTimeDerivative, hh.deriv]
    simp only [Pi.sub_apply, id_eq, zero_sub]
    ring
  have hg : kineticVelocityGradient (reconstructionSpatialBarrier B T) p =
      fun _ => exp (B * (T - p.time)) *
        (exp (p.velocity 0) - exp (-p.velocity 0)) := by
    ext i
    have h := ((spatial_weight_deriv (p.velocity 0)).const_mul
      (exp (B * (T - p.time)))).comp_hasFDerivAt p.velocity
        (hasFDerivAt_apply (𝕜 := ℝ) 0 p.velocity)
    change fderiv ℝ (fun z : Vec 1 => reconstructionSpatialBarrier B T
      ⟨p.time, p.position, z⟩) p.velocity (basisVec i) = _
    have hd : fderiv ℝ (fun z : Vec 1 => reconstructionSpatialBarrier B T
        ⟨p.time, p.position, z⟩) p.velocity =
        (exp (B * (T - p.time)) *
          (exp (p.velocity 0) - exp (-p.velocity 0))) •
            ContinuousLinearMap.proj 0 := by
      simpa only [Function.comp_def, reconstructionSpatialBarrier] using! h.fderiv
    rw [hd]
    fin_cases i
    simp [basisVec]
  have hh : diffusedHessian (reconstructionSpatialBarrier B T) p = 0 := by
    rw [diffusedHessian_eq_sliceHessian]
    change sliceHessian (fun _ : Vec 1 =>
      exp (B * (T - p.time)) * reconstructionSpatialWeight (p.velocity 0)) p.position = 0
    exact sliceHessian_const _ p.position
  rw [transportedForwardOperator_apply, ht, hg, hh]
  simp only [fullKineticCoefficientAt, matrixContraction,
    Matrix.zero_apply, vecDot, Fin.sum_univ_one, identityDrift, id_eq, mul_zero, add_zero]
  ring

/-- The absolute endpoint maximum bounds every velocity in the closed interval. -/
theorem reconstruction_interval_abs_le (H : Interval) {v : ℝ}
    (hv : H.lo ≤ v ∧ v ≤ H.hi) : |v| ≤ max |H.lo| |H.hi| := by grind

/-- The spatial supersolution absorbs the proper exponential forcing on the native strip. -/
theorem reconstructionSpatialBarrier_operator_le (H : Interval)
    (T : ℝ) (p : Point)
    (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T) p ≤
        -reconstructionSpatialWeight (p.velocity 0) := by
  let V := max |H.lo| |H.hi|
  have hV : 0 ≤ V := (abs_nonneg H.lo).trans (le_max_left _ _)
  have hv : H.lo ≤ p.position 0 ∧ p.position 0 ≤ H.hi := by
    have hi : p.position ∈ intervalDomain H := by
      simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero] using hp.2
    exact intervalDomain_closure_bounds H (subset_closure hi)
  have hvb := abs_le.mp (reconstruction_interval_abs_le H hv)
  have hplus := mul_le_mul_of_nonneg_right hvb.2 (exp_pos (p.velocity 0)).le
  have hminus := mul_le_mul_of_nonneg_right hvb.1 (exp_pos (-p.velocity 0)).le
  have htr : p.position 0 * (exp (p.velocity 0) - exp (-p.velocity 0)) ≤
      V * reconstructionSpatialWeight (p.velocity 0) := by
    unfold reconstructionSpatialWeight
    nlinarith
  have hw : 0 ≤ reconstructionSpatialWeight (p.velocity 0) :=
    add_nonneg (exp_pos _).le (exp_pos _).le
  have hex : 1 ≤ exp ((V + 1) * (T - p.time)) :=
    one_le_exp_iff.mpr (mul_nonneg (by linarith only [hV]) (sub_nonneg.mpr hp.1.le))
  rw [reconstructionSpatialBarrier_operator]
  calc
    _ ≤ exp ((V + 1) * (T - p.time)) *
        (-(V + 1) * reconstructionSpatialWeight (p.velocity 0) +
          V * reconstructionSpatialWeight (p.velocity 0)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htr _) (exp_pos _).le
    _ = -(exp ((V + 1) * (T - p.time)) *
        reconstructionSpatialWeight (p.velocity 0)) := by ring
    _ ≤ -reconstructionSpatialWeight (p.velocity 0) := by nlinarith

/-- Actual Green occupation has a finite proper spatial exponential moment. -/
theorem reconstruction_green_spatial_weight_bound
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    ∫⁻ p, ENNReal.ofReal (reconstructionSpatialWeight (p.position 0))
        ∂stripGreenOfKernel H E.2 T e ≤
      ENNReal.ofReal (exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
        reconstructionSpatialWeight (e.1.position 0)) := by
  exact reconstruction_green_lintegral_le_barrier hH hlam hLam A H E hE T e
    (fun p => reconstructionSpatialWeight (p.velocity 0))
    (reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T)
    (reconstructionSpatialWeight_smooth.comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))
    (fun p => add_nonneg (exp_pos _).le (exp_pos _).le)
    (reconstructionSpatialBarrier_continuous _ _)
    (reconstructionSpatialBarrier_regular _ _)
    (fun p _ => mul_nonneg (exp_pos _).le
      (add_nonneg (exp_pos _).le (exp_pos _).le))
    (reconstructionSpatialBarrier_operator_le A.a H T)
end

section
open MeasureTheory
open scoped ENNReal
/-- The quadratic barrier controls total Green mass even at the infinite horizon. -/
theorem stripGreenOfRealization_infinite_quadratic_mass
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (e : StripPole H ⊤) :
    stripGreenOfKernel H E.2 ⊤ e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  let T (n : ℕ) := e.1.time + (n : ℝ) + 1
  have ht (n : ℕ) : e.1.time < T n := by grind
  let pole (n : ℕ) : StripPole H (T n : WithTop ℝ) :=
    ⟨e.1, WithTop.coe_lt_coe.mpr (ht n), e.2.2⟩
  let B (n : ℕ) : Set Point := {p | p.time < T n}
  have hm : Monotone B := by
    intro n m hnm p hp
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    change p.time < e.1.time + (m : ℝ) + 1
    change p.time < e.1.time + (n : ℝ) + 1 at hp
    linarith
  have hun : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    change p.time < e.1.time + (n : ℝ) + 1
    linarith
  rw [← hun, hm.measure_iUnion]
  apply iSup_le
  intro n
  have hh := stripGreenOfKernel_horizonRestriction H E.2 (T n) (pole n)
  have he : stripPoleInfinite H (T n) (pole n) = e := rfl
  rw [he] at hh
  have hm := congrArg (fun μ : Measure Point => μ univ) hh
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  rw [← hm]
  exact stripGreenOfRealization_quadratic_mass hH hlam hLam A H E hE (T n) (pole n)

/-- The canonical Green measure has the exact quadratic bound at every admitted horizon. -/
theorem stripGreen_quadratic_mass
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ)
    (e : StripPole H T) :
    stripGreen hH hLE hlam hLam A H T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  cases T with
  | top =>
    exact stripGreenOfRealization_infinite_quadratic_mass hH hlam hLam A H _
      (stripEvolution_spec hH hLE hlam hLam A H) e
  | coe t => exact stripGreen_finite_quadratic_mass hH hLE hlam hLam A H t e
end

section
open MeasureTheory Filter
open scoped Topology ENNReal
/-- The actual finite-horizon source potential obeys the exact quadratic interval estimate. -/
theorem stripPotentialOfRealization_abs_le_quadratic
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (g : BoundedBorel Point) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) :
    |stripPotentialOfKernel H E.2 T g e| ≤
      C * ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  let q := (e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)
  have hq : 0 ≤ q :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr e.2.2.1.le) (sub_nonneg.mpr e.2.2.2.le))
      (by positivity)
  have hm : (stripGreenOfKernel H E.2 T e).real univ ≤ q := by
    have hmass := stripGreenOfRealization_quadratic_mass hH hlam hLam A H E hE T e
    change stripGreenOfKernel H E.2 T e univ ≤ ENNReal.ofReal q at hmass
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
      (ENNReal.toReal_ofReal hq)
  have hb : |stripPotentialOfKernel H E.2 T g e| ≤
      C * (stripGreenOfKernel H E.2 T e).real univ := by
    simpa only [stripPotentialOfKernel, norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := (g : Point → ℝ)) (C := C)
        (μ := stripGreenOfKernel H E.2 T e)
        (Eventually.of_forall fun p => by simpa only [norm_eq_abs] using hg p)
  exact hb.trans (mul_le_mul_of_nonneg_left hm hC)
end

section
open MeasureTheory HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- The literal full velocity domain. -/
def autonomousWholeDomain : Set (Vec 1) := univ

/-- The full velocity domain is an admissible evolution domain. -/
theorem autonomousWholeDomain_admissible : IsAdmissibleEvolutionDomain autonomousWholeDomain :=
  Or.inl rfl

/-- The full velocity domain is Borel. -/
theorem autonomousWholeDomain_measurable : MeasurableSet autonomousWholeDomain :=
  measurableSet_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible

/-- A pair of operator and kernel families on the stationary full domain. -/
abbrev FullSpaceEvolution :=
  TerminalOperatorFamily autonomousWholeDomain (fun _ => 0) ×
    MovingFiberKernel autonomousWholeDomain (fun _ => 0)

/-- The autonomous realization, with the physical position and velocity correctly exchanged. -/
def IsFullSpaceEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) : Prop :=
  RealizesTerminalEvolution autonomousWholeDomain (fun _ => 0) autonomousWholeDomain_measurable
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2

/-- The autonomous full-space evolution is supplied by the full-coefficient existence theorem. -/
theorem autonomous_fullspace_instance
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) :
    ∃ E : FullSpaceEvolution, IsFullSpaceEvolution A E := by
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
    exists_terminalEvolution_of_classical hLE hH 1 (by omega) lam Lam 1 1
      hlam hLam one_pos le_rfl autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) autonomousWholeDomain_admissible
      (zeroCurve_piecewiseC1 1) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift_smooth 1) (identityDrift_bounds 1).1 (identityDrift_bounds 1).2
  exact ⟨(S, K), hc, hi, he, hcomp⟩

/-- Uniqueness holds for every realizing pair, rather than for a selected construction. -/
theorem fullSpaceEvolution_unique {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E E' : FullSpaceEvolution)
    (hE : IsFullSpaceEvolution A E) (hE' : IsFullSpaceEvolution A E') : E = E' := by
  obtain ⟨hS, hK⟩ := terminalEvolution_unique autonomousWholeDomain (fun _ => 0)
    autonomousWholeDomain_admissible (evolutionCoefficient A.a) (identityDrift 1)
    E.1 E'.1 E.2 E'.2 hE hE'
  exact Prod.ext hS hK

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
include hH hLE hlam hLam A

/-- Existence and uniqueness precede the definition of a canonical full-space family. -/
theorem existsUnique_fullSpaceEvolution :
    ∃! E : FullSpaceEvolution, IsFullSpaceEvolution A E := by
  obtain ⟨E, hE⟩ := autonomous_fullspace_instance hH hLE hlam hLam A
  exact ⟨E, hE, fun E' hE' => fullSpaceEvolution_unique A E' E hE' hE⟩

/-- The canonical pair is chosen solely from its proved unique characterization. -/
def fullSpaceEvolution : FullSpaceEvolution :=
  (existsUnique_fullSpaceEvolution hH hLE hlam hLam A).exists.choose

/-- The canonical pair realizes precisely the autonomous operator on the whole space. -/
theorem fullSpaceEvolution_spec :
    IsFullSpaceEvolution A (fullSpaceEvolution hH hLE hlam hLam A) :=
  (existsUnique_fullSpaceEvolution hH hLE hlam hLam A).exists.choose_spec
end

end

section
open HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- Translate time while keeping physical position and velocity fixed. -/
def autonomousTimeShift (h : ℝ) (p : KineticPoint 1) : KineticPoint 1 :=
  ⟨p.time + h, p.position, p.velocity⟩

/-- The time translation is continuous. -/
theorem continuous_autonomousTimeShift (h : ℝ) : Continuous (autonomousTimeShift h) :=
  KineticPoint.continuous_mk (continuous_time.add continuous_const)
    continuous_position continuous_velocity

/-- The forward autonomous operator commutes with time translation. -/
theorem autonomous_operator_timeShift (h : ℝ)
    (u : KineticPoint 1 → ℝ) (p : KineticPoint 1) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (fun q => u (autonomousTimeShift h q)) p =
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1) u
      (autonomousTimeShift h p) := by
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply]
  have ht : kineticTimeDerivative (fun q => u (autonomousTimeShift h q)) p =
      kineticTimeDerivative u (autonomousTimeShift h p) :=
    deriv_comp_add_const (fun r => u ⟨r, p.position, p.velocity⟩) h p.time
  rw [ht]
  rfl

/-- Time translation carries an actual full-space terminal solution to an actual solution. -/
theorem fullspace_classical_timeShift {a : ℝ → ℝ → ℝ} (h τ : ℝ)
    (F : BoundedBorel (EvolutionAmbientState 1)) (u : KineticPoint 1 → ℝ)
    (hu : IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient a) (identityDrift 1) (τ + h) F u) :
    IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient a) (identityDrift 1) τ F
      (fun p => u (autonomousTimeShift h p)) := by
  have hd (t : ℝ) : movingDomain autonomousWholeDomain (fun _ => 0) t = univ :=
    movingDomain_wholeSpace 1 t
  have hclosed (p : KineticPoint 1)
      (hp : p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ) :
      autonomousTimeShift h p ∈
        evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) (τ + h) :=
    ⟨by change p.time + h ≤ τ + h; linarith [hp.1], by rw [hd, closure_univ]; trivial⟩
  obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, _⟩ := hu
  refine ⟨⟨C, hC0, fun p hp => hC _ (hclosed p hp)⟩,
    hc.comp (continuous_autonomousTimeShift h).continuousOn hclosed, ?_, ?_, ?_, ?_⟩
  · exact hs.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun q hq => ⟨by change q.1 + h < τ + h; linarith [hq.1], by rw [hd]; trivial⟩)
  · intro p hp
    rw [autonomous_operator_timeShift]
    exact hop _ ⟨by change p.time + h < τ + h; linarith [hp.1], by rw [hd]; trivial⟩
  · intro p hp
    exact ht _ ⟨congrArg (fun r : ℝ => r + h) hp.1,
      by rw [hd, closure_univ]; trivial⟩
  · intro p hp
    have hf := hp.2
    rw [hd, frontier_univ] at hf
    exact False.elim hf
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
