module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalOccupation
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real

section
open HypoellipticAleksandrov MeasureTheory Set Filter HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
/-- The source gauge, using the existing Bellman geometry. -/
def rho (z : Z) : ℝ := rpow (z.1^2+z.2^6) (1/6)

/-- The occupation exponent selected from the barrier degree. -/
def gamma (alpha : ℝ) : ℝ := 2-alpha

/-- The singular extended weight retains infinite value at the origin. -/
def rhoWeight (g : ℝ) (z : Z) : ENNReal := (ENNReal.ofReal (rho z))^(-g)

/-- The literal position-velocity box of the source. -/
def box (A0 r Y : ℝ) : Set Z := {z | |z.1-Y| ≤ A0*r^3 ∧ |z.2| ≤ A0*r}

/-- Source boxes are Borel. -/
theorem box_measurable (A0 r Y : ℝ) : MeasurableSet (box A0 r Y) :=
  (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const |>.inter
    (isClosed_le continuous_snd.abs continuous_const)).measurableSet

/-- The physical scalar kernel inherits the actual master sub-Markov bound. -/
theorem kernelXV_mass_le_one (E : FullSpaceEvolution) (t : NNReal) (z : Z) :
    kernelXV E t z univ ≤ 1 := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable MeasurableSet.univ, preimage_univ]
  exact E.2.mass_le_one _

/-- Nonnegative elapsed queries depend measurably on real time. -/
theorem wholeQuery_realTime_measurable (z : Z) :
    Measurable (fun t : ℝ => wholeQuery (toNNReal t) z) := by
  apply Measurable.subtype_mk
  change Measurable (fun t : ℝ => (0, ((toNNReal t : ℝ),
    ((fun _ : Fin 1 => z.2), (fun _ : Fin 1 => z.1)))))
  fun_prop

section
variable (E : FullSpaceEvolution) (z : Z)

/-- Evaluation of the actual physical kernel on any Borel set is measurable in elapsed time. -/
theorem kernelXV_realTime_measurable
    (s : Set Z) (hs : MeasurableSet s) :
    Measurable (fun t : ℝ => kernelXV E (toNNReal t) z s) := by
  have he (t : ℝ) : kernelXV E (toNNReal t) z s =
      E.2.master (wholeQuery (toNNReal t) z) (nativeToXV ⁻¹' s) :=
    Measure.map_apply nativeToXV_measurable hs
  simp_rw [he]
  exact (E.2.jointlyMeasurable_apply _ (nativeToXV_measurable hs)).comp
    (wholeQuery_realTime_measurable z)

/-- Real box actions are genuinely integrable over finite time intervals. -/
theorem box_action_integrableOn (A0 r Y T : ℝ) :
    IntegrableOn (fun t : ℝ => (kernelXV E (toNNReal t) z (box A0 r Y)).toReal)
      (Ioc 0 T) := by
  have hm := (kernelXV_realTime_measurable E z _ (box_measurable A0 r Y)).ennreal_toReal
  have ht : volume (Ioc 0 T) ≠ ⊤ := by norm_num
  apply Integrable.mono' (integrableOn_const (C := (1 : ℝ)) ht) hm.aestronglyMeasurable
  filter_upwards with t
  rw [norm_of_nonneg ENNReal.toReal_nonneg]
  have hmass := (measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (toNNReal t) z)
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hmass

/-- The extended and source real box occupations agree, with finiteness established first. -/
theorem box_occupation_ofReal_integral (A0 r Y T : ℝ) :
    ENNReal.ofReal (∫ t in Ioc 0 T,
      (kernelXV E (toNNReal t) z (box A0 r Y)).toReal) =
      ∫⁻ t in Ioc 0 T, kernelXV E (toNNReal t) z (box A0 r Y) := by
  rw [ofReal_integral_eq_lintegral_ofReal (box_action_integrableOn E z A0 r Y T)
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
  apply lintegral_congr
  intro t
  have hb := (measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (toNNReal t) z)
  exact ENNReal.ofReal_toReal (ne_of_lt (hb.trans_lt ENNReal.one_lt_top))

end

/-- The source box indicator as an actual bounded Borel physical terminal datum. -/
def boxIndicatorDatum (A0 r Y : ℝ) : BoundedBorel (EvolutionAmbientState 1) := by
  let f := (box A0 r Y).indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator (box_measurable A0 r Y)
  have hm : Measurable (fun x : EvolutionAmbientState 1 => (x.1 0,x.2 0)) :=
    (measurable_pi_apply 0 |>.comp measurable_fst).prodMk
      (measurable_pi_apply 0 |>.comp measurable_snd)
  refine ⟨fun x => f (x.1 0,x.2 0), hf.comp hm, 1, zero_le_one, ?_⟩
  intro x
  by_cases hx : (x.1 0,x.2 0) ∈ box A0 r Y
  · change |(box A0 r Y).indicator (fun _ => (1 : ℝ)) (x.1 0,x.2 0)| ≤ 1
    rw [indicator_of_mem hx, abs_one]
  · change |(box A0 r Y).indicator (fun _ => (1 : ℝ)) (x.1 0,x.2 0)| ≤ 1
    rw [indicator_of_notMem hx, abs_zero]
    exact zero_le_one

/-- The source semigroup indicator action is exactly the finite physical-kernel box mass. -/
theorem box_action_eq_fullSpaceAction {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (z : Z) (t : NNReal) (A0 r Y : ℝ) :
    (kernelXV E t z (box A0 r Y)).toReal =
      fullSpaceAction E (boxIndicatorDatum A0 r Y) ⟨t, fun _ => z.1, fun _ => z.2⟩ := by
  rw [fullSpaceAction_eq_zeroTime A E hE _ _ t.property]
  let f := (box A0 r Y).indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator (box_measurable A0 r Y)
  have he := integral_map nativeToXV_measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := kernelXV E t z))
  change (kernelXV E t z (box A0 r Y)).toReal =
    ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery t z)
  rw [← he]
  exact (integral_indicator_one (box_measurable A0 r Y)).symm
end

section
open HypoellipticAleksandrov MeasureTheory Set
open scoped ENNReal
/-- The singular weight is infinite at the origin for a positive exponent. -/
theorem rhoWeight_origin {g : ℝ} (hg : 0 < g) : rhoWeight g (0,0) = ⊤ := by
  have hr : rho (0,0) = 0 := by
    dsimp only [rho]
    norm_num
  rw [rhoWeight, hr, ENNReal.ofReal_zero]
  exact ENNReal.zero_rpow_of_neg (by linarith)

/-- The literal box has the precise homogeneous gauge radius. -/
theorem box_rho_le {A0 r Y : ℝ} (hA0 : 0 < A0) (hr : 0 < r)
    {z : Z} (hz : z ∈ box A0 r Y) :
    rho (z.1-Y,z.2) ≤ (A0^2+A0^6)^(1/6 : ℝ)*r := by
  have hx := pow_le_pow_left₀ (abs_nonneg (z.1-Y)) hz.1 2
  have hv := pow_le_pow_left₀ (abs_nonneg z.2) hz.2 6
  rw [sq_abs] at hx
  rw [pow_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 6) z.2)] at hv
  have hs : (z.1-Y)^2+z.2^6 ≤ (A0^2+A0^6)*r^6 := by linarith
  have ha : 0 ≤ A0^2+A0^6 := by positivity
  have hb := rpow_le_rpow (bellmanGaugePower_nonneg (z.1-Y,z.2)) hs
    (by norm_num : 0 ≤ (1/6 : ℝ))
  have he : (r^(6 : ℕ))^(1/6 : ℝ) = r := by
    convert pow_rpow_inv_natCast hr.le (by decide : (6 : ℕ) ≠ 0) using 1
    norm_num
  have hm := mul_rpow (z := (1/6 : ℝ)) ha (pow_nonneg hr.le 6)
  rw [he] at hm
  exact hb.trans_eq hm

/-- On the source box the singular weight dominates its indicator, including the origin. -/
theorem box_indicator_le_weight {A0 r Y g : ℝ} (hA0 : 0 < A0) (hr : 0 < r)
    (hg : 0 ≤ g) (z : Z) :
    (box A0 r Y).indicator (fun _ => (1 : ENNReal)) z ≤
      ENNReal.ofReal (((A0^2+A0^6)^(1/6 : ℝ)*r)^g)*rhoWeight g (z.1-Y,z.2) := by
  by_cases hz : z ∈ box A0 r Y
  · rw [indicator_of_mem hz]
    let D : ℝ := (A0^2+A0^6)^(1/6 : ℝ)*r
    have hD : 0 < D := by dsimp only [D]; positivity
    have hC : 0 < D^g := rpow_pos_of_pos hD _
    have hb : (ENNReal.ofReal (rho (z.1-Y,z.2)))^g ≤ ENNReal.ofReal (D^g) :=
      (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (box_rho_le hA0 hr hz)) hg).trans_eq
          (ENNReal.ofReal_rpow_of_pos hD)
    have hi := ENNReal.inv_le_inv' hb
    rw [← ENNReal.rpow_neg] at hi
    calc
      1 = ENNReal.ofReal (D^g)*(ENNReal.ofReal (D^g))⁻¹ :=
        (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_lt_top.ne).symm
      _ ≤ _ := mul_le_mul le_rfl hi bot_le bot_le
  · rw [indicator_of_notMem hz]
    exact bot_le

/-- Every measure's source-box mass is dominated by its extended singular integral. -/
theorem box_measure_le_weight (mu : Measure Z) {A0 r Y g : ℝ}
    (hA0 : 0 < A0) (hr : 0 < r) (hg : 0 ≤ g) :
    mu (box A0 r Y) ≤ ENNReal.ofReal (((A0^2+A0^6)^(1/6 : ℝ)*r)^g)*
      ∫⁻ z, rhoWeight g (z.1-Y,z.2) ∂mu := by
  rw [← lintegral_indicator_one (box_measurable A0 r Y)]
  apply (lintegral_mono (box_indicator_le_weight hA0 hr hg)).trans_eq
  exact lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
/-- The actual physical terminal kernel as a measurable function of elapsed real time. -/
def physicalElapsedKernel (E : FullSpaceEvolution) (z : Z) : Kernel ℝ Z where
  toFun t := kernelXV E (toNNReal t) z
  measurable' := Measure.measurable_of_measurable_coe _
    (fun s hs => kernelXV_realTime_measurable E z s hs)

/-- The elapsed physical kernel is uniformly sub-Markov, hence finite. -/
instance physicalElapsedKernel_isFinite (E : FullSpaceEvolution) (z : Z) :
    IsFiniteKernel (physicalElapsedKernel E z) :=
  ⟨⟨1, ENNReal.one_lt_top, fun t => kernelXV_mass_le_one E (toNNReal t) z⟩⟩

section
variable (E : FullSpaceEvolution) (z : Z) (T : ℝ)

/-- Occupation is integration of the actual terminal kernel over the source time window. -/
def physicalOccupationMeasure : Measure Z :=
  physicalElapsedKernel E z ∘ₘ volume.restrict (Ioc 0 T)

/-- Source boxes are evaluated by the exact time integral of physical kernel masses. -/
theorem physicalOccupationMeasure_apply
    (s : Set Z) (hs : MeasurableSet s) :
    physicalOccupationMeasure E z T s =
      ∫⁻ t in Ioc 0 T, kernelXV E (toNNReal t) z s :=
  Measure.bind_apply hs (physicalElapsedKernel E z).aemeasurable

/-- The actual occupation measure has total mass at most the observation time. -/
theorem physicalOccupationMeasure_mass_le :
    physicalOccupationMeasure E z T univ ≤ ENNReal.ofReal T := by
  rw [physicalOccupationMeasure_apply _ _ _ _ MeasurableSet.univ]
  apply (lintegral_mono (fun t => kernelXV_mass_le_one E (toNNReal t) z)).trans_eq
  simp

end

/-- The conservative full-space kernel gives occupation mass exactly equal to elapsed time. -/
theorem physicalOccupationMeasure_mass_eq {lam Lam : ℝ} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (z : Z) (T : ℝ) : physicalOccupationMeasure E z T univ = ENNReal.ofReal T := by
  rw [physicalOccupationMeasure_apply _ _ _ _ MeasurableSet.univ]
  simp only [kernelXV_mass_one hlam A E hE, lintegral_const, one_mul,
    Measure.restrict_apply_univ, volume_Ioc, sub_zero]

/-- Every finite observation window gives a genuinely finite occupation measure. -/
instance physicalOccupationMeasure_isFinite (E : FullSpaceEvolution) (z : Z) (T : ℝ) :
    IsFiniteMeasure (physicalOccupationMeasure E z T) :=
  ⟨(physicalOccupationMeasure_mass_le E z T).trans_lt ENNReal.ofReal_lt_top⟩

/-- Integrable signed occupation tests equal the actual iterated kernel integral. -/
theorem physicalOccupationMeasure_integral (E : FullSpaceEvolution) (z : Z) (T : ℝ)
    (f : Z → ℝ) (hf : Integrable f (physicalOccupationMeasure E z T)) :
    (∫ w, f w ∂physicalOccupationMeasure E z T) =
      ∫ t in Ioc 0 T, ∫ w, f w ∂kernelXV E (toNNReal t) z := by
  rw [physicalOccupationMeasure, Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply, physicalElapsedKernel, Kernel.coe_mk] using
    ProbabilityTheory.Kernel.integral_comp hf
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic SectionTwo
/-- Time-dependent regularized absolute value in physical coordinates. -/
def velocityHeatProfile (R Lam T : ℝ) (p : Point) : ℝ :=
  velocityConvexProfile (R + 2 * Lam * (T - p.time)) (p.velocity 0)

/-- Bounded cancellation of two convex profiles, in evolution coordinates. -/
def velocityOccupationBarrier (r Lam T : ℝ) (p : Point) : ℝ :=
  velocityHeatProfile (r ^ 2) Lam T (terminalPhysicalPoint p) -
    velocityHeatProfile (r ^ 2) 0 T (terminalPhysicalPoint p)

/-- The cancellation barrier is continuous, including the terminal slice. -/
theorem velocityOccupationBarrier_continuous (r Lam T : ℝ) :
    Continuous (velocityOccupationBarrier r Lam T) := by
  unfold velocityOccupationBarrier velocityHeatProfile velocityConvexProfile
  apply Continuous.sub <;> apply continuous_sqrt.comp <;>
    exact (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_time))).add
        ((continuous_apply 0).comp continuous_position |>.pow 2)

/-- Slice regularity holds throughout the past when the regularization is positive. -/
theorem velocityOccupationBarrier_regular {r Lam : ℝ} (hr : 0 < r) (hLam : 0 ≤ Lam)
    (T : ℝ) (p : Point) (hp : p.time ≤ T) :
    IsSliceRegularAt (velocityOccupationBarrier r Lam T) p := by
  apply IsSliceRegularAt.of_contDiffAt
  change ContDiffAt ℝ 2 (fun q : ℝ × (Vec 1 × Vec 1) =>
    sqrt (r ^ 2 + 2 * Lam * (T - q.1) + (q.2.1 0) ^ 2) -
      sqrt (r ^ 2 + 2 * 0 * (T - q.1) + (q.2.1 0) ^ 2)) _
  apply ContDiffAt.sub
  · apply ContDiffAt.sqrt (by fun_prop)
    have hh := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLam)
      (sub_nonneg.mpr hp)
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (p.position 0)])
  · apply ContDiffAt.sqrt (by fun_prop)
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg (p.position 0)])

/-- The cancellation is nonnegative and uniformly bounded by the square-root time scale. -/
theorem velocityOccupationBarrier_bounds {r Lam : ℝ} (_hr : 0 < r) (hLam : 0 ≤ Lam)
    (T : ℝ) (p : Point) (hp : p.time ≤ T) :
    0 ≤ velocityOccupationBarrier r Lam T p ∧
      velocityOccupationBarrier r Lam T p ≤ sqrt (2 * Lam * (T - p.time)) := by
  have h := velocityConvexProfile_increment (sq_nonneg r)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLam)
      (sub_nonneg.mpr hp)) (p.position 0)
  simpa only [velocityOccupationBarrier, velocityHeatProfile, terminalPhysicalPoint,
    mul_zero, zero_mul, add_zero] using h

/-- Exact operator of the expanding regularized absolute value. -/
theorem velocityHeatProfile_operator {R Lam T : ℝ} (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) (a : ℝ → ℝ → ℝ) :
    forwardScalarOperator a (velocityHeatProfile R Lam T) p =
      -Lam / sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) +
        a (p.position 0) (p.velocity 0) *
          (R + 2 * Lam * (T - p.time)) /
            sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) ^ 3 := by
  have hp : 0 < R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2 :=
    add_pos_of_pos_of_nonneg hR (sq_nonneg _)
  have ht : kineticTimeDerivative (velocityHeatProfile R Lam T) p =
      -Lam / sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) := by
    have hd : HasDerivAt (fun t : ℝ => R + 2 * Lam * (T - t) + (p.velocity 0) ^ 2)
        (-2 * Lam) p.time := by
      convert (((hasDerivAt_const p.time T).sub (hasDerivAt_id p.time)).const_mul
        (2 * Lam) |>.const_add R |>.add_const ((p.velocity 0) ^ 2)) using 1
      · funext t
        rfl
      · ring
    have hh := hd.sqrt (ne_of_gt hp)
    unfold kineticTimeDerivative velocityHeatProfile velocityConvexProfile
    rw [hh.deriv]
    field_simp
  have hx : kineticPositionGradient (velocityHeatProfile R Lam T) p 0 = 0 := by
    rw [kineticPositionGradient_scalar]
    change deriv (fun _ : ℝ => velocityHeatProfile R Lam T p) (p.position 0) = 0
    exact deriv_const _ _
  have hv : kineticVelocityHessian (velocityHeatProfile R Lam T) p 0 0 =
      (R + 2 * Lam * (T - p.time)) /
        sqrt (R + 2 * Lam * (T - p.time) + (p.velocity 0) ^ 2) ^ 3 := by
    rw [kineticVelocityHessian_scalar]
    exact velocityConvexProfile_second_deriv hR _
  rw [forwardScalarOperator, ht, hx, hv]
  ring

/-- Each expanding profile is slice regular on its positive-parameter region. -/
theorem velocityHeatProfile_native_regular (R Lam T : ℝ) (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) :
    IsSliceRegularAt (velocityHeatProfile R Lam T ∘ terminalPhysicalPoint) p := by
  apply IsSliceRegularAt.of_contDiffAt
  apply ContDiffAt.sqrt (by fun_prop)
  exact ne_of_gt (add_pos_of_pos_of_nonneg hR (sq_nonneg _))

/-- The expanding convex profile is a supersolution under the coefficient upper bound. -/
theorem velocityHeatProfile_operator_nonpos {R Lam T : ℝ} (p : Point)
    (hR : 0 < R + 2 * Lam * (T - p.time)) (hLam : 0 ≤ Lam)
    (a : ℝ → ℝ → ℝ) (ha : a (p.position 0) (p.velocity 0) ≤ Lam) :
    forwardScalarOperator a (velocityHeatProfile R Lam T) p ≤ 0 := by
  rw [velocityHeatProfile_operator p hR]
  let Q := R + 2 * Lam * (T - p.time)
  have hp : 0 < Q + (p.velocity 0) ^ 2 := add_pos_of_pos_of_nonneg hR (sq_nonneg _)
  have hs := sqrt_pos.2 hp
  have hsq := sq_sqrt hp.le
  have he : -Lam / sqrt (Q + (p.velocity 0) ^ 2) +
      a (p.position 0) (p.velocity 0) * Q /
        sqrt (Q + (p.velocity 0) ^ 2) ^ 3 =
      (a (p.position 0) (p.velocity 0) * Q - Lam * (Q + (p.velocity 0) ^ 2)) /
        sqrt (Q + (p.velocity 0) ^ 2) ^ 3 := by
    field_simp
    nlinarith
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg
  · have hh := mul_le_mul_of_nonneg_right ha hR.le
    nlinarith [mul_nonneg hLam (sq_nonneg (p.velocity 0))]
  · positivity

/-- The bounded cancellation has a strictly negative forcing on the velocity band. -/
theorem velocityOccupationBarrier_operator {lam Lam r : ℝ} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (hr : 0 < r) (T : ℝ) (p : Point)
    (hp : p.time ≤ T) :
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (velocityOccupationBarrier r Lam T) p ≤
        -lam * (r ^ 2 / sqrt (r ^ 2 + (p.position 0) ^ 2) ^ 3) := by
  have hLam : 0 ≤ Lam := (hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  have hR : 0 < r ^ 2 + 2 * Lam * (T - p.time) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
      (mul_nonneg (mul_nonneg (by norm_num) hLam) (sub_nonneg.mpr hp))
  have h0 : 0 < r ^ 2 + 2 * 0 * (T - p.time) := by simpa using sq_pos_of_pos hr
  have he : velocityOccupationBarrier r Lam T =
      (fun p => (velocityHeatProfile (r ^ 2) Lam T ∘ terminalPhysicalPoint) p -
        (velocityHeatProfile (r ^ 2) 0 T ∘ terminalPhysicalPoint) p) := rfl
  rw [← viscousTransportedOperator_zero, he,
    viscousTransportedOperator_sub (velocityHeatProfile_native_regular _ _ _ p hR)
      (velocityHeatProfile_native_regular _ _ _ p h0),
    viscousTransportedOperator_zero, viscousTransportedOperator_zero,
    terminalPhysicalPoint_operator, terminalPhysicalPoint_operator,
    velocityHeatProfile_operator (terminalPhysicalPoint p) h0 A.a]
  have hh := velocityHeatProfile_operator_nonpos (terminalPhysicalPoint p) hR hLam
    A.a (A.bounds _ _).2
  have hl := (A.bounds (p.velocity 0) (p.position 0)).1
  have hd : 0 ≤ r ^ 2 / sqrt (r ^ 2 + (p.position 0) ^ 2) ^ 3 := by positivity
  dsimp only [terminalPhysicalPoint] at hh ⊢
  simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_div, zero_add]
  rw [mul_div_assoc]
  have hm := mul_le_mul_of_nonneg_right hl hd
  linarith
end

section
open Set MeasureTheory HypoellipticAleksandrov Parabolic SectionTwo Evolution Occupation
private theorem source_slice_regular {u : Point → ℝ} {D : Set Point}
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) (p : Point) (hp : p ∈ D) :
    IsSliceRegularAt u p := by
  have hx : (evolutionHomeomorph 1).symm p ∈ evolutionHomeomorph 1 ⁻¹' D := by simp_all
  have hj := hu.contDiffAt
    ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)
  have h := (hj.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
    (p.time, p.position, p.velocity) (evolutionProdCLE 1).symm.contDiff.contDiffAt
  apply IsSliceRegularAt.of_contDiffAt
  have heq : (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q)) =
      rawLift u := by
    funext q
    simp [evolutionHomeomorph, rawLift, KineticPoint.homeomorphProd,
      KineticPoint.isometryEquivProd, KineticPoint.equivProd]
    rfl
  change ContDiffAt ℝ 2
    (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q))
    (p.time, p.position, p.velocity) at h
  rwa [heq] at h

/-- A nonnegative supersolution bounds the actual compact interior source potential. -/
theorem velocity_duhamel_le_barrier
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution)
    (hE : IsFullSpaceEvolution A E) (T : ℝ) (g q : Point → ℝ)
    (hgn : ∀ p, 0 ≤ g p)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T)
    (hqc : Continuous q) (hqr : ∀ p, p.time ≤ T → IsSliceRegularAt q p)
    (hqn : ∀ p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ -g p)
    (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T) :
    duhamelPotential E.2 T g p₀ ≤ q p₀ := by
  obtain ⟨⟨-, C, -, hCb⟩, -, hsm, -, heq, hc, ht, hl, -⟩ :=
    kinetic_duhamel hH (by omega) autonomousWholeDomain_admissible (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T g hgn hgs hgc hgU
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible
  have hD := isOpen_duhamelCylinder (γ := fun _ => 0) hΩ continuous_const T
  have hs : movingClosedSlab autonomousWholeDomain (fun _ => 0) p₀.time T ⊆
      evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have ha : movingActiveSlab autonomousWholeDomain (fun _ => 0) p₀.time T ⊆
      evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hreg := fun p hp => source_slice_regular hD hsm p (ha hp)
  have hmax := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
    (a := p₀.time) (T := T) (u := fun p => duhamelPotential E.2 T g p - q p)
    ⟨C, fun p hp => by
      have h1 := (le_abs_self (duhamelPotential E.2 T g p)).trans (hCb p)
      have h2 := hqn p (hs hp)
      linarith only [h1, h2]⟩
    ((hc.mono hs).sub hqc.continuousOn)
    (fun p hp => (hreg p hp).sub (hqr p hp.2.1.le))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hqr p hp.2.1.le),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero, heq p (ha hp)]
      have h := hqo p (ha hp)
      linarith only [h])
    (fun p hp hpt => by rw [ht p hpt]; linarith only [hqn p (hs hp)])
    (fun p hp hpf => by rw [hl p hpf]; linarith only [hqn p (hs hp)])
  exact sub_nonpos.mp (hmax p₀ ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩)
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set MeasureTheory SectionTwo
/-- Positive forcing density supplied by the convex velocity profile. -/
def velocityOccupationDensity (r v : ℝ) : ℝ :=
  r ^ 2 / sqrt (r ^ 2 + v ^ 2) ^ 3

/-- The convex forcing density is smooth. -/
theorem velocityOccupationDensity_contDiff {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (velocityOccupationDensity r) := by
  apply contDiff_const.div
    (((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun v => ne_of_gt (by nlinarith [sq_pos_of_pos hr, sq_nonneg v]))).pow 3)
  intro v
  exact pow_ne_zero _ (ne_of_gt (sqrt_pos.2
    (by nlinarith [sq_pos_of_pos hr, sq_nonneg v])))

/-- The forcing density is nonnegative everywhere. -/
theorem velocityOccupationDensity_nonneg (r v : ℝ) : 0 ≤ velocityOccupationDensity r v := by
  unfold velocityOccupationDensity
  positivity

/-- A smooth compact unit probe multiplied by the density is a valid compact source. -/
theorem velocity_profile_source_bound (hH : HormanderHypoellipticityStatement)
    {lam Lam r : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (hr : 0 < r) (T : ℝ)
    (f : ℝ × EvolutionAmbientState 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ {q | q.1 < T})
    (hf01 : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (p : Point) (hp : p.time < T) :
    duhamelPotential E.2 T
      (fun q => f (q.time, q.position, q.velocity) *
        (lam * velocityOccupationDensity r (q.position 0))) p ≤
      sqrt (2 * Lam * (T - p.time)) := by
  let g := fun q : Point => f (q.time, q.position, q.velocity) *
    (lam * velocityOccupationDensity r (q.position 0))
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g) := by
    exact hf.mul (contDiff_const.mul ((velocityOccupationDensity_contDiff hr).comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst)))
  have hc : HasCompactSupport g :=
    (hfc.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hu : tsupport g ⊆ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T := by
    intro q hq
    have hqf := tsupport_mul_subset_left hq
    have hraw : (q.time, q.position, q.velocity) ∈ tsupport f := by
      exact tsupport_comp_subset_preimage f
        (KineticPoint.homeomorphProd 1).continuous hqf
    refine ⟨hfU hraw, ?_⟩
    change q.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) q.time
    rw [movingDomain_wholeSpace]
    trivial
  have hLn := hlam.le.trans hLam
  have hpoint : p ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T := by
    refine ⟨hp, ?_⟩
    change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
    rw [movingDomain_wholeSpace]
    trivial
  have hb := velocity_duhamel_le_barrier hH hlam hLam A E hE T g
    (velocityOccupationBarrier r Lam T)
    (fun q => mul_nonneg (hf01 _).1
      (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r _))) hgs hc hu
    (velocityOccupationBarrier_continuous r Lam T)
    (velocityOccupationBarrier_regular hr hLn T)
    (fun q hq => (velocityOccupationBarrier_bounds hr hLn T q hq.1).1)
    (fun q hq => by
      have he := velocityOccupationBarrier_operator hlam A hr T q hq.1.le
      have hm := mul_le_mul_of_nonneg_right (hf01 (q.time, q.position, q.velocity)).2
        (mul_nonneg hlam.le (velocityOccupationDensity_nonneg r (q.position 0)))
      change _ ≤ -(f _ * (lam * velocityOccupationDensity r (q.position 0)))
      change _ ≤ -lam * velocityOccupationDensity r (q.position 0) at he
      linarith) p hpoint
  exact hb.trans (velocityOccupationBarrier_bounds hr hLn T p hp.le).2
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
