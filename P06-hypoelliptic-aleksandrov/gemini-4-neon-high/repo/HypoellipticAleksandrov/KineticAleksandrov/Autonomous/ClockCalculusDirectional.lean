module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PDEFoundation.Measure.OneDimensionalCoordinate
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Filter Matrix
open Set MeasureTheory
open scoped Topology

/-- The existing physical one-dimensional spacetime carrier. -/
abbrev Point := KineticPoint 1

/-- Smooth scalar coefficients with the source pointwise ellipticity bounds. -/
structure SmoothAutonomous (lam Lam : ℝ) where
  a : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a)
  bounds : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam

/-- A source velocity interval, with ordered finite endpoints. -/
structure Interval where
  lo : ℝ
  hi : ℝ
  ordered : lo < hi

/-- The open interval denoted by the endpoint data. -/
def Interval.carrier (H : Interval) : Set ℝ := Ioo H.lo H.hi

/-- Clock data; the radius restriction is exactly that of `l:clock`. -/
structure Clock where
  vbar : ℝ
  r : ℝ
  nonzero : vbar ≠ 0
  positive : 0 < r
  radius : r ≤ (2 / 3 : ℝ) * |vbar|

variable (c : Clock)

/-- Closed core velocity interval. -/
def Clock.core (c : Clock) : Set ℝ :=
  Icc (c.vbar - c.r / 4) (c.vbar + c.r / 4)

/-- Open entrance velocity interval. -/
def Clock.entrance (c : Clock) : Set ℝ :=
  Ioo (c.vbar - c.r / 2) (c.vbar + c.r / 2)

/-- Open active velocity interval. -/
def Clock.active (c : Clock) : Set ℝ :=
  Ioo (c.vbar - 3 * c.r / 4) (c.vbar + 3 * c.r / 4)

/-- Normalized active velocity interval. -/
def normalizedActive : Set ℝ := Ioo (-3 / 4 : ℝ) (3 / 4)

section
variable (a : ℝ → ℝ → ℝ)
include a

/-- Lift the scalar autonomous coefficient to the full coefficient carrier. -/
def autonomousCoefficient : FullKineticCoefficient 1 :=
  fun _ x v _ _ => a (x 0) (v 0)

/-- Exchange physical position and velocity for the Section Two evolution carrier. -/
def evolutionCoefficient : FullKineticCoefficient 1 :=
  fun _ y z _ _ => a (z 0) (y 0)

/-- Source reflection of an autonomous coefficient. -/
def reflectedAutonomous : ℝ → ℝ → ℝ :=
  fun x v => a (-x) v

/-- The scalar forward operator, retaining the kinetic derivative evaluators. -/
def forwardScalarOperator (u : Point → ℝ) (p : Point) : ℝ :=
  Parabolic.kineticTimeDerivative u p +
    p.velocity 0 * Parabolic.kineticPositionGradient u p 0 +
      a (p.position 0) (p.velocity 0) * Parabolic.kineticVelocityHessian u p 0 0

end

/-- A compact smooth majorant with integral at most twice the interval length. -/
theorem exists_capacity_cutoff (E : Interval) :
    ∃ chi : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ Ioo (E.lo - (E.hi - E.lo) / 2) (E.hi + (E.hi - E.lo) / 2) ∧
      (∀ v, 0 ≤ chi v ∧ chi v ≤ 1) ∧ (∀ v ∈ Icc E.lo E.hi, chi v = 1) ∧
      (∫ v, chi v) ≤ 2 * (E.hi - E.lo) := by
  let a := E.lo - (E.hi - E.lo) / 2
  let b := E.hi + (E.hi - E.lo) / 2
  have hsub : Icc E.lo E.hi ⊆ Ioo a b := by
    intro v hv
    dsimp only [a, b]
    constructor <;> linarith [E.ordered, hv.1, hv.2]
  obtain ⟨chi, hs, hc, hsup, h01, h1⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen (isCompact_Icc : IsCompact (Icc E.lo E.hi))
      isOpen_Ioo hsub
  refine ⟨chi, hs, hc, hsup, h01, h1, ?_⟩
  have hi : Integrable chi volume := hs.continuous.integrable_of_hasCompactSupport hc
  have he : (∫ v, chi v) = ∫ v in Ioo a b, chi v := by
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun v hv => image_eq_zero_of_notMem_tsupport (fun ht => hv (hsup ht)))).symm
  rw [he]
  have hm := integral_mono (hi.restrict (s := Ioo a b)) (integrable_const (1 : ℝ))
    (fun v => (h01 v).2)
  have hab : 0 ≤ b - a := by dsimp only [a, b]; linarith [E.ordered]
  have hv : (∫ _v in Ioo a b, (1 : ℝ)) = b - a := by simp_all
  rw [hv] at hm
  exact hm.trans_eq (by dsimp only [a, b]; ring)

/-- A smooth real function has a smooth integral primitive. -/
theorem capacity_primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun v => ∫ x in a..v, f x) := by
  have hd (v : ℝ) :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable a v)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun v => (hd v).differentiableAt, ?_⟩
  have he := funext fun v => (hd v).deriv
  rwa [he]

/-- The cumulative integral of a nonnegative compactly supported function is bounded
by its total integral when its support lies to the right of the starting point. -/
theorem capacity_cumulative_bounds {f : ℝ → ℝ} {a : ℝ}
    (hi : Integrable f volume) (hn : ∀ v, 0 ≤ f v)
    (hs : tsupport f ⊆ Ioi a) (v : ℝ) :
    0 ≤ (∫ x in a..v, f x) ∧ (∫ x in a..v, f x) ≤ ∫ x, f x := by
  by_cases hav : a ≤ v
  · rw [intervalIntegral.integral_of_le hav]
    exact ⟨integral_nonneg (fun x => hn x),
      setIntegral_le_integral hi (Eventually.of_forall hn)⟩
  · have hva : v ≤ a := (not_le.mp hav).le
    have hz : (∫ x in v..a, f x) = 0 := by
      rw [intervalIntegral.integral_of_le hva]
      apply integral_eq_zero_of_ae
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact Eventually.of_forall fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun ht => (not_lt_of_ge hx.2) (hs ht))
    rw [intervalIntegral.integral_symm, hz, neg_zero]
    exact ⟨le_rfl, integral_nonneg hn⟩

/-- A smooth convex test with second derivative twice a compact interval majorant. -/
theorem exists_capacity_test (E : Interval) :
    ∃ chi Phi : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      (∀ v, 0 ≤ chi v ∧ chi v ≤ 1) ∧ (∀ v ∈ Icc E.lo E.hi, chi v = 1) ∧
      (∫ v, chi v) ≤ 2 * (E.hi - E.lo) ∧ ContDiff ℝ (⊤ : ℕ∞) Phi ∧
      (∀ v, deriv (deriv Phi) v = 2 * chi v) ∧
      (∀ v, |deriv Phi v| ≤ 2 * (E.hi - E.lo)) := by
  obtain ⟨chi, hs, hc, hsup, hn, h1, hm⟩ := exists_capacity_cutoff E
  let a := E.lo - (E.hi - E.lo) / 2
  let F : ℝ → ℝ := fun v => 2 * (∫ x in a..v, chi x) - ∫ x, chi x
  let Phi : ℝ → ℝ := fun v => ∫ x in 0..v, F x
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_const.mul (capacity_primitive_smooth hs a)).sub contDiff_const
  have hdF (v : ℝ) : HasDerivAt F (2 * chi v) v := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hs.continuous.intervalIntegrable a v)
      hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
    exact (hd.const_mul 2).sub_const _
  have hdPhi (v : ℝ) :=
    intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable 0 v)
      hF.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuous.continuousAt
  have he := funext fun v => (hdPhi v).deriv
  refine ⟨chi, Phi, hs, hc, hn, h1, hm, capacity_primitive_smooth hF 0, ?_, ?_⟩
  · intro v
    rw [he]
    exact (hdF v).deriv
  · intro v
    rw [he]
    have hi : Integrable chi volume := hs.continuous.integrable_of_hasCompactSupport hc
    have hsupport : tsupport chi ⊆ Ioi a := fun x hx => (hsup hx).1
    obtain ⟨hlo, hhi⟩ := capacity_cumulative_bounds hi (fun x => (hn x).1) hsupport v
    have ht : 0 ≤ ∫ x, chi x := integral_nonneg (fun x => (hn x).1)
    dsimp only [F]
    apply abs_le.mpr
    constructor <;> linarith

/-- The position clock of `e:clock`. -/
def Clock.map (c : Clock) (e p : Point) : Point :=
  ⟨(p.position 0 - e.position 0) / (c.vbar * c.r ^ 2),
    fun _ => (p.position 0 - e.position 0 - c.vbar * (p.time - e.time)) / c.r ^ 3,
    fun _ => (p.velocity 0 - c.vbar) / c.r⟩

/-- The literal inverse position clock of `e:clock-inverse`. -/
def Clock.inverse (c : Clock) (e p : Point) : Point :=
  ⟨e.time + c.r ^ 2 * p.time - c.r ^ 3 / c.vbar * p.position 0,
    fun _ => e.position 0 + c.vbar * c.r ^ 2 * p.time,
    fun _ => c.vbar + c.r * p.velocity 0⟩

/-- Applying the inverse after the clock recovers the physical point. -/
theorem Clock.inverse_map (e p : Point) : c.inverse e (c.map e p) = p := by
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  ext i
  · simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring

/-- Applying the clock after its inverse recovers the normalized point. -/
theorem Clock.map_inverse (e p : Point) : c.map e (c.inverse e p) = p := by
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  ext i
  · simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [Clock.inverse, Clock.map]
    field_simp [hr, hv]
    ring

/-- The clock is a global equivalence; its strip restriction is supplied below. -/
def Clock.equiv (c : Clock) (e : Point) : Point ≃ Point where
  toFun := c.map e
  invFun := c.inverse e
  left_inv := c.inverse_map e
  right_inv := c.map_inverse e

/-- Active velocity membership is exactly normalized active velocity membership. -/
theorem Clock.mem_active_iff (v : ℝ) :
    v ∈ c.active ↔ (v - c.vbar) / c.r ∈ normalizedActive := by
  simp only [Clock.active, normalizedActive, mem_Ioo]
  rw [lt_div_iff₀ c.positive, div_lt_iff₀ c.positive]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

section
variable {v : ℝ} (hv : v ∈ c.active)
include hv

/-- Velocity in the active interval differs from the centre by less than half its size. -/
theorem Clock.active_distance :
    |v - c.vbar| < |c.vbar| / 2 := by
  have hp := abs_pos.mpr c.nonzero
  have hh : |v - c.vbar| < 3 * c.r / 4 := by
    rw [abs_lt]
    exact ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  linarith only [hh, c.radius]

/-- The two source absolute-velocity bounds on the active interval. -/
theorem Clock.active_abs_bounds :
    |c.vbar| / 2 ≤ |v| ∧ |v| ≤ 3 * |c.vbar| / 2 := by
  have hd := c.active_distance hv
  have h1 := abs_sub_abs_le_abs_sub c.vbar v
  have ht := abs_add_le (v - c.vbar) c.vbar
  rw [sub_add_cancel] at ht
  rw [abs_sub_comm] at h1
  constructor <;> linarith only [hd, h1, ht]

end

/-- The affine clock is continuous for the existing physical topology. -/
theorem Clock.continuous_map (e : Point) : Continuous (c.map e) := by
  have hx : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  have hv : Continuous (fun p : Point => p.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  exact KineticPoint.continuous_mk
    ((hx.sub continuous_const).div_const _)
    (continuous_pi fun _ =>
      ((hx.sub continuous_const).sub (continuous_const.mul
        (continuous_time.sub continuous_const))).div_const _)
    (continuous_pi fun _ => (hv.sub continuous_const).div_const _)

/-- The inverse affine clock is continuous too. -/
theorem Clock.continuous_inverse (e : Point) : Continuous (c.inverse e) := by
  have hx : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  have hv : Continuous (fun p : Point => p.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  exact KineticPoint.continuous_mk
    ((continuous_const.add (continuous_const.mul continuous_time)).sub
      (continuous_const.mul hx))
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_time))
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul hv))

/-- The clock homeomorphism uses the same maps as the algebraic inverse theorem. -/
def Clock.homeomorph (c : Clock) (e : Point) : Point ≃ₜ Point where
  toEquiv := c.equiv e
  continuous_toFun := c.continuous_map e
  continuous_invFun := c.continuous_inverse e

/-- Physical scalar coordinates on the existing kinetic point carrier. -/
def scalarCoordinates (p : Point) : Fin 3 → ℝ := ![p.time, p.position 0, p.velocity 0]

/-- Reconstruct a kinetic point from scalar coordinates. -/
def scalarPoint (p : Fin 3 → ℝ) : Point := ⟨p 0, fun _ => p 1, fun _ => p 2⟩

/-- Scalar coordinates retain all information on the one-dimensional kinetic carrier. -/
theorem scalarPoint_coordinates (p : Point) : scalarPoint (scalarCoordinates p) = p := by
  ext i
  · rfl
  · have hi := Fin.eq_zero i
    subst i
    rfl
  · have hi := Fin.eq_zero i
    subst i
    rfl

/-- The coordinate reconstruction is an inverse in the other direction as well. -/
theorem scalarCoordinates_point (p : Fin 3 → ℝ) : scalarCoordinates (scalarPoint p) = p := by
  ext i
  fin_cases i <;> rfl

/-- The actual matrix of the inverse clock's linear part. -/
def Clock.inverseMatrix (c : Clock) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c.r ^ 2, -(c.r ^ 3 / c.vbar), 0;
    c.vbar * c.r ^ 2, 0, 0;
    0, 0, c.r]

/-- The inverse clock written on native scalar coordinates. -/
def Clock.inverseCoordinates (c : Clock) (e : Point) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  scalarCoordinates (c.inverse e (scalarPoint q))

/-- Its linear part plus its physical starting-point translation is exactly the inverse clock. -/
theorem Clock.inverseCoordinates_eq (e : Point) (q : Fin 3 → ℝ) :
    c.inverseCoordinates e q = c.inverseMatrix.mulVec q + ![e.time, e.position 0, c.vbar] := by
  ext i
  fin_cases i <;>
    simp [Clock.inverseCoordinates, Clock.inverseMatrix, Clock.inverse,
      scalarCoordinates, scalarPoint, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The inverse clock determinant is positive and equals the source factor `r^6`. -/
theorem Clock.det_inverseMatrix : c.inverseMatrix.det = c.r ^ 6 := by
  simp [Clock.inverseMatrix, det_fin_three]
  field_simp [c.nonzero]

/-- The absolute Jacobian of the inverse is exactly the source normalization. -/
theorem Clock.abs_det_inverseMatrix : |c.inverseMatrix.det| = c.r ^ 6 := by
  rw [c.det_inverseMatrix, abs_of_nonneg (pow_nonneg c.positive.le 6)]

/-- In scalar coordinates, the inverse clock pushes volume to `r^(-6)` times volume. -/
theorem Clock.map_inverseCoordinates_volume (e : Point) :
    Measure.map (c.inverseCoordinates e) volume =
      ENNReal.ofReal ((c.r ^ 6)⁻¹) • (volume : Measure (Fin 3 → ℝ)) := by
  have hdet : c.inverseMatrix.det ≠ 0 := by
    rw [c.det_inverseMatrix]
    exact pow_ne_zero _ (ne_of_gt c.positive)
  have heq : c.inverseCoordinates e =
      (fun p : Fin 3 → ℝ => p + ![e.time, e.position 0, c.vbar]) ∘
        toLin' c.inverseMatrix := by
    funext q
    exact c.inverseCoordinates_eq e q
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul _ (by fun_prop),
    map_add_right_eq_self]
  rw [abs_inv, c.abs_det_inverseMatrix]

/-- The literal scalar-coordinate measurable equivalence. -/
def scalarMeasurableEquiv : Point ≃ᵐ (Fin 3 → ℝ) where
  toFun := scalarCoordinates
  invFun := scalarPoint
  left_inv := scalarPoint_coordinates
  right_inv := scalarCoordinates_point
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact continuous_time.measurable
    · exact (continuous_apply 0 |>.comp continuous_position).measurable
    · exact (continuous_apply 0 |>.comp continuous_velocity).measurable
  measurable_invFun := by
    change Measurable ((KineticPoint.equivProd 1).symm ∘
      fun p : Fin 3 → ℝ => (p 0, (fun _ => p 1, fun _ => p 2)))
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_pi_apply 0).prodMk
        ((Measurable.of_eval fun _ => measurable_pi_apply 1).prodMk
          (Measurable.of_eval fun _ => measurable_pi_apply 2)))

/-- The scalar coordinates preserve the source product volume without any factor. -/
theorem scalarCoordinates_volumePreserving :
    MeasurePreserving scalarMeasurableEquiv volume volume := by
  have hp := KineticPoint.measurePreserving_equivProd 1
  have hv := PDE.volumePreserving_vecOneEquivReal.prod
    PDE.volumePreserving_vecOneEquivReal
  have ht := (MeasurePreserving.id (volume : Measure ℝ)).prod hv
  have hf := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have hh := (MeasurePreserving.id (volume : Measure ℝ)).prod hf
  have hs := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hm := hs.comp (hh.comp (ht.comp hp))
  apply hm.congr scalarMeasurableEquiv.measurable
  apply Eventually.of_forall
  intro p
  ext i
  fin_cases i <;> rfl

/-- The inverse clock rescales the actual kinetic volume, not a replacement measure. -/
theorem Clock.map_inverse_volume (e : Point) :
    Measure.map (c.inverse e) volume = ENNReal.ofReal ((c.r ^ 6)⁻¹) •
      (volume : Measure Point) := by
  have hpoint := scalarCoordinates_volumePreserving.symm
  have heq : c.inverse e = scalarPoint ∘ c.inverseCoordinates e ∘ scalarCoordinates := by rfl
  have hc : Measurable scalarCoordinates := scalarMeasurableEquiv.measurable
  have hp : Measurable scalarPoint := scalarMeasurableEquiv.symm.measurable
  have hi : Measurable (c.inverseCoordinates e) := by
    rw [show c.inverseCoordinates e = fun p =>
      toLin' c.inverseMatrix p + ![e.time, e.position 0, c.vbar] from
        funext (c.inverseCoordinates_eq e)]
    fun_prop
  have hm : Measure.map scalarCoordinates volume = volume :=
    scalarCoordinates_volumePreserving.map_eq
  rw [heq, ← Measure.map_map hp (hi.comp hc), ← Measure.map_map hi hc,
    hm, c.map_inverseCoordinates_volume,
    Measure.map_smul _ hp.aemeasurable]
  exact congrArg (fun m => ENNReal.ofReal ((c.r ^ 6)⁻¹) • m) hpoint.map_eq

/-- The forward clock in the same native scalar coordinates as its inverse. -/
def Clock.mapCoordinates (c : Clock) (e : Point) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  scalarCoordinates (c.map e (scalarPoint q))

/-- Smoothness of the global forward coordinate map. -/
theorem Clock.mapCoordinates_smooth (e : Point) :
    ContDiff ℝ (⊤ : ℕ∞) (c.mapCoordinates e) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    dsimp [Clock.mapCoordinates, Clock.map, scalarCoordinates, scalarPoint] <;> fun_prop

/-- In the forward direction the source volume formula has factor `r^6`. -/
theorem Clock.map_volume (e : Point) :
    Measure.map (c.map e) volume = ENNReal.ofReal (c.r ^ 6) •
      (volume : Measure Point) := by
  have hr := pow_pos c.positive 6
  have hs : ENNReal.ofReal (c.r ^ 6) • Measure.map (c.inverse e) volume =
      (volume : Measure Point) := by
    rw [c.map_inverse_volume, smul_smul, ← ENNReal.ofReal_mul hr.le,
      mul_inv_cancel₀ (ne_of_gt hr), ENNReal.ofReal_one, one_smul]
  have heq : c.map e ∘ c.inverse e = id := funext (c.map_inverse e)
  calc
    Measure.map (c.map e) volume =
        Measure.map (c.map e) (ENNReal.ofReal (c.r ^ 6) •
          Measure.map (c.inverse e) volume) := congrArg (Measure.map (c.map e)) hs.symm
    _ = ENNReal.ofReal (c.r ^ 6) • volume := by
      rw [Measure.map_smul _ (c.continuous_map e).measurable.aemeasurable,
        Measure.map_map (c.continuous_map e).measurable
          (c.continuous_inverse e).measurable, heq, Measure.map_id]

/-- The normalized autonomous diffusion, independent of the old time coordinate `z`. -/
def Clock.diffusion (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) (s y : ℝ) : ℝ :=
  |c.vbar| * a (e.position 0 + c.vbar * c.r ^ 2 * s) (c.vbar + c.r * y) /
    |c.vbar + c.r * y|

/-- The normalized transport drift from `e:clock-coefficients`. -/
def Clock.drift (c : Clock) (y : ℝ) : ℝ := |c.vbar| * y / |c.vbar + c.r * y|

section
variable {y : ℝ} (hy : |y| < 1)
include hy

/-- Uniform denominator bounds in the entire cutoff region. -/
theorem Clock.normalized_abs_bounds :
    |c.vbar| / 3 ≤ |c.vbar + c.r * y| ∧
      |c.vbar + c.r * y| ≤ 5 * |c.vbar| / 3 := by
  have hmul : |c.r * y| ≤ c.r := by
    rw [abs_mul, abs_of_pos c.positive]
    exact mul_le_of_le_one_right c.positive.le hy.le
  have ht := abs_add_le c.vbar (c.r * y)
  have hl := abs_sub_abs_le_abs_sub c.vbar (c.vbar + c.r * y)
  have heq : |c.vbar - (c.vbar + c.r * y)| = |c.r * y| := by norm_num
  rw [heq] at hl
  constructor <;> linarith only [hmul, ht, hl, c.radius]

/-- The denominator cannot vanish on the cutoff region. -/
theorem Clock.normalized_ne_zero :
    c.vbar + c.r * y ≠ 0 := by
  have hb := (c.normalized_abs_bounds hy).1
  have hp := abs_pos.mpr c.nonzero
  apply abs_pos.mp
  linarith

end

/-- Smoothness of the raw diffusion on the source cutoff region. -/
theorem Clock.diffusion_contDiffAt {lam Lam : ℝ} (c : Clock)
    (A : SmoothAutonomous lam Lam) (e : Point) (q : ℝ × ℝ)
    (hq : c.vbar + c.r * q.2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (c.diffusion A.a e)) q := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ =>
      (e.position 0 + c.vbar * c.r ^ 2 * q.1, c.vbar + c.r * q.2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd))
  exact (contDiffAt_const.mul (A.smooth.comp hs).contDiffAt).div
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).abs hq)
    (abs_ne_zero.mpr hq)

/-- The normalized diffusion obeys the source bounds on `|y| < 1`. -/
theorem Clock.diffusion_bounds {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (c : Clock) (A : SmoothAutonomous lam Lam) (e : Point) (s y : ℝ) (hy : |y| < 1) :
    3 * lam / 5 ≤ c.diffusion A.a e s y ∧ c.diffusion A.a e s y ≤ 3 * Lam := by
  have hv := abs_pos.mpr c.nonzero
  have hd := abs_pos.mpr (c.normalized_ne_zero hy)
  have hb := c.normalized_abs_bounds hy
  have ha := A.bounds (e.position 0 + c.vbar * c.r ^ 2 * s) (c.vbar + c.r * y)
  change 3 * lam / 5 ≤ _ / _ ∧ _ / _ ≤ 3 * Lam
  constructor
  · rw [le_div_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_left hb.2 hlam.le
    have h2 := mul_le_mul_of_nonneg_left ha.1 hv.le
    nlinarith
  · rw [div_le_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_left hb.1 (hlam.trans_le hLam).le
    have h2 := mul_le_mul_of_nonneg_left ha.2 hv.le
    nlinarith

section
variable {y : ℝ} (hy : |y| < 1)
include hy

/-- The centre and cutoff-region velocity have the same strict sign. -/
theorem Clock.normalized_sign :
    (0 < c.vbar → 0 < c.vbar + c.r * y) ∧
      (c.vbar < 0 → c.vbar + c.r * y < 0) := by
  have hmul : |c.r * y| ≤ c.r := by
    rw [abs_mul, abs_of_pos c.positive]
    exact mul_le_of_le_one_right c.positive.le hy.le
  have hh := abs_le.mp hmul
  constructor
  · intro hv
    have hr := c.radius
    rw [abs_of_pos hv] at hr
    linarith
  · intro hv
    have hr := c.radius
    rw [abs_of_neg hv] at hr
    linarith

/-- The exact derivative formula of the clock drift on the cutoff region. -/
theorem Clock.hasDerivAt_drift :
    HasDerivAt c.drift (c.vbar ^ 2 / (c.vbar + c.r * y) ^ 2) y := by
  have hne := c.normalized_ne_zero hy
  have hs := c.normalized_sign hy
  have ha : HasDerivAt (fun t : ℝ => c.vbar + c.r * t) c.r y := by
    simpa using! ((hasDerivAt_id y).const_mul c.r).const_add c.vbar
  have hn : HasDerivAt (fun t : ℝ => |c.vbar| * t) |c.vbar| y := by
    simpa using! (hasDerivAt_id y).const_mul |c.vbar|
  rcases lt_or_gt_of_ne c.nonzero with hv | hv
  · have hden := (hasDerivAt_abs_neg (hs.2 hv)).comp y ha
    have hd := hn.div hden (abs_ne_zero.mpr hne)
    convert! hd using 1
    simp
    rw [abs_of_neg hv, abs_of_neg (hs.2 hv)]
    field_simp
    ring
  · have hden := (hasDerivAt_abs_pos (hs.1 hv)).comp y ha
    have hd := hn.div hden (abs_ne_zero.mpr hne)
    convert! hd using 1
    simp
    rw [abs_of_pos hv, abs_of_pos (hs.1 hv)]
    field_simp
    ring

/-- The universal derivative bounds used in case (I). -/
theorem Clock.drift_deriv_bounds :
    (9 / 25 : ℝ) ≤ deriv c.drift y ∧ deriv c.drift y ≤ 9 := by
  rw [(c.hasDerivAt_drift hy).deriv]
  have hb := c.normalized_abs_bounds hy
  have hv := abs_pos.mpr c.nonzero
  have hd := abs_pos.mpr (c.normalized_ne_zero hy)
  have hp := sq_pos_of_ne_zero (c.normalized_ne_zero hy)
  have h1 :=
    pow_le_pow_left₀ hd.le hb.2 2
  have h2 : (|c.vbar| / 3) ^ 2 ≤ |c.vbar + c.r * y| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb.1 2
  simp only [div_pow, mul_pow, sq_abs] at h1 h2
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith only [h1]
  · rw [div_le_iff₀ hp]
    nlinarith only [h2]

end

/-- The scalar-coordinate direction corresponding to a named field. -/
def coordinateDirection (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The directional derivative in native scalar coordinates. -/
def directional (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f q d

/-- Exact derivative of a straight scalar-coordinate line. -/
theorem hasDerivAt_coordinateLine (q d : Fin 3 → ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun t : ℝ => q + (t-t₀) • d) d t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa using!
    (((hasDerivAt_id t).sub_const t₀).mul_const (d i)).const_add (q i)

section
variable (f : (Fin 3 → ℝ) → ℝ)

/-- The first chain rule along an affine line, with local differentiability only. -/
theorem deriv_coordinateLine (q d : Fin 3 → ℝ)
    (t₀ : ℝ) (hf : DifferentiableAt ℝ f q) :
    deriv (fun t => f (q + (t-t₀) • d)) t₀ = directional f d q := by
  have hq : q + (t₀-t₀) • d = q := by simp only [sub_self, zero_smul, add_zero]
  have hf' : HasFDerivAt f (fderiv ℝ f q) (q + (t₀-t₀) • d) := by
    simpa only [hq] using! hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt t₀ (hasDerivAt_coordinateLine q d t₀ t₀)
  simpa using! h.deriv

/-- The second directional chain rule; finite C-two regularity supplies the neighborhood. -/
theorem deriv_deriv_coordinateLine (q d : Fin 3 → ℝ)
    (t₀ : ℝ) (hf : ContDiffAt ℝ 2 f q) :
    deriv (deriv (fun t => f (q + (t-t₀) • d))) t₀ =
      directional (directional f d) d q := by
  have hn : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 f p := hf.eventually (by norm_num)
  have hc : ContinuousAt (fun t : ℝ => q + (t-t₀) • d) t₀ := by fun_prop
  have hq : q + (t₀-t₀) • d = q := by simp only [sub_self, zero_smul, add_zero]
  change Tendsto _ (𝓝 t₀) (𝓝 (q + (t₀-t₀) • d)) at hc
  rw [hq] at hc
  have hh :=
    hc.eventually hn
  have he : deriv (fun t => f (q + (t-t₀) • d)) =ᶠ[𝓝 t₀]
      fun t => directional f d (q + (t-t₀) • d) := by
    filter_upwards [hh] with t ht
    have hl := deriv_coordinateLine f (q + (t-t₀) • d) d t
      (ht.differentiableAt (by norm_num))
    have heq : (fun s => f ((q + (t-t₀) • d) + (s-t) • d)) =
        fun s => f (q + (s-t₀) • d) := by
      funext s
      congr 1
      ext i
      simp
      ring
    rw [heq] at hl
    exact hl
  rw [he.deriv_eq]
  have hd : ContDiffAt ℝ 1 (directional f d) q :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact deriv_coordinateLine (directional f d) q d t₀
    (hd.differentiableAt (by norm_num))

/-- A named partial derivative is the scalar derivative on its coordinate line. -/
theorem deriv_coordinate_slice (q : Fin 3 → ℝ)
    (i : Fin 3) (hf : DifferentiableAt ℝ f q) :
    deriv (fun t => f (Function.update q i t)) (q i) =
      directional f (coordinateDirection i) q := by
  have he : (fun t => f (Function.update q i t)) =
      fun t => f (q + (t-q i) • coordinateDirection i) := by
    funext t
    congr 1
    ext j
    by_cases hij : j = i
    · subst j
      simp [coordinateDirection]
    · simp [coordinateDirection, hij]
  rw [he]
  exact deriv_coordinateLine f q (coordinateDirection i) (q i) hf

/-- The second named partial derivative is likewise the scalar second slice derivative. -/
theorem deriv_deriv_coordinate_slice (q : Fin 3 → ℝ)
    (i : Fin 3) (hf : ContDiffAt ℝ 2 f q) :
    deriv (deriv (fun t => f (Function.update q i t))) (q i) =
      directional (directional f (coordinateDirection i)) (coordinateDirection i) q := by
  have he : (fun t => f (Function.update q i t)) =
      fun t => f (q + (t-q i) • coordinateDirection i) := by
    funext t
    congr 1
    ext j
    by_cases hij : j = i
    · subst j
      simp [coordinateDirection]
    · simp [coordinateDirection, hij]
  rw [he]
  exact deriv_deriv_coordinateLine f q (coordinateDirection i) (q i) hf

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
