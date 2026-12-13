module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ScalarBorelInnerErrorLimit
public import PDEFoundation.Sobolev.OneDimensional.SmoothTransport
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusDirectional
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockExtensionsSetting
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE

variable (c : Clock) (e p : Point)

section
open HypoellipticAleksandrov.Parabolic
/-- The unique native coordinate direction agrees with scalar differentiation,
including Mathlib's total derivative convention at nonsmooth points. -/
theorem scalar_deriv_eq_native (f : Vec 1 → ℝ) (v : Vec 1) :
    deriv (fun t => f (fun _ => t)) (v 0) = (fderiv ℝ f v) (basisVec 0) := by
  have h := scalarToVecOneContinuousLinearEquiv.comp_right_fderiv
    (f := f) (x := v 0)
  have he := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  have h1 : (scalarToVecOneContinuousLinearEquiv : ℝ →L[ℝ] Vec 1) 1 =
      basisVec 0 := scalarToVecOneContinuousLinearEquiv_one
  have hv : scalarToVecOneContinuousLinearEquiv (v 0) = v := by
    ext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  rw [ContinuousLinearMap.comp_apply, h1, hv] at he
  exact he

/-- Native position differentiation is the scalar position derivative. -/
theorem kineticPositionGradient_scalar (u : Point → ℝ) (p : Point) :
    kineticPositionGradient u p 0 =
      deriv (fun x => u ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) := by
  exact (scalar_deriv_eq_native (fun x => u ⟨p.time, x, p.velocity⟩) p.position).symm

/-- Native velocity differentiation is the scalar velocity derivative. -/
theorem kineticVelocityGradient_scalar (u : Point → ℝ) (p : Point) :
    kineticVelocityGradient u p 0 =
      deriv (fun v => u ⟨p.time, p.position, fun _ => v⟩) (p.velocity 0) := by
  exact (scalar_deriv_eq_native (fun v => u ⟨p.time, p.position, v⟩) p.velocity).symm

/-- The native velocity Hessian is the second scalar velocity derivative. -/
theorem kineticVelocityHessian_scalar (u : Point → ℝ) (p : Point) :
    kineticVelocityHessian u p 0 0 =
      deriv (deriv (fun v => u ⟨p.time, p.position, fun _ => v⟩)) (p.velocity 0) := by
  let g : Vec 1 → Vec 1 :=
    fun v => kineticVelocityGradient u ⟨p.time, p.position, v⟩
  have hg : (fun t : ℝ => g (fun _ => t) 0) =
      deriv (fun w => u ⟨p.time, p.position, fun _ => w⟩) := by
    funext t
    exact kineticVelocityGradient_scalar u ⟨p.time, p.position, fun _ => t⟩
  have he := scalar_deriv_eq_native (fun v => g v 0) p.velocity
  rw [hg] at he
  have hi : (fderiv ℝ (fun v => g v 0) p.velocity) (basisVec 0) =
      (fderiv ℝ g p.velocity (basisVec 0)) 0 := by
    let E := scalarToVecOneContinuousLinearEquiv.symm
    change (fderiv ℝ (E ∘ g) p.velocity) (basisVec 0) = _
    rw [E.comp_fderiv]
    rfl
  exact hi.symm.trans he.symm
end

section
open Set HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- The forward operator on a velocity-only test has only its diffusion term. -/
theorem capacity_velocity_operator (a : ℝ → ℝ → ℝ) (Phi : ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => Phi (q.velocity 0)) p =
      a (p.position 0) (p.velocity 0) * deriv (deriv Phi) (p.velocity 0) := by
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp only [kineticTimeDerivative, deriv_const, mul_zero, zero_add, add_zero]

/-- Raw physical smoothness of a smooth velocity-only test. -/
theorem capacity_velocity_smooth {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => Phi (q.velocity 0)) ∘ (KineticPoint.equivProd 1).symm) :=
  hPhi.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd)

/-- A derivative bound controls differences of the convex test on the closed strip. -/
theorem capacity_test_difference {Phi : ℝ → ℝ} (hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ v, |deriv Phi v| ≤ D)
    (H : Interval) {x y : ℝ} (hx : x ∈ Icc H.lo H.hi) (hy : y ∈ Icc H.lo H.hi) :
    |Phi y - Phi x| ≤ D * (H.hi - H.lo) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v (_ : v ∈ (univ : Set ℝ)) => hPhi.differentiable (by norm_num) v)
    (fun v (_ : v ∈ (univ : Set ℝ)) => by simpa only [Real.norm_eq_abs] using hd v)
    convex_univ (mem_univ x) (mem_univ y)
  have hb : |y - x| ≤ H.hi - H.lo := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  simpa using h.trans (mul_le_mul_of_nonneg_left hb hD)
end

section
open HypoellipticAleksandrov.Parabolic
/-- Clock direction when physical time alone varies. -/
def Clock.timeDirection (c : Clock) : Fin 3 → ℝ :=
  (-c.vbar / c.r ^ 3) • coordinateDirection 1

/-- Clock direction when physical position alone varies. -/
def Clock.positionDirection (c : Clock) : Fin 3 → ℝ :=
  (1 / (c.vbar * c.r ^ 2)) • coordinateDirection 0 +
    (1 / c.r ^ 3) • coordinateDirection 1

/-- Clock direction when physical velocity alone varies. -/
def Clock.velocityDirection (c : Clock) : Fin 3 → ℝ :=
  (1 / c.r) • coordinateDirection 2

/-- The physical time slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_time_line (t : ℝ) :
    scalarCoordinates (c.map e ⟨t, p.position, p.velocity⟩) =
      scalarCoordinates (c.map e p) + (t-p.time) • c.timeDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.timeDirection, coordinateDirection]
  all_goals ring

/-- The physical position slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_position_line (x : ℝ) :
    scalarCoordinates (c.map e ⟨p.time, fun _ => x, p.velocity⟩) =
      scalarCoordinates (c.map e p) + (x-p.position 0) • c.positionDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.positionDirection, coordinateDirection]
  all_goals ring

/-- The physical velocity slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_velocity_line (v : ℝ) :
    scalarCoordinates (c.map e ⟨p.time, p.position, fun _ => v⟩) =
      scalarCoordinates (c.map e p) + (v-p.velocity 0) • c.velocityDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.velocityDirection, coordinateDirection]
  all_goals ring

/-- Every scalar coordinate slice reconstructs its literal kinetic slice. -/
theorem scalarPoint_update (p : Point) (i : Fin 3) (t : ℝ) :
    scalarPoint (Function.update (scalarCoordinates p) i t) =
      match i with
      | 0 => ⟨t, p.position, p.velocity⟩
      | 1 => ⟨p.time, fun _ => t, p.velocity⟩
      | 2 => ⟨p.time, p.position, fun _ => t⟩ := by
  fin_cases i <;> ext j
  all_goals try (have hj := Fin.eq_zero j; subst j)
  all_goals simp [scalarPoint, scalarCoordinates, Function.update]

/-- Native kinetic derivatives equal the three scalar-coordinate directional derivatives. -/
theorem kinetic_derivatives_directional (h : Point → ℝ) (p : Point)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates p)) :
    kineticTimeDerivative h p =
        directional (h ∘ scalarPoint) (coordinateDirection 0) (scalarCoordinates p) ∧
      kineticPositionGradient h p 0 =
        directional (h ∘ scalarPoint) (coordinateDirection 1) (scalarCoordinates p) ∧
      kineticVelocityHessian h p 0 0 =
        directional (directional (h ∘ scalarPoint) (coordinateDirection 2))
          (coordinateDirection 2) (scalarCoordinates p) := by
  have hf := hh.differentiableAt (by norm_num)
  have h0 := deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 0 hf
  have h1 := deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 1 hf
  have h2 := deriv_deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 2 hh
  simp only [Function.comp_apply, scalarPoint_update] at h0 h1 h2
  exact ⟨h0, (kineticPositionGradient_scalar h p).trans h1,
    (kineticVelocityHessian_scalar h p).trans h2⟩

/-- The pulled-back kinetic derivatives are the three derivatives on the explicit clock lines. -/
theorem Clock.pullback_derivatives (h : Point → ℝ)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates (c.map e p))) :
    kineticTimeDerivative (h ∘ c.map e) p =
        directional (h ∘ scalarPoint) c.timeDirection (scalarCoordinates (c.map e p)) ∧
      kineticPositionGradient (h ∘ c.map e) p 0 =
        directional (h ∘ scalarPoint) c.positionDirection (scalarCoordinates (c.map e p)) ∧
      kineticVelocityHessian (h ∘ c.map e) p 0 0 =
        directional (directional (h ∘ scalarPoint) c.velocityDirection)
          c.velocityDirection (scalarCoordinates (c.map e p)) := by
  have ht : (fun t => h (c.map e ⟨t, p.position, p.velocity⟩)) =
      fun t => (h ∘ scalarPoint)
        (scalarCoordinates (c.map e p) + (t-p.time) • c.timeDirection) := by
    funext t
    rw [← c.map_time_line e p t]
    simp only [Function.comp_apply, scalarPoint_coordinates]
  have hx : (fun x => h (c.map e ⟨p.time, fun _ => x, p.velocity⟩)) =
      fun x => (h ∘ scalarPoint)
        (scalarCoordinates (c.map e p) + (x-p.position 0) • c.positionDirection) := by
    funext x
    rw [← c.map_position_line e p x]
    simp only [Function.comp_apply, scalarPoint_coordinates]
  have hv : (fun v => h (c.map e ⟨p.time, p.position, fun _ => v⟩)) =
      fun v => (h ∘ scalarPoint)
        (scalarCoordinates (c.map e p) + (v-p.velocity 0) • c.velocityDirection) := by
    funext v
    rw [← c.map_velocity_line e p v]
    simp only [Function.comp_apply, scalarPoint_coordinates]
  rw [kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  change deriv _ p.time = _ ∧ deriv _ (p.position 0) = _ ∧ deriv (deriv _) (p.velocity 0) = _
  simp only [Function.comp_apply]
  rw [ht, hx, hv]
  exact ⟨deriv_coordinateLine _ _ _ _ (hh.differentiableAt (by norm_num)),
    deriv_coordinateLine _ _ _ _ (hh.differentiableAt (by norm_num)),
    deriv_deriv_coordinateLine _ _ _ _ hh⟩

private theorem directional_smul (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ)
    (k : ℝ) : directional f (k • d) q = k * directional f d q := by
  simp only [directional, map_smul, smul_eq_mul]

private theorem second_directional_smul (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ)
    (k : ℝ) (hf : ContDiffAt ℝ 2 f q) :
    directional (directional f (k • d)) (k • d) q =
      k ^ 2 * directional (directional f d) d q := by
  have hd : DifferentiableAt ℝ (directional f d) q :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have heq :=
    funext (fun q => directional_smul f d q k)
  rw [heq, directional_smul]
  change k * (fderiv ℝ (fun q => k * directional f d q) q) d = _
  rw [fderiv_const_mul hd k]
  simp only [smul_apply, smul_eq_mul, directional]
  ring

/-- The normalized forward operator in clock field order `(sigma,z,y)`. -/
def Clock.normalizedOperator (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point)
    (h : Point → ℝ) (q : Point) : ℝ :=
  kineticTimeDerivative h q +
    c.diffusion a e q.time (q.velocity 0) * kineticVelocityHessian h q 0 0 +
      c.drift (q.velocity 0) * kineticPositionGradient h q 0

/-- Exact pointwise conjugacy; C-two at the image suffices for this internal chain-rule lemma. -/
theorem Clock.conjugacy_at (c : Clock) (a : ℝ → ℝ → ℝ) (e p : Point)
    (h : Point → ℝ) (hp : p.velocity 0 ∈ c.active)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates (c.map e p))) :
    forwardScalarOperator a (h ∘ c.map e) p =
      |p.velocity 0| / (|c.vbar| * c.r ^ 2) *
        c.normalizedOperator a e h (c.map e p) := by
  have ht := c.pullback_derivatives e p h hh
  have hn := kinetic_derivatives_directional h (c.map e p) hh
  rw [forwardScalarOperator, Clock.normalizedOperator, ht.1, ht.2.1, ht.2.2,
    hn.1, hn.2.1, hn.2.2]
  have hx : directional (h ∘ scalarPoint) c.positionDirection
      (scalarCoordinates (c.map e p)) =
      (1 / (c.vbar * c.r ^ 2)) *
        directional (h ∘ scalarPoint) (coordinateDirection 0)
          (scalarCoordinates (c.map e p)) +
      (1 / c.r ^ 3) * directional (h ∘ scalarPoint) (coordinateDirection 1)
        (scalarCoordinates (c.map e p)) := by
    simp only [Clock.positionDirection, directional, map_add, map_smul, smul_eq_mul]
  rw [hx, Clock.timeDirection, directional_smul, Clock.velocityDirection,
    second_directional_smul _ _ _ _ hh]
  have hpos : e.position 0 + c.vbar * c.r ^ 2 * (c.map e p).time = p.position 0 := by
    have he := congrArg (fun q : Point => q.position 0) (c.inverse_map e p)
    exact he
  have hvel : c.vbar + c.r * (c.map e p).velocity 0 = p.velocity 0 := by
    have he := congrArg (fun q : Point => q.velocity 0) (c.inverse_map e p)
    exact he
  simp only [Clock.diffusion, Clock.drift, hpos, hvel]
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  have hpne : p.velocity 0 ≠ 0 := by
    have hb := (c.active_abs_bounds hp).1
    have hbpos := abs_pos.mpr c.nonzero
    apply abs_pos.mp
    linarith only [hb, hbpos]
  have hs := c.active_distance hp
  rcases lt_or_gt_of_ne c.nonzero with hc | hc
  · have hpneg : p.velocity 0 < 0 := by
      rw [abs_of_neg hc] at hs
      have hh' := (abs_lt.mp hs).2
      linarith only [hh', hc]
    rw [abs_of_neg hc, abs_of_neg hpneg]
    simp only [Clock.map]
    field_simp [hr, hv, hpne]
    ring
  · have hppos : 0 < p.velocity 0 := by
      rw [abs_of_pos hc] at hs
      have hh' := (abs_lt.mp hs).1
      linarith only [hh', hc]
    rw [abs_of_pos hc, abs_of_pos hppos]
    simp only [Clock.map]
    field_simp [hr, hv, hpne]
    ring
end

section
open HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.TheoremA
/-- The local normalized scalar diffusion on the full coefficient carrier. -/
def Clock.normalizedCoefficient (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) :
    FullKineticCoefficient 1 := fun s y _ _ _ => c.diffusion a e s (y 0)

/-- The local normalized scalar transport on the drift carrier. -/
def Clock.normalizedDrift (c : Clock) : Vec 1 → Vec 1 :=
  fun y _ => c.drift (y 0)

/-- Exact field-order identification with the Section Two operator. -/
theorem Clock.normalizedOperator_eq_transport (c : Clock) (a : ℝ → ℝ → ℝ)
    (e q : Point) (h : Point → ℝ) :
    c.normalizedOperator a e h q =
      transportedForwardOperator (c.normalizedCoefficient a e) c.normalizedDrift
        (h ∘ sectionTwoPoint) (sectionTwoPoint q) := by
  simp only [Clock.normalizedOperator, transportedForwardOperator, Clock.normalizedCoefficient,
    Clock.normalizedDrift, fullKineticCoefficientAt, sectionTwoPoint,
    matrixContraction, vecDot, Fin.sum_univ_one]
  rfl

/-- The source conjugacy for every function smooth on the normalized open velocity strip. -/
theorem Clock.conjugacy (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) (h : Point → ℝ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (h ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive})
    (p : Point) (hp : p.velocity 0 ∈ c.active) :
    forwardScalarOperator a (h ∘ c.map e) p =
      |p.velocity 0| / (|c.vbar| * c.r ^ 2) *
        transportedForwardOperator (c.normalizedCoefficient a e) c.normalizedDrift
          (h ∘ sectionTwoPoint) (sectionTwoPoint (c.map e p)) := by
  have hopen : IsOpen {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} :=
    isOpen_Ioo.preimage (continuous_apply 2)
  have hmem : scalarCoordinates (c.map e p) ∈
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} :=
    (c.mem_active_iff (p.velocity 0)).mp hp
  have hlocal : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates (c.map e p)) :=
    ((hh _ hmem).contDiffAt (hopen.mem_nhds hmem)).of_le (by norm_num)
  rw [← c.normalizedOperator_eq_transport a e (c.map e p) h]
  exact c.conjugacy_at a e p h hp hlocal
end

section
open Set MeasureTheory HypoellipticAleksandrov SectionTwo TheoremA Evolution
/-- The fixed normalized active interval, with the source's exact endpoints. -/
def clockNormalizedInterval : Interval := ⟨-3 / 4, 3 / 4, by norm_num⟩

/-- Realization of the literal globally extended normalized coefficient and drift. -/
def IsClockEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (E : StripEvolution clockNormalizedInterval) : Prop :=
  RealizesTerminalEvolution (intervalDomain clockNormalizedInterval) (fun _ => 0)
    (intervalDomain_measurable clockNormalizedInterval)
    (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift E.1 E.2

/-- The normalized clock setting produces an actual killed evolution through the
  full-coefficient existence theorem. -/
theorem exists_clockEvolution
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    ∃ E : StripEvolution clockNormalizedInterval, IsClockEvolution A c e E := by
  have hs := c.extended_sourceSetting hlam hLam A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hs.1
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
    exists_terminalEvolution_of_classical hLE hH 1 (by omega) (3 * lam / 5) (3 * Lam)
      (9 / 25) 9 (by positivity) (by linarith) (by norm_num) (by norm_num)
      (intervalDomain clockNormalizedInterval) (fun _ => 0)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      hBs hBsym hBell hs.2.1 hs.2.2.2.2.1.1 hs.2.2.2.2.1.2
  exact ⟨(S, K), hc, hi, he, hcomp⟩

/-- The normalized realization is unique among all genuine realizing pairs. -/
theorem clockEvolution_unique {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (c : Clock) (e : Point) (E E' : StripEvolution clockNormalizedInterval)
    (hE : IsClockEvolution A c e E) (hE' : IsClockEvolution A c e E') : E = E' := by
  obtain ⟨hS, hK⟩ := terminalEvolution_unique (intervalDomain clockNormalizedInterval)
    (fun _ => 0) (intervalDomain_admissible clockNormalizedInterval)
    (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift
    E.1 E'.1 E.2 E'.2 hE hE'
  exact Prod.ext hS hK

/-- Existence and uniqueness precede the canonical normalized family. -/
theorem existsUnique_clockEvolution
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    ∃! E : StripEvolution clockNormalizedInterval, IsClockEvolution A c e E := by
  obtain ⟨E, hE⟩ := exists_clockEvolution hH hLE hlam hLam A c e
  exact ⟨E, hE, fun E' hE' => clockEvolution_unique A c e E' E hE' hE⟩

/-- The actual normalized clock evolution, selected only from its proved unique characterization. -/
def clockEvolution
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    StripEvolution clockNormalizedInterval :=
  (existsUnique_clockEvolution hH hLE hlam hLam A c e).exists.choose

/-- The selected clock pair realizes exactly the extended case-I coefficient and drift. -/
theorem clockEvolution_spec
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) :
    IsClockEvolution A c e (clockEvolution hH hLE hlam hLam A c e) :=
  (existsUnique_clockEvolution hH hLE hlam hLam A c e).exists.choose_spec
end

section
open Set MeasureTheory HypoellipticAleksandrov SectionTwo TheoremA Evolution
open scoped Topology
/-- A source vanishing after a time has an actual Duhamel potential vanishing after that time. -/
theorem clock_duhamel_zero_after {Ω : Set (Vec 1)} {γ : ℝ → Vec 1}
    (K : MovingFiberKernel Ω γ) (T R : ℝ) (g : Point → ℝ)
    (hg : ∀ p, R ≤ p.time → g p = 0) (p : Point) (hp : R ≤ p.time) :
    duhamelPotential K T g p = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  unfold duhamelIntegrand
  split
  · unfold duhamelSourceIntegral
    have hz : (fun w : EvolutionAmbientState 1 => g ⟨r, w.1, w.2⟩) = 0 := by
      funext w
      exact hg ⟨r, w.1, w.2⟩ (hp.trans hr.1.le)
    rw [hz]
    exact integral_zero' _ _
  · rfl

/-- Smoothness below a terminal time and exact vanishing on an earlier half-space imply
smoothness throughout the native open velocity strip. -/
theorem clock_native_smooth_of_zero_after (u : Point → ℝ) (R T : ℝ) (hRT : R < T)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹'
        evolutionPastOpenCylinder (intervalDomain clockNormalizedInterval) (fun _ => 0) T))
    (hz : ∀ p, R ≤ p.time → u p = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      {x : EvolutionVec 1 | (evolutionHomeomorph 1 x).position ∈
        intervalDomain clockNormalizedInterval} := by
  intro x hx
  by_cases ht : (evolutionHomeomorph 1 x).time < T
  · have hmem : evolutionHomeomorph 1 x ∈
        evolutionPastOpenCylinder (intervalDomain clockNormalizedInterval) (fun _ => 0) T := by
      refine ⟨ht, ?_⟩
      rw [mem_movingDomain_iff, sub_zero]
      exact hx
    have hD := isOpen_duhamelCylinder
      (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible clockNormalizedInterval))
      (show Continuous (fun _ : ℝ => (0 : Vec 1)) from continuous_const) T
    exact ((hu x hmem).contDiffAt
      ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hmem)).contDiffWithinAt
  · have hRx : R < (evolutionHomeomorph 1 x).time := hRT.trans_le (not_lt.mp ht)
    have hn : ∀ᶠ y in 𝓝 x, R < (evolutionHomeomorph 1 y).time :=
      (isOpen_lt continuous_const (continuous_time.comp (evolutionHomeomorph
        1).continuous)).mem_nhds
        hRx
    have heq : (u ∘ evolutionHomeomorph 1) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      hn.mono (fun y hy => hz _ hy.le)
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
end

section
open HypoellipticAleksandrov.Parabolic
/-- Product of scalar position and velocity cutoffs with a physical test function. -/
def spatialCutoffTest (chi psi : ℝ → ℝ) (phi : Point → ℝ) (p : Point) : ℝ :=
  chi (p.position 0)*psi (p.velocity 0)*phi p

/-- Scalar second-derivative Leibniz rule for C² factors. -/
theorem second_deriv_product (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (v : ℝ) :
    deriv (deriv (fun w => f w*g w)) v =
      deriv (deriv f) v*g v+2*deriv f v*deriv g v+f v*deriv (deriv g) v := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have heq : deriv (fun w => f w*g w) =
      fun w => deriv f w*g w+f w*deriv g w := by
    funext w
    exact deriv_fun_mul (hd w) (he w)
  have h₁ : DifferentiableAt ℝ (fun w => deriv f w*g w) v :=
    (hf.differentiable_deriv_two v).mul (he v)
  have h₂ : DifferentiableAt ℝ (fun w => f w*deriv g w) v :=
    (hd v).mul (hg.differentiable_deriv_two v)
  rw [heq, deriv_fun_add h₁ h₂,
    deriv_fun_mul (hf.differentiable_deriv_two v) (he v),
    deriv_fun_mul (hd v) (hg.differentiable_deriv_two v)]
  ring

/-- Exact physical cutoff product rule, with only the actual slice regularity. -/
theorem spatialCutoffTest_operator (a : ℝ → ℝ → ℝ) (chi psi : ℝ → ℝ)
    (hchi : ContDiff ℝ 2 chi) (hpsi : ContDiff ℝ 2 psi)
    (phi : Point → ℝ) (p : Point)
    (ht : DifferentiableAt ℝ (fun t => phi ⟨t, p.position, p.velocity⟩) p.time)
    (hx : DifferentiableAt ℝ (fun x => phi ⟨p.time, fun _ => x, p.velocity⟩)
      (p.position 0))
    (hv : ContDiff ℝ 2 (fun v => phi ⟨p.time, p.position, fun _ => v⟩)) :
    forwardScalarOperator a (spatialCutoffTest chi psi phi) p =
      chi (p.position 0)*psi (p.velocity 0)*forwardScalarOperator a phi p+
      p.velocity 0*deriv chi (p.position 0)*psi (p.velocity 0)*phi p+
      a (p.position 0) (p.velocity 0)*chi (p.position 0)*
        deriv (deriv psi) (p.velocity 0)*phi p+
      2*a (p.position 0) (p.velocity 0)*chi (p.position 0)*deriv psi (p.velocity 0)*
        kineticVelocityGradient phi p 0 := by
  have hc := hchi.differentiable (by norm_num)
  have hp := hpsi.differentiable (by norm_num)
  have htime : kineticTimeDerivative (spatialCutoffTest chi psi phi) p =
      chi (p.position 0)*psi (p.velocity 0)*kineticTimeDerivative phi p := by
    change deriv (fun t => (chi (p.position 0)*psi (p.velocity 0))*
      phi ⟨t, p.position, p.velocity⟩) p.time = _
    exact deriv_const_mul _ ht
  have hposition : kineticPositionGradient (spatialCutoffTest chi psi phi) p 0 =
      deriv chi (p.position 0)*psi (p.velocity 0)*phi p+
        chi (p.position 0)*psi (p.velocity 0)*kineticPositionGradient phi p 0 := by
    rw [kineticPositionGradient_scalar, kineticPositionGradient_scalar]
    change deriv (fun x => (chi x*psi (p.velocity 0))*
      phi ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) = _
    rw [deriv_fun_mul ((hc _).mul_const _) hx, deriv_mul_const (hc _) _]
    have he : phi ⟨p.time, fun _ => p.position 0, p.velocity⟩ = phi p := by
      congr 1
      ext i
      · rfl
      · rw [Fin.eq_zero i]
      · rfl
    rw [he]
  have hvelocity : kineticVelocityHessian (spatialCutoffTest chi psi phi) p 0 0 =
      chi (p.position 0)*
        (deriv (deriv psi) (p.velocity 0)*phi p+
          2*deriv psi (p.velocity 0)*kineticVelocityGradient phi p 0+
          psi (p.velocity 0)*kineticVelocityHessian phi p 0 0) := by
    rw [kineticVelocityHessian_scalar, kineticVelocityHessian_scalar,
      kineticVelocityGradient_scalar]
    have he : (fun v => spatialCutoffTest chi psi phi
        ⟨p.time, p.position, fun _ => v⟩) =
        fun v => chi (p.position 0)*(psi v*phi ⟨p.time, p.position, fun _ => v⟩) := by
      funext v
      dsimp [spatialCutoffTest]
      ring
    rw [he, deriv_const_mul_field', deriv_const_mul_field,
      second_deriv_product psi _ hpsi hv]
    have he' : phi ⟨p.time, p.position, fun _ => p.velocity 0⟩ = phi p := by
      congr 1
      ext i
      · rfl
      · rfl
      · rw [Fin.eq_zero i]
    rw [he']
  dsimp [forwardScalarOperator]
  rw [htime, hposition, hvelocity]
  ring

/-- Bound the three product-error terms from scalar cutoff and barrier bounds. -/
theorem cutoff_error_abs_le (a Lam v chi psi dx dv dvv phi phiv DX DV DVV B0 B1 : ℝ)
    (ha : 0 ≤ a) (haL : a ≤ Lam) (hc : |chi| ≤ 1) (hp : |psi| ≤ 1)
    (hx : |dx| ≤ DX) (hv : |dv| ≤ DV) (hvv : |dvv| ≤ DVV)
    (hb : |phi| ≤ B0) (hbv : |phiv| ≤ B1) :
    |v*dx*psi*phi+a*chi*dvv*phi+2*a*chi*dv*phiv| ≤
      |v| *DX*B0+Lam*DVV*B0+2*Lam*DV*B1 := by
  have hDX := (abs_nonneg dx).trans hx
  have hDV := (abs_nonneg dv).trans hv
  have hDVV := (abs_nonneg dvv).trans hvv
  have hB0 := (abs_nonneg phi).trans hb
  have hB1 := (abs_nonneg phiv).trans hbv
  have hLam := ha.trans haL
  have ha' : |a| ≤ Lam := by rwa [abs_of_nonneg ha]
  have h₁ : |v*dx*psi*phi| ≤ |v| *DX*B0 := by
    simp only [abs_mul]
    calc
      _ ≤ |v| *DX*1*B0 := by gcongr
      _ = _ := by ring
  have h₂ : |a*chi*dvv*phi| ≤ Lam*DVV*B0 := by
    simp only [abs_mul]
    calc
      _ ≤ Lam*1*DVV*B0 := by gcongr
      _ = _ := by ring
  have h₃ : |2*a*chi*dv*phiv| ≤ 2*Lam*DV*B1 := by
    simp
    calc
      _ ≤ 2*Lam*1*DV*B1 := by gcongr
      _ = _ := by ring
  have hsum := (abs_add_le (v*dx*psi*phi+a*chi*dvv*phi) (2*a*chi*dv*phiv)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Rescale a scalar cutoff by its physical radius. -/
def scaledScalarCutoff (chi : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := fun s => chi (s/R)

/-- Scalar rescaling preserves C² regularity. -/
theorem scaledScalarCutoff_contDiff (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
    (R : ℝ) : ContDiff ℝ 2 (scaledScalarCutoff chi R) :=
  hchi.comp (contDiff_id.div_const R)

/-- The first derivative has the exact inverse-radius factor. -/
theorem scaledScalarCutoff_deriv (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
    (R s : ℝ) :
    deriv (scaledScalarCutoff chi R) s = deriv chi (s/R)/R := by
  have hc := (hchi.differentiable (by norm_num) (s/R)).hasDerivAt
  have hs := (hasDerivAt_id s).div_const R
  change deriv (chi ∘ (fun t => t/R)) s = _
  simpa only [id_eq, one_div, div_eq_mul_inv, one_mul] using (hc.comp s hs).deriv

/-- The second derivative has the exact inverse-square radius factor. -/
theorem scaledScalarCutoff_second_deriv (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
    {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    deriv (deriv (scaledScalarCutoff chi R)) s = deriv (deriv chi) (s/R)/R^2 := by
  have he : deriv (scaledScalarCutoff chi R) = fun t => deriv chi (t/R)/R := by
    funext t
    exact scaledScalarCutoff_deriv chi hchi R t
  rw [he]
  have hc := (hchi.differentiable_deriv_two (s/R)).hasDerivAt
  have hs := (hasDerivAt_id s).div_const R
  have hd : deriv (fun t => deriv chi (t/R)/R) s =
      (deriv (deriv chi) (s/R)*(1/R))/R := by
    simpa using ((hc.comp s hs).div_const R).deriv
  rw [hd]
  field_simp

/-- Uniform first-derivative bounds acquire one inverse-radius factor. -/
theorem scaledScalarCutoff_deriv_bound (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
    {R : ℝ} (hR : 0 < R) (C : ℝ) (hC : ∀ s, |deriv chi s| ≤ C) (s : ℝ) :
    |deriv (scaledScalarCutoff chi R) s| ≤ C/R := by
  rw [scaledScalarCutoff_deriv chi hchi, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right (hC _) hR.le
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
