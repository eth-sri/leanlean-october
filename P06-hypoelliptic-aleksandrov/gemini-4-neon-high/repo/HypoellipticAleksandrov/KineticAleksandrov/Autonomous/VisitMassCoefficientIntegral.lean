module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsFractional
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnGeometryRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.GreenTestExtensionSpatialTail
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

section
open HypoellipticAleksandrov MeasureTheory Set Filter
open scoped ENNReal
/-- The source modulus controls signed endpoint differences using the actual kernel moments. -/
theorem deterministic_barrier_endpoint_of_modulus
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (alpha B : ℝ) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hB : 0 ≤ B)
    (Phi : Z → ℝ) (hPhi : Continuous Phi)
    (hmod : ∀ z w : Z, |Phi z-Phi w| ≤
      B*(|z.1-w.1|^(alpha/3)+|z.2-w.2|^alpha))
    (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ) :
    let E := fullSpaceEvolution hH hLE hlam hLam A
    Integrable (fun w : Z => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)) (kernelXV E T z) ∧
      (∫ w, |Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)| ∂kernelXV E T z) ≤
        B*((2*z.2^2*(T : ℝ)^2+4/3*Lam*(T : ℝ)^3)^(alpha/6)+
          (2*Lam*(T : ℝ))^(alpha/2)) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  have hx := terminal_position_fractional_moment hH hLE hlam hLam A z T
    (a := alpha/3) (by linarith) (by linarith)
  have hv := terminal_velocity_fractional_moment hH hLE hlam hLam A z T ha0 (by linarith)
  let f := fun w : Z => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)
  let g := fun w : Z => B*(|w.1-z.1|^(alpha/3)+|w.2-z.2|^alpha)
  have hf : Measurable f := by
    apply (hPhi.measurable.comp ((measurable_fst.sub_const Y).prodMk measurable_snd)).sub_const
  have hb (w : Z) : |f w| ≤ g w := by
    have h := hmod (w.1-Y,w.2) (z.1-Y,z.2)
    have he : w.1-Y-(z.1-Y) = w.1-z.1 := by ring
    simpa only [f, g, he] using h
  have hgi : Integrable g (kernelXV E T z) := (hx.1.add hv.1).const_mul B
  have hfi : Integrable f (kernelXV E T z) := by
    apply hgi.mono' hf.aestronglyMeasurable
    exact Eventually.of_forall (fun w => by simpa only [Real.norm_eq_abs] using hb w)
  refine ⟨hfi, ?_⟩
  have hi := integral_mono hfi.abs hgi hb
  have he : alpha/3/2 = alpha/6 := by ring
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hx.2 hv.2) hB
  apply hi.trans
  rw [integral_const_mul]
  have hxi := hx.1
  have hvi := hv.1
  rw [integral_add hxi hvi]
  simpa only [he] using hsum
end

section
open HypoellipticAleksandrov MeasureTheory
open scoped ENNReal
/-- The source velocity restriction gives the cubic position moment scale. -/
theorem position_moment_scale_le {v M T Lam : ℝ} (hT : 0 ≤ T)
    (hv : |v| ≤ M*Real.sqrt T) :
    2*v^2*T^2+4/3*Lam*T^3 ≤ (2*M^2+4/3*Lam)*T^3 := by
  have hs := Real.sq_sqrt hT
  have hsq : v^2 ≤ M^2*T := by
    have h := mul_self_le_mul_self (abs_nonneg v) hv
    rw [← pow_two, ← pow_two, sq_abs, mul_pow, hs] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg T)
  nlinarith only [hmul]

/-- The origin-extension modulus yields the exact source uniform endpoint time power.
The constant is fixed before the coefficient, pole, terminal time and spatial shift. -/
theorem deterministic_barrier_endpoint_uniform_of_modulus
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (alpha B M : ℝ) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hB : 0 ≤ B)
    (Phi : Z → ℝ) (hPhi : Continuous Phi)
    (hmod : ∀ z w : Z, |Phi z-Phi w| ≤
      B*(|z.1-w.1|^(alpha/3)+|z.2-w.2|^alpha)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (z : Z) (T : NNReal) (Y : ℝ),
      |z.2| ≤ M*Real.sqrt (T : ℝ) →
      let E := fullSpaceEvolution hH hLE hlam hLam A
      Integrable (fun w : Z => Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)) (kernelXV E T z) ∧
        (∫ w, |Phi (w.1-Y,w.2)-Phi (z.1-Y,z.2)| ∂kernelXV E T z) ≤
          C*(T : ℝ)^(alpha/2) := by
  let D := 2*M^2+4/3*Lam
  let C0 := B*(D^(alpha/6)+(2*Lam)^(alpha/2))
  have hL := hlam.le.trans hLam
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 ≤ C0 := by
    exact mul_nonneg hB (add_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg (by positivity) _))
  refine ⟨C0+1, by linarith, ?_⟩
  intro A z T Y hv
  have h := deterministic_barrier_endpoint_of_modulus hH hLE hlam hLam
    alpha B ha0 ha1 hB Phi hPhi hmod A z T Y
  refine ⟨h.1, h.2.trans ?_⟩
  have hp : 0 ≤ 2*z.2^2*(T : ℝ)^2+4/3*Lam*(T : ℝ)^3 := by
    have ht := T.property
    positivity
  have hbound := Real.rpow_le_rpow hp (position_moment_scale_le T.property hv)
    (show 0 ≤ alpha/6 by linarith)
  have he : ((T : ℝ)^(3 : ℕ))^(alpha/6) = (T : ℝ)^(alpha/2) := by
    exact (Real.rpow_natCast_mul T.property 3 (alpha/6)).symm.trans
      (congrArg (fun a : ℝ => (T : ℝ)^a) (by ring))
  have hpos : (D*(T : ℝ)^(3 : ℕ))^(alpha/6) = D^(alpha/6)*(T : ℝ)^(alpha/2) :=
    (Real.mul_rpow hD (pow_nonneg T.property 3)).trans
      (congrArg (fun a : ℝ => D^(alpha/6)*a) he)
  have hvel : (2*Lam*(T : ℝ))^(alpha/2) = (2*Lam)^(alpha/2)*(T : ℝ)^(alpha/2) :=
    Real.mul_rpow (by positivity) T.property
  calc
    _ ≤ B*((D*(T : ℝ)^(3 : ℕ))^(alpha/6)+(2*Lam*(T : ℝ))^(alpha/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) hB
    _ = C0*(T : ℝ)^(alpha/2) := by
      rw [hpos, hvel]
      change B*(D^(alpha/6)*(T : ℝ)^(alpha/2)+
        (2*Lam)^(alpha/2)*(T : ℝ)^(alpha/2)) =
          (B*(D^(alpha/6)+(2*Lam)^(alpha/2)))*(T : ℝ)^(alpha/2)
      ring
    _ ≤ (C0+1)*(T : ℝ)^(alpha/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg T.property _)
end

section
open HypoellipticAleksandrov
/-- Repack the scalar return comparison without changing its constant or data quantifiers. -/
theorem return_time_ambient_of_scalar
    (hReturn : ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (F : BoundedBorel Z),
      (∀ z, 0 ≤ F z) → ∀ t s X v : ℝ,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S hH hLE hlam hLam A t F (X, v) ≤ C * S hH hLE hlam hLam A s F (X, v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (F : BoundedBorel (EvolutionAmbientState 1)), (∀ p, 0 ≤ F p) →
      ∀ (t s : NNReal) (z : Z), 0 < (t : ℝ) →
        2 * (t : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ 3 * (t : ℝ) →
        |z.2| ≤ Real.sqrt (t : ℝ) →
        let E := fullSpaceEvolution hH hLE hlam hLam A
        fullSpaceAction E F ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
          C * fullSpaceAction E F ⟨s, fun _ => z.1, fun _ => z.2⟩ := by
  obtain ⟨C, hC, h⟩ := hReturn
  refine ⟨C, hC, ?_⟩
  intro A F hF t s z ht hs hs1 hv
  let G : BoundedBorel Z := F.pullback physicalState (by unfold physicalState; fun_prop)
  have he : scalarTerminalDatum G = F := by
    apply BoundedBorel.ext
    intro w
    change F (fun _ => w.1 0, fun _ => w.2 0) = F w
    have hw : (fun _ => w.1 0, fun _ => w.2 0) = w := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    rw [hw]
  have hh := h A G (fun w => hF (physicalState w)) t s z.1 z.2 ht hs hs1 hv
  simpa only [S, he, point] using hh
end

section
open Set MeasureTheory HypoellipticAleksandrov
/-- Capacity implies that every exact velocity slice has zero occupation mass. -/
theorem stripGreen_velocity_slice_zero
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) (v : ℝ) :
    stripGreen hH hLE hlam hLam A H T e {p | p.velocity 0 = v} = 0 := by
  let Γ := stripGreen hH hLE hlam hLam A H T e
  have hfin : IsFiniteMeasure Γ := by dsimp only [Γ, stripGreen]; infer_instance
  let S : Set Point := {p | p.velocity 0 = v}
  let C : ℝ := (H.hi - H.lo) / lam
  have hC : 0 < C := div_pos (sub_pos.mpr H.ordered) hlam
  by_contra hz
  have hm : 0 < (Γ S).toReal :=
    ENNReal.toReal_pos (by simpa only [Γ, S, ne_eq] using hz) (measure_ne_top Γ S)
  let d := (Γ S).toReal / (4 * C)
  have hd : 0 < d := div_pos hm (by positivity)
  let E : Interval := ⟨v - d, v + d, by linarith⟩
  have hsub : S ⊆ {p | p.velocity 0 ∈ E.carrier} := by
    intro p hp
    change p.velocity 0 = v at hp
    change v - d < p.velocity 0 ∧ p.velocity 0 < v + d
    rw [hp]
    constructor <;> linarith
  have hcap := (measure_mono hsub).trans (strip_capacity hH hLE hlam hLam A H T e E)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap
  rw [ENNReal.toReal_ofReal (by
    exact mul_nonneg hC.le (by linarith))] at hr
  change (Γ S).toReal ≤ C * ((v + d) - (v - d)) at hr
  have he : C * ((v + d) - (v - d)) = (Γ S).toReal / 2 := by
    dsimp only [d]
    field_simp
    ring
  rw [he] at hr
  linarith

/-- The velocity interval of the forward cylinder. -/
def capacityCylinderInterval (Z0 : Point) (R : ℝ) (hR : 0 < R) : Interval :=
  ⟨Z0.velocity 0 - R, Z0.velocity 0 + R, by linarith⟩

/-- Every forward-cylinder point is an interior pole of its velocity strip. -/
def capacityCylinderPole (Z0 P : Point) (R : ℝ) (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z0 R hR) :
    StripPole (capacityCylinderInterval Z0 R hR) (↑(Z0.time + R ^ 2) : WithTop ℝ) := by
  refine ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, ?_⟩
  have hn := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hP.2.2.1
  have hc := (PDE.abs_apply_le_vecEuclideanNorm (P.velocity - Z0.velocity) 0).trans_lt hn
  simp at hc
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  change Z0.velocity 0 - R < P.velocity 0 ∧ P.velocity 0 < Z0.velocity 0 + R
  constructor <;> linarith

/-- Exact velocity slices have zero mass in the forward-cylinder velocity strip. -/
theorem cylinder_strip_velocity_slice_zero
    (A : SmoothAutonomous lam Lam) (Z0 P : Point) (R : ℝ) (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z0 R hR) (v : ℝ) :
    stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z0 R hR)
      (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP) {p | p.velocity 0 = v} = 0 :=
  stripGreen_velocity_slice_zero hH hLE hlam hLam A (capacityCylinderInterval Z0 R hR)
    (Z0.time + R ^ 2) (capacityCylinderPole Z0 P R hR hP) v
end

section
open HypoellipticAleksandrov MeasureTheory
open scoped ENNReal
/-- The velocity displacement square is integrable for every realizing full-space kernel. -/
theorem velocity_moment_integrable {lam Lam : ℝ} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (T : NNReal) (z : Z) :
    Integrable (fun w : Z => (w.2 - z.2) ^ 2) (kernelXV E T z) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.2 - z.2)))).mp
  exact ne_of_lt ((kernelXV_velocity_2_moment hlam A E hE z T).trans_lt
    ENNReal.ofReal_lt_top)

/-- The sharp quadratic moment bound in the source's real-integral normalization. -/
theorem velocity_moment_le {lam Lam : ℝ} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (T : NNReal) (z : Z) :
    (∫ w, (w.2 - z.2) ^ 2 ∂kernelXV E T z) ≤ 2 * Lam * (T : ℝ) := by
  have h := kernelXV_velocity_2_moment hlam A E hE z T
  rw [← ofReal_integral_eq_lintegral_ofReal
    (velocity_moment_integrable hlam A E hE T z)
    (Filter.Eventually.of_forall (fun w : Z => sq_nonneg (w.2 - z.2)))] at h
  have hL := (hlam.le.trans (A.bounds 0 0).1).trans (A.bounds 0 0).2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
end

section
open HypoellipticAleksandrov Set MeasureTheory
/-- Source occupation bound for any realizing full-space evolution. -/
theorem velocity_occupation_le (hH : HormanderHypoellipticityStatement)
    {lam Lam r T : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (hr : 0 < r) (hT : 0 < T) (z : Z) :
    (∫ t in Ioc 0 T, velocityBandAction E r t z) ≤
      (64 * Real.sqrt (2 * Lam) / lam) * r * Real.sqrt T := by
  have hLn := hlam.le.trans hLam
  have h := velocityGreenRaw_band_mass_le hH hlam hLam A E hE hr hT z
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have ha : (∫ t in Ioc 0 T, velocityBandAction E r t z) =
      (∫ t in Ioc 0 T, (velocityBandProbability E r z t).toReal) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => velocityBandAction_eq_probability A E hE r t z
  rw [ha, velocity_band_integral_eq_green E hT r z]
  apply hb.trans_eq
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Lam)]
  ring

/-- Uniform constant, actual measurable band occupation, and sharp real quadratic moment.
Only the named Hörmander and Lieberman construction inputs remain explicit. -/
theorem velocity_occupation_and_moment
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (r T : ℝ) (z : Z),
      0 < r → 0 < T →
      let E := fullSpaceEvolution hH hLE hlam hLam A
      (∫ t in Ioc 0 T, velocityBandAction E r t z) ≤ C * r * Real.sqrt T ∧
        (∫ w, (w.2 - z.2) ^ 2 ∂kernelXV E (Real.toNNReal T) z) ≤ 2 * Lam * T := by
  refine ⟨64 * Real.sqrt (2 * Lam) / lam, ?_, ?_⟩
  · have hLp : 0 < Lam := hlam.trans_le hLam
    positivity
  · intro A r T z hr hT
    let E := fullSpaceEvolution hH hLE hlam hLam A
    have hE := fullSpaceEvolution_spec hH hLE hlam hLam A
    refine ⟨velocity_occupation_le hH hlam hLam A E hE hr hT z, ?_⟩
    have hm := velocity_moment_le hlam A E hE (Real.toNNReal T) z
    simpa only [Real.coe_toNNReal T hT.le] using hm
end

section
open Set
section
variable (c : Clock)
include c

/-- The quadratic test vanishing at the active interval's endpoints. -/
def visitQuadratic (v : ℝ) : ℝ :=
  (v - (c.vbar - 3 * c.r / 4)) * (c.vbar + 3 * c.r / 4 - v)

/-- Centered form of the visit-counting quadratic. -/
theorem visitQuadratic_centered (v : ℝ) :
    visitQuadratic c v = 9 * c.r ^ 2 / 16 - (v - c.vbar) ^ 2 := by
  unfold visitQuadratic
  ring

/-- Smoothness of the quadratic test. -/
theorem visitQuadratic_smooth : ContDiff ℝ (⊤ : ℕ∞) (visitQuadratic c) :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)

/-- First derivative of the source quadratic. -/
theorem visitQuadratic_deriv :
    deriv (visitQuadratic c) = fun v => -2 * (v - c.vbar) := by
  funext v
  have hd := ((hasDerivAt_id v).sub_const (c.vbar - 3 * c.r / 4)).mul
    ((hasDerivAt_const v (c.vbar + 3 * c.r / 4)).sub (hasDerivAt_id v))
  change HasDerivAt (visitQuadratic c) _ v at hd
  rw [hd.deriv]
  simp
  ring

/-- The second derivative is the constant minus two. -/
theorem visitQuadratic_second (v : ℝ) :
    deriv (deriv (visitQuadratic c)) v = -2 := by
  rw [visitQuadratic_deriv]
  simpa using
    (((hasDerivAt_id v).sub_const c.vbar).const_mul (-2)).deriv

/-- The forward operator of the velocity quadratic equals minus twice the coefficient. -/
theorem visitQuadratic_operator (a : ℝ → ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => visitQuadratic c (q.velocity 0)) p =
      -2 * a (p.position 0) (p.velocity 0) := by
  rw [capacity_velocity_operator, visitQuadratic_second]
  ring

/-- The test is bounded above by its central maximum on every velocity. -/
theorem visitQuadratic_le (v : ℝ) :
    visitQuadratic c v ≤ 9 * c.r ^ 2 / 16 := by
  rw [visitQuadratic_centered]
  exact sub_le_self _ (sq_nonneg _)

/-- Nonnegativity on the closed active interval. -/
theorem visitQuadratic_nonneg {v : ℝ} (hv : v ∈ closure c.active) :
    0 ≤ visitQuadratic c v := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    linarith [c.positive]
  rw [Clock.active, closure_Ioo ho.ne] at hv
  exact mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)

/-- The exact lower bound on the closed entrance interval. -/
theorem visitQuadratic_entrance_lower {v : ℝ}
    (hv : v ∈ closure c.entrance) : 5 * c.r ^ 2 / 16 ≤ visitQuadratic c v := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne] at hv
  rw [visitQuadratic_centered]
  have hp : 0 ≤ (v - c.vbar + c.r / 2) * (c.r / 2 - (v - c.vbar)) :=
    mul_nonneg (by linarith [hv.1]) (by linarith [hv.2])
  nlinarith only [hp]

/-- Vanishing at both active endpoints. -/
theorem visitQuadratic_endpoints :
    visitQuadratic c (c.vbar - 3 * c.r / 4) = 0 ∧
      visitQuadratic c (c.vbar + 3 * c.r / 4) = 0 := by
  simp only [visitQuadratic, sub_self, zero_mul, mul_zero, and_self]
end

end

section
open Set
open scoped Classical
/-- An empty finite union, with no artificial nonempty component. -/
def visitEmptyUnion : FiniteIntervalUnion where
  count := 0
  component := Fin.elim0
  disjoint := fun i => Fin.elim0 i

/-- The empty representation has empty physical carrier. -/
theorem visitEmptyUnion_carrier : visitEmptyUnion.carrier = ∅ := by
  ext v
  simp only [FiniteIntervalUnion.carrier, visitEmptyUnion, mem_iUnion, mem_empty_iff_false]
  exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩

/-- A clipped interval is represented by zero components when its endpoints overlap. -/
def visitIntervalUnion (lo hi : ℝ) : FiniteIntervalUnion :=
  if h : lo < hi then (⟨lo, hi, h⟩ : Interval).toFiniteUnion else visitEmptyUnion

/-- The clipped representation has exactly the scalar open-interval carrier. -/
theorem visitIntervalUnion_carrier (lo hi : ℝ) :
    (visitIntervalUnion lo hi).carrier = Ioo lo hi := by
  unfold visitIntervalUnion
  split
  · rw [Interval.toFiniteUnion_carrier]
    rfl
  · rename_i h
    rw [visitEmptyUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp h)]

section
variable (L R : Interval) (hd : Disjoint L.carrier R.carrier)
include hd

/-- Two certified disjoint interval components in the existing finite-union API. -/
def visitPairUnion :
    FiniteIntervalUnion where
  count := 2
  component := fun i => if i = 0 then L else R
  disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa using hd
    · simpa using hd.symm
    · exact False.elim (hij rfl)

/-- The pair representation contains precisely its two interval carriers. -/
theorem visitPairUnion_carrier :
    (visitPairUnion L R hd).carrier = L.carrier ∪ R.carrier := by
  ext v
  simp only [FiniteIntervalUnion.carrier, visitPairUnion, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hv | hv)
    · exact ⟨0, hv⟩
    · exact ⟨1, hv⟩

end

section
variable (c : Clock) (J : Interval)
include c J

/-- The active velocity intersection in the original physical coordinate. -/
def visitActiveUnion : FiniteIntervalUnion :=
  visitIntervalUnion (max (c.vbar - 3 * c.r / 4) J.lo)
    (min (c.vbar + 3 * c.r / 4) J.hi)

/-- Exact active-domain geometry, with emptiness handled by the existing union carrier. -/
theorem visitActiveUnion_carrier :
    (visitActiveUnion c J).carrier = c.active ∩ J.carrier := by
  rw [visitActiveUnion, visitIntervalUnion_carrier]
  ext v
  simp only [Clock.active, Interval.carrier, mem_Ioo, max_lt_iff, lt_min_iff,
    mem_inter_iff]
  tauto

/-- The two possible waiting components are disjoint, even before clipping to the outer strip. -/
theorem visitWaiting_components_disjoint
    (hl : J.lo < min J.hi (c.vbar - c.r / 2))
    (hr : max J.lo (c.vbar + c.r / 2) < J.hi) :
    Disjoint (⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩ : Interval).carrier
      (⟨max J.lo (c.vbar + c.r / 2), J.hi, hr⟩ : Interval).carrier := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  have hlow := le_max_right J.lo (c.vbar + c.r / 2)
  have hhigh := min_le_right J.hi (c.vbar - c.r / 2)
  change J.lo < v ∧ v < min J.hi (c.vbar - c.r / 2) at hv
  change max J.lo (c.vbar + c.r / 2) < v ∧ v < J.hi at hw
  linarith only [hv.2, hw.1, hlow, hhigh, c.positive]

/-- The waiting domain has zero, one, or two actual nonempty interval components. -/
def visitWaitingUnion : FiniteIntervalUnion :=
  if hl : J.lo < min J.hi (c.vbar - c.r / 2) then
    if hr : max J.lo (c.vbar + c.r / 2) < J.hi then
      visitPairUnion ⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩
        ⟨max J.lo (c.vbar + c.r / 2), J.hi, hr⟩
        (visitWaiting_components_disjoint c J hl hr)
    else (⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩ : Interval).toFiniteUnion
  else visitIntervalUnion (max J.lo (c.vbar + c.r / 2)) J.hi

/-- Literal scalar carriers of the two waiting pieces. -/
theorem visitWaitingUnion_components :
    (visitWaitingUnion c J).carrier =
      Ioo J.lo (min J.hi (c.vbar - c.r / 2)) ∪
        Ioo (max J.lo (c.vbar + c.r / 2)) J.hi := by
  unfold visitWaitingUnion
  split
  · split
    · rw [visitPairUnion_carrier]
      rfl
    · rename_i hr
      rw [Interval.toFiniteUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp hr), union_empty]
      rfl
  · rename_i hl
    rw [visitIntervalUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp hl), empty_union]

/-- The waiting carrier is precisely the outer interval minus the closed entrance interval. -/
theorem visitWaitingUnion_carrier :
    (visitWaitingUnion c J).carrier = J.carrier \ closure c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [visitWaitingUnion_components, Clock.entrance, closure_Ioo ho.ne]
  ext v
  simp only [Interval.carrier, mem_union, mem_Ioo, lt_min_iff, max_lt_iff,
    mem_sdiff, mem_Icc, not_and_or, not_le]
  tauto
end

end

section
open Set MeasureTheory HypoellipticAleksandrov
/-- Bounded smooth physical tests obey the Green identity on actual finite unions. -/
theorem visitUnion_identity_bounded_smooth
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (e : FiniteUnionPole H (T : WithTop ℝ)) (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm))
    (hb : ∃ M : ℝ, ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂finiteUnionExit hH hLE hlam hLam A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂finiteUnionGreen hH hLE hlam hLam A H T e := by
  apply strip_identity_bounded_smooth hH hLE hlam hLam A
    (H.component (finiteUnionPoleIndex H T e)) T (finiteUnionComponentPole H T e) phi hphi
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun p hp => hM p (H.component_subset _ hp)⟩

/-- The source quadratic is uniformly bounded together with its operator on the active union. -/
theorem visitQuadratic_active_bounded {lam Lam : ℝ} (hlam : 0 < lam)
    (_hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) :
    ∃ M : ℝ, ∀ p : Point, p.velocity 0 ∈ (visitActiveUnion c J).carrier →
      |visitQuadratic c (p.velocity 0)| ≤ M ∧
      |forwardScalarOperator A.a (fun q => visitQuadratic c (q.velocity 0)) p| ≤ M := by
  refine ⟨max (9 * c.r ^ 2 / 16) (2 * Lam), ?_⟩
  intro p hp
  have hv :=
    subset_closure ((visitActiveUnion_carrier c J).le hp).1
  constructor
  · rw [abs_of_nonneg (visitQuadratic_nonneg c hv)]
    exact (visitQuadratic_le c _).trans (le_max_left _ _)
  · rw [visitQuadratic_operator]
    have ha := A.bounds (p.position 0) (p.velocity 0)
    rw [abs_of_nonpos (by nlinarith [ha.1])]
    exact (by nlinarith [ha.2] : -(-2 * A.a (p.position 0) (p.velocity 0)) ≤ 2 * Lam).trans
      (le_max_right _ _)

/-- The genuine active-component quadratic identity, before any visit summation. -/
theorem visitQuadratic_active_identity
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ)
    (e : FiniteUnionPole (visitActiveUnion c J) (T : WithTop ℝ)) :
    visitQuadratic c (e.1.velocity 0) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T e) -
      ∫ p, -2 * A.a (p.position 0) (p.velocity 0)
        ∂finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T e := by
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => visitQuadratic c (q.velocity 0)) ∘
        (KineticPoint.equivProd 1).symm) :=
    (visitQuadratic_smooth c).comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd)
  simpa only [visitQuadratic_operator] using
    visitUnion_identity_bounded_smooth hH hLE hlam hLam A (visitActiveUnion c J) T e
      (fun q => visitQuadratic c (q.velocity 0)) hs
      (visitQuadratic_active_bounded hlam hLam A c J)

section
variable {lam Lam : ℝ}

/-- The physical autonomous coefficient is continuous in native kinetic coordinates. -/
theorem visitCoefficient_continuous (A : SmoothAutonomous lam Lam) :
    Continuous (fun p : Point => A.a (p.position 0) (p.velocity 0)) :=
  A.smooth.continuous.comp
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity))

/-- The quadratic Green integrand is integrable against every finite physical measure. -/
theorem visitCoefficient_integrable (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun p => 2 * A.a (p.position 0) (p.velocity 0)) mu := by
  apply Integrable.mono' (integrable_const (2 * Lam))
    ((continuous_const.mul (visitCoefficient_continuous A)).measurable.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro p
  change ‖2 * A.a (p.position 0) (p.velocity 0)‖ ≤ 2 * Lam
  rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1])]
  nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2]

/-- Ellipticity bounds the actual quadratic Green term by twice Lam times occupation mass. -/
theorem visitCoefficient_integral_le (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (mu : Measure Point) [IsFiniteMeasure mu] :
    (∫ p, 2 * A.a (p.position 0) (p.velocity 0) ∂mu) ≤ 2 * Lam * (mu univ).toReal := by
  have hi := integral_mono_ae (visitCoefficient_integrable hlam A mu)
    (integrable_const (2 * Lam))
    (Filter.Eventually.of_forall (fun p =>
      mul_le_mul_of_nonneg_left (A.bounds (p.position 0) (p.velocity 0)).2 (by norm_num)))
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using hi
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
