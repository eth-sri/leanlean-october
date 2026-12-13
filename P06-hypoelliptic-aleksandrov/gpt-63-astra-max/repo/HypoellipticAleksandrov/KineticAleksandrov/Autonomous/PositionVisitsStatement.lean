module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PoleDensityStatement
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # The source quadratic test for counting entrances -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set

/-- The quadratic test vanishing at the active interval's endpoints. -/
def visitQuadratic (c : Clock) (v : ℝ) : ℝ :=
  (v - (c.vbar - 3 * c.r / 4)) * (c.vbar + 3 * c.r / 4 - v)

section
variable (c : Clock)

/-- Centered form of the visit-counting quadratic. -/
theorem visitQuadratic_centered v :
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
  simp only [Pi.sub_apply, id_eq, one_mul]
  ring

/-- The second derivative is the constant minus two. -/
theorem visitQuadratic_second v :
    deriv (deriv (visitQuadratic c)) v = -2 := by
  rw [visitQuadratic_deriv]
  simp

/-- The forward operator of the velocity quadratic equals minus twice the coefficient. -/
theorem visitQuadratic_operator a p :
    forwardScalarOperator a (fun q => visitQuadratic c (q.velocity 0)) p =
      -2 * a (p.position 0) (p.velocity 0) := by
  rw [capacity_velocity_operator, visitQuadratic_second]
  ring

/-- The test is bounded above by its central maximum on every velocity. -/
theorem visitQuadratic_le v :
    visitQuadratic c v ≤ 9 * c.r ^ 2 / 16 := by
  rw [visitQuadratic_centered]
  exact sub_le_self _ (sq_nonneg _)

/-- Nonnegativity on the closed active interval. -/
theorem visitQuadratic_nonneg {v} (hv : v ∈ closure c.active) :
    0 ≤ visitQuadratic c v := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    linarith [c.positive]
  rw [Clock.active, closure_Ioo ho.ne] at hv
  exact mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)

/-- The exact lower bound on the closed entrance interval. -/
theorem visitQuadratic_entrance_lower {v}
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
  simp [visitQuadratic]

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set
open scoped Classical

/-! # Clipped active and waiting velocity intervals, including empty components -/

/-- An empty finite union, with no artificial nonempty component. -/
def visitEmptyUnion : FiniteIntervalUnion where
  count := 0
  component := Fin.elim0
  disjoint := fun i => Fin.elim0 i

/-- The empty representation has empty physical carrier. -/
theorem visitEmptyUnion_carrier : visitEmptyUnion.carrier = ∅ := by
  ext v
  simp only [FiniteIntervalUnion.carrier, visitEmptyUnion, mem_iUnion, mem_empty_iff_false]
  simp

/-- A clipped interval is represented by zero components when its endpoints overlap. -/
def visitIntervalUnion (lo hi : ℝ) : FiniteIntervalUnion :=
  if h : lo < hi then (⟨lo, hi, h⟩ : Interval).toFiniteUnion else visitEmptyUnion

/-- The clipped representation has exactly the scalar open-interval carrier. -/
theorem visitIntervalUnion_carrier lo hi :
    (visitIntervalUnion lo hi).carrier = Ioo lo hi := by
  unfold visitIntervalUnion
  split
  · rw [Interval.toFiniteUnion_carrier]
    rfl
  · rename_i h
    rw [visitEmptyUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp h)]

/-- Two certified disjoint interval components in the existing finite-union API. -/
def visitPairUnion (L R : Interval) (hd : Disjoint L.carrier R.carrier) :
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
theorem visitPairUnion_carrier L R hd :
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

/-- The active velocity intersection in the original physical coordinate. -/
def visitActiveUnion (c : Clock) (J : Interval) : FiniteIntervalUnion :=
  visitIntervalUnion (max (c.vbar - 3 * c.r / 4) J.lo)
    (min (c.vbar + 3 * c.r / 4) J.hi)

/-- Exact active-domain geometry, with emptiness handled by the existing union carrier. -/
theorem visitActiveUnion_carrier c J :
    (visitActiveUnion c J).carrier = c.active ∩ J.carrier := by
  rw [visitActiveUnion, visitIntervalUnion_carrier]
  ext v
  simp only [Clock.active, Interval.carrier, mem_Ioo, max_lt_iff, lt_min_iff,
    mem_inter_iff]
  tauto

/-- The two possible waiting components are disjoint, even before clipping to the outer strip. -/
theorem visitWaiting_components_disjoint (c : Clock) (J : Interval)
    hl
    hr :
    Disjoint (⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩ : Interval).carrier
      (⟨max J.lo (c.vbar + c.r / 2), J.hi, hr⟩ : Interval).carrier := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  change J.lo < v ∧ v < min J.hi (c.vbar - c.r / 2) at hv
  linarith only [hv.2, hw.1, le_max_right J.lo (c.vbar + c.r / 2), min_le_right J.hi (c.vbar - c.r / 2), c.positive]

/-- The waiting domain has zero, one, or two actual nonempty interval components. -/
def visitWaitingUnion (c : Clock) (J : Interval) : FiniteIntervalUnion :=
  if hl : J.lo < min J.hi (c.vbar - c.r / 2) then
    if hr : max J.lo (c.vbar + c.r / 2) < J.hi then
      visitPairUnion ⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩
        ⟨max J.lo (c.vbar + c.r / 2), J.hi, hr⟩
        (visitWaiting_components_disjoint c J hl hr)
    else (⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩ : Interval).toFiniteUnion
  else visitIntervalUnion (max J.lo (c.vbar + c.r / 2)) J.hi

/-- Literal scalar carriers of the two waiting pieces. -/
theorem visitWaitingUnion_components c J :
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
theorem visitWaitingUnion_carrier c J :
    (visitWaitingUnion c J).carrier = J.carrier \ closure c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [visitWaitingUnion_components, Clock.entrance, closure_Ioo ho.ne]
  ext v
  simp only [Interval.carrier, mem_union, mem_Ioo, lt_min_iff, max_lt_iff,
    mem_sdiff, mem_Icc, not_and_or, not_le]
  tauto

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

/-! # Alternating visits using the actual clipped-domain exit families -/

/-- The clock entrance interval in the existing scalar interval API. -/
def visitEntranceInterval (c : Clock) : Interval :=
  ⟨c.vbar - c.r / 2, c.vbar + c.r / 2, by linarith [c.positive]⟩

/-- The clock active interval in the existing scalar interval API. -/
def visitActiveInterval (c : Clock) : Interval :=
  ⟨c.vbar - 3 * c.r / 4, c.vbar + 3 * c.r / 4, by linarith [c.positive]⟩

section
variable {lam Lam : ℝ}

/-- Actual entrance measure number `n+1`, with the source's clipped active and waiting domains. -/
def visitEntrancePiece (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  visitGamma P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T)
    (visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T) n

/-- Actual outgoing measure after entrance number `n+1`. -/
def visitOutgoingPiece (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  visitBeta P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T)
    (visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T) n

end

/-- Every actual entrance piece is finite before taking the infinite counting sum. -/
instance visitEntrancePiece_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (visitEntrancePiece hlam hLam A c J s T P n) := by
  unfold visitEntrancePiece
  infer_instance

/-- Every actual active outgoing piece is finite. -/
instance visitOutgoingPiece_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (visitOutgoingPiece hlam hLam A c J s T P n) := by
  unfold visitOutgoingPiece
  infer_instance

/-- The cylinder's actual counting measure includes the possible initial atom once. -/
def visitStartsQ
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) (_hP : P ∈ forwardCylinder Z0 R hR) : Measure Point :=
  Measure.sum (visitEntrancePiece hlam hLam A c
    (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2) P)

/-! # The actual bounded quadratic Green identity on each active component -/

section
variable {lam Lam : ℝ}

/-- Bounded smooth physical tests obey the Green identity on actual finite unions. -/
theorem visitUnion_identity_bounded_smooth hlam hLam
    (A : SmoothAutonomous lam Lam) H T
    e (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm))
    (hb : ∃ M, ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    phi e.1 = (∫ p, phi p ∂finiteUnionExit hlam hLam A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂finiteUnionGreen hlam hLam A H T e := by
  apply strip_identity_bounded_smooth hlam hLam A
    (H.component (finiteUnionPoleIndex H T e)) T (finiteUnionComponentPole H T e) phi hphi
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun p hp => hM p (H.component_subset _ hp)⟩

/-- The genuine active-component quadratic identity, before any visit summation. -/
theorem visitQuadratic_active_identity hlam hLam
    (A : SmoothAutonomous lam Lam) c J T
    e :
    visitQuadratic c (e.1.velocity 0) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂finiteUnionExit hlam hLam A (visitActiveUnion c J) T e) -
      ∫ p, -2 * A.a (p.position 0) (p.velocity 0)
        ∂finiteUnionGreen hlam hLam A (visitActiveUnion c J) T e := by
  simpa [visitQuadratic_operator] using
    visitUnion_identity_bounded_smooth hlam hLam A (visitActiveUnion c J) T e
      (fun q => visitQuadratic c (q.velocity 0)) ((visitQuadratic_smooth c).comp
        ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))
      (show ∃ M, ∀ p, p.velocity 0 ∈ (visitActiveUnion c J).carrier → |visitQuadratic c (p.velocity 0)| ≤ M ∧ |forwardScalarOperator A.a (fun q => visitQuadratic c (q.velocity 0)) p| ≤ M from by
          refine ⟨max (9 * c.r ^ 2 / 16) (2 * Lam), ?_⟩
          intro p hp
          constructor
          · rw [abs_of_nonneg (visitQuadratic_nonneg c (subset_closure ((visitActiveUnion_carrier c J).le hp).1))]
            exact (visitQuadratic_le c _).trans (le_max_left _ _)
          · rw [visitQuadratic_operator]
            have ha := A.bounds (p.position 0) (p.velocity 0)
            rw [abs_of_nonpos (by nlinarith [ha.1])]
            exact (by nlinarith [ha.2] : -(-2 * A.a (p.position 0) (p.velocity 0)) ≤ 2 * Lam).trans
              (le_max_right _ _))

end

/-! # Integrating the globally elliptic coefficient in the quadratic Green term -/

section
variable {lam Lam : ℝ}

/-- The physical autonomous coefficient is continuous in native kinetic coordinates. -/
theorem visitCoefficient_continuous (A : SmoothAutonomous lam Lam) :
    Continuous (fun p : Point => A.a (p.position 0) (p.velocity 0)) :=
  A.smooth.continuous.comp
    (((continuous_apply 0).comp continuous_position).prodMk
      ((continuous_apply 0).comp continuous_velocity))

section
variable (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) (mu : Measure Point) [IsFiniteMeasure mu]
include hlam

/-- The quadratic Green integrand is integrable against every finite physical measure. -/
theorem visitCoefficient_integrable :
    Integrable (fun p => 2 * A.a (p.position 0) (p.velocity 0)) mu := by
  apply Integrable.mono' (integrable_const (2 * Lam))
    (continuous_const.mul (visitCoefficient_continuous A)).measurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  change ‖2 * A.a (p.position 0) (p.velocity 0)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [(A.bounds (p.position 0) (p.velocity 0)).1])]
  nlinarith [(A.bounds (p.position 0) (p.velocity 0)).2]

/-- Ellipticity bounds the actual quadratic Green term by twice Lam times occupation mass. -/
theorem visitCoefficient_integral_le :
    (∫ p, 2 * A.a (p.position 0) (p.velocity 0) ∂mu) ≤ 2 * Lam * (mu univ).toReal := by
  simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using
    integral_mono_ae (visitCoefficient_integrable hlam A mu)
      (integrable_const (2 * Lam))
      (Filter.Eventually.of_forall (fun p =>
        mul_le_mul_of_nonneg_left (A.bounds (p.position 0) (p.velocity 0)).2 (by norm_num)))

end

end

open Filter
open scoped ENNReal

/-! # Transfer of real densities and Lp bounds through positive measure domination -/

/-- Kinetic volume is sigma finite through its literal product-coordinate equivalence. -/
theorem density_volume_sigmaFinite : SigmaFinite (volume : Measure Point) := (KineticPoint.homeomorphProd 1).symm.measurableEmbedding.sigmaFinite_map

section
variable {X : Type*} [MeasurableSpace X] (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]

/-- A finite dominated measure inherits a nonnegative measurable density and its Lp norm. -/
theorem density_of_le_withDensity
    f (_hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    p (hfp : MemLp f p m)
    (hle : ν ≤ m.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g p m ∧ eLpNorm g p m ≤ eLpNorm f p m := by
  have hac := hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  let g := fun x => (ν.rnDeriv m x).toReal
  have hgm := (Measure.measurable_rnDeriv ν m).ennreal_toReal
  have hrle : ∀ᵐ x ∂m, ν.rnDeriv m x ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      (Measure.measurable_rnDeriv ν m).aemeasurable
    intro E hE _
    have h := Measure.le_iff.1 hle E hE
    rw [← Measure.withDensity_rnDeriv_eq ν m hac, withDensity_apply _ hE,
      withDensity_apply _ hE] at h
    exact h
  have hgf : ∀ᵐ x ∂m, ‖g x‖ ≤ ‖f x‖ := by
    filter_upwards [hrle] with x hx
    simp [Real.norm_eq_abs, abs_of_nonneg (hf0 x),
      abs_of_nonneg (show 0 ≤ g x from ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (hf0 x))
  have hgn := eLpNorm_mono_ae (p := p) hgm.aestronglyMeasurable hgf
  refine ⟨g, hgm, fun _ => ENNReal.toReal_nonneg, ?_,
    hgn.trans_lt hfp, hgn⟩
  rw [← Measure.withDensity_rnDeriv_eq ν m hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- A restricted dominated measure inherits the local norm of the dominating density. -/
theorem density_restrict_of_le_withDensity
    D Q (hD : MeasurableSet D) (hQ : MeasurableSet Q)
    f (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    p (hfp : MemLp f p (m.restrict D))
    (hle : ν ≤ (m.restrict D).withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν.restrict Q = (m.restrict Q).withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g p (m.restrict Q) ∧
      eLpNorm g p (m.restrict Q) ≤ eLpNorm f p (m.restrict D) := by
  let F := D.indicator f
  have hd : m.withDensity (fun x => ENNReal.ofReal (F x)) =
      (m.restrict D).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← withDensity_indicator hD]
    congr 1
    ext x
    by_cases hx : x ∈ D <;> simp [F, hx]
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ :=
    density_of_le_withDensity m ν F (hf.indicator hD) (indicator_nonneg (fun _ _ => hf0 _)) p ((memLp_indicator_iff_restrict hD).2 hfp) (hd.symm ▸ hle)
  refine ⟨g, hgm, hg0, ?_, hgp.restrict Q, ?_⟩
  · rw [hgd, restrict_withDensity hQ]
  · exact (eLpNorm_restrict_le g p m Q).trans
      (hgn.trans_eq (eLpNorm_indicator_eq_eLpNorm_restrict hD))

end

/-- Every forward cylinder lies inside its literal observation strip. -/
theorem cylinder_subset_density_strip (Z₀ : Point) R hR :
    forwardCylinder Z₀ R hR ⊆
      {z | Z₀.time < z.time ∧ z.time < Z₀.time + R ^ 2 ∧
        z.velocity 0 ∈ (capacityCylinderInterval Z₀ R hR).carrier} := fun z hz => ⟨hz.1, hz.2.1, (capacityCylinderPole Z₀ z R hR hz).2.2⟩

/-! # A single clock interval controls cylinders far from zero velocity -/

/-- The source's single clock, with centre v₀ and radius 4R. -/
def farVelocityClock (Z₀ : Point) (R : ℝ) (hR : 0 < R)
    (hfar : 8 * R < |Z₀.velocity 0|) : Clock where
  vbar := Z₀.velocity 0
  r := 4 * R
  nonzero := by intro h; rw [h, abs_zero] at hfar; linarith
  positive := by positivity
  radius := by linarith

/-- The source far-velocity density estimate, conditional only on p:pushforward. -/
theorem cylinder_density_far (hpush : PushforwardStatement)
    lam Lam hlam hLam
    q (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      Z₀ R hR P
      hP,
      8 * R < |Z₀.velocity 0| →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR) =
          (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (6 / q - 4) := by
  obtain ⟨C, hC, hc⟩ := (hpush lam Lam hlam hLam).2 q hq
  refine ⟨C * (4 : ℝ) ^ (6 / q - 4), by positivity, ?_⟩
  intro A Z₀ R hR P hP hfar
  let c := farVelocityClock Z₀ R hR hfar
  have hsub :
    (capacityCylinderInterval Z₀ R hR).carrier ⊆
    (farVelocityClock Z₀ R hR hfar).active := by
    intro v hv
    change Z₀.velocity 0 - R < v ∧ v < Z₀.velocity 0 + R at hv
    change Z₀.velocity 0 - 3 * (4 * R) / 4 < v ∧
      v < Z₀.velocity 0 + 3 * (4 * R) / 4
    constructor <;> linarith [hv.1, hv.2]
  let e := capacityCylinderPole Z₀ P R hR hP
  have he := hsub e.2.2
  obtain ⟨f, hfm, hf0, hfd, hfp, hfn⟩ := hc A c P he
  have hm := stripGreen_mono hlam hLam A
    (capacityCylinderInterval Z₀ R hR) c.activeInterval hsub
    (Z₀.time + R ^ 2) ⊤ le_top e
  have hep : stripEnlargePole (capacityCylinderInterval Z₀ R hR) c.activeInterval hsub
      (Z₀.time + R ^ 2) ⊤ le_top e = densityClockPole c P he := Subtype.ext rfl
  rw [hep, hfd] at hm
  have hD : MeasurableSet (densityClockStrip c P) :=
    (isOpen_Ioi.preimage continuous_time).measurableSet.inter
      (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := density_restrict_of_le_withDensity volume
    (stripGreen hlam hLam A (capacityCylinderInterval Z₀ R hR)
      (Z₀.time + R ^ 2) e) (densityClockStrip c P) (forwardCylinder Z₀ R hR)
    hD (isOpen_forwardCylinder Z₀ R hR).measurableSet f hfm hf0
    (ENNReal.ofReal q) hfp hm
  refine ⟨g, hgm, hg0, hgd, hgp, ?_⟩
  have hn := (ENNReal.toReal_mono hfp.ne hgn).trans hfn
  have hr : c.r ^ (6 / q - 4) = (4 : ℝ) ^ (6 / q - 4) * R ^ (6 / q - 4) :=
    Real.mul_rpow (by norm_num) hR.le
  rw [hr] at hn
  simpa [mul_assoc] using hn

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
open scoped Classical

/-! # Canonical visits in an enlarged bounded velocity strip

Source: companion paper, Lemma 8.6 and its proof. Unlike the cylinder-specific count,
the outer interval is an independent argument. Initial poles at time zero
are retained, as required by the initial atom of the entrance count.
-/

/-- Valid physical poles before a finite horizon, including the initial time. -/
def enlargedVisitPoleSet (H : FiniteIntervalUnion) (T : ℝ) : Set Point :=
  {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}

section
variable (H : FiniteIntervalUnion) (T : ℝ)

/-- The enlarged visit pole carrier is measurable. -/
theorem measurableSet_enlargedVisitPoleSet :
    MeasurableSet (enlargedVisitPoleSet H T) :=
  (isOpen_lt continuous_time continuous_const).measurableSet.inter
    (H.isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Physical poles enter the canonical finite-union pole carrier. -/
def enlargedVisitPole
    (p : enlargedVisitPoleSet H T) : FiniteUnionPole H (T : WithTop ℝ) :=
  ⟨p.1, WithTop.coe_lt_coe.mpr p.2.1, p.2.2⟩

/-- The physical pole inclusion is measurable. -/
theorem measurable_enlargedVisitPole :
    Measurable (enlargedVisitPole H T) := measurable_subtype_coe.subtype_mk

end

/-- Canonical exit kernel extended by zero only outside its valid pole carrier. -/
def enlargedVisitExitKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) :
    Kernel Point Point :=
  visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => finiteUnionExit hlam hLam A H T (enlargedVisitPole H T p))
    ((finiteUnionExit_measurable hlam hLam A H T).comp
      (measurable_enlargedVisitPole H T))

/-- Every enlarged exit kernel has mass at most one. -/
instance enlargedVisitExitKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) :
    IsFiniteKernel (enlargedVisitExitKernel hlam hLam A H T) := by
  refine ⟨1, by simp only [ENNReal.one_lt_top], ?_⟩
  intro p
  change (if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit hlam hLam A H T (enlargedVisitPole H T ⟨p, hp⟩)
    else 0) univ ≤ 1
  split
  · simp only [measure_univ, le_refl]
  · exact zero_le

section
variable {lam Lam : ℝ}

/-- Entrance number `n+1` in the literal enlarged-strip alternating recursion. -/
def enlargedVisitEntrance (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  visitGamma P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T)
    (enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T) n

/-- The enlarged-strip counting measure, including the initial atom exactly once. -/
def enlargedVisitStarts (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) : Measure Point :=
  Measure.sum (enlargedVisitEntrance hlam hLam A c J s T P)

end

/-- Each individual entrance is finite; finiteness of the full sum is a separate estimate. -/
instance enlargedVisitEntrance_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (enlargedVisitEntrance hlam hLam A c J s T P n) := by
  unfold enlargedVisitEntrance
  infer_instance

section
variable {lam Lam : ℝ}

/-- A canonical all-time Green kernel on the active interval. -/
def enlargedActiveGreenKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) : Kernel Point Point :=
  visitExtendKernel {p | p.velocity 0 ∈ c.active}
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
    (fun p => stripGreen hlam hLam A c.activeInterval ⊤
      (densityClockPole c p.1 p.2))
    ((Measure.measurable_measure.mpr
      (stripGreen_measurable_apply hlam hLam A c.activeInterval ⊤)).comp
      (show Measurable (fun p : {p : Point | p.velocity 0 ∈ c.active} =>
        densityClockPole c p.1 p.2) from measurable_subtype_coe.subtype_mk))

/-- Integrate the actual all-time active Green family against physical starting points. -/
def enlargedActiveGreen (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) : Measure Point :=
  enlargedActiveGreenKernel hlam hLam A c ∘ₘ nu

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory

/-! # Literal time and position cells for enlarged-strip visits

Source: companion paper, Lemma 8.6. The first time bin contains its
left endpoint; all subsequent bins are left-open and right-closed.
-/

/-- The source time bin, with the initial atom grouped into bin zero. -/
def enlargedTimeBin (r s : ℝ) (j : ℕ) : Set ℝ :=
  if j = 0 then Icc s (s + r ^ 2)
  else Ioc (s + (j : ℝ) * r ^ 2) (s + ((j : ℝ) + 1) * r ^ 2)

/-- A position cell of width `r³`, on a grid with origin `x`. -/
def enlargedPositionCell (r x : ℝ) (k : ℤ) : Set ℝ :=
  Ico (x + (k : ℝ) * r ^ 3) (x + ((k : ℝ) + 1) * r ^ 3)

/-- A full time-position starting cell, with no velocity restriction. -/
def enlargedStartCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) : Set Point :=
  {p | p.time ∈ enlargedTimeBin c.r s j ∧
    p.position 0 ∈ enlargedPositionCell c.r x k}

/-- The real starting mass in a time-position cell. -/
def enlargedStartCellMass (nu : Measure Point) (c : Clock) (s x : ℝ)
    (j : ℕ) (k : ℤ) : ℝ := (nu (enlargedStartCell c s x j k)).toReal

/-- The position-resolved visit mass, retaining the source entrance support explicitly. -/
def enlargedPositionVisitMass (nu : Measure Point) (c : Clock) (s x : ℝ)
    (j : ℕ) (k : ℤ) : ℝ :=
  (nu (enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ closure c.entrance})).toReal

/-- The source time count, summed over all positions. -/
def enlargedTimeVisitMass (nu : Measure Point) (c : Clock) (s : ℝ) (j : ℕ) : ℝ :=
  (nu {p | p.time ∈ enlargedTimeBin c.r s j ∧
    p.velocity 0 ∈ closure c.entrance}).toReal

/-- The output cell includes precisely the active velocity interval. -/
def enlargedOutputCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) : Set Point :=
  enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ c.active}

/-- Every source position cell is measurable. -/
theorem measurableSet_enlargedPositionCell r x k :
    MeasurableSet (enlargedPositionCell r x k) := measurableSet_Ico

/-- Starting cells are measurable in the physical spacetime carrier. -/
theorem measurableSet_enlargedStartCell c s x j k :
    MeasurableSet (enlargedStartCell c s x j k) :=
  ((show MeasurableSet (enlargedTimeBin c.r s j) from by
      unfold enlargedTimeBin
      split
      · exact measurableSet_Icc
      · exact measurableSet_Ioc).preimage continuous_time.measurable).inter
    ((measurableSet_enlargedPositionCell c.r x k).preimage
      ((continuous_apply 0).comp continuous_position).measurable)

/-- Output cells are measurable in physical spacetime. -/
theorem measurableSet_enlargedOutputCell c s x j k :
    MeasurableSet (enlargedOutputCell c s x j k) :=
  (measurableSet_enlargedStartCell c s x j k).inter
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-! # Literal restarted one-pole density tail

Source: companion paper, Corollary 8.4. This statement is an
explicit hypothesis where used.
-/

/-- The source nonnegative density predicate, on an explicitly specified reference set. -/
def enlargedIsDensityOn (mu : Measure Point) (S : Set Point) (G : Point → ℝ) : Prop :=
  Measurable G ∧ (∀ p, 0 ≤ G p) ∧
    mu = (volume.restrict S).withDensity (fun p => ENNReal.ofReal (G p))

/-- The source `D` predicate, including its real norm bound. -/
def enlargedDensityBound (mu : Measure Point) (S : Set Point) (q K : ℝ) : Prop :=
  ∃ G : Point → ℝ, enlargedIsDensityOn mu S G ∧
    MemLp G (ENNReal.ofReal q) (volume.restrict S) ∧
    (eLpNorm G (ENNReal.ofReal q) (volume.restrict S)).toReal ≤ K

/-- Exponential all-time density tails for every active starting velocity. -/
def RestartTailStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (q : ℝ),
    (1 < q ∧ q < 3 / 2) →
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active),
      ∃ G : Point → ℝ,
        enlargedIsDensityOn
          (stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he))
          (densityClockStrip c e) G ∧
        ∀ t : ℝ, 0 ≤ t →
          MemLp G (ENNReal.ofReal q)
            (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) ∧
          (eLpNorm G (ENNReal.ofReal q)
            (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active})).toReal ≤
            C * Real.exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4)

/-! # Counts and power sums for the canonical enlarged-strip visits

Source: companion paper, Section 8. Both clauses use the same canonical visit measure.
-/

/-- The source admissible range of the barrier degree `alpha`. -/
def enlargedAdmissibleAlpha (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (alpha : ℝ) : Prop :=
  bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
    (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1

/-- The canonical count with time measured from its starting pole. -/
def visitsFromZero
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ)
    (P : Point) : Measure Point :=
  enlargedVisitStarts hlam hLam A c J P.time (P.time + T) P

/-- Position visits: the q-independent counts and the q-dependent power-sum estimate. -/
def PositionVisitsStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ),
    enlargedAdmissibleAlpha lam Lam hlam hLam alpha →
    (∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance →
      ∀ j : ℕ,
        enlargedTimeVisitMass (visitsFromZero hlam hLam A c J T P) c P.time j ≤
          C * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) ∧
        ∀ k : ℤ,
          enlargedPositionVisitMass (visitsFromZero hlam hLam A c J T P) c P.time 0 j k ≤
            C * (1 + (j : ℝ)) ^ (-(2 - alpha) / 2)) ∧
    (∀ q : ℝ, (1 < q ∧ q < 3 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
        (J : Interval) (R T : ℝ) (P : Point),
        0 < R → 0 < T → T ≤ R ^ 2 → |c.vbar| = 2 * c.r →
        closure c.active ⊆ J.carrier →
        P.velocity 0 ∈ closure c.entrance →
        (∑' j : ℕ, ∑' k : ℤ, ENNReal.ofReal
          (enlargedPositionVisitMass (visitsFromZero hlam hLam A c J T P)
            c P.time 0 j k ^ q)) ≤
          ENNReal.ofReal (C * (1 + R / c.r) ^ (1 - (2 - alpha) * (q - 1))))

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
