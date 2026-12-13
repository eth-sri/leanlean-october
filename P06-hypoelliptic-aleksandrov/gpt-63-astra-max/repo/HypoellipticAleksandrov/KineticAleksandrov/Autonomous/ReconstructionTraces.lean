module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassInfinite
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceRestriction

/-! # Autonomous strip specialization of the shared bounded-source weak theorem

The shared signed Borel-source identity supplies the forcing equation. No smoothness or
separation from the velocity faces is imposed on the source.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open HypoellipticAleksandrov MeasureTheory
open SectionTwo Evolution

open Set Filter
open Occupation
open scoped ENNReal ProbabilityTheory

/-! # Bounded Borel Green representation with the exact finite elapsed-time measure -/

/-- The nonnegative bounded Borel potential equals its unique native Green integral.
This uses boundedness and measurability, without a compact-support or smoothness premise. -/
theorem duhamelPotential_eq_green_bounded_nonneg H
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) T
    (g : BoundedBorel Point) (hg0 : ∀ q, 0 ≤ g q)
    s (hs : s < T) p
    Γ
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  have hgm := g.measurable
  obtain ⟨C, _, hC⟩ := g.exists_bound
  have hgb := fun p => (le_abs_self _).trans (hC p)
  have hLpos := sub_pos.2 hs
  have hC0 := (hg0 ⟨0, 0, 0⟩).trans (hgb _)
  let p0 := p
  let F : ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState 1 → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (g ⟨s + q.1.1, q.2.1, q.2.2⟩)
  have hFm : Measurable (fun q : ElapsedTime (ENNReal.ofReal (T - s)) ×
      EvolutionAmbientState 1 => g ⟨s + q.1.1, q.2.1, q.2.2⟩) := by
    apply hgm.comp
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
        measurable_snd)
  have hΓF := hΓ F (ENNReal.measurable_ofReal.comp hFm)
  rw [lintegral_dirac] at hΓF
  have hin : ∀ τ : ElapsedTime (ENNReal.ofReal (T - s)),
      ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery s p0 τ) =
        ENNReal.ofReal (duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + τ.1)) := by
    intro τ
    have hint : Integrable (fun w => g ⟨s + τ.1, w.1, w.2⟩)
        (K.master (elapsedQuery s p0 τ)) := by
      refine Integrable.mono' (integrable_const (max C 0))
        (hgm.comp ((KineticPoint.measurable_equivProd_symm 1).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      bound
    rw [(ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => hg0 _)).symm]
    congr 1
    unfold duhamelIntegrand
    rw [dite_eq_left (show s ≤ s + τ.1 ∧
      p.1.1 ∈ movingDomain (intervalDomain H) (fun _ => 0) s from ⟨le_add_of_nonneg_right τ.2.1.le, p.2.1⟩)]
    rfl
  have hfm : Measurable (fun x => duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x)) := by
    have := measurable_duhamelIntegrand K (intervalDomain_measurable H) continuous_const g hgm
    exact this.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hfin : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal (T - s))) :=
    ⟨by rw [elapsedVolume_univ _ hLpos]; exact ENNReal.ofReal_lt_top⟩
  have hnn : ∀ x, 0 ≤ duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x) := fun x =>
    duhamelIntegrand_nonneg K g hg0 _ _
  have hfi : Integrable (fun τ =>
      duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + τ.1))
      (elapsedVolume (ENNReal.ofReal (T - s))) := by
    refine Integrable.mono' (integrable_const (max C 0))
      (hfm.comp measurable_subtype_coe).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    exact (duhamelIntegrand_le K g hg0 C hC0 hgb _ _).trans (le_max_left _ _)
  have hlint : ∫⁻ q, F q ∂Γ = ENNReal.ofReal
      (duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩) := by
    rw [hΓF, lintegral_congr hin]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun τ => hnn τ.1)]
    congr 1
    rw [integral_elapsed_eq (T - s) hLpos _ hfm, integral_Ioo_shift (duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩) s (T - s) hLpos.le]
    unfold duhamelPotential
    simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => hg0 _)
    hFm.aestronglyMeasurable]
  have hn : 0 ≤ duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ :=
    integral_nonneg (duhamelIntegrand_nonneg K g hg0 ⟨s, p.1.1, p.1.2⟩)
  rw [hlint, ENNReal.toReal_ofReal hn]

/-! # Signed bounded-source Green representation

A constant positive shift reduces the signed representation to the proved nonnegative
representation. Integrability and Duhamel linearity use the shared bounded-source API.
-/

section
variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))

private theorem sourceSlice_integrable (g : BoundedBorel Point)
    q :
    Integrable (fun w => g ⟨q.1.2.1, w.1, w.2⟩) (K.master q) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  apply integrable_bounded_real (K.master q) _ _ C (fun w => hg _)
  exact g.measurable.comp ((KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk measurable_id))

/-- The actual finite-horizon Duhamel potential is linear under bounded-source subtraction. -/
theorem strip_duhamel_sub g f
    (p : Point) T :
    duhamelPotential K T (g - f : BoundedBorel Point) p =
      duhamelPotential K T g p - duhamelPotential K T f p := by
  have hi : duhamelIntegrand K (g - f : BoundedBorel Point) p = fun r =>
      duhamelIntegrand K g p r - duhamelIntegrand K f p r := by
    funext r
    unfold duhamelIntegrand
    split
    · exact integral_sub (sourceSlice_integrable H K g _) (sourceSlice_integrable H K f _)
    simp
  obtain ⟨Cg, hCg, hg⟩ := g.exists_bound
  obtain ⟨Cf, hCf, hf⟩ := f.exists_bound
  unfold duhamelPotential
  rw [hi]
  exact integral_sub
    (integrableOn_duhamelIntegrand_bounded K (intervalDomain_measurable H)
      continuous_const g g.measurable Cg hCg hg p T)
    (integrableOn_duhamelIntegrand_bounded K (intervalDomain_measurable H)
      continuous_const f f.measurable Cf hCf hf p T)

/-- Every bounded signed Borel source has the exact actual Green representation. -/
theorem duhamelPotential_eq_green_bounded T
    (g : BoundedBorel Point) s (hs : s < T)
    p
    Γ
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  let c : BoundedBorel Point := BoundedBorel.const C
  have : IsFiniteMeasure Γ := ⟨lt_of_le_of_lt
    (greenMeasure_mass_le K s (T - s) (sub_pos.mpr hs) (Measure.dirac p) Γ hΓ) (by simp)⟩
  have hi (f : BoundedBorel Point) :
      Integrable (fun q => f ⟨s + q.1.1, q.2.1, q.2.2⟩) Γ := by
    obtain ⟨B, -, hb⟩ := f.exists_bound
    apply integrable_bounded_real Γ _ _ B (fun q => hb _)
    exact f.measurable.comp ((KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd))
  have h1 := duhamelPotential_eq_green_bounded_nonneg H K T (g + c) (by
    intro q
    change 0 ≤ g q + C
    linarith [neg_abs_le (g q), hg q]) s hs p Γ hΓ
  have hsub := strip_duhamel_sub H K (g + c) c ⟨s, p.1.1, p.1.2⟩ T
  rw [add_sub_cancel_right] at hsub
  rw [hsub, h1, duhamelPotential_eq_green_bounded_nonneg H K T c (fun _ => hC) s hs p Γ hΓ, ← integral_sub (hi (g + c)) (hi c)]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change g _ + C - C = g _
    ring

end

open scoped Topology

/-! # Quadratic bounds and velocity-face limits for bounded Borel source potentials -/

open TheoremA

/-! # Actual physical bounded-source potentials, weak forcing, and zero boundary limits

All source integrals use the unique killed Green measure. The only external hypotheses
of the canonical construction are the evolution inputs. No regularity of a Borel
source potential is asserted.
-/

/-- Exchange physical position and velocity in a bounded Borel source. -/
def nativeStripSource (g : BoundedBorel Point) : BoundedBorel Point :=
  ⟨g ∘ sectionTwoPoint, g.measurable.comp (continuous_sectionTwoPoint 1).measurable, by
    obtain ⟨C, hC, hg⟩ := g.exists_bound
    exact ⟨C, hC, fun p => hg _⟩⟩

/-- The physical source potential is the actual Duhamel potential in native coordinates. -/
def stripSourcePotential (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : ℝ) (g : BoundedBorel Point) (p : Point) : ℝ :=
  duhamelPotential K T (nativeStripSource g) (sectionTwoPoint p)

/-- Every valid physical pole has the actual signed bounded-source Green representation. -/
theorem stripSourcePotential_eq_green H
    K T
    g e :
    stripSourcePotential H K T g e.1 = stripPotentialOfKernel H K T g e := by
  have hh := duhamelPotential_eq_green_bounded H K T (nativeStripSource g)
    e.1.time (WithTop.coe_lt_coe.mp e.2.1) (stripPoleState H T e)
    (greenMeasure K e.1.time _ (stripHorizon_pos H T e) _)
    (greenMeasure_spec K _ _ _ _)
  rw [stripPotentialOfKernel, stripGreenOfKernel,
    integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
      (show AEStronglyMeasurable g _ from
        g.measurable.aestronglyMeasurable)]
  exact hh

/-! # Bounded Borel source integrals at finite and infinite terminal horizons -/

/-- Quadratic mass makes the unique Green measure finite at every horizon. -/
instance stripGreen_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T) :
    IsFiniteMeasure (stripGreen hlam hLam A H T e) :=
  ⟨lt_of_le_of_lt (stripGreen_quadratic_mass hlam hLam A H T e)
    ENNReal.ofReal_lt_top⟩

/-! # Open strip and terminal/lateral exit for homogeneous reconstruction

The initial time is absent from the regularity set. Endpoint identities require a
strictly larger regularity strip, as the endpoint convention requires.
-/

/-- The physical finite strip, open at both time endpoints. -/
def reconstructionStrip (H : Interval) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The prescribed exit omits the initial velocity face. -/
def reconstructionExit (H : Interval) (sMinus T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ Set.Icc H.lo H.hi} ∪
    {p | sMinus < p.time ∧ p.time < T ∧
      (p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi)}

open Parabolic

/-! # The actual bounded Borel source of a regular strip test

The negative kinetic operator is extended by zero outside the open strip. Its
boundedness and measurability follow from the source test hypotheses, not a new premise.
-/

/-- The reconstruction regularity domain is open. -/
theorem isOpen_reconstructionStrip H sMinus T :
    IsOpen (reconstructionStrip H sMinus T) :=
  (isOpen_Ioi.preimage continuous_time).inter (isOpen_stripPast H T)

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- A C112 test has a continuous scalar kinetic operator on its regularity set. -/
theorem continuousOn_forwardScalarOperator
    {D : Set Point} {phi : Point → ℝ} (hphi : IsKineticC112On phi D) :
    ContinuousOn (forwardScalarOperator A.a phi) D := by
  have hv : Continuous (fun p : Point => p.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  exact (hphi.continuousOn_kineticTimeDerivative.add (hv.continuousOn.mul
    ((continuous_apply 0).comp_continuousOn
      hphi.continuousOn_kineticPositionGradient))).add
    ((A.smooth.continuous.comp (((continuous_apply 0).comp continuous_position).prodMk hv)).continuousOn.mul ((continuous_apply 0).comp_continuousOn
      ((continuous_apply 0).comp_continuousOn hphi.continuousOn_kineticVelocityHessian)))

/-- The source assumptions supply an actual zero-extended bounded Borel negative operator. -/
theorem exists_bounded_reconstruction_source
    H sMinus T (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hb : ∃ M, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ g : BoundedBorel Point,
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) := by
  classical
  obtain ⟨M, hM⟩ := hb
  let D := reconstructionStrip H sMinus T
  let f := D.piecewise (-forwardScalarOperator A.a phi ·) (fun _ => 0)
  refine ⟨(⟨f, (continuousOn_forwardScalarOperator A hphi).neg.measurable_piecewise
    continuous_const.continuousOn (isOpen_reconstructionStrip H sMinus T).measurableSet, ⟨max M 0, le_max_right _ _, by
    intro p
    by_cases hp : p ∈ D
    · dsimp [f]
      rw [piecewise_eq_of_mem D _ _ hp, abs_neg]
      grind
    · aesop⟩⟩), ?_, ?_⟩
  · intro p hp
    change f p = _
    exact piecewise_eq_of_mem D _ _ hp
  · intro p hp
    change f p = _
    exact piecewise_eq_of_notMem D _ _ hp

end

/-! # Boundary values and sequential traces of the actual reconstruction candidate

The candidate is phi minus the actual bounded-source Green potential. Boundary
values and limits are proved directly; no interior smoothness is asserted here.
-/

/-- The actual pointwise difference used in homogeneous reconstruction. -/
def stripReconstructionCandidate (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : ℝ) (phi : Point → ℝ) (g : BoundedBorel Point) (p : Point) : ℝ :=
  phi p - stripSourcePotential H K T g p

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
