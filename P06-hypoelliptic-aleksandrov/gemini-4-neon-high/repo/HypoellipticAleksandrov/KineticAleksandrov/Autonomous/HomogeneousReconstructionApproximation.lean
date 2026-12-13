module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceFutureInterior
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyTimeShift
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassQuadratic
import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DualityPotential
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
import Mathlib.Topology.Piecewise

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real
open HypoellipticAleksandrov MeasureTheory SectionTwo

variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))

section
open Evolution
/-- Every bounded Borel source has the actual weak Duhamel forcing equation on the strip. -/
theorem strip_duhamel_weak {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
    (T : ℝ) (g : BoundedBorel Point) :
    IsKineticWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
      (evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
      (duhamelPotential E.2 T g) (fun p => -g p) := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  exact duhamel_bounded_isKineticWeakTransportedSolution (intervalDomain_admissible H)
    (intervalDomain_measurable H) continuous_const (evolutionCoefficient A.a)
    (identityDrift 1) E.1 E.2 hE (evolutionCoefficient_smooth A)
    (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1)
    g g.measurable C hC hg T
end

section
open Set Filter Occupation
open scoped ENNReal ProbabilityTheory
/-- The nonnegative bounded Borel potential equals its unique native Green integral.
This uses boundedness and measurability, without a compact-support or smoothness premise. -/
theorem duhamelPotential_eq_green_bounded_nonneg (T : ℝ)
    (g : BoundedBorel Point) (hg0 : ∀ q, 0 ≤ g q)
    (s : ℝ) (hs : s < T) (p : EvolutionState (intervalDomain H) (fun _ => 0) s)
    (Γ : Measure (ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState 1))
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  have hΩ := intervalDomain_measurable H
  have hγ : Continuous (fun _ : ℝ => (0 : Vec 1)) := continuous_const
  have hgm := g.measurable
  obtain ⟨C, _, hC⟩ := g.exists_bound
  have hgb : ∀ p, g p ≤ C := fun p => (le_abs_self _).trans (by simpa using hC p)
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
  have hF := ENNReal.measurable_ofReal.comp hFm
  have hΓF := hΓ F hF
  rw [lintegral_dirac] at hΓF
  have hin : ∀ τ : ElapsedTime (ENNReal.ofReal (T - s)),
      ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery s p0 τ) =
        ENNReal.ofReal (duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + τ.1)) := by
    intro τ
    have hsr : s ≤ s + τ.1 := le_add_of_nonneg_right τ.2.1.le
    have hint : Integrable (fun w : EvolutionAmbientState 1 => g ⟨s + τ.1, w.1, w.2⟩)
        (K.master (elapsedQuery s p0 τ)) := by
      refine Integrable.mono' (integrable_const (max C 0))
        ((hgm.comp ((KineticPoint.measurable_equivProd_symm 1).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun w => ?_)
      rw [norm_eq_abs, abs_of_nonneg (hg0 _)]
      exact (hgb _).trans (le_max_left _ _)
    have h2 :=
      (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => hg0 _)).symm
    rw [h2]
    congr 1
    unfold duhamelIntegrand
    rw [dite_eq_left (show s ≤ s + τ.1 ∧
      p.1.1 ∈ movingDomain (intervalDomain H) (fun _ => 0) s from ⟨hsr, p.2.1⟩)]
    rfl
  have hfm : Measurable (fun x : ℝ => duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x)) := by
    have := measurable_duhamelIntegrand K hΩ hγ g hgm
    exact this.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hfin : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal (T - s))) :=
    ⟨by rw [elapsedVolume_univ _ hLpos]; exact ENNReal.ofReal_lt_top⟩
  have hnn : ∀ x, 0 ≤ duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x) := fun x =>
    duhamelIntegrand_nonneg K g hg0 _ _
  have hfi : Integrable (fun τ : ElapsedTime (ENNReal.ofReal (T - s)) =>
      duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + τ.1))
      (elapsedVolume (ENNReal.ofReal (T - s))) := by
    refine Integrable.mono' (integrable_const (max C 0))
      (hfm.comp measurable_subtype_coe).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [norm_eq_abs, abs_of_nonneg (hnn _)]
    exact (duhamelIntegrand_le K g hg0 C hC0 hgb _ _).trans (le_max_left _ _)
  have hlint : ∫⁻ q, F q ∂Γ = ENNReal.ofReal
      (duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩) := by
    rw [hΓF, lintegral_congr hin]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun τ => hnn τ.1)]
    congr 1
    rw [integral_elapsed_eq (T - s) hLpos _ hfm, integral_Ioo_shift (fun r =>
      duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ r) s (T - s) hLpos.le]
    unfold duhamelPotential
    simp
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => hg0 _)
    hFm.aestronglyMeasurable]
  change _ = (∫⁻ q, F q ∂Γ).toReal
  have hn : 0 ≤ duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ :=
    integral_nonneg (fun r => duhamelIntegrand_nonneg K g hg0 ⟨s, p.1.1, p.1.2⟩ r)
  rw [hlint, ENNReal.toReal_ofReal hn]
end

section
open Set Filter
open scoped ENNReal
private theorem sourceSlice_integrable (g : BoundedBorel Point)
    (q : EvolutionQuery (intervalDomain H) (fun _ => 0)) :
    Integrable (fun w => g ⟨q.1.2.1, w.1, w.2⟩) (K.master q) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  apply integrable_bounded_real (K.master q) _ _ C (fun w => hg _)
  exact g.measurable.comp ((KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk measurable_id))

/-- The actual finite-horizon Duhamel potential is linear under bounded-source subtraction. -/
theorem strip_duhamel_sub (g f : BoundedBorel Point)
    (p : Point) (T : ℝ) :
    duhamelPotential K T (g - f : BoundedBorel Point) p =
      duhamelPotential K T g p - duhamelPotential K T f p := by
  have hi : duhamelIntegrand K (g - f : BoundedBorel Point) p = fun r =>
      duhamelIntegrand K g p r - duhamelIntegrand K f p r := by
    funext r
    unfold duhamelIntegrand
    split
    · unfold duhamelSourceIntegral
      exact integral_sub (sourceSlice_integrable H K g _) (sourceSlice_integrable H K f _)
    · simp only [sub_self]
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
theorem duhamelPotential_eq_green_bounded (T : ℝ)
    (g : BoundedBorel Point) (s : ℝ) (hs : s < T)
    (p : EvolutionState (intervalDomain H) (fun _ => 0) s)
    (Γ : Measure (ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState 1))
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  let c : BoundedBorel Point := BoundedBorel.const C
  have hp0 : ∀ q, 0 ≤ (g + c) q := by
    intro q
    change 0 ≤ g q + C
    linarith [neg_abs_le (g q), hg q]
  have hmass := greenMeasure_mass_le K s (T - s) (sub_pos.mpr hs) (Measure.dirac p) Γ hΓ
  have : IsFiniteMeasure Γ := ⟨lt_of_le_of_lt hmass (by simp)⟩
  have hi (f : BoundedBorel Point) :
      Integrable (fun q => f ⟨s + q.1.1, q.2.1, q.2.2⟩) Γ := by
    obtain ⟨B, -, hb⟩ := f.exists_bound
    apply integrable_bounded_real Γ _ _ B (fun q => hb _)
    exact f.measurable.comp ((KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd))
  have h1 := duhamelPotential_eq_green_bounded_nonneg H K T (g + c) hp0 s hs p Γ hΓ
  have h2 := duhamelPotential_eq_green_bounded_nonneg H K T c (fun _ => hC) s hs p Γ hΓ
  have hsub := strip_duhamel_sub H K (g + c) c ⟨s, p.1.1, p.1.2⟩ T
  rw [add_sub_cancel_right] at hsub
  rw [hsub, h1, h2, ← integral_sub (hi (g + c)) (hi c)]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change (g _ + C) - C = g _
    ring
end

section
open Set Filter TheoremA Evolution
open scoped Topology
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
theorem stripSourcePotential_eq_green (T : ℝ)
    (g : BoundedBorel Point) (e : StripPole H (T : WithTop ℝ)) :
    stripSourcePotential H K T g e.1 = stripPotentialOfKernel H K T g e := by
  have heT := WithTop.coe_lt_coe.mp e.2.1
  have hh := duhamelPotential_eq_green_bounded H K T (nativeStripSource g)
    e.1.time heT (stripPoleState H T e)
    (greenMeasure K e.1.time _ (stripHorizon_pos H T e) _)
    (greenMeasure_spec K _ _ _ _)
  rw [stripPotentialOfKernel, stripGreenOfKernel,
    integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
      (g.measurable.aestronglyMeasurable)]
  exact hh

/-- Exchanging physical coordinates converts the actual source potential to native weak forcing. -/
theorem stripSourcePotential_weak {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E)
    (T : ℝ) (g : BoundedBorel Point) :
    IsKineticWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1)
      (evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T)
      (stripSourcePotential H E.2 T g ∘ sectionTwoPoint)
      (fun p => -nativeStripSource g p) := by
  have heq : (stripSourcePotential H E.2 T g ∘ sectionTwoPoint) =
      duhamelPotential E.2 T (nativeStripSource g) := by rfl
  rw [heq]
  exact strip_duhamel_weak A H E hE T (nativeStripSource g)
end

section
open Set
open scoped ENNReal
/-- Quadratic mass makes the unique Green measure finite at every horizon. -/
instance stripGreen_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T) :
    IsFiniteMeasure (stripGreen hH hLE hlam hLam A H T e) :=
  ⟨lt_of_le_of_lt (stripGreen_quadratic_mass hH hLE hlam hLam A H T e)
    ENNReal.ofReal_lt_top⟩

/-- Every bounded Borel source is integrable against the same finite or infinite Green measure. -/
theorem stripGreen_integrable
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T)
    (g : BoundedBorel Point) : Integrable g (stripGreen hH hLE hlam hLam A H T e) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  exact integrable_bounded_real _ g g.measurable C hg
end

section
open Set Evolution
/-- Signed smooth compact interior sources have continuous actual Duhamel potentials.
A smooth positive shift reduces this to the nonnegative source theorem. -/
theorem reconstruction_compact_duhamel_continuousOn
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (g : Point → ℝ)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    ContinuousOn (duhamelPotential E.2 T g)
      (evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD := isOpen_duhamelCylinder
    (γ := fun _ => 0) (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  have hgcont : Continuous g := by
    have hh := hgs.continuous.comp (KineticPoint.homeomorphProd 1).continuous
    exact hh
  have hK := hgc.isCompact.image (KineticPoint.homeomorphProd 1).continuous
  obtain ⟨χ, hχ, hc, hs, hb, hone⟩ := exists_smooth_bump_of_isCompact_subset_isOpen hK hU
    (by
      rintro x ⟨p, hp, rfl⟩
      change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D
      simpa only [Equiv.symm_apply_apply] using hgU hp)
  let c := χ ∘ KineticPoint.equivProd 1
  have hcc : HasCompactSupport c := hc.comp_homeomorph (KineticPoint.homeomorphProd 1)
  have hcs := hχ
  have hccont := hχ.continuous.comp (KineticPoint.homeomorphProd 1).continuous
  have hcD : tsupport c ⊆ D := by
    intro p hp
    have hh := hs ((tsupport_comp_subset_preimage χ
      (KineticPoint.homeomorphProd 1).continuous) hp)
    change (KineticPoint.equivProd 1).symm (KineticPoint.equivProd 1 p) ∈ D at hh
    simpa only [Equiv.symm_apply_apply] using hh
  obtain ⟨B, hB⟩ := hgcont.bounded_above_of_compact_support hgc
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hgb : ∀ p, |g p| ≤ C := by
    intro p
    have hh : |g p| ≤ B := by simpa only [norm_eq_abs] using hB p
    exact hh.trans (le_max_left _ _)
  let f : BoundedBorel Point := ⟨g, hgcont.measurable, ⟨C, hC, hgb⟩⟩
  let b : BoundedBorel Point := ⟨fun p => C * c p,
    measurable_const.mul hccont.measurable, ⟨C, hC, fun p => by
      change |C * χ (KineticPoint.equivProd 1 p)| ≤ C
      rw [abs_mul, abs_of_nonneg hC, abs_of_nonneg (hb _).1]
      exact mul_le_of_le_one_right hC (hb _).2⟩⟩
  have hb0 : ∀ p, 0 ≤ b p := fun p => mul_nonneg hC (hb _).1
  have hfb0 : ∀ p, 0 ≤ (f + b) p := by
    intro p
    change 0 ≤ g p + C * c p
    by_cases hp : g p = 0
    · rw [hp, zero_add]
      exact hb0 p
    · have hcp : c p = 1 := hone _ ⟨p, subset_tsupport _ hp, rfl⟩
      rw [hcp, mul_one]
      linarith only [neg_abs_le (g p), hgb p]
  have hbs : ContDiff ℝ (⊤ : ℕ∞) (rawLift b) := contDiff_const.mul hcs
  have hbc : HasCompactSupport (b : Point → ℝ) := hcc.mul_left
  have hbD : tsupport (b : Point → ℝ) ⊆ D :=
    (tsupport_mul_subset_right).trans hcD
  have hfbs := hgs.add hbs
  have hfbc := hgc.add hbc
  have hfbD :=
    (tsupport_add _ _).trans (union_subset hgU hbD)
  have hcont (u : Point → ℝ) (hu0 : ∀ p, 0 ≤ u p)
      (hus : ContDiff ℝ (⊤ : ℕ∞) (rawLift u)) (huc : HasCompactSupport u)
      (huD : tsupport u ⊆ D) : ContinuousOn (duhamelPotential E.2 T u)
        (evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T) := by
    obtain ⟨-, -, -, -, -, hcont, -⟩ :=
      kinetic_duhamel hH (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
        hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
        (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
        (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
        E.1 E.2 hE T u hu0 hus huc huD
    exact hcont
  have hh := (hcont (f + b) hfb0 hfbs hfbc hfbD).sub (hcont b hb0 hbs hbc hbD)
  apply hh.congr
  intro p _
  have hs := strip_duhamel_sub H E.2 (f + b) b p T
  rw [add_sub_cancel_right] at hs
  exact hs
end

section
open Set Filter Evolution
open scoped CompactlySupported Topology
/-- Multiplying a locally continuous source by an interior compact cutoff is continuous. -/
theorem reconstruction_cutoff_mul_continuous
    {V : Set (ℝ × Vec 1 × Vec 1)} (hV : IsOpen V)
    {g χ : (ℝ × Vec 1 × Vec 1) → ℝ}
    (hg : ContinuousOn g V) (hχ : Continuous χ) (hs : tsupport χ ⊆ V) :
    Continuous (fun x => χ x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ V
  · exact hχ.continuousAt.mul (hg.continuousAt (hV.mem_nhds hx))
  · have ht : x ∈ (tsupport χ)ᶜ := fun hh => hx (hs hh)
    have hn := isClosed_tsupport χ |>.isOpen_compl.mem_nhds ht
    apply (show ContinuousAt (fun _ : ℝ × Vec 1 × Vec 1 => (0 : ℝ)) x
      from continuousAt_const).congr
    filter_upwards [hn] with y hy
    have hz : χ y = 0 := by
      by_contra hh
      exact hy (subset_tsupport χ hh)
    simp only [hz, zero_mul]

/-- A continuous compact interior function admits a smooth compact interior approximation. -/
theorem reconstruction_smooth_compact_close
    {V : Set (ℝ × Vec 1 × Vec 1)} (hV : IsOpen V)
    (g : (ℝ × Vec 1 × Vec 1) → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (ℝ × Vec 1 × Vec 1) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ V ∧
      ∀ x, |f x - g x| ≤ ε := by
  obtain ⟨ψ, hψ, hψc, hψs, hb, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hc.isCompact hV hs
  let G : C_c(ℝ × Vec 1 × Vec 1, ℝ) := ⟨⟨g, hg⟩, hc⟩
  obtain ⟨f, hf, hclose⟩ := exists_smooth_compact_probe_close G ε hε
  refine ⟨fun x => ψ x * f x, hψ.mul hf, hψc.mul_right,
    tsupport_mul_subset_left.trans hψs, fun x => ?_⟩
  have hpg : ψ x * g x = g x := by
    by_cases hx : g x = 0
    · simp only [hx, mul_zero]
    · rw [hone x (subset_tsupport _ hx), one_mul]
  have heq : ψ x * f x - g x = ψ x * (f x - g x) := by rw [mul_sub, hpg]
  rw [heq, abs_mul, abs_of_nonneg (hb x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb x).2).trans (hclose x)

/-- Closed scalar truncation, embedded in native product coordinates. -/
def reconstructionTrim (H : Interval) (a T δ R : ℝ) :
    Set (ℝ × Vec 1 × Vec 1) :=
  (fun q : ℝ × ℝ × ℝ => (q.1, (fun _ : Fin 1 => q.2.1),
    (fun _ : Fin 1 => q.2.2))) ''
      (Icc a (T - δ) ×ˢ (Icc (H.lo + δ) (H.hi - δ) ×ˢ Icc (-R) R))

/-- The trimmed coordinate box is compact. -/
theorem isCompact_reconstructionTrim (H : Interval) (a T δ R : ℝ) :
    IsCompact (reconstructionTrim H a T δ R) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    (continuous_fst.prodMk ((continuous_pi fun _ => continuous_snd.fst).prodMk
      (continuous_pi fun _ => continuous_snd.snd)))

/-- Membership in the trimmed box is exactly its scalar coordinate inequalities. -/
theorem mem_reconstructionTrim (H : Interval) (a T δ R : ℝ)
    (x : ℝ × Vec 1 × Vec 1) :
    x ∈ reconstructionTrim H a T δ R ↔
      a ≤ x.1 ∧ x.1 ≤ T - δ ∧ H.lo + δ ≤ x.2.1 0 ∧
        x.2.1 0 ≤ H.hi - δ ∧ |x.2.2 0| ≤ R := by
  constructor
  · rintro ⟨q, ⟨ht, hv, hx⟩, rfl⟩
    exact ⟨ht.1, ht.2, hv.1, hv.2, abs_le.mpr hx⟩
  · rintro ⟨htl, htu, hvl, hvu, hx⟩
    refine ⟨(x.1, x.2.1 0, x.2.2 0), ⟨⟨htl, htu⟩, ⟨hvl, hvu⟩, abs_le.mp hx⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext i; fin_cases i; rfl)

/-- Interior source domain in native product coordinates. -/
def reconstructionSourceDomain (H : Interval) (sMinus T : ℝ) :
    Set (ℝ × Vec 1 × Vec 1) :=
  {x | sMinus < x.1 ∧ x.1 < T ∧ x.2.1 0 ∈ H.carrier}

/-- The native source domain is open. -/
theorem isOpen_reconstructionSourceDomain (H : Interval) (sMinus T : ℝ) :
    IsOpen (reconstructionSourceDomain H sMinus T) := by
  have heq : reconstructionSourceDomain H sMinus T =
      (Prod.fst ⁻¹' Ioo sMinus T) ∩
        ((fun x : ℝ × Vec 1 × Vec 1 => x.2.1 0) ⁻¹' H.carrier) := by
    ext x
    simp only [reconstructionSourceDomain, mem_ofPred, mem_inter_iff, mem_preimage,
      mem_Ioo, and_assoc]
  rw [heq]
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_snd.fst))

/-- The proper exponential weight bounds the absolute spatial coordinate. -/
theorem abs_le_reconstructionSpatialWeight (x : ℝ) :
    |x| ≤ reconstructionSpatialWeight x := by
  have hp := add_one_le_exp x
  have hm := add_one_le_exp (-x)
  have hxp := (exp_pos x).le
  have hxm := (exp_pos (-x)).le
  unfold reconstructionSpatialWeight
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith
  · rw [abs_of_nonpos hx]
    linarith

/-- The localization error weight, including terminal, velocity, and spatial collars. -/
def reconstructionErrorWeight (H : Interval) (T δ R : ℝ)
    (x : ℝ × Vec 1 × Vec 1) : ℝ :=
  exp 1 * reconstructionCollarWeight H δ (x.2.1 0) +
    (if T - δ < x.1 then 1 else 0) + reconstructionSpatialWeight (x.2.2 0) / R

/-- Outside the trimmed box at future times, the localization error weight is at least one. -/
theorem reconstructionErrorWeight_ge_one (H : Interval) (a T : ℝ) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (x : ℝ × Vec 1 × Vec 1)
    (ha : a ≤ x.1) (hx : x ∉ reconstructionTrim H a T δ R) :
    1 ≤ reconstructionErrorWeight H T δ R x := by
  classical
  have hcol : 0 ≤ exp 1 * reconstructionCollarWeight H δ (x.2.1 0) :=
    mul_nonneg (exp_pos _).le (reconstructionCollarWeight_nonneg _ _ _)
  have hsp : 0 ≤ reconstructionSpatialWeight (x.2.2 0) / R :=
    div_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le) hR.le
  unfold reconstructionErrorWeight
  by_cases ht : T - δ < x.1
  · rw [ite_eq_left ht]
    linarith only [hcol, hsp]
  · rw [ite_eq_right ht, add_zero]
    have htu := le_of_not_gt ht
    by_cases hl : H.lo + δ ≤ x.2.1 0
    · by_cases hh : x.2.1 0 ≤ H.hi - δ
      · have hs : R < |x.2.2 0| := lt_of_not_ge
          (fun hs => hx ((mem_reconstructionTrim H a T δ R x).mpr ⟨ha, htu, hl, hh, hs⟩))
        have hd : 1 ≤ reconstructionSpatialWeight (x.2.2 0) / R :=
          (le_div_iff₀ hR).mpr (by
            simpa only [one_mul] using hs.le.trans (abs_le_reconstructionSpatialWeight _))
        linarith only [hcol, hd]
      · have hs : H.hi - δ < x.2.1 0 := lt_of_not_ge hh
        have hd : -1 ≤ (x.2.1 0 - H.hi) / δ :=
          (le_div_iff₀ hδ).mpr (by linarith only [hs])
        have he : 1 ≤ exp 1 * exp ((x.2.1 0 - H.hi) / δ) := by
          rw [← exp_add]
          exact one_le_exp_iff.mpr (by linarith only [hd])
        have hn := mul_nonneg (exp_pos (1 : ℝ)).le
          (exp_pos ((H.lo - x.2.1 0) / δ)).le
        unfold reconstructionCollarWeight
        nlinarith
    · have hs : x.2.1 0 < H.lo + δ := lt_of_not_ge hl
      have hd : -1 ≤ (H.lo - x.2.1 0) / δ :=
        (le_div_iff₀ hδ).mpr (by linarith only [hs])
      have he : 1 ≤ exp 1 * exp ((H.lo - x.2.1 0) / δ) := by
        rw [← exp_add]
        exact one_le_exp_iff.mpr (by linarith only [hd])
      have hn := mul_nonneg (exp_pos (1 : ℝ)).le
        (exp_pos ((x.2.1 0 - H.hi) / δ)).le
      unfold reconstructionCollarWeight
      nlinarith

/-- Bounded continuous strip sources have actual smooth compact approximants with an
explicit pointwise collar error. -/
theorem exists_reconstruction_compact_source_approx
    (H : Interval) (sMinus a T : ℝ) (ha : sMinus < a) {δ R ε : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hε : 0 < ε)
    (g : (ℝ × Vec 1 × Vec 1) → ℝ)
    (hg : ContinuousOn g (reconstructionSourceDomain H sMinus T))
    (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ x, |g x| ≤ C) :
    ∃ f : (ℝ × Vec 1 × Vec 1) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ reconstructionSourceDomain H sMinus T ∧
      ∀ x, a ≤ x.1 →
        |f x - g x| ≤ ε + C * reconstructionErrorWeight H T δ R x := by
  have hU := isOpen_reconstructionSourceDomain H sMinus T
  have hKU : reconstructionTrim H a T δ R ⊆ reconstructionSourceDomain H sMinus T := by
    intro x hx
    obtain ⟨htl, htu, hvl, hvu, _⟩ := (mem_reconstructionTrim H a T δ R x).mp hx
    exact ⟨ha.trans_le htl, by linarith only [htu, hδ],
      by constructor <;> linarith only [hvl, hvu, hδ]⟩
  obtain ⟨χ, hχ, hc, hs, hb, hone⟩ := exists_smooth_bump_of_isCompact_subset_isOpen
    (isCompact_reconstructionTrim H a T δ R) hU hKU
  have hcont := reconstruction_cutoff_mul_continuous hU hg hχ.continuous hs
  have hcomp : HasCompactSupport (fun x => χ x * g x) := hc.mul_right
  obtain ⟨f, hf, hfc, hfs, hclose⟩ := reconstruction_smooth_compact_close hU
    (fun x => χ x * g x) hcont hcomp (tsupport_mul_subset_left.trans hs) hε
  refine ⟨f, hf, hfc, hfs, fun x hax => ?_⟩
  have hweight : 0 ≤ reconstructionErrorWeight H T δ R x := by
    unfold reconstructionErrorWeight
    exact add_nonneg (add_nonneg
      (mul_nonneg (exp_pos _).le (reconstructionCollarWeight_nonneg _ _ _))
      (by split_ifs <;> norm_num))
      (div_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le) hR.le)
  have herror : |χ x * g x - g x| ≤ C * reconstructionErrorWeight H T δ R x := by
    by_cases hx : x ∈ reconstructionTrim H a T δ R
    · rw [hone _ hx, one_mul, sub_self, abs_zero]
      exact mul_nonneg hC hweight
    · have he : χ x * g x - g x = -(1 - χ x) * g x := by ring
      rw [he, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
      have hh : (1 - χ x) * |g x| ≤ C :=
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [(hb x).1])).trans (hgb x)
      exact hh.trans (le_mul_of_one_le_right hC
        (reconstructionErrorWeight_ge_one H a T hδ hR x hax hx))
  have heq : f x - g x = (f x - χ x * g x) + (χ x * g x - g x) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (hclose x) herror)
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
