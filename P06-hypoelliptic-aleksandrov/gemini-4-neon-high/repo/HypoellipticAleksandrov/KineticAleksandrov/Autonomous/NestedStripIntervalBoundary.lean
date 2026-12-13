module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripSourceIdentity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitFunctionalDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripCoordinates
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitConeTransition
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.GreenTestExtensionSpatialTail
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassQuadratic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EarlyExit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open SectionTwo TheoremA Evolution Parabolic
open scoped ENNReal
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Internal exits for a pair of single intervals in physical coordinates. -/
def nestedIntervalInternalExit (H1 H2 : Interval) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧
    (p.velocity 0 = H1.lo ∨ p.velocity 0 = H1.hi) ∧ p.velocity 0 ∈ H2.carrier}

/-- The actual interval internal-exit set is Borel. -/
theorem measurableSet_nestedIntervalInternalExit (H1 H2 : Interval) (sMinus T : ℝ) :
    MeasurableSet (nestedIntervalInternalExit H1 H2 sMinus T) := by
  have hv : Measurable (fun p : Point => p.velocity 0) :=
    ((continuous_apply 0).comp continuous_velocity).measurable
  exact (measurableSet_lt measurable_const continuous_time.measurable).inter
    ((measurableSet_lt continuous_time.measurable measurable_const).inter
      (((measurableSet_eq_fun hv measurable_const).union
        (measurableSet_eq_fun hv measurable_const)).inter
        (isOpen_Ioo.measurableSet.preimage hv)))

/-- Outside the internal restart boundary the larger source potential is zero at smaller exits. -/
theorem nestedSourcePotential_zero_outer
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval)
    (hsub : H1.carrier ⊆ H2.carrier) (E : StripEvolution H2)
    (hE : IsStripEvolution A H2 E) (sMinus T : ℝ) (f : exitProbeSubmodule)
    (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier})
    (p : Point) (hp : p ∈ reconstructionExit H1 sMinus T)
    (hn : p ∉ nestedIntervalInternalExit H1 H2 sMinus T) :
    nestedSourcePotential H2 E T f p = 0 := by
  have hz := nestedSourcePotential_continuous_zero_exit hH hlam hLam A H2 E hE T f hfn hs
  rcases hp with hp | hp
  · exact hz.2.1 p hp.1
  · have hv : p.velocity 0 ∉ H2.carrier := fun hv => hn ⟨hp.1, hp.2.1, hp.2.2, hv⟩
    have hc := (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T
      (Or.inr (Or.inr hp))).2
    apply hz.2.2 p
    change ¬ (H2.lo < p.velocity 0 ∧ p.velocity 0 < H2.hi) at hv
    by_cases hl : p.velocity 0 = H2.lo
    · exact Or.inl hl
    · exact Or.inr (le_antisymm hc.2 (by
        by_contra hn
        exact hv ⟨lt_of_le_of_ne hc.1 (Ne.symm hl), lt_of_not_ge hn⟩))

/-- The larger Green source integral is the smaller integral plus its true internal restart.
The restart measure is the smaller exit measure restricted to the literal internal boundary. -/
theorem nestedSourcePotential_restart_identity (H1 H2 : Interval)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier}) :
    (∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H1 T e) +
      ∫ p, nestedSourcePotential H2 (stripEvolution hH hLE hlam hLam A H2) T f p
        ∂(stripExit hH hLE hlam hLam A H1 T e).restrict
          (nestedIntervalInternalExit H1 H2 sMinus T) := by
  let u := nestedSourcePotential H2 (stripEvolution hH hLE hlam hLam A H2) T f
  have hp : ∀ᵐ p ∂stripExit hH hLE hlam hLam A H1 T e,
      p ∈ reconstructionExit H1 sMinus T := by
    rw [ae_iff]
    exact (strip_exit_probability hH hLE hlam hLam A H1 sMinus T e he.le).2.1
  have heq : u =ᵐ[stripExit hH hLE hlam hLam A H1 T e]
      (nestedIntervalInternalExit H1 H2 sMinus T).indicator u := by
    filter_upwards [hp] with p hp
    by_cases hm : p ∈ nestedIntervalInternalExit H1 H2 sMinus T
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      exact nestedSourcePotential_zero_outer hH hlam hLam A H1 H2 hsub _
        (stripEvolution_spec hH hLE hlam hLam A H2) sMinus T f hfn hs p hp hm
  have hid := nestedSourcePotential_small_identity hH hLE hlam hLam A H1 H2 hsub
    sMinus T e he f hfn hs
  change _ = _ + ∫ p, u p ∂stripExit hH hLE hlam hLam A H1 T e at hid
  rw [integral_congr_ae heq,
    integral_indicator (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] at hid
  exact hid

/-- The larger-interval restart measure is the subtype pullback of the actual restricted exit. -/
def nestedIntervalRestartPoles
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) : Measure (StripPole H2 (T : WithTop ℝ)) :=
  ((stripExit hH hLE hlam hLam A H1 T e).restrict
    (nestedIntervalInternalExit H1 H2 sMinus T)).comap Subtype.val

/-- The actual restart pole measure is finite. -/
instance nestedIntervalRestartPoles_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e) := by
  unfold nestedIntervalRestartPoles
  infer_instance

/-- The finite pole predicate for an interval is a Borel set in physical coordinates. -/
theorem measurableSet_nestedIntervalPole (H : Interval) (T : ℝ) :
    MeasurableSet {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} := by
  convert (isOpen_stripPast H T).measurableSet using 1
  ext p
  exact and_congr WithTop.coe_lt_coe Iff.rfl

section
variable (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 (T : WithTop ℝ))

/-- The restart poles recover precisely the actual smaller exit restricted to the internal face. -/
theorem nestedIntervalRestartPoles_map :
    (nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e).map Subtype.val =
      (stripExit hH hLE hlam hLam A H1 T e).restrict
        (nestedIntervalInternalExit H1 H2 sMinus T) := by
  unfold nestedIntervalRestartPoles
  refine (map_comap_subtype_coe (measurableSet_nestedIntervalPole H2 T) _).trans ?_
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_restrict_mem
    (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] with p hp
  exact ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2.2⟩

/-- Genuine restart poles retain the strict lower-time support of the internal face. -/
theorem nestedIntervalRestartPoles_ae_time_gt :
    ∀ᵐ ep ∂nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e,
      sMinus < ep.1.time := by
  have ht : ∀ᵐ p ∂(stripExit hH hLE hlam hLam A H1 T e).restrict
      (nestedIntervalInternalExit H1 H2 sMinus T), sMinus < p.time := by
    filter_upwards [ae_restrict_mem
      (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] with p hp
    exact hp.1
  rw [← nestedIntervalRestartPoles_map hH hLE hlam hLam A H1 H2 sMinus T e] at ht
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H2 T)).ae_map_iff).mp ht

end

/-- The larger Green mixture of internal restart poles is the actual measurable measure bind. -/
def nestedIntervalRestartGreen
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) : Measure Point :=
  (nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e).bind
    (stripGreen hH hLE hlam hLam A H2 T)

/-- Uniform interval geometry makes the actual restart Green mixture finite. -/
instance nestedIntervalRestartGreen_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (nestedIntervalRestartGreen hH hLE hlam hLam A H1 H2 sMinus T e) := by
  let τ := nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e
  let C := finiteUnionGreenMassBound lam H2.toFiniteUnion
  have hb (ep : StripPole H2 (T : WithTop ℝ)) :
      stripGreen hH hLE hlam hLam A H2 T ep univ ≤ C := by
    let i : Fin H2.toFiniteUnion.count := ⟨0, by change 0 < 1; omega⟩
    have h := finiteUnionGreen_mass_le hH hLE hlam hLam A H2.toFiniteUnion T
      (componentPoleInclusion H2.toFiniteUnion i T ep)
    have hc := congrArg (fun ρ : Measure Point => ρ univ)
      (finiteUnionGreen_component hH hLE hlam hLam A H2.toFiniteUnion i T ep)
    exact hc ▸ h
  constructor
  change τ.bind (stripGreen hH hLE hlam hLam A H2 T) univ < ⊤
  rw [Measure.bind_apply MeasurableSet.univ]
  · apply (lintegral_mono hb).trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (finiteUnionGreenMassBound_ne_top lam H2.toFiniteUnion))
      (measure_lt_top τ univ)
  · exact (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply hH hLE hlam hLam A H2 T B hB)).aemeasurable

section
variable (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier)
include hsub

/-- Compact interior tests satisfy the exact Green decomposition with the true restart mixture. -/
theorem nestedIntervalGreen_probe_identity (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier}) :
    (∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H1 T e) +
      ∫ p, exitProbePhysical f p
        ∂nestedIntervalRestartGreen hH hLE hlam hLam A H1 H2 sMinus T e := by
  let E := stripEvolution hH hLE hlam hLam A H2
  let u := nestedSourcePotential H2 E T f
  let τ := nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e
  have hid := nestedSourcePotential_restart_identity hH hLE hlam hLam A H1 H2 hsub
    sMinus T e he f hfn hs
  have hmap : (∫ p, u p ∂(stripExit hH hLE hlam hLam A H1 T e).restrict
      (nestedIntervalInternalExit H1 H2 sMinus T)) = ∫ ep, u ep.1 ∂τ := by
    rw [← nestedIntervalRestartPoles_map hH hLE hlam hLam A H1 H2 sMinus T e]
    exact integral_map measurable_subtype_coe.aemeasurable
      (nestedSourcePotential_measurable H2 E T f).aestronglyMeasurable
  have hrep : (fun ep : StripPole H2 (T : WithTop ℝ) => u ep.1) =
      fun ep => ∫ p, exitProbePhysical f p ∂stripGreen hH hLE hlam hLam A H2 T ep := by
    funext ep
    exact nestedSourcePotential_eq_green A H2 E T f ep
  have hb := nested_integral_bind τ (stripGreen hH hLE hlam hLam A H2 T)
    (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply hH hLE hlam hLam A H2 T B hB))
    (exitProbePhysical f)
    (nestedProbe_integrable A f
      (nestedIntervalRestartGreen hH hLE hlam hLam A H1 H2 sMinus T e))
  rw [hmap, hrep, ← hb] at hid
  exact hid

/-- The actual larger Green measure is the smaller Green plus the actual internal restart Green. -/
theorem nestedIntervalGreen_identity (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time) :
    stripGreen hH hLE hlam hLam A H2 T (nestedPoleInclusion H1 H2 hsub T e) =
      stripGreen hH hLE hlam hLam A H1 T e +
        nestedIntervalRestartGreen hH hLE hlam hLam A H1 H2 sMinus T e := by
  let D := stripPast H2 T
  have hs (ep : StripPole H2 (T : WithTop ℝ)) :
      ∀ᵐ p ∂stripGreen hH hLE hlam hLam A H2 T ep, p ∈ D :=
    stripGreenOfKernel_ae_mem_stripPast H2 (stripEvolution hH hLE hlam hLam A H2).2 T ep
  have hsmall : ∀ᵐ p ∂stripGreen hH hLE hlam hLam A H1 T e, p ∈ D := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
      (stripEvolution hH hLE hlam hLam A H1).2 T e] with p hp
    exact ⟨hp.1, hsub hp.2⟩
  have hrestart : ∀ᵐ p ∂nestedIntervalRestartGreen hH hLE hlam hLam A H1 H2 sMinus T e,
      p ∈ D := by
    rw [ae_iff]
    unfold nestedIntervalRestartGreen
    refine (Measure.bind_apply (m := nestedIntervalRestartPoles hH hLE hlam hLam A
      H1 H2 sMinus T e) (isOpen_stripPast H2 T).measurableSet.compl
      (Measure.measurable_measure.mpr (fun B hB =>
        stripGreen_measurable_apply hH hLE hlam hLam A H2 T B hB)).aemeasurable).trans ?_
    apply lintegral_eq_zero_of_ae_eq_zero
    exact Filter.Eventually.of_forall (fun ep => ae_iff.mp (hs ep))
  apply nested_physical_measure_eq D (isOpen_stripPast H2 T)
    (hs (nestedPoleInclusion H1 H2 hsub T e))
  · rw [ae_iff, Measure.add_apply, ae_iff.mp hsmall, ae_iff.mp hrestart]
    exact zero_add 0
  · intro f hfs hfn
    rw [integral_add_measure (nestedProbe_integrable A f _)
      (nestedProbe_integrable A f _)]
    exact nestedIntervalGreen_probe_identity hH hLE hlam hLam A H1 H2 hsub
      sMinus T e he f hfn hfs

/-- The actual finite Green measure increases when the velocity interval is enlarged. -/
theorem stripGreen_domain_mono_finite (T : ℝ) (e : StripPole H1 (T : WithTop ℝ)) :
    stripGreen hH hLE hlam hLam A H1 T e ≤
      stripGreen hH hLE hlam hLam A H2 T (nestedPoleInclusion H1 H2 hsub T e) := by
  have h := nestedIntervalGreen_identity hH hLE hlam hLam A H1 H2 hsub
    (e.1.time - 1) T e (by linarith)
  apply Measure.le_iff.mpr
  intro B _
  have hh := congrArg (fun μ : Measure Point => μ B) h
  exact hh.symm ▸ le_add_right le_rfl

/-- Domain monotonicity survives the genuine increasing-limit construction of infinite Green. -/
theorem stripGreen_domain_mono_infinite (e : StripPole H1 ⊤) :
    stripGreen hH hLE hlam hLam A H1 ⊤ e ≤
      stripGreen hH hLE hlam hLam A H2 ⊤ (nestedPoleInclusion H1 H2 hsub ⊤ e) := by
  rw [stripGreen_infinite_eq_iSup hH hLE hlam hLam A H1 e]
  apply iSup_le
  intro T
  apply iSup_le
  intro ht
  have h := stripGreen_domain_mono_finite hH hLE hlam hLam A H1 H2 hsub T
    (stripPoleFinite H1 e T ht)
  have hfinite : nestedPoleInclusion H1 H2 hsub T (stripPoleFinite H1 e T ht) =
      stripPoleFinite H2 (nestedPoleInclusion H1 H2 hsub ⊤ e) T ht := by
    apply Subtype.ext
    rfl
  have hinc := stripGreen_finite_restrict_infinite hH hLE hlam hLam A H2
    (nestedPoleInclusion H1 H2 hsub ⊤ e) T ht
  have heq := congrArg (stripGreen hH hLE hlam hLam A H2 T) hfinite
  exact h.trans (heq ▸ hinc.symm ▸ Measure.restrict_le_self)

/-- Enlarge the velocity carrier and terminal horizon without changing the physical pole. -/
def stripEnlargePole
    (T1 T2 : WithTop ℝ) (hT : T1 ≤ T2) (e : StripPole H1 T1) : StripPole H2 T2 :=
  ⟨e.1, e.2.1.trans_le hT, hsub e.2.2⟩

/-- The actual Green measure increases jointly with its domain and terminal horizon. -/
theorem stripGreen_mono (T1 T2 : WithTop ℝ) (hT : T1 ≤ T2)
    (e : StripPole H1 T1) :
    stripGreen hH hLE hlam hLam A H1 T1 e ≤
      stripGreen hH hLE hlam hLam A H2 T2 (stripEnlargePole H1 H2 hsub T1 T2 hT e) := by
  let ei : StripPole H1 ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩
  have hd := stripGreen_domain_mono_infinite hH hLE hlam hLam A H1 H2 hsub ei
  cases T1 with
  | top =>
    have he := top_le_iff.mp hT
    subst T2
    exact hd
  | coe t1 =>
    have ht1 : e.1.time < t1 := WithTop.coe_lt_coe.mp e.2.1
    have h1 := stripGreen_finite_restrict_infinite hH hLE hlam hLam A H1 ei t1 ht1
    have hp1 : stripPoleFinite H1 ei t1 ht1 = e := Subtype.ext rfl
    have h1' := (congrArg (stripGreen hH hLE hlam hLam A H1 t1) hp1).symm.trans h1
    apply h1' ▸ le_trans (Measure.restrict_mono_measure hd _)
    cases T2 with
    | top => exact Measure.restrict_le_self
    | coe t2 =>
      have ht12 := WithTop.coe_le_coe.mp hT
      have ht2 := ht1.trans_le ht12
      have h2 := stripGreen_finite_restrict_infinite hH hLE hlam hLam A H2
        (nestedPoleInclusion H1 H2 hsub ⊤ ei) t2 ht2
      have hp2 : stripPoleFinite H2 (nestedPoleInclusion H1 H2 hsub ⊤ ei) t2 ht2 =
          stripEnlargePole H1 H2 hsub t1 t2 hT e := Subtype.ext rfl
      have h2' :=
        (congrArg (stripGreen hH hLE hlam hLam A H2 t2) hp2).symm.trans h2
      exact h2'.symm ▸ Measure.restrict_mono_set _ (fun p hp => hp.trans_le ht12)

end

section
variable (c : Clock)
include c

/-- The physical active interval on the existing interval carrier. -/
def Clock.activeInterval : Interval :=
  ⟨c.vbar - 3 * c.r / 4, c.vbar + 3 * c.r / 4, by linarith [c.positive]⟩

/-- Every active velocity advances the normalized position clock at a rate at least one half. -/
theorem Clock.active_ratio_lower {v : ℝ} (hv : v ∈ c.active) :
    (1 : ℝ) / 2 ≤ v / c.vbar := by
  rcases lt_or_gt_of_ne c.nonzero with hneg | hpos
  · apply (le_div_iff_of_neg hneg).mpr
    have hr := c.radius
    rw [abs_of_neg hneg] at hr
    have hv' := hv.2
    nlinarith
  · apply (le_div_iff₀ hpos).mpr
    have hr := c.radius
    rw [abs_of_pos hpos] at hr
    have hv' := hv.1
    nlinarith

/-- The source's physical forward cone implies a lower bound on elapsed position-clock time. -/
theorem clock_forward_cone_finite (T : ℝ)
    (e : StripPole c.activeInterval (T : WithTop ℝ)) :
    (∀ᵐ p ∂stripExit hH hLE hlam hLam A c.activeInterval T e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time) ∧
    ∀ᵐ p ∂stripGreen hH hLE hlam hLam A c.activeInterval T e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
  have hh := reconstruction_transport_cone_ae hH hlam hLam A c.activeInterval
    (stripEvolution hH hLE hlam hLam A c.activeInterval)
    (stripEvolution_spec hH hLE hlam hLam A c.activeInterval) T e
    1 (-2 / c.vbar) (2 * e.1.position 0 / c.vbar - e.1.time)
    (by dsimp only [reconstructionConeCoordinate]; ring) (fun v hv => by
      have hr := c.active_ratio_lower hv
      have he : v * (-2 / c.vbar) = -2 * (v / c.vbar) := by ring
      rw [he]
      linarith)
  have hb (p : Point)
      (hp : reconstructionConeCoordinate 1 (-2 / c.vbar)
        (2 * e.1.position 0 / c.vbar - e.1.time) p ≤ 0) :
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
    have he : 2 * c.r ^ 2 * (c.map e.1 p).time =
        2 * (p.position 0 - e.1.position 0) / c.vbar := by
      dsimp [Clock.map]
      field_simp [c.nonzero, ne_of_gt c.positive]
    rw [he]
    have hp' : p.time - e.1.time -
        2 * (p.position 0 - e.1.position 0) / c.vbar ≤ 0 := by
      convert hp using 1
      · dsimp only [reconstructionConeCoordinate]
        ring
    linarith
  exact ⟨hh.1.mono hb, hh.2.mono hb⟩

/-- The literal clock maps the closed physical active interval to the normalized closed interval. -/
theorem Clock.closed_active_image (e p : Point)
    (hp : p.velocity 0 ∈ Icc c.activeInterval.lo c.activeInterval.hi) :
    (sectionTwoPoint (c.map e p)).position ∈ closure (intervalDomain clockNormalizedInterval) := by
  apply (nested_intervalDomain_closure_iff clockNormalizedInterval _).mpr
  change -3 / 4 ≤ (p.velocity 0 - c.vbar) / c.r ∧
    (p.velocity 0 - c.vbar) / c.r ≤ 3 / 4
  constructor
  · apply (le_div_iff₀ c.positive).mpr
    have hh : c.vbar - 3 * c.r / 4 ≤ p.velocity 0 := hp.1
    linarith
  · apply (div_le_iff₀ c.positive).mpr
    have hh : p.velocity 0 ≤ c.vbar + 3 * c.r / 4 := hp.2
    linarith

/-- Actual normalized Duhamel boundary continuity transfers to the entire physical closed strip. -/
theorem clockSourcePotential_pullback_continuous (e : Point) (R T : ℝ) (hRT : R < T)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    ContinuousOn
      ((clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e)
      {p | p.velocity 0 ∈ Icc c.activeInterval.lo c.activeInterval.hi} := by
  have hc := (clockSourcePotential_boundary hH hLE hlam hLam A c e R T hRT
    f hfn hs hz).1
  apply hc.comp ((continuous_sectionTwoPoint 1).comp (c.homeomorph e).continuous).continuousOn
  intro p hp
  exact c.closed_active_image e p hp

/-- Each physical lateral face maps to its matching actual normalized Dirichlet face. -/
theorem clockSourcePotential_pullback_zero_faces (e : Point) (R T : ℝ) (hRT : R < T)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0)
    (p : Point) (hp : p.velocity 0 = c.activeInterval.lo ∨
      p.velocity 0 = c.activeInterval.hi) :
    clockSourcePotential hH hLE hlam hLam A c e T f (sectionTwoPoint (c.map e p)) = 0 := by
  apply (clockSourcePotential_boundary hH hLE hlam hLam A c e R T hRT f hfn hs hz).2
  change (p.velocity 0 - c.vbar) / c.r = -3 / 4 ∨
    (p.velocity 0 - c.vbar) / c.r = 3 / 4
  rcases hp with hp | hp
  · left
    rw [hp]
    dsimp [Clock.activeInterval]
    field_simp [ne_of_gt c.positive]
    ring
  · right
    rw [hp]
    dsimp [Clock.activeInterval]
    field_simp [ne_of_gt c.positive]
    ring

/-- The genuine clock potential and its literal physical source are bounded on the active strip. -/
theorem clockSourcePotential_pullback_bounded (e : Point) (R T : ℝ) (hRT : R < T)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    ∃ M : ℝ, ∀ p, p.velocity 0 ∈ c.active →
      |((clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘
        c.map e) p| ≤ M ∧
      |forwardScalarOperator A.a
        ((clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘
          c.map e) p| ≤ M := by
  obtain ⟨C, -, hb⟩ :=
    (clockSourcePotential_regular hH hLE hlam hLam A c e R T hRT f hfn hs hz).1
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  let D := |c.vbar| * c.r ^ 2
  have hD := mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive)
  refine ⟨max C ((3 * |c.vbar| / 2 / D) * max M 0), ?_⟩
  intro p hp
  refine ⟨(hb _).trans (le_max_left _ _), ?_⟩
  rw [clockSourcePotential_physical_equation hH hLE hlam hLam A c e R T hRT
    f hfn hs hz p hp, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (abs_nonneg _) hD.le)]
  apply le_trans _ (le_max_right _ _)
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (c.active_abs_bounds hp).2 hD.le
  · exact (hM _).1.trans (le_max_left _ _)
  · exact abs_nonneg _
  · exact div_nonneg (by positivity) hD.le

end

/-- Restrict literal physical C112 regularity to a smaller set. -/
theorem clock_C112_mono {u : Point → ℝ} {D E : Set Point}
    (hu : IsKineticC112On u D) (hi : E ⊆ D) : IsKineticC112On u E :=
  ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
    fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
    hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
    hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩

/-- The literal interval exit boundary is Borel in physical coordinates. -/
theorem measurableSet_nestedIntervalExit (H : Interval) (sMinus T : ℝ) :
    MeasurableSet (reconstructionExit H sMinus T) := by
  have hv : Measurable (fun p : Point => p.velocity 0) :=
    ((continuous_apply 0).comp continuous_velocity).measurable
  exact ((measurableSet_eq_fun continuous_time.measurable measurable_const).inter
    (measurableSet_Icc.preimage hv)).union
    ((measurableSet_lt measurable_const continuous_time.measurable).inter
      ((measurableSet_lt continuous_time.measurable measurable_const).inter
        ((measurableSet_eq_fun hv measurable_const).union
          (measurableSet_eq_fun hv measurable_const))))

section
variable (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ)
include hsub

/-- On a smaller interval exit, being outside the larger exit is exactly being internal. -/
theorem nestedIntervalExit_compl_iff_internal (p : Point)
    (hp : p ∈ reconstructionExit H1 sMinus T) :
    p ∉ reconstructionExit H2 sMinus T ↔ p ∈ nestedIntervalInternalExit H1 H2 sMinus T := by
  have hc := nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T (Or.inr hp)
  constructor
  · intro hn
    rcases hp with hp | hp
    · exact False.elim (hn (Or.inl ⟨hp.1, hc.2⟩))
    · refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
      change H2.lo < p.velocity 0 ∧ p.velocity 0 < H2.hi
      have hl : p.velocity 0 ≠ H2.lo := fun hl => hn (Or.inr ⟨hp.1, hp.2.1, Or.inl hl⟩)
      have hh : p.velocity 0 ≠ H2.hi := fun hh => hn (Or.inr ⟨hp.1, hp.2.1, Or.inr hh⟩)
      exact ⟨lt_of_le_of_ne hc.2.1 hl.symm, lt_of_le_of_ne hc.2.2 hh⟩
  · intro hs hn
    rcases hn with hn | hn
    · exact (ne_of_lt hs.2.1) hn.1
    · rcases hn.2.2 with hv | hv
      · exact (ne_of_gt hs.2.2.2.1) hv
      · exact (ne_of_lt hs.2.2.2.2) hv

/-- With strict open-strip pole support the actual smaller exit splits into outer and internal
  exits. -/
theorem nestedIntervalExit_boundary_split
    (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time) :
    stripExit hH hLE hlam hLam A H1 T e =
      (stripExit hH hLE hlam hLam A H1 T e).restrict (reconstructionExit H2 sMinus T) +
      (stripExit hH hLE hlam hLam A H1 T e).restrict
        (nestedIntervalInternalExit H1 H2 sMinus T) := by
  let μ := stripExit hH hLE hlam hLam A H1 T e
  have hm : ∀ᵐ p ∂μ, p ∈ reconstructionExit H1 sMinus T := by
    rw [ae_iff]
    exact (strip_exit_probability hH hLE hlam hLam A H1 sMinus T e he.le).2.1
  have heq : (reconstructionExit H2 sMinus T)ᶜ =ᵐ[μ]
      nestedIntervalInternalExit H1 H2 sMinus T := by
    filter_upwards [hm] with p hp
    exact propext (nestedIntervalExit_compl_iff_internal H1 H2 hsub sMinus T p hp)
  have hs := μ.restrict_add_restrict_compl (measurableSet_nestedIntervalExit H2 sMinus T)
  rw [Measure.restrict_congr_set heq] at hs
  exact hs.symm

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
