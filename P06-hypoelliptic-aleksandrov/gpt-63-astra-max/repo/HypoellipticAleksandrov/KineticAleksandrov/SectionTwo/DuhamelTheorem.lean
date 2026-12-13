module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ClassicalTerminalLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriers
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.PotentialWhole
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelBounded

/-! # Integration against the full kinetic adjoint for smooth interior functions -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open Evolution

variable {d : ℕ}

/-- Full kinetic integration by parts, with all jets discharged by interior smoothness. -/
theorem integral_transportedAdjoint_contDiffOn {U} (hU : IsOpen U)
    {B} (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    {b} (hb : IsSmoothDrift b)
    {u} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (ψ : EvolutionVec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * transportedAdjoint B b ψ x) =
      ∫ x in U, transportedOperator B b u x * ψ x := by
  let D v (f : EvolutionVec d → ℝ) x :=
    fderiv ℝ f x v
  have hd :=
    HypoellipticAleksandrov.KineticAleksandrov.Evolution.smooth_direction hU hu
  have hdd :=
    fun v ↦ HypoellipticAleksandrov.KineticAleksandrov.Evolution.smooth_direction hU (hd v)
  have hline : ∀ v x, x ∈ U → HasLineDerivAt ℝ u (D v u x) x v := by
    intro v x hx
    exact ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      ).hasFDerivAt.hasLineDerivAt v
  have hline2 : ∀ v w x, x ∈ U →
      HasLineDerivAt ℝ (D v u) (D w (D v u) x) x w := by
    intro v w x hx
    exact (((hd v).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      ).hasFDerivAt.hasLineDerivAt w
  have key := integral_regularizedAdjoint_of_jets B b 0 hB hb u (D basisT u)
    (fun i => D (basisV i) u) (fun i => D (basisZ i) u)
    (fun i j => D (basisV j) (D (basisV i) u))
    (fun i => D (basisZ i) (D (basisZ i) u))
    hu.continuousOn (hd basisT).continuousOn
    (fun i => (hd (basisV i)).continuousOn) (fun i => (hd (basisZ i)).continuousOn)
    (fun i j => (hdd (basisV i) (basisV j)).continuousOn)
    (fun i => (hdd (basisZ i) (basisZ i)).continuousOn)
    (hline basisT) (fun i => hline (basisV i)) (fun i => hline (basisZ i))
    (fun i j => hline2 (basisV i) (basisV j))
    (fun i => hline2 (basisZ i) (basisZ i)) ψ hψ hc hs
  simp only [regularizedAdjoint, zero_mul, add_zero] at key
  refine key.trans (setIntegral_congr_fun hU.measurableSet fun x _ => ?_)
  congr 1
  congr 1
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact congrFun (congrFun (hBs (timeCoord d x) (diffusedCoord d x)
    (transportedCoord d x)) i) j

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Terminal-layer weak identities for full kinetic source slices -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open Evolution Occupation
open scoped Topology
variable {d : ℕ}

/-- Passing the kinetic cutoff identity to the limit retains the terminal source term. -/
theorem kinetic_slice_weak_identity
    {B : FullKineticCoefficient d} (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B) {b : PDE.Vec d → PDE.Vec d} (hb : IsSmoothDrift b) {D : Set (EvolutionVec d)} (hD : IsOpen D) {V u : EvolutionVec d → ℝ} (hV : ContDiffOn ℝ (⊤ : ℕ∞) V D) (hVeq : ∀ p ∈ D, transportedOperator B b V p = 0) (huV : ∀ p ∈ D, u p = V p) (hum : Measurable u)
    C (hC0 : 0 ≤ C) (hub : ∀ p, |u p| ≤ C)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    r (hψD : ∀ x ∈ tsupport ψ, timeCoord d x < r → x ∈ D)
    (m₀ : EvolutionAmbientState d → ℝ)
    (hlim : ∀ w, Tendsto (fun t => u (packQ d (t, w)) * ψ (packQ d (t, w)))
      (𝓝[<] r) (𝓝 (m₀ w))) :
    (∫ q : ℝ × EvolutionAmbientState d,
      {q : ℝ × EvolutionAmbientState d | q.1 < r}.indicator
        (fun q => u (packQ d q) * transportedAdjoint B b ψ (packQ d q)) q) +
      ∫ w, m₀ w = 0 := by
  refine layer_slice_identity volume r
    (fun q => u (packQ d q)) (fun q => ψ (packQ d q))
    (fun q => transportedAdjoint B b ψ (packQ d q))
    (hum.comp continuous_packQ.measurable) C hC0 (fun q => hub _)
    (hψ.continuous.comp continuous_packQ) (hasCompactSupport_comp_packQ hc)
    (((contDiff_transportedAdjoint hB hb hψ).continuous).comp continuous_packQ) (hasCompactSupport_comp_packQ
      (hasCompactSupport_transportedAdjoint hc)) ?_ m₀ hlim
  intro h hh
  have h1 :
    (∫ x, u x * (layerStep ((r - timeCoord d x) / h) * transportedAdjoint B b ψ x)) +
    ∫ x, u x * (h⁻¹ * layerKernel ((r - timeCoord d x) / h) * ψ x) = 0 := by
    set Ladj := transportedAdjoint B b with hLadj
    have hU := hD
    have hχ := contDiff_sliceCutoff r h
    let φ := fun x => sliceCutoff r h (Evolution.timeCoord d x) * ψ x
    have hφsub : tsupport φ ⊆ D := by
      intro x hx
      have h2 : tsupport φ ⊆ {x | Evolution.timeCoord d x ≤ r - h} := by
        apply closure_minimal
        · intro y hy
          exact (lt_of_sliceCutoff_ne_zero hh (left_ne_zero_of_mul hy)).le
        · exact isClosed_le (Evolution.timeCoord d).continuous continuous_const
      exact hψD x (tsupport_mul_subset_right hx) (by grind)
    have key := integral_transportedAdjoint_contDiffOn hD hB hBs hb hV φ
      ((hχ.comp (Evolution.timeCoord d).contDiff).mul hψ) hc.mul_left hφsub
    have hR : (∫ x in D, transportedOperator B b V x * φ x) = 0 := by
      rw [setIntegral_congr_fun hU.measurableSet (g := fun _ => 0)]
      · simp
      · intro x hx
        simp [hVeq _ hx, zero_mul]
    rw [hR] at key
    have hL : (∫ x in D, V x * Ladj φ x) = ∫ x, u x * Ladj φ x := by
      rw [setIntegral_congr_fun hU.measurableSet (g := fun x => u x * Ladj φ x)]
      · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have : x ∉ tsupport φ := fun h' => hx (hφsub h')
        rw [hLadj, transportedAdjoint_eq_zero_of_notMem_tsupport φ this, mul_zero]
      · intro x hx
        simp only [huV _ hx]
    rw [hL] at key
    have hexp : ∀ x, Ladj φ x = sliceCutoff r h (Evolution.timeCoord d x) * Ladj ψ x +
        h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x := by
      intro x
      simp only [hLadj, φ]
      rw [transportedAdjoint_cutoff_mul hB hχ hψ x, deriv_sliceCutoff]
      ring
    simp_rw [hexp, mul_add] at key
    have hmeasu := hum
    have hbd : ∀ᵐ x ∂volume, ‖u x‖ ≤ C :=
      Eventually.of_forall hub
    have i2 := by
      have : Integrable (fun x =>
          h⁻¹ * layerKernel ((r - Evolution.timeCoord d x) / h) * ψ x) :=
        ((continuous_const.mul (continuous_layerKernel.comp
          ((continuous_const.sub (Evolution.timeCoord d).continuous).div_const h))).mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
      exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
    refine (integral_add ?_ i2).symm.trans key
    have : Integrable (fun x => sliceCutoff r h (Evolution.timeCoord d x) * Ladj ψ x) :=
      ((hχ.continuous.comp (Evolution.timeCoord d).continuous).mul
        (contDiff_transportedAdjoint hB hb hψ).continuous
        ).integrable_of_hasCompactSupport (hasCompactSupport_transportedAdjoint hc).mul_left
    exact this.bdd_mul hmeasu.aestronglyMeasurable hbd
  rw [integral_evolution_eq_prod, integral_evolution_eq_prod] at h1
  simp only [timeCoord_packQ] at h1
  rw [← h1]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set

/-! # Identification of Duhamel source slices with the supplied evolution operators -/

/-- A bounded Borel spacetime source restricted to one absolute-time state slice. -/
def duhamelSlice {d : ℕ} (g : BoundedBorel (KineticPoint d)) (r : ℝ) :
    BoundedBorel (EvolutionAmbientState d) := by
  refine ⟨fun w => g ⟨r, w.1, w.2⟩, ?_, ?_⟩
  · convert g.measurable.comp ((KineticPoint.measurable_equivProd_symm d).comp
      (measurable_const.prodMk measurable_id)) using 1
    rfl
  · obtain ⟨C, hC, hg⟩ := g.exists_bound
    exact ⟨C, hC, fun w => hg ⟨r, w.1, w.2⟩⟩

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Classical kinetic source slices for the Duhamel formula -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- A continuous compactly supported kinetic source as bounded Borel data. -/
def duhamelSourceBorel (g : KineticPoint d → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) : BoundedBorel (KineticPoint d) :=
  ⟨g, hg.measurable, by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
    refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
    simpa only [Real.norm_eq_abs] using (hC p).trans (le_max_left _ _)⟩

/-- The supplied terminal evolution identifies every source slice with a classical solution. -/
theorem exists_duhamelSlice_solution hΩ
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    g hg hc
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) T
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) r :
    ∃ V,
      IsClassicalTerminalSolution Ω γ B b r
        (duhamelSlice (duhamelSourceBorel g hg hc) r) V ∧
      ∀ s hsr p,
        V ⟨s, p.1.1, p.1.2⟩ =
          duhamelSourceIntegral K g (evolutionQueryOfState Ω γ s r hsr p) := by
  have isSmoothCompactTerminalDatum_duhamelSlice :
    IsSmoothCompactTerminalDatum Ω γ r (duhamelSlice (duhamelSourceBorel g hg hc) r) := by
    let f : EvolutionAmbientState d → ℝ := fun w => g ⟨r, w.1, w.2⟩
    let P : KineticPoint d → EvolutionAmbientState d := fun p => (p.position, p.velocity)
    have hP : Continuous P := continuous_position.prodMk continuous_velocity
    have hsub : tsupport f ⊆ P '' (tsupport g ∩ KineticPoint.time ⁻¹' {r}) := by
      apply closure_minimal
      · intro w hw
        exact ⟨⟨r, w.1, w.2⟩, ⟨subset_closure hw, rfl⟩, rfl⟩
      · exact ((hc.inter_right (isClosed_eq continuous_time continuous_const)).image hP).isClosed
    refine ⟨hs.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
    · exact ((hc.inter_right (isClosed_eq continuous_time continuous_const)).image hP
        ).of_isClosed_subset (isClosed_tsupport f) hsub
    · intro w hw
      obtain ⟨p, ⟨hp, hpr⟩, rfl⟩ := hsub hw
      refine ⟨?_, mem_univ _⟩
      change p.time = r at hpr
      simpa [hpr] using (hU hp).2
  obtain ⟨V, hV, hVS, -⟩ := hreal.1 r _
    isSmoothCompactTerminalDatum_duhamelSlice
  refine ⟨V, hV, fun s hsr p => ?_⟩
  rw [hVS s hsr p]
  exact (show duhamelSourceIntegral K (duhamelSourceBorel g hg hc) (evolutionQueryOfState Ω γ s r hsr p) = S s r hsr (terminalStateDatum (duhamelSlice (duhamelSourceBorel g hg hc) r)) p from by
      rw [hreal.2.1]
      unfold duhamelSourceIntegral
      rw [← K.map_fiberKernel_eq_master hΩ s r hsr p]
      exact integral_map measurable_subtype_coe.aemeasurable
        (duhamelSlice (duhamelSourceBorel g hg hc) r).measurable.aestronglyMeasurable).symm

/-- On the closed source cylinder the zero-extended integrand is the classical slice solution. -/
theorem duhamelIntegrand_eq_slice_solution (hΩa : IsAdmissibleEvolutionDomain Ω)
    K g r
    (V : KineticPoint d → ℝ)
    (hlat : ∀ p ∈ evolutionLateralFrontier Ω γ r, V p = 0)
    (hV : ∀ s hsr p,
      V ⟨s, p.1.1, p.1.2⟩ =
        duhamelSourceIntegral K g (evolutionQueryOfState Ω γ s r hsr p))
    p (hp : p ∈ evolutionPastClosedCylinder Ω γ r) :
    duhamelIntegrand K g p r = V p := by
  classical
  by_cases hm : p.position ∈ movingDomain Ω γ p.time
  · rw [duhamelIntegrand, dite_eq_left ⟨hp.1, hm⟩]
    exact (hV p.time hp.1 ⟨(p.position, p.velocity), hm, mem_univ _⟩).symm
  · rw [duhamelIntegrand, dite_eq_right (hm ·.2)]
    refine (hlat p ⟨hp.1, ?_⟩).symm
    rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩa p.time).frontier_eq]
    exact ⟨hp.2, hm⟩

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Continuous zero traces for the kinetic Duhamel potential -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
  (B : FullKineticCoefficient d) (b : PDE.Vec d → PDE.Vec d) (S : TerminalOperatorFamily Ω γ)
  (K : MovingFiberKernel Ω γ) (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
  (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g) (hgc : HasCompactSupport g)
  (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d => g ⟨q.1, q.2.1, q.2.2⟩))
  (T : ℝ) (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
include hΩa hγ hreal hgn hg hgc hgs hgU

/-- Dominated convergence gives continuity of the kinetic potential up to the past boundary. -/
theorem continuousWithinAt_duhamelPotential
    p₀ (hp₀ : p₀ ∈ evolutionPastClosedCylinder Ω γ T) :
    ContinuousWithinAt (duhamelPotential K T g)
      (evolutionPastClosedCylinder Ω γ T) p₀ := by
  obtain ⟨a, btime, -, hab⟩ := exists_time_window_of_hasCompactSupport g hgc
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hgb := fun p => (le_abs_self _).trans (hC p)
  have hC0 := (hgn ⟨0, 0, 0⟩).trans (hgb _)
  let F := fun p ↦ (Ioc p.time T).indicator (duhamelIntegrand K g p)
  have hW : duhamelPotential K T g = fun p => ∫ r, F p r :=
    funext fun p => (integral_indicator measurableSet_Ioc).symm
  have hF0 : ∀ p r, r ∉ Icc a btime → F p r = 0 := by
    intro p r hr
    by_cases h : r ∈ Ioc p.time T
    · exact (indicator_of_mem h _).trans
        (duhamelIntegrand_eq_zero_of_time_not_mem K g a btime hab p r hr)
    · exact indicator_of_notMem h _
  have hbd : ∀ p r, ‖F p r‖ ≤ (Icc a btime).indicator (fun _ => C) r := by
    intro p r
    by_cases hr : r ∈ Icc a btime
    · rw [indicator_of_mem hr, Real.norm_eq_abs]
      by_cases h : r ∈ Ioc p.time T
      · change |(Ioc p.time T).indicator (duhamelIntegrand K g p) r| ≤ C
        rw [indicator_of_mem h,
          abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
        exact duhamelIntegrand_le K g hgn C hC0 hgb p r
      · change |(Ioc p.time T).indicator (duhamelIntegrand K g p) r| ≤ C
        rw [indicator_of_notMem h, abs_zero]
        exact hC0
    · rw [indicator_of_notMem hr, hF0 p r hr, norm_zero]
  rw [hW]
  refine continuousWithinAt_of_dominated
    (Eventually.of_forall fun p => ((fun p =>
      ((measurable_duhamelIntegrand K hΩ hγ g hg.measurable).comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioc) p).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall (hbd p))
      ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)] with r hr
  rcases lt_trichotomy r p₀.time with h | h | h
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_
      (indicator_of_notMem (absurd ·.1 (not_lt.2 h.le)) _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_time).mem_nhds h)] with p hp
    exact indicator_of_notMem (absurd ·.1 (not_lt.2 hp.le)) _
  · exact absurd h hr
  · by_cases hrT : r ≤ T
    · have hnh : evolutionPastClosedCylinder Ω γ r ∈ 𝓝[evolutionPastClosedCylinder Ω γ T] p₀ :=
        mem_nhdsWithin.2 ⟨{p | p.time < r}, isOpen_lt continuous_time continuous_const, h,
          fun p hp => ⟨hp.1.le, hp.2.2⟩⟩
      have hc2 := ((show ContinuousOn (duhamelIntegrand K g · r) (evolutionPastClosedCylinder Ω γ r) from by
          obtain ⟨V, hV, hVe⟩ := exists_duhamelSlice_solution hΩ B b S K hreal g hg hgc hgs T hgU r
          exact hV.2.1.congr (duhamelIntegrand_eq_slice_solution hΩa K g r V hV.2.2.2.2.2 hVe)) p₀ ⟨h.le, hp₀.2⟩).mono_of_mem_nhdsWithin hnh
      refine hc2.congr_of_eventuallyEq ?_
        (indicator_of_mem (show r ∈ Ioc p₀.time T from ⟨h, hrT⟩) _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_time continuous_const).mem_nhds h)] with p hp
      exact indicator_of_mem (show r ∈ Ioc p.time T from ⟨hp, hrT⟩) _
    · have hz : ∀ p, F p r = 0 := fun p =>
        indicator_of_notMem (hrT ·.2) _
      simp [hz]
      exact continuousWithinAt_const

/-- The kinetic Duhamel potential is continuous on the entire closed past cylinder. -/
theorem continuousOn_duhamelPotential :
    ContinuousOn (duhamelPotential K T g) (evolutionPastClosedCylinder Ω γ T) :=
  fun p hp => continuousWithinAt_duhamelPotential hΩa hΩ hγ B b S K hreal
    g hgn hg hgc hgs T hgU p hp

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Terminal source limits for full kinetic Duhamel slices -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open Evolution Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The kinetic past cylinder is open for an open base domain and continuous motion. -/
theorem isOpen_duhamelCylinder (hΩ : IsOpen Ω) (hγ : Continuous γ) T :
    IsOpen (evolutionPastOpenCylinder Ω γ T) := by
  have hc :=
    continuous_position.sub (hγ.comp continuous_time)
  convert (isOpen_lt continuous_time (continuous_const)).inter (hΩ.preimage hc) using 1
  ext p
  change _ ∧ _ ∈ PDE.translateSet (γ p.time) Ω ↔ _
  rw [PDE.mem_translateSet_iff_sub_mem]
  rfl

section
variable (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
  (B : FullKineticCoefficient d) (b : PDE.Vec d → PDE.Vec d) (S : TerminalOperatorFamily Ω γ)
  (K : MovingFiberKernel Ω γ) (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
  (g : KineticPoint d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
  (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d => g ⟨q.1, q.2.1, q.2.2⟩))
  (T : ℝ) (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
include hΩa hγ hreal hg hc hs hU

/-- The source integrand tends to its terminal datum at every interior terminal state. -/
theorem duhamelSlice_leftLimit
    r (w : EvolutionAmbientState d)
    (hw : (KineticPoint.mk r w.1 w.2) ∈ evolutionPastOpenCylinder Ω γ T) :
    Tendsto (fun t => duhamelIntegrand K g ⟨t, w.1, w.2⟩ r)
      (𝓝[<] r) (𝓝 (g ⟨r, w.1, w.2⟩)) := by
  obtain ⟨V, hV, hVe⟩ := exists_duhamelSlice_solution hΩ B b S K hreal g hg hc hs T hU r
  have hmapc : Continuous (KineticPoint.mk · w.1 w.2) :=
    KineticPoint.continuous_mk continuous_id continuous_const continuous_const
  have hcl : KineticPoint.mk r w.1 w.2 ∈ evolutionPastClosedCylinder Ω γ r :=
    ⟨le_rfl, subset_closure hw.2⟩
  have hev : ∀ᶠ t in 𝓝[<] r,
      KineticPoint.mk t w.1 w.2 ∈ evolutionPastClosedCylinder Ω γ r := by
    filter_upwards [(hmapc.continuousAt.eventually ((isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).mem_nhds hw)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht2
    exact ⟨le_of_lt ht2, subset_closure ht.2⟩
  have h1 := (hV.2.1 _ hcl).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨(hmapc.tendsto r).mono_left nhdsWithin_le_nhds, hev⟩)
  have ht := hV.2.2.2.2.1 ⟨r, w.1, w.2⟩ ⟨rfl, hcl.2⟩
  rw [ht] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with t ht
  exact (duhamelIntegrand_eq_slice_solution hΩa K g r V hV.2.2.2.2.2 hVe _ ht).symm

/-- The slice times a compact test has the precise terminal limit, also outside the test support. -/
theorem duhamelSlice_terminalLimit C
    (hub : ∀ p r, |duhamelIntegrand K g p r| ≤ C)
    {ψ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T)
    r (w : EvolutionAmbientState d) :
    Tendsto (fun t => duhamelIntegrand K g ⟨t, w.1, w.2⟩ r * ψ (packQ d (t, w)))
      (𝓝[<] r) (𝓝 (g ⟨r, w.1, w.2⟩ * ψ (packQ d (r, w)))) := by
  have hψt : Tendsto (fun t => ψ (packQ d (t, w))) (𝓝[<] r)
      (𝓝 (ψ (packQ d (r, w)))) :=
    ((hψ.comp (continuous_packQ.comp (continuous_id.prodMk continuous_const))).tendsto r
      ).mono_left nhdsWithin_le_nhds
  by_cases h0 : ψ (packQ d (r, w)) = 0
  · rw [h0, mul_zero]
    refine squeeze_zero_norm (fun t => ?_) (by
      simpa [h0] using hψt.abs.const_mul C)
    rw [Real.norm_eq_abs, abs_mul]
    bound
  · refine (duhamelSlice_leftLimit hΩa hΩ hγ B b S K hreal g hg hc hs T hU r w ?_).mul hψt
    simpa [mem_preimage, evolutionHomeomorph_apply, packQ, timeCoord_packPoint,
      diffusedCoord_packPoint, transportedCoord_packPoint] using hψs (subset_closure h0)

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Distributional equation for the kinetic Duhamel potential -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open Evolution Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- Packing the product coordinates agrees with the existing kinetic coordinate homeomorphism. -/
@[simp] theorem duhamel_homeomorph_packQ (q : ℝ × EvolutionAmbientState d) :
    evolutionHomeomorph d (packQ d q) = ⟨q.1, q.2.1, q.2.2⟩ := by
  simp only [evolutionHomeomorph_apply, packQ, timeCoord_packPoint,
    diffusedCoord_packPoint, transportedCoord_packPoint]

/-- Compact interior source support allows integration over every later source time. -/
theorem duhamelPotential_eq_integral_Ioi (K : MovingFiberKernel Ω γ)
    g T
    (hU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) p :
    duhamelPotential K T g p = ∫ r in Ioi p.time, duhamelIntegrand K g p r := by
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self (fun r hr => ?_)
  unfold duhamelIntegrand
  split
  · unfold duhamelSourceIntegral
    have hz : ∀ w : EvolutionAmbientState d, g ⟨r, w.1, w.2⟩ = 0 := by
      intro w
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact absurd (hU h).1 (not_lt.2 (not_lt.1 fun h => hr.2 ⟨hr.1, h.le⟩))
    simp [hz]
  · rfl

/-- The kinetic source potential satisfies the exact full adjoint distributional identity. -/
theorem duhamel_weak_identity (hΩa : IsAdmissibleEvolutionDomain Ω)
    hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) g (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) T
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    {ψ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :
    (∫ x, duhamelPotential K T g (evolutionHomeomorph d x) * transportedAdjoint B b ψ x) =
      -∫ x, g (evolutionHomeomorph d x) * ψ x := by
  obtain ⟨a, b₀, -, hab⟩ := exists_time_window_of_hasCompactSupport g hgc
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hgb := fun p => (le_abs_self _).trans (hC p)
  have hC0 := (hgn ⟨0, 0, 0⟩).trans (hgb _)
  have hmeas := measurable_duhamelIntegrand K hΩ hγ g hg.measurable
  have hub : ∀ p r, |duhamelIntegrand K g p r| ≤ C := fun p r => by
    rw [abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
    exact duhamelIntegrand_le K g hgn C hC0 hgb p r
  let Λ := fun q =>
    transportedAdjoint B b ψ (packQ d q)
  let Ψ := fun q => ψ (packQ d q)
  have hΛc :=
    (contDiff_transportedAdjoint hB hb hψ).continuous.comp continuous_packQ
  have hΨc := hψ.continuous.comp continuous_packQ
  have per : ∀ r : ℝ, (∫ q : ℝ × (PDE.Vec d × PDE.Vec d),
      {q : ℝ × (PDE.Vec d × PDE.Vec d) | q.1 < r}.indicator
        (fun q => duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r * Λ q) q) +
      ∫ w : PDE.Vec d × PDE.Vec d, g ⟨r, w.1, w.2⟩ * Ψ (r, w) = 0 := by
    intro r
    obtain ⟨V, hV, hVe⟩ := exists_duhamelSlice_solution hΩ B b S K hreal
      g hg hgc hgs T hgU r
    let D := evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ r
    have hD := (isOpen_duhamelCylinder
      (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ r).preimage (evolutionHomeomorph d).continuous
    have hVsm :=
      hV.2.2.1.comp (evolutionProdCLE d).contDiff.contDiffOn (fun x hx => hx)
    have hVeq : ∀ x ∈ D, transportedOperator B b (V ∘ evolutionHomeomorph d) x = 0 := by
      intro x hx
      rw [transportedOperator_comp ((hVsm.contDiffAt (hD.mem_nhds hx)).of_le (by simp))]
      exact hV.2.2.2.1 _ hx
    have huV : ∀ x ∈ D, duhamelIntegrand K g (evolutionHomeomorph d x) r =
        (V ∘ evolutionHomeomorph d) x := fun x hx =>
      duhamelIntegrand_eq_slice_solution hΩa K g r V hV.2.2.2.2.2 hVe _
        ⟨hx.1.le, subset_closure hx.2⟩
    have key := kinetic_slice_weak_identity hB hBs hb hD hVsm hVeq huV
      (hmeas.comp ((evolutionHomeomorph d).continuous.measurable.prodMk measurable_const)) C hC0
      (fun x => hub _ r) hψ hc r (fun x hx hxr => ⟨hxr, (hψs hx).2⟩)
      (fun w => g ⟨r, w.1, w.2⟩ * ψ (packQ d (r, w)))
      (by simpa only [duhamel_homeomorph_packQ] using
        (duhamelSlice_terminalLimit hΩa hΩ hγ B b S K hreal g hg hgc hgs T hgU C hub
          hψ.continuous hψs r))
    simpa only [duhamel_homeomorph_packQ] using key
  -- Fubini in the source time `r` and the packed coordinates `q`.
  let F1 := fun z =>
    {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1}.indicator
      (fun z => duhamelIntegrand K g ⟨z.2.1, z.2.2.1, z.2.2.2⟩ z.1 * Λ z.2) z
  have hS : MeasurableSet {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1} :=
    measurableSet_lt measurable_snd.fst measurable_fst
  have hGm :=
    (hmeas.comp (((KineticPoint.measurable_equivProd_symm d).comp measurable_snd).prodMk
      measurable_fst)).mul (hΛc.measurable.comp measurable_snd)
  have hbnd : Integrable (fun z =>
      (Icc a b₀).indicator (fun _ => C) z.1 * ‖Λ z.2‖)
      (volume.prod volume) :=
    Integrable.mul_prod ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by simp))) (hΛc.integrable_of_hasCompactSupport
        (hasCompactSupport_comp_packQ (hasCompactSupport_transportedAdjoint hc))).norm
  have hF1int : Integrable F1
      (volume.prod volume) := by
    refine hbnd.mono' (hGm.indicator hS).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ (Icc a b₀).indicator (fun _ => C) z.1 * ‖Λ z.2‖ :=
      mul_nonneg (indicator_nonneg (fun _ _ => hC0) _) (norm_nonneg _)
    by_cases hz : z.2.1 < z.1
    · have hF : F1 z = duhamelIntegrand K g ⟨z.2.1, z.2.2.1, z.2.2.2⟩ z.1 * Λ z.2 :=
        indicator_of_mem (show z ∈ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1} from hz) _
      rw [hF, norm_mul, Real.norm_eq_abs]
      by_cases hr : z.1 ∈ Icc a b₀
      · rw [indicator_of_mem hr]
        bound
      · rw [duhamelIntegrand_eq_zero_of_time_not_mem K g a b₀ hab _ _ hr]
        simpa using hnn
    · have hF : F1 z = 0 :=
        indicator_of_notMem
          (show z ∉ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) | z.2.1 < z.1} from hz) _
      rw [hF, norm_zero]
      exact hnn
  let F2 := fun q => g ⟨q.1, q.2.1, q.2.2⟩ * Ψ q
  have hF2int : Integrable F2
      (volume.prod volume) :=
    ((hg.comp (KineticPoint.homeomorphProd d).symm.continuous).mul hΨc).integrable_of_hasCompactSupport (hasCompactSupport_comp_packQ hc).mul_left
  have hsum : (∫ r, ∫ q, F1 (r, q)) + ∫ r, ∫ w, F2 (r, w) = 0 := by
    rw [← integral_add hF1int.integral_prod_left hF2int.integral_prod_left]
    have : (fun r => (∫ q, F1 (r, q)) + ∫ w, F2 (r, w)) = fun _ => (0 : ℝ) := funext per
    rw [this, integral_zero]
  have hA : (∫ r, ∫ q, F1 (r, q)) =
      ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), Λ q *
        duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ := by
    rw [← integral_prod F1 hF1int, integral_prod_symm F1 hF1int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have hfun : (fun r => F1 (r, q)) = (Ioi q.1).indicator
        (Λ q * duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ ·) := by
      funext r
      by_cases hr : q.1 < r
      · rw [indicator_of_mem (show r ∈ Ioi q.1 from hr)]
        exact (indicator_of_mem (show (r, q) ∈ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) |
          z.2.1 < z.1} from hr) _).trans (mul_comm _ _)
      · rw [indicator_of_notMem (show r ∉ Ioi q.1 from hr)]
        exact indicator_of_notMem (show (r, q) ∉ {z : ℝ × (ℝ × (PDE.Vec d × PDE.Vec d)) |
          z.2.1 < z.1} from hr) _
    have hq : ∫ r, F1 (r, q) = Λ q * ∫ r in Ioi q.1,
        duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r := by
      change ∫ r, (fun r => F1 (r, q)) r = _
      rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul]
    show (∫ r, F1 (r, q)) = Λ q * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
    rw [hq, duhamelPotential_eq_integral_Ioi K g T hgU ⟨q.1, q.2.1, q.2.2⟩]
  have hM : (∫ r, ∫ w, F2 (r, w)) = ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), F2 q :=
    (integral_prod F2 hF2int).symm
  rw [hA, hM] at hsum
  have e1 : (∫ x, duhamelPotential K T g (evolutionHomeomorph d x) *
      transportedAdjoint B b ψ x) =
      ∫ q : ℝ × (PDE.Vec d × PDE.Vec d), Λ q *
        duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ := by
    rw [integral_evolution_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [duhamel_homeomorph_packQ, Λ]
    ring
  have e2 : (∫ x, g (evolutionHomeomorph d x) * ψ x) = ∫ q, F2 q := by
    rw [integral_evolution_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [duhamel_homeomorph_packQ, F2, Ψ]
  rw [e1, e2]
  linarith

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Hörmander regularity for the full kinetic Duhamel source potential -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open Evolution Occupation
open scoped Topology
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
  (B : FullKineticCoefficient d) (b : PDE.Vec d → PDE.Vec d) (S : TerminalOperatorFamily Ω γ)
  (K : MovingFiberKernel Ω γ) (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
  (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
  (hb : IsSmoothDrift b) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g)
  (hgc : HasCompactSupport g)
  (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d => g ⟨q.1, q.2.1, q.2.2⟩))
  (T : ℝ) (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
include hΩa hγ hreal hB hBs hb hgn hg hgc hgs hgU

/-- The full kinetic Duhamel potential solves the source equation in the existing weak carrier. -/
theorem duhamel_isKineticWeakTransportedSolution :
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) := by
  apply (isWeakTransportedSolution_comp_iff B b _ _ _).1
  refine ⟨(((continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal g hgn hg hgc hgs T hgU
    ).mono (fun p hp => ⟨hp.1.le, subset_closure hp.2⟩)).comp (evolutionHomeomorph d).continuous.continuousOn (fun x hx => hx)).locallyIntegrableOn
    ((isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).preimage (evolutionHomeomorph d).continuous).measurableSet, fun ψ hψ hc hs => ?_⟩
  have hfull := duhamel_weak_identity hΩa hΩ hγ B b S K hreal hB hBs hb
    g hgn hg hgc hgs T hgU hψ hc hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [Function.comp_apply, neg_mul, integral_neg]
    exact hfull
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]

/-- Hörmander gives pointwise interior smoothness of the continuous kinetic source potential. -/
theorem duhamelPotential_contDiffOn
    {lam Lam m} (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    ContDiffOn ℝ (⊤ : ℕ∞) (duhamelPotential K T g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) := by
  have hU := (isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T).preimage (evolutionHomeomorph d).continuous
  obtain ⟨f, hf, hae⟩ := exists_smooth_representative_transported_source hlam hB hell hb
    hm hcoerc hU ((isWeakTransportedSolution_comp_iff B b _ _ _).2
      (duhamel_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal hB hBs hb
        g hgn hg hgc hgs T hgU)) ((hgs.comp (evolutionProdCLE d).contDiff).neg).contDiffOn
  exact hf.congr (fun x hx => (Measure.eqOn_open_of_ae_eq hae hU
    (((continuousOn_duhamelPotential hΩa hΩ hγ B b S K hreal g hgn hg hgc hgs T hgU
      ).mono (fun p hp => ⟨hp.1.le, subset_closure hp.2⟩)).comp (evolutionHomeomorph d).continuous.continuousOn (fun x hx => hx)) hf.continuousOn) hx)

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Pointwise source equation for the kinetic Duhamel potential -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set Filter
open Evolution Occupation
open scoped Topology
variable {d : ℕ}

section
variable {U : Set (EvolutionVec d)} (hU : IsOpen U) {B : FullKineticCoefficient d}
  (hB : IsSmoothFullKineticCoefficient B)
include hU hB

/-- The full kinetic operator preserves smoothness on an open set with smooth coefficients. -/
theorem contDiffOn_duhamel_operator
    {b} (hb : IsSmoothDrift b)
    {u} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transportedOperator B b u) U := by
  refine ((HypoellipticAleksandrov.KineticAleksandrov.Evolution.smooth_direction hU hu basisT).add ?_).add ?_
  · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((fun i j => (hB i j).comp (evolutionProdCLE d).contDiff) i j).contDiffOn.mul
      (HypoellipticAleksandrov.KineticAleksandrov.Evolution.smooth_direction hU (HypoellipticAleksandrov.KineticAleksandrov.Evolution.smooth_direction hU hu (basisV j))
        (basisV i))
  · exact ContDiffOn.sum fun i _ => ((fun i => (contDiff_pi.mp hb i).comp (diffusedCoord d).contDiff) i).contDiffOn.mul
      (HypoellipticAleksandrov.KineticAleksandrov.Evolution.smooth_direction hU hu (basisZ i))

/-- A smooth kinetic weak solution satisfies its source equation at every interior point. -/
theorem duhamel_operator_eq_of_smooth_weak
    (hBs : IsSymmetricFullKineticCoefficient B)
    {b} (hb : IsSmoothDrift b)
    {u f} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hf : ContinuousOn f U) (hweak : IsWeakTransportedSolution B b U u f) :
    ∀ x ∈ U, transportedOperator B b u x = f x := by
  have hop := (contDiffOn_duhamel_operator hU hB hb hu).continuousOn
  have hcont := hop.sub hf
  have hae0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hcont.locallyIntegrableOn hU.measurableSet) (fun ψ hψ hc hs => by
      have hEq := (integral_transportedAdjoint_contDiffOn hU hB hBs hb hu ψ hψ hc hs).symm.trans (hweak.2 ψ hψ hc hs)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]] at hEq
      have hfun : (fun x => ψ x • (transportedOperator B b u x - f x)) =
          fun x => transportedOperator B b u x * ψ x - f x * ψ x := by
        funext x
        ring
      simp only [Pi.sub_apply]
      rw [hfun, integral_sub (integrable_evolution_mul_test hop hψ.continuous hc hs) (integrable_evolution_mul_test hf hψ.continuous hc hs), hEq, sub_self])
  intro x hx
  exact sub_eq_zero.mp ((Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae0) hU hcont continuousOn_const) hx)

end

variable {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The full kinetic Duhamel potential satisfies `Lop W = -g` pointwise in the past cylinder. -/
theorem duhamelPotential_source_equation
    (hΩa : IsAdmissibleEvolutionDomain Ω)
    hΩ (hγ : Continuous γ)
    B b
    S K
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) g (hgn : ∀ p, 0 ≤ g p)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) T
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T)
    {lam Lam m} (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    ∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      transportedForwardOperator B b (duhamelPotential K T g) p = -g p := by
  have hU := (isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ T
    ).preimage (evolutionHomeomorph d).continuous
  have hsm := duhamelPotential_contDiffOn hΩa hΩ hγ B b S K hreal hB hBs hb
    g hgn hg hgc hgs T hgU hlam hm hell hcoerc
  have hweak := (isWeakTransportedSolution_comp_iff B b _ _ _).2
    (duhamel_isKineticWeakTransportedSolution hΩa hΩ hγ B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU)
  have hf : ContinuousOn ((-g ·) ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) :=
    (hg.neg.comp (evolutionHomeomorph d).continuous).continuousOn
  intro p hp
  have hx : (evolutionHomeomorph d).symm p ∈
      evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T := by simpa using hp
  have key := (duhamel_operator_eq_of_smooth_weak hU hB hBs hb hsm hf hweak) _ hx
  rw [transportedOperator_comp ((hsm.contDiffAt (hU.mem_nhds hx)).of_le (by simp))] at key
  simpa using key

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set Filter
open Occupation
open scoped ENNReal ProbabilityTheory

/-! # Absolute-time Green representation of the kinetic Duhamel potential -/

/-- The kinetic Duhamel potential equals the supplied Green integral in absolute time. -/
theorem duhamelPotential_eq_green {d} {Ω}
    {γ} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) T (g : KineticPoint d → ℝ)
    (hg0 : ∀ q, 0 ≤ g q) (hgcont : Continuous g) (hgc : HasCompactSupport g)
    s (hs : s < T) p
    Γ
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  have hgm := hgcont.measurable
  obtain ⟨C, hC⟩ := hgcont.bounded_above_of_compact_support hgc
  have hgb := fun p => (le_abs_self _).trans (hC p)
  have hLpos := sub_pos.2 hs
  have hC0 := (hg0 ⟨0, 0, 0⟩).trans (hgb _)
  let p0 := p
  let F : ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (g ⟨s + q.1.1, q.2.1, q.2.2⟩)
  have hFm : Measurable (fun q : ElapsedTime (ENNReal.ofReal (T - s)) ×
      EvolutionAmbientState d => g ⟨s + q.1.1, q.2.1, q.2.2⟩) := by
    apply hgm.comp
    exact (KineticPoint.measurable_equivProd_symm d).comp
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
        (hgm.comp ((KineticPoint.measurable_equivProd_symm d).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      bound
    rw [(ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => hg0 _)).symm]
    congr 1
    unfold duhamelIntegrand
    rw [dite_eq_left (show s ≤ s + τ.1 ∧ p.1.1 ∈ movingDomain Ω γ s from ⟨le_add_of_nonneg_right τ.2.1.le, p.2.1⟩)]
    rfl
  have hfm : Measurable (fun x => duhamelIntegrand K g ⟨s, p.1.1, p.1.2⟩ (s + x)) := by
    have := measurable_duhamelIntegrand K hΩ hγ g hgm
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

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # The kinetic Duhamel lemma for a supplied terminal evolution -/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open MeasureTheory Set
open Evolution
open scoped ENNReal
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- Absolute-time source integration against the canonical, uniquely characterized Green measure. -/
theorem duhamelPotential_eq_greenMeasure (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ) T g
    (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g) (hc : HasCompactSupport g)
    s hs p :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure K s (ENNReal.ofReal (T - s))
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)) (Measure.dirac p) :=
  duhamelPotential_eq_green K hΩ hγ T g hgn hg hc s hs p _
    (greenMeasure_spec K s _ _ (Measure.dirac p))

/-- The full kinetic Duhamel lemma (Lemma 2.3), relative to the named Hörmander hypothesis
and the supplied terminal evolution, with source normalization and zero traces. -/
theorem kinetic_duhamel (_hd : 1 ≤ d)
    hΩ (hγ : IsContinuousPiecewiseC1 γ)
    {lam Lam m Lb} (hlam : 0 < lam) (_hLam : lam ≤ Lam) (hm : 0 < m)
    B (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    b (hb : IsSmoothDrift b)
    (hbounds : HasTransportBounds m Lb b)
    S K
    (hreal : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
    T g (hgn : ∀ p, 0 ≤ g p)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T) :
    (Measurable (duhamelPotential K T g) ∧
      ∃ C, 0 ≤ C ∧ ∀ p, |duhamelPotential K T g p| ≤ C) ∧
    IsKineticWeakTransportedSolution B b (evolutionPastOpenCylinder Ω γ T)
      (duhamelPotential K T g) (fun p => -g p) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (duhamelPotential K T g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      0 ≤ duhamelPotential K T g p ∧
      duhamelPotential K T g p ≤ (T - p.time) * ⨆ q, g q) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      transportedForwardOperator B b (duhamelPotential K T g) p = -g p) ∧
    ContinuousOn (duhamelPotential K T g) (evolutionPastClosedCylinder Ω γ T) ∧
    (∀ p, p.time = T → duhamelPotential K T g p = 0) ∧
    (∀ p, p.position ∈ frontier (movingDomain Ω γ p.time) →
      duhamelPotential K T g p = 0) ∧
    (∀ s, ∀ hs, ∀ p,
      duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
        ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure K s (ENNReal.ofReal (T - s))
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)) (Measure.dirac p)) := by
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hg : Continuous g := by
    convert hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous using 1
    funext p
    rfl
  have hgb := le_ciSup (by
    obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hgc
    exact ⟨C, hC⟩)
  refine ⟨⟨measurable_duhamelPotential K hΩm hγ.1 T g hg.measurable,
      duhamelPotential_exists_bound K T g hg hgc hgn⟩,
    duhamel_isKineticWeakTransportedSolution hΩ hΩm hγ.1 B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU,
    duhamelPotential_contDiffOn hΩ hΩm hγ.1 B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU hlam hm hell hbounds.2,
    fun p hp => duhamelPotential_nonneg_le K T g hgn _ ((hgn ⟨0, 0, 0⟩).trans (hgb _)) hgb p hp.1.le,
    duhamelPotential_source_equation hΩ hΩm hγ.1 B b S K hreal hB hBs hb
      g hgn hg hgc hgs T hgU hlam hm hell hbounds.2,
    continuousOn_duhamelPotential hΩ hΩm hγ.1 B b S K hreal g hgn hg hgc hgs T hgU,
    fun p hp => duhamelPotential_eq_zero_of_terminal_le K T g p hp.ge,
    fun p hp => duhamelPotential_eq_zero_of_not_mem K T g p ?_,
    duhamelPotential_eq_greenMeasure K hΩm hγ.1 T g hgn hg hgc⟩
  rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩ p.time).frontier_eq] at hp
  exact hp.2

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
