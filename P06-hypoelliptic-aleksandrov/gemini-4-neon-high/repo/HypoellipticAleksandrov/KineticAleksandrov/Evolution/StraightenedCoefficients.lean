module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import HypoellipticAleksandrov.KineticAleksandrov.BoundedBorel
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import HypoellipticAleksandrov.KineticAleksandrov.MovingKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import HypoellipticAleksandrov.Coefficients.Ellipticity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.SpatialBlock
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE

variable {n : ℕ}

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter
open scoped Topology MatrixOrder
/-- Evaluate a finite-slab family using a lower time strictly below the query and terminal. -/
def pastGluedFunction (τ : ℝ) (u : ℝ → KineticPoint n → ℝ)
    (p : KineticPoint n) : ℝ := u (min (p.time - 1) (τ - 1)) p

section Family
variable {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
variable {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
variable {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
variable {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
variable {F : BoundedBorel (EvolutionAmbientState n)} (u : ℝ → KineticPoint n → ℝ)
variable (hu : ∀ a, a < τ → IsClassicalViscousFiniteSolution Ω γ B b ε a τ F (u a))
include hΩ hγ hlam hB hb hε0 hε1 hu

/-- The glued value equals every finite-slab solution wherever that slab is active in time. -/
theorem pastGluedFunction_eq {a : ℝ} (haτ : a < τ) {p : KineticPoint n}
    (hp : p ∈ evolutionPastClosedCylinder Ω γ τ) (ha : a < p.time) :
    pastGluedFunction τ u p = u a p := by
  have ht : min (p.time - 1) (τ - 1) < τ :=
    lt_of_le_of_lt (min_le_right _ _) (sub_lt_self _ zero_lt_one)
  have hs : min (p.time - 1) (τ - 1) < p.time :=
    lt_of_le_of_lt (min_le_left _ _) (sub_lt_self _ zero_lt_one)
  exact finite_classical_unique hΩ hγ hlam hB hb hε0 hε1
    (hu _ ht) (hu a haτ) p hp hs ha

/-- Gluing preserves the uniform global bound, continuity, smoothness, equation and traces. -/
theorem pastGluedFunction_isClassical {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a, a < τ → ∀ p ∈ movingClosedSlab Ω γ a τ, |u a p| ≤ C) :
    IsClassicalViscousTerminalSolution Ω γ B b ε τ F (pastGluedFunction τ u) ∧
      (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |pastGluedFunction τ u p| ≤ C) := by
  have hboundG : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ,
      |pastGluedFunction τ u p| ≤ C := by
    intro p hp
    have ht : min (p.time - 1) (τ - 1) < τ :=
      lt_of_le_of_lt (min_le_right _ _) (sub_lt_self _ zero_lt_one)
    exact hbound _ ht p ⟨(min_le_left _ _).trans (sub_le_self _ zero_le_one), hp⟩
  refine ⟨⟨⟨C, hC, hboundG⟩, ?_, ?_, ?_, ?_, ?_⟩, hboundG⟩
  · intro p hp
    let a := p.time - 1
    have ha : a < p.time := sub_lt_self _ zero_lt_one
    have haτ : a < τ := ha.trans_le hp.1
    have hs : movingClosedSlab Ω γ a τ ∈ 𝓝[evolutionPastClosedCylinder Ω γ τ] p := by
      have ht : ∀ᶠ q : KineticPoint n in 𝓝 p, a < q.time :=
        (isOpen_lt continuous_const continuous_time).mem_nhds ha
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqp
      exact ⟨hq.le, hqp⟩
    have hc := ((hu a haτ).2.1 p ⟨ha.le, hp⟩).mono_of_mem_nhdsWithin hs
    apply hc.congr_of_eventuallyEq ?_ ?_
    · have ht : ∀ᶠ q : KineticPoint n in 𝓝 p, a < q.time :=
        (isOpen_lt continuous_const continuous_time).mem_nhds ha
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqp
      exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ hqp hq
    · exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ hp ha
  · intro q hq
    let a := q.1 - 1
    have ha : a < q.1 := sub_lt_self _ zero_lt_one
    have haτ : a < τ := ha.trans hq.1
    have hmem : q ∈ evolutionFiniteInteriorRaw Ω γ a τ := ⟨ha, hq⟩
    have hn := (isOpen_evolutionFiniteInteriorRaw hΩ hγ a τ).mem_nhds hmem
    have hc := (hu a haτ).2.2.1.contDiffAt hn
    apply ContDiffAt.contDiffWithinAt (hc.congr_of_eventuallyEq ?_)
    filter_upwards [hn] with r hr
    exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ
      ⟨hr.2.1.le, subset_closure hr.2.2⟩ hr.1
  · intro p hp
    let a := p.time - 1
    have ha : a < p.time := sub_lt_self _ zero_lt_one
    have haτ : a < τ := ha.trans hp.1
    have he : pastGluedFunction τ u =ᶠ[𝓝 p] u a := by
      have ht :=
        ((isOpen_lt continuous_const continuous_time).inter
          (isOpen_lt continuous_time continuous_const)).mem_nhds ⟨ha, hp.1⟩
      have hd := (isOpen_setOf_mem_movingDomain hΩ hγ).mem_nhds hp.2
      filter_upwards [ht, hd] with q hqt hqd
      exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ
        ⟨hqt.2.le, subset_closure hqd⟩ hqt.1
    rw [viscousTransportedOperator_congr_germ B b ε he]
    exact (hu a haτ).2.2.2.1 p ⟨ha.le, hp⟩ ha
  · intro p hp
    have ha : p.time - 1 < p.time := sub_lt_self _ zero_lt_one
    have haτ : p.time - 1 < τ := hp.1 ▸ ha
    rw [pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ
      ⟨hp.1.le, hp.1 ▸ hp.2⟩ ha]
    exact (hu _ haτ).2.2.2.2.1 p hp
  · intro p hp
    have ha : p.time - 1 < p.time := sub_lt_self _ zero_lt_one
    have haτ : p.time - 1 < τ := ha.trans_le hp.1
    have hpc : p ∈ evolutionPastClosedCylinder Ω γ τ :=
      ⟨hp.1, frontier_subset_closure hp.2⟩
    rw [pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ hpc ha]
    exact (hu _ haτ).2.2.2.2.2 p ⟨ha.le, hpc⟩ hp.2

end Family

/-- The PastGluing step consumes actual uniformly bounded solutions on every finite slab.
It does not assert that the exhaustion construction supplying those solutions is complete. -/
theorem exists_viscous_terminalSolution_of_finiteSlabs
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ)
    {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (τ : ℝ)
    (F : BoundedBorel (EvolutionAmbientState n)) (C : ℝ) (hC : 0 ≤ C)
    (hfinite : ∀ a : ℝ, a < τ → ∃ u : KineticPoint n → ℝ,
      IsClassicalViscousFiniteSolution Ω γ B b ε a τ F u ∧
        ∀ p ∈ movingClosedSlab Ω γ a τ, |u p| ≤ C) :
    ∃ u : KineticPoint n → ℝ,
      IsClassicalViscousTerminalSolution Ω γ B b ε τ F u ∧
      (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalViscousTerminalSolution Ω γ B b ε τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  have hex : ∀ a : ℝ, ∃ u : KineticPoint n → ℝ, a < τ →
      IsClassicalViscousFiniteSolution Ω γ B b ε a τ F u ∧
        ∀ p ∈ movingClosedSlab Ω γ a τ, |u p| ≤ C := by
    intro a
    by_cases ha : a < τ
    · obtain ⟨u, hu⟩ := hfinite a ha
      exact ⟨u, fun _ => hu⟩
    · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
  choose u hu using hex
  obtain ⟨hg, hgb⟩ := pastGluedFunction_isClassical hΩ hγ hlam hB hb hε0 hε1 u
    (fun a ha => (hu a ha).1) hC (fun a ha => (hu a ha).2)
  refine ⟨pastGluedFunction τ u, hg, hgb, ?_⟩
  intro v hv
  exact classical_unique hΩ hγ hlam hB hb hε0 hε1 hv hg
end

section
open Set Filter MeasureTheory Metric Function
open scoped CompactlySupported Convolution Pointwise
section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The extension by zero of a compactly supported continuous function on an open subtype is
continuous, with compact support. -/
theorem extendByZero_continuous_hasCompactSupport {U : Set E} (hU : IsOpen U) (f : C_c(U, ℝ)) :
    Continuous (Subtype.val.extend (f : U → ℝ) 0) ∧
      HasCompactSupport (Subtype.val.extend (f : U → ℝ) 0) :=
  ⟨f.hasCompactSupport.continuous_extend_zero hU f.continuous,
    f.hasCompactSupport.extend_zero continuous_subtype_val⟩

/-- Smooth uniform approximation of a compactly supported continuous function on an open
subset by a smooth function with compact support inside the subset. -/
theorem exists_smooth_compactSupport_close {U : Set E} (hU : IsOpen U) (f : C_c(U, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x : U, |φ x - f x| ≤ ε := by
  set g : E → ℝ := Subtype.val.extend (f : U → ℝ) 0 with hg
  obtain ⟨hgc, hgs⟩ := extendByZero_continuous_hasCompactSupport hU f
  have hgx : ∀ x : U, g x = f x := fun x => Subtype.val_injective.extend_apply _ _ x
  set K : Set E := Subtype.val '' tsupport (f : U → ℝ) with hKdef
  have hKc := f.hasCompactSupport.isCompact.image continuous_subtype_val
  have hKU : K ⊆ U := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hgK :=
    f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  obtain ⟨δ0, hδ0, hthick⟩ := hKc.exists_cthickening_subset_open hU hKU
  obtain ⟨δ1, hδ1, hδ1g⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) ε hε
  set r : ℝ := min δ0 δ1 with hr
  have hrpos := lt_min hδ0 hδ1
  set φb : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩ with hφb
  set μ : Measure E := Measure.addHaar with hμ
  have hgloc : LocallyIntegrable g μ := hgc.locallyIntegrable
  have hconv_smooth : ContDiff ℝ (⊤ : ℕ∞) ((φb.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
    φb.hasCompactSupport_normed.contDiff_convolution_left _ φb.contDiff_normed hgloc
  have hconv_supp : HasCompactSupport ((φb.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
    φb.hasCompactSupport_normed.convolution _ hgs
  have hSc :=
    (isCompact_closedBall (0 : E) r).add hKc
  have hts : tsupport ((φb.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      closedBall (0 : E) r + K := by
    refine closure_minimal ?_ hSc.isClosed
    refine (support_convolution_subset _).trans (add_subset_add ?_ ?_)
    · exact subset_tsupport _ |>.trans (φb.tsupport_normed_eq (μ := μ)).subset
    · exact subset_tsupport _ |>.trans hgK
  refine ⟨_, hconv_smooth, hconv_supp, ?_, ?_⟩
  · refine hts.trans ?_
    rintro _ ⟨a, ha, k, hk, rfl⟩
    refine hthick (mem_cthickening_of_dist_le (a + k) k δ0 K hk ?_)
    have : dist (a + k) k = ‖a‖ := by simp [dist_eq_norm]
    rw [this]
    exact (mem_closedBall_zero_iff.mp ha).trans (min_le_left _ _)
  · intro x
    rw [← hgx x]
    have := φb.dist_normed_convolution_le (μ := μ) (x₀ := (x : E)) (ε := ε)
      hgc.aestronglyMeasurable (fun y hy => (hδ1g (lt_of_lt_of_le (mem_ball.mp hy)
        (min_le_right _ _))).le)
    rw [Real.dist_eq] at this
    exact this

end General

section Outside

/-- Smooth compactly supported terminal data approximate every compactly supported continuous
test on the open terminal fiber uniformly, for an admissible base domain.  This is the
outside-context form of `exists_smooth_terminal_test_close`, and needs only openness. -/
theorem exists_smooth_terminal_test_close_of_isOpen {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) (γ : ℝ → Vec n) (τ : ℝ) (f : C_c(EvolutionState Ω γ τ, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : BoundedBorel (EvolutionAmbientState n),
      IsSmoothCompactTerminalDatum Ω γ τ F ∧
      ∀ p : EvolutionState Ω γ τ, |F p.1 - f p| ≤ ε := by
  have hU : IsOpen (evolutionStateSet Ω γ τ) :=
    (isOpen_movingDomain hΩ τ).prod isOpen_univ
  obtain ⟨φ, hφs, hφc, hφU, hφε⟩ := exists_smooth_compactSupport_close hU f ε hε
  have hcont := hφs.continuous
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hcont
  refine ⟨⟨φ, hcont.measurable, ⟨max C 0, le_max_right _ _,
    fun x => (hC x).trans (le_max_left _ _)⟩⟩, ⟨hφs, hφc, hφU⟩, hφε⟩

end Outside

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive

end EvolutionData
end

section
open MeasureTheory Set
open scoped CompactlySupported
/-- A compactly supported continuous scalar probe regarded as bounded Borel data. -/
def compactProbeDatum {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : C_c(X, ℝ)) : BoundedBorel X :=
  ⟨f, f.continuous.measurable, ⟨‖f.toBoundedContinuousFunction‖, norm_nonneg _, fun x => by
    simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩⟩

/-- Ambient smooth compact probes are uniformly dense in continuous compact probes. -/
theorem exists_smooth_compact_probe_close
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : C_c(E, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C_c(E, ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x, |g x - f x| ≤ ε := by
  let fu := f.comp (Homeomorph.Set.univ E).toCocompactMap
  obtain ⟨φ, hφ, hc, _, hclose⟩ := exists_smooth_compactSupport_close isOpen_univ fu ε hε
  let g : C_c(E, ℝ) := ⟨⟨φ, hφ.continuous⟩, hc⟩
  exact ⟨g, hφ, fun x => hclose ⟨x, mem_univ _⟩⟩

/-- A subprobability measure family is Borel when all ambient smooth compact probe
integrals are Borel. This uses the dense-probe and measure measurability APIs. -/
theorem measurable_measure_family_of_smooth_tests
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α]
    (ν : α → Measure E) [∀ a, IsFiniteMeasure (ν a)] (hmass : ∀ a, ν a univ ≤ 1)
    (H : ∀ f : C_c(E, ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      Measurable (fun a => ∫ x, f x ∂ν a)) : Measurable ν := by
  let P := {f : C_c(E, ℝ) // ContDiff ℝ (⊤ : ℕ∞) f}
  apply measurable_of_integral_measurable ν
  apply measurable_integral_of_dense (T := fun f : P => f.1) ν hmass
  · intro f ε hε
    obtain ⟨g, hg, hclose⟩ := exists_smooth_compact_probe_close f ε hε
    exact ⟨⟨g, hg⟩, hclose⟩
  · intro f
    exact H f.1 f.2
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder ContDiff
/-- The straightened block coefficient `diag(B(σ, g(σ) + Y, z), ε I)` on `(Y, z)`. -/
def straightenedCoefficient (B : FullKineticCoefficient n)
    (g : ℝ → Vec n) (ε : ℝ) : CoefficientField (n + n) :=
  fun s x => viscousBlockMatrix (B s (g s + spatialY x) (spatialZ x)) ε

/-- The straightened drift `(-g'(σ), b(g(σ) + Y))` on `(Y, z)`. -/
def straightenedDrift (b : Vec n → Vec n)
    (g : ℝ → Vec n) : ℝ → Vec (n + n) → Vec (n + n) :=
  fun s x => spatialPack (-deriv g s) (b (g s + spatialY x))

section Evaluation

variable {n : ℕ}

theorem straightenedCoefficient_apply (B : FullKineticCoefficient n) (g : ℝ → Vec n)
    (ε : ℝ) (s : ℝ) (x : Vec (n + n)) :
    straightenedCoefficient B g ε s x =
      viscousBlockMatrix (B s (g s + spatialY x) (spatialZ x)) ε :=
  rfl

end Evaluation

section Premises

variable {n : ℕ} {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}

/-- The derivative of a smooth curve is smooth. -/
theorem contDiff_deriv_of_smooth {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

/-- The straightened coefficient is a smooth coefficient field. -/
theorem isSmoothCoefficient_straightenedCoefficient
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ε : ℝ) :
    IsSmoothCoefficient (straightenedCoefficient B g ε) := by
  refine contDiff_pi.2 fun k => contDiff_pi.2 fun l => ?_
  have hmap :=
    contDiff_fst.prodMk
      (((hg.comp contDiff_fst).add (contDiff_spatialY.comp contDiff_snd)).prodMk
        (contDiff_spatialZ.comp contDiff_snd))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · simp only [coefficientAt, straightenedCoefficient_apply,
      viscousBlockMatrix_castAdd_castAdd]
    exact (hB_smooth i j).comp hmap
  all_goals simp only [coefficientAt, straightenedCoefficient_apply,
    viscousBlockMatrix_castAdd_addNat, viscousBlockMatrix_addNat_castAdd,
    viscousBlockMatrix_addNat_addNat, Fin.natAdd_eq_addNat]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- The straightened coefficient is pointwise symmetric. -/
theorem isSymm_straightenedCoefficient
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (g : ℝ → Vec n) (ε : ℝ) (s : ℝ) (x : Vec (n + n)) :
    (straightenedCoefficient B g ε s x).IsSymm :=
  viscousBlockMatrix_isSymm (hB_symm s _ _) ε

/-- Lower Loewner bound `min(lam, ε) ≤ diag(B, ε I)`. -/
theorem straightenedCoefficient_lower
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (g : ℝ → Vec n) (ε : ℝ) (s : ℝ) (x : Vec (n + n)) :
    min lam ε • (1 : Mat (n + n)) ≤ straightenedCoefficient B g ε s x := by
  rw [← viscousBlockMatrix_smul_one (min lam ε)]
  exact viscousBlockMatrix_mono
    ((smul_one_le_smul_one (min_le_left lam ε)).trans (hB_ell s _ _).1) (min_le_right lam ε)

/-- Upper Loewner bound `diag(B, ε I) ≤ max(Lam, ε)`. -/
theorem straightenedCoefficient_upper
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (g : ℝ → Vec n) (ε : ℝ) (s : ℝ) (x : Vec (n + n)) :
    straightenedCoefficient B g ε s x ≤ max Lam ε • (1 : Mat (n + n)) := by
  rw [← viscousBlockMatrix_smul_one (max Lam ε)]
  exact viscousBlockMatrix_mono
    ((hB_ell s _ _).2.trans (smul_one_le_smul_one (le_max_left Lam ε))) (le_max_right Lam ε)

/-- The straightened drift is smooth; no growth bound on `b` is needed. -/
theorem contDiff_straightenedDrift (hb_smooth : IsSmoothDrift b)
    {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : TimeVelocity (n + n) => straightenedDrift b g q.1 q.2) := by
  refine contDiff_spatialPack ((contDiff_deriv_of_smooth hg).comp contDiff_fst).neg ?_
  exact hb_smooth.comp ((hg.comp contDiff_fst).add (contDiff_spatialY.comp contDiff_snd))

/-- Discharge of the coefficient and drift premises of the classical Dirichlet solvability theorem
for the straightened viscous problem.  The hypotheses are exactly the coefficient and drift
part of the standing source data; the viscosity enters only through the explicit Loewner
bounds `min(lam, ε)` and `max(Lam, ε)`. -/
theorem straightenedCoefficient_bounds_smooth
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b)
    (g : ℝ → Vec n) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ε : ℝ) :
    IsSmoothCoefficient (straightenedCoefficient B g ε) ∧
    (∀ s x, (straightenedCoefficient B g ε s x).IsSymm) ∧
    (∀ s x, min lam ε • (1 : Mat (n + n)) ≤ straightenedCoefficient B g ε s x) ∧
    (∀ s x, straightenedCoefficient B g ε s x ≤ max Lam ε • (1 : Mat (n + n))) ∧
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : TimeVelocity (n + n) => straightenedDrift b g q.1 q.2) :=
  ⟨isSmoothCoefficient_straightenedCoefficient hB_smooth hg ε,
    isSymm_straightenedCoefficient hB_symm g ε,
    straightenedCoefficient_lower hB_ell g ε,
    straightenedCoefficient_upper hB_ell g ε,
    contDiff_straightenedDrift hb_smooth hg⟩

/-- The two elementary scalar side conditions of the Dirichlet solvability theorem: `0 < min(lam,
ε)` and `min(lam, ε) ≤ max(Lam, ε)`. -/
theorem straightened_ellipticity_constants (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {ε : ℝ}
    (hε : 0 < ε) : 0 < min lam ε ∧ min lam ε ≤ max Lam ε :=
  ⟨lt_min hlam hε, (min_le_left lam ε).trans (hlamLam.trans (le_max_left Lam ε))⟩

end Premises
end

end HypoellipticAleksandrov.KineticAleksandrov
