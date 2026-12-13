module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.RetentionLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Calculus
public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
import Mathlib.Tactic.Positivity

/-!
# Smooth compactly supported tests determine order and zero measure

Finite Borel measures on a finite-dimensional real normed space are compared, and shown to
vanish on an open set, through integrals of smooth `[0,1]`-valued test functions with compact
support.  This extends `SectionTwo.measure_eq_of_smooth_integral_eq` (equality of measures) to
the one-sided and zero cases.  The step is pure measure theory: compact sets are approximated
by smooth cutoffs (`exists_smooth_cutoff`), open sets from inside by compact sets, and
arbitrary sets from outside by open sets (outer regularity of finite Borel measures).  No
regularity assumption is made on the measures.

* `measure_compact_le_of_smooth_le`: compact `C ⊆ V` open gives `μ C ≤ ν V` from test
  inequalities.
* `measure_le_of_smooth_integral_le`: test inequalities with supports in an open `U`, with `μ`
  vanishing off `U`, give `μ ≤ ν` as measures.
* `measure_eq_zero_of_smooth_integral_eq_zero`: vanishing tests with supports in an open `U`
  give `μ U = 0`; the variant `measure_eq_zero_of_smooth_integral_eq_zero_of_support` adds an
  open set carrying the measure, so tests only need support in `F ∩ D`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set E}

/-- Open sets inside `U` are dominated, by inner regularity of finite Borel measures. -/
theorem measure_open_le_of_smooth_le

    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν)
    {V} (hV : IsOpen V) (hVU : V ⊆ U) : μ V ≤ ν V := by
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨C, hCV, hCc, hrC⟩ := hV.exists_lt_isCompact hr
  exact hrC.trans_le (by
      obtain ⟨φ, hφ, hφc, hφV, hφr, hφ1⟩ :=
        SectionTwo.exists_smooth_cutoff hCc hV hCV
      have hint : ∀ (m : Measure E) [IsFiniteMeasure m], Integrable φ m := fun m _ =>
        (hφ.continuous).integrable_of_hasCompactSupport hφc
      have h1 := by
        calc μ.real C = ∫ x, C.indicator 1 x ∂μ := by
              rw [integral_indicator_one hCc.measurableSet]
          _ ≤ ∫ x, φ x ∂μ := by
              refine integral_mono ((integrable_const (1 : ℝ)).indicator hCc.measurableSet)
                (hint μ) ?_
              intro x
              by_cases hx : x ∈ C
              · simp [hx, hφ1]
              · simp_all
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (h1.trans ((h φ hφ hφc (hφV.trans hVU) hφr).trans (by
          calc ∫ x, φ x ∂ν ≤ ∫ x, V.indicator 1 x ∂ν := by
                refine integral_mono (hint ν)
                  ((integrable_const (1 : ℝ)).indicator hV.measurableSet) ?_
                intro x
                by_cases hx : x ∈ V
                · simp_all
                · have : φ x = 0 := by
                    by_contra hne
                    exact hx (hφV (subset_tsupport φ hne))
                  simp [hx, this]
            _ = ν.real V := by rw [integral_indicator_one hV.measurableSet]))))

/-- Finite Borel measures with `μ Uᶜ = 0` that satisfy the smooth-test inequality for tests
supported in the open set `U` are ordered: `μ ≤ ν`.  Only `μ` needs to vanish off `U`. -/
theorem measure_le_of_smooth_integral_le (hU : IsOpen U) (hμ : μ Uᶜ = 0)
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν) :
    μ ≤ ν := by
  have hopen : ∀ O, μ O ≤ μ (O ∩ U) := by
    intro O
    calc μ O ≤ μ ((O ∩ U) ∪ Uᶜ) := measure_mono (fun x hx => by
          grind)
      _ ≤ μ (O ∩ U) + μ Uᶜ := measure_union_le _ _
      _ = μ (O ∩ U) := by rw [hμ, add_zero]
  refine Measure.le_iff'.mpr fun A => ?_
  rw [Set.measure_eq_iInf_isOpen A ν]
  refine le_iInf₂ fun O hAO => ?_
  exact le_iInf fun hO => (measure_mono hAO).trans ((fun O hO =>
    (hopen O).trans ((measure_open_le_of_smooth_le h (hO.inter hU) inter_subset_right).trans
      (measure_mono inter_subset_left))) O hO)

end

section
variable {μ : Measure E} [IsFiniteMeasure μ]

/-- Zero mass on an open set `F` from vanishing smooth tests supported in `F ∩ D`, where `D`
is an open set carrying all the mass of `μ`. -/
theorem measure_eq_zero_of_smooth_integral_eq_zero_of_support {F D} (hF : IsOpen F) (hD : IsOpen D) (hμ : μ Dᶜ = 0)
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ F ∩ D →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = 0) :
    μ F = 0 := by
  refine measure_mono_null (fun x hx => ?_) (measure_union_null
    (by
      have hle : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ F ∩ D →
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂(0 : Measure E) := by
        intro φ a b c d
        simp [h φ a b c d]
      have := measure_open_le_of_smooth_le hle (hF.inter hD) subset_rfl
      simpa using this) hμ)
  by_cases hxD : x ∈ D
  · exact Or.inl ⟨hx, hxD⟩
  · exact Or.inr hxD

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay

/-!
# Parabolic scaling for the common terminal minorant (companion paper, Lemma 3.6)

The scalar parabolic marginal of the rescaled problem on `B₄(0)` is the affine image of the
marginal of the original problem on `B_{4ρ}(v₀)`.  The proof uses only the scalar clause of
`HasParabolicMarginalBundle`: a classical scalar terminal solution composed with the affine map
`(s, y) ↦ (T + ρ² s, v₀ + ρ y)` is a classical scalar terminal solution of the rescaled
problem, so the supplied uniqueness identifies the two, and smooth compactly supported tests
determine the marginal measures.  No existence or regularity premise is added.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open Set MeasureTheory
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Scaling (sliceHessian_affine)
open scoped ENNReal Topology

section
variable {d : ℕ}

/-- The source normalized coefficient `B(T + ρ² s, v₀ + ρ y)`. -/
def normalizedParabolicCoefficient (B : CoefficientField d)
    (T ρ : ℝ) (v0 : PDE.Vec d) : CoefficientField d :=
  fun s y => B (T + ρ ^ 2 * s) (v0 + ρ • y)

/-- The spatial affine map `y ↦ v₀ + ρ y` of the parabolic scaling. -/
def parabolicAffine (v0 : PDE.Vec d) (ρ : ℝ) (y : PDE.Vec d) : PDE.Vec d :=
  v0 + ρ • y

/-- The normalized coefficients have the same ellipticity constants. -/
theorem normalizedParabolicCoefficient_sectionTwo lam Lam
    B (hB : IsSectionTwoCoefficient lam Lam B)
    T (v0 : PDE.Vec d) ρ (hρ : 0 < ρ) :
    IsSectionTwoCoefficient lam Lam (normalizedParabolicCoefficient B T ρ v0) :=
  scaledCoefficient_sectionTwo lam Lam B hB T v0 ⟨ρ, hρ⟩

end

/-! ### Scalar affine calculus -/

section
variable {d : ℕ}

/-- The affine change of scalar parabolic variables `(s, y) ↦ (α + a s, c + e y)`. -/
def scalarAffine (α a : ℝ) (c : PDE.Vec d) (e : ℝ) (z : TimeVelocity d) :
    TimeVelocity d :=
  (α + a * z.1, c + e • z.2)

theorem contDiff_scalarAffine α a (c : PDE.Vec d) e :
    ContDiff ℝ (⊤ : ℕ∞) (scalarAffine α a c e) := by
  unfold scalarAffine
  fun_prop

section
variable {V : TimeVelocity d → ℝ} {α a : ℝ} {c : PDE.Vec d} {e : ℝ} {z : TimeVelocity d}

/-- Time derivative under an affine change of variables. -/
theorem scalarTimeDerivative_comp_scalarAffine
    (hV : DifferentiableAt ℝ (fun r => V (r, c + e • z.2)) (α + a * z.1)) :
    scalarTimeDerivative (fun p => V (scalarAffine α a c e p)) z =
      a * scalarTimeDerivative V (scalarAffine α a c e z) := by
  unfold scalarTimeDerivative scalarAffine
  have h1 : HasDerivAt (α + a * ·) a z.1 := by
    simpa using ((hasDerivAt_id z.1).const_mul a).const_add α
  have h3 := (hV.hasDerivAt.comp z.1 h1).deriv
  simp only [Function.comp_def] at h3
  simp [h3]
  ring

/-- Spatial Hessian under an affine change of variables. -/
theorem scalarSpatialHessian_comp_scalarAffine
    (hV : ContDiffAt ℝ 2 (fun y : PDE.Vec d => V (α + a * z.1, y)) (c + e • z.2)) :
    scalarSpatialHessian (fun p => V (scalarAffine α a c e p)) z =
      e ^ 2 • scalarSpatialHessian V (scalarAffine α a c e z) := sliceHessian_affine hV

end

end

/-! ### Geometry of the stationary scalar cylinders -/

section
variable {d : ℕ}

/-- The stationary curve does not move the domain. -/
@[simp]
theorem movingDomain_stationary (Ω : Set (PDE.Vec d)) σ :
    movingDomain Ω stationary σ = Ω := by
  ext y
  simp [movingDomain, stationary, PDE.translateSet]

section
variable {Ω : Set (PDE.Vec d)}

section
variable {τ : ℝ} {p : TimeVelocity d}

@[simp]
theorem mem_scalarPastClosedCylinder_stationary :
    p ∈ ParabolicProbe.scalarPastClosedCylinder Ω stationary τ ↔
      p.1 ≤ τ ∧ p.2 ∈ closure Ω := by
  simp [ParabolicProbe.scalarPastClosedCylinder]

@[simp]
theorem mem_scalarPastOpenCylinder_stationary :
    p ∈ ParabolicProbe.scalarPastOpenCylinder Ω stationary τ ↔ p.1 < τ ∧ p.2 ∈ Ω := by
  simp [ParabolicProbe.scalarPastOpenCylinder]

@[simp]
theorem mem_scalarTerminalClosure_stationary :
    p ∈ ParabolicProbe.scalarTerminalClosure Ω stationary τ ↔ p.1 = τ ∧ p.2 ∈ closure Ω := by
  simp [ParabolicProbe.scalarTerminalClosure]

@[simp]
theorem mem_scalarLateralFrontier_stationary :
    p ∈ ParabolicProbe.scalarLateralFrontier Ω stationary τ ↔
      p.1 ≤ τ ∧ p.2 ∈ frontier Ω := by
  simp [ParabolicProbe.scalarLateralFrontier]

end

/-- The stationary open past cylinder of an open domain is open. -/
theorem isOpen_scalarPastOpenCylinder_stationary
    (hΩ : IsOpen Ω) τ :
    IsOpen (ParabolicProbe.scalarPastOpenCylinder Ω stationary τ) := by
  have : ParabolicProbe.scalarPastOpenCylinder Ω stationary τ =
      {p : TimeVelocity d | p.1 < τ} ∩ {p | p.2 ∈ Ω} := by
    ext p; simp
  rw [this]
  exact (isOpen_lt continuous_fst continuous_const).inter (hΩ.preimage continuous_snd)

end

/-- The spatial parabolic scaling is a homeomorphism for `ρ > 0`. -/
def parabolicAffineHomeo (v0 : PDE.Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    PDE.Vec d ≃ₜ PDE.Vec d :=
  (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft v0)

section
variable (v0 : PDE.Vec d)

theorem contDiff_parabolicAffine ρ :
    ContDiff ℝ (⊤ : ℕ∞) (parabolicAffine v0 ρ) := by
  unfold parabolicAffine
  fun_prop

section
variable {ρ : ℝ} (hρ : 0 < ρ)
include hρ

/-- The preimage of the big ball under the scaling is the normalized ball. -/
theorem parabolicAffine_preimage_ball :
    parabolicAffine v0 ρ ⁻¹' PDE.euclideanBall v0 (4 * ρ) = PDE.euclideanBall 0 4 := by
  ext y
  change PDE.euclideanSqDist (v0 + ρ • y) v0 < (4 * ρ) ^ 2 ↔ PDE.euclideanSqDist y 0 < 4 ^ 2
  rw [add_comm, PDE.euclideanSqDist_affine_center]
  have hr2 := sq_pos_of_pos hρ
  constructor <;> intro h <;> nlinarith

/-- Closures commute with the scaling preimage. -/
theorem parabolicAffine_preimage_closure
    S :
    parabolicAffine v0 ρ ⁻¹' closure S = closure (parabolicAffine v0 ρ ⁻¹' S) :=
  (parabolicAffineHomeo v0 hρ).preimage_closure S

/-- Frontiers commute with the scaling preimage. -/
theorem parabolicAffine_preimage_frontier
    S :
    parabolicAffine v0 ρ ⁻¹' frontier S = frontier (parabolicAffine v0 ρ ⁻¹' S) :=
  (parabolicAffineHomeo v0 hρ).preimage_frontier S

end

end

end

/-! ### The scalar marginal measures -/

/-- Every scalar marginal measure is finite (indeed sub-Markov). -/
instance isFiniteMeasure_P {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (q : ParabolicEvolutionQuery Ω γ) :
    IsFiniteMeasure (P K hΩ q) := by
  refine ⟨?_⟩
  unfold P parabolicMarginalAmbientMeasure
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ q.1.2.1),
    Measure.map_apply (MovingFiberKernel.measurable_firstPosition Ω γ q.1.2.1)
      MeasurableSet.univ, preimage_univ]
  exact lt_of_le_of_lt (K.fiberKernel_mass_le_one hΩ _ _ _ _) ENNReal.one_lt_top

section
variable {d : ℕ}

/-- The scalar marginal measure of a stationary problem gives no mass outside `Ω`. -/
theorem P_compl_eq_zero_stationary {Ω : Set (PDE.Vec d)}
    K hΩ
    (q : ParabolicEvolutionQuery Ω stationary) : P K hΩ q Ωᶜ = 0 := by
  unfold P parabolicMarginalAmbientMeasure
  rw [Measure.map_apply measurable_subtype_coe hΩ.compl]
  have : ((↑) : EvolutionPosition Ω stationary q.1.2.1 → PDE.Vec d) ⁻¹' Ωᶜ = ∅ := by simp
  rw [this, measure_empty]

/-- A smooth compactly supported function as a bounded Borel function. -/
def smoothTestBorel (φ : PDE.Vec d → ℝ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : BoundedBorel (PDE.Vec d) :=
  ⟨φ, hφ.measurable, by
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
    exact ⟨max C 0, le_max_right _ _, fun y => by
      simpa only [Real.norm_eq_abs] using (hC y).trans (le_max_left _ _)⟩⟩

/-- **Scalar probe.**  The supplied parabolic marginal bundle gives, for every smooth compactly
supported test supported in `Ω`, a classical scalar terminal solution, unique on the closed
past cylinder, whose values are the integrals of the test against the marginal measures. -/
theorem exists_scalar_probe {Ω} hΩ
    B K
    (hpar : HasParabolicMarginalBundle Ω stationary hΩ (zIndependentCoefficient B) K)
    φ (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) hc
    (hsupp : tsupport φ ⊆ Ω) τ :
    ∃ V,
      ParabolicProbe.IsClassicalScalarTerminalSolution Ω stationary
        (zIndependentCoefficient B) τ (smoothTestBorel φ hφ.continuous hc) V ∧
      (∀ W : TimeVelocity d → ℝ,
        ParabolicProbe.IsClassicalScalarTerminalSolution Ω stationary
          (zIndependentCoefficient B) τ (smoothTestBorel φ hφ.continuous hc) W →
        EqOn W V (ParabolicProbe.scalarPastClosedCylinder Ω stationary τ)) ∧
      ∀ σ hστ y hy,
        V (σ, y) = ∫ x, φ x ∂(P K hΩ (scalarQuery σ τ hστ y hy)) := by
  obtain ⟨Q, -, -, -, -, -, hrepr, -, -, -, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
  obtain ⟨V, hV, hVQ, huniq⟩ := hsolve τ (smoothTestBorel φ hφ.continuous hc)
    ⟨hφ, hc, by
      have h : tsupport φ ⊆ movingDomain Ω stationary τ := by
        simpa using hsupp
      exact h⟩
  refine ⟨V, hV, huniq, fun σ hστ y hy => ?_⟩
  rw [hVQ σ hστ ⟨y, hy⟩, hrepr]
  unfold P parabolicMarginalAmbientMeasure
  rw [integral_map measurable_subtype_coe.aemeasurable hφ.continuous.aestronglyMeasurable]
  rfl

end

/-! ### Scaled solutions -/

section
variable {d : ℕ}

/-- The affine change of variables of the minorant scaling. -/
abbrev minorantAffine (T ρ : ℝ) (v0 : PDE.Vec d) : TimeVelocity d → TimeVelocity d :=
  scalarAffine T (ρ ^ 2) v0 ρ

private theorem matrixContraction_smul_right (A H : PDE.Mat d) c :
    matrixContraction A (c • H) = c * matrixContraction A H := by simp

/-- **Scaled solutions.**  Composing a classical scalar terminal solution with the parabolic
scaling gives a classical scalar terminal solution of the rescaled problem. -/
theorem isClassicalScalarTerminalSolution_comp_minorantAffine
    {Ω Ω'} (hΩ : IsOpen Ω) B T
    (v0 : PDE.Vec d) {ρ} (hρ : 0 < ρ) (hΩ' : Ω' = parabolicAffine v0 ρ ⁻¹' Ω)
    τ' F F'
    (hF' : ∀ y, F' y = F (parabolicAffine v0 ρ y)) {V}
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution Ω stationary
      (zIndependentCoefficient B) (T + ρ ^ 2 * τ') F V) :
    ParabolicProbe.IsClassicalScalarTerminalSolution Ω' stationary
      (zIndependentCoefficient (normalizedParabolicCoefficient B T ρ v0)) τ' F'
      (fun p => V (minorantAffine T ρ v0 p)) := by
  have hρ2 := pow_pos hρ 2
  have hAff := contDiff_scalarAffine T (ρ ^ 2) v0 ρ
  have hcl : closure Ω' = parabolicAffine v0 ρ ⁻¹' closure Ω := by
    rw [hΩ', parabolicAffine_preimage_closure v0 hρ]
  have hfr : frontier Ω' = parabolicAffine v0 ρ ⁻¹' frontier Ω := by
    rw [hΩ', parabolicAffine_preimage_frontier v0 hρ]
  have hmapClosed : MapsTo (minorantAffine T ρ v0)
      (ParabolicProbe.scalarPastClosedCylinder Ω' stationary τ')
      (ParabolicProbe.scalarPastClosedCylinder Ω stationary (T + ρ ^ 2 * τ')) := by
    intro p hp
    rw [mem_scalarPastClosedCylinder_stationary] at hp ⊢
    refine ⟨?_, ?_⟩
    · change T + ρ ^ 2 * p.1 ≤ _
      nlinarith [hp.1]
    · have := hp.2
      rw [hcl] at this
      exact this
  have hmapOpen : MapsTo (minorantAffine T ρ v0)
      (ParabolicProbe.scalarPastOpenCylinder Ω' stationary τ')
      (ParabolicProbe.scalarPastOpenCylinder Ω stationary (T + ρ ^ 2 * τ')) := by
    intro p hp
    rw [mem_scalarPastOpenCylinder_stationary] at hp ⊢
    refine ⟨?_, ?_⟩
    · change T + ρ ^ 2 * p.1 < _
      nlinarith [hp.1]
    · have := hp.2
      rw [hΩ'] at this
      exact this
  have hmapTerm : MapsTo (minorantAffine T ρ v0)
      (ParabolicProbe.scalarTerminalClosure Ω' stationary τ')
      (ParabolicProbe.scalarTerminalClosure Ω stationary (T + ρ ^ 2 * τ')) := by
    intro p hp
    rw [mem_scalarTerminalClosure_stationary] at hp ⊢
    refine ⟨?_, ?_⟩
    · change T + ρ ^ 2 * p.1 = _
      rw [hp.1]
    · have := hp.2
      rw [hcl] at this
      exact this
  have hmapLat : MapsTo (minorantAffine T ρ v0)
      (ParabolicProbe.scalarLateralFrontier Ω' stationary τ')
      (ParabolicProbe.scalarLateralFrontier Ω stationary (T + ρ ^ 2 * τ')) := by
    intro p hp
    rw [mem_scalarLateralFrontier_stationary] at hp ⊢
    refine ⟨?_, ?_⟩
    · change T + ρ ^ 2 * p.1 ≤ _
      nlinarith [hp.1]
    · have := hp.2
      rw [hfr] at this
      exact this
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, heq, hterm, hlat⟩ := hV
  refine ⟨⟨C, hC0, fun p hp => hC _ (hmapClosed hp)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcont.comp hAff.continuous.continuousOn hmapClosed
  · exact hsmooth.comp hAff.contDiffOn hmapOpen
  · intro p hp
    have hp' := hmapOpen hp
    have hc12 := isScalarC12On_of_isOpen_contDiffOn_two
      (isOpen_scalarPastOpenCylinder_stationary hΩ (T + ρ ^ 2 * τ'))
      (hsmooth.of_le (by norm_num))
    rw [show scalarParabolicOperator (fun σ y => zIndependentCoefficient (normalizedParabolicCoefficient B T ρ v0) σ y 0) 0 (fun p => V (minorantAffine T ρ v0 p)) p = ρ ^ 2 * scalarParabolicOperator (fun σ y => zIndependentCoefficient B σ y 0) 0 V (minorantAffine T ρ v0 p) from by
        have hgrad : PDE.vecDot ((0 : ℝ → PDE.Vec d → PDE.Vec d) p.1 p.2)
            (scalarSpatialGradient (fun p => V (minorantAffine T ρ v0 p)) p) = 0 := by
          simp [PDE.vecDot]
        have hgrad' : PDE.vecDot ((0 : ℝ → PDE.Vec d → PDE.Vec d)
            (minorantAffine T ρ v0 p).1 (minorantAffine T ρ v0 p).2)
            (scalarSpatialGradient V (minorantAffine T ρ v0 p)) = 0 := by
          simp [PDE.vecDot]
        rw [scalarParabolicOperator_apply, scalarParabolicOperator_apply, hgrad, hgrad',
          scalarTimeDerivative_comp_scalarAffine (hc12.timeSlice_differentiableAt hp'), scalarSpatialHessian_comp_scalarAffine (hc12.spatialSlice_contDiffAt hp'),
          matrixContraction_smul_right]
        simp only [zIndependentCoefficient, normalizedParabolicCoefficient, minorantAffine,
          scalarAffine]
        ring, heq _ hp', mul_zero]
  · intro p hp
    rw [hF']
    exact hterm _ (hmapTerm hp)
  · intro p hp
    exact hlat _ (hmapLat hp)

end

/-! ### The scaling theorem -/

end HypoellipticAleksandrov.KineticAleksandrov.Decay

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter MeasureTheory
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped Topology MatrixOrder

/-!
# Scalar polynomial comparison for the minorant mass floor

The retention barrier is compared directly to the supplied scalar solution.
This avoids assuming existence of a separate normalized joint evolution.
-/

section
variable {d : ℕ}

section
variable {f : PDE.Vec d → ℝ} (hf : ContDiff ℝ 2 f) (c x : PDE.Vec d)
include hf

private theorem gradient_translate :
    PDE.classicalGradient (fun y => f (y - c)) x = PDE.classicalGradient f (x - c) := by
  have h := (hf.differentiable (by norm_num) (x - c)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const c)
  change HasFDerivAt (fun y => f (y - c))
    ((fderiv ℝ f (x - c)).comp (ContinuousLinearMap.id ℝ (PDE.Vec d))) x at h
  ext i
  simp [PDE.classicalGradient_apply, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]

private theorem hessian_translate :
    Hess (fun y => f (y - c)) x = Hess f (x - c) := by
  have hg : ContDiff ℝ 1 (PDE.classicalGradient f) := by
    apply contDiff_pi.mpr
    intro i
    exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have heq := by
    funext y
    exact gradient_translate hf c y
  have h := (hg.differentiable (by norm_num) (x - c)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const c)
  change HasFDerivAt (fun y => PDE.classicalGradient f (y - c))
    ((fderiv ℝ (PDE.classicalGradient f) (x - c)).comp
      (ContinuousLinearMap.id ℝ (PDE.Vec d))) x at h
  ext i j
  change (fderiv ℝ (PDE.classicalGradient (fun w => f (w - c))) x
    (PDE.basisVec i)) j = _
  rw [heq]
  rw [h.fderiv]
  rfl

end

private def movingBarrier (N : ℕ) (s rate τ : ℝ)
    (γ : ℝ → PDE.Vec d) (p : TimeVelocity d) : ℝ :=
  Real.exp (-rate * (τ - p.1)) * barrier N s (p.2 - γ p.1)

end

section
variable {d N : ℕ} (hN : 3 ≤ N)
include hN

private theorem movingBarrier_time_derivative
    s rate τ t γ (y : PDE.Vec d)
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun r => movingBarrier N s rate τ γ (r, y))
      (Real.exp (-rate * (τ - t)) *
        (rate * barrier N s (y - γ t) -
          PDE.vecDot (deriv γ t) (PDE.classicalGradient (barrier N s) (y - γ t)))) t := by
  have hcomp := (((retention_barrier_contDiff (d := d) hN s).differentiable (by norm_num)) (y - γ t)).hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt.const_sub y)
  refine (((((hasDerivAt_id t).const_sub τ).const_mul (-rate)).exp).mul hcomp).congr_deriv ?_
  simp only [id_eq, Function.comp_apply]
  rw [PDE.fderiv_apply_eq_vecDot_classicalGradient]
  unfold PDE.vecDot
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hc : (∑ i, PDE.classicalGradient (barrier N s) (y - γ t) i * deriv γ t i) =
      ∑ i, deriv γ t i * PDE.classicalGradient (barrier N s) (y - γ t) i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc]
  ring

private theorem movingBarrier_hessian
    s rate τ γ (p : TimeVelocity d) :
    scalarSpatialHessian (movingBarrier N s rate τ γ) p =
      Real.exp (-rate * (τ - p.1)) • Hess (barrier N s) (p.2 - γ p.1) := by
  have hf : ContDiff ℝ 2 (fun y => barrier N s (y - γ p.1)) :=
    (retention_barrier_contDiff hN s).comp (contDiff_id.sub contDiff_const)
  change sliceHessian (fun y => Real.exp (-rate * (τ - p.1)) *
    barrier N s (y - γ p.1)) p.2 = _
  rw [sliceHessian_const_mul _ hf.contDiffAt]
  change _ • Hess (fun y => barrier N s (y - γ p.1)) p.2 = _
  rw [hessian_translate (retention_barrier_contDiff hN s)]

end

section
variable {d : ℕ}

theorem lifted_operator_of_continuous B
    b V (p : KineticPoint d) :
    transportedForwardOperator (zIndependentCoefficient B) b
      (fun q => V (q.time, q.position)) p = scalarParabolicOperator B 0 V
        (p.time, p.position) := by
  unfold transportedForwardOperator scalarParabolicOperator kineticTimeDerivative
    diffusedHessian scalarTimeDerivative scalarSpatialHessian kineticVelocityGradient
    scalarSpatialGradient kineticPositionGradient
  simp [PDE.classicalGradient, PDE.vecDot]

theorem scalar_difference_operator_of_continuous B
    U V (p : TimeVelocity d)
    (hUt : DifferentiableAt ℝ (fun t => U (t, p.2)) p.1)
    (hVt : DifferentiableAt ℝ (fun t => V (t, p.2)) p.1)
    (hUy : ContDiffAt ℝ 2 (fun y => U (p.1, y)) p.2)
    (hVy : ContDiffAt ℝ 2 (fun y => V (p.1, y)) p.2) :
    scalarParabolicOperator B 0 (fun q => U q - V q) p =
      scalarParabolicOperator B 0 U p - scalarParabolicOperator B 0 V p := by
  have hhess : scalarSpatialHessian (fun q => U q - V q) p =
      scalarSpatialHessian U p - scalarSpatialHessian V p := by
    have heq : (fun y => U (p.1, y) - V (p.1, y)) =
        (fun y => U (p.1, y) + (-1) * V (p.1, y)) := by
      funext y
      ring
    change sliceHessian (fun y => U (p.1, y) - V (p.1, y)) p.2 = _
    rw [heq, sliceHessian_add hUy ((contDiffAt_const (c := (-1 : ℝ))).mul hVy), sliceHessian_const_mul (-1) hVy]
    simp
    rfl
  unfold scalarParabolicOperator scalarTimeDerivative
  rw [deriv_fun_sub hUt hVt, hhess]
  simp only [matrixContraction, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Pi.zero_apply, PDE.vecDot, zero_mul, Finset.sum_const_zero, add_zero]
  ring

private theorem lifted_difference_subsolution B
    U V (p : KineticPoint d)
    (hUt : DifferentiableAt ℝ (fun t => U (t, p.position)) p.time)
    (hVt : DifferentiableAt ℝ (fun t => V (t, p.position)) p.time)
    (hUy : ContDiffAt ℝ 2 (fun y => U (p.time, y)) p.position)
    (hVy : ContDiffAt ℝ 2 (fun y => V (p.time, y)) p.position)
    (hU : 0 ≤ scalarParabolicOperator B 0 U (p.time, p.position))
    (hV : scalarParabolicOperator B 0 V (p.time, p.position) = 0) :
    0 ≤ transportedForwardOperator (zIndependentCoefficient B) (fun _ => 0)
      (fun q => U (q.time, q.position) - V (q.time, q.position)) p := by
  rw [lifted_operator_of_continuous B (fun _ => 0) (fun x => U x - V x) p, scalar_difference_operator_of_continuous B U V (p.time, p.position) hUt hVt hUy hVy, hV, sub_zero]
  exact hU

end

section
variable {d N : ℕ} (hN : 3 ≤ N)
include hN

theorem comparison_at_center
    lam Lam s H ρ (hs : 0 < s) (hsρ : s < ρ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc : 0 < barrierC d N lam Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    γ (hγ : Continuous γ)
    n (r : Fin (n + 2) → ℝ) (hr : StrictMono r)
    (hγpieces : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 γ (Icc (r i.castSucc) (r i.succ)))
    (hspd : HasCurveSpeedOn H γ (r 0) (r (Fin.last (n + 1))))
    F V
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution (PDE.euclideanBall 0 ρ) γ
      (zIndependentCoefficient B) (r (Fin.last (n + 1))) F V)
    (hF : ∀ y, barrier N s (y - γ (r (Fin.last (n + 1)))) ≤ F y) :
    Real.exp (-barrierRate d N lam Lam s H * (r (Fin.last (n + 1)) - r 0)) ≤
      V (r 0, γ (r 0)) := by
  let τ := r (Fin.last (n + 1))
  let rate := barrierRate d N lam Lam s H
  let U := movingBarrier N s rate τ γ
  let W : KineticPoint d → ℝ := fun p => U (p.time, p.position) - V (p.time, p.position)
  have hρ := hs.trans hsρ
  have hopen : IsOpen (ParabolicProbe.scalarPastOpenCylinder (PDE.euclideanBall 0 ρ) γ τ) := by
    have heq : ParabolicProbe.scalarPastOpenCylinder (PDE.euclideanBall 0 ρ) γ τ =
        {p : TimeVelocity d | p.1 < τ ∧ PDE.vecNormSq (p.2 - γ p.1) < ρ ^ 2} := by
      ext p
      simp [ParabolicProbe.scalarPastOpenCylinder, Set.mem_ofPred_eq,
        mem_movingDomain_euclideanBall_iff, add_zero]
    rw [heq]
    exact (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (PDE.contDiff_vecNormSq.continuous.comp
        (continuous_snd.sub (hγ.comp continuous_fst))) continuous_const)
  have hVjet : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube (PDE.euclideanBall 0 ρ) γ (r i.castSucc) (r i.succ),
      ContDiffAt ℝ 2 V (p.time, p.position) := by
    intro i p hp
    have hmem : (p.time, p.position) ∈
        ParabolicProbe.scalarPastOpenCylinder (PDE.euclideanBall 0 ρ) γ τ := ⟨hp.1.2.trans_le (hr.monotone (Fin.le_last _)), hp.2⟩
    exact ((hV.2.2.1 _ hmem).contDiffAt (hopen.mem_nhds hmem)).of_le (by norm_num)
  have hγd : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube (PDE.euclideanBall 0 ρ) γ (r i.castSucc) (r i.succ),
      DifferentiableAt ℝ γ p.time := by
    intro i p hp
    exact ((hγpieces i p.time ⟨hp.1.1.le, hp.1.2.le⟩).contDiffAt
      (Icc_mem_nhds hp.1.1 hp.1.2)).differentiableAt (by norm_num)
  have hUjet : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube (PDE.euclideanBall 0 ρ) γ (r i.castSucc) (r i.succ),
      DifferentiableAt ℝ (fun t => U (t, p.position)) p.time ∧
      ContDiffAt ℝ 2 (fun y => U (p.time, y)) p.position := by
    intro i p hp
    refine ⟨(movingBarrier_time_derivative hN s rate τ p.time γ p.position
      (hγd i p hp)).differentiableAt, ?_⟩
    exact (contDiffAt_const (c := Real.exp (-rate * (τ - p.time)))).mul
      ((retention_barrier_contDiff hN s).contDiffAt.comp p.position
        (contDiffAt_id.sub (contDiffAt_const (c := γ p.time))))
  have hmax : ∀ p ∈ maximumClosedTube (PDE.euclideanBall 0 ρ) γ (r 0) τ, W p ≤ 0 := by
    apply movingDomain_maximumPrinciple (B := zIndependentCoefficient B)
      (drift := fun _ => 0) (Or.inl ⟨0, ρ, hρ, rfl⟩) n r hr hγ.continuousOn
    · have hUc : Continuous (fun p : KineticPoint d => U (p.time, p.position)) := by
        apply Continuous.mul
        · exact (continuous_const.mul (continuous_const.sub continuous_time)).rexp
        · exact (retention_barrier_contDiff hN s).continuous.comp
            (continuous_position.sub (hγ.comp continuous_time))
      exact hUc.continuousOn.sub (hV.2.1.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun p hp => ⟨hp.1.2, hp.2⟩))
    · exact Or.inl (fun p _ z => rfl)
    · intro i p hp
      have hj := hVjet i p hp
      exact ⟨(hUjet i p hp).1.sub ((hj.differentiableAt (by norm_num)).comp p.time (by fun_prop)), (hUjet i p hp).2.sub
        (hj.comp p.position (contDiffAt_const.prodMk contDiffAt_id)),
        differentiableAt_const (U (p.time, p.position) - V (p.time, p.position))⟩
    · intro i p hp
      exact (posDef_of_loewner_lower hlam (hB.2.2.2.2.1 p.time p.position)).posSemidef
    · intro i p hp
      have hj := hVjet i p hp
      refine lifted_difference_subsolution B U V p (hUjet i p hp).1
        ((hj.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        (hUjet i p hp).2 (hj.comp p.position (contDiffAt_const.prodMk contDiffAt_id)) ?_
          (hV.2.2.2.1 (p.time, p.position)
            ⟨hp.1.2.trans_le (hr.monotone (Fin.le_last _)), hp.2⟩)
      let p₀ := (p.time, p.position)
      have hineq := retention_barrier_drift_inequality hN lam Lam s H hs hlam hlamLam hc
        (B p₀.1 p₀.2) (hB.2.2.2.1 p₀.1 p₀.2) (hB.2.2.2.2.1 p₀.1 p₀.2)
        (hB.2.2.2.2.2 p₀.1 p₀.2) (deriv γ p₀.1) (p₀.2 - γ p₀.1)
          (hspd p.time ⟨(hr.monotone (Fin.zero_le _)).trans_lt hp.1.1, hp.1.2.trans_le (hr.monotone (Fin.le_last _))⟩ (hγd i p hp))
      unfold scalarParabolicOperator scalarTimeDerivative
      rw [(movingBarrier_time_derivative hN s (barrierRate d N lam Lam s H)
        τ p₀.1 γ p₀.2 (hγd i p hp)).deriv, movingBarrier_hessian hN, matrixContraction_smul_right]
      simp only [Pi.zero_apply, PDE.vecDot, zero_mul, Finset.sum_const_zero, add_zero]
      have he : 0 ≤ Real.exp (-barrierRate d N lam Lam s H * (τ - p₀.1)) := (Real.exp_pos _).le
      convert mul_nonneg he (sub_nonneg.mpr hineq) using 1
      unfold PDE.vecDot
      ring

    · intro p hp hpt
      change U (p.time, p.position) - V (p.time, p.position) ≤ 0
      rw [hV.2.2.2.2.1 _
        ⟨hpt, by simpa [hpt] using hp.2⟩]
      dsimp [U, movingBarrier]
      aesop
    · intro p hp hlat
      have hv0 : V (p.time, p.position) = 0 := hV.2.2.2.2.2 _ ⟨hp.1.2, hlat⟩
      have hsq := vecNormSq_eq_of_mem_frontier_movingDomain hlat
      simp only [add_zero] at hsq
      have hψ := (retention_polynomial_barrier hN s hs).2.2.2.2 _ (by
        change ¬ PDE.vecNormSq (p.position - γ p.time - 0) < s ^ 2
        rw [sub_zero, hsq]
        nlinarith)
      change U (p.time, p.position) - V (p.time, p.position) ≤ 0
      simp [U, movingBarrier, hψ.1, hv0]
  have hmem : ⟨r 0, γ (r 0), 0⟩ ∈
      maximumClosedTube (PDE.euclideanBall 0 ρ) γ (r 0) τ := by
    refine ⟨⟨le_rfl, hr.monotone (Fin.zero_le _)⟩, subset_closure ?_⟩
    rw [mem_movingDomain_euclideanBall_iff]
    simpa [PDE.vecNormSq, PDE.vecDot] using sq_pos_of_pos hρ
  have h := hmax _ hmem
  dsimp [W, U, movingBarrier] at h
  rw [sub_self, (retention_polynomial_barrier (d := d) hN s hs).2.2.1, mul_one] at h
  exact sub_nonpos.mp h

/-- The stationary scalar retention barrier gives the normalized mass-floor rate. -/
theorem minorant_scalar_barrier_floor
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hc : 0 < barrierC d N lam Lam) (B : CoefficientField d)
    (hB : IsSectionTwoCoefficient lam Lam B)
    F V
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution (PDE.euclideanBall 0 4)
      stationary (zIndependentCoefficient B) 0 F V)
    (hF : ∀ y, barrier N 3 y ≤ F y) :
    Real.exp (-(2 * N * d * Lam) / 9) ≤ V (-1, 0) := by
  let r : Fin (0 + 2) → ℝ := ![-1, 0]
  have hr : StrictMono r := by
    intro i j hij
    have hi : i = 0 := by apply Fin.ext; change i.val = 0; omega
    have hj : j = 1 := by apply Fin.ext; change j.val = 1; omega
    subst i j
    norm_num [r]
  have h := comparison_at_center hN lam Lam 3 0 4 (by norm_num) (by norm_num)
    hlam hlamLam hc B hB stationary continuous_const 0 r hr (fun _ => contDiffOn_const) (by
      intro t _ _
      change PDE.vecEuclideanNorm (deriv (fun _ => 0) t) ≤ 0
      simp [PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot]) F V hV
    (by simpa [stationary] using hF)
  change Real.exp (-barrierRate d N lam Lam 3 0 * (0 - (-1))) ≤ V (-1, 0) at h
  norm_num [barrierRate, neg_div] at h ⊢
  exact h

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
