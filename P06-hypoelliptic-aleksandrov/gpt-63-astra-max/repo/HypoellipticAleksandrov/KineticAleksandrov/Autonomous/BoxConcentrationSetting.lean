module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMassInfinite
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.BarrierFunctionSpaceLinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Canonical full-space autonomous evolution

The full-coefficient existence theorem is applied to physical position dependence.
The diffused coordinate is velocity and the transported coordinate is position.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-- The literal full velocity domain. -/
def autonomousWholeDomain : Set (PDE.Vec 1) := univ

/-- The full velocity domain is an admissible evolution domain. -/
theorem autonomousWholeDomain_admissible : IsAdmissibleEvolutionDomain autonomousWholeDomain :=
  Or.inl rfl

/-- The full velocity domain is Borel. -/
theorem autonomousWholeDomain_measurable : MeasurableSet autonomousWholeDomain :=
  measurableSet_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible

/-- A pair of operator and kernel families on the stationary full domain. -/
abbrev FullSpaceEvolution :=
  TerminalOperatorFamily autonomousWholeDomain (fun _ => 0) ×
    MovingFiberKernel autonomousWholeDomain (fun _ => 0)

section
variable {lam Lam : ℝ}

/-- The autonomous realization, with the physical position and velocity correctly exchanged. -/
def IsFullSpaceEvolution (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) : Prop :=
  RealizesTerminalEvolution autonomousWholeDomain (fun _ => 0) autonomousWholeDomain_measurable
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2

/-- Uniqueness holds for every realizing pair, rather than for a selected construction. -/
theorem fullSpaceEvolution_unique (A : SmoothAutonomous lam Lam)
    E E'
    (hE : IsFullSpaceEvolution A E) (hE' : IsFullSpaceEvolution A E') : E = E' := by
  obtain ⟨hS, hK⟩ := terminalEvolution_unique autonomousWholeDomain (fun _ => 0)
    autonomousWholeDomain_admissible (evolutionCoefficient A.a) (identityDrift 1)
    E.1 E'.1 E.2 E'.2 hE hE'
  exact Prod.ext hS hK

/-- Existence and uniqueness precede the definition of a canonical full-space family. -/
theorem existsUnique_fullSpaceEvolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) :
    ∃! E, IsFullSpaceEvolution A E := by
  obtain ⟨E, hE⟩ : ∃ E, IsFullSpaceEvolution A E := by
    obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
      exists_terminalEvolution_of_classical 1 (by omega) lam Lam 1 1
        hlam hLam one_pos le_rfl autonomousWholeDomain (fun _ => 0)
        (evolutionCoefficient A.a) (identityDrift 1) autonomousWholeDomain_admissible
        (zeroCurve_piecewiseC1 1) (evolutionCoefficient_smooth A)
        (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
        (identityDrift_smooth 1) (identityDrift_bounds 1).1 (identityDrift_bounds 1).2
    exact ⟨(S, K), hc, hi, he, hcomp⟩
  exact ⟨E, hE, fun E' hE' => fullSpaceEvolution_unique A E' E hE' hE⟩

/-- The canonical pair is chosen solely from its proved unique characterization. -/
def fullSpaceEvolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) : FullSpaceEvolution :=
  (existsUnique_fullSpaceEvolution hlam hLam A).exists.choose

/-- The canonical pair realizes precisely the autonomous operator on the whole space. -/
theorem fullSpaceEvolution_spec hlam hLam
    (A : SmoothAutonomous lam Lam) :
    IsFullSpaceEvolution A (fullSpaceEvolution hlam hLam A) :=
  (existsUnique_fullSpaceEvolution hlam hLam A).exists.choose_spec

end

open HypoellipticAleksandrov.Parabolic

/-! # Compact terminal cutoffs and the classical constant full-space solution -/

/-- A compact scalar cutoff in the diffused coordinate. -/
def conservationVelocityDatum (N : ℕ) : BoundedBorel (PDE.Vec 1) :=
  ⟨zCutoffN 1 N, (contDiff_zCutoffN 1 N).continuous.measurable,
    ⟨1, zero_le_one, fun v => by
      rw [abs_of_nonneg (zCutoffN_mem_Icc 1 N v).1]
      exact (zCutoffN_mem_Icc 1 N v).2⟩⟩

/-- Cut off both velocity and position for the constant terminal datum. -/
def conservationDatum (N : ℕ) : BoundedBorel (EvolutionAmbientState 1) :=
  cutoffDatum (conservationVelocityDatum N) N

/-- Conservation cutoffs take values in the unit interval. -/
theorem conservationDatum_bounds N x :
    0 ≤ conservationDatum N x ∧ conservationDatum N x ≤ 1 :=
      ⟨mul_nonneg (zCutoffN_mem_Icc 1 N x.1).1 (zCutoffN_mem_Icc 1 N x.2).1,
        (mul_le_mul (zCutoffN_mem_Icc 1 N x.1).2 (zCutoffN_mem_Icc 1 N x.2).2
          (zCutoffN_mem_Icc 1 N x.2).1 zero_le_one).trans (by norm_num)⟩

/-- The cutoffs are admitted compact terminal data on the full domain. -/
theorem conservationDatum_smoothCompact N τ :
    IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) τ
      (conservationDatum N) := by
  apply cutoffDatum_isSmoothCompact
  refine ⟨contDiff_zCutoffN 1 N, hasCompactSupport_zCutoffN 1 N, ?_⟩
  intro v _
  change v ∈ movingDomain (wholeSpace 1) (fun _ => 0) τ
  rw [movingDomain_wholeSpace]
  trivial

/-- The terminal deficit has a vanishing quadratic-tail bound. -/
theorem conservationDatum_deficit N x :
    1 - conservationDatum N x ≤ ((N : ℝ) + 1)⁻¹ ^ 2 *
      (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) := by
  have hR : 0 < (N : ℝ) + 1 := by positivity
  have hx1 := PDE.vecNormSq_nonneg x.1
  have hx2 := PDE.vecNormSq_nonneg x.2
  by_cases hy : ‖x.1‖ ≤ (N : ℝ) + 1
  · by_cases hz : ‖x.2‖ ≤ (N : ℝ) + 1
    · change 1 - zCutoffN 1 N x.1 * zCutoffN 1 N x.2 ≤ _
      rw [zCutoffN_eq_one hy, zCutoffN_eq_one hz]
      norm_num only [one_mul, sub_self]
      positivity
    · have hs := sq_lt_vecNormSq_of_lt_norm hR.le (lt_of_not_ge hz)
      apply (sub_le_self _ (conservationDatum_bounds N x).1).trans
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hR)]
      linarith
  · have hs := sq_lt_vecNormSq_of_lt_norm hR.le (lt_of_not_ge hy)
    apply (sub_le_self _ (conservationDatum_bounds N x).1).trans
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hR)]
    linarith

open Filter
open scoped Topology ENNReal

/-! # Mass conservation for every realizing full-space autonomous kernel

The constant classical solution is compared with actual compact terminal solutions.
The quadratic-tail coefficient tends to zero, forcing the sub-Markov mass to equal one.
-/

/-- The supplied whole-space kernel conserves mass for every ordered query. -/
theorem fullspace_mass_one {lam Lam} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) E (hE : IsFullSpaceEvolution A E)
    q : E.2.master q univ = 1 := by
  let σ := q.1.1
  let τ := q.1.2.1
  let p : Point := ⟨σ, q.1.2.2.1, q.1.2.2.2⟩
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C, _hC0, hcmp⟩ := classical_sub_le_growthBarrier
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
  have hbd (N : ℕ) : 1 - (E.2.master q univ).toReal ≤
      ((N : ℝ) + 1)⁻¹ ^ 2 * growthBarrier C τ p := by
    obtain ⟨u, hu, hrep, _huniq⟩ := hE.1 τ (conservationDatum N)
      (conservationDatum_smoothCompact N τ)
    have hc := hcmp τ (BoundedBorel.const 1) (conservationDatum N) (fun _ => 1) u
      (((N : ℝ) + 1)⁻¹ ^ 2) (sq_nonneg _)
      (by
        refine ⟨⟨|1|, abs_nonneg 1, fun _ _ => le_rfl⟩, continuousOn_const,
          contDiffOn_const, ?_, fun _ _ => rfl, ?_⟩
        · intro p _
          rw [← viscousTransportedOperator_zero, viscousTransportedOperator_const]
        · intro p hp
          have h := hp.2
          change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at h
          rw [movingDomain_wholeSpace, frontier_univ] at h
          exact False.elim h) hu
      (fun x _ => conservationDatum_deficit N x) p ⟨q.2.1, subset_closure q.2.2.1⟩
    let state : EvolutionState autonomousWholeDomain (fun _ => 0) σ :=
      ⟨q.1.2.2, q.2.2⟩
    have hr := hrep σ q.2.1 state
    have hi := hE.2.1 σ τ q.2.1 state (terminalStateDatum (conservationDatum N))
    have he := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
      σ τ q.2.1 state (conservationDatum N) (conservationDatum N).measurable
    have huq : u p = ∫ x, conservationDatum N x ∂E.2.master q :=
      hr.trans (hi.trans he.symm)
    have hmass := by
      have hint : Integrable (conservationDatum N) (E.2.master q) := by
        apply Integrable.mono' (integrable_const 1) (conservationDatum
          N).measurable.aestronglyMeasurable
        filter_upwards with x
        rw [Real.norm_of_nonneg (conservationDatum_bounds N x).1]
        exact (conservationDatum_bounds N x).2
      simpa [integral_const, smul_eq_mul, mul_one, Measure.real] using
        integral_mono hint (integrable_const (1 : ℝ))
          (fun x => (conservationDatum_bounds N x).2)
    linarith
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul_const (growthBarrier C τ p)
  have hzero : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ ^ 2 * growthBarrier C τ p)
      atTop (𝓝 0) := by
    simpa using ht
  have hle : 1 ≤ (E.2.master q univ).toReal := by
    have hz := ge_of_tendsto hzero (Filter.Eventually.of_forall hbd)
    linarith
  apply le_antisymm (E.2.mass_le_one q)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (E.2.master q) univ),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hle

/-! # Compact approximation of arbitrary bounded smooth full-space data -/

/-- Multiply a bounded datum by the actual compact cutoff in both physical coordinates. -/
def boundedConservationDatum (F : BoundedBorel (EvolutionAmbientState 1)) (N : ℕ) :
    BoundedBorel (EvolutionAmbientState 1) := by
  refine ⟨fun x => F x * conservationDatum N x,
    F.measurable.mul (conservationDatum N).measurable, ?_⟩
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  refine ⟨C, hC0, ?_⟩
  intro x
  rw [abs_mul, abs_of_nonneg (conservationDatum_bounds N x).1]
  exact (mul_le_mul_of_nonneg_left (conservationDatum_bounds N x).2
    (abs_nonneg _)).trans (by simpa using hC x)

/-- The compact approximation has the same absolute bound as its terminal datum. -/
theorem boundedConservationDatum_bound F
    {C} (hC : ∀ x, |F x| ≤ C) N x :
    |boundedConservationDatum F N x| ≤ C := by
  change |F x * conservationDatum N x| ≤ C
  rw [abs_mul, abs_of_nonneg (conservationDatum_bounds N x).1]
  exact (mul_le_mul_of_nonneg_left (conservationDatum_bounds N x).2
    (abs_nonneg _)).trans (by simpa using hC x)

section
variable (F : BoundedBorel (EvolutionAmbientState 1)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
include hC0 hC

/-- The approximation error is controlled by a vanishing quadratic coefficient. -/
theorem boundedConservationDatum_error
    N x :
    |F x - boundedConservationDatum F N x| ≤ C / (N + 1) ^ 2 *
      (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) := by
  change |F x - F x * conservationDatum N x| ≤ _
  rw [← mul_one_sub, abs_mul, abs_of_nonneg
    (sub_nonneg.mpr (conservationDatum_bounds N x).2)]
  have h := mul_le_mul (hC x) (conservationDatum_deficit N x)
    (sub_nonneg.mpr (conservationDatum_bounds N x).2) hC0
  convert h using 1
  simp
  ring

/-- Ordered compact approximations satisfy the quadratic Cauchy estimate. -/
theorem boundedConservationDatum_sub
    {N M} (hNM : N ≤ M) x :
    |boundedConservationDatum F M x - boundedConservationDatum F N x| ≤
      (2 * C) / (N + 1) ^ 2 *
        (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) := by
  have hN := boundedConservationDatum_error F hC0 hC N x
  have hM := boundedConservationDatum_error F hC0 hC M x
  have hden : ((N : ℝ) + 1) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
    have hn : (N : ℝ) ≤ M := by exact_mod_cast hNM
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M]
  have hR : 0 ≤ 1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2 := by
    linarith [PDE.vecNormSq_nonneg x.1, PDE.vecNormSq_nonneg x.2]
  have hle := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hC0 (by positivity : 0 < ((N : ℝ) + 1) ^ 2) hden) hR
  have ht := abs_sub_le (boundedConservationDatum F M x) (F x)
    (boundedConservationDatum F N x)
  rw [abs_sub_comm (boundedConservationDatum F M x) (F x)] at ht
  have he : (2 * C) / ((N : ℝ) + 1) ^ 2 = 2 * (C / ((N : ℝ) + 1) ^ 2) := by ring
  rw [he]
  linarith

end

open Evolution
open scoped MatrixOrder

/-! # Classical regularity of the bounded full-space cutoff limit -/

/-- The cutoff limit for arbitrary bounded full-space terminal data is an actual classical
solution. Its compact approximating solutions are supplied by the realization. -/
theorem exists_bounded_fullspace_classical_limit
    {lam Lam} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam)
    τ F C (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (u : ℕ → KineticPoint 1 → ℝ)
    (hu : ∀ N, IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) τ (boundedConservationDatum F N) (u N))
    (hbd : ∀ N, ∀ p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ, |u N p| ≤
      C) :
    ∃ V,
      (∀ p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ, Tendsto (fun N => u
        N p) atTop (𝓝 (V p))) ∧
      IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0) (evolutionCoefficient A.a)
        (identityDrift 1) τ F V := by
  let : SecondCountableTopology (KineticPoint 1) :=
    (KineticPoint.homeomorphProd 1).isEmbedding.secondCountableTopology
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible
  let S := evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ
  let U := evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) τ
  have hU : IsOpen U := isOpen_evolutionPastOpenCylinder hΩo continuous_const τ
  have hUS : U ⊆ S := fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  obtain ⟨Ct, _hCt0, hCt⟩ := classical_sub_le_growthBarrier hΩo continuous_const hlam
    (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
  -- tail bound
  have hTail : ∀ N M, N ≤ M → ∀ p ∈ S,
      |u M p - u N p| ≤ 2 * C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N M hNM p hp
    have hc : 0 ≤ 2 * C / ((N : ℝ) + 1) ^ 2 := by positivity
    have h1 := hCt τ (boundedConservationDatum F M) (boundedConservationDatum F N) (u M) (u N) _
      hc (hu M) (hu N)
      (fun x _ => (le_abs_self _).trans (boundedConservationDatum_sub F hC0 hC hNM x)) p hp
    have h2 := hCt τ (boundedConservationDatum F N) (boundedConservationDatum F M) (u N) (u M) _
      hc (hu N) (hu M)
      (fun x _ => (le_abs_self _).trans (by
          rw [abs_sub_comm]
          exact boundedConservationDatum_sub F hC0 hC hNM x)) p hp
    rw [abs_le]
    constructor <;> linarith
  have hlimex := fun p hp =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_quadratic_tail (fun N M hNM => by
        have := hTail N M hNM p hp
        rwa [div_mul_eq_mul_div] at this))
  let V := fun p => limUnder atTop (u · p)
  have hV := fun p hp =>
    tendsto_nhds_limUnder (hlimex p hp)
  -- the limit is bounded and satisfies the tail bound
  have hVbd := fun p hp =>
    le_of_tendsto' (hV p hp).abs (hbd · p hp)
  have hVtail : ∀ N, ∀ p ∈ S,
      |V p - u N p| ≤ 2 * C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N p hp
    refine le_of_tendsto ((hV p hp).sub_const (u N p) |>.abs) ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hTail N M hM p hp
  -- continuity on the closed cylinder
  have hcont : ContinuousOn V S := by
    have hloc : TendstoLocallyUniformlyOn u V atTop S := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      refine ⟨S ∩ {q | growthBarrier Ct τ q < growthBarrier Ct τ x + 1}, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((continuous_growthBarrier Ct τ).continuousAt.eventually_lt continuousAt_const
            (lt_add_one _) |>.mono fun q hq => hq))
      · filter_upwards [(tendsto_quadratic_tail (2 * C * (growthBarrier Ct τ x + 1))).eventually (gt_mem_nhds hε)] with N hN y hy
        rw [Real.dist_eq]
        have h1 := hVtail N y hy.1
        have h2 : 2 * C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ y ≤
            2 * C * (growthBarrier Ct τ x + 1) / ((N : ℝ) + 1) ^ 2 := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hy.2.le (by positivity : 0 ≤ 2 * C)
        linarith
    exact hloc.continuousOn (Eventually.of_forall fun N => (hu N).2.1).frequently
  -- terminal and lateral values
  have hweak : IsKineticWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U V
    (fun _ => 0) := by
    refine weak_transport_equation_of_vanishing_viscosity 1 (by omega) lam Lam 1 1 hlam hlamLam
      one_pos le_rfl
      autonomousWholeDomain (fun _ => 0) (evolutionCoefficient A.a) (identityDrift 1)
        autonomousWholeDomain_admissible (zeroCurve_piecewiseC1 1)
      (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
      (evolutionCoefficient_bounds A) (identityDrift_smooth 1) (identityDrift_bounds 1).1
        (identityDrift_bounds 1).2 τ
      (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds u V C hC0 ?_ ?_ ?_ ?_ ?_
    · intro N
      exact classical_viscous_terminalSolution_isWeak hΩo continuous_const
        (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a) (identityDrift_smooth
        1)
        ((isClassicalViscousTerminalSolution_zero_iff autonomousWholeDomain (fun _ => 0)
          (evolutionCoefficient A.a) (identityDrift 1) τ _ _).2 (hu N))
    · intro N
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hbd N p (hUS hp)
    · exact (hcont.mono hUS).aestronglyMeasurable hU.measurableSet
    · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hVbd p (hUS hp)
    · intro ψ hψ
      refine tendsto_integral_of_dominated_convergence (C * |ψ ·|) ?_ ?_ ?_ ?_
      · intro N
        exact (((hu N).2.1.mono hUS).aestronglyMeasurable hU.measurableSet).mul
          hψ.aestronglyMeasurable
      · exact hψ.norm.const_mul C
      · intro N
        filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd N p (hUS hp)) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        exact (hV p (hUS hp)).mul_const _
  obtain ⟨V', hV', hrep⟩ := exists_smooth_kinetic_representative hlam
    (evolutionCoefficient_smooth A) (evolutionCoefficient_bounds A)
    (identityDrift_smooth 1) one_pos (identityDrift_bounds 1).2 U hU V hweak
  have hVsmooth := hV'.congr fun x hx => (eqOn_of_ae_eq_of_continuousOn_kinetic hU
        ((hcont.mono hUS).comp (evolutionHomeomorph 1).continuous.continuousOn (fun x hx => hx)) hV'.continuousOn hrep) hx
  refine ⟨V, hV, ⟨C, hC0, hVbd⟩, hcont, ?_, ?_, ?_, ?_⟩
  · rw [evolutionPastInteriorRaw_eq_image]
    exact contDiffOn_comp_evolutionHomeomorph_iff.mp hVsmooth
  · exact transportedForwardOperator_eq_zero_of_smooth_weak (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hU
      hweak hVsmooth (Filter.EventuallyEq.refl _ _)
  · intro p hp
    refine tendsto_nhds_unique (hV p ⟨hp.1.le, hp.1 ▸ hp.2⟩) ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max ‖p.position‖ ‖p.velocity‖)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hn : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have hy : ‖p.position‖ ≤ (N : ℝ) + 1 := by
      have := le_max_left ‖p.position‖ ‖p.velocity‖; linarith
    have hz : ‖p.velocity‖ ≤ (N : ℝ) + 1 := by
      have := le_max_right ‖p.position‖ ‖p.velocity‖; linarith
    rw [(hu N).2.2.2.2.1 p hp]
    change _ =
      F (p.position, p.velocity) *
        (zCutoffN 1 N p.position * zCutoffN 1 N p.velocity)
    rw [zCutoffN_eq_one hy, zCutoffN_eq_one hz, mul_one, mul_one]
  · intro p hp
    refine tendsto_nhds_unique (hV p ⟨hp.1, frontier_subset_closure hp.2⟩) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    exact ((hu N).2.2.2.2.2 p hp).symm

/-! # Time translation of the autonomous classical equation -/

/-- Translate time while keeping physical position and velocity fixed. -/
def autonomousTimeShift (h : ℝ) (p : KineticPoint 1) : KineticPoint 1 :=
  ⟨p.time + h, p.position, p.velocity⟩

/-- The forward autonomous operator commutes with time translation. -/
theorem autonomous_operator_timeShift a h
    u p :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (fun q => u (autonomousTimeShift h q)) p =
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1) u
      (autonomousTimeShift h p) := by
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply]
  have ht : kineticTimeDerivative (fun q => u (autonomousTimeShift h q)) p =
      kineticTimeDerivative u (autonomousTimeShift h p) :=
    deriv_comp_add_const (u ⟨·, p.position, p.velocity⟩) h p.time
  rw [ht]
  rfl

/-! # Time autonomy of the full-space kernel

Time translation is proved on classical solutions and then transferred by smooth tests.
-/

/-- Full-space state membership has no spatial restriction. -/
theorem autonomous_stateSet t :
    evolutionStateSet autonomousWholeDomain (fun _ => 0) t = univ := by
  change movingDomain (wholeSpace 1) (fun _ => 0) t ×ˢ univ = univ
  rw [movingDomain_wholeSpace, univ_prod_univ]

/-- An ordered query after translating both times by the same amount. -/
def autonomousQueryShift (h : ℝ)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) :
    EvolutionQuery autonomousWholeDomain (fun _ => 0) :=
  ⟨(q.1.1 + h, q.1.2.1 + h, q.1.2.2),
    by linarith [q.2.1], by rw [autonomous_stateSet]; trivial⟩

/-- Time translation leaves the entire full-space terminal measure unchanged. -/
theorem fullspace_kernel_timeShift {lam Lam} (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E) h
    q :
    E.2.master (autonomousQueryShift h q) = E.2.master q := by
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (E.2.master (autonomousQueryShift h q)) :=
    ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  apply measure_eq_of_smooth_integral_eq isOpen_univ (by simp) (by simp)
  intro φ hφ hφc _hφU hφr
  let F := smoothTestDatum φ hφ hφr
  have hF (τ : ℝ) :
      IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) τ F :=
    ⟨hφ, hφc, by rw [autonomous_stateSet]; exact subset_univ _⟩
  obtain ⟨u, hu, hru, _⟩ := hE.1 (q.1.2.1 + h) F (hF _)
  obtain ⟨v, hv, hrv, hvuniq⟩ := hE.1 q.1.2.1 F (hF _)
  have hp : (⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ : KineticPoint 1) ∈
      evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) q.1.2.1 :=
    ⟨q.2.1, subset_closure q.2.2.1⟩
  let p : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
    ⟨q.1.2.2, q.2.2⟩
  let ph : EvolutionState autonomousWholeDomain (fun _ => 0) (q.1.1 + h) :=
    ⟨q.1.2.2, by rw [autonomous_stateSet]; trivial⟩
  have hrep (σ τ : ℝ) hστ
      s :=
    (hE.2.1 σ τ hστ s (terminalStateDatum F)).trans
      (integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
        σ τ hστ s F F.measurable).symm
  have h1 := (hru (q.1.1 + h) (autonomousQueryShift h q).2.1 ph).trans
    (hrep _ _ _ ph)
  have fullspace_classical_timeShift :
    IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
    (evolutionCoefficient A.a) (identityDrift 1) q.1.2.1 F
    (fun p => u (autonomousTimeShift h p)) := by
    have hd (t : ℝ) : movingDomain autonomousWholeDomain (fun _ => 0) t = univ :=
      movingDomain_wholeSpace 1 t
    have hclosed (p : KineticPoint 1)
        (hp : p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) q.1.2.1) :
        autonomousTimeShift h p ∈
          evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) (q.1.2.1 + h) :=
      ⟨by change p.time + h ≤ _; linarith [hp.1], by rw [hd, closure_univ]; trivial⟩
    obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, _⟩ := hu
    refine ⟨⟨C, hC0, fun p hp => hC _ (hclosed p hp)⟩,
      hc.comp (KineticPoint.continuous_mk (continuous_time.add continuous_const)
          continuous_position continuous_velocity).continuousOn hclosed, ?_, ?_, ?_, ?_⟩
    · exact hs.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun q hq => ⟨by linarith [hq.1], by rw [hd]; trivial⟩)
    · intro p hp
      rw [autonomous_operator_timeShift]
      exact hop _ ⟨by change p.time + h < _; linarith [hp.1], by rw [hd]; trivial⟩
    · intro p hp
      exact ht _ ⟨congrArg (fun r : ℝ => r + h) hp.1,
        by rw [hd, closure_univ]; trivial⟩
    · intro p hp
      have hf := hp.2
      rw [hd, frontier_univ] at hf
      exact False.elim hf
  exact h1.symm.trans ((hvuniq _ (fullspace_classical_timeShift) hp).trans ((hrv q.1.1 q.2.1 p).trans (hrep _ _ _ p)))

/-! # Classical full-space kernel representation for bounded smooth terminal data -/

/-- Every bounded smooth datum has a classical solution represented by the supplied kernel. -/
theorem fullspace_bounded_smooth_solution {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    τ (F : BoundedBorel (EvolutionAmbientState 1))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ u,
      IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
        (evolutionCoefficient A.a) (identityDrift 1) τ F u ∧
      ∀ q, q.1.2.1 = τ →
        u ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ = ∫ x, F x ∂E.2.master q := by
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  choose v hv hvr _ using fun N =>
    hE.1 τ (boundedConservationDatum F N) (by
        have hc := conservationDatum_smoothCompact N τ
        refine ⟨hF.mul hc.1, hc.2.1.mul_left, ?_⟩
        exact tsupport_mul_subset_right.trans hc.2.2)
  obtain ⟨u, hulim, hu⟩ := exists_bounded_fullspace_classical_limit hlam hLam A
    τ F C hC0 hC v hv (fun N => classical_abs_le_const
      (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
      continuous_const hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
      le_rfl zero_le_one
      ((isClassicalViscousTerminalSolution_zero_iff _ _ _ _ _ _ _).2 (hv N))
      (boundedConservationDatum_bound F hC N))
  refine ⟨u, hu, ?_⟩
  intro q hqτ
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  have ht : Tendsto (∫ x, boundedConservationDatum F · x ∂E.2.master q)
      atTop (𝓝 (∫ x, F x ∂E.2.master q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (boundedConservationDatum F N).measurable.aestronglyMeasurable)
      (integrable_const C) (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact boundedConservationDatum_bound F hC N x
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max ‖x.1‖ ‖x.2‖)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hn : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      change F x = F x * (zCutoffN 1 N x.1 * zCutoffN 1 N x.2)
      have hy : ‖x.1‖ ≤ (N : ℝ) + 1 := by
        have := le_max_left ‖x.1‖ ‖x.2‖; linarith
      have hz : ‖x.2‖ ≤ (N : ℝ) + 1 := by
        have := le_max_right ‖x.1‖ ‖x.2‖; linarith
      rw [zCutoffN_eq_one hy, zCutoffN_eq_one hz, mul_one, mul_one]
  exact tendsto_nhds_unique ((hulim ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ ⟨hqτ ▸ q.2.1, subset_closure q.2.2.1⟩).congr (fun N => by
    let s : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
      ⟨q.1.2.2, q.2.2⟩
    have hr := hvr N q.1.1 (hqτ ▸ q.2.1) s
    have hi := hE.2.1 q.1.1 τ (hqτ ▸ q.2.1) s
      (terminalStateDatum (boundedConservationDatum F N))
    have hm := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
      q.1.1 τ (hqτ ▸ q.2.1) s (boundedConservationDatum F N)
      (boundedConservationDatum F N).measurable
    subst τ
    exact hr.trans (hi.trans hm.symm))) ht

/-! # Physical-coordinate generator of the full-space autonomous action -/

/-- Exchange position and velocity, and reverse terminal time into elapsed time. -/
def autonomousReversal (p : Point) : Point := ⟨-p.time, p.velocity, p.position⟩

/-- The generator equation uses positive transport and diffusion on its right side. -/
def autonomousGeneratorResidual (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) : ℝ :=
  kineticTimeDerivative u p - p.velocity 0 * kineticPositionGradient u p 0 -
    a (p.position 0) (p.velocity 0) * kineticVelocityHessian u p 0 0

/-- Reflect physical position without changing elapsed time or velocity. -/
def autonomousPositionReflection (p : Point) : Point :=
  ⟨p.time, -p.position, p.velocity⟩

/-- Position reflection converts the generator equation to the source PDE convention. -/
theorem autonomous_generator_positionReflection a
    u (p : Point) :
    autonomousScalarOperator (reflectedAutonomous a) (u ∘ autonomousPositionReflection) p =
      autonomousGeneratorResidual a u (autonomousPositionReflection p) := by
  have hg : kineticPositionGradient (u ∘ autonomousPositionReflection) p =
      -kineticPositionGradient u (autonomousPositionReflection p) := by
    ext i
    let f := fun x => u ⟨p.time, x, p.velocity⟩
    let e := ContinuousLinearEquiv.neg ℝ (M := PDE.Vec 1)
    change (fderiv ℝ (f ∘ e) p.position) (PDE.basisVec i) =
      -(fderiv ℝ f (-p.position)) (PDE.basisVec i)
    rw [e.comp_right_fderiv]
    simp [e]
  rw [autonomousScalarOperator, autonomousGeneratorResidual, hg]
  change kineticTimeDerivative u (autonomousPositionReflection p) +
      p.velocity 0 * (-kineticPositionGradient u (autonomousPositionReflection p) 0) -
      a (-p.position 0) (p.velocity 0) *
        kineticVelocityHessian u (autonomousPositionReflection p) 0 0 = _
  dsimp [autonomousPositionReflection]
  ring

/-- The time and coordinate exchange gives the source generator with its literal sign. -/
theorem autonomous_generator_reversal a u p :
    autonomousGeneratorResidual a (u ∘ autonomousReversal) p =
      -transportedForwardOperator (evolutionCoefficient a) (identityDrift 1) u
        (autonomousReversal p) := by
  rw [autonomousGeneratorResidual, transportedForwardOperator_apply]
  have ht : kineticTimeDerivative (u ∘ autonomousReversal) p =
      -kineticTimeDerivative u (autonomousReversal p) :=
    deriv_comp_neg (u ⟨·, p.velocity, p.position⟩) p.time
  rw [ht]
  simp only [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt,
    evolutionCoefficient, PDE.vecDot, identityDrift]
  change -kineticTimeDerivative u (autonomousReversal p) -
      p.velocity 0 * kineticVelocityGradient u (autonomousReversal p) 0 -
      a (p.position 0) (p.velocity 0) * diffusedHessian u (autonomousReversal p) 0 0 = _
  dsimp only [autonomousReversal, id_eq]
  ring

/-- Physical terminal data use position first, velocity second. -/
def physicalTerminalDatum (F : BoundedBorel (EvolutionAmbientState 1)) :
    BoundedBorel (EvolutionAmbientState 1) :=
  F.pullback Prod.swap measurable_swap

/-! # The literal physical full-space action and its generator equation -/

/-- Elapsed-time kernel action, with physical state order `(X,v)`. -/
def fullSpaceAction (E : FullSpaceEvolution) (F : BoundedBorel (EvolutionAmbientState 1))
    (p : Point) : ℝ :=
  if hp : 0 ≤ p.time then
    ∫ x, F (x.2, x.1) ∂E.2.master
      (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position)
  else F (p.position, p.velocity)

/-- The definition agrees exactly with the source kernel formula at times `0,t`. -/
theorem fullSpaceAction_eq_zeroTime {lam Lam} (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    F p hp :
    fullSpaceAction E F p = ∫ x, F (x.2, x.1) ∂E.2.master
      (wholeSpaceQuery 0 p.time hp p.velocity p.position) := by
  rw [fullSpaceAction, dite_eq_left hp]
  have hk := fullspace_kernel_timeShift A E hE p.time
    (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position)
  have hq : autonomousQueryShift p.time
      (wholeSpaceQuery (-p.time) 0 (neg_nonpos.mpr hp) p.velocity p.position) =
      wholeSpaceQuery 0 p.time hp p.velocity p.position := by
    apply Subtype.ext
    dsimp [autonomousQueryShift, wholeSpaceQuery]
    congr 1 <;> ring
  rw [hq] at hk
  exact congrArg (∫ x, F (x.2, x.1) ∂·) hk.symm

/-! # The full-space autonomous semigroup on every bounded Borel function -/

/-- Insert an ambient state into the unrestricted full-space fiber. -/
def fullspaceState (t : ℝ) (x : EvolutionAmbientState 1) :
    EvolutionState autonomousWholeDomain (fun _ => 0) t :=
  ⟨x, by rw [autonomous_stateSet]; trivial⟩

/-- State insertion is measurable. -/
theorem measurable_fullspaceState t : Measurable (fullspaceState t) :=
  measurable_id.subtype_mk

/-- The autonomous full-space operator at a nonnegative elapsed time. -/
def fullSpaceSemigroup (E : FullSpaceEvolution) (t : NNReal) :
    BoundedBorel (EvolutionState autonomousWholeDomain (fun _ => 0) 0) →ₗ[ℝ]
      BoundedBorel (EvolutionState autonomousWholeDomain (fun _ => 0) 0) :=
  E.1 0 t t.coe_nonneg

/-! # The bounded Borel semigroup in physical position-velocity order -/

/-- The coordinate exchange is an actual linear equivalence of bounded Borel carriers. -/
def physicalBorelEquiv : BoundedBorel (EvolutionAmbientState 1) ≃ₗ[ℝ]
    BoundedBorel (EvolutionState autonomousWholeDomain (fun _ => 0) 0) where
  toFun F := terminalStateDatum (physicalTerminalDatum F)
  invFun G := G.pullback (fun x => fullspaceState 0 x.swap)
    ((measurable_fullspaceState 0).comp measurable_swap)
  left_inv F := by apply BoundedBorel.ext; intro x; rfl
  right_inv G := by apply BoundedBorel.ext; intro x; rfl
  map_add' F G := by apply BoundedBorel.ext; intro x; rfl
  map_smul' c F := by apply BoundedBorel.ext; intro x; rfl

/-- The same supplied semigroup, conjugated to physical state order `(X,v)`. -/
def fullSpacePhysicalSemigroup (E : FullSpaceEvolution) (t : NNReal) :
    BoundedBorel (EvolutionAmbientState 1) →ₗ[ℝ] BoundedBorel (EvolutionAmbientState 1) :=
  physicalBorelEquiv.symm.toLinearMap.comp
    ((fullSpaceSemigroup E t).comp physicalBorelEquiv.toLinearMap)

/-- The physical semigroup and the literal kernel action are the same function. -/
theorem fullSpacePhysicalSemigroup_eq_action {lam Lam} (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    t F x :
    fullSpacePhysicalSemigroup E t F x = fullSpaceAction E F ⟨t, x.1, x.2⟩ := by
  rw [fullSpaceAction_eq_zeroTime A E hE F _ t.coe_nonneg]
  let p := fullspaceState 0 x.swap
  exact (hE.2.1 0 t t.coe_nonneg p (terminalStateDatum (physicalTerminalDatum F))).trans
    (integral_master_eq_fiber E.2 autonomousWholeDomain_measurable 0 t t.coe_nonneg p
      (physicalTerminalDatum F) (physicalTerminalDatum F).measurable).symm

/-! # Physical terminal kernel and polynomial comparison

The kernel is the EV-14 master pushed to physical position and velocity.
Comparison uses the proved epsilon-Lyapunov bounded-cylinder argument.
-/

/-- Physical scalar phase space, position followed by velocity. -/
abbrev Z := ℝ × ℝ

/-- Scalar projection from the evolution state. -/
def nativeToXV (q : EvolutionAmbientState 1) : Z := (q.2 0, q.1 0)

/-- Whole-space query starting at zero in physical scalar coordinates. -/
def wholeQuery (t : NNReal) (z : Z) : EvolutionQuery autonomousWholeDomain (fun _ => 0) :=
  wholeSpaceQuery 0 t t.property (fun _ => z.2) (fun _ => z.1)

/-- Physical kernel obtained by pushing the actual master measure forward. -/
def kernelXV (E : FullSpaceEvolution) (t : NNReal) (z : Z) : Measure Z :=
  (E.2.master (wholeQuery t z)).map nativeToXV

/-- Coordinate projection is measurable. -/
theorem nativeToXV_measurable : Measurable nativeToXV :=
  (measurable_pi_apply 0 |>.comp measurable_snd).prodMk
    (measurable_pi_apply 0 |>.comp measurable_fst)

/-- Scalar kernels have probability mass. -/
theorem kernelXV_mass_one {lam Lam} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) E (hE : IsFullSpaceEvolution A E)
    t z : kernelXV E t z univ = 1 := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable MeasurableSet.univ,
    preimage_univ, fullspace_mass_one hlam A E hE]

/-- Exchange spatial fields, keeping terminal time. -/
def terminalPhysicalPoint (p : Point) : Point := ⟨p.time, p.velocity, p.position⟩

/-- Physical and evolution operators agree under the explicit spatial exchange. -/
theorem terminalPhysicalPoint_operator a W (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (W ∘ terminalPhysicalPoint) p = forwardScalarOperator a W (terminalPhysicalPoint p) := by
  rw [transportedForwardOperator_apply, forwardScalarOperator]
  simp [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt, evolutionCoefficient,
    PDE.vecDot, identityDrift]
  change kineticTimeDerivative W (terminalPhysicalPoint p) +
      a (p.velocity 0) (p.position 0) *
        kineticVelocityHessian W (terminalPhysicalPoint p) 0 0 +
      p.position 0 * kineticPositionGradient W (terminalPhysicalPoint p) 0 = _
  dsimp only [terminalPhysicalPoint]
  ring

/-- A nonnegative supersolution bounds compact-data classical terminal solutions.
The bounded-above difference uses the proved epsilon-Lyapunov comparison. -/
theorem terminal_polynomial_comparison {lam Lam} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) tau
    F (u W : Point → ℝ)
    (hu : IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) tau F u)
    (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p)
    (hn : ∀ p, p.time ≤ tau → 0 ≤ W p)
    (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0)
    (ht : ∀ p, p.time = tau → F (p.position, p.velocity) ≤ W p)
    p0 (hp0 : p0.time ≤ tau) : u p0 ≤ W p0 := by
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible
  have hs : ∀ p ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p0.time tau,
      p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) tau :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hreg p (hp : p ∈ movingActiveSlab autonomousWholeDomain
      (fun _ => 0) p0.time tau) :=
    ((isClassicalViscousTerminalSolution_zero_iff _ _ _ _ _ _ _).2 hu).isSliceRegularAt hΩ continuous_const ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C, -, hC⟩ := hu.1
  have h := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
    (a := p0.time) (T := tau) (u := fun p => u p - W p)
    ⟨C, fun p hp => by
      have hb := hC p (hs p hp)
      have hh := hn p hp.2.1
      linarith [le_abs_self (u p)]⟩
    ((hu.2.1.mono hs).sub hc.continuousOn)
    (fun p hp => (hreg p hp).sub (hr p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hr p),
        viscousTransportedOperator_zero, hu.2.2.2.1 p ⟨hp.2.1, hp.2.2⟩,
        viscousTransportedOperator_zero]
      linarith [hop p hp.2.1.le])
    (fun p hp htime => by
      rw [hu.2.2.2.2.1 p ⟨htime, hp.2.2⟩]
      exact sub_nonpos.mpr (ht p htime))
    (fun p _ hf => by
      change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at hf
      rw [movingDomain_wholeSpace, frontier_univ] at hf
      exact False.elim hf)
  exact sub_nonpos.mp (h p0 ⟨le_rfl, hp0, by
    change p0.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) p0.time)
    rw [movingDomain_wholeSpace, closure_univ]; trivial⟩)

/-! # Compact polynomial truncation and kernel comparison

Actual smooth compact terminal tests converge pointwise to the polynomial.
Fatou passes their uniform comparison bound to the extended terminal integral.
-/

/-- A smooth polynomial times the conservation cutoff is an actual bounded datum. -/
def momentCutoff (g : EvolutionAmbientState 1 → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (N : ℕ) : BoundedBorel (EvolutionAmbientState 1) := by
  have hs := hg.mul (conservationDatum_smoothCompact N 0).1
  have hc : HasCompactSupport (fun x => g x * conservationDatum N x) :=
    (conservationDatum_smoothCompact N 0).2.1.mul_left
  refine ⟨fun x => g x * conservationDatum N x, hs.continuous.measurable, ?_⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs.continuous
  exact ⟨max C 0, le_max_right _ _, fun x =>
    (show |g x * conservationDatum N x| ≤ C from
      by simpa only [Real.norm_eq_abs] using hC x).trans (le_max_left _ _)⟩

/-- Each fixed point eventually lies in the unit region of both coordinate cutoffs. -/
theorem conservationDatum_eventually_one x :
    ∀ᶠ N : ℕ in atTop, conservationDatum N x = 1 := by
  have h1 : ∀ᶠ N : ℕ in atTop, ‖x.1‖ ≤ (N : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x.1‖).mono fun N h => by linarith
  have h2 : ∀ᶠ N : ℕ in atTop, ‖x.2‖ ≤ (N : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x.2‖).mono fun N h => by linarith
  filter_upwards [h1, h2] with N hN1 hN2
  change zCutoffN 1 N x.1 * zCutoffN 1 N x.2 = 1
  rw [zCutoffN_eq_one hN1, zCutoffN_eq_one hN2, one_mul]

/-- Fatou transfers compact polynomial comparison to the unbounded terminal moment. -/
theorem terminal_polynomial_lintegral_le
    {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (g : EvolutionAmbientState 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hg0 : ∀ x, 0 ≤ g x)
    (W : Point → ℝ) (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p)
    tau (hn : ∀ p, p.time ≤ tau → 0 ≤ W p)
    (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0)
    (ht : ∀ p, p.time = tau → g (p.position, p.velocity) = W p)
    q (hq : q.1.2.1 = tau) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂E.2.master q) ≤
      ENNReal.ofReal (W ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩) := by
  let f := fun N x => ENNReal.ofReal (momentCutoff g hg N x)
  have hlim (x) : liminf (f · x) atTop = ENNReal.ofReal (g x) := by
    have he : (f · x) =ᶠ[atTop] fun _ => ENNReal.ofReal (g x) := by
      filter_upwards [conservationDatum_eventually_one x] with N hN
      change ENNReal.ofReal (g x * conservationDatum N x) = _
      rw [hN, mul_one]
    rw [Filter.liminf_congr he, liminf_const]
  rw [← lintegral_congr hlim]
  apply (lintegral_liminf_le (fun N => (momentCutoff g hg N).measurable.ennreal_ofReal)).trans
  refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
  apply (Filter.Eventually.of_forall (fun N => ?_)).frequently
  let : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (boundedBorel_integrable (momentCutoff g hg N) _) (Filter.Eventually.of_forall
    (fun x => mul_nonneg (hg0 x) (conservationDatum_bounds N x).1))]
  exact ENNReal.ofReal_le_ofReal (by
      obtain ⟨u, hu, hrep, -⟩ := hE.1 tau (momentCutoff g hg N)
        (by
          refine ⟨hg.mul (conservationDatum_smoothCompact N tau).1,
            (conservationDatum_smoothCompact N tau).2.1.mul_left, ?_⟩
          exact tsupport_mul_subset_right.trans (conservationDatum_smoothCompact N tau).2.2)
      let state : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
        ⟨q.1.2.2, q.2.2⟩
      have horder := hq ▸ q.2.1
      have he := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
        q.1.1 tau horder state (momentCutoff g hg N) (momentCutoff g hg N).measurable
      have huq := by
        have hquery : evolutionQueryOfState autonomousWholeDomain (fun _ => 0)
            q.1.1 tau horder state = q := by
          apply Subtype.ext
          change (q.1.1, tau, q.1.2.2) = q.1
          rw [← hq]
        rw [hquery] at he
        exact (hrep q.1.1 horder state).trans ((hE.2.1 q.1.1 tau horder state (terminalStateDatum (momentCutoff g hg N))).trans he.symm)
      rw [← huq]
      apply terminal_polynomial_comparison hlam A tau _ u W hu hc hr hn hop
        (fun p hp => ?_) _ horder
      change g (p.position, p.velocity) * conservationDatum N (p.position, p.velocity) ≤ W p
      rw [ht p hp]
      exact (mul_le_mul_of_nonneg_left (conservationDatum_bounds N _).2 (hn p hp.le)).trans
        (by simp))

/-! # Literal source boxes and finite real/extended occupation bridges -/

/-- The source gauge, using the existing Bellman geometry. -/
def rho (z : Z) : ℝ := Real.rpow (z.1^2+z.2^6) (1/6)

/-- The occupation exponent selected from the barrier degree. -/
def gamma (alpha : ℝ) : ℝ := 2-alpha

/-- The singular extended weight retains infinite value at the origin. -/
def rhoWeight (g : ℝ) (z : Z) : ENNReal := (ENNReal.ofReal (rho z))^(-g)

/-- The literal position-velocity box of the source. -/
def box (A0 r Y : ℝ) : Set Z := {z | |z.1-Y| ≤ A0*r^3 ∧ |z.2| ≤ A0*r}

/-- Source boxes are Borel. -/
theorem box_measurable A0 r Y : MeasurableSet (box A0 r Y) :=
  (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const |>.inter
    (isClosed_le continuous_snd.abs continuous_const)).measurableSet

/-- The physical scalar kernel inherits the actual master sub-Markov bound. -/
theorem kernelXV_mass_le_one E t z :
    kernelXV E t z univ ≤ 1 := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable MeasurableSet.univ, preimage_univ]
  exact E.2.mass_le_one _

/-- Nonnegative elapsed queries depend measurably on real time. -/
theorem wholeQuery_realTime_measurable z :
    Measurable (fun t => wholeQuery (Real.toNNReal t) z) := by
  apply Measurable.subtype_mk
  fun_prop

/-- Evaluation of the actual physical kernel on any Borel set is measurable in elapsed time. -/
theorem kernelXV_realTime_measurable E z
    s (hs : MeasurableSet s) :
    Measurable (fun t => kernelXV E (Real.toNNReal t) z s) := by
  have he t : kernelXV E (Real.toNNReal t) z s =
      E.2.master (wholeQuery (Real.toNNReal t) z) (nativeToXV ⁻¹' s) :=
    Measure.map_apply nativeToXV_measurable hs
  simp_rw [he]
  exact (E.2.jointlyMeasurable_apply _ (nativeToXV_measurable hs)).comp
    (wholeQuery_realTime_measurable z)

/-- Real box actions are genuinely integrable over finite time intervals. -/
theorem box_action_integrableOn E z A0 r Y T :
    IntegrableOn (fun t => (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal)
      (Ioc 0 T) := by
  apply Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (by simp))
    ((kernelXV_realTime_measurable E z _ (box_measurable A0 r Y)).ennreal_toReal).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (Real.toNNReal t) z))

/-- The extended and source real box occupations agree, with finiteness established first. -/
theorem box_occupation_ofReal_integral E z A0 r Y T :
    ENNReal.ofReal (∫ t in Ioc 0 T,
      (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal) =
      ∫⁻ t in Ioc 0 T, kernelXV E (Real.toNNReal t) z (box A0 r Y) := by
  rw [ofReal_integral_eq_lintegral_ofReal (box_action_integrableOn E z A0 r Y T)
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
  apply lintegral_congr
  intro t
  exact ENNReal.ofReal_toReal (ne_of_lt (((measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (Real.toNNReal t) z)).trans_lt ENNReal.one_lt_top))

/-- The source box indicator as an actual bounded Borel physical terminal datum. -/
def boxIndicatorDatum (A0 r Y : ℝ) : BoundedBorel (EvolutionAmbientState 1) := by
  let f := (box A0 r Y).indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator (box_measurable A0 r Y)
  have hm : Measurable (fun x : EvolutionAmbientState 1 => (x.1 0,x.2 0)) :=
    (measurable_pi_apply 0 |>.comp measurable_fst).prodMk
      (measurable_pi_apply 0 |>.comp measurable_snd)
  refine ⟨fun x => f (x.1 0,x.2 0), hf.comp hm, 1, zero_le_one, ?_⟩
  intro x
  by_cases hx : (x.1 0,x.2 0) ∈ box A0 r Y
  · change |(box A0 r Y).indicator (fun _ => (1 : ℝ)) (x.1 0,x.2 0)| ≤ 1
    rw [indicator_of_mem hx, abs_one]
  · change |(box A0 r Y).indicator (fun _ => (1 : ℝ)) (x.1 0,x.2 0)| ≤ 1
    rw [indicator_of_notMem hx, abs_zero]
    exact zero_le_one

/-- The source semigroup indicator action is exactly the finite physical-kernel box mass. -/
theorem box_action_eq_fullSpaceAction {lam Lam} (A : SmoothAutonomous lam Lam)
    E (hE : IsFullSpaceEvolution A E)
    z t A0 r Y :
    (kernelXV E t z (box A0 r Y)).toReal =
      fullSpaceAction E (boxIndicatorDatum A0 r Y) ⟨t, fun _ => z.1, fun _ => z.2⟩ := by
  rw [fullSpaceAction_eq_zeroTime A E hE _ _ t.property]
  let f := (box A0 r Y).indicator (fun _ => (1 : ℝ))
  change _ =
    ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery t z)
  rw [← integral_map nativeToXV_measurable.aemeasurable
    ((measurable_const.indicator (box_measurable A0 r Y)).aestronglyMeasurable)]
  exact (integral_indicator_one (box_measurable A0 r Y)).symm

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
