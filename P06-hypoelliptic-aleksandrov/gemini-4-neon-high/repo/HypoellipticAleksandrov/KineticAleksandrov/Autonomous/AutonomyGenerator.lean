module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyTimeShift
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.MarginalCutoffLimitClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ScalarBorelInnerErrorLimit
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real ENNReal
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set

section
open HypoellipticAleksandrov.Parabolic
section
variable (N : ℕ)

/-- A compact scalar cutoff in the diffused coordinate. -/
def conservationVelocityDatum : BoundedBorel (Vec 1) :=
  ⟨zCutoffN 1 N, (contDiff_zCutoffN 1 N).continuous.measurable,
    ⟨1, zero_le_one, fun v => by
      rw [abs_of_nonneg (zCutoffN_mem_Icc 1 N v).1]
      exact (zCutoffN_mem_Icc 1 N v).2⟩⟩

/-- Cut off both velocity and position for the constant terminal datum. -/
def conservationDatum : BoundedBorel (EvolutionAmbientState 1) :=
  cutoffDatum (conservationVelocityDatum N) N

/-- Conservation cutoffs take values in the unit interval. -/
theorem conservationDatum_bounds (x : EvolutionAmbientState 1) :
    0 ≤ conservationDatum N x ∧ conservationDatum N x ≤ 1 := by
  exact ⟨mul_nonneg (zCutoffN_mem_Icc 1 N x.1).1 (zCutoffN_mem_Icc 1 N x.2).1,
    (mul_le_mul (zCutoffN_mem_Icc 1 N x.1).2 (zCutoffN_mem_Icc 1 N x.2).2
      (zCutoffN_mem_Icc 1 N x.2).1 zero_le_one).trans (by norm_num)⟩

/-- The cutoffs are admitted compact terminal data on the full domain. -/
theorem conservationDatum_smoothCompact (τ : ℝ) :
    IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) τ
      (conservationDatum N) := by
  apply cutoffDatum_isSmoothCompact
  refine ⟨contDiff_zCutoffN 1 N, hasCompactSupport_zCutoffN 1 N, ?_⟩
  intro v _
  change v ∈ movingDomain (wholeSpace 1) (fun _ => 0) τ
  rw [movingDomain_wholeSpace]
  trivial

/-- The terminal deficit has a vanishing quadratic-tail bound. -/
theorem conservationDatum_deficit (x : EvolutionAmbientState 1) :
    1 - conservationDatum N x ≤ ((N : ℝ) + 1)⁻¹ ^ 2 *
      (1 + vecNormSq x.1 + vecNormSq x.2) := by
  have hR : 0 < (N : ℝ) + 1 := by positivity
  have hx1 := vecNormSq_nonneg x.1
  have hx2 := vecNormSq_nonneg x.2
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

end

/-- A bounded constant datum is an actual classical solution on the full domain. -/
theorem fullspace_constant_solution (B : FullKineticCoefficient 1)
    (b : Vec 1 → Vec 1) (τ c : ℝ) :
    IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0) B b τ
      (BoundedBorel.const c) (fun _ => c) := by
  refine ⟨⟨|c|, abs_nonneg c, fun _ _ => le_rfl⟩, continuousOn_const,
    contDiffOn_const, ?_, fun _ _ => rfl, ?_⟩
  · intro p _
    rw [← viscousTransportedOperator_zero, viscousTransportedOperator_const]
  · intro p hp
    have h := hp.2
    change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at h
    rw [movingDomain_wholeSpace, frontier_univ] at h
    exact False.elim h
end

section
open Filter HypoellipticAleksandrov.Parabolic
open scoped Topology ENNReal
/-- The supplied whole-space kernel conserves mass for every ordered query. -/
theorem fullspace_mass_one {lam Lam : ℝ} (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) : E.2.master q univ = 1 := by
  let σ := q.1.1
  let τ := q.1.2.1
  let p : Point := ⟨σ, q.1.2.2.1, q.1.2.2.2⟩
  have hp : p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ :=
    ⟨q.2.1, subset_closure q.2.2.1⟩
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt one_lt_top⟩
  obtain ⟨C, _hC0, hcmp⟩ := classical_sub_le_growthBarrier
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
  have hbd (N : ℕ) : 1 - (E.2.master q univ).toReal ≤
      ((N : ℝ) + 1)⁻¹ ^ 2 * growthBarrier C τ p := by
    obtain ⟨u, hu, hrep, _huniq⟩ := hE.1 τ (conservationDatum N)
      (conservationDatum_smoothCompact N τ)
    have hc := hcmp τ (BoundedBorel.const 1) (conservationDatum N) (fun _ => 1) u
      (((N : ℝ) + 1)⁻¹ ^ 2) (sq_nonneg _)
      (fullspace_constant_solution _ _ τ 1) hu
      (fun x _ => conservationDatum_deficit N x) p hp
    let state : EvolutionState autonomousWholeDomain (fun _ => 0) σ :=
      ⟨q.1.2.2, q.2.2⟩
    have hr := hrep σ q.2.1 state
    have hi := hE.2.1 σ τ q.2.1 state (terminalStateDatum (conservationDatum N))
    have he := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
      σ τ q.2.1 state (conservationDatum N) (conservationDatum N).measurable
    have huq : u p = ∫ x, conservationDatum N x ∂E.2.master q :=
      hr.trans (hi.trans he.symm)
    have hmass : (∫ x, conservationDatum N x ∂E.2.master q) ≤
        (E.2.master q univ).toReal := by
      have hint : Integrable (conservationDatum N) (E.2.master q) := by
        apply Integrable.mono' (integrable_const 1) (conservationDatum
          N).measurable.aestronglyMeasurable
        filter_upwards with x
        rw [norm_of_nonneg (conservationDatum_bounds N x).1]
        exact (conservationDatum_bounds N x).2
      have hi := integral_mono hint (integrable_const (1 : ℝ))
        (fun x => (conservationDatum_bounds N x).2)
      simpa only [integral_const, smul_eq_mul, mul_one, Measure.real] using hi
    rw [huq] at hc
    linarith only [hc, hmass]
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul_const (growthBarrier C τ p)
  have hzero : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ ^ 2 * growthBarrier C τ p)
      atTop (𝓝 0) := by
    simpa using ht
  have hle : 1 ≤ (E.2.master q univ).toReal := by
    have hz := ge_of_tendsto hzero (Eventually.of_forall hbd)
    linarith
  apply le_antisymm (E.2.mass_le_one q)
  rw [← ofReal_toReal (measure_ne_top (E.2.master q) univ),
    ← ofReal_one]
  exact ofReal_le_ofReal hle
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- Full-space state membership has no spatial restriction. -/
theorem autonomous_stateSet (t : ℝ) :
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
theorem fullspace_kernel_timeShift {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (h : ℝ)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) :
    E.2.master (autonomousQueryShift h q) = E.2.master q := by
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt one_lt_top⟩
  have : IsFiniteMeasure (E.2.master (autonomousQueryShift h q)) :=
    ⟨(E.2.mass_le_one _).trans_lt one_lt_top⟩
  apply measure_eq_of_smooth_integral_eq isOpen_univ (by simp) (by simp)
  intro φ hφ hφc _hφU hφr
  let F := smoothTestDatum φ hφ hφr
  have hF (τ : ℝ) :
      IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) τ F :=
    ⟨hφ, hφc, by rw [autonomous_stateSet]; exact subset_univ _⟩
  obtain ⟨u, hu, hru, _⟩ := hE.1 (q.1.2.1 + h) F (hF _)
  obtain ⟨v, hv, hrv, hvuniq⟩ := hE.1 q.1.2.1 F (hF _)
  have hshift := fullspace_classical_timeShift h q.1.2.1 F u hu
  have hp : (⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ : KineticPoint 1) ∈
      evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) q.1.2.1 :=
    ⟨q.2.1, subset_closure q.2.2.1⟩
  have heq := hvuniq _ hshift hp
  let p : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
    ⟨q.1.2.2, q.2.2⟩
  let ph : EvolutionState autonomousWholeDomain (fun _ => 0) (q.1.1 + h) :=
    ⟨q.1.2.2, by rw [autonomous_stateSet]; trivial⟩
  have hrep (σ τ : ℝ) (hστ : σ ≤ τ)
      (s : EvolutionState autonomousWholeDomain (fun _ => 0) σ) :
      E.1 σ τ hστ (terminalStateDatum F) s =
        ∫ x, F x ∂E.2.master (evolutionQueryOfState _ _ σ τ hστ s) :=
    (hE.2.1 σ τ hστ s (terminalStateDatum F)).trans
      (integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
        σ τ hστ s F F.measurable).symm
  have h1 := (hru (q.1.1 + h) (autonomousQueryShift h q).2.1 ph).trans
    (hrep _ _ _ ph)
  have h2 := (hrv q.1.1 q.2.1 p).trans (hrep _ _ _ p)
  exact h1.symm.trans (heq.trans h2)
end

section
open HypoellipticAleksandrov
/-- Insert an ambient state into the unrestricted full-space fiber. -/
def fullspaceState (t : ℝ) (x : EvolutionAmbientState 1) :
    EvolutionState autonomousWholeDomain (fun _ => 0) t :=
  ⟨x, by rw [autonomous_stateSet]; trivial⟩

/-- State insertion is measurable. -/
theorem measurable_fullspaceState (t : ℝ) : Measurable (fullspaceState t) :=
  measurable_id.subtype_mk

/-- The autonomous full-space operator at a nonnegative elapsed time. -/
def fullSpaceSemigroup (E : FullSpaceEvolution) (t : NNReal) :
    BoundedBorel (EvolutionState autonomousWholeDomain (fun _ => 0) 0) →ₗ[ℝ]
      BoundedBorel (EvolutionState autonomousWholeDomain (fun _ => 0) 0) :=
  E.1 0 t t.coe_nonneg

section
variable (F : BoundedBorel (EvolutionAmbientState 1))

/-- Multiply a bounded datum by the actual compact cutoff in both physical coordinates. -/
def boundedConservationDatum (N : ℕ) :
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
theorem boundedConservationDatum_bound
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) (N : ℕ) (x : EvolutionAmbientState 1) :
    |boundedConservationDatum F N x| ≤ C := by
  change |F x * conservationDatum N x| ≤ C
  rw [abs_mul, abs_of_nonneg (conservationDatum_bounds N x).1]
  exact (mul_le_mul_of_nonneg_left (conservationDatum_bounds N x).2
    (abs_nonneg _)).trans (by simpa using hC x)

/-- Both-coordinate approximation preserves smoothness and has compact support. -/
theorem boundedConservationDatum_smoothCompact (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (N : ℕ) (τ : ℝ) :
    IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) τ
      (boundedConservationDatum F N) := by
  have hc := conservationDatum_smoothCompact N τ
  refine ⟨hF.mul hc.1, hc.2.1.mul_left, ?_⟩
  exact tsupport_mul_subset_right.trans hc.2.2

/-- The approximation error is controlled by a vanishing quadratic coefficient. -/
theorem boundedConservationDatum_error
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (N : ℕ) (x : EvolutionAmbientState 1) :
    |F x - boundedConservationDatum F N x| ≤ C / ((N : ℝ) + 1) ^ 2 *
      (1 + vecNormSq x.1 + vecNormSq x.2) := by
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
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    {N M : ℕ} (hNM : N ≤ M) (x : EvolutionAmbientState 1) :
    |boundedConservationDatum F M x - boundedConservationDatum F N x| ≤
      (2 * C) / ((N : ℝ) + 1) ^ 2 *
        (1 + vecNormSq x.1 + vecNormSq x.2) := by
  have hN := boundedConservationDatum_error F hC0 hC N x
  have hM := boundedConservationDatum_error F hC0 hC M x
  have hden : ((N : ℝ) + 1) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
    have hn : (N : ℝ) ≤ M := by exact_mod_cast hNM
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M]
  have hR : 0 ≤ 1 + vecNormSq x.1 + vecNormSq x.2 := by
    linarith [vecNormSq_nonneg x.1, vecNormSq_nonneg x.2]
  have hle := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hC0 (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2) hden) hR
  have ht := abs_sub_le (boundedConservationDatum F M x) (F x)
    (boundedConservationDatum F N x)
  rw [abs_sub_comm (boundedConservationDatum F M x) (F x)] at ht
  have he : (2 * C) / ((N : ℝ) + 1) ^ 2 = 2 * (C / ((N : ℝ) + 1) ^ 2) := by ring
  rw [he]
  linarith
end

end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Evolution
open scoped Topology MatrixOrder
/-- The cutoff limit for arbitrary bounded full-space terminal data is an actual classical
solution. Its compact approximating solutions are supplied by the realization. -/
theorem exists_bounded_fullspace_classical_limit
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState 1)) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (u : ℕ → KineticPoint 1 → ℝ)
    (hu : ∀ N, IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) τ (boundedConservationDatum F N) (u N))
    (hbd : ∀ N, ∀ p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ, |u N p| ≤
      C) :
    ∃ V : KineticPoint 1 → ℝ,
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
  have hTail : ∀ N M : ℕ, N ≤ M → ∀ p ∈ S,
      |u M p - u N p| ≤ (2 * C) / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N M hNM p hp
    have hc : 0 ≤ (2 * C) / ((N : ℝ) + 1) ^ 2 := by positivity
    have h1 := hCt τ (boundedConservationDatum F M) (boundedConservationDatum F N) (u M) (u N) _
      hc (hu M) (hu N)
      (fun x _ => (le_abs_self _).trans (boundedConservationDatum_sub F hC0 hC hNM x)) p hp
    have h2 := hCt τ (boundedConservationDatum F N) (boundedConservationDatum F M) (u N) (u M) _
      hc (hu N) (hu M)
      (fun x _ => by
        exact (le_abs_self _).trans (by
          rw [abs_sub_comm]
          exact boundedConservationDatum_sub F hC0 hC hNM x)) p hp
    rw [abs_le]
    constructor <;> linarith
  have hlimex : ∀ p ∈ S, ∃ v, Tendsto (fun N => u N p) atTop (𝓝 v) := fun p hp =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_quadratic_tail
      (K := (2 * C) * growthBarrier Ct τ p) (fun N M hNM => by
        have := hTail N M hNM p hp
        rwa [div_mul_eq_mul_div] at this))
  let V : KineticPoint 1 → ℝ := fun p => limUnder atTop (fun N => u N p)
  have hV : ∀ p ∈ S, Tendsto (fun N => u N p) atTop (𝓝 (V p)) := fun p hp =>
    tendsto_nhds_limUnder (hlimex p hp)
  -- the limit is bounded and satisfies the tail bound
  have hVbd : ∀ p ∈ S, |V p| ≤ C := fun p hp =>
    le_of_tendsto' ((hV p hp).abs) (fun N => hbd N p hp)
  have hVtail : ∀ N : ℕ, ∀ p ∈ S,
      |V p - u N p| ≤ (2 * C) / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N p hp
    refine le_of_tendsto ((hV p hp).sub_const (u N p) |>.abs) ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hTail N M hM p hp
  -- continuity on the closed cylinder
  have hcont : ContinuousOn V S := by
    have hloc : TendstoLocallyUniformlyOn (fun N => u N) V atTop S := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      refine ⟨S ∩ {q | growthBarrier Ct τ q < growthBarrier Ct τ x + 1}, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((continuous_growthBarrier Ct τ).continuousAt.eventually_lt continuousAt_const
            (lt_add_one _) |>.mono fun q hq => hq))
      · have hlim := tendsto_quadratic_tail ((2 * C) * (growthBarrier Ct τ x + 1))
        filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN y hy
        rw [dist_eq]
        have h1 := hVtail N y hy.1
        have h2 : (2 * C) / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ y ≤
            (2 * C) * (growthBarrier Ct τ x + 1) / ((N : ℝ) + 1) ^ 2 := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hy.2.le (by positivity : 0 ≤ 2 * C)
        linarith
    exact hloc.continuousOn (Eventually.of_forall fun N => (hu N).2.1).frequently
  -- terminal and lateral values
  have hterm : ∀ p ∈ evolutionTerminalClosure autonomousWholeDomain (fun _ => 0) τ,
      V p = F (p.position, p.velocity) := by
    intro p hp
    have hpS : p ∈ S := ⟨hp.1.le, hp.1 ▸ hp.2⟩
    refine tendsto_nhds_unique (hV p hpS) ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max ‖p.position‖ ‖p.velocity‖)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hn : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have hy : ‖p.position‖ ≤ (N : ℝ) + 1 := by
      have := le_max_left ‖p.position‖ ‖p.velocity‖; linarith
    have hz : ‖p.velocity‖ ≤ (N : ℝ) + 1 := by
      have := le_max_right ‖p.position‖ ‖p.velocity‖; linarith
    rw [(hu N).2.2.2.2.1 p hp]
    change F (p.position, p.velocity) =
      F (p.position, p.velocity) *
        (zCutoffN 1 N p.position * zCutoffN 1 N p.velocity)
    rw [zCutoffN_eq_one hy, zCutoffN_eq_one hz, mul_one, mul_one]
  have hlat : ∀ p ∈ evolutionLateralFrontier autonomousWholeDomain (fun _ => 0) τ, V p = 0 := by
    intro p hp
    have hpS : p ∈ S := ⟨hp.1, frontier_subset_closure hp.2⟩
    refine tendsto_nhds_unique (hV p hpS) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    exact ((hu N).2.2.2.2.2 p hp).symm
  -- weak equation, Hörmander, pointwise equation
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
      refine tendsto_integral_of_dominated_convergence (fun p => C * |ψ p|) ?_ ?_ ?_ ?_
      · intro N
        exact (((hu N).2.1.mono hUS).aestronglyMeasurable hU.measurableSet).mul
          hψ.aestronglyMeasurable
      · exact hψ.norm.const_mul C
      · intro N
        filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        rw [norm_mul, norm_eq_abs, norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd N p (hUS hp)) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        exact (hV p (hUS hp)).mul_const _
  obtain ⟨V', hV', hrep⟩ := exists_smooth_kinetic_representative hH hlam
    (evolutionCoefficient_smooth A) (evolutionCoefficient_bounds A)
    (identityDrift_smooth 1) one_pos (identityDrift_bounds 1).2 U hU V hweak
  have hcontP :=
    (hcont.mono hUS).comp (evolutionHomeomorph 1).continuous.continuousOn (fun x hx => hx)
  have hEq := eqOn_of_ae_eq_of_continuousOn_kinetic hU hcontP hV'.continuousOn hrep
  have hVsmooth := hV'.congr fun x hx => hEq hx
  refine ⟨V, hV, ⟨C, hC0, fun p hp => hVbd p hp⟩, hcont, ?_, ?_, ?_, ?_⟩
  · rw [evolutionPastInteriorRaw_eq_image]
    exact contDiffOn_comp_evolutionHomeomorph_iff.mp hVsmooth
  · exact transportedForwardOperator_eq_zero_of_smooth_weak (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hU
      hweak hVsmooth (EventuallyEq.refl _ _)
  · exact hterm
  · exact hlat
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology
/-- Every bounded smooth datum has a classical solution represented by the supplied kernel. -/
theorem fullspace_bounded_smooth_solution
    (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState 1))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∃ u : KineticPoint 1 → ℝ,
      IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
        (evolutionCoefficient A.a) (identityDrift 1) τ F u ∧
      ∀ q : EvolutionQuery autonomousWholeDomain (fun _ => 0), q.1.2.1 = τ →
        u ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ = ∫ x, F x ∂E.2.master q := by
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  choose v hv hvr _ using fun N =>
    hE.1 τ (boundedConservationDatum F N) (boundedConservationDatum_smoothCompact F hF N τ)
  have hb (N : ℕ) :=
    classical_abs_le_const
      (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
      continuous_const hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
      le_rfl zero_le_one
      ((isClassicalViscousTerminalSolution_zero_iff _ _ _ _ _ _ _).2 (hv N))
      (boundedConservationDatum_bound F hC N)
  obtain ⟨u, hulim, hu⟩ := exists_bounded_fullspace_classical_limit hH hlam hLam A
    τ F C hC0 hC v hv hb
  refine ⟨u, hu, ?_⟩
  intro q hqτ
  let p : KineticPoint 1 := ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩
  have hp : p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) τ :=
    ⟨hqτ ▸ q.2.1, subset_closure q.2.2.1⟩
  have heq (N : ℕ) : v N p = ∫ x, boundedConservationDatum F N x ∂E.2.master q := by
    let s : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
      ⟨q.1.2.2, q.2.2⟩
    have hr := hvr N q.1.1 (hqτ ▸ q.2.1) s
    have hi := hE.2.1 q.1.1 τ (hqτ ▸ q.2.1) s
      (terminalStateDatum (boundedConservationDatum F N))
    have hm := integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
      q.1.1 τ (hqτ ▸ q.2.1) s (boundedConservationDatum F N)
      (boundedConservationDatum F N).measurable
    subst τ
    exact hr.trans (hi.trans hm.symm)
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt one_lt_top⟩
  have ht : Tendsto (fun N => ∫ x, boundedConservationDatum F N x ∂E.2.master q)
      atTop (𝓝 (∫ x, F x ∂E.2.master q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (boundedConservationDatum F N).measurable.aestronglyMeasurable)
      (integrable_const C) (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_eq_abs]
      exact boundedConservationDatum_bound F hC N x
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
  exact tendsto_nhds_unique ((hulim p hp).congr heq) ht
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- Exchange position and velocity, and reverse terminal time into elapsed time. -/
def autonomousReversal (p : Point) : Point := ⟨-p.time, p.velocity, p.position⟩

/-- The generator equation uses positive transport and diffusion on its right side. -/
def autonomousGeneratorResidual (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) : ℝ :=
  kineticTimeDerivative u p - p.velocity 0 * kineticPositionGradient u p 0 -
    a (p.position 0) (p.velocity 0) * kineticVelocityHessian u p 0 0

/-- Reflect physical position without changing elapsed time or velocity. -/
def autonomousPositionReflection (p : Point) : Point :=
  ⟨p.time, -p.position, p.velocity⟩

section
variable (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point)

/-- Position reflection converts the generator equation to the source PDE convention. -/
theorem autonomous_generator_positionReflection :
    autonomousScalarOperator (reflectedAutonomous a) (u ∘ autonomousPositionReflection) p =
      autonomousGeneratorResidual a u (autonomousPositionReflection p) := by
  have hg : kineticPositionGradient (u ∘ autonomousPositionReflection) p =
      -kineticPositionGradient u (autonomousPositionReflection p) := by
    ext i
    let f : Vec 1 → ℝ := fun x => u ⟨p.time, x, p.velocity⟩
    let e := ContinuousLinearEquiv.neg ℝ (M := Vec 1)
    change (fderiv ℝ (f ∘ e) p.position) (basisVec i) =
      -(fderiv ℝ f (-p.position)) (basisVec i)
    rw [e.comp_right_fderiv]
    simp [e]
  rw [autonomousScalarOperator, autonomousGeneratorResidual, hg]
  change kineticTimeDerivative u (autonomousPositionReflection p) +
      p.velocity 0 * (-kineticPositionGradient u (autonomousPositionReflection p) 0) -
      a (-p.position 0) (p.velocity 0) *
        kineticVelocityHessian u (autonomousPositionReflection p) 0 0 = _
  dsimp only [autonomousPositionReflection, Pi.neg_apply]
  ring

/-- The time and coordinate exchange gives the source generator with its literal sign. -/
theorem autonomous_generator_reversal :
    autonomousGeneratorResidual a (u ∘ autonomousReversal) p =
      -transportedForwardOperator (evolutionCoefficient a) (identityDrift 1) u
        (autonomousReversal p) := by
  rw [autonomousGeneratorResidual, transportedForwardOperator_apply]
  have ht : kineticTimeDerivative (u ∘ autonomousReversal) p =
      -kineticTimeDerivative u (autonomousReversal p) :=
    deriv_comp_neg (fun r => u ⟨r, p.velocity, p.position⟩) p.time
  rw [ht]
  simp only [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt,
    evolutionCoefficient, vecDot, identityDrift]
  change -kineticTimeDerivative u (autonomousReversal p) -
      p.velocity 0 * kineticVelocityGradient u (autonomousReversal p) 0 -
      a (p.position 0) (p.velocity 0) * diffusedHessian u (autonomousReversal p) 0 0 = _
  dsimp only [autonomousReversal, id_eq]
  ring

end

/-- Physical terminal data use position first, velocity second. -/
def physicalTerminalDatum (F : BoundedBorel (EvolutionAmbientState 1)) :
    BoundedBorel (EvolutionAmbientState 1) :=
  F.pullback Prod.swap measurable_swap
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
