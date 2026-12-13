module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.JointQueryBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.MarginalAssembly
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.EvolutionConclusionConsumers
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Whole-space terminal comparison

Companion paper, (A.1), the case `Ω = ℝⁿ`.  There is no lateral boundary, hence no collar and no
curve estimate: for a viscous classical terminal solution `u_ε` with smooth compactly supported
terminal datum `F`, comparison with `F ± (τ - σ) M` on the finite slab `[a, τ]` gives
`|u_ε - F| ≤ (τ - σ) M` wherever `|L_ε F| ≤ M`.  When `Ω = ℝⁿ` the moving domain does not depend
on the curve, so `γ` is an arbitrary function here (it is replaced by the constant curve `0`).
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set
open scoped Topology MatrixOrder

section
variable {n : ℕ}

/-- **Two barriers** (companion paper, (A.1), `Ω = ℝⁿ`).  Whole-space terminal comparison on a
finite slab: `|u_ε - F| ≤ (τ - σ) M` wherever `|L_ε F| ≤ M` on the slab.  There is no lateral
clause. -/
theorem wholeSpace_terminalDatum_bound {Ω} {γ}
    {lam Lam} (hlam : 0 < lam) {B}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b)
    (hwhole : Ω = Set.univ) a τ (haτ : a < τ)
    F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    ε (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    M (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ movingClosedSlab Ω γ a τ,
      |viscousTransportedOperator B b ε
        (fun q => F (q.position, q.velocity)) p| ≤ M)
    (u : KineticPoint n → ℝ)
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    ∀ p ∈ movingClosedSlab Ω γ a τ,
      |u p - F (p.position, p.velocity)| ≤ (τ - p.time) * M := by
  subst hwhole
  obtain ⟨FB, -, hFB⟩ := F.exists_bound
  have hS :
    movingClosedSlab Set.univ γ a τ =
    movingClosedSlab (Set.univ : Set (PDE.Vec n)) (fun _ => 0) a τ := by
    simp [movingClosedSlab, movingDomain_univ_eq]
  have hfr : ∀ q : KineticPoint n,
      q.position ∉ frontier (movingDomain Set.univ (fun _ => 0) q.time) := by
    intro q
    rw [movingDomain_univ_eq, frontier_univ]
    exact notMem_empty _
  rw [hS]
  exact classical_sub_terminalDatum_le_core_of_slab isOpen_univ continuous_const hlam hB hb hε
    hε1 hF.1 hFB (by rw [hS] at hM; exact hM)
      ((show IsClassicalViscousTerminalSolution Set.univ γ B b ε τ F u ↔ IsClassicalViscousTerminalSolution Set.univ (fun _ => 0) B b ε τ F u from by
          simp [IsClassicalViscousTerminalSolution, evolutionPastClosedCylinder,
            evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
            evolutionLateralFrontier, movingDomain_univ_eq]).mp hu) (fun q _ hq => absurd hq (hfr q))

end

/-!
# Uniform boundary traces for the actual viscous solutions

Companion paper, (A.1), zero-viscosity part.  For a family `u_ε`, `ε ∈ (0, 1]`, of viscous classical
terminal solutions with smooth compactly supported terminal datum `F`, the terminal trace
`u_ε → F(p₀)` at a terminal point `p₀` and the lateral trace `u_ε → 0` at a lateral point `p₀` hold
uniformly in `ε`: the neighbourhood `O` of `p₀` for a given tolerance `η` does not depend on `ε`.

The proof chooses a finite slab around `p₀`, the Lipschitz constant of `γ` on it, the
collar scale `d_*` from the distance of the compact support of `F` to the terminal boundary, and
the operator bound `M` of `FiniteSlabBarriersTerminal`, and then applies the two barriers
on balls or on the whole space.
The admissible interval domains of dimension `1` are balls (`BarrierIntervalGeometry`).
-/

section
variable {n : ℕ}

/-- Terminal trace from a uniform terminal window: if `|u_i - F| ≤ (τ - σ) M` for all `i` on the
past cylinder near the terminal time, then the terminal trace at a terminal point is uniform. -/
theorem terminal_trace_of_window {ι : Type*} {Ω}
    {γ} {τ} (F : BoundedBorel (EvolutionAmbientState n))
    (hF : Continuous F) (u : ι → KineticPoint n → ℝ)
    {M δ₀} (hM0 : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hwin : ∀ i, ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, τ - δ₀ < p.time →
      |u i p - F (p.position, p.velocity)| ≤ (τ - p.time) * M)
    {p₀} (hp₀ : p₀.time = τ) {η} (hη : 0 < η) :
    ∃ O, IsOpen O ∧ p₀ ∈ O ∧
      ∀ i, ∀ p ∈ O ∩ evolutionPastClosedCylinder Ω γ τ,
        |u i p - F (p₀.position, p₀.velocity)| ≤ η := by
  set δ := min δ₀ (η / (2 * (M + 1))) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨{p | τ - δ < p.time} ∩
    {p | |F (p.position, p.velocity) - F (p₀.position, p₀.velocity)| < η / 2}, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_time).inter
      (isOpen_lt ((hF.comp (continuous_position.prodMk continuous_velocity)).sub continuous_const).abs continuous_const)
  · refine ⟨?_, ?_⟩
    · show τ - δ < p₀.time
      linarith
    · simp_all
  · rintro i p ⟨⟨hpt, hpF⟩, hcyl⟩
    have hpt' : τ - δ < p.time := hpt
    have hpF' : |F (p.position, p.velocity) - F (p₀.position, p₀.velocity)| < η / 2 := hpF
    have hδ₀le : δ ≤ δ₀ := min_le_left _ _
    have hδKle : δ ≤ η / (2 * (M + 1)) := min_le_right _ _
    have h1 := hwin i p hcyl (by linarith)
    have h2 : (τ - p.time) * M ≤ δ * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    have h3 := mul_le_mul_of_nonneg_right hδKle hM0
    have h4 : η / (2 * (M + 1)) * M ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h5 := abs_sub_le (u i p) (F (p.position, p.velocity)) (F (p₀.position, p₀.velocity))
    linarith

/-- **Uniform traces** (companion paper, (A.1), zero-viscosity part).  Uniform terminal and lateral
traces for the family of actual viscous solutions: for every terminal point `p₀` and tolerance `η`
there is a neighbourhood `O` of `p₀`, independent of `ε ∈ (0, 1]`, on which `|u_ε - F(p₀)| ≤ η`
(past cylinder), and likewise `|u_ε| ≤ η` near every lateral frontier point.  The standing premises
(`Ω` admissible, `γ` continuous piecewise `C¹`, the Loewner bounds of `B`, the Lipschitz drift)
are explicit. -/
theorem uniform_viscous_boundary_traces {Ω} {γ}
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    {lam Lam} (hlam : 0 < lam) {B}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b)
    τ F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    (u : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → KineticPoint n → ℝ)
    (hu : ∀ ε, IsClassicalViscousTerminalSolution Ω γ B b ε.1 τ F (u ε)) :
    (∀ p₀ ∈ evolutionTerminalClosure Ω γ τ, ∀ η, 0 < η →
      ∃ O, IsOpen O ∧ p₀ ∈ O ∧
        ∀ ε, ∀ p ∈ O ∩ evolutionPastClosedCylinder Ω γ τ,
          |u ε p - F (p₀.position, p₀.velocity)| ≤ η) ∧
    (∀ p₀ ∈ evolutionLateralFrontier Ω γ τ, ∀ η, 0 < η →
      ∃ O, IsOpen O ∧ p₀ ∈ O ∧
        ∀ ε, ∀ p ∈ O ∩ evolutionPastClosedCylinder Ω γ τ,
          |u ε p| ≤ η) := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_terminalDatum_operator_bound hlam hB hb τ F hF
  obtain ⟨C, -, hC⟩ := F.exists_bound
  have hFc := hF.1.continuous
  rcases (show Ω = Set.univ ∨ ∃ (c : PDE.Vec n) (r : ℝ), 0 < r ∧ Ω = PDE.euclideanBall c r from by
      rcases hΩ with h | h | ⟨hn, lo, hi, hlohi, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · cases hn
        exact Or.inr ⟨intervalCentre lo hi, (hi - lo) / 2, by linarith,
          h.trans (oneDimensionalAxisBox_eq_euclideanBall hlohi)⟩) with
    rfl | ⟨c, r, hr, rfl⟩
  · refine ⟨fun p₀ hp₀ η hη => ?_, fun p₀ hp₀ η hη => ?_⟩
    · refine terminal_trace_of_window F hFc u hM0 one_pos (fun i p hp ht => ?_) hp₀.1 hη
      exact wholeSpace_terminalDatum_bound hlam hB hb rfl (τ - 1) τ (by linarith) F hF i.1
        i.2.1.le i.2.2 M hM0 (fun q _ => hM i.1 i.2.1.le i.2.2 q) (u i) (hu i) p
        ⟨by linarith, hp.1, hp.2⟩
    · exfalso
      have h := hp₀.2
      rw [movingDomain_univ_eq, frontier_univ] at h
      exact notMem_empty _ h
  · obtain ⟨d, hd, hdr, hsupp⟩ :
      ∃ d, 0 < d ∧ d < r / 4 ∧ ∀ q ∈ tsupport F,
      2 * d ≤ r - PDE.vecEuclideanNorm (q.1 - (γ τ + c)) := by
      have hcont : Continuous (fun q : EvolutionAmbientState n =>
          r - PDE.vecEuclideanNorm (q.1 - (γ τ + c))) :=
        continuous_const.sub (PDE.continuous_vecEuclideanNorm.comp
          (continuous_fst.sub continuous_const))
      obtain ⟨m, hm, hmle⟩ := (hF.2.1.isCompact).exists_forall_le' (a := 0) hcont.continuousOn (fun q hq => by
        have h3 : PDE.vecEuclideanNorm (q.1 - (γ τ + c)) < r := by
          exact (Real.sqrt_lt' hr).mpr (mem_movingDomain_euclideanBall_iff.mp (hF.2.2 hq).1)
        linarith)
      refine ⟨min (m / 2) (r / 8), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun q hq => ?_⟩
      have := hmle q hq
      have h2 : min (m / 2) (r / 8) ≤ m / 2 := min_le_left _ _
      linarith
    refine ⟨fun p₀ hp₀ η hη => ?_, fun p₀ hp₀ η hη => ?_⟩
    · obtain ⟨L, hL, hγL⟩ := exists_evolution_curve_lipschitzOn hγ (τ - 1) τ (by linarith)
      have hL1 : 0 < d / (1 + L) := div_pos hd (by linarith)
      refine terminal_trace_of_window F hFc u hM0 (lt_min one_pos hL1)
        (fun i p hp ht => ?_) hp₀.1 hη
      exact (two_barriers_on_finite_slab hr hγ (τ - 1) τ (by linarith) L hL hγL hlam hB hb
        i.2.1.le i.2.2 hF d hd hdr hsupp C M hC (fun q _ => hM i.1 i.2.1.le i.2.2 q)
        (hu i)).2 p ⟨by linarith [min_le_left 1 (d / (1 + L))], hp.1, hp.2⟩ (by linarith [min_le_right 1 (d / (1 + L))])
    · have hpτ := hp₀.1
      obtain ⟨L, hL, hγL⟩ := exists_evolution_curve_lipschitzOn hγ (p₀.time - 1) τ
        (by linarith)
      have hW : 0 < barrierW (collarKappa L lam) d := barrierW_pos (div_pos (by linarith) hlam) hd
      have hwc : Continuous (barrierW (collarKappa L lam)) := by
        unfold barrierW
        fun_prop
      have hD0 : r - PDE.vecEuclideanNorm (p₀.position - (γ p₀.time + c)) = 0 := by
        have : PDE.vecEuclideanNorm (p₀.position - (γ p₀.time + c)) = r := by
          unfold PDE.vecEuclideanNorm
          rw [vecNormSq_eq_of_mem_frontier_movingDomain hp₀.2, Real.sqrt_sq hr.le]
        linarith
      have hw0 : barrierW (collarKappa L lam) 0 = 0 := by simp [barrierW]
      refine ⟨{p | p₀.time - 1 < p.time} ∩
        {p | C * barrierW (collarKappa L lam)
          (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) <
            η * barrierW (collarKappa L lam) d}, ?_,
        ⟨by show p₀.time - 1 < p₀.time; linarith, ?_⟩, ?_⟩
      · exact (isOpen_lt continuous_const continuous_time).inter
          (isOpen_lt (continuous_const.mul (hwc.comp
            (continuous_const.sub (PDE.continuous_vecEuclideanNorm.comp
              (continuous_position.sub ((hγ.1.comp continuous_time).add continuous_const)))))) continuous_const)
      · simp [*]
      · rintro i p ⟨⟨hpt, hpD⟩, hcyl⟩
        have h1 := (two_barriers_on_finite_slab hr hγ (p₀.time - 1) τ (by linarith) L hL hγL
          hlam hB hb i.2.1.le i.2.2 hF d hd hdr hsupp C M hC
          (fun q _ => hM i.1 i.2.1.le i.2.2 q) (hu i)).1 p ⟨hpt.le, hcyl.1, hcyl.2⟩
        have h2 : C * min 1 (barrierW (collarKappa L lam)
            (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) /
              barrierW (collarKappa L lam) d) ≤
            C * (barrierW (collarKappa L lam)
            (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) /
              barrierW (collarKappa L lam) d) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_trans (abs_nonneg _) (hC 0))
        have h3 : C * (barrierW (collarKappa L lam)
            (r - PDE.vecEuclideanNorm (p.position - (γ p.time + c))) /
              barrierW (collarKappa L lam) d) < η := by
          rw [← mul_div_assoc, div_lt_iff₀ hW]
          exact hpD
        linarith

end

open Classical

/-! # Extension from interior limits and uniform boundary traces -/

/-- An interior continuous function extends continuously when its boundary traces converge
uniformly to a supplied continuous boundary function. -/
theorem continuousOn_interior_patch {α} [TopologicalSpace α]
    U S (hU : IsOpen U) (hUS : U ⊆ S) V w
    (hV : ContinuousOn V U) (hw : ContinuousOn w S)
    (htrace : ∀ p ∈ S, p ∉ U → ∀ η : ℝ, 0 < η →
      ∃ O : Set α, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O ∩ U, |V q - w p| ≤ η) :
    ContinuousOn (fun p => if p ∈ U then V p else w p) S := by
  classical
  intro p hp
  by_cases hi : p ∈ U
  · have he : (fun q => if q ∈ U then V q else w q) =ᶠ[𝓝 p] V := by
      filter_upwards [hU.mem_nhds hi] with q hq
      simp only [ite_eq_left hq]
    exact ((hV p hi).continuousAt (hU.mem_nhds hi)).continuousWithinAt.congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) (by simp [hi])
  · change Tendsto _ _ (𝓝 _)
    simp only [ite_eq_right hi]
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨O, hO, hpO, hbound⟩ := htrace p hp hi (η / 2) (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO), Metric.tendsto_nhds.mp (hw p hp) η hη] with q hq hqw
    by_cases hqi : q ∈ U
    · rw [ite_eq_left hqi, Real.dist_eq]
      exact (hbound q ⟨hq, hqi⟩).trans_lt (by linarith)
    · simpa only [ite_eq_right hqi] using hqw

open MeasureTheory Evolution

/-! # Classical terminal solutions conditional on viscous existence

The additional premise is the existence of bounded classical viscous terminal solutions
on the moving domains.
-/

/-- Existence of a classical terminal solution, derived from viscous existence.  Hörmander's
hypoellipticity theorem and viscous existence are explicit hypotheses. -/
theorem exists_classical_terminalSolution_of_viscous
    n (hn : 1 ≤ n) lam Lam m L_b
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    Ω γ
    B b
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (hvisc : ∀ τ F,
      IsSmoothCompactTerminalDatum Ω γ τ F → ∀ ε, 0 < ε → ε ≤ 1 →
      ∀ C, 0 ≤ C → (∀ q, |F q| ≤ C) →
      ∃ u,
        IsClassicalViscousTerminalSolution Ω γ B b ε τ F u ∧
        (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
        (∀ v,
          IsClassicalViscousTerminalSolution Ω γ B b ε τ F v →
            EqOn v u (evolutionPastClosedCylinder Ω γ τ)))
    τ F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ C, 0 ≤ C → (∀ q, |F q| ≤ C) →
        ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  let : SecondCountableTopology (KineticPoint n) :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  obtain ⟨C, hC, hFC⟩ := F.exists_bound
  let family (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :=
    (hvisc τ F hF ε.1 ε.2.1 ε.2.2 C hC hFC).choose
  have hfamily (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :=
    (hvisc τ F hF ε.1 ε.2.1 ε.2.2 C hC hFC).choose_spec
  let seqε (j : ℕ) : {ε : ℝ // 0 < ε ∧ ε ≤ 1} :=
    ⟨1 / ((j : ℝ) + 1), by
      constructor
      · positivity
      · bound⟩
  let v := fun j => family (seqε j)
  let w := family ⟨1, one_pos, le_rfl⟩
  have hw : IsClassicalViscousTerminalSolution Ω γ B b 1 τ F w := (hfamily _).1
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  let U := evolutionPastOpenCylinder Ω γ τ
  let S := evolutionPastClosedCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder hΩo hγ.1 τ
  have hUS : U ⊆ S := fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  obtain ⟨u, V, ν, hν, hua, hub, hlim, hV, hrep, hVC, hVE⟩ :
    ∃ (u V : KineticPoint n → ℝ) (ν : ℕ → ℕ), StrictMono ν ∧
    AEStronglyMeasurable u (volume.restrict (evolutionPastOpenCylinder Ω γ τ)) ∧
    (∀ᵐ p ∂volume.restrict (evolutionPastOpenCylinder Ω γ τ), |u p| ≤ C) ∧
    (∀ ψ,
      IntegrableOn ψ (evolutionPastOpenCylinder Ω γ τ) volume →
      Tendsto (fun j => ∫ p in evolutionPastOpenCylinder Ω γ τ, v (ν j) p * ψ p)
        atTop (𝓝 (∫ p in evolutionPastOpenCylinder Ω γ τ, u p * ψ p))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (V ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' evolutionPastOpenCylinder Ω γ τ) ∧
    u =ᵐ[volume.restrict (evolutionPastOpenCylinder Ω γ τ)] V ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ τ, |V p| ≤ C) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ τ, transportedForwardOperator B b V p = 0) := by
    have hv := fun j => (hfamily (seqε j)).1
    have hb := fun j => (hfamily (seqε j)).2.1
    let : SecondCountableTopology (KineticPoint n) :=
      (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
    let U := evolutionPastOpenCylinder Ω γ τ
    have hU := isOpen_evolutionPastOpenCylinder
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 τ
    have hUS : U ⊆ evolutionPastClosedCylinder Ω γ τ :=
      fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
    have hva : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U) := fun j =>
      ((hv j).2.1.mono hUS).aestronglyMeasurable hU.measurableSet
    have hba : ∀ j, ∀ᵐ p ∂volume.restrict U, |v j p| ≤ C := fun j => by
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hb j p (hUS hp)
    obtain ⟨u, ν, hν, hua, hub, hlim⟩ := exists_sigmaFinite_bounded_weak_subsequence
      (volume.restrict U) v C hC hva hba
    have hw := weak_transport_equation_of_vanishing_viscosity n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth
      hb_lipschitz hb_coercive τ (fun j => 1 / ((ν j : ℝ) + 1))
      (fun j => by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop) (fun j => v (ν j)) u C hC
      (fun j => classical_viscous_terminalSolution_isWeak
        (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hB_smooth hB_symm hb_smooth (hv (ν j)))
      (fun j => hba (ν j)) hua hub hlim
    obtain ⟨V, hV, hrep⟩ := exists_smooth_kinetic_representative hlam hB_smooth hB_ell
      hb_smooth hm hb_coercive U hU u hw
    have hc := by
      have hc := hV.continuousOn.comp (evolutionHomeomorph n).symm.continuous.continuousOn
        (fun p hp => by simpa using hp)
      simpa [Function.comp_def, Homeomorph.apply_symm_apply] using hc
    refine ⟨u, V, ν, hν, hua, hub, hlim, hV, hrep, ?_, ?_⟩
    · have hh := bounded_weak_limit_abs_sub_le_on_open U U hU Subset.rfl
        (fun j => v (ν j)) u V C 0 C (fun j => hva (ν j)) (fun j => hba (ν j))
        hua hub hlim hc hrep (fun j p hp => by simpa using hb (ν j) p (hUS hp))
      simpa using hh
    · exact transportedForwardOperator_eq_zero_of_smooth_weak hB_smooth hB_symm
        hb_smooth hU hw hV hrep
  have hva : ∀ j, AEStronglyMeasurable (v (ν j)) (volume.restrict U) := fun j =>
    ((hfamily (seqε (ν j))).1.2.1.mono hUS).aestronglyMeasurable hU.measurableSet
  have hba : ∀ j, ∀ᵐ p ∂volume.restrict U, |v (ν j) p| ≤ C := fun j => by
    filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
    grind
  have hcV := by
    have hc := hV.continuousOn.comp (evolutionHomeomorph n).symm.continuous.continuousOn
      (fun p hp => by simpa using hp)
    simpa [Function.comp_def, Homeomorph.apply_symm_apply] using hc
  have ht := uniform_viscous_boundary_traces hΩ hγ hlam hB_ell hb_lipschitz τ F hF
    family (fun ε => (hfamily ε).1)
  have htrace : ∀ p ∈ S, p ∉ U → ∀ η, 0 < η →
      ∃ O, IsOpen O ∧ p ∈ O ∧
        ∀ q ∈ O ∩ U, |V q - w p| ≤ η := by
    intro p hp hpi η hη
    have hfaces : p ∈ evolutionTerminalClosure Ω γ τ ∨
        p ∈ evolutionLateralFrontier Ω γ τ := by
      by_cases he : p.time = τ
      · exact Or.inl ⟨he, by simpa [← he] using hp.2⟩
      · right
        refine ⟨hp.1, ?_⟩
        rw [(isOpen_movingDomain hΩo p.time).frontier_eq]
        refine ⟨hp.2, ?_⟩
        intro hi
        exact hpi ⟨lt_of_le_of_ne hp.1 he, hi⟩
    rcases hfaces with hterm | hlat
    · obtain ⟨O, hO, hpO, hbO⟩ := ht.1 p hterm η hη
      refine ⟨O, hO, hpO, ?_⟩
      have hh := bounded_weak_limit_abs_sub_le_on_open U (O ∩ U) (hO.inter hU)
        inter_subset_right (fun j => v (ν j)) u V C
        (F (p.position, p.velocity)) η hva hba hua hub hlim hcV hrep
        (fun j q hq => hbO (seqε (ν j)) q ⟨hq.1, hUS hq.2⟩)
      simpa only [hw.2.2.2.2.1 p hterm] using hh
    · obtain ⟨O, hO, hpO, hbO⟩ := ht.2 p hlat η hη
      refine ⟨O, hO, hpO, ?_⟩
      have hh := bounded_weak_limit_abs_sub_le_on_open U (O ∩ U) (hO.inter hU)
        inter_subset_right (fun j => v (ν j)) u V C 0 η hva hba hua hub hlim hcV hrep
        (fun j q hq => by
          simpa using hbO (seqε (ν j)) q ⟨hq.1, hUS hq.2⟩)
      simpa only [hw.2.2.2.2.2 p hlat] using hh
  let candidate := fun p => if p ∈ U then V p else w p
  have hgerm : ∀ p ∈ U, candidate =ᶠ[𝓝 p] V := by
    intro p hp
    filter_upwards [hU.mem_nhds hp] with q hq
    exact ite_eq_left (show q ∈ U from hq)
  have hclass : IsClassicalTerminalSolution Ω γ B b τ F candidate := by
    refine ⟨⟨C, hC, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hi : p ∈ U
      · simpa [candidate, ite_eq_left hi] using hVC p hi
      · simpa [candidate, ite_eq_right hi] using (hfamily ⟨1, one_pos, le_rfl⟩).2.1 p hp
    · exact continuousOn_interior_patch U S hU hUS V w hcV hw.2.1 htrace
    · rw [evolutionPastInteriorRaw_eq_image]
      apply contDiffOn_comp_evolutionHomeomorph_iff.mp
      apply hV.congr
      intro x hx
      exact ite_eq_left (show evolutionHomeomorph n x ∈ U from hx)
    · intro p hp
      simpa only [viscousTransportedOperator_zero, hVE p hp] using
        viscousTransportedOperator_congr_germ B b 0 (hgerm p hp)
    · intro p hp
      have hi : p ∉ U := fun h => (ne_of_lt h.1) hp.1
      simpa [candidate, ite_eq_right hi] using hw.2.2.2.2.1 p hp
    · intro p hp
      have hf := hp.2
      rw [(isOpen_movingDomain hΩo p.time).frontier_eq] at hf
      have hi : p ∉ U := fun h => hf.2 h.2
      simpa [candidate, ite_eq_right hi] using hw.2.2.2.2.2 p hp
  have hzero := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F candidate).mpr hclass
  refine ⟨candidate, hclass, ?_, ?_⟩
  · intro D hD hFD
    exact classical_abs_le_const hΩo hγ.1 hlam hB_ell hb_lipschitz
      le_rfl zero_le_one hzero hFD
  · intro z hz
    exact classical_unique hΩo hγ.1 hlam hB_ell hb_lipschitz le_rfl zero_le_one
      ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F z).mpr hz) hzero

end HypoellipticAleksandrov.KineticAleksandrov

/-! # The master kernel from the characterized terminal measures

The only hypothesis here is the joint measurability of the terminal measures.
Support and mass come from the construction of the terminal measures; the fixed-time fibers
are the same kernels as in `FixedFiberMeasure`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov
open HypoellipticAleksandrov Set MeasureTheory
open scoped ProbabilityTheory

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The ambient master is literally the family of terminal measures, with joint measurability
supplied explicitly. -/
def constructionTerminalKernel (hJoint : Measurable (fun q : EvolutionQuery Ω γ => μ q)) :
    MovingFiberKernel Ω γ where
  master := ⟨μ, hJoint⟩
  terminal_support q := (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).2.1
  mass_le_one q := (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).1

/-- The fiber identification follows from the identical map/comap constructions. -/
theorem constructionTerminalKernel_fiber_eq
    hJoint
    σ τ hστ :
    (constructionTerminalKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hJoint).fiberKernel
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ = κ σ τ hστ := rfl

end EvolutionData
end HypoellipticAleksandrov.KineticAleksandrov

/-! # Clause-by-clause assembly of the terminal evolution

Every clause is assembled for the same integral operators and the same characterized
master measures. Composition and joint measurability remain explicit premises.
This module performs no analytic limit.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set MeasureTheory SectionTwo
open scoped ProbabilityTheory

section EvolutionData
variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Assemble every conjunct using one operator and one master-kernel witness.
The premises are the composition identity and the joint measurability of the master kernel;
the marginal package is consumed directly. -/
theorem construction_terminalEvolution_assembly
    (hComp : ∀ σ r τ hσr hrτ,
      P₀ σ τ (hσr.trans hrτ) = (P₀ σ r hσr).comp (P₀ r τ hrτ))
    (hKComp : ∀ σ r τ hσr hrτ,
      κ σ τ (hσr.trans hrτ) = κ r τ hrτ ∘ₖ κ σ r hσr)
    (hJoint : Measurable (fun q => μ q)) :
    ∃ P : TerminalOperatorFamily Ω γ,
      ∃ K,
        (∀ τ F,
          IsSmoothCompactTerminalDatum Ω γ τ F →
            ∃ u,
              IsClassicalTerminalSolution Ω γ B b τ F u ∧
              (∀ σ hστ
                  p,
                u ⟨σ, p.1.1, p.1.2⟩ =
                  P σ τ hστ (terminalStateDatum F) p) ∧
              (∀ v,
                IsClassicalTerminalSolution Ω γ B b τ F v →
                  EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
        (∀ σ,
          P σ σ le_rfl =
            LinearMap.id) ∧
        (∀ σ τ hστ
            f,
          0 ≤ f → 0 ≤ P σ τ hστ f) ∧
        (∀ σ τ hστ,
          P σ τ hστ 1 ≤
            1) ∧
        (∀ σ r τ hσr hrτ,
          P σ τ (hσr.trans hrτ) =
            (P σ r hσr).comp (P r τ hrτ)) ∧
        (∀ σ τ hστ
            p
            f,
          P σ τ hστ f p =
            ∫ q, f q ∂(K.fiberKernel
              (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
              σ τ hστ p)) ∧
        (∀ q,
          (K.master q).restrict (evolutionStateSet Ω γ q.1.2.1) =
            K.master q) ∧
        (∀ q, K.master q Set.univ ≤ 1) ∧
        (∀ E
            (hE : MeasurableSet E),
          let _ := hE
          Measurable (fun q => K.master q E)) ∧
        (∀ σ τ hστ
            p,
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
            σ τ hστ p Set.univ ≤ 1) ∧
        MovingFiberKernel.HasEndpoint K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        MovingFiberKernel.HasComposition K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        (∀ (hBz : ∀ σ y z z', B σ y z = B σ y z'),
          let _ := hBz
          IsTranslationCovariantEvolution Ω γ
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K) ∧
        IsDomainMonotoneEvolution Ω γ B b K ∧
        HasParabolicMarginalBundle Ω γ
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K
 := by
  let K := constructionTerminalKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hJoint
  have hK (q : EvolutionQuery Ω γ) : K.master q = μ q := rfl
  have hComposition : K.HasComposition
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) := by
    intro σ r τ hσr hrτ
    exact hKComp σ r τ hσr hrτ
  have hBasic := terminalOperators_basic n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
  refine ⟨P₀, K, ?_, hBasic.1, hBasic.2.1, hBasic.2.2.1, ?_, ?_,
    K.terminal_support, K.mass_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact terminalOperators_classical n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
  · exact hComp
  · exact fun σ τ hστ p f => terminalOperators_apply n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ f p
  · exact K.jointlyMeasurable_apply
  · exact K.fiberKernel_mass_le_one (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
  · exact hBasic.2.2.2
  · exact hComposition
  · exact terminalKernel_translation_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK
  · exact terminalKernel_domain_domination_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK
  · intro hBz
    have hCK := parabolicMarginalKernel_comp_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK hBz hComposition
    have hQ := marginalOperators_apply K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
    refine ⟨marginalOperators K (measurableSet_of_isAdmissibleEvolutionDomain hΩ), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq n hn lam Lam m L_b hlam hlamLam
          hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K
          hK hBz
    · intro σ
      refine LinearMap.ext fun f => BoundedBorel.ext fun y => ?_
      rw [hQ, parabolicMarginalKernel_self_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb
        Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK,
        ProbabilityTheory.Kernel.id_apply, integral_dirac']
      rfl
      exact f.measurable.stronglyMeasurable
    · exact fun σ τ hστ f hf =>
        fun y => by
          rw [BoundedBorel.zero_apply, marginalOperators_apply]
          exact integral_nonneg hf
    · exact fun σ τ hστ =>
        fun y => by
          rw [marginalOperators_apply]
          simp
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using
            (parabolicMarginalKernel_univ_le_one K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y))
    · intro σ r τ hσr hrτ
      refine LinearMap.ext fun f => BoundedBorel.ext fun y => ?_
      have h1 := isFiniteKernel_parabolicMarginalKernel K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ r hσr
      have h2 := isFiniteKernel_parabolicMarginalKernel K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ
      rw [LinearMap.comp_apply, hQ, hQ, hCK σ r τ hσr hrτ,
        ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel f _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
      exact (hQ r τ hrτ f y').symm
    · exact fun σ τ hστ y f => hQ σ τ hστ f y
    · exact fun E hE => by
          have h : (parabolicMarginalAmbientMeasure K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) · E) =
              fun q => K.master (parabolicQueryLift q) {p | p.1 ∈ E} := by
            funext q
            rw [parabolicMarginalAmbientMeasure_eq, MovingFiberKernel.firstMarginal_apply _ _ _ hE]
          rw [h]
          exact (K.master.measurable_coe (measurable_fst hE)).comp (by
              apply Measurable.subtype_mk
              show Measurable fun q : ParabolicEvolutionQuery Ω γ =>
                ((q.1.1, (q.1.2.1, (q.1.2.2, (0 : PDE.Vec n)))) : RawEvolutionQuery n)
              fun_prop)
    · exact parabolicMarginalKernel_self_of_master_eq n hn lam Lam m L_b hlam hlamLam hm
        hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK
    · exact hCK
    · intro τ F hF
      obtain ⟨V, hV1, hV2, hV3⟩ := exists_classical_terminalMarginal_of_master_eq n hn lam Lam m L_b
        hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz
        hb_coercive hEx K hK hBz τ F hF
      exact ⟨V, hV1, fun σ hστ y =>
        (hV2 σ hστ y).trans (hQ σ τ hστ (terminalPositionDatum F) y).symm, hV3⟩

end EvolutionData
end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set
open scoped MatrixOrder

/-! # Existence of the classical terminal solution and its downstream premise

Viscous existence is discharged by the exhaustion argument. Only classical Dirichlet
solvability on ellipsoids (Lieberman, Theorem 5.14) and Hörmander's hypoellipticity theorem
remain explicit hypotheses.
-/

section
variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
  (hm : 0 < m) (hmLb : m ≤ L_b) (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
  (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (hΩ : IsAdmissibleEvolutionDomain Ω)
  (hγ : IsContinuousPiecewiseC1 γ) (hB_smooth : IsSmoothFullKineticCoefficient B)
  (hB_symm : IsSymmetricFullKineticCoefficient B) (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
  (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
  (hb_coercive : HasUnitDirectionDriftCoercivity m b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive

/-- Bounded classical terminal solutions exist and are unique on the closed past
cylinder, relative only to the Lieberman ellipsoid and Hörmander inputs. -/
theorem exists_classical_terminalSolution
    τ F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ C, 0 ≤ C → (∀ q, |F q| ≤ C) →
        ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  apply exists_classical_terminalSolution_of_viscous n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth
    hb_lipschitz hb_coercive
    (fun τ F hF ε hε hε1 C hC hFC => ?_) τ F hF
  rcases hΩ with hWhole | ⟨c, r, hr, hBall⟩ | ⟨hN, lo, hi, hlohi, hInterval⟩
  · rw [hWhole] at hF ⊢
    exact exists_viscous_terminalSolution_wholeSpace hn hlam hlamLam hm hmLb
      hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hγ
      τ F hF ε hε hε1 C hC hFC
  · rw [hBall] at hF ⊢
    exact exists_viscous_terminalSolution_ball hn hlam hlamLam hm hmLb
      hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hγ hr
      τ F hF ε hε hε1 C hC hFC
  · cases hN
    have hΩ' := by simpa using hInterval
    rw [hΩ', oneDimensionalAxisBox_eq_euclideanBall hlohi] at hF ⊢
    exact exists_viscous_terminalSolution_ball hn hlam hlamLam hm hmLb
      hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hγ (show 0 < (hi - lo) / 2 by linarith)
      τ F hF ε hε hε1 C hC hFC

/-- The existence premise used for the terminal point value and its consumers is discharged
by the existence theorem above, with only the same two hypotheses. -/
theorem classicalTerminalExistence_holds : ClassicalTerminalExistence Ω γ B b :=
      exists_classical_terminalSolution n hn lam Lam m L_b hlam hlamLam hm hmLb
        Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive

end

open HypoellipticAleksandrov.Parabolic MeasureTheory
open scoped ProbabilityTheory

/-! # The terminal evolution, relative to Hörmander and Lieberman

Classical existence, the Riesz measures, integral operators, covariance, domain domination
and the complete marginal theorem are consumed directly. Composition and joint
measurability discharge the earlier integration skeleton below. The final export
has only the Lieberman and Hörmander inputs as explicit premises.
-/

/-- Integration skeleton for the terminal evolution; the composition identity and the joint
measurability of the master kernel remain explicit premises. -/
theorem exists_terminalEvolution_aux
    (hComp : ∀
    n hn
    lam Lam m L_b
    hlam hlamLam
    hm hmLb
    Ω
    γ
    B
    b
    hΩ
    hγ
    hB_smooth
    hB_symm
    hB_ell
    hb_smooth
    hb_lipschitz
    hb_coercive,
      let hEx := classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      let T := terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      ∀ σ r τ hσr hrτ,
        T σ τ (hσr.trans hrτ) = (T σ r hσr).comp (T r τ hrτ))
    (hKComp : ∀
    n hn
    lam Lam m L_b
    hlam hlamLam
    hm hmLb
    Ω
    γ
    B
    b
    hΩ
    hγ
    hB_smooth
    hB_symm
    hB_ell
    hb_smooth
    hb_lipschitz
    hb_coercive,
      let hEx := classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      let T := terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      ∀ σ r τ hσr hrτ,
        T σ τ (hσr.trans hrτ) = T r τ hrτ ∘ₖ T σ r hσr)
    (hJoint : ∀
    n hn
    lam Lam m L_b
    hlam hlamLam
    hm hmLb
    Ω
    γ
    B
    b
    hΩ
    hγ
    hB_smooth
    hB_symm
    hB_ell
    hb_smooth
    hb_lipschitz
    hb_coercive,
      let hEx := classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      Measurable (fun q =>
        terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
          hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q)) :
    SectionTwo.TerminalEvolutionConclusion :=
      fun n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive => construction_terminalEvolution_assembly n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
          (classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
            hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive)
        (hComp n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
          hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive)
        (hKComp n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
          hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive)
        (hJoint n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
          hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive)

/-- The proof of the terminal evolution statement (companion paper, Proposition 2.1), relative
only to classical Dirichlet solvability on ellipsoids (Lieberman, Theorem 5.14) and
Hörmander's hypoellipticity theorem. All intermediate existence, composition and
joint-measurability premises are discharged by proved results. -/
theorem exists_terminalEvolution_of_classical :
    SectionTwo.TerminalEvolutionConclusion := by
  apply exists_terminalEvolution_aux
  · intro n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
    exact terminalOperators_comp n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      (classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive )
  · intro n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
    exact terminalFiberKernel_comp n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      (classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive )
  · intro n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
    exact measurable_terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      (classicalTerminalExistence_holds n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive )

end HypoellipticAleksandrov.KineticAleksandrov
