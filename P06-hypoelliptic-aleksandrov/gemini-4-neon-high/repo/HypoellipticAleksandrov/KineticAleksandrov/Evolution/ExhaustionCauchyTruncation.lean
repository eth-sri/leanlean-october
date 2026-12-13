module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriers
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TruncationBarriers
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierIntervalGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Homeomorph.Defs
public import HypoellipticAleksandrov.KineticAleksandrov.EllipsoidDirichlet
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.SpatialBlock
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Matrix
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

variable (n : ℕ)

section
open Filter Set
open scoped Topology MatrixOrder
section
variable {n : ℕ}

/-- The collar scale: the compact support of a terminal datum of the moving ball lies at positive
distance from the terminal boundary, so some `d_* < r/4` has `2 d_* ≤` that distance. -/
theorem exists_collar_scale {c : Vec n} {r : ℝ} (hr : 0 < r) {γ : ℝ → Vec n}
    {τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum (euclideanBall c r) γ τ F) :
    ∃ d : ℝ, 0 < d ∧ d < r / 4 ∧ ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * d ≤ r - vecEuclideanNorm (q.1 - (γ τ + c)) := by
  have hcpt := hF.2.1.isCompact
  have hcont : Continuous (fun q : EvolutionAmbientState n =>
      r - vecEuclideanNorm (q.1 - (γ τ + c))) :=
    continuous_const.sub (continuous_vecEuclideanNorm.comp
      (continuous_fst.sub continuous_const))
  obtain ⟨m, hm, hmle⟩ := hcpt.exists_forall_le' (a := 0) hcont.continuousOn (fun q hq => by
    have h1 := (hF.2.2 hq).1
    have h2 := mem_movingDomain_euclideanBall_iff.mp h1
    have h3 : vecEuclideanNorm (q.1 - (γ τ + c)) < r := by
      unfold vecEuclideanNorm
      exact (Real.sqrt_lt' hr).mpr h2
    linarith)
  refine ⟨min (m / 2) (r / 8), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun q hq => ?_⟩
  have := hmle q hq
  have h2 : min (m / 2) (r / 8) ≤ m / 2 := min_le_left _ _
  linarith

/-- Terminal trace from a uniform terminal window: if `|u_i - F| ≤ (τ - σ) M` for all `i` on the
past cylinder near the terminal time, then the terminal trace at a terminal point is uniform. -/
theorem terminal_trace_of_window {ι : Type*} {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} {τ : ℝ} (F : BoundedBorel (EvolutionAmbientState n))
    (hF : Continuous (F : EvolutionAmbientState n → ℝ)) (u : ι → KineticPoint n → ℝ)
    {M δ₀ : ℝ} (hM0 : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hwin : ∀ i, ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, τ - δ₀ < p.time →
      |u i p - F (p.position, p.velocity)| ≤ (τ - p.time) * M)
    {p₀ : KineticPoint n} (hp₀ : p₀.time = τ) {η : ℝ} (hη : 0 < η) :
    ∃ O : Set (KineticPoint n), IsOpen O ∧ p₀ ∈ O ∧
      ∀ i, ∀ p ∈ O ∩ evolutionPastClosedCylinder Ω γ τ,
        |u i p - F (p₀.position, p₀.velocity)| ≤ η := by
  have hK : 0 < η / (2 * (M + 1)) := by positivity
  set δ := min δ₀ (η / (2 * (M + 1))) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hK
  have hFe :=
    hF.comp (continuous_position.prodMk continuous_velocity)
  refine ⟨{p | τ - δ < p.time} ∩
    {p | |F (p.position, p.velocity) - F (p₀.position, p₀.velocity)| < η / 2}, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const continuous_time).inter
      (isOpen_lt ((hFe.sub continuous_const).abs) continuous_const)
  · refine ⟨?_, ?_⟩
    · show τ - δ < p₀.time
      rw [hp₀]
      linarith
    · show |F (p₀.position, p₀.velocity) - F (p₀.position, p₀.velocity)| < η / 2
      simp only [sub_self, abs_zero]
      linarith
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
theorem uniform_viscous_boundary_traces {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : Vec n → Vec n}
    (hb : HasEuclideanLipschitzDrift Lb b)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    (u : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → KineticPoint n → ℝ)
    (hu : ∀ ε, IsClassicalViscousTerminalSolution Ω γ B b ε.1 τ F (u ε)) :
    (∀ p₀ ∈ evolutionTerminalClosure Ω γ τ, ∀ η : ℝ, 0 < η →
      ∃ O : Set (KineticPoint n), IsOpen O ∧ p₀ ∈ O ∧
        ∀ ε, ∀ p ∈ O ∩ evolutionPastClosedCylinder Ω γ τ,
          |u ε p - F (p₀.position, p₀.velocity)| ≤ η) ∧
    (∀ p₀ ∈ evolutionLateralFrontier Ω γ τ, ∀ η : ℝ, 0 < η →
      ∃ O : Set (KineticPoint n), IsOpen O ∧ p₀ ∈ O ∧
        ∀ ε, ∀ p ∈ O ∩ evolutionPastClosedCylinder Ω γ τ,
          |u ε p| ≤ η) := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_terminalDatum_operator_bound hlam hB hb τ F hF
  obtain ⟨C, -, hC⟩ := F.exists_bound
  have hFc := hF.1.continuous
  rcases eq_univ_or_exists_euclideanBall_of_isAdmissibleEvolutionDomain hΩ with
    rfl | ⟨c, r, hr, rfl⟩
  · refine ⟨fun p₀ hp₀ η hη => ?_, fun p₀ hp₀ η hη => ?_⟩
    · refine terminal_trace_of_window F hFc u hM0 one_pos (fun i p hp ht => ?_) hp₀.1 hη
      exact wholeSpace_terminalDatum_bound hlam hB hb rfl (τ - 1) τ (by linarith) F hF i.1
        i.2.1.le i.2.2 M hM0 (fun q _ => hM i.1 i.2.1.le i.2.2 q) (u i) (hu i) p
        ⟨by linarith, hp.1, hp.2⟩
    · exfalso
      have h := hp₀.2
      rw [movingDomain_univ, frontier_univ] at h
      exact notMem_empty _ h
  · obtain ⟨d, hd, hdr, hsupp⟩ := exists_collar_scale hr hF
    refine ⟨fun p₀ hp₀ η hη => ?_, fun p₀ hp₀ η hη => ?_⟩
    · obtain ⟨L, hL, hγL⟩ := exists_evolution_curve_lipschitzOn hγ (τ - 1) τ (by linarith)
      have hL1 : 0 < d / (1 + L) := div_pos hd (by linarith)
      refine terminal_trace_of_window F hFc u hM0 (lt_min one_pos hL1)
        (fun i p hp ht => ?_) hp₀.1 hη
      have hslab : p ∈ movingClosedSlab (euclideanBall c r) γ (τ - 1) τ :=
        ⟨by linarith [min_le_left (1 : ℝ) (d / (1 + L))], hp.1, hp.2⟩
      exact (two_barriers_on_finite_slab hr hγ (τ - 1) τ (by linarith) L hL hγL hlam hB hb
        i.2.1.le i.2.2 hF d hd hdr hsupp C M hC (fun q _ => hM i.1 i.2.1.le i.2.2 q)
        (hu i)).2 p hslab (by linarith [min_le_right (1 : ℝ) (d / (1 + L))])
    · have hpτ : p₀.time ≤ τ := hp₀.1
      obtain ⟨L, hL, hγL⟩ := exists_evolution_curve_lipschitzOn hγ (p₀.time - 1) τ
        (by linarith)
      have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
      have hW := barrierW_pos hκ hd
      have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
      have hDc : Continuous (fun p : KineticPoint n =>
          r - vecEuclideanNorm (p.position - (γ p.time + c))) :=
        continuous_const.sub (continuous_vecEuclideanNorm.comp
          (continuous_position.sub ((hγ.1.comp continuous_time).add continuous_const)))
      have hwc : Continuous (barrierW (collarKappa L lam)) := by
        unfold barrierW
        fun_prop
      have hD0 : r - vecEuclideanNorm (p₀.position - (γ p₀.time + c)) = 0 := by
        have hS := vecNormSq_eq_of_mem_frontier_movingDomain hp₀.2
        have : vecEuclideanNorm (p₀.position - (γ p₀.time + c)) = r := by
          unfold vecEuclideanNorm
          rw [hS, Real.sqrt_sq hr.le]
        linarith
      have hw0 : barrierW (collarKappa L lam) 0 = 0 := by simp [barrierW]
      refine ⟨{p | p₀.time - 1 < p.time} ∩
        {p | C * barrierW (collarKappa L lam)
          (r - vecEuclideanNorm (p.position - (γ p.time + c))) <
            η * barrierW (collarKappa L lam) d}, ?_,
        ⟨(by show p₀.time - 1 < p₀.time; linarith), ?_⟩, ?_⟩
      · exact (isOpen_lt continuous_const continuous_time).inter
          (isOpen_lt (continuous_const.mul (hwc.comp hDc)) continuous_const)
      · show C * barrierW (collarKappa L lam)
          (r - vecEuclideanNorm (p₀.position - (γ p₀.time + c))) <
            η * barrierW (collarKappa L lam) d
        rw [hD0, hw0, mul_zero]
        exact mul_pos hη hW
      · rintro i p ⟨⟨hpt, hpD⟩, hcyl⟩
        have hpt' := hpt
        have hpD' := hpD
        have hslab : p ∈ movingClosedSlab (euclideanBall c r) γ (p₀.time - 1) τ :=
          ⟨hpt'.le, hcyl.1, hcyl.2⟩
        have h1 := (two_barriers_on_finite_slab hr hγ (p₀.time - 1) τ (by linarith) L hL hγL
          hlam hB hb i.2.1.le i.2.2 hF d hd hdr hsupp C M hC
          (fun q _ => hM i.1 i.2.1.le i.2.2 q) (hu i)).1 p hslab
        have h2 : C * min 1 (barrierW (collarKappa L lam)
            (r - vecEuclideanNorm (p.position - (γ p.time + c))) /
              barrierW (collarKappa L lam) d) ≤
            C * (barrierW (collarKappa L lam)
            (r - vecEuclideanNorm (p.position - (γ p.time + c))) /
              barrierW (collarKappa L lam) d) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
        have h3 : C * (barrierW (collarKappa L lam)
            (r - vecEuclideanNorm (p.position - (γ p.time + c))) /
              barrierW (collarKappa L lam) d) < η := by
          rwa [← mul_div_assoc, div_lt_iff₀ hW]
        linarith
end

end

section
open scoped MatrixOrder ContDiff Matrix
section
variable (r R : ℝ)
include r R

/-- The matrix `diag(r⁻² I, R⁻² I)` of the straightened truncation ellipsoid. -/
def straightenedEllipsoidMatrix : Mat (n + n) :=
  viscousBlockMatrix ((r ^ 2)⁻¹ • (1 : Mat n)) ((R ^ 2)⁻¹)

/-- Block form of the quadratic form of the ellipsoid matrix. -/
theorem vecDot_straightenedEllipsoidMatrix_mulVec (x : Vec (n + n)) :
    vecDot x (straightenedEllipsoidMatrix n r R *ᵥ x) =
      vecNormSq (spatialY x) / r ^ 2 + vecNormSq (spatialZ x) / R ^ 2 := by
  rw [straightenedEllipsoidMatrix, vecDot_viscousBlockMatrix_mulVec]
  simp only [smul_mulVec, one_mulVec, vecDot, vecNormSq, Pi.smul_apply,
    smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The straightened ellipsoid matrix is positive definite and its open ellipsoid is
`{|Y|² / r² + |z|² / R² < 1}`. -/
theorem straightenedEllipsoid_characterization (hr : 0 < r) (hR : 0 < R) :
    (straightenedEllipsoidMatrix n r R).PosDef ∧
    ∀ x : Vec (n + n),
      x ∈ openEllipsoid (straightenedEllipsoidMatrix n r R) ↔
        vecNormSq (spatialY x) / r ^ 2 + vecNormSq (spatialZ x) / R ^ 2 < 1 := by
  refine ⟨?_, fun x => ?_⟩
  · exact viscousBlockMatrix_posDef (PosDef.one.smul (inv_pos.2 (pow_pos hr 2)))
      (inv_pos.2 (pow_pos hR 2))
  · change vecDot x (straightenedEllipsoidMatrix n r R *ᵥ x) < 1 ↔ _
    rw [vecDot_straightenedEllipsoidMatrix_mulVec]

end

section TerminalDatum

variable {n : ℕ}

/-- The affine terminal-coordinate homeomorphism `(Y, z) ↦ (c + Y, z)`. -/
def terminalCoordinateHomeomorph (c : Vec n) :
    Vec (n + n) ≃ₜ (Vec n × Vec n) where
  toFun x := (c + spatialY x, spatialZ x)
  invFun p := spatialPack (p.1 - c) p.2
  left_inv x := by simp
  right_inv p := by simp
  continuous_toFun :=
    ((contDiff_const.add contDiff_spatialY).prodMk (contDiff_spatialZ (m := 0))).continuous
  continuous_invFun :=
    (contDiff_spatialPack (contDiff_fst.sub contDiff_const) contDiff_snd (m := 0)).continuous

/-- The transformed terminal datum `x ↦ F (c + Y, z)` of a smooth datum is smooth. -/
theorem contDiff_terminalDatum (c : Vec n) {F : Vec n × Vec n → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec (n + n) => F (c + spatialY x, spatialZ x)) :=
  hF.comp ((contDiff_const.add contDiff_spatialY).prodMk contDiff_spatialZ)

/-- The transformed terminal datum of a compactly supported datum has compact support: the
affine terminal-coordinate map is a homeomorphism, hence proper. -/
theorem hasCompactSupport_terminalDatum (c : Vec n) {F : Vec n × Vec n → ℝ}
    (hF : HasCompactSupport F) :
    HasCompactSupport (fun x : Vec (n + n) => F (c + spatialY x, spatialZ x)) :=
  hF.comp_homeomorph (terminalCoordinateHomeomorph c)

end TerminalDatum

section Exhaustion

variable {n : ℕ}

end Exhaustion

section AnchorPremises

variable {n : ℕ} {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}

/-- Every premise of the smooth-data Dirichlet solvability theorem
(`exists_isClassicalBackwardDirichletSolution_openEllipsoid_uniqueOn_of_lieberman`) that concerns
the geometry, the straightened coefficient, the drift and the transformed terminal datum, in
dimension `N = n + n`, for the ellipsoid matrix `Q = diag(r⁻² I, R⁻² I)`, the coefficient
`straightenedCoefficient B g ε`, the drift `straightenedDrift b g`, the constants
`min(lam, ε) ≤ max(Lam, ε)` and the datum `φ(x) = F (g(τ) + Y, z)`.  The order of the
conjuncts is that of the theorem's binders `hQ`, `hlam`, `hlamLam`, `haSymm`, `haSmooth`,
`haLower`, `haUpper`, `hbSmooth`, `hφSmooth`, `hφCompact`; the support inclusion
`hφSupport` and `r₀ < r₁` are supplied data and are not repeated. -/
theorem straightened_base_premises
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (g : ℝ → Vec n) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ε : ℝ) (hε : 0 < ε)
    (τ : ℝ) {F : Vec n × Vec n → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    (straightenedEllipsoidMatrix n r R).PosDef ∧
    0 < min lam ε ∧ min lam ε ≤ max Lam ε ∧
    (∀ s x, (straightenedCoefficient B g ε s x).IsSymm) ∧
    IsSmoothCoefficient (straightenedCoefficient B g ε) ∧
    (∀ s x, min lam ε • (1 : Mat (n + n)) ≤ straightenedCoefficient B g ε s x) ∧
    (∀ s x, straightenedCoefficient B g ε s x ≤ max Lam ε • (1 : Mat (n + n))) ∧
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : TimeVelocity (n + n) => straightenedDrift b g q.1 q.2) ∧
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Vec (n + n) => F (g τ + spatialY x, spatialZ x)) ∧
    HasCompactSupport (fun x : Vec (n + n) => F (g τ + spatialY x, spatialZ x)) := by
  obtain ⟨hsm, hsy, hlo, hup, hdr⟩ :=
    straightenedCoefficient_bounds_smooth hB_smooth hB_symm hB_ell hb_smooth g hg ε
  obtain ⟨h0, h1⟩ := straightened_ellipticity_constants hlam hlamLam hε
  exact ⟨(straightenedEllipsoid_characterization n r R hr hR).1, h0, h1, hsy, hsm, hlo, hup,
    hdr, contDiff_terminalDatum (g τ) hF, hasCompactSupport_terminalDatum (g τ) hFc⟩

end AnchorPremises
end

section
open Set
open scoped Topology
section
variable {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
include hr hR

/-- The actual straightened ellipsoid is open. -/
theorem isOpen_straightenedEllipsoid :
    IsOpen (openEllipsoid (straightenedEllipsoidMatrix n r R)) := by
  have he :=
    ext fun x => (straightenedEllipsoid_characterization n r R hr hR).2 x
  rw [he]
  exact isOpen_lt
    (((continuous_vecNormSq.comp (contDiff_spatialY (m := 0)).continuous).div_const _).add
      ((continuous_vecNormSq.comp (contDiff_spatialZ (m := 0)).continuous).div_const _))
    continuous_const

/-- The actual straightened ellipsoid is bounded in the inherited topology; its geometric
characterization still uses the Euclidean block norms. -/
theorem isBounded_straightenedEllipsoid :
    Bornology.IsBounded (openEllipsoid (straightenedEllipsoidMatrix n r R)) := by
  let H := terminalCoordinateHomeomorph (0 : Vec n)
  have hc : IsCompact (H ⁻¹'
      (Metric.closedBall (0 : Vec n) r ×ˢ Metric.closedBall (0 : Vec n) R)) :=
    H.isCompact_preimage.mpr ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine hc.isBounded.subset ?_
  intro x hx
  have hsum := (straightenedEllipsoid_characterization n r R hr hR).2 x |>.mp hx
  have hY : vecNormSq (spatialY x) < r ^ 2 := by
    have := div_nonneg (vecNormSq_nonneg (spatialZ x)) (sq_nonneg R)
    exact (div_lt_one (sq_pos_of_pos hr)).mp (by linarith)
  have hZ : vecNormSq (spatialZ x) < R ^ 2 := by
    have := div_nonneg (vecNormSq_nonneg (spatialY x)) (sq_nonneg r)
    exact (div_lt_one (sq_pos_of_pos hR)).mp (by linarith)
  have hball {s : ℝ} (hs : 0 < s) (y : Vec n) (hy : vecNormSq y < s ^ 2) :
      y ∈ Metric.closedBall (0 : Vec n) s := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hs.le]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq ((sq_apply_le_vecNormSq y i).trans hy.le) hs.le
  change (0 + spatialY x, spatialZ x) ∈
    Metric.closedBall (0 : Vec n) r ×ˢ Metric.closedBall (0 : Vec n) R
  simp only [zero_add, mem_prod]
  exact ⟨hball hr _ hY, hball hR _ hZ⟩
end

end

section
open Set
open scoped MatrixOrder Matrix.Norms.Elementwise
/-- Every actual straightened finite Dirichlet solution has the original datum bound,
independent of the curve, both ellipsoid radii, and positive viscosity. -/
theorem abs_le_straightened_dirichlet {n : ℕ} {lam Lam : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a τ r R : ℝ} (haτ : a < τ) (hr : 0 < r) (hR : 0 < R)
    {g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {ε : ℝ} (hε : 0 ≤ ε) (F : BoundedBorel (EvolutionAmbientState n))
    (u : TimeVelocity (n + n) → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u)
    {C : ℝ} (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∀ q ∈ scalarParabolicClosedCylinder a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R)), |u q| ≤ C := by
  apply abs_le_of_classicalBackwardDirichlet_zero
    (isOpen_straightenedEllipsoid n hr hR) (isBounded_straightenedEllipsoid n hr hR)
    haτ (straightenedCoefficient B g ε) (straightenedDrift b g)
    (isSmoothCoefficient_straightenedCoefficient hBs hg ε).continuous
    (contDiff_straightenedDrift hbs hg).continuous
    (fun s x => ?_) _ u hu hC (fun x _ => hFC _)
  rw [straightenedCoefficient_apply]
  exact viscousBlockMatrix_posSemidef
    (posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) hε
end

end HypoellipticAleksandrov.KineticAleksandrov
