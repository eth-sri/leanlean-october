module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonGrowth
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Pointwise calculus for the transported moving-domain maximum principle

Scalar Hessian calculations are applied to the diffused slice. No mixed or
second time derivatives are required.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open Filter Set Matrix
open scoped MatrixOrder Topology

/-- Pointwise maximum calculus for the transported operator, with only the
anisotropic derivatives used by the source. -/
theorem transportedForwardOperator_nonpos_of_slice_localMax {d : ℕ}
    {B} {b}
    {u} {p : KineticPoint d}
    (htime : kineticTimeDerivative u p ≤ 0)
    (hv : ContDiffAt ℝ 2 (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (hz : DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hvmax : IsLocalMax (fun y => u ⟨p.time, y, p.velocity⟩) p.position)
    (hzmax : IsLocalMax (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : (B p.time p.position p.velocity).PosSemidef) :
    transportedForwardOperator B b u p ≤ 0 := by
  rw [transportedForwardOperator_apply,
    show kineticVelocityGradient u p = 0 from by
        ext i
        change fderiv ℝ (u ⟨p.time, p.position, ·⟩)
          p.velocity (PDE.basisVec i) = 0
        rw [hzmax.hasFDerivAt_eq_zero hz.hasFDerivAt]
        rfl]
  simp [PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact add_nonpos htime (by
      have heq : scalarSpatialHessian (fun z => u ⟨z.1, z.2, p.velocity⟩) (p.time, p.position) = diffusedHessian u p := rfl
      rw [← heq]
      exact HypoellipticAleksandrov.Parabolic.matrixContraction_nonpos_of_psd_neg hB
        (HypoellipticAleksandrov.Parabolic.neg_scalarSpatialHessian_posSemidef_of_spatial_localMax hv hvmax)
        (HypoellipticAleksandrov.Parabolic.scalarSpatialHessian_isSymm_of_contDiffAt hv))

/-!
# Compact moving tubes for maximum attainment

The velocity carrier is the existing translated evolution domain. Position
truncation uses the explicit Euclidean ball, not the inherited product metric.
-/

section
variable {d : ℕ}

/-- The finite closed moving tube with unrestricted transported coordinate. -/
def maximumClosedTube (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d)
    (a b : ℝ) : Set (KineticPoint d) :=
  {p | p.time ∈ Icc a b ∧ p.position ∈ closure (movingDomain Ω γ p.time)}

/-- The finite open moving tube with unrestricted transported coordinate. -/
def maximumOpenTube (Ω : Set (PDE.Vec d)) (γ : ℝ → PDE.Vec d)
    (a b : ℝ) : Set (KineticPoint d) :=
  {p | p.time ∈ Ioo a b ∧ p.position ∈ movingDomain Ω γ p.time}

/-- A closed moving tube truncated in the transported coordinate is compact. -/
theorem isCompact_maximumClosedTube_truncated
    {Ω} {γ : ℝ → PDE.Vec d} {a b R}
    (hΩ : IsCompact (closure Ω)) (hγ : ContinuousOn γ (Icc a b)) (hR : 0 ≤ R) :
    IsCompact {p ∈ maximumClosedTube Ω γ a b |
      p.velocity ∈ PDE.euclideanClosedBall 0 R} := by
  let f : ℝ × (PDE.Vec d × PDE.Vec d) → KineticPoint d :=
    fun q => ⟨q.1, q.2.1 + γ q.1, q.2.2⟩
  have heq : f '' (Icc a b ×ˢ (closure Ω ×ˢ PDE.euclideanClosedBall 0 R)) =
      {p ∈ maximumClosedTube Ω γ a b |
        p.velocity ∈ PDE.euclideanClosedBall 0 R} := by
    ext p
    constructor
    · rintro ⟨q, ⟨ht, hv, hz⟩, rfl⟩
      refine ⟨⟨ht, ?_⟩, hz⟩
      rw [mem_closure_movingDomain_iff]
      simpa [f] using hv
    · rintro ⟨⟨ht, hv⟩, hz⟩
      refine ⟨(p.time, (p.position - γ p.time, p.velocity)), ⟨ht, ?_, hz⟩, ?_⟩
      · exact mem_closure_movingDomain_iff.mp hv
      · simp [f]
  rw [← heq]
  refine (isCompact_Icc.prod
    (hΩ.prod (PDE.isCompact_euclideanClosedBall 0 hR))).image_of_continuousOn ?_
  change ContinuousOn ((KineticPoint.homeomorphProd d).symm ∘
    (fun q : ℝ × (PDE.Vec d × PDE.Vec d) =>
      (q.1, (q.2.1 + γ q.1, q.2.2)))) _
  apply (KineticPoint.homeomorphProd d).symm.continuous.comp_continuousOn
  apply ContinuousOn.prodMk continuousOn_fst
  apply ContinuousOn.prodMk
  · exact continuousOn_snd.fst.add (hγ.comp continuousOn_fst (fun q hq => hq.1))
  · exact continuousOn_snd.snd

end

/-!
# Positive maximum attainment on a moving tube

The source's two alternatives at spatial infinity provide actual compact
maximum attainment; this is a result, not a premise of comparison.
-/

section
variable {d : ℕ}

/-- Independence of the transported coordinate on a given tube. -/
def IsTransportIndependentOn (u : KineticPoint d → ℝ)
    (K : Set (KineticPoint d)) : Prop :=
  ∀ p ∈ K, ∀ z : PDE.Vec d, u ⟨p.time, p.position, z⟩ = u p

/-- Uniform decay to negative infinity in the explicit Euclidean transported norm. -/
def IsUniformlyNegAtInfinityOn (u : KineticPoint d → ℝ)
    (K : Set (KineticPoint d)) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 ≤ R ∧
    ∀ p ∈ K, R ≤ PDE.vecEuclideanNorm p.velocity → u p ≤ M

/-- Under either spatial-infinity alternative, a positive value yields a positive
maximum on the entire moving tube. -/
theorem exists_positive_isMaxOn_maximumClosedTube
    {Ω} {γ} {a b}
    {u}
    (hΩ : IsCompact (closure Ω)) (hγ : ContinuousOn γ (Icc a b))
    (hu : ContinuousOn u (maximumClosedTube Ω γ a b))
    (hcontrol : IsTransportIndependentOn u (maximumClosedTube Ω γ a b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ a b))
    {q : KineticPoint d} (hq : q ∈ maximumClosedTube Ω γ a b) (hpos : 0 < u q) :
    ∃ p ∈ maximumClosedTube Ω γ a b,
      0 < u p ∧ IsMaxOn u (maximumClosedTube Ω γ a b) p := by
  rcases hcontrol with hind | hinfty
  · let K := {p ∈ maximumClosedTube Ω γ a b |
      p.velocity ∈ PDE.euclideanClosedBall 0 0}
    let q0 : KineticPoint d := ⟨q.time, q.position, 0⟩
    have hq0 : q0 ∈ K := by
      refine ⟨hq, ?_⟩
      simp [q0, PDE.euclideanClosedBall, PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot]
    obtain ⟨p, hp, hmax⟩ := (isCompact_maximumClosedTube_truncated hΩ hγ le_rfl).exists_isMaxOn ⟨q0, hq0⟩ (hu.mono (fun _ h => h.1))
    refine ⟨p, hp.1, lt_of_lt_of_le ((hind q hq 0).symm ▸ hpos) (hmax hq0), ?_⟩
    intro x hx
    change u x ≤ u p
    rw [← hind x hx 0]
    refine hmax ?_
    refine ⟨hx, ?_⟩
    simp [PDE.euclideanClosedBall, PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot]
  · obtain ⟨R, hR, hbound⟩ := hinfty 0
    let K := {p ∈ maximumClosedTube Ω γ a b |
      p.velocity ∈ PDE.euclideanClosedBall 0 R}
    have hqR : PDE.vecEuclideanNorm q.velocity < R := by
      grind
    have hqK : q ∈ K := by
      refine ⟨hq, ?_⟩
      rw [PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR]
      simpa using hqR.le
    obtain ⟨p, hp, hmax⟩ := (isCompact_maximumClosedTube_truncated hΩ hγ hR).exists_isMaxOn ⟨q, hqK⟩ (hu.mono (fun _ h => h.1))
    have hpPos := lt_of_lt_of_le hpos (hmax hqK)
    refine ⟨p, hp.1, hpPos, ?_⟩
    intro x hx
    by_cases hxR : x.velocity ∈ PDE.euclideanClosedBall 0 R
    · exact hmax ⟨hx, hxR⟩
    · refine (hbound x hx ?_).trans hpPos.le
      rw [PDE.mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR] at hxR
      simp only [sub_zero] at hxR
      exact (lt_of_not_ge hxR).le

end

/-!
# One-sided time calculus at a moving-tube maximum

The fixed diffused coordinate remains inside the moving domain for nearby
times by continuity. No derivative of the boundary curve is required.
-/

/-!
# Strict maximum exclusion on an inset moving tube

The inset avoids any regularity requirement at the original initial time.
-/

/-- A strictly positive operator excludes positive maxima on any inset tube.
All maximum-attainment and moving-boundary steps are discharged internally. -/
theorem nonpos_on_inset_maximumClosedTube_of_strict {d}
    {Ω} {γ} {a α b}
    {B : FullKineticCoefficient d} {drift}
    {u}
    (hΩ : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) (haα : a < α)
    (hγ : ContinuousOn γ (Icc a b))
    (hu : ContinuousOn u (maximumClosedTube Ω γ a b))
    (hcontrol : IsTransportIndependentOn u (maximumClosedTube Ω γ a b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ a b))
    (hreg : ∀ p ∈ maximumOpenTube Ω γ a b,
      DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time ∧
      ContDiffAt ℝ 2 (fun v => u ⟨p.time, v, p.velocity⟩) p.position ∧
      DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : ∀ p ∈ maximumOpenTube Ω γ a b,
      (B p.time p.position p.velocity).PosSemidef)
    (hstrict : ∀ p ∈ maximumOpenTube Ω γ a b, 0 < transportedForwardOperator B drift u p)
    (hterminal : ∀ p ∈ maximumClosedTube Ω γ a b, p.time = b → u p ≤ 0)
    (hlateral : ∀ p ∈ maximumClosedTube Ω γ a b,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0) :
    ∀ q ∈ maximumClosedTube Ω γ α b, u q ≤ 0 := by
  have hsub : maximumClosedTube Ω γ α b ⊆ maximumClosedTube Ω γ a b := by
    intro p hp
    exact ⟨⟨haα.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  intro q hq
  by_contra hnot
  obtain ⟨p, hp, hpos, hmax⟩ := exists_positive_isMaxOn_maximumClosedTube hcΩ
    (hγ.mono (Icc_subset_Icc_left haα.le)) (hu.mono hsub) (by
      rcases hcontrol with hi | hn
      · exact Or.inl (fun p hp => hi p (hsub hp))
      · right
        intro M
        obtain ⟨R, hR, hb⟩ := hn M
        exact ⟨R, hR, fun p hp => hb p (hsub hp)⟩) hq (lt_of_not_ge hnot)
  have hpFull := hsub hp
  have hpt := lt_of_le_of_ne hp.1.2 (fun heq => (not_le_of_gt hpos) (hterminal p hpFull heq))
  have hpv : p.position ∈ movingDomain Ω γ p.time := by
    by_contra hv
    refine (not_le_of_gt hpos) (hlateral p hpFull ?_)
    rw [(isOpen_movingDomain hΩ p.time).frontier_eq]
    exact ⟨hp.2, hv⟩
  have hpOpen : p ∈ maximumOpenTube Ω γ a b :=
    ⟨⟨haα.trans_le hp.1.1, hpt⟩, hpv⟩
  obtain ⟨hut, huv, huz⟩ := hreg p hpOpen
  exact (not_le_of_gt (hstrict p hpOpen))
    (by
      have ht : p.time ∈ Ico α b := ⟨hp.1.1, hpt⟩
      have hmove : ∀ᶠ t in 𝓝 p.time, p.position ∈ movingDomain Ω γ t := by
        have hevent := (continuousAt_const.sub ((hγ p.time hpFull.1).continuousAt (Icc_mem_nhds hpOpen.1.1 hpOpen.1.2))) (hΩ.mem_nhds ((PDE.mem_translateSet_iff_sub_mem).mp hpv))
        simp only [Filter.mem_map] at hevent
        filter_upwards [hevent] with t ht
        exact PDE.mem_translateSet_iff_sub_mem.mpr ht
      have htmax : IsLocalMaxOn (u ⟨·, p.position, p.velocity⟩)
          (Icc α b) p.time := by
        filter_upwards [hmove.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with t htm hti
        exact hmax ⟨hti, subset_closure htm⟩
      have htprod := htmax.hasFDerivWithinAt_nonpos hut.hasDerivAt.hasFDerivAt.hasFDerivWithinAt (by
        apply sub_mem_posTangentConeAt_of_segment_subset
        intro t hti
        exact ⟨le_trans ht.1 (segment_subset_Icc ht.2.le hti).1,
          (segment_subset_Icc ht.2.le hti).2⟩)
      refine transportedForwardOperator_nonpos_of_slice_localMax
        (nonpos_of_mul_nonpos_right htprod (sub_pos.mpr ht.2)) huv huz ?_
        (Filter.Eventually.of_forall (fun z =>
          hmax ⟨⟨ht.1, ht.2.le⟩, subset_closure hpv⟩)) (hB p hpOpen)
      filter_upwards [(isOpen_movingDomain hΩ p.time).mem_nhds hpv] with y hy
      exact hmax ⟨⟨ht.1, ht.2.le⟩, subset_closure hy⟩)

end HypoellipticAleksandrov.KineticAleksandrov.Decay
