module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCollarApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.BoundedBorel
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open HypoellipticAleksandrov Set

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}

section
open Filter
open scoped Topology
/-- A bounded strict inner cylinder, using the manuscript Euclidean radius and cutoff. -/
def boundedInnerOpenCylinder {n : ℕ} (ρ : ℝ) (Γ : ℝ → Vec n)
    (α τ S : ℝ) : Set (KineticPoint n) :=
  {p | α < p.time ∧ p.time < τ ∧
    p.position ∈ movingDomain (euclideanBall 0 ρ) Γ p.time ∧ radialSq p < S ^ 2}

/-- Strict bounded inner cylinders are open for continuous centre curves. -/
theorem isOpen_boundedInnerOpenCylinder {n : ℕ} (ρ : ℝ) {Γ : ℝ → Vec n}
    (hΓ : Continuous Γ) (α τ S : ℝ) : IsOpen (boundedInnerOpenCylinder ρ Γ α τ S) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_setOf_mem_movingDomain (isOpen_euclideanBall 0 ρ) hΓ).inter
        (isOpen_lt continuous_radialSq continuous_const)))

/-- A strict inner cylinder lies in the corresponding compact closed cylinder. -/
theorem boundedInnerOpenCylinder_subset_closed {n : ℕ} (ρ : ℝ)
    (Γ : ℝ → Vec n) (α τ S : ℝ) :
    boundedInnerOpenCylinder ρ Γ α τ S ⊆
      movingClosedSlab (euclideanBall 0 ρ) Γ α τ ∩ {p | radialSq p ≤ S ^ 2} :=
  fun _ hp => ⟨⟨hp.1.le, hp.2.1.le, subset_closure hp.2.2.1⟩, hp.2.2.2.le⟩

/-- A fixed bounded inner cylinder is eventually contained in the actual finite
ellipsoids, with positive radii. -/
theorem eventually_innerCylinder_mem_straightenedEllipsoid
    {n : ℕ} {α τ r0 δ S : ℝ} (hδ : 0 < δ) (hδr : δ < r0)
    {Γ : ℝ → Vec n} (β R : ℕ → ℝ)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2) :
    ∀ᶠ k : ℕ in atTop, 0 < r0 - β k ∧ 0 < R k ∧
      ∀ p ∈ movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2},
      (straightenedPoint (g k) p).2 ∈
        openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)) := by
  obtain ⟨R0, hR0, hsize⟩ := exists_transportedRadius_common_innerCylinder
    (sub_pos.mpr hδr) (by linarith : 0 ≤ δ / 8)
    (by linarith : r0 - δ + δ / 8 < r0 - δ / 4) S
  filter_upwards [hβlim.eventually (gt_mem_nhds (by linarith : 0 < δ / 4)),
    hRlim.eventually (eventually_ge_atTop R0)] with k hk hRk
  have hr : 0 < r0 - β k := by linarith
  have hR := hR0.trans_le hRk
  refine ⟨hr, hR, fun p hp => ?_⟩
  exact mem_straightenedEllipsoid_of_common_innerCylinder
    (sub_pos.mpr hδr) hr hR
    (fun s hs => (hclose k s hs).trans (by linarith))
    (hsize _ _ (by linarith : r0 - δ / 4 ≤ r0 - β k) hRk) hp

/-- Membership in a moving ball is measured by the explicit Euclidean norm. -/
theorem mem_movingBall_iff_norm_lt {n : ℕ} {Γ : ℝ → Vec n} {r σ : ℝ}
    (hr : 0 < r) {y : Vec n} :
    y ∈ movingDomain (euclideanBall 0 r) Γ σ ↔
      vecEuclideanNorm (y - Γ σ) < r := by
  rw [mem_movingDomain_iff, mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_zero]

/-- A point in a closed moving ball has distance at most its Euclidean radius. -/
theorem norm_le_of_mem_closure_movingBall {n : ℕ} {Γ : ℝ → Vec n} {r σ : ℝ}
    (hr : 0 < r) {y : Vec n}
    (hy : y ∈ closure (movingDomain (euclideanBall 0 r) Γ σ)) :
    vecEuclideanNorm (y - Γ σ) ≤ r := by
  apply sqrt_le_iff.mpr
  exact ⟨hr.le, by simpa only [add_zero] using vecNormSq_le_of_mem_closure_movingDomain hy⟩

/-- Every point of a closed strict inner cylinder lies in the original diffused interior. -/
theorem innerClosedCylinder_subset_movingBall {n : ℕ} {Γ : ℝ → Vec n}
    {r0 δ α τ S : ℝ} (hδ : 0 < δ) (hδr : δ < r0) :
    movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
      {p | radialSq p ≤ S ^ 2} ⊆
      {p | p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time} := by
  intro p hp
  apply (mem_movingBall_iff_norm_lt (by linarith : 0 < r0)).mpr
  exact (norm_le_of_mem_closure_movingBall (sub_pos.mpr hδr) hp.1.2.2).trans_lt
    (by linarith)

/-- Strict inner cylinders cover every point of the strict original moving interior. -/
theorem exists_boundedInnerOpenCylinder_mem {n : ℕ} {Γ : ℝ → Vec n}
    {r0 α τ : ℝ} (hr0 : 0 < r0) {p : KineticPoint n}
    (ht : α < p.time ∧ p.time < τ)
    (hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time) :
    ∃ δ S : ℝ, 0 < δ ∧ δ < r0 ∧
      p ∈ boundedInnerOpenCylinder (r0 - δ) Γ α τ S := by
  let np := vecEuclideanNorm (p.position - Γ p.time)
  let δ := (r0 - np) / 2
  let S := radialSq p + 1
  have hnp : np < r0 := (mem_movingBall_iff_norm_lt hr0).mp hi
  have hnp0 : 0 ≤ np := vecEuclideanNorm_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδr : δ < r0 := by dsimp [δ]; linarith
  have hpr : np < r0 - δ := by dsimp [δ]; linarith
  have hrad0 : 0 ≤ radialSq p :=
    add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  refine ⟨δ, S, hδ, hδr, ht.1, ht.2,
    (mem_movingBall_iff_norm_lt (sub_pos.mpr hδr)).mpr hpr, ?_⟩
  dsimp [S]
  nlinarith

/-- Fixed closed inner cylinders form relative neighbourhoods of every point in the
original diffused interior, including the two closed time faces. -/
theorem exists_innerClosedCylinder_mem_nhdsWithin {n : ℕ} {Γ : ℝ → Vec n}
    (hΓ : Continuous Γ) {r0 α τ : ℝ} (hr0 : 0 < r0) {p : KineticPoint n}
    (hp : p ∈ movingClosedSlab (euclideanBall 0 r0) Γ α τ)
    (hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time) :
    ∃ δ S : ℝ, 0 < δ ∧ δ < r0 ∧
      p ∈ movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2} ∧
      (movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2}) ∈
        𝓝[movingClosedSlab (euclideanBall 0 r0) Γ α τ] p := by
  let np := vecEuclideanNorm (p.position - Γ p.time)
  let δ := (r0 - np) / 2
  let S := radialSq p + 1
  have hnp : np < r0 := (mem_movingBall_iff_norm_lt hr0).mp hi
  have hnp0 : 0 ≤ np := vecEuclideanNorm_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδr : δ < r0 := by dsimp [δ]; linarith
  have hpr : np < r0 - δ := by dsimp [δ]; linarith
  have hr := sub_pos.mpr hδr
  have hrad0 : 0 ≤ radialSq p :=
    add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hrad : radialSq p < S ^ 2 := by dsimp [S]; nlinarith
  have hnc :=
    continuous_vecEuclideanNorm.comp (continuous_position.sub (hΓ.comp continuous_time))
  refine ⟨δ, S, hδ, hδr, ⟨⟨hp.1, hp.2.1,
    subset_closure ((mem_movingBall_iff_norm_lt hr).mpr hpr)⟩, hrad.le⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (hnc.continuousAt.eventually (gt_mem_nhds hpr)).filter_mono nhdsWithin_le_nhds,
    (continuous_radialSq.continuousAt.eventually (gt_mem_nhds hrad)).filter_mono
      nhdsWithin_le_nhds] with q hq hnq hrq
  exact ⟨⟨hq.1, hq.2.1,
    subset_closure ((mem_movingBall_iff_norm_lt hr).mpr hnq)⟩, hrq.le⟩
end

/-- Compact terminal support strictly inside the original moving ball has the
positive support margin required by the source collar construction. -/
theorem exists_innerBall_terminal_support_margin {n : ℕ} {Γ : ℝ → Vec n}
    {r0 τ : ℝ} (hr0 : 0 < r0) (F : BoundedBorel (EvolutionAmbientState n))
    (hFc : HasCompactSupport (F : EvolutionAmbientState n → ℝ))
    (hs : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      q.1 ∈ movingDomain (euclideanBall 0 r0) Γ τ) :
    ∃ d : ℝ, 0 < d ∧ d < r0 / 4 ∧
      ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
        4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ) := by
  by_cases hne : (tsupport (F : EvolutionAmbientState n → ℝ)).Nonempty
  · have hc : Continuous (fun q : EvolutionAmbientState n =>
        vecEuclideanNorm (q.1 - Γ τ)) :=
      continuous_vecEuclideanNorm.comp (continuous_fst.sub continuous_const)
    obtain ⟨q0, hq0, hmax⟩ := hFc.exists_isMaxOn hne hc.continuousOn
    let gap := r0 - vecEuclideanNorm (q0.1 - Γ τ)
    have hgap := sub_pos.mpr ((mem_movingBall_iff_norm_lt hr0).mp (hs q0 hq0))
    let d := min (r0 / 8) (gap / 8)
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    have hdr : d < r0 / 4 := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨d, hd, hdr, fun q hq => ?_⟩
    have hqm : vecEuclideanNorm (q.1 - Γ τ) ≤
        vecEuclideanNorm (q0.1 - Γ τ) := hmax hq
    have hdm : d ≤ gap / 8 := min_le_right _ _
    dsimp only [gap] at hgap hdm
    linarith
  · refine ⟨r0 / 8, by positivity, by linarith, fun q hq => ?_⟩
    exact (hne ⟨q, hq⟩).elim

section
open HypoellipticAleksandrov.Parabolic Filter
open scoped Topology MatrixOrder
/-- The actual finite Dirichlet sequence converges uniformly on every bounded inner
cylinder to its pointwise limit. -/
theorem tendstoUniformlyOn_innerBall_dirichlet
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ0 S0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    TendstoUniformlyOn (fun k => straightenedPullback (g k) (u k))
      (fun p => limUnder atTop (fun k => straightenedPullback (g k) (u k) p)) atTop
      (movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}) := by
  have h := uniformCauchySeqOn_innerBall_dirichlet (S0 := S0) hlam hB hBs hbs hb haα hατ
    hδ0 hδr hd hdr hL hε hε1 hC hΓ F hFC hsupp β R hβpos hβlim hRlim
    g hg hgL hclose u hu
  exact h.tendstoUniformlyOn_of_tendsto (fun p hp => (h.cauchySeq hp).tendsto_limUnder)

/-- The actual exhaustion limit is continuous and has the original uniform bound on
every bounded inner cylinder. -/
theorem continuousOn_bounded_innerBall_dirichlet_limit
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ0 S0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    ContinuousOn (fun p => limUnder atTop
      (fun k => straightenedPullback (g k) (u k) p))
      (movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}) ∧
    ∀ p ∈ movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
      {p | radialSq p ≤ S0 ^ 2},
      |limUnder atTop (fun k => straightenedPullback (g k) (u k) p)| ≤ C := by
  let K := movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S0)
    hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε hε1 hC hΓ F hFC hsupp
    β R hβpos hβlim hRlim g hg hgL hclose u hu
  have hmem := eventually_innerCylinder_mem_straightenedEllipsoid (S := S0)
    hδ0 hδr β R hβlim hRlim g hclose
  have hclosed (k : ℕ) (hk : 0 < r0 - β k ∧ 0 < R k ∧
      ∀ p ∈ K, (straightenedPoint (g k) p).2 ∈
        openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k))) :
      MapsTo (straightenedPoint (g k)) K
        (scalarParabolicClosedCylinder a τ
          (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))) :=
    fun p hp => ⟨⟨haα.le.trans hp.1.1, hp.1.2.1⟩, subset_closure (hk.2.2 p hp)⟩
  refine ⟨hU.continuousOn ?_, fun p hp => ?_⟩
  · exact (hmem.mono fun k hk =>
      (hu k).1.comp (continuous_straightenedPoint (hg k).continuous).continuousOn
        (hclosed k hk)).frequently
  · apply le_of_tendsto (hU.tendsto_at hp |>.abs)
    exact hmem.mono fun k hk => abs_le_straightened_dirichlet
      hlam hB hBs hbs (haα.trans hατ) hk.1 hk.2.1 (hg k) hε F (u k) (hu k)
      hC hFC _ (hclosed k hk hp)

/-- The actual limit inherits the original-boundary collar estimate from the
actual finite approximants. -/
theorem abs_le_collar_innerBall_dirichlet_limit
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ0 S0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    ∀ p ∈ movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
      {p | radialSq p ≤ S0 ^ 2},
      |limUnder atTop (fun k => straightenedPullback (g k) (u k) p)| ≤ C *
        (barrierW (collarKappa L lam) (r0 - vecEuclideanNorm (p.position - Γ p.time)) /
          barrierW (collarKappa L lam) d) := by
  have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S0)
    hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε hε1 hC hΓ F hFC hsupp
    β R hβpos hβlim hRlim g hg hgL hclose u hu
  have hmem := eventually_innerCylinder_mem_straightenedEllipsoid (S := S0)
    hδ0 hδr β R hβlim hRlim g hclose
  intro p hp
  apply le_of_tendsto (hU.tendsto_at hp |>.abs)
  filter_upwards [hmem, hβlim.eventually (gt_mem_nhds hd)] with k hk hβk
  exact abs_le_original_collar_straightened_dirichlet
    hlam hB hBs hbs haα hατ hk.2.1 (hβpos k).le hβk.le hd hdr (hg k) hL
    (hgL k) (hclose k) hε hC F hFC hsupp (u k) (hu k) p
    ⟨⟨hp.1.1, hp.1.2.1⟩, subset_closure (hk.2.2 p hp)⟩

/-- The actual pointwise exhaustion limit on the original diffused interior,
extended by zero outside that interior. -/
def innerBallDirichletLimit {n : ℕ} (r0 : ℝ) (Γ : ℝ → Vec n)
    (g : ℕ → ℝ → Vec n) (u : ℕ → TimeVelocity (n + n) → ℝ)
    (p : KineticPoint n) : ℝ := by
  classical
  exact if p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time then
    limUnder atTop (fun k => straightenedPullback (g k) (u k) p) else 0

/-- On the original diffused interior the zero extension is the actual limit. -/
theorem innerBallDirichletLimit_eq_limit {n : ℕ} (r0 : ℝ) (Γ : ℝ → Vec n)
    (g : ℕ → ℝ → Vec n) (u : ℕ → TimeVelocity (n + n) → ℝ)
    {p : KineticPoint n}
    (hp : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time) :
    innerBallDirichletLimit r0 Γ g u p =
      limUnder atTop (fun k => straightenedPullback (g k) (u k) p) := by
  classical
  simp only [innerBallDirichletLimit, ite_eq_left hp]

/-- The zero extension inherits the collar estimate on the entire original closed slab. -/
theorem abs_le_collar_innerBallDirichletLimit
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    ∀ p ∈ movingClosedSlab (euclideanBall 0 r0) Γ α τ,
      |innerBallDirichletLimit r0 Γ g u p| ≤ C *
        (barrierW (collarKappa L lam) (r0 - vecEuclideanNorm (p.position - Γ p.time)) /
          barrierW (collarKappa L lam) d) := by
  have hr0 : 0 < r0 := by linarith
  intro p hp
  by_cases hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time
  · obtain ⟨δ, S, hδ, hδr, hpK, -⟩ :=
      exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
    rw [innerBallDirichletLimit_eq_limit r0 Γ g u hi]
    exact abs_le_collar_innerBall_dirichlet_limit (S0 := S)
      hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
      F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu p hpK
  · have hn : vecEuclideanNorm (p.position - Γ p.time) = r0 :=
      le_antisymm (norm_le_of_mem_closure_movingBall hr0 hp.2.2)
        (not_lt.mp (fun hn => hi ((mem_movingBall_iff_norm_lt hr0).mpr hn)))
    simp only [innerBallDirichletLimit, ite_eq_right hi, hn, sub_self, barrierW,
      mul_zero, exp_zero, zero_div, mul_zero, abs_zero, le_refl]

/-- The actual exhaustion limit, extended by zero on the diffused boundary, is continuous
on the entire original closed slab, including its time faces. -/
theorem continuousOn_innerBallDirichletLimit
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    ContinuousOn (innerBallDirichletLimit r0 Γ g u)
      (movingClosedSlab (euclideanBall 0 r0) Γ α τ) := by
  have hr0 : 0 < r0 := by linarith
  let K := movingClosedSlab (euclideanBall 0 r0) Γ α τ
  have hbound := abs_le_collar_innerBallDirichletLimit hlam hB hBs hbs hb haα hατ
    hd hdr hL hε hε1 hC hΓ F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu
  intro p hp
  by_cases hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time
  · obtain ⟨δ, S, hδ, hδr, hpK, hKnhds⟩ :=
      exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
    have hc := (continuousOn_bounded_innerBall_dirichlet_limit (S0 := S)
      hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
      F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu).1 p hpK
    have heq : ∀ q ∈ movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2}, innerBallDirichletLimit r0 Γ g u q =
        limUnder atTop (fun k => straightenedPullback (g k) (u k) q) :=
      fun q hq => innerBallDirichletLimit_eq_limit r0 Γ g u
        (innerClosedCylinder_subset_movingBall hδ hδr hq)
    exact (hc.congr heq (innerBallDirichletLimit_eq_limit r0 Γ g u hi)).mono_of_mem_nhdsWithin
      hKnhds
  · have hn : vecEuclideanNorm (p.position - Γ p.time) = r0 :=
      le_antisymm (norm_le_of_mem_closure_movingBall hr0 hp.2.2)
        (not_lt.mp (fun hn => hi ((mem_movingBall_iff_norm_lt hr0).mpr hn)))
    let G (q : KineticPoint n) := C *
      (barrierW (collarKappa L lam) (r0 - vecEuclideanNorm (q.position - Γ q.time)) /
        barrierW (collarKappa L lam) d)
    have hdist :=
      continuous_vecEuclideanNorm.comp
        (continuous_position.sub (hΓ.comp continuous_time))
    have hGc : Continuous G := by dsimp [G, barrierW]; fun_prop
    have hGp : G p = 0 := by
      simp only [G, hn, sub_self, barrierW, mul_zero, exp_zero, zero_div, mul_zero]
    have hGlim : Tendsto G (𝓝[K] p) (𝓝 0) :=
      hGp ▸ hGc.continuousWithinAt.tendsto
    have hKmem : ∀ᶠ q in 𝓝[K] p, q ∈ K := self_mem_nhdsWithin
    have hz :=
      squeeze_zero_norm' (hKmem.mono fun q hq =>
        ((by rw [norm_eq_abs]; exact hbound q hq))) hGlim
    simpa only [ContinuousWithinAt, innerBallDirichletLimit, ite_eq_right hi] using hz
end

section
open HypoellipticAleksandrov.Parabolic Filter MeasureTheory
open scoped Topology MatrixOrder
/-- Integration against any continuous test on a fixed bounded inner cylinder
commutes with the actual Dirichlet exhaustion limit. -/
theorem tendsto_setIntegral_mul_innerBall_dirichlet
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ0 S0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k))
    (φ : KineticPoint n → ℝ) (hφ : Continuous φ) :
    Tendsto (fun k => ∫ p in
      movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}, straightenedPullback (g k) (u k) p * φ p)
      atTop (𝓝 (∫ p in movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2},
        limUnder atTop (fun k => straightenedPullback (g k) (u k) p) * φ p)) := by
  let K := movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hK : IsCompact K := isCompact_movingClosedSlab_inter hΓ α τ S0
  have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S0)
    hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε hε1 hC hΓ F hFC hsupp
    β R hβpos hβlim hRlim g hg hgL hclose u hu
  have hmem := eventually_innerCylinder_mem_straightenedEllipsoid (S := S0)
    hδ0 hδr β R hβlim hRlim g hclose
  have hclosed (k : ℕ) (hk : 0 < r0 - β k ∧ 0 < R k ∧
      ∀ p ∈ K, (straightenedPoint (g k) p).2 ∈
        openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k))) :
      MapsTo (straightenedPoint (g k)) K
        (scalarParabolicClosedCylinder a τ
          (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))) :=
    fun p hp => ⟨⟨haα.le.trans hp.1.1, hp.1.2.1⟩, subset_closure (hk.2.2 p hp)⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun p => C * |φ p|)
  · exact hmem.mono fun k hk => (((hu k).1.comp
      (continuous_straightenedPoint (hg k).continuous).continuousOn (hclosed k hk)).mul
        hφ.continuousOn).aestronglyMeasurable hK.measurableSet
  · refine hmem.mono fun k hk => ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    have hbnd := abs_le_straightened_dirichlet
      hlam hB hBs hbs (haα.trans hατ) hk.1 hk.2.1 (hg k) hε F (u k) (hu k)
      hC hFC _ (hclosed k hk hp)
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)
  · exact (continuous_const.mul hφ.abs).continuousOn.integrableOn_compact hK
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact (hU.tendsto_at hp).mul tendsto_const_nhds
end

end HypoellipticAleksandrov.KineticAleksandrov
