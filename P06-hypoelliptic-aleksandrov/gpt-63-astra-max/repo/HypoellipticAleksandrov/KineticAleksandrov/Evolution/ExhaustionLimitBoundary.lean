module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ClassicalTerminalLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyComparison
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The source Cauchy bound with inner-ball approximation errors

The source condition 3A/2 < delta gives a common strict diffused-radius gap.
A single transported threshold then works for both actual finite Dirichlet solutions.
The bound is proved, not assumed; the support and containment conditions of the
comparison core are discharged from the inner-ball approximation data.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped MatrixOrder

/-- The manuscript Cauchy estimate for actual inner-ball ellipsoid approximants, with
constant independent of both approximation indices and transported truncation radii. -/
theorem exists_transportedRadius_dirichlet_cauchy_bound
    {n} {lam Lam Lb} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ A S d L C ε} (haα : a < α) (hατ : α < τ)
    (hA : 0 ≤ A) (hAd : A ≤ d) (hgap : 3 / 2 * A < δ) (hδr : δ < r0)
    (hd : 0 < d) (hdr : d < r0 / 4) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ)) :
    ∃ R0, 0 < R0 ∧ ∀ (β R : Fin 2 → ℝ),
      (∀ i, 0 < β i ∧ β i ≤ A) → (∀ i, R0 ≤ R i) →
      ∀ (g : Fin 2 → ℝ → PDE.Vec n),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) →
      (∀ i s t, PDE.vecEuclideanNorm (g i s - g i t) ≤ L * |s - t|) →
      (∀ i s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g i s - Γ s) ≤ β i / 2) →
      ∀ (u : Fin 2 → TimeVelocity (n + n) → ℝ),
      (∀ i, IsClassicalBackwardDirichletSolution a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β i) (R i)))
        (straightenedCoefficient B (g i) ε) (straightenedDrift b (g i))
        (fun _ _ => 0) (fun _ _ => 0)
        (fun x => F (g i τ + spatialY x, spatialZ x)) (fun _ => 0) (u i)) →
      ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2},
        |straightenedPullback (g 0) (u 0) p - straightenedPullback (g 1) (u 1) p| ≤
          2 * C * (growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) τ p /
            (1 + S ^ 2) + barrierW (collarKappa L lam) (δ + 3 / 2 * A) /
              barrierW (collarKappa L lam) d) := by
  obtain ⟨R0, hR0, hsize⟩ := exists_transportedRadius_common_innerCylinder
    (sub_pos.mpr hδr) (by linarith : 0 ≤ A / 2)
    (by linarith : r0 - δ + A / 2 < r0 - A) S
  refine ⟨R0, hR0, ?_⟩
  intro β R hβ hR g hg hgL hclose u hu p hp
  have ht i :=
    terminal_support_margin_of_innerBall_close ((hβ i).2.trans hAd) hsupp
      (hclose i τ ⟨hατ.le, le_rfl⟩)
  have he := abs_sub_le_common_innerCylinder_straightened_dirichlet
    hlam hB hBs hbs hb haα hατ (sub_pos.mpr hδr)
    (by linarith : r0 - δ ≤ r0) (by linarith : 0 ≤ A / 2)
    hd hL hε hε1 hC hΓ g (r0 - β ·) R hg hgL (fun i => by linarith [(hβ i).2])
    (fun i => hR0.trans_le (hR i)) (fun i => by linarith [(hβ i).1]) (fun i => by linarith [(hβ i).2])
      (fun i s hs => (hclose i s hs).trans (by linarith [(hβ i).2]))
    (fun i => hsize _ _ (by linarith [(hβ i).2]) (hR i)) F hFC ht u hu p hp
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  refine he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (div_le_div_of_nonneg_right ?_ (barrierW_pos hκ hd).le)) (by positivity))
  have hb' : r0 - (r0 - δ) + A / 2 ≤ δ + 3 / 2 * A := by linarith
  rcases hb'.lt_or_eq with h | h
  · exact (barrierW_strictMono hκ h).le
  · rw [h]

open Filter
open scoped Topology

/-!
# Choosing the comparison parameters

The growth-face and collar errors tend to zero together. This numerical lemma
chooses the common inner cylinder before choosing approximation indices.
-/

/-- The concrete growth/collar error can be made arbitrarily small, with any prescribed
inner-radius tolerance and transported cutoff. -/
theorem exists_small_dirichlet_comparison_parameters
    {κ d δ0 r0 C M e} (_hκ : 0 < κ) (hd : 0 < d) (hδ0 : 0 < δ0)
    (hr0 : 0 < r0) (hC : 0 ≤ C) (hM : 0 ≤ M) (he : 0 < e) S0 :
    ∃ δ A S, 0 < δ ∧ δ ≤ δ0 ∧ δ < r0 ∧ 0 < A ∧ A ≤ d ∧
      3 / 2 * A < δ ∧ S0 ^ 2 ≤ S ^ 2 ∧
      2 * C * (M / (1 + S ^ 2) + barrierW κ (δ + 3 / 2 * A) / barrierW κ d) < e := by
  let q (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Continuous (barrierW κ) := by unfold barrierW; fun_prop
  have harg : Tendsto (fun j => q j + 3 / 2 * (q j / 4)) atTop (𝓝 0) := by
    convert hq.add (tendsto_const_nhds.mul (hq.div_const 4)) using 1
    norm_num
  have herr : Tendsto (fun j =>
      2 * C * (M * q j + barrierW κ (q j + 3 / 2 * (q j / 4)) / barrierW κ d))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * C)).mul
      (((tendsto_const_nhds (x := M)).mul hq).add ((hw.tendsto 0).comp harg |>.div_const
        (barrierW κ d)))
    simpa [barrierW] using h
  have hjS : ∀ᶠ j : ℕ in atTop, |S0| < (j : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |S0|)).mono
      fun j hj => by linarith
  obtain ⟨j, hjδ, hjr, hjd, hjS, hje⟩ :=
    (hq.eventually (gt_mem_nhds hδ0)).and
      ((hq.eventually (gt_mem_nhds hr0)).and
        ((hq.eventually (gt_mem_nhds hd)).and (hjS.and
          (herr.eventually (gt_mem_nhds he))))) |>.exists
  have hqpos : 0 < q j := by positivity
  refine ⟨q j, q j / 4, j + 1, hqpos, hjδ.le, hjr,
    by positivity, by linarith, by linarith, ?_, ?_⟩
  · nlinarith [sq_abs S0, abs_nonneg S0]
  · refine (mul_le_mul_of_nonneg_left (add_le_add ?_ (le_refl _))
      (by positivity)).trans_lt hje
    dsimp [q]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hM (by positivity) (by nlinarith)

/-!
# Uniform Cauchy convergence of actual finite Dirichlet solutions

The common-cylinder estimate is applied after fixing the error parameters. All
analytic hypotheses concern actual finite solutions; no Cauchy bound is assumed.
-/

/-!
# Locally uniform limits of actual Dirichlet approximants

Completeness is applied to the proved uniform Cauchy property. The pointwise
limit is the same function on all inner cylinders, irrespective of their sizes.
-/

section
variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}
  (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
  (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
  (hb : HasEuclideanLipschitzDrift Lb b) {a α τ r0 δ0 S0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
  (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4) (hL : 0 ≤ L) (hε : 0 ≤ ε)
  (hε1 : ε ≤ 1) (hC : 0 ≤ C) {Γ : ℝ → PDE.Vec n} (hΓ : Continuous Γ)
  (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
  (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
  (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k) (hβlim : Tendsto β atTop (𝓝 0))
  (hRlim : Tendsto R atTop atTop) (g : ℕ → ℝ → PDE.Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
  (hgL : ∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
  (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
  (u : ℕ → TimeVelocity (n + n) → ℝ)
  (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k))
include hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε hε1 hC hΓ hFC hsupp hβpos hβlim hRlim hg hgL hclose hu

/-- The actual finite Dirichlet sequence converges uniformly on every bounded inner
cylinder to its pointwise limit. -/
theorem tendstoUniformlyOn_innerBall_dirichlet :
    TendstoUniformlyOn (fun k => straightenedPullback (g k) (u k))
      (fun p => limUnder atTop (fun k => straightenedPullback (g k) (u k) p)) atTop
      (movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}) := by
  have h :
    UniformCauchySeqOn (fun k => straightenedPullback (g k) (u k)) atTop
    (movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
      {p | radialSq p ≤ S0 ^ 2}) := by
    obtain ⟨M0, hM0⟩ := (isCompact_movingClosedSlab_inter
      (Ω := PDE.euclideanBall 0 (r0 - δ0)) hΓ α τ S0).bddAbove_image
      (continuous_growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) τ).continuousOn
    let M := max M0 0
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro e he
    obtain ⟨δ, A, S, hδ, hδδ0, hδr0, hA, hAd, hgap, hS, herr⟩ :=
      exists_small_dirichlet_comparison_parameters
        (div_pos (by linarith : 0 < 1 + L) hlam) hd hδ0
        (by linarith : 0 < r0) hC (le_max_right _ _) he S0
    obtain ⟨R0, -, hcompare⟩ := exists_transportedRadius_dirichlet_cauchy_bound
      hlam hB hBs hbs hb haα hατ hA.le hAd hgap hδr0 hd hdr hL hε hε1 hC
      hΓ F hFC hsupp
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hβlim.eventually (gt_mem_nhds hA)).and
        (hRlim.eventually (eventually_ge_atTop R0)))
    refine ⟨N, ?_⟩
    intro k hk l hl p hp
    let j (i : Fin 2) := if i = 0 then k else l
    have hj i : N ≤ j i := by dsimp [j]; split_ifs <;> assumption
    have he' := hcompare (fun i => β (j i)) (fun i => R (j i))
      (fun i => ⟨hβpos _, (hN _ (hj i)).1.le⟩) (fun i => (hN _ (hj i)).2)
      (fun i => g (j i)) (fun i => hg _) (fun i => hgL _)
      (fun i => hclose _) (fun i => u (j i)) (fun i => hu _) p (by
        refine ⟨⟨hp.1.1, hp.1.2.1, ?_⟩, (show radialSq p ≤ S0 ^ 2 from hp.2).trans hS⟩
        apply mem_closure_movingDomain_iff.mpr
        apply closure_mono (PDE.euclideanBall_mono (by linarith : 0 ≤ r0 - δ0)
          (by linarith : r0 - δ0 ≤ r0 - δ))
        exact mem_closure_movingDomain_iff.mp hp.1.2.2)
    have hfinal := he'.trans_lt ((mul_le_mul_of_nonneg_left
      (add_le_add
        (div_le_div_of_nonneg_right ((fun p hp => (hM0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)) p hp) (by positivity)) (le_refl _)) (by positivity)).trans_lt herr)
    exact hfinal
  exact h.tendstoUniformlyOn_of_tendsto (fun p hp => (h.cauchySeq hp).tendsto_limUnder)

/-- The actual exhaustion limit is continuous and has the original uniform bound on
every bounded inner cylinder. -/
theorem continuousOn_bounded_innerBall_dirichlet_limit :
    ContinuousOn (fun p => limUnder atTop
      (fun k => straightenedPullback (g k) (u k) p))
      (movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}) ∧
    ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
      {p | radialSq p ≤ S0 ^ 2},
      |limUnder atTop (fun k => straightenedPullback (g k) (u k) p)| ≤ C := by
  let K := movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S0)
    hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε hε1 hC hΓ F hFC hsupp
    β R hβpos hβlim hRlim g hg hgL hclose u hu
  have hmem := eventually_innerCylinder_mem_straightenedEllipsoid (S := S0)
    hδ0 hδr β R hβlim hRlim g hclose
  have hclosed k (hk : 0 < r0 - β k ∧ 0 < R k ∧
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

end

open MeasureTheory

/-!
# Compact-region integral convergence for actual approximants

Dominated convergence uses eventual continuity and the actual finite-domain
maximum-principle bound. No ambient measurability of a Dirichlet extension is assumed.
-/

open Evolution

/-!
# Compact-test passage for the actual exhaustion limit

The finite weak equation is obtained from the actual Dirichlet solution.
Integral convergence and locality of the adjoint pass it to the limit.
-/

/-!
# The weak equation on strict bounded inner cylinders

The actual limit is continuous, hence locally integrable. Its compact-test
identity is the proved limit of the finite Dirichlet weak equations.
-/

/-- The actual Dirichlet exhaustion limit solves the regularized kinetic equation
weakly on every strict bounded inner cylinder. -/
theorem weakRegularized_innerBall_dirichlet_limit
    {n} {lam Lam Lb m} {B} {b}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B)
    (hBsym : IsSymmetricFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    (hbco : HasUnitDirectionDriftCoercivity m b)
    {a α τ r0 δ0 S0 d L C ε} (haα : a < α) (hατ : α < τ)
    (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ} (hΓ : IsContinuousPiecewiseC1 Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
    β R (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → PDE.Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    IsKineticWeakRegularizedSolution B b ε
      (boundedInnerOpenCylinder (r0 - δ0) Γ α τ S0)
      (fun p => limUnder atTop (fun k => straightenedPullback (g k) (u k) p))
      (fun _ => 0) := by
  let U := boundedInnerOpenCylinder (r0 - δ0) Γ α τ S0
  have hcont := (continuousOn_bounded_innerBall_dirichlet_limit (S0 := S0)
    hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε.le hε1 hC hΓ.1
    F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu).1.mono
      (boundedInnerOpenCylinder_subset_closed _ Γ α τ S0)
  refine ⟨hcont.locallyIntegrableOn (isOpen_boundedInnerOpenCylinder _ hΓ.1 _ _ _).measurableSet, ?_⟩
  intro ψ hψ hc hs
  have hEq := by
    let K := movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
      {p | radialSq p ≤ S0 ^ 2}
    let φ p := regularizedAdjoint B b ε ψ
      ((evolutionHomeomorph n).symm p)
    have hKs x (hx : x ∈ tsupport ψ) :
        evolutionHomeomorph n x ∈ K := by
      have hp := hs hx
      exact ⟨⟨hp.1.le, hp.2.1.le, subset_closure hp.2.2.1⟩, hp.2.2.2.le⟩
    have hzeroK p (hp : p ∉ K) : φ p = 0 := by
      apply regularizedAdjoint_eq_zero_of_notMem_tsupport
      intro hx
      exact hp (by simpa using hKs _ hx)
    have hInt :
      Tendsto (fun k => ∫ p in
      movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}, straightenedPullback (g k) (u k) p * φ p)
      atTop (𝓝 (∫ p in movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2},
        limUnder atTop (fun k => straightenedPullback (g k) (u k) p) * φ p)) := by
      have hφ := (contDiff_regularizedAdjoint hBs hbs hψ ε).continuous.comp (evolutionHomeomorph n).symm.continuous
      let K := movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}
      have hK : IsCompact K := isCompact_movingClosedSlab_inter hΓ.1 α τ S0
      have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S0)
        hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε.le hε1 hC hΓ.1 F hFC hsupp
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
      apply tendsto_integral_filter_of_dominated_convergence (C * |φ ·|)
      · exact hmem.mono fun k hk => (((hu k).1.comp
          (continuous_straightenedPoint (hg k).continuous).continuousOn (hclosed k hk)).mul
            hφ.continuousOn).aestronglyMeasurable hK.measurableSet
      · refine hmem.mono fun k hk => ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
        have hbnd := abs_le_straightened_dirichlet
          hlam hB hBs hbs (haα.trans hατ) hk.1 hk.2.1 (hg k) hε.le F (u k) (hu k)
          hC hFC _ (hclosed k hk hp)
        rw [Real.norm_eq_abs, abs_mul]
        bound
      · exact (continuous_const.mul hφ.abs).continuousOn.integrableOn_compact hK
      · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
        exact (hU.tendsto_at hp).mul tendsto_const_nhds
    have hIz : ∀ᶠ k : ℕ in atTop,
        (∫ p in K, straightenedPullback (g k) (u k) p * φ p) = 0 := by
      filter_upwards [eventually_innerCylinder_mem_straightenedEllipsoid
        hδ0 hδr β R hβlim hRlim g hclose] with k hk
      let D : Set (KineticPoint n) := {p | a < p.time ∧ p.time < τ ∧
        spatialPack (p.position - g k p.time) p.velocity ∈
          openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k))}
      have hΩ : IsAdmissibleEvolutionDomain (PDE.euclideanBall (0 : PDE.Vec n) r0) :=
        Or.inr (Or.inl ⟨0, r0, by linarith, rfl⟩)
      have hw := weakRegularized_of_straightened_dirichlet
        (n := n) (hn := hn) (lam := lam) (Lam := Lam) (m := m) (L_b := Lb)
        (hlam := hlam) (hlamLam := hlamLam) (hm := hm) (hmLb := hmLb)
        (Ω := PDE.euclideanBall 0 r0) (γ := Γ) (B := B) (b := b)
        (hΩ := hΩ) (hγ := hΓ) (hB_smooth := hBs) (hB_symm := hBsym)
        (hB_ell := hB) (hb_smooth := hbs) (hb_lipschitz := hb) (hb_coercive := hbco)
        a τ (r0 - β k) (R k) (haα.trans hατ) hk.1 hk.2.1 (g k) (hg k)
        ε hε F (u k) (hu k)
      have hsD : tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' D := by
        intro x hx
        have hp := hs hx
        exact ⟨haα.trans hp.1, hp.2.1, hk.2.2 _ (hKs x hx)⟩
      have hzeroD p (hp : p ∉ D) : φ p = 0 := by
        apply regularizedAdjoint_eq_zero_of_notMem_tsupport
        intro hx
        exact hp (by simpa using hsD hx)
      have he' : (∫ p in D, straightenedPullback (g k) (u k) p * φ p) = 0 := by
        simpa [straightenedPullback, straightenedPoint, φ]
          using hw.2 ψ hψ hc hsD
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun p hp => by rw [hzeroK p hp, mul_zero])]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun p hp => by rw [hzeroD p hp, mul_zero])] at he'
      exact he'
    have hlim0 :=
      tendsto_nhds_unique hInt (tendsto_const_nhds.congr' (hIz.mono fun k hk => hk.symm))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hzeroK p hp, mul_zero])] at hlim0
    exact hlim0
  simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)]
  · exact hEq
  · rw [regularizedAdjoint_eq_zero_of_notMem_tsupport ε ψ (fun hx =>
      hp (by simpa using hs hx)), mul_zero]

/-!
# Pointwise smoothness of the actual exhaustion limit

The explicit Hörmander premise produces a smooth almost-everywhere representative.
Actual limit continuity identifies that representative pointwise on the open cylinder.
-/

/-!
# Uniform collar control relative to the original moving boundary

The actual approximating solution is controlled by the collar distance for the original
curve. The radius loss dominates the centre error, so no index-dependent trace modulus
is introduced. This estimate is available before the exhaustion limit exists.
-/

/-- The actual approximant has a common collar bound measured from the original curve.
All constants are independent of the approximation error and transported radius. -/
theorem abs_le_original_collar_straightened_dirichlet
    {n} {lam Lam} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a α τ r0 R β d L C ε} (haα : a < α) (hατ : α < τ)
    (hR : 0 < R) (hβ : 0 ≤ β) (hβd : β ≤ d) (hd : 0 < d) (hdr : d < r0 / 4)
    {Γ g : ℝ → PDE.Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : 0 ≤ L)
    (hgL : ∀ s t, PDE.vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    (hclose : ∀ s ∈ Icc α τ, PDE.vecEuclideanNorm (g s - Γ s) ≤ β / 2)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
    u
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β) R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β) R)),
      |straightenedPullback g u p| ≤ C *
        (barrierW (collarKappa L lam) (r0 - PDE.vecEuclideanNorm (p.position - Γ p.time)) /
          barrierW (collarKappa L lam) d) := by
  intro p hp
  have he := abs_le_min_collar_straightened_dirichlet hlam hB hBs hbs haα hατ
    (by linarith : 0 < r0 - β) hR hd (by linarith : d < r0 - β)
    hg hL hgL hε hC F hFC (terminal_support_margin_of_innerBall_close hβd hsupp
      (hclose τ ⟨hατ.le, le_rfl⟩)) u hu p hp
  have hc := hclose p.time hp.1
  rw [← PDE.vecEuclideanNorm_sub_comm] at hc
  have hh := vecEuclideanNorm_sub_add_le (c := (0 : PDE.Vec n)) hc p.position
  simp only [add_zero] at hh
  have hdist : r0 - β - PDE.vecEuclideanNorm (p.position - g p.time) ≤
      r0 - PDE.vecEuclideanNorm (p.position - Γ p.time) := by linarith
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  refine he.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ (barrierW_pos hκ hd).le)) hC)
  rcases hdist.lt_or_eq with h | h
  · exact (barrierW_strictMono hκ h).le
  · rw [h]

/-!
# Passing the finite collar estimate to the actual limit

The collar distance is measured from the original moving boundary. Its modulus
has no approximation-index or transported-radius dependence.
-/

/-- The actual limit inherits the original-boundary collar estimate from the
actual finite approximants. -/
theorem abs_le_collar_innerBall_dirichlet_limit
    {n} {lam Lam Lb} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ0 S0 d L C ε} (haα : a < α) (hατ : α < τ)
    (hδ0 : 0 < δ0) (hδr : δ0 < r0) (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
    β R (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → PDE.Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    (u : ℕ → TimeVelocity (n + n) → ℝ)
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 (r0 - δ0)) Γ α τ ∩
      {p | radialSq p ≤ S0 ^ 2},
      |limUnder atTop (fun k => straightenedPullback (g k) (u k) p)| ≤ C *
        (barrierW (collarKappa L lam) (r0 - PDE.vecEuclideanNorm (p.position - Γ p.time)) /
          barrierW (collarKappa L lam) d) := by
  have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S0)
    hlam hB hBs hbs hb haα hατ hδ0 hδr hd hdr hL hε hε1 hC hΓ F hFC hsupp
    β R hβpos hβlim hRlim g hg hgL hclose u hu
  intro p hp
  apply le_of_tendsto (hU.tendsto_at hp |>.abs)
  filter_upwards [eventually_innerCylinder_mem_straightenedEllipsoid
    hδ0 hδr β R hβlim hRlim g hclose, hβlim.eventually (gt_mem_nhds hd)] with k hk hβk
  exact abs_le_original_collar_straightened_dirichlet
    hlam hB hBs hbs haα hατ hk.2.1 (hβpos k).le hβk.le hd hdr (hg k) hL
    (hgL k) (hclose k) hε hC F hFC hsupp (u k) (hu k) p
    ⟨⟨hp.1.1, hp.1.2.1⟩, subset_closure (hk.2.2 p hp)⟩

/-! # Inner cylinders cover the diffused interior, including time faces -/

section
variable {n : ℕ} {Γ : ℝ → PDE.Vec n}

section
variable {r σ : ℝ} (hr : 0 < r) {y : PDE.Vec n}
include hr

/-- Membership in a moving ball is measured by the explicit Euclidean norm. -/
theorem mem_movingBall_iff_norm_lt :
    y ∈ movingDomain (PDE.euclideanBall 0 r) Γ σ ↔
      PDE.vecEuclideanNorm (y - Γ σ) < r := by
  rw [mem_movingDomain_iff, PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr, sub_zero]

/-- A point in a closed moving ball has distance at most its Euclidean radius. -/
theorem norm_le_of_mem_closure_movingBall
    (hy : y ∈ closure (movingDomain (PDE.euclideanBall 0 r) Γ σ)) :
    PDE.vecEuclideanNorm (y - Γ σ) ≤ r := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨hr.le, by simpa using vecNormSq_le_of_mem_closure_movingDomain hy⟩

end

/-- Every point of a closed strict inner cylinder lies in the original diffused interior. -/
theorem innerClosedCylinder_subset_movingBall
    {r0 δ α τ S} (hδ : 0 < δ) (hδr : δ < r0) :
    movingClosedSlab (PDE.euclideanBall 0 (r0 - δ)) Γ α τ ∩
      {p | radialSq p ≤ S ^ 2} ⊆
      {p | p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time} := by
  intro p hp
  apply (mem_movingBall_iff_norm_lt (by linarith : 0 < r0)).mpr
  exact (norm_le_of_mem_closure_movingBall (sub_pos.mpr hδr) hp.1.2.2).trans_lt
    (by linarith)

/-- Strict inner cylinders cover every point of the strict original moving interior. -/
theorem exists_boundedInnerOpenCylinder_mem
    {r0 α τ} (hr0 : 0 < r0) {p : KineticPoint n}
    (ht : α < p.time ∧ p.time < τ)
    (hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time) :
    ∃ δ S, 0 < δ ∧ δ < r0 ∧
      p ∈ boundedInnerOpenCylinder (r0 - δ) Γ α τ S := by
  let np := PDE.vecEuclideanNorm (p.position - Γ p.time)
  let δ := (r0 - np) / 2
  have hnp := (mem_movingBall_iff_norm_lt hr0).mp hi
  have hnp0 : 0 ≤ np := PDE.vecEuclideanNorm_nonneg _
  have hδr : δ < r0 := by dsimp [δ]; linarith
  refine ⟨δ, (radialSq p + 1), by positivity, hδr, ht.1, ht.2,
    (mem_movingBall_iff_norm_lt (sub_pos.mpr hδr)).mpr (by dsimp [δ]; linarith), ?_⟩
  nlinarith

/-- Fixed closed inner cylinders form relative neighbourhoods of every point in the
original diffused interior, including the two closed time faces. -/
theorem exists_innerClosedCylinder_mem_nhdsWithin
    (hΓ : Continuous Γ) {r0 α τ} (hr0 : 0 < r0) {p : KineticPoint n}
    (hp : p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ)
    (hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time) :
    ∃ δ S, 0 < δ ∧ δ < r0 ∧
      p ∈ movingClosedSlab (PDE.euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2} ∧
      (movingClosedSlab (PDE.euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2}) ∈
        𝓝[movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ] p := by
  let np := PDE.vecEuclideanNorm (p.position - Γ p.time)
  let δ := (r0 - np) / 2
  let S := radialSq p + 1
  have hnp := (mem_movingBall_iff_norm_lt hr0).mp hi
  have hnp0 : 0 ≤ np := PDE.vecEuclideanNorm_nonneg _
  have hδr : δ < r0 := by dsimp [δ]; linarith
  have hpr : np < r0 - δ := by dsimp [δ]; linarith
  have hr := sub_pos.mpr hδr
  have hrad : radialSq p < S ^ 2 := by nlinarith
  refine ⟨δ, S, by positivity, hδr, ⟨⟨hp.1, hp.2.1,
    subset_closure ((mem_movingBall_iff_norm_lt hr).mpr hpr)⟩, hrad.le⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ((PDE.continuous_vecEuclideanNorm.comp (continuous_position.sub (hΓ.comp continuous_time))).continuousAt.eventually (gt_mem_nhds hpr)).filter_mono nhdsWithin_le_nhds,
    (continuous_radialSq.continuousAt.eventually (gt_mem_nhds hrad)).filter_mono
      nhdsWithin_le_nhds] with q hq hnq hrq
  exact ⟨⟨hq.1, hq.2.1,
    subset_closure ((mem_movingBall_iff_norm_lt hr).mpr hnq)⟩, hrq.le⟩

end

/-!
# Continuous lateral-zero extension of the actual ball exhaustion limit

The limit is extended by zero outside the original diffused interior. Inner
cylinder continuity controls interior points and the proved collar controls the boundary.
-/

section
variable {n : ℕ}

/-- The actual pointwise exhaustion limit on the original diffused interior,
extended by zero outside that interior. -/
def innerBallDirichletLimit (r0 : ℝ) (Γ : ℝ → PDE.Vec n)
    (g : ℕ → ℝ → PDE.Vec n) (u : ℕ → TimeVelocity (n + n) → ℝ)
    (p : KineticPoint n) : ℝ := by
  classical
  exact if p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time then
    limUnder atTop (fun k => straightenedPullback (g k) (u k) p) else 0

/-- On the original diffused interior the zero extension is the actual limit. -/
theorem innerBallDirichletLimit_eq_limit r0 (Γ : ℝ → PDE.Vec n)
    g u
    {p}
    (hp : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time) :
    innerBallDirichletLimit r0 Γ g u p =
      limUnder atTop (fun k => straightenedPullback (g k) (u k) p) := by
  classical
  simp [innerBallDirichletLimit, ite_eq_left hp]

section
variable {lam Lam Lb : ℝ} {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}
  (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
  (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
  (hb : HasEuclideanLipschitzDrift Lb b) {a α τ r0 d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
  (hd : 0 < d) (hdr : d < r0 / 4) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
  {Γ : ℝ → PDE.Vec n} (hΓ : Continuous Γ) (F : BoundedBorel (EvolutionAmbientState n))
  (hFC : ∀ q, |F q| ≤ C)
  (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
  (β R : ℕ → ℝ) (hβpos : ∀ k, 0 < β k) (hβlim : Tendsto β atTop (𝓝 0))
  (hRlim : Tendsto R atTop atTop) (g : ℕ → ℝ → PDE.Vec n) (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
  (hgL : ∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
  (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
  (u : ℕ → TimeVelocity (n + n) → ℝ)
  (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k))
include hlam hB hBs hbs hb haα hατ hd hdr hL hε hε1 hC hΓ hFC hsupp hβpos hβlim hRlim hg hgL hclose hu

/-- The zero extension inherits the collar estimate on the entire original closed slab. -/
theorem abs_le_collar_innerBallDirichletLimit :
    ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ,
      |innerBallDirichletLimit r0 Γ g u p| ≤ C *
        (barrierW (collarKappa L lam) (r0 - PDE.vecEuclideanNorm (p.position - Γ p.time)) /
          barrierW (collarKappa L lam) d) := by
  have hr0 : 0 < r0 := by linarith
  intro p hp
  by_cases hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time
  · obtain ⟨δ, S, hδ, hδr, hpK, -⟩ :=
      exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
    rw [innerBallDirichletLimit_eq_limit r0 Γ g u hi]
    exact abs_le_collar_innerBall_dirichlet_limit
      hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
      F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu p hpK
  · simp only [innerBallDirichletLimit, ite_eq_right hi,
      le_antisymm (norm_le_of_mem_closure_movingBall hr0 hp.2.2)
        (not_lt.mp (fun hn => hi ((mem_movingBall_iff_norm_lt hr0).mpr hn))), sub_self, barrierW,
      mul_zero, Real.exp_zero, zero_div, mul_zero, abs_zero, le_refl]

end

end

end HypoellipticAleksandrov.KineticAleksandrov
