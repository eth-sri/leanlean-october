module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCollarApproximation
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

section
open Filter
open scoped Topology MatrixOrder
/-- The continuous zero extension has the original uniform bound and terminal
values, and vanishes on the actual moving lateral boundary. -/
theorem innerBallDirichletLimit_bound_terminal_lateral
    {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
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
    (∀ p ∈ movingClosedSlab (euclideanBall 0 r0) Γ α τ,
      |innerBallDirichletLimit r0 Γ g u p| ≤ C) ∧
    (∀ p ∈ movingClosedSlab (euclideanBall 0 r0) Γ α τ, p.time = τ →
      innerBallDirichletLimit r0 Γ g u p = F (p.position, p.velocity)) ∧
    (∀ p : KineticPoint n,
      p.position ∈ frontier (movingDomain (euclideanBall 0 r0) Γ p.time) →
      innerBallDirichletLimit r0 Γ g u p = 0) := by
  have hr0 : 0 < r0 := by linarith
  have hpoint (p : KineticPoint n)
      (hp : p ∈ movingClosedSlab (euclideanBall 0 r0) Γ α τ)
      (hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time) :
      |innerBallDirichletLimit r0 Γ g u p| ≤ C := by
    obtain ⟨δ, S, hδ, hδr, hpK, -⟩ :=
      exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
    rw [innerBallDirichletLimit_eq_limit r0 Γ g u hi]
    exact (continuousOn_bounded_innerBall_dirichlet_limit (S0 := S)
      hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
      F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu).2 p hpK
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    by_cases hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time
    · exact hpoint p hp hi
    · simpa only [innerBallDirichletLimit, ite_eq_right hi, abs_zero] using hC
  · intro p hp ht
    by_cases hi : p.position ∈ movingDomain (euclideanBall 0 r0) Γ p.time
    · obtain ⟨δ, S, hδ, hδr, hpK, -⟩ :=
        exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
      have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S)
        hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
        F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu
      have hmem := eventually_innerCylinder_mem_straightenedEllipsoid (S := S)
        hδ hδr β R hβlim hRlim g hclose
      have he : ∀ᶠ k : ℕ in atTop,
          straightenedPullback (g k) (u k) p = F (p.position, p.velocity) := by
        filter_upwards [hmem] with k hk
        have hm := subset_closure (hk.2.2 p hpK)
        simp only [straightenedPoint, ht] at hm
        have het := (hu k).2.2.2.1 _ hm
        simpa only [straightenedPullback, straightenedPoint, ht,
          spatialY_spatialPack, spatialZ_spatialPack, add_sub_cancel] using het
      rw [innerBallDirichletLimit_eq_limit r0 Γ g u hi]
      exact tendsto_nhds_unique (hU.tendsto_at hpK)
        (tendsto_const_nhds.congr' (he.mono fun k hk => hk.symm))
    · have hzero : F (p.position, p.velocity) = 0 := by
        by_contra hne
        have hs := hsupp (p.position, p.velocity)
          (subset_tsupport (F : EvolutionAmbientState n → ℝ) hne)
        have hn := (mem_movingBall_iff_norm_lt hr0).not.mp hi
        rw [ht] at hn
        linarith
      simp only [innerBallDirichletLimit, ite_eq_right hi, hzero]
  · intro p hp
    have hnot : p.position ∉ movingDomain (euclideanBall 0 r0) Γ p.time :=
      by
        have hopen := isOpen_movingDomain (γ := Γ) (isOpen_euclideanBall 0 r0) p.time
        change p.position ∈ closure _ ∧ p.position ∉ interior _ at hp
        simpa only [hopen.interior_eq] using hp.2
    exact ite_eq_right hnot
end

/-- Decreasing the diffused radius improves the relative collar-gap condition. -/
theorem terminal_window_ratio_le_of_radius_le {r r0 d : ℝ} (hr : 0 < r)
    (hdr : d < r) (hd : 0 ≤ d) (hrr0 : r ≤ r0) :
    (r - d) ^ 2 / r ^ 2 ≤ (r0 - d) ^ 2 / r0 ^ 2 := by
  have hr0 := hr.trans_le hrr0
  have hf := div_le_div_of_nonneg_left hd hr hrr0
  have hl := sub_nonneg.mpr ((div_le_one hr).mpr hdr.le)
  have hm : 1 - d / r ≤ 1 - d / r0 := by linarith
  have hs := pow_le_pow_left₀ hl hm 2
  simpa only [← div_pow, sub_div, div_self hr.ne', div_self hr0.ne'] using hs

section
open Filter
open scoped Topology MatrixOrder
/-- A smooth inner-ball approximation sequence with actual finite Dirichlet solutions
exists relative only to the Lieberman premise. -/
theorem exists_innerBall_dirichlet_sequence
    (hLE : LiebermanEllipsoidDirichletStatement)
    {n : ℕ} {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
    (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b)
    {Γ : ℝ → Vec n} (hΓ : IsContinuousPiecewiseC1 Γ)
    {a τ r0 d ε : ℝ} (haτ : a < τ) (hd : 0 < d) (hdr : d < r0 / 4) (hε : 0 < ε)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (F : EvolutionAmbientState n → ℝ))
    (hFc : HasCompactSupport (F : EvolutionAmbientState n → ℝ))
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ)) :
    ∃ (β R : ℕ → ℝ) (g : ℕ → ℝ → Vec n) (L : ℝ)
      (u : ℕ → TimeVelocity (n + n) → ℝ),
      0 ≤ L ∧ (∀ k, 0 < β k ∧ β k ≤ d) ∧ Tendsto β atTop (𝓝 0) ∧
      (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) ∧ (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|) ∧
      (∀ k s, s ∈ Icc a τ → vecEuclideanNorm (g k s - Γ s) ≤ β k / 2) ∧
      ∀ k, IsClassicalBackwardDirichletSolution a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
        (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
        (fun _ _ => 0) (fun _ _ => 0)
        (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k) := by
  obtain ⟨β0, g0, L, hL, hβ0, -, hβlim, hg0, hc0, hgL0, -, -⟩ :=
    exists_nested_smooth_inner_balls hΓ a τ r0 haτ (by linarith)
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hβlim.eventually (gt_mem_nhds hd))
  let β (k : ℕ) := β0 (k + j0)
  let g (k : ℕ) := g0 (k + j0)
  have hβ (k : ℕ) : 0 < β k ∧ β k ≤ d :=
    ⟨(hβ0 _).1, (hj0 _ (by omega)).le⟩
  obtain ⟨Z, -, hZ⟩ := exists_transported_terminal_support_bound hFc
  obtain ⟨R0, hR0, hsize⟩ := exists_transportedRadius_terminal_window
    (by linarith : 0 < r0) hd (by linarith : d < r0) Z
  let R (k : ℕ) := R0 + (k : ℝ) + 1
  have hRR0 (k : ℕ) : R0 ≤ R k := by
    dsimp only [R]
    have hk := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hRp (k : ℕ) := hR0.trans_le (hRR0 k)
  have hex (k : ℕ) : ∃ u : TimeVelocity (n + n) → ℝ,
      IsClassicalBackwardDirichletSolution a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
        (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
        (fun _ _ => 0) (fun _ _ => 0)
        (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) u := by
    have hr : 0 < r0 - β k := by linarith [(hβ k).2]
    have hdr' : d < r0 - β k := by linarith [(hβ k).2]
    have hc : vecEuclideanNorm (g k τ - Γ τ) ≤ β k / 2 := hc0 _ τ ⟨haτ.le, le_rfl⟩
    have hs := terminal_support_margin_of_innerBall_close (hβ k).2 hsupp hc
    have hsz :=
      lt_of_le_of_lt
        (add_le_add (terminal_window_ratio_le_of_radius_le hr hdr' hd.le
          (by linarith [(hβ k).1])) (le_refl _)) (hsize _ (hRR0 k))
    have hsupport : tsupport (fun x : Vec (n + n) =>
        F (g k τ + spatialY x, spatialZ x)) ⊆
        openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)) := by
      intro x hx
      let H := terminalCoordinateHomeomorph (g k τ)
      have hx' := hx
      have hxF := tsupport_comp_subset_preimage (F : EvolutionAmbientState n → ℝ)
        H.continuous hx'
      let p : KineticPoint n := ⟨τ, g k τ + spatialY x, spatialZ x⟩
      have hm := mem_straightenedEllipsoid_of_terminal_support_window hr (hRp k) hd hL
        (hgL0 (k + j0)) hs hZ hsz (p := p) le_rfl
        (by have : 0 ≤ d / (1 + L) := div_nonneg hd.le (by linarith); dsimp [p]; linarith)
        hxF
      simpa only [p, g, straightenedPoint, add_sub_cancel_left,
        spatialPack_spatialY_spatialZ]
        using hm
    obtain ⟨hQ, hl, ho, hsy, hsm, hlo, hup, hbsm, hdatum, hcompact⟩ :=
      straightened_base_premises hBs hBsym hB hbs hlam hlamLam
        (r0 - β k) (R k) hr (hRp k) (g k) (hg0 _) ε hε τ hF hFc
    obtain ⟨u, hu, -⟩ := hLE hQ haτ (min lam ε) (max Lam ε) hl ho
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k)) hsy hsm hlo hup hbsm
      (fun x => F (g k τ + spatialY x, spatialZ x)) hdatum hcompact hsupport
    exact ⟨u, hu⟩
  choose u hu using hex
  refine ⟨β, R, g, L, u, hL, hβ, hβlim.comp (tendsto_add_atTop_nat j0), ?_,
    fun k => hg0 _, fun k => hgL0 _, fun k => hc0 _, hu⟩
  intro k
  linarith
end

end HypoellipticAleksandrov.KineticAleksandrov
