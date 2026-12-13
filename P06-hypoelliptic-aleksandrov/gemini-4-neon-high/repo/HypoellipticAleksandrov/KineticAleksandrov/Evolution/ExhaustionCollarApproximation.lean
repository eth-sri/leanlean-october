module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open Set

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped Topology MatrixOrder
/-- Actual finite ellipsoid solutions satisfy the common inner-cylinder Cauchy bound.
All containment premises are explicit radius inequalities; all analytic bounds are proved. -/
theorem abs_sub_le_common_innerCylinder_straightened_dirichlet
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ ρ r0 η S d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hρ : 0 < ρ) (hρr0 : ρ ≤ r0) (hη : 0 ≤ η)
    (hd : 0 < d) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (g : Fin 2 → ℝ → Vec n) (r R : Fin 2 → ℝ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hgL : ∀ i s t, vecEuclideanNorm (g i s - g i t) ≤ L * |s - t|)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i) (hrr0 : ∀ i, r i ≤ r0)
    (hdr : ∀ i, d < r i)
    (hclose : ∀ i s, s ∈ Icc α τ → vecEuclideanNorm (g i s - Γ s) ≤ η)
    (hsize : ∀ i, (ρ + η) ^ 2 / (r i) ^ 2 + S ^ 2 / (R i) ^ 2 < 1)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ i q, q ∈ tsupport (F : EvolutionAmbientState n → ℝ) →
      2 * d ≤ r i - vecEuclideanNorm (q.1 - g i τ))
    (u : Fin 2 → TimeVelocity (n + n) → ℝ)
    (hu : ∀ i, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r i) (R i)))
      (straightenedCoefficient B (g i) ε) (straightenedDrift b (g i))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g i τ + spatialY x, spatialZ x)) (fun _ => 0) (u i)) :
    ∀ p ∈ movingClosedSlab (euclideanBall 0 ρ) Γ α τ ∩ {q | radialSq q ≤ S ^ 2},
      |straightenedPullback (g 0) (u 0) p - straightenedPullback (g 1) (u 1) p| ≤
        2 * C * (growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) τ p /
          (1 + S ^ 2) + barrierW (collarKappa L lam) (r0 - ρ + η) /
            barrierW (collarKappa L lam) d) := by
  let K := movingClosedSlab (euclideanBall 0 ρ) Γ α τ ∩ {q | radialSq q ≤ S ^ 2}
  let A := movingActiveSlab (euclideanBall 0 ρ) Γ α τ ∩ {q | radialSq q < S ^ 2}
  let v (i : Fin 2) := straightenedPullback (g i) (u i)
  let cg := growthConstant n Lam (vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg τ
  let Q := barrierW (collarKappa L lam) (r0 - ρ + η) / barrierW (collarKappa L lam) d
  let E := 2 * C * Q
  let k := 2 * C / (1 + S ^ 2)
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hW := barrierW_pos hκ hd
  have hQ : 0 ≤ Q := div_nonneg (by
    unfold barrierW
    have he : exp (-collarKappa L lam * (r0 - ρ + η)) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith)
    exact div_nonneg (by linarith) hκ.le) hW.le
  have hE : 0 ≤ E := mul_nonneg (by positivity) hQ
  have hk : 0 ≤ k := div_nonneg (by positivity) (by positivity)
  have hcg : 0 ≤ cg := by
    dsimp only [cg, growthConstant]
    have := vecEuclideanNorm_nonneg (b 0)
    positivity
  have hmem (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :=
    mem_straightenedEllipsoid_of_common_innerCylinder hρ (hr i) (hR i)
      (hclose i) (hsize i) hp
  have hclosed (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :
      straightenedPoint (g i) p ∈ scalarParabolicClosedCylinder a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r i) (R i))) :=
    ⟨⟨haα.le.trans hp.1.1, hp.1.2.1⟩, subset_closure (hmem i p hp)⟩
  have hactive : A ⊆ K := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.1.le, subset_closure hp.1.2.2⟩,
      (show radialSq p ≤ S ^ 2 from (show radialSq p < S ^ 2 from hp.2).le)⟩
  have hvc (i : Fin 2) : ContinuousOn (v i) K :=
    (hu i).1.comp (continuous_straightenedPoint (hg i).continuous).continuousOn (hclosed i)
  have hreg (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) :=
    straightenedPullback_dirichlet_sliceRegular
      (isOpen_straightenedEllipsoid n (hr i) (hR i)) (hg i) (hu i) p
      ⟨⟨haα.trans_le hp.1.1, hp.1.2.1⟩, hmem i p (hactive hp)⟩
  have hbound (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) : |v i p| ≤ C :=
    abs_le_straightened_dirichlet hlam hB hBs hbs (haα.trans hατ) (hr i) (hR i)
      (hg i) hε F (u i) (hu i) hC hFC _ (hclosed i p hp)
  have hcollar (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K)
      (hfr : p.position ∈ frontier (movingDomain (euclideanBall 0 ρ) Γ p.time)) :
      |v i p| ≤ C * Q := by
    have he := abs_le_min_collar_straightened_dirichlet hlam hB hBs hbs haα hατ
      (hr i) (hR i) hd (hdr i) (hg i) hL (hgL i) hε hC F hFC (hsupp i) (u i) (hu i) p
      ⟨⟨hp.1.1, hp.1.2.1⟩, subset_closure (hmem i p hp)⟩
    have hb' := distance_to_approximating_boundary_le_of_common_frontier hρ (hrr0 i)
      (hclose i p.time ⟨hp.1.1, hp.1.2.1⟩) hfr
    have hw : barrierW (collarKappa L lam)
        (r i - vecEuclideanNorm (p.position - g i p.time)) ≤
        barrierW (collarKappa L lam) (r0 - ρ + η) := by
      rcases hb'.lt_or_eq with h | h
      · exact (barrierW_strictMono hκ h).le
      · rw [h]
    exact he.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right hw hW.le)) hC)
  have hφ (p : KineticPoint n) : 0 < Φ p := growthBarrier_pos cg τ p
  have hφreg (p : KineticPoint n) : IsSliceRegularAt Φ p := isSliceRegularAt_growthBarrier cg τ p
  have hφop (p : KineticPoint n) : viscousTransportedOperator B b ε Φ p ≤ -Φ p :=
    viscousTransportedOperator_growthBarrier_le hε1 (fun s y z => (hB s y z).2) hb τ p
  have hterm (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) (hτ : p.time = τ) :
      v i p = F (p.position, p.velocity) := by
    have he := (hu i).2.2.2.1 (straightenedPoint (g i) p).2 (hclosed i p hp).2
    simpa only [v, straightenedPullback, straightenedPoint, hτ,
      spatialY_spatialPack, spatialZ_spatialPack, add_sub_cancel] using he
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ p ∈ K, s * (v 0 p - v 1 p) ≤ E + k * Φ p := by
    have hmax := bounded_comparison (b := b) (isOpen_euclideanBall 0 ρ) hΓ hlam hB hε
      (a := α) (T := τ) (R := S) (u := fun p => s * (v 0 p - v 1 p) - E - k * Φ p)
      ((((hvc 0).sub (hvc 1)).const_smul s).sub continuousOn_const |>.sub
        ((continuous_const.mul (continuous_growthBarrier cg τ)).continuousOn))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := hmax p hp
      linarith
    · intro p hp
      exact ((((hreg 0 p hp).1.sub (hreg 1 p hp).1).const_mul s).sub
        (IsSliceRegularAt.const E p)).sub ((hφreg p).const_mul k)
    · intro p hp
      rw [viscousTransportedOperator_sub
          ((((hreg 0 p hp).1.sub (hreg 1 p hp).1).const_mul s).sub
            (IsSliceRegularAt.const E p)) ((hφreg p).const_mul k),
        viscousTransportedOperator_sub
          (((hreg 0 p hp).1.sub (hreg 1 p hp).1).const_mul s) (IsSliceRegularAt.const E p),
        viscousTransportedOperator_const_mul s ((hreg 0 p hp).1.sub (hreg 1 p hp).1),
        viscousTransportedOperator_sub (hreg 0 p hp).1 (hreg 1 p hp).1,
        (hreg 0 p hp).2, (hreg 1 p hp).2, viscousTransportedOperator_const,
        viscousTransportedOperator_const_mul k (hφreg p)]
      have hn := mul_nonpos_of_nonneg_of_nonpos hk (le_trans (hφop p) (by linarith [hφ p]))
      linarith
    · intro p hp hτ
      rw [hterm 0 p hp hτ, hterm 1 p hp hτ, sub_self, mul_zero]
      have := mul_nonneg hk (hφ p).le
      linarith
    · intro p hp hfr
      have h0 := abs_le.mp (hcollar 0 p hp hfr)
      have h1 := abs_le.mp (hcollar 1 p hp hfr)
      have hn := mul_nonneg hk (hφ p).le
      dsimp only [E]
      rcases hs with rfl | rfl <;> linarith
    · intro p hp he
      have h0 := abs_le.mp (hbound 0 p hp)
      have h1 := abs_le.mp (hbound 1 p hp)
      have hdom := one_add_radialSq_le_growthBarrier hcg hp.1.2.1
      rw [he] at hdom
      have hb' : 2 * C ≤ k * Φ p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hdom (by positivity)
      rcases hs with rfl | rfl <;> linarith
  intro p hp
  have h0 := side 1 (Or.inl rfl) p hp
  have h1 := side (-1) (Or.inr rfl) p hp
  have he : E + k * Φ p = 2 * C * (Φ p / (1 + S ^ 2) + Q) := by
    ring
  rw [he] at h0 h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- Terminal support remains strictly inside the moving ellipsoid throughout a window
whose length depends on the collar distance and the common curve Lipschitz constant. -/
theorem mem_straightenedEllipsoid_of_terminal_support_window
    {n : ℕ} {r R d Z L τ : ℝ} (hr : 0 < r) (hR : 0 < R) (hd : 0 < d)
    (hL : 0 ≤ L) {g : ℝ → Vec n}
    (hgL : ∀ s t, vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    {F : BoundedBorel (EvolutionAmbientState n)}
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * d ≤ r - vecEuclideanNorm (q.1 - g τ))
    (hsuppZ : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      vecEuclideanNorm q.2 ≤ Z)
    (hsize : (r - d) ^ 2 / r ^ 2 + Z ^ 2 / R ^ 2 < 1)
    {p : KineticPoint n} (hτ : p.time ≤ τ) (hwin : τ - d / (1 + L) ≤ p.time)
    (hp : (p.position, p.velocity) ∈ tsupport (F : EvolutionAmbientState n → ℝ)) :
    (straightenedPoint g p).2 ∈ openEllipsoid (straightenedEllipsoidMatrix n r R) := by
  have hg : vecEuclideanNorm (g τ - g p.time) ≤ d := by
    have ht := hgL τ p.time
    rw [abs_of_nonneg (sub_nonneg.mpr hτ)] at ht
    have hw : τ - p.time ≤ d / (1 + L) := by linarith
    have he : d / (1 + L) * (1 + L) = d := div_mul_cancel₀ _ (by linarith)
    have hdq : 0 ≤ d / (1 + L) := div_nonneg hd.le (by linarith)
    nlinarith
  have hnorm : vecEuclideanNorm (p.position - g p.time) ≤ r - d := by
    have he : p.position - g p.time = (p.position - g τ) + (g τ - g p.time) := by abel
    rw [he]
    have hsum := vecEuclideanNorm_add_le (p.position - g τ) (g τ - g p.time)
    have hs := hsupp _ hp
    linarith
  have hY : vecNormSq (p.position - g p.time) ≤ (r - d) ^ 2 := by
    have he := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) hnorm 2
    rwa [vecEuclideanNorm_sq] at he
  have hZ' : vecNormSq p.velocity ≤ Z ^ 2 := by
    have he := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hsuppZ _ hp) 2
    rwa [vecEuclideanNorm_sq] at he
  rw [(straightenedEllipsoid_characterization n r R hr hR).2]
  simp only [straightenedPoint, spatialY_spatialPack, spatialZ_spatialPack]
  exact lt_of_le_of_lt
    (add_le_add (div_le_div_of_nonneg_right hY (sq_nonneg r))
      (div_le_div_of_nonneg_right hZ' (sq_nonneg R))) hsize

/-- A compact terminal support has a uniform Euclidean transported-coordinate bound. -/
theorem exists_transported_terminal_support_bound
    {n : ℕ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hFc : HasCompactSupport (F : EvolutionAmbientState n → ℝ)) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      vecEuclideanNorm q.2 ≤ Z := by
  obtain ⟨Z, hZ⟩ := hFc.bddAbove_image
    (continuous_vecEuclideanNorm.comp continuous_snd).continuousOn
  refine ⟨max Z 0, le_max_right _ _, fun q hq => ?_⟩
  exact (hZ ⟨q, hq, rfl⟩).trans (le_max_left _ _)

/-- Every sufficiently large transported radius satisfies the terminal support margin
condition. The threshold depends only on the fixed diffused radius, collar margin and Z. -/
theorem exists_transportedRadius_terminal_window {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hdr : d < r) (Z : ℝ) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ R : ℝ, R0 ≤ R →
      (r - d) ^ 2 / r ^ 2 + Z ^ 2 / R ^ 2 < 1 := by
  have hsq : (r - d) ^ 2 < r ^ 2 := by nlinarith
  have hfrac := (div_lt_one (sq_pos_of_pos hr)).mpr hsq
  let η := 1 - (r - d) ^ 2 / r ^ 2
  have hη : 0 < η := sub_pos.mpr hfrac
  let R0 := 1 + (Z ^ 2 + 1) / η
  have hR01 : 1 < R0 := by
    change 1 < 1 + (Z ^ 2 + 1) / η
    have : 0 < (Z ^ 2 + 1) / η := div_pos (by positivity) hη
    linarith
  refine ⟨R0, by linarith, fun R hR => ?_⟩
  have hR1 := hR01.le.trans hR
  have hRsq : R0 ≤ R ^ 2 := by nlinarith
  have he : η * R0 = η + (Z ^ 2 + 1) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hη.ne']
  have hz : Z ^ 2 < η * R ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hRsq hη.le
    linarith
  have hf : Z ^ 2 / R ^ 2 < η := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  dsimp only [η] at hf
  linarith

/-- A fixed common inner cylinder is contained in all sufficiently large ellipsoids
whose diffused radii have a common lower bound separated from the inner cylinder. -/
theorem exists_transportedRadius_common_innerCylinder
    {rmin ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) (hgap : ρ + η < rmin) (S : ℝ) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ r R : ℝ, rmin ≤ r → R0 ≤ R →
      (ρ + η) ^ 2 / r ^ 2 + S ^ 2 / R ^ 2 < 1 := by
  have hrmin : 0 < rmin := lt_trans (by linarith) hgap
  obtain ⟨R0, hR0, hR⟩ := exists_transportedRadius_terminal_window hrmin
    (sub_pos.mpr hgap) (by linarith : rmin - (ρ + η) < rmin) S
  refine ⟨R0, hR0, fun r R hr hRR => ?_⟩
  have hsize := hR R hRR
  have he : rmin - (rmin - (ρ + η)) = ρ + η := by ring
  rw [he] at hsize
  have hdiv : (ρ + η) ^ 2 / r ^ 2 ≤ (ρ + η) ^ 2 / rmin ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hrmin)
      (pow_le_pow_left₀ hrmin.le hr 2)
  linarith

/-- The original terminal support margin survives the source inner-ball approximation
with radius loss α and centre error at most α/2, once α ≤ d. -/
theorem terminal_support_margin_of_innerBall_close
    {n : ℕ} {Γ g : ℝ → Vec n} {τ r0 α d : ℝ} (hαd : α ≤ d)
    {F : BoundedBorel (EvolutionAmbientState n)}
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (hc : vecEuclideanNorm (g τ - Γ τ) ≤ α / 2) :
    ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * d ≤ (r0 - α) - vecEuclideanNorm (q.1 - g τ) := by
  intro q hq
  have hclose := vecEuclideanNorm_sub_add_le (c := (0 : Vec n)) hc q.1
  simp only [add_zero] at hclose
  have hs := hsupp q hq
  have hα0 : 0 ≤ α := by
    have := (vecEuclideanNorm_nonneg _).trans hc
    linarith
  linarith
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder
/-- The manuscript Cauchy estimate for actual inner-ball ellipsoid approximants, with
constant independent of both approximation indices and transported truncation radii. -/
theorem exists_transportedRadius_dirichlet_cauchy_bound
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 δ A S d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hA : 0 ≤ A) (hAd : A ≤ d) (hgap : 3 / 2 * A < δ) (hδr : δ < r0)
    (hd : 0 < d) (hdr : d < r0 / 4) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ : ℝ → Vec n} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ)) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ (β R : Fin 2 → ℝ),
      (∀ i, 0 < β i ∧ β i ≤ A) → (∀ i, R0 ≤ R i) →
      ∀ (g : Fin 2 → ℝ → Vec n),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) →
      (∀ i s t, vecEuclideanNorm (g i s - g i t) ≤ L * |s - t|) →
      (∀ i s, s ∈ Icc α τ → vecEuclideanNorm (g i s - Γ s) ≤ β i / 2) →
      ∀ (u : Fin 2 → TimeVelocity (n + n) → ℝ),
      (∀ i, IsClassicalBackwardDirichletSolution a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β i) (R i)))
        (straightenedCoefficient B (g i) ε) (straightenedDrift b (g i))
        (fun _ _ => 0) (fun _ _ => 0)
        (fun x => F (g i τ + spatialY x, spatialZ x)) (fun _ => 0) (u i)) →
      ∀ p ∈ movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
        {q | radialSq q ≤ S ^ 2},
        |straightenedPullback (g 0) (u 0) p - straightenedPullback (g 1) (u 1) p| ≤
          2 * C * (growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) τ p /
            (1 + S ^ 2) + barrierW (collarKappa L lam) (δ + 3 / 2 * A) /
              barrierW (collarKappa L lam) d) := by
  obtain ⟨R0, hR0, hsize⟩ := exists_transportedRadius_common_innerCylinder
    (sub_pos.mpr hδr) (by linarith : 0 ≤ A / 2)
    (by linarith : (r0 - δ) + A / 2 < r0 - A) S
  refine ⟨R0, hR0, ?_⟩
  intro β R hβ hR g hg hgL hclose u hu p hp
  have hr (i : Fin 2) : 0 < r0 - β i := by linarith [(hβ i).2]
  have hd' (i : Fin 2) : d < r0 - β i := by linarith [(hβ i).2]
  have hc (i : Fin 2) (s : ℝ) (hs : s ∈ Icc α τ) :
      vecEuclideanNorm (g i s - Γ s) ≤ A / 2 :=
    (hclose i s hs).trans (by linarith [(hβ i).2])
  have ht (i : Fin 2) :=
    terminal_support_margin_of_innerBall_close ((hβ i).2.trans hAd) hsupp
      (hclose i τ ⟨hατ.le, le_rfl⟩)
  have he := abs_sub_le_common_innerCylinder_straightened_dirichlet
    hlam hB hBs hbs hb haα hατ (sub_pos.mpr hδr)
    (by linarith : r0 - δ ≤ r0) (by linarith : 0 ≤ A / 2)
    hd hL hε hε1 hC hΓ g (fun i => r0 - β i) R hg hgL hr
    (fun i => hR0.trans_le (hR i)) (fun i => by linarith [(hβ i).1]) hd' hc
    (fun i => hsize _ _ (by linarith [(hβ i).2]) (hR i)) F hFC ht u hu p hp
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hW := barrierW_pos hκ hd
  have hm : barrierW (collarKappa L lam) (r0 - (r0 - δ) + A / 2) ≤
      barrierW (collarKappa L lam) (δ + 3 / 2 * A) := by
    have hb' : r0 - (r0 - δ) + A / 2 ≤ δ + 3 / 2 * A := by linarith
    rcases hb'.lt_or_eq with h | h
    · exact (barrierW_strictMono hκ h).le
    · rw [h]
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (div_le_div_of_nonneg_right hm hW.le)) (by positivity))
end

section
open Filter
open scoped Topology
/-- The concrete growth/collar error can be made arbitrarily small, with any prescribed
inner-radius tolerance and transported cutoff. -/
theorem exists_small_dirichlet_comparison_parameters
    {κ d δ0 r0 C M e : ℝ} (_hκ : 0 < κ) (hd : 0 < d) (hδ0 : 0 < δ0)
    (hr0 : 0 < r0) (hC : 0 ≤ C) (hM : 0 ≤ M) (he : 0 < e) (S0 : ℝ) :
    ∃ δ A S : ℝ, 0 < δ ∧ δ ≤ δ0 ∧ δ < r0 ∧ 0 < A ∧ A ≤ d ∧
      3 / 2 * A < δ ∧ S0 ^ 2 ≤ S ^ 2 ∧
      2 * C * (M / (1 + S ^ 2) + barrierW κ (δ + 3 / 2 * A) / barrierW κ d) < e := by
  let q (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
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
    simpa only [Function.comp_def, barrierW, mul_zero, exp_zero, sub_self,
      zero_div, add_zero] using h
  have hjS : ∀ᶠ j : ℕ in atTop, |S0| < (j : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |S0|)).mono
      fun j hj => by linarith
  obtain ⟨j, hjδ, hjr, hjd, hjS, hje⟩ :=
    (hq.eventually (gt_mem_nhds hδ0)).and
      ((hq.eventually (gt_mem_nhds hr0)).and
        ((hq.eventually (gt_mem_nhds hd)).and (hjS.and
          (herr.eventually (gt_mem_nhds he))))) |>.exists
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hqpos : 0 < q j := by dsimp [q]; positivity
  have hden : (j : ℝ) + 1 ≤ 1 + ((j : ℝ) + 1) ^ 2 := by nlinarith
  have hsmall : M / (1 + ((j : ℝ) + 1) ^ 2) ≤ M * q j := by
    dsimp only [q]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hM (by positivity) hden
  refine ⟨q j, q j / 4, (j : ℝ) + 1, hqpos, hjδ.le, hjr,
    (by positivity), (by linarith), (by linarith), ?_, ?_⟩
  · nlinarith [sq_abs S0, abs_nonneg S0]
  · exact (mul_le_mul_of_nonneg_left (add_le_add hsmall (le_refl _))
      (by positivity)).trans_lt hje
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology MatrixOrder
/-- Actual finite ellipsoid approximants are uniformly Cauchy on every bounded inner
cylinder. The transported radii only need to tend to infinity. -/
theorem uniformCauchySeqOn_innerBall_dirichlet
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
    UniformCauchySeqOn (fun k => straightenedPullback (g k) (u k)) atTop
      (movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
        {p | radialSq p ≤ S0 ^ 2}) := by
  let K := movingClosedSlab (euclideanBall 0 (r0 - δ0)) Γ α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  let cg := growthConstant n Lam (vecEuclideanNorm (b 0)) Lb
  obtain ⟨M0, hM0⟩ := (isCompact_movingClosedSlab_inter
    (Ω := euclideanBall 0 (r0 - δ0)) hΓ α τ S0).bddAbove_image
    (continuous_growthBarrier cg τ).continuousOn
  let M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hΦ : ∀ p ∈ K, growthBarrier cg τ p ≤ M :=
    fun p hp => (hM0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro e he
  obtain ⟨δ, A, S, hδ, hδδ0, hδr0, hA, hAd, hgap, hS, herr⟩ :=
    exists_small_dirichlet_comparison_parameters
      (div_pos (by linarith : 0 < 1 + L) hlam) hd hδ0
      (by linarith : 0 < r0) hC hM he S0
  obtain ⟨R0, -, hcompare⟩ := exists_transportedRadius_dirichlet_cauchy_bound
    hlam hB hBs hbs hb haα hατ hA.le hAd hgap hδr0 hd hdr hL hε hε1 hC
    hΓ F hFC hsupp
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hβlim.eventually (gt_mem_nhds hA)).and
      (hRlim.eventually (eventually_ge_atTop R0)))
  refine ⟨N, ?_⟩
  intro k hk l hl p hp
  let j (i : Fin 2) := if i = 0 then k else l
  have hj (i : Fin 2) : N ≤ j i := by dsimp [j]; split_ifs <;> assumption
  have hp' : p ∈ movingClosedSlab (euclideanBall 0 (r0 - δ)) Γ α τ ∩
      {p | radialSq p ≤ S ^ 2} := by
    refine ⟨⟨hp.1.1, hp.1.2.1, ?_⟩, (hp.2).trans hS⟩
    apply mem_closure_movingDomain_iff.mpr
    apply closure_mono (euclideanBall_mono (by linarith : 0 ≤ r0 - δ0)
      (by linarith : r0 - δ0 ≤ r0 - δ))
    exact mem_closure_movingDomain_iff.mp hp.1.2.2
  have he' := hcompare (fun i => β (j i)) (fun i => R (j i))
    (fun i => ⟨hβpos _, (hN _ (hj i)).1.le⟩) (fun i => (hN _ (hj i)).2)
    (fun i => g (j i)) (fun i => hg _) (fun i => hgL _)
    (fun i => hclose _) (fun i => u (j i)) (fun i => hu _) p hp'
  have hbound : growthBarrier cg τ p / (1 + S ^ 2) ≤ M / (1 + S ^ 2) :=
    div_le_div_of_nonneg_right (hΦ p hp) (by positivity)
  have hfinal := he'.trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add hbound (le_refl _)) (by positivity)).trans_lt herr)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa only [j, ite_true, h10, ite_false, dist_eq] using hfinal
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder
/-- The actual approximant has a common collar bound measured from the original curve.
All constants are independent of the approximation error and transported radius. -/
theorem abs_le_original_collar_straightened_dirichlet
    {n : ℕ} {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a α τ r0 R β d L C ε : ℝ} (haα : a < α) (hατ : α < τ)
    (hR : 0 < R) (hβ : 0 ≤ β) (hβd : β ≤ d) (hd : 0 < d) (hdr : d < r0 / 4)
    {Γ g : ℝ → Vec n} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : 0 ≤ L)
    (hgL : ∀ s t, vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    (hclose : ∀ s ∈ Icc α τ, vecEuclideanNorm (g s - Γ s) ≤ β / 2)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      4 * d ≤ r0 - vecEuclideanNorm (q.1 - Γ τ))
    (u : TimeVelocity (n + n) → ℝ)
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β) R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β) R)),
      |straightenedPullback g u p| ≤ C *
        (barrierW (collarKappa L lam) (r0 - vecEuclideanNorm (p.position - Γ p.time)) /
          barrierW (collarKappa L lam) d) := by
  intro p hp
  have hs := terminal_support_margin_of_innerBall_close hβd hsupp
    (hclose τ ⟨hατ.le, le_rfl⟩)
  have he := abs_le_min_collar_straightened_dirichlet hlam hB hBs hbs haα hατ
    (by linarith : 0 < r0 - β) hR hd (by linarith : d < r0 - β)
    hg hL hgL hε hC F hFC hs u hu p hp
  have hc : vecEuclideanNorm (Γ p.time - g p.time) ≤ β / 2 := by
    rw [vecEuclideanNorm_sub_comm]
    exact hclose p.time hp.1
  have hh := vecEuclideanNorm_sub_add_le (c := (0 : Vec n)) hc p.position
  simp only [add_zero] at hh
  have hdist : (r0 - β) - vecEuclideanNorm (p.position - g p.time) ≤
      r0 - vecEuclideanNorm (p.position - Γ p.time) := by linarith
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hW := barrierW_pos hκ hd
  have hw : barrierW (collarKappa L lam)
      ((r0 - β) - vecEuclideanNorm (p.position - g p.time)) ≤
      barrierW (collarKappa L lam) (r0 - vecEuclideanNorm (p.position - Γ p.time)) := by
    rcases hdist.lt_or_eq with h | h
    · exact (barrierW_strictMono hκ h).le
    · rw [h]
  exact he.trans (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (div_le_div_of_nonneg_right hw hW.le)) hC)
end

end HypoellipticAleksandrov.KineticAleksandrov
