module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TruncationWeak
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Finite-domain classical transfer without an interior smoothness premise

The actual scalar C1,2 Dirichlet solution has joint first differentiability. That is
sufficient for the slice regularity and pointwise equation used by compact comparison.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped Topology

section
variable {n : ℕ}

/-- The actual scalar Dirichlet solution transfers to a slice-regular kinetic solution
on its finite open cylinder; no Hörmander or joint C2 premise is needed. -/
theorem straightenedPullback_dirichlet_sliceRegular {D} (hD : IsOpen D)
    {g} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {B} {b} {ε a τ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u}
    (hu : IsClassicalBackwardDirichletSolution a τ D
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0) (fun x => F (g τ + spatialY x, spatialZ x))
      (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicOpenCylinder a τ D,
      IsSliceRegularAt (straightenedPullback g u) p ∧
      viscousTransportedOperator B b ε (straightenedPullback g u) p = 0 := by
  intro p hp
  have hd := scalarC12_differentiableAt (isOpen_Ioo.prod hD) hu.2.1 hp
  have hs := hu.2.1.spatialSlice_contDiffAt hp
  have hgd := (hg.differentiable (by simp)) p.time
  refine ⟨⟨by
      refine DifferentiableAt.comp p.time hd (differentiableAt_id.prodMk ?_)
      have hfun : (fun r => spatialPack (p.position - g r) p.velocity) =
          fun r => embedYCLM n (p.position - g r) + spatialPack 0 p.velocity := by
        funext r
        rw [embedYCLM_apply, ← spatialPack_add, add_zero, zero_add]
      rw [hfun]
      exact ((embedYCLM n).differentiableAt.comp p.time (hgd.const_sub p.position)).add_const _,
      ContDiffAt.comp
        (f := fun y => spatialPack (y - g p.time) p.velocity) p.position hs
        (contDiff_spatialPack (contDiff_id.sub contDiff_const) contDiff_const).contDiffAt,
      ContDiffAt.comp
        (f := spatialPack (p.position - g p.time)) p.velocity hs
        (contDiff_spatialPack contDiff_const contDiff_id).contDiffAt⟩, ?_⟩
  rw [show viscousTransportedOperator B b ε (straightenedPullback g u) p = scalarParabolicOperator (straightenedCoefficient B g ε) (straightenedDrift b g) u (straightenedPoint g p) from by
      rw [viscousTransportedOperator_apply, transportedForwardOperator_apply,
        scalarParabolicOperator_apply, kineticTimeDerivative_straightenedPullback hgd hd,
        kineticVelocityGradient_straightenedPullback (hs.differentiableAt (by norm_num)),
        show straightenedCoefficient B g ε (straightenedPoint g p).1 (straightenedPoint g p).2 = viscousBlockMatrix (B p.time p.position p.velocity) ε from by
            simp [straightenedCoefficient, straightenedPoint], show straightenedDrift b g (straightenedPoint g p).1 (straightenedPoint g p).2 = spatialPack (-deriv g p.time) (b p.position) from by
            simp [straightenedDrift, straightenedPoint],
        matrixContraction_viscousBlockMatrix, vecDot_spatialPack_left]
      have hH := by
        funext i j
        exact (diffusedHessian_straightenedPullback hs i j).symm
      rw [hH, Finset.sum_congr rfl fun i _ => kineticVelocityHessian_straightenedPullback hs i i]
      simp only [fullKineticCoefficientAt_apply]
      ring]
  simpa using hu.2.2.1 _ hp

/-- The straightening map, with its explicit inverse, is a homeomorphism on the literal
kinetic and scalar time-spatial carriers. -/
def straightenedPointHomeomorph (g : ℝ → PDE.Vec n) (hg : Continuous g) :
    KineticPoint n ≃ₜ TimeVelocity (n + n) where
  toFun := straightenedPoint g
  invFun q := ⟨q.1, g q.1 + spatialY q.2, spatialZ q.2⟩
  left_inv p := by
    ext <;> simp [straightenedPoint]
  right_inv q := by
    rcases q with ⟨t, x⟩
    simp [straightenedPoint]
  continuous_toFun := continuous_straightenedPoint hg
  continuous_invFun := KineticPoint.continuous_mk continuous_fst
    ((hg.comp continuous_fst).add
      ((contDiff_spatialY (m := 0)).continuous.comp continuous_snd))
    ((contDiff_spatialZ (m := 0)).continuous.comp continuous_snd)

end

open Filter

/-!
# The ball containing the finite ellipsoid

Membership in the actual closed ellipsoid implies the Euclidean diffused block radius
bound needed for the collar barrier. No description of the ellipsoid frontier is assumed.
-/

/-!
# Approximating moving balls for the regularised-curve construction

In the construction of Proposition 2.1 (for `Ω = B_{r₀}(c)`), the moving ball `γ + B_{r₀}(c)` is
exhausted by the balls `γ_k + B_{r₀ - α_k}(c)` with smooth curves `γ_k`, where
`α_{k+1} ≤ α_k / 4` and `‖γ_k - γ‖_∞ ≤ α_k / 2`.  This file proves the elementary geometric
facts: the balls lie inside `Ω_σ`, are nested, and exhaust `Ω_σ`.
-/

section
variable {n : ℕ} {c : PDE.Vec n}

/-- Membership in the moving ball `γ(σ) + B_R(c)`. -/
theorem mem_movingDomain_euclideanBall_iff_norm_lt {R}
    (hR : 0 < R) {γ} {σ} {y : PDE.Vec n} :
    y ∈ movingDomain (PDE.euclideanBall c R) γ σ ↔
      PDE.vecEuclideanNorm (y - (γ σ + c)) < R := by
  rw [mem_movingDomain_iff, PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_sub]

/-- Perturbing the centre curve by at most `ε` moves the distance to the centre by at most `ε`. -/
theorem vecEuclideanNorm_sub_add_le {γ γ' : ℝ → PDE.Vec n} {σ ε}
    (h : PDE.vecEuclideanNorm (γ' σ - γ σ) ≤ ε) y :
    PDE.vecEuclideanNorm (y - (γ' σ + c)) ≤ PDE.vecEuclideanNorm (y - (γ σ + c)) + ε := by
  have h1 : y - (γ' σ + c) = y - (γ σ + c) + (γ σ - γ' σ) := by abel
  rw [← PDE.vecEuclideanNorm_sub_comm] at h
  rw [h1]
  exact (PDE.vecEuclideanNorm_add_le _ _).trans (by linarith)

/-- A ball around a curve uniformly `ε`-close to `γ` lies in the larger ball of radius
`r + ε` around `γ`. -/
theorem movingDomain_euclideanBall_subset_of_close {r r' ε}
    (hr : 0 < r) (hrr : r + ε ≤ r') {γ γ'}
    (hγ : ∀ σ, PDE.vecEuclideanNorm (γ' σ - γ σ) ≤ ε) σ :
    movingDomain (PDE.euclideanBall c r) γ' σ ⊆ movingDomain (PDE.euclideanBall c r') γ σ := by
  intro y hy
  have hε := (PDE.vecEuclideanNorm_nonneg _).trans (hγ σ)
  rw [mem_movingDomain_euclideanBall_iff_norm_lt hr] at hy
  rw [mem_movingDomain_euclideanBall_iff_norm_lt (by linarith)]
  have h' : PDE.vecEuclideanNorm (y - (γ σ + c)) ≤ PDE.vecEuclideanNorm (y - (γ' σ + c)) + ε := by
    have h1 : y - (γ σ + c) = y - (γ' σ + c) + (γ' σ - γ σ) := by abel
    rw [h1]
    exact (PDE.vecEuclideanNorm_add_le _ _).trans (by linarith [hγ σ])
  linarith

/-- The approximating moving ball `γ_k + B_{r₀ - α_k}(c)` lies inside `Ω_σ = γ + B_{r₀}(c)`
when `‖γ_k - γ‖ ≤ α_k / 2`. -/
theorem movingDomain_approx_subset {r₀ α} (hα : α < r₀)
    {γ γ'} (hγ : ∀ σ, PDE.vecEuclideanNorm (γ' σ - γ σ) ≤ α / 2)
    (hα0 : 0 ≤ α) σ :
    movingDomain (PDE.euclideanBall c (r₀ - α)) γ' σ ⊆
      movingDomain (PDE.euclideanBall c r₀) γ σ :=
  movingDomain_euclideanBall_subset_of_close (by linarith) (by linarith) hγ σ

/-- Consecutive approximating balls are nested: if `‖γ_k - γ‖ ≤ α_k / 2`,
`‖γ_{k+1} - γ‖ ≤ α_{k+1} / 2` and `α_{k+1} ≤ α_k / 4`, then
`γ_k + B_{r₀ - α_k}(c) ⊆ γ_{k+1} + B_{r₀ - α_{k+1}}(c)`. -/
theorem movingDomain_approx_mono {r₀ α α'} (hα : α < r₀)
    (hα'0 : 0 ≤ α') (hαα : α' ≤ α / 4) {γ γ₁ γ₂ : ℝ → PDE.Vec n}
    (h₁ : ∀ σ, PDE.vecEuclideanNorm (γ₁ σ - γ σ) ≤ α / 2)
    (h₂ : ∀ σ, PDE.vecEuclideanNorm (γ₂ σ - γ σ) ≤ α' / 2) σ :
    movingDomain (PDE.euclideanBall c (r₀ - α)) γ₁ σ ⊆
      movingDomain (PDE.euclideanBall c (r₀ - α')) γ₂ σ := by
  have hd : ∀ s, PDE.vecEuclideanNorm (γ₁ s - γ₂ s) ≤ α / 2 + α' / 2 := by
    intro s
    have h1 : γ₁ s - γ₂ s = γ₁ s - γ s + (γ s - γ₂ s) := by abel
    rw [h1]
    exact (PDE.vecEuclideanNorm_add_le _ _).trans (add_le_add (h₁ s) (by
      rw [PDE.vecEuclideanNorm_sub_comm]
      exact h₂ s))
  exact movingDomain_euclideanBall_subset_of_close (by linarith) (by linarith) hd σ

/-- The approximating moving balls exhaust `Ω_σ`. -/
theorem iUnion_movingDomain_approx {r₀}
    {α} (hαpos : ∀ k, 0 < α k) (hαr : ∀ k, α k < r₀)
    (hαlim : Tendsto α atTop (𝓝 0)) {γ} {γs : ℕ → ℝ → PDE.Vec n}
    (hγ : ∀ k σ, PDE.vecEuclideanNorm (γs k σ - γ σ) ≤ α k / 2) σ :
    (⋃ k, movingDomain (PDE.euclideanBall c (r₀ - α k)) (γs k) σ) =
      movingDomain (PDE.euclideanBall c r₀) γ σ := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) fun y hy => ?_
  · exact movingDomain_approx_subset (hαr k) (hγ k) (hαpos k).le σ
  · obtain ⟨k, hk⟩ := (show ∀ᶠ k in atTop, y ∈ movingDomain (PDE.euclideanBall c (r₀ - α k)) (γs k) σ from by
        rw [mem_movingDomain_euclideanBall_iff_norm_lt (lt_trans (hαpos 0) (hαr 0))] at hy
        have hδ : 0 < (r₀ - PDE.vecEuclideanNorm (y - (γ σ + c))) / 2 := by linarith
        filter_upwards [hαlim.eventually (gt_mem_nhds hδ)] with k hk
        have hrk : 0 < r₀ - α k := by
          bound
        rw [mem_movingDomain_euclideanBall_iff_norm_lt hrk]
        have h := vecEuclideanNorm_sub_add_le (c := c) (hγ k σ) y
        linarith).exists
    exact mem_iUnion.mpr ⟨k, hk⟩

end

/-!
# A terminal window uniform along the finite ellipsoid exhaustion

Compact terminal support, a common curve Lipschitz constant and an explicit lower
truncation radius ensure that the terminal datum vanishes on every actual lateral face
in the window. This is proved before constructing any full-domain solution.
-/

/-- Terminal support remains strictly inside the moving ellipsoid throughout a window
whose length depends on the collar distance and the common curve Lipschitz constant. -/
theorem mem_straightenedEllipsoid_of_terminal_support_window
    {n} {r R d Z L τ} (hr : 0 < r) (hR : 0 < R) (hd : 0 < d)
    (hL : 0 ≤ L) {g}
    (hgL : ∀ s t, PDE.vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    {F : BoundedBorel (EvolutionAmbientState n)}
    (hsupp : ∀ q ∈ tsupport F,
      2 * d ≤ r - PDE.vecEuclideanNorm (q.1 - g τ))
    (hsuppZ : ∀ q ∈ tsupport F,
      PDE.vecEuclideanNorm q.2 ≤ Z)
    (hsize : (r - d) ^ 2 / r ^ 2 + Z ^ 2 / R ^ 2 < 1)
    {p} (hτ : p.time ≤ τ) (hwin : τ - d / (1 + L) ≤ p.time)
    (hp : (p.position, p.velocity) ∈ tsupport F) :
    (straightenedPoint g p).2 ∈ openEllipsoid (straightenedEllipsoidMatrix n r R) := by
  have hg : PDE.vecEuclideanNorm (g τ - g p.time) ≤ d := by
    have ht := hgL τ p.time
    rw [abs_of_nonneg (sub_nonneg.mpr hτ)] at ht
    have hw : τ - p.time ≤ d / (1 + L) := by linarith
    have he : d / (1 + L) * (1 + L) = d := div_mul_cancel₀ _ (by linarith)
    have hdq : 0 ≤ d / (1 + L) := div_nonneg hd.le (by linarith)
    nlinarith
  have hnorm : PDE.vecEuclideanNorm (p.position - g p.time) ≤ r - d := by
    have he : p.position - g p.time = p.position - g τ + (g τ - g p.time) := by abel
    rw [he]
    have hsum := PDE.vecEuclideanNorm_add_le (p.position - g τ) (g τ - g p.time)
    have hs := hsupp _ hp
    linarith
  rw [(straightenedEllipsoid_characterization n r R hr hR).2]
  simp [straightenedPoint]
  refine lt_of_le_of_lt
    (add_le_add (div_le_div_of_nonneg_right ?_ (sq_nonneg r))
      (div_le_div_of_nonneg_right (by
        have he := pow_le_pow_left₀ (PDE.vecEuclideanNorm_nonneg _) (hsuppZ _ hp) 2
        rwa [PDE.vecEuclideanNorm_sq] at he) (sq_nonneg R))) hsize
  have he := pow_le_pow_left₀ (PDE.vecEuclideanNorm_nonneg _) hnorm 2
  rwa [PDE.vecEuclideanNorm_sq] at he

/-!
# Discharge of the transported-radius condition for terminal comparison

Compact terminal support supplies the transported bound Z. Any positive collar margin
then supplies a threshold R0 beyond which the actual ellipsoids contain that support
throughout the common terminal window.
-/

/-- Every sufficiently large transported radius satisfies the terminal support margin
condition. The threshold depends only on the fixed diffused radius, collar margin and Z. -/
theorem exists_transportedRadius_terminal_window {r d} (hr : 0 < r) (hd : 0 < d)
    (hdr : d < r) Z :
    ∃ R0, 0 < R0 ∧ ∀ R : ℝ, R0 ≤ R →
      (r - d) ^ 2 / r ^ 2 + Z ^ 2 / R ^ 2 < 1 := by
  let η := 1 - (r - d) ^ 2 / r ^ 2
  have hη : 0 < η := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hr)).mpr (by nlinarith))
  let R0 := 1 + (Z ^ 2 + 1) / η
  have hR01 : 1 < R0 := by
    have : 0 < (Z ^ 2 + 1) / η := div_pos (by positivity) hη
    linarith
  refine ⟨R0, by linarith, fun R hR => ?_⟩
  have hR1 := hR01.le.trans hR
  have hRsq : R0 ≤ R ^ 2 := by nlinarith
  have he : η * R0 = η + (Z ^ 2 + 1) := by rw [mul_add, mul_one, mul_div_cancel₀ _ hη.ne']
  have hz : Z ^ 2 < η * R ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hRsq hη.le
    linarith
  have hf : Z ^ 2 / R ^ 2 < η := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-!
# Uniform radius and support margins for the exhaustion comparison

These lemmas discharge the explicit geometric conditions in the finite comparison:
a common positive diffused-radius gap gives a transported cutoff threshold, and a
sufficiently small inner-ball error preserves the compact terminal support margin.
-/

/-- A fixed common inner cylinder is contained in all sufficiently large ellipsoids
whose diffused radii have a common lower bound separated from the inner cylinder. -/
theorem exists_transportedRadius_common_innerCylinder
    {rmin ρ η} (hρ : 0 < ρ) (hη : 0 ≤ η) (hgap : ρ + η < rmin) S :
    ∃ R0, 0 < R0 ∧ ∀ r R : ℝ, rmin ≤ r → R0 ≤ R →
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
    {n} {Γ g : ℝ → PDE.Vec n} {τ r0 α d} (hαd : α ≤ d)
    {F : BoundedBorel (EvolutionAmbientState n)}
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
    (hc : PDE.vecEuclideanNorm (g τ - Γ τ) ≤ α / 2) :
    ∀ q ∈ tsupport F,
      2 * d ≤ (r0 - α) - PDE.vecEuclideanNorm (q.1 - g τ) := by
  intro q hq
  have hclose := vecEuclideanNorm_sub_add_le (c := (0 : PDE.Vec n)) hc q.1
  simp only [add_zero] at hclose
  have hs := hsupp q hq
  have hα0 : 0 ≤ α := by
    have := (PDE.vecEuclideanNorm_nonneg _).trans hc
    linarith
  linarith

open scoped MatrixOrder

/-!
# The exhaustion-independent bound for supplied finite Dirichlet solutions

The constant bound is proved on the actual scalar cylinder before any exhaustion limit
is constructed. Only the supplied scalar C1,2 regularity is used.
-/

/-- Zero-source, zero-lateral classical Dirichlet solutions inherit the terminal absolute
bound on their entire closed finite cylinder, independently of the cylinder size. -/
theorem abs_le_of_classicalBackwardDirichlet_zero
    {d} {Ω} {a τ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (haτ : a < τ)
    A β
    (hA : IsContinuousCoefficient A)
    (hβ : Continuous (fun q : TimeVelocity d => β q.1 q.2))
    (hAp : ∀ s x, (A s x).PosSemidef)
    φ u
    (hu : IsClassicalBackwardDirichletSolution a τ Ω A β
      (fun _ _ => 0) (fun _ _ => 0) φ (fun _ => 0) u)
    {C} (hC : 0 ≤ C) (hφ : ∀ x ∈ closure Ω, |φ x| ≤ C) :
    ∀ q ∈ scalarParabolicClosedCylinder a τ Ω, |u q| ≤ C := by
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ q ∈ scalarParabolicClosedCylinder a τ Ω, s * u q + 0 ≤ C := by
    apply scalar_le_on_closedCylinder_of_terminal_lateral_le hΩ hΩb haτ A β hA hβ hAp
      (s * u · + 0)
    · exact (hu.1.const_smul s).add continuousOn_const
    · exact hu.2.1.const_mul_add_const s 0
    · intro q hq
      have heq := hu.2.2.1 q hq
      have hid := scalarParabolicZeroOrderOperator_const_mul_add_const
        A β (fun _ _ => 0) s 0 u q
      simp_all
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      simp only [mem_singleton_iff] at ht
      subst t
      rw [hu.2.2.2.1 x hx]
      rcases hs with rfl | rfl
      · grind
      · have := (abs_le.mp (hφ x hx)).1
        linarith
    · intro q hq
      rw [hu.2.2.2.2 q hq, mul_zero, zero_add]
      exact hC
  intro q hq
  have hp := side 1 (Or.inl rfl) q hq
  have hn := side (-1) (Or.inr rfl) q hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.Elementwise

/-!
# Uniform bounds on the actual truncation solutions

The scalar maximum principle is applied directly to the centered ellipsoid and its
supplied classical Dirichlet solution. No full-domain solution is used.
-/

/-- Every actual straightened finite Dirichlet solution has the original datum bound,
independent of the curve, both ellipsoid radii, and positive viscosity. -/
theorem abs_le_straightened_dirichlet {n} {lam Lam}
    {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a τ r R} (haτ : a < τ) (hr : 0 < r) (hR : 0 < R)
    {g} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {ε} (hε : 0 ≤ ε) (F : BoundedBorel (EvolutionAmbientState n))
    u
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u)
    {C} (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∀ q ∈ scalarParabolicClosedCylinder a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R)), |u q| ≤ C := by
  apply abs_le_of_classicalBackwardDirichlet_zero
    (isOpen_straightenedEllipsoid n hr hR) (isBounded_straightenedEllipsoid n hr hR)
    haτ (straightenedCoefficient B g ε) (straightenedDrift b g)
    (isSmoothCoefficient_straightenedCoefficient hBs hg ε).continuous
    (contDiff_straightenedDrift hbs hg).continuous
    (fun s x => ?_) _ u hu hC (fun x _ => hFC _)
  exact viscousBlockMatrix_posSemidef
    (posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) hε

/-!
# The pre-construction collar estimate on actual finite ellipsoids

Compact comparison is applied on the intersection of the actual finite closed ellipsoid
cylinder with the collar. Every artificial lateral face has the supplied zero datum.
The estimate does not require a full-domain solution or Hörmander smoothing.
-/

/-- The actual finite Dirichlet solution obeys the collar estimate uniformly in the
transported truncation radius. The lower comparison time is strictly inside its slab. -/
theorem abs_le_collar_straightened_dirichlet
    {n} {lam Lam} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a α τ r R d L C ε} (haα : a < α) (hατ : α < τ)
    (hr : 0 < r) (hR : 0 < R) (hd : 0 < d) (hdr : d < r)
    {g} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : 0 ≤ L)
    (hgL : ∀ s t, PDE.vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      2 * d ≤ r - PDE.vecEuclideanNorm (q.1 - g τ))
    u
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R)),
      (r - d) ^ 2 ≤ centreSq 0 g p →
      |straightenedPullback g u p| ≤ collarSupersolution 0 r d L lam C g p := by
  let D := openEllipsoid (straightenedEllipsoidMatrix n r R)
  let K := (straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ D) ∩
    {p | (r - d) ^ 2 ≤ centreSq 0 g p}
  let A := {p : KineticPoint n | p.time ∈ Ico α τ ∧ (straightenedPoint g p).2 ∈ D} ∩
    {p | (r - d) ^ 2 < centreSq 0 g p}
  let v := straightenedPullback g u
  let G := collarSupersolution 0 r d L lam C g
  have hDo := isOpen_straightenedEllipsoid n hr hR
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hcoef :=
    div_nonneg hC (barrierW_pos hκ hd).le
  have hKc : IsCompact K :=
    ((straightenedPointHomeomorph g hg.continuous).isCompact_preimage.mpr
      (isCompact_Icc.prod (isBounded_straightenedEllipsoid n hr hR).isCompact_closure)).inter_right
      (isClosed_le continuous_const (continuous_centreSq 0 hg.continuous))
  have hsub (p : KineticPoint n) (hp : p ∈ K) :
      straightenedPoint g p ∈ scalarParabolicClosedCylinder a τ D :=
    ⟨⟨haα.le.trans hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩
  have hv :=
    hu.1.comp (continuous_straightenedPoint hg.continuous).continuousOn hsub
  have hbound (p : KineticPoint n) (hp : p ∈ K) : |v p| ≤ C :=
    abs_le_straightened_dirichlet hlam hB hBs hbs (haα.trans hατ) hr hR hg hε
      F u hu hC hFC _ (hsub p hp)
  have hGn (p : KineticPoint n) (hp : p ∈ K) : 0 ≤ G p := by
    refine mul_nonneg hcoef (collarBarrier_nonneg hκ hr.le ?_)
    have step : PDE.vecNormSq (spatialY ((straightenedPoint g p).2)) ≤ r ^ 2 := by
      let x := (straightenedPoint g p).2
      have hc : IsClosed {x : PDE.Vec (n + n) | PDE.vecNormSq (spatialY x) ≤ r ^ 2} :=
        isClosed_le (PDE.continuous_vecNormSq.comp (contDiff_spatialY (m := 0)).continuous)
          continuous_const
      apply closure_minimal (s := openEllipsoid (straightenedEllipsoidMatrix n r R)) ?_ hc hp.1.2
      intro y hy
      have hsum := (straightenedEllipsoid_characterization n r R hr hR).2 y |>.mp hy
      have hZ := div_nonneg (PDE.vecNormSq_nonneg (spatialZ y)) (sq_nonneg R)
      exact ((div_lt_one (sq_pos_of_pos hr)).mp (by linarith)).le
    simpa [centreSq, straightenedPoint] using
      (step)
  have hreg (p : KineticPoint n) (hp : p ∈ A) :=
    straightenedPullback_dirichlet_sliceRegular hDo hg hu p
      ⟨⟨haα.trans_le hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩
  have hSpos (p : KineticPoint n) (hp : p ∈ A) :
      0 < PDE.vecNormSq (p.position - (g p.time + 0)) :=
    lt_of_le_of_lt (sq_nonneg _) hp.2
  have hGreg (p : KineticPoint n) (hp : p ∈ A) : IsSliceRegularAt G p :=
    (isSliceRegularAt_collarBarrier (collarKappa L lam) r
      (((hg.differentiable (by simp)) p.time).add_const 0) (hSpos p hp)).const_mul _
  have hGop (p : KineticPoint n) (hp : p ∈ A) := by
    have hgd := (hg.differentiable (by simp)) p.time
    have hm := hgd.hasDerivAt.add_const (0 : PDE.Vec n)
    have hmL := vecEuclideanNorm_le_of_hasDerivAt_lipschitz hL hgd.hasDerivAt hgL
    have hn := viscousTransportedOperator_collarBarrier_nonpos (b := b) ε hκ hlam.le
      (div_mul_cancel₀ _ hlam.ne') r hm hmL (hSpos p hp) (hB _ _ _).1
    change viscousTransportedOperator B b ε
      (fun q => C / barrierW (collarKappa L lam) d *
        collarBarrier (collarKappa L lam) r (fun t => g t + 0) q) p ≤ 0
    rw [viscousTransportedOperator_const_mul _
      (isSliceRegularAt_collarBarrier (collarKappa L lam) r hm.differentiableAt (hSpos p hp))]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hn
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ p ∈ K, s * v p ≤ G p := by
    have hmax := le_zero_of_viscous_nonneg_compact (B := B) (b := b) (ε := ε)
      (K := K) (D := A) (w := fun p => s * v p - G p) (T := τ) hε hKc
      (fun p hp => hp.1.1.2)
      ((hv.const_smul s).sub
        (continuous_collarSupersolution 0 r d L lam C hg.continuous).continuousOn) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := hmax p hp
      linarith
    · intro p hp
      have hf :
        ∀ᶠ q in 𝓝 p, p.time ≤ q.time →
        q ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ (openEllipsoid (straightenedEllipsoidMatrix n r R)) := by
        have he :=
          (hDo.preimage ((continuous_straightenedPoint hg.continuous).snd)).mem_nhds hp.1.2
        filter_upwards [he, ((isOpen_lt continuous_time continuous_const).mem_nhds hp.1.1.2)] with q hq hqt hpq
        exact ⟨⟨hp.1.1.1.trans hpq, hqt.le⟩, subset_closure hq⟩
      filter_upwards [hf,
        ((isOpen_lt continuous_const (continuous_centreSq 0 hg.continuous)).mem_nhds hp.2)] with q hq hqS hqt
      exact ⟨hq hqt, hqS.le⟩
    · intro p hp
      exact ((hreg p hp).1.const_mul s).sub (hGreg p hp)
    · intro p _
      exact posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _
    · intro p hp
      rw [viscousTransportedOperator_sub ((hreg p hp).1.const_mul s) (hGreg p hp),
        viscousTransportedOperator_const_mul s (hreg p hp).1, (hreg p hp).2, mul_zero]
      exact sub_nonneg.mpr (hGop p hp)
    · intro p hp hn
      by_cases ht : p.time = τ
      · have hz := hu.2.2.2.1 (straightenedPoint g p).2 hp.1.2
        have he : v p = F (p.position, p.velocity) := by
          simpa [v, straightenedPullback, straightenedPoint, ht] using hz
        have hF0 := terminalDatum_eq_zero_of_collar hd hdr
          (by simpa using hsupp) ht hp.2
        simp [*]
      by_cases hx : (straightenedPoint g p).2 ∈ D
      · have hS : centreSq 0 g p = (r - d) ^ 2 :=
          le_antisymm (not_lt.mp (fun h => hn
            ⟨⟨⟨hp.1.1.1, lt_of_le_of_ne hp.1.1.2 ht⟩, hx⟩, h⟩)) hp.2
        have he : G p = C := collarSupersolution_inner hdr hκ hd hS
        have hb := hbound p hp
        rw [he]
        rcases hs with rfl | rfl <;> linarith [le_abs_self (v p), neg_le_abs (v p)]
      · have hfr : (straightenedPoint g p).2 ∈ frontier D := by
          rw [hDo.frontier_eq]
          exact ⟨hp.1.2, hx⟩
        have hz := hu.2.2.2.2 (straightenedPoint g p)
          ⟨⟨haα.le.trans hp.1.1.1, hp.1.1.2⟩, hfr⟩
        change v p = 0 at hz
        simp [*]
  intro p hp hS
  have h1 := side 1 (Or.inl rfl) p ⟨hp, hS⟩
  have h2 := side (-1) (Or.inr rfl) p ⟨hp, hS⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-!
# The two-part collar bound on the entire actual finite ellipsoid

The bound combines the finite-cylinder constant estimate and the proved collar estimate.
No whole-domain solution is consumed. Constants are independent of the transported radius.
-/

/-- The actual finite Dirichlet solution obeys the full minimum-form collar bound on
its entire inset closed cylinder, uniformly in the transported truncation radius. -/
theorem abs_le_min_collar_straightened_dirichlet
    {n} {lam Lam} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    {a α τ r R d L C ε} (haα : a < α) (hατ : α < τ)
    (hr : 0 < r) (hR : 0 < R) (hd : 0 < d) (hdr : d < r)
    {g} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hL : 0 ≤ L)
    (hgL : ∀ s t, PDE.vecEuclideanNorm (g s - g t) ≤ L * |s - t|)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      2 * d ≤ r - PDE.vecEuclideanNorm (q.1 - g τ))
    u
    (hu : IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R))
      (straightenedCoefficient B g ε) (straightenedDrift b g)
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g τ + spatialY x, spatialZ x)) (fun _ => 0) u) :
    ∀ p ∈ straightenedPoint g ⁻¹' scalarParabolicClosedCylinder α τ
      (openEllipsoid (straightenedEllipsoidMatrix n r R)),
      |straightenedPullback g u p| ≤ C * min 1
        (barrierW (collarKappa L lam) (r - PDE.vecEuclideanNorm (p.position - g p.time)) /
          barrierW (collarKappa L lam) d) := by
  intro p hp
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hW := barrierW_pos hκ hd
  have hbound := abs_le_straightened_dirichlet hlam hB hBs hbs (haα.trans hατ) hr hR
    hg hε F u hu hC hFC (straightenedPoint g p)
    ⟨⟨haα.le.trans hp.1.1, hp.1.2⟩, hp.2⟩
  by_cases hratio : 1 ≤
      barrierW (collarKappa L lam) (r - PDE.vecEuclideanNorm (p.position - g p.time)) /
        barrierW (collarKappa L lam) d
  · rw [min_eq_left hratio, mul_one]
    exact hbound
  · have hd' := le_of_barrierW_le hκ ((div_le_one hW).mp (le_of_lt (not_le.mp hratio)))
    have hn : r - d ≤ PDE.vecEuclideanNorm (p.position - g p.time) := by linarith
    have he := abs_le_collar_straightened_dirichlet hlam hB hBs hbs haα hατ hr hR hd hdr
      hg hL hgL hε hC F hFC hsupp u hu p hp (by
        simpa [PDE.vecEuclideanNorm_sq, centreSq, add_zero] using
          pow_le_pow_left₀ (by linarith : 0 ≤ r - d) hn 2)
    rw [min_eq_right (le_of_lt (not_le.mp hratio))]
    simpa [collarSupersolution, collarBarrier, collarProfile, barrierW, add_zero,
      PDE.vecEuclideanNorm, mul_div_assoc, div_mul_eq_mul_div] using he

/-!
# Common inner-cylinder geometry for the source Cauchy comparison

All ellipsoid containment conditions here are explicit numerical radius inequalities.
The diffused boundary distance estimate uses only closeness of the two centre curves.
-/

section
variable {n : ℕ} {Γ g : ℝ → PDE.Vec n}

/-- A common bounded inner cylinder lies strictly inside a finite ellipsoid whenever
the explicit block-radius inequality holds. -/
theorem mem_straightenedEllipsoid_of_common_innerCylinder {α τ ρ η S r R}
    (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (hclose : ∀ s ∈ Icc α τ, PDE.vecEuclideanNorm (g s - Γ s) ≤ η)
    (hsize : (ρ + η) ^ 2 / r ^ 2 + S ^ 2 / R ^ 2 < 1)
    {p}
    (hp : p ∈ movingClosedSlab (PDE.euclideanBall 0 ρ) Γ α τ ∩
      {q | radialSq q ≤ S ^ 2}) :
    (straightenedPoint g p).2 ∈ openEllipsoid (straightenedEllipsoidMatrix n r R) := by
  have hng := vecEuclideanNorm_sub_add_le (c := (0 : PDE.Vec n)) (hclose p.time ⟨hp.1.1, hp.1.2.1⟩) p.position
  simp only [add_zero] at hng
  have hZ : PDE.vecNormSq p.velocity ≤ S ^ 2 := by
    have hb : PDE.vecNormSq p.position + PDE.vecNormSq p.velocity ≤ S ^ 2 := hp.2
    linarith [PDE.vecNormSq_nonneg p.position]
  rw [(straightenedEllipsoid_characterization n r R hr hR).2]
  simp [straightenedPoint]
  refine lt_of_le_of_lt
    (add_le_add (div_le_div_of_nonneg_right ?_ (sq_nonneg r))
      (div_le_div_of_nonneg_right hZ (sq_nonneg R))) hsize
  have he := pow_le_pow_left₀ (PDE.vecEuclideanNorm_nonneg _) (hng.trans (add_le_add (by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hρ.le, by simpa only [add_zero] using vecNormSq_le_of_mem_closure_movingDomain hp.1.2.2⟩) (le_refl η))) 2
  rwa [PDE.vecEuclideanNorm_sq] at he

/-- On the common diffused lateral face, the distance to any approximating ball boundary
is at most the common collar error, independently of the transported radius. -/
theorem distance_to_approximating_boundary_le_of_common_frontier {ρ r r0 η} (hρ : 0 < ρ) (hr : r ≤ r0)
    {p : KineticPoint n} (hc : PDE.vecEuclideanNorm (g p.time - Γ p.time) ≤ η)
    (hp : p.position ∈ frontier (movingDomain (PDE.euclideanBall 0 ρ) Γ p.time)) :
    r - PDE.vecEuclideanNorm (p.position - g p.time) ≤ r0 - ρ + η := by
  have hs := vecNormSq_eq_of_mem_frontier_movingDomain hp
  have hn : PDE.vecEuclideanNorm (p.position - Γ p.time) = ρ := by
    unfold PDE.vecEuclideanNorm
    simp only [add_zero] at hs
    rw [hs, Real.sqrt_sq hρ.le]
  have hc' : PDE.vecEuclideanNorm (Γ p.time - g p.time) ≤ η := by
    rwa [PDE.vecEuclideanNorm_sub_comm]
  have hb := vecEuclideanNorm_sub_add_le (c := (0 : PDE.Vec n)) hc' p.position
  simp only [add_zero, hn] at hb
  linarith

end

/-!
# Eventual containment of fixed inner cylinders

Every bounded inner cylinder eventually lies strictly inside every finite
approximating ellipsoid. The radius and curve errors are the actual sequence data.
-/

section
variable {n : ℕ}

/-- A bounded strict inner cylinder, using the manuscript Euclidean radius and cutoff. -/
def boundedInnerOpenCylinder (ρ : ℝ) (Γ : ℝ → PDE.Vec n)
    (α τ S : ℝ) : Set (KineticPoint n) :=
  {p | α < p.time ∧ p.time < τ ∧
    p.position ∈ movingDomain (PDE.euclideanBall 0 ρ) Γ p.time ∧ radialSq p < S ^ 2}

/-- Strict bounded inner cylinders are open for continuous centre curves. -/
theorem isOpen_boundedInnerOpenCylinder ρ {Γ : ℝ → PDE.Vec n}
    (hΓ : Continuous Γ) α τ S : IsOpen (boundedInnerOpenCylinder ρ Γ α τ S) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      ((isOpen_setOf_mem_movingDomain (PDE.isOpen_euclideanBall 0 ρ) hΓ).inter
        (isOpen_lt continuous_radialSq continuous_const)))

/-- A strict inner cylinder lies in the corresponding compact closed cylinder. -/
theorem boundedInnerOpenCylinder_subset_closed ρ
    (Γ : ℝ → PDE.Vec n) α τ S :
    boundedInnerOpenCylinder ρ Γ α τ S ⊆
      movingClosedSlab (PDE.euclideanBall 0 ρ) Γ α τ ∩ {p | radialSq p ≤ S ^ 2} :=
  fun _ hp => ⟨⟨hp.1.le, hp.2.1.le, subset_closure hp.2.2.1⟩, hp.2.2.2.le⟩

/-- A fixed bounded inner cylinder is eventually contained in the actual finite
ellipsoids, with positive radii. -/
theorem eventually_innerCylinder_mem_straightenedEllipsoid {α τ r0 δ S} (hδ : 0 < δ) (hδr : δ < r0)
    {Γ} β R
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    (g : ℕ → ℝ → PDE.Vec n)
    (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2) :
    ∀ᶠ k : ℕ in atTop, 0 < r0 - β k ∧ 0 < R k ∧
      ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 (r0 - δ)) Γ α τ ∩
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

end

/-!
# The source Cauchy estimate for two actual finite ellipsoid solutions

Both finite solutions have the same original terminal datum and zero lateral data.
The comparison uses the proved finite collar estimates on the common diffused face
and the growth barrier on the common artificial radial face. No Cauchy estimate is
assumed as a premise.
-/

/-- Actual finite ellipsoid solutions satisfy the common inner-cylinder Cauchy bound.
All containment premises are explicit radius inequalities; all analytic bounds are proved. -/
theorem abs_sub_le_common_innerCylinder_straightened_dirichlet
    {n} {lam Lam Lb} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ ρ r0 η S d L C ε} (haα : a < α) (hατ : α < τ)
    (hρ : 0 < ρ) (hρr0 : ρ ≤ r0) (hη : 0 ≤ η)
    (hd : 0 < d) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ} (hΓ : Continuous Γ)
    (g : Fin 2 → ℝ → PDE.Vec n) (r R : Fin 2 → ℝ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hgL : ∀ i s t, PDE.vecEuclideanNorm (g i s - g i t) ≤ L * |s - t|)
    (hr : ∀ i, 0 < r i) (hR : ∀ i, 0 < R i) (hrr0 : ∀ i, r i ≤ r0)
    (hdr : ∀ i, d < r i)
    (hclose : ∀ i s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g i s - Γ s) ≤ η)
    (hsize : ∀ i, (ρ + η) ^ 2 / (r i) ^ 2 + S ^ 2 / (R i) ^ 2 < 1)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ i q, q ∈ tsupport F →
      2 * d ≤ r i - PDE.vecEuclideanNorm (q.1 - g i τ))
    (u : Fin 2 → TimeVelocity (n + n) → ℝ)
    (hu : ∀ i, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r i) (R i)))
      (straightenedCoefficient B (g i) ε) (straightenedDrift b (g i))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g i τ + spatialY x, spatialZ x)) (fun _ => 0) (u i)) :
    ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 ρ) Γ α τ ∩ {q | radialSq q ≤ S ^ 2},
      |straightenedPullback (g 0) (u 0) p - straightenedPullback (g 1) (u 1) p| ≤
        2 * C * (growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) τ p /
          (1 + S ^ 2) + barrierW (collarKappa L lam) (r0 - ρ + η) /
            barrierW (collarKappa L lam) d) := by
  let K := movingClosedSlab (PDE.euclideanBall 0 ρ) Γ α τ ∩ {q | radialSq q ≤ S ^ 2}
  let A := movingActiveSlab (PDE.euclideanBall 0 ρ) Γ α τ ∩ {q | radialSq q < S ^ 2}
  let v (i : Fin 2) := straightenedPullback (g i) (u i)
  let cg := growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg τ
  let Q := barrierW (collarKappa L lam) (r0 - ρ + η) / barrierW (collarKappa L lam) d
  let E := 2 * C * Q
  let k := 2 * C / (1 + S ^ 2)
  have hκ : 0 < collarKappa L lam := div_pos (by linarith) hlam
  have hW := barrierW_pos hκ hd
  have hE : 0 ≤ E := mul_nonneg (by positivity) (div_nonneg (by
    unfold barrierW
    have he : Real.exp (-collarKappa L lam * (r0 - ρ + η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact div_nonneg (by linarith) hκ.le) hW.le)
  have hk : 0 ≤ k := div_nonneg (by positivity) (by positivity)
  have hcg : 0 ≤ cg := by
    dsimp only [cg, growthConstant]
    have := PDE.vecEuclideanNorm_nonneg (b 0)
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
  have hvc (i : Fin 2) :=
    (hu i).1.comp (continuous_straightenedPoint (hg i).continuous).continuousOn (hclosed i)
  have hreg (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) :=
    straightenedPullback_dirichlet_sliceRegular
      (isOpen_straightenedEllipsoid n (hr i) (hR i)) (hg i) (hu i) p
      ⟨⟨haα.trans_le hp.1.1, hp.1.2.1⟩, hmem i p (hactive hp)⟩
  have hbound (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) : |v i p| ≤ C :=
    abs_le_straightened_dirichlet hlam hB hBs hbs (haα.trans hατ) (hr i) (hR i)
      (hg i) hε F (u i) (hu i) hC hFC _ (hclosed i p hp)
  have hcollar (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K)
      (hfr : p.position ∈ frontier (movingDomain (PDE.euclideanBall 0 ρ) Γ p.time)) :
      |v i p| ≤ C * Q := by
    have he := abs_le_min_collar_straightened_dirichlet hlam hB hBs hbs haα hατ
      (hr i) (hR i) hd (hdr i) (hg i) hL (hgL i) hε hC F hFC (hsupp i) (u i) (hu i) p
      ⟨⟨hp.1.1, hp.1.2.1⟩, subset_closure (hmem i p hp)⟩
    refine he.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ hW.le)) hC)
    rcases (distance_to_approximating_boundary_le_of_common_frontier hρ (hrr0 i)
      (hclose i p.time ⟨hp.1.1, hp.1.2.1⟩) hfr).lt_or_eq with h | h
    · exact (barrierW_strictMono hκ h).le
    · rw [h]
  have hφ (p : KineticPoint n) := growthBarrier_pos cg τ p
  have hφreg (p : KineticPoint n) := isSliceRegularAt_growthBarrier cg τ p
  have hφop (p : KineticPoint n) :=
    viscousTransportedOperator_growthBarrier_le hε1 (fun s y z => (hB s y z).2) hb τ p
  have hterm (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) (hτ : p.time = τ) :
      v i p = F (p.position, p.velocity) := by
    simpa only [v, straightenedPullback, straightenedPoint, hτ,
      spatialY_spatialPack, spatialZ_spatialPack, add_sub_cancel] using
        ((hu i).2.2.2.1 (straightenedPoint (g i) p).2 (hclosed i p hp).2)
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ p ∈ K, s * (v 0 p - v 1 p) ≤ E + k * Φ p := by
    have hmax := bounded_comparison (b := b) (PDE.isOpen_euclideanBall 0 ρ) hΓ hlam hB hε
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
        dsimp only [k]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hdom (by positivity)
      rcases hs with rfl | rfl <;> linarith
  intro p hp
  have h0 := side 1 (Or.inl rfl) p hp
  have h1 := side (-1) (Or.inr rfl) p hp
  have he : E + k * Φ p = 2 * C * (Φ p / (1 + S ^ 2) + Q) := by
    dsimp only [E, k]
    ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HypoellipticAleksandrov.KineticAleksandrov
