module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriers
public import HypoellipticAleksandrov.KineticAleksandrov.Lieberman.Assembly

/-! # Locality of the viscous kinetic operator

Equality near a point preserves every literal slice derivative in the operator.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter
open scoped Topology

section
variable {n : ℕ} {u v : PDE.Vec n → ℝ} {x : PDE.Vec n} (h : u =ᶠ[𝓝 x] v)
include h

/-- Equal scalar germs have equal classical gradient germs. -/
theorem pastGluing_gradient_germ : PDE.classicalGradient u =ᶠ[𝓝 x] PDE.classicalGradient v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  funext i
  exact congrArg (· (PDE.basisVec i)) hy

/-- A scalar germ determines its gradient and differentiated-gradient values. -/
theorem pastGluing_gradient_hessian_eq :
    PDE.classicalGradient u x = PDE.classicalGradient v x ∧
      fderiv ℝ (PDE.classicalGradient u) x = fderiv ℝ (PDE.classicalGradient v) x :=
  ⟨(pastGluing_gradient_germ h).eq_of_nhds, (pastGluing_gradient_germ h).fderiv_eq⟩

end

/-- Equal kinetic germs have equal viscous operator values, without regularity assumptions. -/
theorem viscousTransportedOperator_congr_germ {n}
    (B : FullKineticCoefficient n) b ε
    {u v} {p} (h : u =ᶠ[𝓝 p] v) :
    viscousTransportedOperator B b ε u p = viscousTransportedOperator B b ε v p := by
  have ht : (fun s => u ⟨s, p.position, p.velocity⟩) =ᶠ[𝓝 p.time]
      (fun s => v ⟨s, p.position, p.velocity⟩) :=
    h.comp_tendsto ((KineticPoint.continuous_mk continuous_id continuous_const
      continuous_const).tendsto p.time)
  have hz : (fun z => u ⟨p.time, p.position, z⟩) =ᶠ[𝓝 p.velocity]
      (fun z => v ⟨p.time, p.position, z⟩) :=
    h.comp_tendsto ((KineticPoint.continuous_mk continuous_const continuous_const
      continuous_id).tendsto p.velocity)
  have ez := pastGluing_gradient_hessian_eq hz
  have hd : diffusedHessian u p = diffusedHessian v p := by
    ext i j
    exact congrArg (· (PDE.basisVec i) j)
      (pastGluing_gradient_hessian_eq
        (h.comp_tendsto ((KineticPoint.continuous_mk continuous_const continuous_id
          continuous_const).tendsto p.position))).2
  simp only [viscousTransportedOperator, transportedForwardOperator, kineticTimeDerivative,
    kineticVelocityGradient, kineticVelocityHessian, ht.deriv_eq, hd, ez.1, ez.2]

open Set
open scoped MatrixOrder

/-! # Finite-past classical solutions and their uniqueness

The lower time is an artificial cutoff, with no prescribed datum there. Smoothness
and the equation hold strictly above it. Comparison is applied on later closed slabs.
-/

section
variable {n : ℕ}

/-- Interior raw coordinates of a finite past moving slab. -/
def evolutionFiniteInteriorRaw (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (a τ : ℝ) : Set (ℝ × (PDE.Vec n × PDE.Vec n)) :=
  {q | a < q.1 ∧ q ∈ evolutionPastInteriorRaw Ω γ τ}

/-- A bounded classical viscous solution on a finite slab, without lower-time data. -/
def IsClassicalViscousFiniteSolution (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n) (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (ε a τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (u : KineticPoint n → ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ movingClosedSlab Ω γ a τ, |u p| ≤ C) ∧
    ContinuousOn u (movingClosedSlab Ω γ a τ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => u ⟨q.1, q.2.1, q.2.2⟩)
      (evolutionFiniteInteriorRaw Ω γ a τ) ∧
    (∀ p ∈ movingActiveSlab Ω γ a τ, a < p.time →
      viscousTransportedOperator B b ε u p = 0) ∧
    (∀ p ∈ evolutionTerminalClosure Ω γ τ, u p = F (p.position, p.velocity)) ∧
    (∀ p ∈ movingClosedSlab Ω γ a τ,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p = 0)

section
variable {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
include hΩ hγ

/-- The strict finite-slab interior is open. -/
theorem isOpen_evolutionFiniteInteriorRaw a τ :
    IsOpen (evolutionFiniteInteriorRaw Ω γ a τ) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_evolutionPastInteriorRaw hΩ hγ τ)

/-- Finite-slab smoothness supplies slice regularity strictly above the lower time. -/
theorem IsClassicalViscousFiniteSolution.isSliceRegularAt
    {B} {b} {ε a τ}
    {F} {u}
    (hu : IsClassicalViscousFiniteSolution Ω γ B b ε a τ F u)
    {p : KineticPoint n} (hp : p ∈ movingActiveSlab Ω γ a τ) (ha : a < p.time) :
    IsSliceRegularAt u p := by
  apply IsSliceRegularAt.of_contDiffAt
  exact (hu.2.2.1.contDiffAt
    ((isOpen_evolutionFiniteInteriorRaw hΩ hγ a τ).mem_nhds ⟨ha, hp.2⟩)).of_le
      (WithTop.coe_le_coe.mpr le_top)

section
variable {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
  (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : PDE.Vec n → PDE.Vec n}
  (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a₁ a₂ τ : ℝ}
include hlam hB hb hε0 hε1

/-- Ordered data give comparison on the common finite past, above both lower endpoints. -/
theorem finite_classical_comparison
    {F₁ F₂} {u₁ u₂}
    (h₁ : IsClassicalViscousFiniteSolution Ω γ B b ε a₁ τ F₁ u₁)
    (h₂ : IsClassicalViscousFiniteSolution Ω γ B b ε a₂ τ F₂ u₂)
    (hF : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F₁ (y, z) ≤ F₂ (y, z)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ,
      a₁ < p.time → a₂ < p.time → u₁ p ≤ u₂ p := by
  intro p₀ hp₀ ha₁ ha₂
  have hs₁ : movingClosedSlab Ω γ p₀.time τ ⊆ movingClosedSlab Ω γ a₁ τ :=
    fun p hp => ⟨ha₁.le.trans hp.1, hp.2⟩
  have hs₂ : movingClosedSlab Ω γ p₀.time τ ⊆ movingClosedSlab Ω γ a₂ τ :=
    fun p hp => ⟨ha₂.le.trans hp.1, hp.2⟩
  have hr₁ : ∀ p ∈ movingActiveSlab Ω γ p₀.time τ, IsSliceRegularAt u₁ p :=
    fun p hp => h₁.isSliceRegularAt hΩ hγ ⟨ha₁.le.trans hp.1, hp.2⟩ (ha₁.trans_le hp.1)
  have hr₂ : ∀ p ∈ movingActiveSlab Ω γ p₀.time τ, IsSliceRegularAt u₂ p :=
    fun p hp => h₂.isSliceRegularAt hΩ hγ ⟨ha₂.le.trans hp.1, hp.2⟩ (ha₂.trans_le hp.1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁.1
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂.1
  have hres := growth_comparison (a := p₀.time) (T := τ) (u := fun q => u₁ q - u₂ q)
    hΩ hγ hlam hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀⟩
  · exact sub_nonpos.mp hres
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    linarith only [(abs_le.mp (hC₁ p (hs₁ hp))).2, (abs_le.mp (hC₂ p (hs₂ hp))).1]
  · exact (h₁.2.1.mono hs₁).sub (h₂.2.1.mono hs₂)
  · exact fun p hp => (hr₁ p hp).sub (hr₂ p hp)
  · intro p hp
    rw [viscousTransportedOperator_sub (hr₁ p hp) (hr₂ p hp),
      h₁.2.2.2.1 p ⟨ha₁.le.trans hp.1, hp.2⟩ (ha₁.trans_le hp.1),
      h₂.2.2.2.1 p ⟨ha₂.le.trans hp.1, hp.2⟩ (ha₂.trans_le hp.1)]
    simp
  · intro p hp hpT
    have ht : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    rw [h₁.2.2.2.2.1 p ht, h₂.2.2.2.2.1 p ht]
    exact sub_nonpos.mpr (hF _ _ ht.2)
  · intro p hp hfr
    rw [h₁.2.2.2.2.2 p (hs₁ hp) hfr, h₂.2.2.2.2.2 p (hs₂ hp) hfr]
    simp

/-- Finite-past uniqueness makes different lower-time constructions compatible. -/
theorem finite_classical_unique
    {F} {u₁ u₂}
    (h₁ : IsClassicalViscousFiniteSolution Ω γ B b ε a₁ τ F u₁)
    (h₂ : IsClassicalViscousFiniteSolution Ω γ B b ε a₂ τ F u₂) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ,
      a₁ < p.time → a₂ < p.time → u₁ p = u₂ p :=
        fun p hp ha₁ ha₂ => le_antisymm
          (finite_classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₁ h₂
            (fun _ _ _ => le_rfl) p hp ha₁ ha₂)
          (finite_classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₂ h₁
            (fun _ _ _ => le_rfl) p hp ha₂ ha₁)

end

end

end

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Gluing finite-past viscous terminal solutions

Uniqueness identifies the solutions on every overlap. The same uniformly bounded
family then gives one classical solution on the entire past moving cylinder.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter
open scoped Topology MatrixOrder

/-- Evaluate a finite-slab family using a lower time strictly below the query and terminal. -/
def pastGluedFunction {n : ℕ} (τ : ℝ) (u : ℝ → KineticPoint n → ℝ)
    (p : KineticPoint n) : ℝ := u (min (p.time - 1) (τ - 1)) p

section Family
variable {n : ℕ} {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω)
variable {γ : ℝ → PDE.Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
variable {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
variable {Lb : ℝ} {b : PDE.Vec n → PDE.Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
variable {F : BoundedBorel (EvolutionAmbientState n)} (u : ℝ → KineticPoint n → ℝ)
variable (hu : ∀ a, a < τ → IsClassicalViscousFiniteSolution Ω γ B b ε a τ F (u a))
include hΩ hγ hlam hB hb hε0 hε1 hu

/-- The glued value equals every finite-slab solution wherever that slab is active in time. -/
theorem pastGluedFunction_eq {a} (haτ : a < τ) {p}
    (hp : p ∈ evolutionPastClosedCylinder Ω γ τ) (ha : a < p.time) :
    pastGluedFunction τ u p = u a p := finite_classical_unique hΩ hγ hlam hB hb hε0 hε1
    (hu _ (lt_of_le_of_lt (min_le_right _ _) (sub_lt_self _ zero_lt_one))) (hu a haτ) p hp (lt_of_le_of_lt (min_le_left _ _) (sub_lt_self _ zero_lt_one)) ha

/-- Gluing preserves the uniform global bound, continuity, smoothness, equation and traces. -/
theorem pastGluedFunction_isClassical {C} (hC : 0 ≤ C)
    (hbound : ∀ a, a < τ → ∀ p ∈ movingClosedSlab Ω γ a τ, |u a p| ≤ C) :
    IsClassicalViscousTerminalSolution Ω γ B b ε τ F (pastGluedFunction τ u) ∧
      (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |pastGluedFunction τ u p| ≤ C) := by
  have hboundG : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ,
      |pastGluedFunction τ u p| ≤ C := by
    intro p hp
    exact hbound _ (lt_of_le_of_lt (min_le_right _ _) (sub_lt_self _ zero_lt_one)) p ⟨(min_le_left _ _).trans (sub_le_self _ zero_le_one), hp⟩
  refine ⟨⟨⟨C, hC, hboundG⟩, ?_, ?_, ?_, ?_, ?_⟩, hboundG⟩
  · intro p hp
    let a := p.time - 1
    have ha : a < p.time := sub_lt_self _ zero_lt_one
    have haτ := ha.trans_le hp.1
    have hs : movingClosedSlab Ω γ a τ ∈ 𝓝[evolutionPastClosedCylinder Ω γ τ] p := by
      have ht : ∀ᶠ q : KineticPoint n in 𝓝 p, a < q.time :=
        (isOpen_lt continuous_const continuous_time).mem_nhds ha
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqp
      exact ⟨hq.le, hqp⟩
    apply (((hu a haτ).2.1 p ⟨ha.le, hp⟩).mono_of_mem_nhdsWithin hs).congr_of_eventuallyEq ?_ ?_
    · have ht : ∀ᶠ q : KineticPoint n in 𝓝 p, a < q.time :=
        (isOpen_lt continuous_const continuous_time).mem_nhds ha
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqp
      exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ hqp hq
    · exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ hp ha
  · intro q hq
    let a := q.1 - 1
    have ha : a < q.1 := sub_lt_self _ zero_lt_one
    have haτ := ha.trans hq.1
    have hn := (isOpen_evolutionFiniteInteriorRaw hΩ hγ a τ).mem_nhds ⟨ha, hq⟩
    apply ContDiffAt.contDiffWithinAt (((hu a haτ).2.2.1.contDiffAt hn).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with r hr
    exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ
      ⟨hr.2.1.le, subset_closure hr.2.2⟩ hr.1
  · intro p hp
    let a := p.time - 1
    have ha : a < p.time := sub_lt_self _ zero_lt_one
    have haτ := ha.trans hp.1
    have he := by
      filter_upwards [((isOpen_lt continuous_const continuous_time).inter
        (isOpen_lt continuous_time continuous_const)).mem_nhds ⟨ha, hp.1⟩,
          ((isOpen_setOf_mem_movingDomain hΩ hγ).mem_nhds hp.2)] with q hqt hqd
      exact pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ
        ⟨hqt.2.le, subset_closure hqd⟩ hqt.1
    rw [viscousTransportedOperator_congr_germ B b ε he]
    exact (hu a haτ).2.2.2.1 p ⟨ha.le, hp⟩ ha
  · intro p hp
    have ha : p.time - 1 < p.time := sub_lt_self _ zero_lt_one
    have haτ : p.time - 1 < τ := hp.1 ▸ ha
    rw [pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ
      ⟨hp.1.le, hp.1 ▸ hp.2⟩ ha]
    exact (hu _ haτ).2.2.2.2.1 p hp
  · intro p hp
    have ha : p.time - 1 < p.time := sub_lt_self _ zero_lt_one
    have haτ := ha.trans_le hp.1
    have hpc : p ∈ evolutionPastClosedCylinder Ω γ τ :=
      ⟨hp.1, frontier_subset_closure hp.2⟩
    rw [pastGluedFunction_eq hΩ hγ hlam hB hb hε0 hε1 u hu haτ hpc ha]
    exact (hu _ haτ).2.2.2.2.2 p ⟨ha.le, hpc⟩ hp.2

end Family

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter
open scoped Topology MatrixOrder

/-! # Exact uniform bound and terminal/lateral traces of the exhaustion candidate -/

/-- The continuous zero extension has the original uniform bound and terminal
values, and vanishes on the actual moving lateral boundary. -/
theorem innerBallDirichletLimit_bound_terminal_lateral
    {n} {lam Lam Lb} {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    {a α τ r0 d L C ε} (haα : a < α) (hατ : α < τ)
    (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ} (hΓ : Continuous Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
    β R (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    g (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    u
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    (∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ,
      |innerBallDirichletLimit r0 Γ g u p| ≤ C) ∧
    (∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ, p.time = τ →
      innerBallDirichletLimit r0 Γ g u p = F (p.position, p.velocity)) ∧
    (∀ p,
      p.position ∈ frontier (movingDomain (PDE.euclideanBall 0 r0) Γ p.time) →
      innerBallDirichletLimit r0 Γ g u p = 0) := by
  have hr0 : 0 < r0 := by linarith
  have hpoint p
      (hp : p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ)
      (hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time) :
      |innerBallDirichletLimit r0 Γ g u p| ≤ C := by
    obtain ⟨δ, S, hδ, hδr, hpK, -⟩ :=
      exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
    rw [innerBallDirichletLimit_eq_limit r0 Γ g u hi]
    exact (continuousOn_bounded_innerBall_dirichlet_limit (S0 := S)
      hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
      F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu).2 p hpK
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    by_cases hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time
    · exact hpoint p hp hi
    · simpa [innerBallDirichletLimit, ite_eq_right hi, abs_zero] using hC
  · intro p hp ht
    by_cases hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time
    · obtain ⟨δ, S, hδ, hδr, hpK, -⟩ :=
        exists_innerClosedCylinder_mem_nhdsWithin hΓ hr0 hp hi
      have hU := tendstoUniformlyOn_innerBall_dirichlet (S0 := S)
        hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε hε1 hC hΓ
        F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu
      have he : ∀ᶠ k : ℕ in atTop,
          straightenedPullback (g k) (u k) p = F (p.position, p.velocity) := by
        filter_upwards [eventually_innerCylinder_mem_straightenedEllipsoid
          hδ hδr β R hβlim hRlim g hclose] with k hk
        simpa [straightenedPullback, straightenedPoint, ht] using (hu k).2.2.2.1 _
          (subset_closure (hk.2.2 p hpK))
      rw [innerBallDirichletLimit_eq_limit r0 Γ g u hi]
      exact tendsto_nhds_unique (hU.tendsto_at hpK)
        (tendsto_const_nhds.congr' (he.mono fun k hk => hk.symm))
    · have hzero : F (p.position, p.velocity) = 0 := by
        by_contra hne
        have hs := hsupp (p.position, p.velocity)
          (subset_tsupport F hne)
        have hn := (mem_movingBall_iff_norm_lt hr0).not.mp hi
        rw [ht] at hn
        linarith
      simp [innerBallDirichletLimit, ite_eq_right hi, hzero]
  · intro p hp
    exact ite_eq_right (by simpa only [(isOpen_movingDomain (γ := Γ) (PDE.isOpen_euclideanBall 0 r0) p.time).interior_eq] using hp.2)

open MeasureTheory
open Evolution

/-! # Actual smoothness and pointwise viscous equation for the exhaustion candidate -/

/-!
# Actual finite-slab classical ball solutions

All finite-slab steps are supplied by the actual exhaustion construction:
bounds, continuity, interior smoothness, the pointwise equation, and both traces.
-/

/-- Actual finite ball approximants yield a classical finite-slab solution relative
to the explicit Hörmander input. No boundary estimate or weak equation is assumed. -/
theorem isClassicalViscousFiniteSolution_innerBallDirichletLimit
    {n} {lam Lam Lb m} {B} {b}
    (hn : 1 ≤ n) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hBs : IsSmoothFullKineticCoefficient B)
    (hBsym : IsSymmetricFullKineticCoefficient B) (hbs : IsSmoothDrift b)
    (hb : HasEuclideanLipschitzDrift Lb b)
    (hbco : HasUnitDirectionDriftCoercivity m b)
    {a α τ r0 d L C ε} (haα : a < α) (hατ : α < τ)
    (hd : 0 < d) (hdr : d < r0 / 4)
    (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    {Γ} (hΓ : IsContinuousPiecewiseC1 Γ)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ))
    β R (hβpos : ∀ k, 0 < β k)
    (hβlim : Tendsto β atTop (𝓝 0)) (hRlim : Tendsto R atTop atTop)
    g (hg : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k))
    (hgL : ∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|)
    (hclose : ∀ k s, s ∈ Icc α τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2)
    u
    (hu : ∀ k, IsClassicalBackwardDirichletSolution a τ
      (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
      (fun _ _ => 0) (fun _ _ => 0)
      (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k)) :
    IsClassicalViscousFiniteSolution (PDE.euclideanBall 0 r0) Γ B b ε α τ F
      (innerBallDirichletLimit r0 Γ g u) := by
  have hr0 : 0 < r0 := by linarith
  have htrace := innerBallDirichletLimit_bound_terminal_lateral
    hlam hB hBs hbs hb haα hατ hd hdr hL hε.le hε1 hC hΓ.1
    F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu
  have hcont :
    ContinuousOn (innerBallDirichletLimit r0 Γ g u)
    (movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ) := by
    have hr0 : 0 < r0 := by linarith
    let K := movingClosedSlab (PDE.euclideanBall 0 r0) Γ α τ
    have hbound := abs_le_collar_innerBallDirichletLimit hlam hB hBs hbs hb haα hατ
      hd hdr hL hε.le hε1 hC hΓ.1 F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu
    intro p hp
    by_cases hi : p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time
    · obtain ⟨δ, S, hδ, hδr, hpK, hKnhds⟩ :=
        exists_innerClosedCylinder_mem_nhdsWithin hΓ.1 hr0 hp hi
      have hc := (continuousOn_bounded_innerBall_dirichlet_limit (S0 := S)
        hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε.le hε1 hC hΓ.1
        F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu).1 p hpK
      exact (hc.congr (fun q hq => innerBallDirichletLimit_eq_limit r0 Γ g u
        (innerClosedCylinder_subset_movingBall hδ hδr hq)) (innerBallDirichletLimit_eq_limit r0 Γ g u hi)).mono_of_mem_nhdsWithin
        hKnhds
    · let G (q : KineticPoint n) := C *
        (barrierW (collarKappa L lam) (r0 - PDE.vecEuclideanNorm (q.position - Γ q.time)) /
          barrierW (collarKappa L lam) d)
      have hdist :=
        PDE.continuous_vecEuclideanNorm.comp
          (continuous_position.sub (hΓ.1.comp continuous_time))
      have hGc : Continuous G := by dsimp [G, barrierW]; fun_prop
      have hGp : G p = 0 := by
        simp [G,
          (le_antisymm (norm_le_of_mem_closure_movingBall hr0 hp.2.2)
          (not_lt.mp (fun hn => hi ((mem_movingBall_iff_norm_lt hr0).mpr hn)))),
          sub_self, barrierW, mul_zero, Real.exp_zero, zero_div, mul_zero]
      have hKmem : ∀ᶠ q in 𝓝[K] p, q ∈ K := self_mem_nhdsWithin
      simpa [ContinuousWithinAt, innerBallDirichletLimit, ite_eq_right hi] using
        (squeeze_zero_norm' (hKmem.mono fun q hq =>
          (show ‖innerBallDirichletLimit r0 Γ g u q‖ ≤ G q from
            (hbound q hq))) (hGp ▸ hGc.continuousWithinAt.tendsto))
  have hlocal (δ S : ℝ) (hδ : 0 < δ) (hδr : δ < r0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (innerBallDirichletLimit r0 Γ g u ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' boundedInnerOpenCylinder (r0 - δ) Γ α τ S) ∧
    ∀ p ∈ boundedInnerOpenCylinder (r0 - δ) Γ α τ S,
      viscousTransportedOperator B b ε (innerBallDirichletLimit r0 Γ g u) p = 0 := by
    let U := boundedInnerOpenCylinder (r0 - δ) Γ α τ S
    let vlim (p : KineticPoint n) :=
      limUnder atTop (fun k => straightenedPullback (g k) (u k) p)
    have hV : IsOpen (evolutionHomeomorph n ⁻¹' U) :=
      (isOpen_boundedInnerOpenCylinder _ hΓ.1 _ _ _).preimage (evolutionHomeomorph n).continuous
    have hsm :
      ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p => limUnder atTop (fun k => straightenedPullback (g k) (u k) p)) ∘
        evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' boundedInnerOpenCylinder (r0 - δ) Γ α τ S) := by
      let U := boundedInnerOpenCylinder (r0 - δ) Γ α τ S
      let vlim (p : KineticPoint n) :=
        limUnder atTop (fun k => straightenedPullback (g k) (u k) p)
      have hU : IsOpen U := isOpen_boundedInnerOpenCylinder _ hΓ.1 _ _ _
      obtain ⟨v, hvs, hae⟩ := exists_smooth_viscous_kinetic_representative
        hlam hBs hB hbs U hU ε hε vlim (weakRegularized_innerBall_dirichlet_limit (S0 := S)
          hn hlam hlamLam hm hmLb hB hBs hBsym hbs hb hbco haα hατ hδ hδr hd hdr
          hL hε hε1 hC hΓ F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu)
      have heq := eqOn_of_ae_eq_of_continuousOn_kinetic hU
        (((continuousOn_bounded_innerBall_dirichlet_limit (S0 := S)
          hlam hB hBs hbs hb haα hατ hδ hδr hd hdr hL hε.le hε1 hC hΓ.1
          F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu).1.mono
            (boundedInnerOpenCylinder_subset_closed _ Γ α τ S)).comp (evolutionHomeomorph n).continuous.continuousOn (fun _ hx => hx)) hvs.continuousOn hae
      exact hvs.congr (fun x hx => heq hx)
    have hwPack := (isWeakRegularizedSolution_comp_iff B b ε U vlim (fun _ => 0)).mpr
      (weakRegularized_innerBall_dirichlet_limit (S0 := S)
        hn hlam hlamLam hm hmLb hB hBs hBsym hbs hb hbco haα hατ hδ hδr hd hdr
        hL hε hε1 hC hΓ F hFC hsupp β R hβpos hβlim hRlim g hg hgL hclose u hu)
    have hinside : ∀ p ∈ U, p.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ p.time :=
      fun p hp => innerClosedCylinder_subset_movingBall hδ hδr
        (boundedInnerOpenCylinder_subset_closed _ Γ α τ S hp)
    refine ⟨hsm.congr (fun x hx => innerBallDirichletLimit_eq_limit r0 Γ g u
      (hinside _ hx)), ?_⟩
    intro p hp
    have hnear : ∀ᶠ q in 𝓝 p,
        q.position ∈ movingDomain (PDE.euclideanBall 0 r0) Γ q.time :=
      (isOpen_setOf_mem_movingDomain (PDE.isOpen_euclideanBall 0 r0) hΓ.1).mem_nhds
        (hinside p hp)
    have hgerm :=
      hnear.mono (fun q hq => innerBallDirichletLimit_eq_limit r0 Γ g u hq)
    rw [viscousTransportedOperator_congr_germ B b ε hgerm]
    let x := (evolutionHomeomorph n).symm p
    have hx : x ∈ evolutionHomeomorph n ⁻¹' U := by
      change _ ∈ U
      simpa [x, Homeomorph.apply_symm_apply] using hp
    have hOp := regularizedOperator_comp (B := B) (b := b) ε
      ((hsm.contDiffAt (hV.mem_nhds hx)).of_le (by norm_num))
    have hz := (regularizedOperator_eq_zero_of_smooth_weak hV hBs hBsym hbs ε hsm hwPack) x hx
    rw [hOp] at hz
    simpa [x, Homeomorph.apply_symm_apply, viscousTransportedOperator] using hz
  refine ⟨⟨C, hC, htrace.1⟩, hcont, ?_, ?_, ?_, ?_⟩
  · intro q hq
    let p : KineticPoint n := ⟨q.1, q.2.1, q.2.2⟩
    obtain ⟨δ, S, hδ, hδr, hp⟩ := exists_boundedInnerOpenCylinder_mem hr0
      (p := p) ⟨hq.1, hq.2.1⟩ hq.2.2
    let x := (evolutionProdCLE n).symm q
    have hxp : evolutionHomeomorph n x = p := by
      apply (KineticPoint.equivProd n).injective
      exact (evolutionProdCLE n).apply_symm_apply q
    have hc := ((hlocal δ S hδ hδr).1.contDiffAt (((isOpen_boundedInnerOpenCylinder (r0 - δ) hΓ.1 α τ S).preimage
      (evolutionHomeomorph n).continuous).mem_nhds (by
      change _ ∈ boundedInnerOpenCylinder (r0 - δ) Γ α τ S
      rw [hxp]
      exact hp))).comp q
      (evolutionProdCLE n).symm.contDiff.contDiffAt
    have hfun : (innerBallDirichletLimit r0 Γ g u ∘ evolutionHomeomorph n) ∘
        (evolutionProdCLE n).symm = fun q =>
          innerBallDirichletLimit r0 Γ g u ⟨q.1, q.2.1, q.2.2⟩ := by
      funext q
      apply congrArg (innerBallDirichletLimit r0 Γ g u)
      apply (KineticPoint.equivProd n).injective
      exact (evolutionProdCLE n).apply_symm_apply q
    simpa [hfun] using hc.contDiffWithinAt
  · intro p hp ha
    obtain ⟨δ, S, hδ, hδr, hpU⟩ := exists_boundedInnerOpenCylinder_mem hr0
      ⟨ha, hp.2.1⟩ hp.2.2
    exact (hlocal δ S hδ hδr).2 p hpU
  · intro p hp
    exact htrace.2.1 p ⟨by rw [hp.1]; exact hατ.le, hp.1.le, by simpa [hp.1] using hp.2⟩ hp.1
  · intro p _ hp
    exact htrace.2.2 p hp

/-!
# A terminal-window bound uniform in the inner-ball approximation index

Both constants and the transported-radius threshold are chosen before the approximation
error and curve. All support and radius premises of the finite-domain core are discharged.
-/

/-!
# Actual finite Dirichlet approximation sequences on a ball

The smooth inner-ball curves are chosen internally. The terminal support condition is
proved uniformly, and the Lieberman premise produces every actual
Dirichlet solution. No convergence or Cauchy estimate is a hypothesis.
-/

/-- A smooth inner-ball approximation sequence with actual finite Dirichlet solutions
exists relative only to the Lieberman premise. -/
theorem exists_innerBall_dirichlet_sequence
    {n} {lam Lam} {B} {b}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
    (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b)
    {Γ} (hΓ : IsContinuousPiecewiseC1 Γ)
    {a τ r0 d ε} (haτ : a < τ) (hd : 0 < d) (hdr : d < r0 / 4) (hε : 0 < ε)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F)
    (hsupp : ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ)) :
    ∃ (β R : ℕ → ℝ) (g : ℕ → ℝ → PDE.Vec n) (L : ℝ)
      (u : ℕ → TimeVelocity (n + n) → ℝ),
      0 ≤ L ∧ (∀ k, 0 < β k ∧ β k ≤ d) ∧ Tendsto β atTop (𝓝 0) ∧
      (∀ k : ℕ, k + 1 ≤ R k) ∧ (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k s t, PDE.vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|) ∧
      (∀ k s, s ∈ Icc a τ → PDE.vecEuclideanNorm (g k s - Γ s) ≤ β k / 2) ∧
      ∀ k, IsClassicalBackwardDirichletSolution a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
        (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
        (fun _ _ => 0) (fun _ _ => 0)
        (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) (u k) := by
  obtain ⟨β0, g0, L, hL, hβ0, -, hβlim, hg0, hc0, hgL0, -, -⟩ :=
    exists_nested_smooth_inner_balls hΓ a τ r0 haτ (by linarith)
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hβlim.eventually (gt_mem_nhds hd))
  let β k := β0 (k + j0)
  let g k := g0 (k + j0)
  have hβ k : 0 < β k ∧ β k ≤ d :=
    ⟨(hβ0 _).1, (hj0 _ (by omega)).le⟩
  obtain ⟨Z, -, hZ⟩ : ∃ Z, 0 ≤ Z ∧ ∀ q ∈ tsupport F, PDE.vecEuclideanNorm q.2 ≤ Z := by
    obtain ⟨Z, hZ⟩ := hFc.bddAbove_image
      (PDE.continuous_vecEuclideanNorm.comp continuous_snd).continuousOn
    refine ⟨max Z 0, le_max_right _ _, fun q hq => ?_⟩
    exact (hZ ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  obtain ⟨R0, hR0, hsize⟩ := exists_transportedRadius_terminal_window
    (by linarith : 0 < r0) hd (by linarith : d < r0) Z
  let R (k : ℕ) := R0 + k + 1
  have hRR0 (k : ℕ) : R0 ≤ R k := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hRp k := hR0.trans_le (hRR0 k)
  have hex (k : ℕ) : ∃ u,
      IsClassicalBackwardDirichletSolution a τ
        (openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)))
        (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k))
        (fun _ _ => 0) (fun _ _ => 0)
        (fun x => F (g k τ + spatialY x, spatialZ x)) (fun _ => 0) u := by
    have hr : 0 < r0 - β k := by linarith [(hβ k).2]
    have hsupport : tsupport (fun x =>
        F (g k τ + spatialY x, spatialZ x)) ⊆
        openEllipsoid (straightenedEllipsoidMatrix n (r0 - β k) (R k)) := by
      intro x hx
      let H := terminalCoordinateHomeomorph (g k τ)
      let p : KineticPoint n := ⟨τ, g k τ + spatialY x, spatialZ x⟩
      have hm := mem_straightenedEllipsoid_of_terminal_support_window hr (hRp k) hd hL
        (hgL0 (k + j0))
          (terminal_support_margin_of_innerBall_close (hβ k).2 hsupp (hc0 _ τ ⟨haτ.le, le_rfl⟩)) hZ (lt_of_le_of_lt
          (add_le_add (by
              have hdr : d < r0 - β k := by linarith [(hβ k).2]
              have hrr0 : r0 - β k ≤ r0 := by linarith [(hβ k).1]
              have hf := div_le_div_of_nonneg_left hd.le hr hrr0
              have hm : 1 - d / (r0 - β k) ≤ 1 - d / r0 := by linarith
              simpa [← div_pow, sub_div, div_self hr.ne', div_self (hr.trans_le hrr0).ne'] using
                pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hr).mpr hdr.le)) hm 2) (le_refl _)) (hsize _ (hRR0 k))) (p := p) le_rfl
        (by have : 0 ≤ d / (1 + L) := div_nonneg hd.le (by linarith); linarith)
        (tsupport_comp_subset_preimage F
          H.continuous hx)
      simpa [p, g, straightenedPoint]
        using hm
    obtain ⟨hQ, hl, ho, hsy, hsm, hlo, hup, hbsm, hdatum, hcompact⟩ :=
      straightened_base_premises hBs hBsym hB hbs hlam hlamLam
        (r0 - β k) (R k) hr (hRp k) (g k) (hg0 _) ε hε τ hF hFc
    obtain ⟨u, hu, -⟩ := exists_isClassicalBackwardDirichletSolution_openEllipsoid_uniqueOn_of_lieberman hQ haτ (min lam ε) (max Lam ε) hl ho
      (straightenedCoefficient B (g k) ε) (straightenedDrift b (g k)) hsy hsm hlo hup hbsm
      (fun x => F (g k τ + spatialY x, spatialZ x)) hdatum hcompact hsupport
    exact ⟨u, hu⟩
  choose u hu using hex
  refine ⟨β, R, g, L, u, hL, hβ, hβlim.comp (tendsto_add_atTop_nat j0), ?_,
    fun k => hg0 _, fun k => hgL0 _, fun k => hc0 _, hu⟩
  intro k
  linarith

/-! # Deriving the collar margin from compact interior terminal support -/

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Constructed classical evolution on moving balls centred at zero

Both analytic hypotheses are explicit. Compact terminal support supplies
the collar margin internally; actual finite Dirichlet sequences supply all the
finite-slab steps. The gluing lemma gives the whole past solution.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter Evolution
open scoped Topology MatrixOrder

/-- The moving zero-centred ball branch of An actual bounded classical viscous
past solution exists and is unique, relative to the two analytic hypotheses. -/
theorem exists_viscous_terminalSolution_innerBall
    {n : ℕ} (hn : 1 ≤ n) {lam Lam m Lb : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb) {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B) (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b) (hb : HasEuclideanLipschitzDrift Lb b) (hbco : HasUnitDirectionDriftCoercivity m b) {Γ : ℝ → PDE.Vec n} (hΓ : IsContinuousPiecewiseC1 Γ) {r0 : ℝ} (hr0 : 0 < r0)
    τ F
    (hF : IsSmoothCompactTerminalDatum (PDE.euclideanBall 0 r0) Γ τ F)
    ε (hε : 0 < ε) (hε1 : ε ≤ 1)
    C (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ v,
      IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 r0) Γ B b ε τ F v ∧
      (∀ p ∈ evolutionPastClosedCylinder (PDE.euclideanBall 0 r0) Γ τ, |v p| ≤ C) ∧
      (∀ w,
        IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 r0) Γ B b ε τ F w →
          EqOn w v (evolutionPastClosedCylinder (PDE.euclideanBall 0 r0) Γ τ)) := by
  suffices hfinite : ∀ a, a < τ → ∃ u, IsClassicalViscousFiniteSolution (PDE.euclideanBall 0 r0) Γ B b ε a τ F u ∧ ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ a τ, |u p| ≤ C by
    have hex : ∀ a, ∃ u, a < τ →
        IsClassicalViscousFiniteSolution (PDE.euclideanBall 0 r0) Γ B b ε a τ F u ∧
          ∀ p ∈ movingClosedSlab (PDE.euclideanBall 0 r0) Γ a τ, |u p| ≤ C := by
      intro a
      by_cases ha : a < τ
      · simp_all
      · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
    choose u hu using hex
    obtain ⟨hg, hgb⟩ := pastGluedFunction_isClassical (PDE.isOpen_euclideanBall 0 r0) hΓ.1 hlam hB hb hε.le hε1 u
      (fun a ha => (hu a ha).1) hC (fun a ha => (hu a ha).2)
    refine ⟨pastGluedFunction τ u, hg, hgb, ?_⟩
    intro v hv
    exact classical_unique (PDE.isOpen_euclideanBall 0 r0) hΓ.1 hlam hB hb hε.le hε1 hv hg
  intro a haτ
  obtain ⟨d, hd, hdr, hsupp⟩ :
    ∃ d, 0 < d ∧ d < r0 / 4 ∧
    ∀ q ∈ tsupport F,
      4 * d ≤ r0 - PDE.vecEuclideanNorm (q.1 - Γ τ) := by
    by_cases hne : (tsupport F).Nonempty
    · obtain ⟨q0, hq0, hmax⟩ := hF.2.1.exists_isMaxOn hne
        (PDE.continuous_vecEuclideanNorm.comp (continuous_fst.sub continuous_const)).continuousOn
      let gap := r0 - PDE.vecEuclideanNorm (q0.1 - Γ τ)
      have hgap := sub_pos.mpr ((mem_movingBall_iff_norm_lt hr0).mp ((fun q hq => (hF.2.2 hq).1) q0 hq0))
      let d := min (r0 / 8) (gap / 8)
      refine ⟨d, lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith), fun q hq => ?_⟩
      have hqm : PDE.vecEuclideanNorm (q.1 - Γ τ) ≤
          PDE.vecEuclideanNorm (q0.1 - Γ τ) := hmax hq
      have hdm : d ≤ gap / 8 := min_le_right _ _
      linarith
    · refine ⟨r0 / 8, by positivity, by linarith, fun q hq => ?_⟩
      exact (hne ⟨q, hq⟩).elim
  obtain ⟨β, R, g, L, u, hL, hβ, hβlim, hR, hg, hgL, hclose, hu⟩ :=
    exists_innerBall_dirichlet_sequence hlam hlamLam hBs hBsym hB hbs hΓ
      (show a - 1 < τ by linarith) hd hdr hε F hF.1 hF.2.1 hsupp
  have hRlim :=
    tendsto_atTop_mono (fun k => (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
      (hR k)) tendsto_natCast_atTop_atTop
  have hc k s (hs : s ∈ Icc a τ) :=
    hclose k s ⟨by linarith [hs.1], hs.2⟩
  have hv := isClassicalViscousFiniteSolution_innerBallDirichletLimit
    hn hlam hlamLam hm hmLb hB hBs hBsym hbs hb hbco
    (show a - 1 < a by linarith) haτ hd hdr hL hε hε1 hC hΓ F hFC hsupp
    β R (fun k => (hβ k).1) hβlim hRlim g hg hgL hc u hu
  refine ⟨innerBallDirichletLimit r0 Γ g u, hv, ?_⟩
  exact (innerBallDirichletLimit_bound_terminal_lateral
    hlam hB hBs hbs hb (show a - 1 < a by linarith) haτ hd hdr hL hε.le hε1 hC hΓ.1
    F hFC hsupp β R (fun k => (hβ k).1) hβlim hRlim g hg hgL hc u hu).1

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set
open scoped Topology MatrixOrder

/-!
# Pure-growth comparison for whole-space exhaustion

The actual ball solutions have radii larger than the common radial cutoff.
Thus the common cylinder has no physical lateral face and only the growth error remains.
-/

/-- Actual classical solutions on sufficiently large balls satisfy the pure-growth
Cauchy estimate on a common whole-space inner cylinder. -/
theorem abs_sub_le_growth_ball_solutions {n} {lam Lam Lb}
    {B} {b}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hb : HasEuclideanLipschitzDrift Lb b) {ε τ α S C}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hS : 0 ≤ S) (hC : 0 ≤ C)
    F (hFC : ∀ q, |F q| ≤ C)
    (r : Fin 2 → ℝ) (hr : ∀ i, S < r i) (v : Fin 2 → KineticPoint n → ℝ)
    (hv : ∀ i, IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 (r i))
      (fun _ => 0) B b ε τ F (v i)) :
    ∀ p ∈ movingClosedSlab Set.univ (fun _ => 0) α τ ∩ {q | radialSq q ≤ S ^ 2},
      |v 0 p - v 1 p| ≤ 2 * C *
        (growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) τ p /
          (1 + S ^ 2)) := by
  let K := movingClosedSlab Set.univ (fun _ : ℝ => (0 : PDE.Vec n)) α τ ∩
    {q | radialSq q ≤ S ^ 2}
  let A := movingActiveSlab Set.univ (fun _ : ℝ => (0 : PDE.Vec n)) α τ ∩
    {q | radialSq q < S ^ 2}
  let cg := growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg τ
  let k := 2 * C / (1 + S ^ 2)
  have hk : 0 ≤ k := by positivity
  have hcg : 0 ≤ cg := by
    dsimp [cg, growthConstant]
    have := PDE.vecEuclideanNorm_nonneg (b 0)
    positivity
  have hmem (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :
      p.position ∈ movingDomain (PDE.euclideanBall 0 (r i)) (fun _ => 0) p.time := by
    have hsq : PDE.vecNormSq p.position ≤ S ^ 2 := by
      have ht : radialSq p ≤ S ^ 2 := hp.2
      dsimp only [radialSq] at ht
      linarith [PDE.vecNormSq_nonneg p.velocity]
    have hn : PDE.vecEuclideanNorm p.position ≤ S := Real.sqrt_le_iff.mpr ⟨hS, hsq⟩
    apply (mem_movingBall_iff_norm_lt (hS.trans_lt (hr i))).mpr
    simpa using hn.trans_lt (hr i)
  have hclosed (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :
      p ∈ evolutionPastClosedCylinder (PDE.euclideanBall 0 (r i)) (fun _ => 0) τ :=
    ⟨hp.1.2.1, subset_closure (hmem i p hp)⟩
  have hvc (i : Fin 2) := (hv i).2.1.mono (hclosed i)
  have hAK : A ⊆ K := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.1.le, subset_closure hp.1.2.2⟩,
      (show radialSq p < S ^ 2 from hp.2).le⟩
  have hopen (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) :
      p ∈ evolutionPastOpenCylinder (PDE.euclideanBall 0 (r i)) (fun _ => 0) τ :=
    ⟨hp.1.2.1, hmem i p (hAK hp)⟩
  have hreg (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) :=
    (hv i).isSliceRegularAt (PDE.isOpen_euclideanBall 0 (r i)) continuous_const
      (hopen i p hp)
  have hop (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) := (hv i).2.2.2.1 p (hopen i p hp)
  have hbound (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :=
    classical_abs_le_const (PDE.isOpen_euclideanBall 0 (r i)) continuous_const
      hlam hB hb hε hε1 (hv i) hFC p (hclosed i p hp)
  have hterm (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) (ht : p.time = τ) :=
    (hv i).2.2.2.2.1 p ⟨ht, (hclosed i p hp).2⟩
  have hΦreg (p : KineticPoint n) := isSliceRegularAt_growthBarrier cg τ p
  have hΦop (p : KineticPoint n) :=
    viscousTransportedOperator_growthBarrier_le hε1 (fun t y z => (hB t y z).2) hb τ p
  have hΦpos (p : KineticPoint n) := growthBarrier_pos cg τ p
  have hwhole (t : ℝ) : movingDomain Set.univ (fun _ : ℝ => (0 : PDE.Vec n)) t = univ := by
    ext y
    rw [mem_movingDomain_iff]
    rfl
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ p ∈ K,
      s * (v 0 p - v 1 p) ≤ k * Φ p := by
    have hmax := bounded_comparison (b := b) isOpen_univ continuous_const hlam hB hε
      (Ω := univ) (γ := fun _ => 0) (a := α) (T := τ) (R := S)
      (u := fun p => s * (v 0 p - v 1 p) - k * Φ p)
      ((((hvc 0).sub (hvc 1)).const_smul s).sub
        ((continuous_const.mul (continuous_growthBarrier cg τ)).continuousOn))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := hmax p hp
      linarith
    · intro p hp
      exact (((hreg 0 p hp).sub (hreg 1 p hp)).const_mul s).sub ((hΦreg p).const_mul k)
    · intro p hp
      rw [viscousTransportedOperator_sub
          (((hreg 0 p hp).sub (hreg 1 p hp)).const_mul s) ((hΦreg p).const_mul k),
        viscousTransportedOperator_const_mul s ((hreg 0 p hp).sub (hreg 1 p hp)),
        viscousTransportedOperator_sub (hreg 0 p hp) (hreg 1 p hp), hop 0 p hp, hop 1 p hp,
        viscousTransportedOperator_const_mul k (hΦreg p)]
      have hn := mul_nonpos_of_nonneg_of_nonpos hk
        ((hΦop p).trans (by linarith [hΦpos p]))
      linarith
    · intro p hp ht
      rw [hterm 0 p hp ht, hterm 1 p hp ht, sub_self, mul_zero]
      simpa using neg_nonpos.mpr (mul_nonneg hk (hΦpos p).le)
    · intro p _ hfr
      rw [hwhole, frontier_univ] at hfr
      exact hfr.elim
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
  have he : k * Φ p = 2 * C * (Φ p / (1 + S ^ 2)) := by ring
  rw [he] at h0 h1
  exact abs_le.mpr ⟨by linarith, by simpa using h0⟩

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Locally uniform whole-space limits of actual ball solutions -/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set Filter
open scoped Topology MatrixOrder

/-- A Euclidean radial cutoff lies strictly inside every larger diffused ball. -/
theorem mem_movingBall_of_radialSq_le {n} {S r} (hS : 0 ≤ S) (hr : S < r)
    {p : KineticPoint n} (hp : radialSq p ≤ S ^ 2) :
    p.position ∈ movingDomain (PDE.euclideanBall 0 r) (fun _ => 0) p.time := by
  have hn : PDE.vecEuclideanNorm p.position ≤ S := Real.sqrt_le_iff.mpr ⟨hS, by
    dsimp only [radialSq] at hp
    linarith [PDE.vecNormSq_nonneg p.velocity]⟩
  apply (mem_movingBall_iff_norm_lt (hS.trans_lt hr)).mpr
  simpa using hn.trans_lt hr

section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : PDE.Vec n → PDE.Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (PDE.euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- Actual expanding-ball solutions are uniformly Cauchy on every fixed bounded whole-space
cylinder, by the proved pure-growth comparison estimate. -/
theorem uniformCauchySeqOn_wholeSpace_ball_solutions :
    UniformCauchySeqOn v atTop
      (movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2}) := by
  let cg := growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb
  obtain ⟨M0, hM0⟩ := (isCompact_movingClosedSlab_inter (Ω := univ)
    (γ := fun _ => 0) continuous_const α τ S0).bddAbove_image
    (continuous_growthBarrier cg τ).continuousOn
  let M := max M0 0
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro e he
  obtain ⟨δ, A, S, hδ, -, -, hA, -, -, hS, herr⟩ :=
    exists_small_dirichlet_comparison_parameters (κ := 1) (d := 1) (δ0 := 1) (r0 := 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) (by norm_num) hC (le_max_right _ _) he S0
  have hw : 0 ≤ barrierW 1 (δ + 3 / 2 * A) / barrierW 1 1 :=
    div_nonneg (barrierW_pos (by norm_num) (by linarith)).le
      (barrierW_pos (by norm_num) (by norm_num)).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrlim.eventually (eventually_gt_atTop |S|))
  refine ⟨N, ?_⟩
  intro j hj k hk p hp
  let ix (i : Fin 2) := if i = 0 then j else k
  have hix i : N ≤ ix i := by dsimp [ix]; split_ifs <;> assumption
  have hc := abs_sub_le_growth_ball_solutions hlam hB hb hε hε1 (abs_nonneg S) hC
    F hFC (fun i => r (ix i)) (fun i => hN _ (hix i)) (fun i => v (ix i))
    (fun i => hv _) p ⟨hp.1, by
      rw [sq_abs]
      exact (show radialSq p ≤ S0 ^ 2 from hp.2).trans hS⟩
  have hnum : growthBarrier cg τ p / (1 + S ^ 2) ≤ M / (1 + S ^ 2) :=
    div_le_div_of_nonneg_right ((fun p hp => (hM0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)) p hp) (by positivity)
  have hfinal := hc.trans_lt (by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_left
      (hnum.trans (le_add_of_nonneg_right hw)) (by positivity)).trans_lt herr)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact hfinal

/-- Actual expanding-ball solutions converge uniformly to one bounded continuous limit
on every fixed whole-space cylinder. -/
theorem tendstoUniformlyOn_wholeSpace_ball_solutions :
    TendstoUniformlyOn v (fun p => limUnder atTop (fun j => v j p)) atTop
      (movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2}) ∧
    ContinuousOn (fun p => limUnder atTop (fun j => v j p))
      (movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2}) ∧
    ∀ p ∈ movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2},
      |limUnder atTop (fun j => v j p)| ≤ C := by
  have hCau := uniformCauchySeqOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
    hlam hB hb hε hε1 hC F hFC r hrlim v hv
  have hU := hCau.tendstoUniformlyOn_of_tendsto
    (f := fun p => limUnder atTop (fun j => v j p))
    (fun p hp => (hCau.cauchySeq hp).tendsto_limUnder)
  have hnear :=
    hrlim.eventually (eventually_gt_atTop |S0|)
  have hclosed (j : ℕ) (hj : |S0| < r j) :
      movingClosedSlab univ (fun _ => (0 : PDE.Vec n)) α τ ∩
        {p | radialSq p ≤ S0 ^ 2} ⊆ evolutionPastClosedCylinder (PDE.euclideanBall 0 (r j)) (fun _ => 0) τ :=
    fun p hp => ⟨hp.1.2.1, subset_closure (mem_movingBall_of_radialSq_le
      (abs_nonneg S0) hj (by simp_all))⟩
  refine ⟨hU, hU.continuousOn ?_, fun p hp => ?_⟩
  · exact (hnear.mono fun j hj => (hv j).2.1.mono (hclosed j hj)).frequently
  · apply le_of_tendsto (hU.tendsto_at hp |>.abs)
    exact hnear.mono fun j hj => classical_abs_le_const
      (PDE.isOpen_euclideanBall 0 (r j)) continuous_const hlam hB hb hε hε1
      (hv j) hFC p (hclosed j hj hp)

end Data

end HypoellipticAleksandrov.KineticAleksandrov
