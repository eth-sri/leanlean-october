module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.CompositionTraceComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity

/-!
# Collar comparison on one smooth piece of the boundary curve

On a time interval `[t₁, t₂]` where the curve `γ` is differentiable in the interior and
Lipschitz, a function `v` that is a subsolution of `L_ε` in the moving ball, nonpositive on
the lateral frontier, bounded by `FB`, and below the supersolution `FB w(d)/w(d_*)` on the top
face `σ = t₂`, stays below the supersolution on the whole collar region of `[t₁, t₂]`.

The comparison is first carried out on the inset slabs `[α, t₂]`, `α > t₁`, where the
supersolution is differentiable in `σ` at every active point, and then extended to `σ = t₁` by
continuity.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set
open scoped Topology MatrixOrder

section
variable {n : ℕ} {c : PDE.Vec n} {r₀ dstar : ℝ} (hd : 0 < dstar) (hdr : dstar < r₀)
  {γ : ℝ → PDE.Vec n} (hγ : Continuous γ) {Lγ : ℝ} (hLγ : 0 ≤ Lγ)
  (hγL : ∀ s t, PDE.vecEuclideanNorm (γ s - γ t) ≤ Lγ * |s - t|)
include hd hdr hγ hLγ hγL

/-- Inset comparison on the collar region of `[α, t₂]`, `t₁ < α < t₂`. -/
theorem collar_piece_inset
    {t₁ t₂ α} (hα : t₁ < α)
    (hdiff : ∀ σ ∈ Ioo t₁ t₂, DifferentiableAt ℝ γ σ)
    {lam Lam} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b) {ε} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FB} (hFB : 0 ≤ FB) {v}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂, v p ≤ M)
    (hcont : ContinuousOn v (movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂))
    (hreg : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂, IsSliceRegularAt v p)
    (hop : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂,
      0 ≤ viscousTransportedOperator B b ε v p)
    (hlat : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂,
      p.position ∈ frontier (movingDomain (PDE.euclideanBall c r₀) γ p.time) → v p ≤ 0)
    (hFBle : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂, v p ≤ FB)
    (htop : ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, p.time = t₂ →
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) :
    ∀ p ∈ collarClosed c r₀ dstar γ α t₂, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  have hΩo := PDE.isOpen_euclideanBall c r₀
  have hκ : 0 < collarKappa Lγ lam := div_pos (by linarith) hlam
  have hc0 :=
    div_nonneg hFB (barrierW_pos hκ hd).le
  have hKsub : collarClosed c r₀ dstar γ α t₂ ⊆ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂ :=
    fun p hp => ⟨hα.le.trans hp.1.1, hp.1.2.1, hp.1.2.2⟩
  have hDsub : collarActive c r₀ dstar γ α t₂ ⊆ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂ :=
    fun p hp => ⟨hα.le.trans hp.1.1, hp.1.2.1, hp.1.2.2⟩
  have hGnn : ∀ p ∈ collarClosed c r₀ dstar γ α t₂,
      0 ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
    intro p hp
    exact mul_nonneg hc0 (collarBarrier_nonneg hκ (by linarith)
      (vecNormSq_le_of_mem_closure_movingDomain hp.1.2.2))
  have hmdiff : ∀ p ∈ collarActive c r₀ dstar γ α t₂,
      DifferentiableAt ℝ (fun t => γ t + c) p.time := fun p hp =>
    (hdiff _ ⟨hα.trans_le hp.1.1, hp.1.2.1⟩).add_const c
  have hSpos : ∀ p ∈ collarActive c r₀ dstar γ α t₂,
      0 < PDE.vecNormSq (p.position - ((fun t => γ t + c) p.time)) := fun p hp =>
    lt_of_le_of_lt (sq_nonneg _) hp.2
  have hGreg : ∀ p ∈ collarActive c r₀ dstar γ α t₂,
      IsSliceRegularAt (collarSupersolution c r₀ dstar Lγ lam FB γ) p := fun p hp =>
    (isSliceRegularAt_collarBarrier (collarKappa Lγ lam) r₀ (hmdiff p hp) (hSpos p hp)).const_mul _
  have key := le_zero_of_viscous_nonneg_growth (B := B) (b := b) (ε := ε) (Lam := Lam) (Lb := Lb)
    (K := collarClosed c r₀ dstar γ α t₂) (D := collarActive c r₀ dstar γ α t₂)
    (u := fun q => v q - collarSupersolution c r₀ dstar Lγ lam FB γ q) (a := α) (T := t₂)
    hε0 hε1 (fun σ y z => (hB σ y z).2) hb
    ((isClosed_movingClosedSlab hγ α t₂).inter
      (isClosed_le continuous_const (continuous_centreSq c hγ)))
    (fun p hp => ⟨hp.1.1, hp.1.2.1⟩)
    ?hfut ?hcont ?hbdd ?hreg ?hpsd ?hsub ?hbdry
  · grind
  case hfut =>
    intro p hp
    obtain ⟨⟨hat, htb, hpm⟩, hpS⟩ := hp
    filter_upwards [(eventually_future_mem_movingClosedSlab hΩo hγ ⟨hat, htb, hpm⟩), ((isOpen_lt continuous_const (continuous_centreSq c hγ)).mem_nhds hpS)] with q hq1 hq2 hqt
    exact ⟨hq1 hqt, hq2.le⟩
  case hcont =>
    exact (hcont.mono hKsub).sub
      (continuous_collarSupersolution c r₀ dstar Lγ lam FB hγ).continuousOn
  case hbdd =>
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun p hp => ?_⟩
    have h1 := hM p (hKsub hp)
    have h2 := hGnn p hp
    show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ M
    linarith
  case hreg =>
    intro p hp
    exact (hreg p (hDsub hp)).sub (hGreg p hp)
  case hpsd =>
    intro p _
    exact posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _
  case hsub =>
    intro p hp
    rw [viscousTransportedOperator_sub (hreg p (hDsub hp)) (hGreg p hp)]
    have hpt : p.time ∈ Ioo t₁ t₂ := ⟨hα.trans_le hp.1.1, hp.1.2.1⟩
    have hLcb := viscousTransportedOperator_collarBarrier_nonpos (b := b) ε hκ hlam.le
      (div_mul_cancel₀ _ hlam.ne') r₀
      ((hdiff _ hpt).hasDerivAt.add_const c) (vecEuclideanNorm_le_of_hasDerivAt_lipschitz hLγ (hdiff _ hpt).hasDerivAt hγL) (hSpos p hp) ((hB _ _ _).1)
    have e : viscousTransportedOperator B b ε (collarSupersolution c r₀ dstar Lγ lam FB γ) p =
        FB / barrierW (collarKappa Lγ lam) dstar *
          viscousTransportedOperator B b ε
            (collarBarrier (collarKappa Lγ lam) r₀ (fun t => γ t + c)) p :=
      viscousTransportedOperator_const_mul _
        (isSliceRegularAt_collarBarrier (collarKappa Lγ lam) r₀ (hmdiff p hp) (hSpos p hp))
    have hLG := mul_nonpos_of_nonneg_of_nonpos hc0 hLcb
    rw [← e] at hLG
    have := hop p (hDsub hp)
    linarith
  case hbdry =>
    intro p hpK hpD
    by_cases hact : p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ α t₂
    · have h1 := collarSupersolution_inner (Lγ := Lγ) (lam := lam) (FB := FB) hdr hκ hd
        (le_antisymm (not_lt.mp (fun h => hpD ⟨hact, h⟩)) hpK.2)
      have h2 := hFBle p (hKsub hpK)
      show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0
      linarith
    · rcases mem_boundary_of_movingClosedSlab hΩo hpK.1 hact with h | h
      · have h1 := htop p ⟨⟨hα.le.trans hpK.1.1, hpK.1.2.1, hpK.1.2.2⟩, hpK.2⟩ h
        show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0
        linarith
      · have h1 := hlat p (hKsub hpK) h
        have h2 := hGnn p hpK
        show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0
        linarith

/-- Collar comparison on the whole closed piece `[t₁, t₂]`. -/
theorem collar_piece
    {t₁ t₂} (ht : t₁ < t₂)
    (hdiff : ∀ σ ∈ Ioo t₁ t₂, DifferentiableAt ℝ γ σ)
    {lam Lam} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b) {ε} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FB} (hFB : 0 ≤ FB) {v}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂, v p ≤ M)
    (hcont : ContinuousOn v (movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂))
    (hreg : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂, IsSliceRegularAt v p)
    (hop : ∀ p ∈ movingActiveSlab (PDE.euclideanBall c r₀) γ t₁ t₂,
      0 ≤ viscousTransportedOperator B b ε v p)
    (hlat : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂,
      p.position ∈ frontier (movingDomain (PDE.euclideanBall c r₀) γ p.time) → v p ≤ 0)
    (hFBle : ∀ p ∈ movingClosedSlab (PDE.euclideanBall c r₀) γ t₁ t₂, v p ≤ FB)
    (htop : ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, p.time = t₂ →
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) :
    ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  intro p hp
  have inset := fun α (hα : t₁ < α) => collar_piece_inset hd hdr hγ hLγ hγL hα hdiff hlam hB hb
    hε0 hε1 hFB hbdd hcont hreg hop hlat hFBle htop
  by_cases h2 : p.time = t₂
  · exact htop p hp h2
  by_cases h1 : t₁ < p.time
  · exact inset p.time h1 p ⟨⟨le_rfl, hp.1.2.1, hp.1.2.2⟩, hp.2⟩
  have hpt := le_antisymm (not_lt.mp h1) hp.1.1
  -- limit from later times along the translated curve
  let q : ℝ → KineticPoint n := fun α => ⟨α, p.position + γ α - γ t₁, p.velocity⟩
  have hqc : Continuous q :=
    KineticPoint.continuous_mk continuous_id ((continuous_const.add hγ).sub continuous_const)
      continuous_const
  have hq1 : q t₁ = p := by
    ext
    · exact hpt.symm
    · simp [q]
    · rfl
  have hqslab : ∀ᶠ α in 𝓝[>] t₁, q α ∈ collarClosed c r₀ dstar γ α t₂ := by
    filter_upwards [Ioo_mem_nhdsGT ht] with α hα
    refine ⟨⟨le_rfl, hα.2.le, ?_⟩, ?_⟩
    · rw [mem_closure_movingDomain_iff]
      have := mem_closure_movingDomain_iff.mp hp.1.2.2
      rw [hpt] at this
      have e : p.position + γ α - γ t₁ - γ α = p.position - γ t₁ := by abel
      show p.position + γ α - γ t₁ - γ α ∈ closure (PDE.euclideanBall c r₀)
      rw [e]
      exact this
    · have e : (q α).position - (γ (q α).time + c) = p.position - (γ p.time + c) := by
        show p.position + γ α - γ t₁ - (γ α + c) = _
        rw [hpt]
        abel
      have := hp.2
      show (r₀ - dstar) ^ 2 ≤ PDE.vecNormSq ((q α).position - (γ (q α).time + c))
      rw [e]
      exact this
  have hv := (hcont p hp.1).tendsto.comp (by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (hqc.tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Ioi t₁))
      rwa [hq1] at this
    · filter_upwards [Ioo_mem_nhdsGT ht, hqslab] with α hα hα'
      exact ⟨hα.1.le, hα.2.le, hα'.1.2.2⟩)
  have hG := by
    have := (((continuous_collarSupersolution c r₀ dstar Lγ lam FB hγ).comp hqc).tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Ioi t₁))
    simp only [Function.comp_apply, hq1] at this
    exact this
  refine le_of_tendsto_of_tendsto hv hG ?_
  filter_upwards [Ioo_mem_nhdsGT ht, hqslab] with α hα hα'
  exact inset α hα.1 _ hα'

end

/-!
# Collar comparison across the pieces of a piecewise `C¹` curve

The curve `γ` is continuous and piecewise `C¹`.  Choose a partition `a = t₀ < ⋯ < t_{N+1} = τ`
whose pieces carry `C¹` regularity, and apply `collar_piece` successively from the top piece
downwards; the top-face data of each piece is supplied by the piece above it.
-/

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n} {a a' b b' : ℝ} (ha : a ≤ a')
  (hb : b' ≤ b)
include ha hb

/-- Monotonicity of the closed moving slab in its time interval. -/
theorem movingClosedSlab_mono :
    movingClosedSlab Ω γ a' b' ⊆ movingClosedSlab Ω γ a b :=
  fun _ hp => ⟨ha.trans hp.1, hp.2.1.trans hb, hp.2.2⟩

/-- Monotonicity of the active moving slab in its time interval. -/
theorem movingActiveSlab_mono :
    movingActiveSlab Ω γ a' b' ⊆ movingActiveSlab Ω γ a b :=
  fun _ hp => ⟨ha.trans hp.1, hp.2.1.trans_le hb, hp.2.2⟩

end

/-!
# The global bound `|u| ≤ ‖F‖` for viscous classical terminal solutions

A viscous classical terminal solution with terminal datum bounded by a constant `c ≥ 0` is
bounded by `c` on the whole past closed cylinder.  This is the first of the two barriers of
(A.1) (the barrier `‖F‖`, i.e. the case `w(d) ≥ w(d_*)` of the `min`).
-/

/-- The viscous operator annihilates constants. -/
theorem viscousTransportedOperator_const {n} B
    b ε c (p : KineticPoint n) :
    viscousTransportedOperator B b ε (fun _ => c) p = 0 := by
  have h1 : kineticTimeDerivative (fun _ => c) p = 0 := by
    unfold kineticTimeDerivative
    simp
  have h2 : diffusedHessian (fun _ : KineticPoint n => c) p = 0 :=
    sliceHessian_const c p.position
  have h3 : kineticVelocityHessian (fun _ : KineticPoint n => c) p = 0 :=
    sliceHessian_const c p.velocity
  have h4 : kineticVelocityGradient (fun _ : KineticPoint n => c) p = 0 :=
    classicalGradient_const c p.velocity
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, h1, h2, h3, h4]
  simp [PDE.vecDot]

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
include hΩ hγ

/-- The negative of a viscous classical solution solves the problem with negated datum. -/
theorem IsClassicalViscousTerminalSolution.neg {B : FullKineticCoefficient n}
    {b} {ε τ} {F}
    {u} (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    IsClassicalViscousTerminalSolution Ω γ B b ε τ (-F) (fun q => -u q) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hu
  refine ⟨⟨C, hC0, fun p hp => by simpa using hC p hp⟩, hcont.neg, hsmooth.neg, ?_, ?_, ?_⟩
  · intro p hp
    have h := viscousTransportedOperator_const_mul (B := B) (b := b) (ε := ε) (-1)
      (IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
        ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ hp)
    have e : (-u ·) = fun q => (-1) * u q := by
      funext q
      ring
    rw [e, h, hop p hp]
    simp
  · intro p hp
    simp only [BoundedBorel.neg_apply]
    rw [hterm p hp]
  · intro p hp
    show -u p = 0
    rw [hlat p hp]
    simp

section
variable {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
  (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : PDE.Vec n → PDE.Vec n}
  (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
  {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
  (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) {c : ℝ}
include hlam hB hb hε0 hε1 hu

/-- A viscous classical solution with terminal datum at most `c ≥ 0` is at most `c`. -/
theorem classical_le_const (hc : 0 ≤ c)
    (hFc : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F (y, z) ≤ c) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u p ≤ c := by
  intro p₀ hp₀
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C₁, -, hC₁⟩ := hu.1
  have hp₀slab : p₀ ∈ movingClosedSlab Ω γ p₀.time τ := ⟨le_rfl, hp₀.1, hp₀.2⟩
  have hres := growth_comparison (a := p₀.time) (T := τ) (u := fun q => u q - c) hΩ hγ hlam
    hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀slab
  · linarith
  · refine ⟨C₁, fun p hp => ?_⟩
    have := hC₁ p (hslab _ hp)
    have := le_abs_self (u p)
    show u p - c ≤ C₁
    linarith
  · exact (hu.2.1.mono (hslab _)).sub continuousOn_const
  · intro p hp
    exact (hu.isSliceRegularAt hΩ hγ (hact _ hp)).sub (IsSliceRegularAt.const c p)
  · intro p hp
    rw [viscousTransportedOperator_sub (hu.isSliceRegularAt hΩ hγ (hact _ hp)) (IsSliceRegularAt.const c p),
      hu.2.2.2.1 p (hact _ hp), viscousTransportedOperator_const]
    simp
  · intro p hp hpT
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have e1 := hu.2.2.2.2.1 p hterm
    have := hFc p.position p.velocity hterm.2
    show u p - c ≤ 0
    linarith
  · intro p hp hfr
    show u p - c ≤ 0
    rw [hu.2.2.2.2.2 p ⟨hp.2.1, hfr⟩]
    linarith

/-- A viscous classical solution with terminal datum bounded by `c ≥ 0` is bounded by `c`. -/
theorem classical_abs_le_const
    (hFc : ∀ q, |F q| ≤ c) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ c := by
  have hc := le_trans (abs_nonneg _) (hFc 0)
  intro p hp
  have h1 := classical_le_const hΩ hγ hlam hB hb hε0 hε1 hu hc
    (fun y z _ => (le_abs_self _).trans (hFc (y, z))) p hp
  have h2 := classical_le_const hΩ hγ hlam hB hb hε0 hε1 (hu.neg hΩ hγ) hc
    (fun y z _ => by
      have := hFc (y, z)
      have := neg_abs_le (F (y, z))
      simp [BoundedBorel.neg_apply]
      linarith) p hp
  exact abs_le.mpr ⟨by linarith, h1⟩

end

end

/-!
# (A.1): the lateral and terminal barriers

For a viscous classical terminal solution `u_ε` on the moving ball `B_{r₀}` with smooth
compactly supported terminal datum `F`:

* `|u_ε| ≤ ‖F‖ min {1, w(d)/w(d_*)}`, where `d = r₀ - |y - γ(σ) - c|` is the distance to the
  lateral boundary;
* `|u_ε - F| ≤ (τ - σ) M_F` for `τ - σ ≤ d_*/(1 + L_γ)`.

The proof compares `u_ε` with the constant `‖F‖`, the collar supersolution
`‖F‖ w(d)/w(d_*)` (on each smooth piece of `γ`, `collar_chain`), and the terminal barriers
`F ± (τ - σ) M_F`.
-/

/-- In the collar, the terminal datum vanishes (the support of `F` is at distance at least
`2 d_*` from the terminal boundary). -/
theorem terminalDatum_eq_zero_of_collar {n} {c} {r₀ dstar} (hd : 0 < dstar)
    (hdr : dstar < r₀) {γ} {τ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hsupp : ∀ q ∈ tsupport F,
      2 * dstar ≤ r₀ - PDE.vecEuclideanNorm (q.1 - (γ τ + c)))
    {p} (hpt : p.time = τ) (hS : (r₀ - dstar) ^ 2 ≤ centreSq c γ p) :
    F (p.position, p.velocity) = 0 := by
  by_contra hne
  have h1 := hsupp _ (subset_tsupport _ (Function.mem_support.mpr hne))
  have h2 : r₀ - dstar ≤ PDE.vecEuclideanNorm (p.position - (γ τ + c)) := by
    have h3 : (r₀ - dstar) ^ 2 ≤ PDE.vecNormSq (p.position - (γ τ + c)) := by
      rw [← hpt]
      exact hS
    calc r₀ - dstar = Real.sqrt ((r₀ - dstar) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt h3
  linarith

section
variable {κ : ℝ} (hκ : 0 < κ) {s t : ℝ}
include hκ

/-- The profile `w` is strictly increasing. -/
theorem barrierW_strictMono (h : s < t) :
    barrierW κ s < barrierW κ t := by
  have : Real.exp (-κ * t) < Real.exp (-κ * s) := Real.exp_lt_exp.mpr (by nlinarith)
  exact div_lt_div_of_pos_right (by linarith) hκ

/-- Order reflection for the profile `w`. -/
theorem le_of_barrierW_le (h : barrierW κ s ≤ barrierW κ t) :
    s ≤ t := by
  by_contra hst
  exact absurd (barrierW_strictMono hκ (not_le.mp hst)) (not_lt.mpr h)

end

/-- The `σ`-independent extension `F(y, z)` of a smooth terminal datum is slice regular. -/
theorem isSliceRegularAt_terminalDatum {n} {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) p :
    IsSliceRegularAt (fun q => F (q.position, q.velocity)) p := by
  have h2 :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  refine ⟨?_, ?_, ?_⟩
  · exact differentiableAt_const (F (p.position, p.velocity))
  · fun_prop
  · fun_prop

/-!
# Finiteness of `M_F`

For a smooth compactly supported terminal datum `F`, coefficients with Loewner bounds and a
Lipschitz drift, the constant `M_F = sup_{0 ≤ ε ≤ 1} ‖L_ε F‖_∞` of (A.1) is
finite.  This removes the finiteness premise from `two_barriers_sup`.
-/

/-- Derivative of `x ↦ c x w` in the direction `v`, for a differentiable `c`. -/
theorem fderiv_clm_apply_const_eval {E F} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → E →L[ℝ] F} {x}
    (hc : DifferentiableAt ℝ c x) w v :
    fderiv ℝ (fun y => c y w) x v = fderiv ℝ c x v w := by
  have := (hc.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  rw [this]
  simp

section
variable {n : ℕ}

/-- The Hessian of the restriction of `F` along an affine embedding with derivative `J`. -/
theorem sliceHessian_comp_embed {F} (hF : ContDiff ℝ 2 F)
    {ι} (hιc : ContDiff ℝ 2 ι)
    {J : PDE.Vec n →L[ℝ] PDE.Vec n × PDE.Vec n} (hι : ∀ x, HasFDerivAt ι J x)
    x i j :
    sliceHessian (fun x' => F (ι x')) x i j =
      fderiv ℝ (fderiv ℝ F) (ι x) (J (PDE.basisVec i)) (J (PDE.basisVec j)) := by
  have hg : ContDiffAt ℝ 2 (fun x' => F (ι x')) x := (hF.comp hιc).contDiffAt
  rw [sliceHessian_apply_eq_sndFDeriv hg]
  have hfd : ∀ x', fderiv ℝ (fun x' => F (ι x')) x' = (fderiv ℝ F (ι x')).comp J := by
    intro x'
    exact (((hF.differentiable (by norm_num)) (ι x')).hasFDerivAt.comp x' (hι x')).fderiv
  rw [← fderiv_clm_apply_const_eval
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) (PDE.basisVec j) (PDE.basisVec i)]
  have hfun : (fun y => fderiv ℝ (fun x' => F (ι x')) y (PDE.basisVec j)) =
      fun y => fderiv ℝ F (ι y) (J (PDE.basisVec j)) := by
    funext y
    rw [hfd]
    rfl
  rw [hfun]
  have hF1 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (ι x)
  have hh : HasFDerivAt (fderiv ℝ F · (J (PDE.basisVec j)))
      (fderiv ℝ (fderiv ℝ F · (J (PDE.basisVec j))) (ι x)) (ι x) :=
    (hF1.clm_apply (differentiableAt_const _)).hasFDerivAt
  have := (hh.comp x (hι x)).fderiv
  rw [show (fun y => fderiv ℝ F (ι y) (J (PDE.basisVec j))) =
      (fderiv ℝ F · (J (PDE.basisVec j))) ∘ ι from rfl, this]
  simp [ContinuousLinearMap.comp_apply]
  rw [fderiv_clm_apply_const_eval hF1]

/-- Entries of a matrix with `0 ≤ A ≤ Λ I` are bounded by `Λ`. -/
theorem abs_apply_le_of_loewner {A} {Lam} (h0 : A.PosSemidef)
    (h1 : (Lam • (1 : PDE.Mat n) - A).PosSemidef) i j : |A i j| ≤ Lam := by
  have hsymm := fun k l => by
    simpa using h0.isHermitian.apply l k
  have hdiag : ∀ k, 0 ≤ A k k ∧ A k k ≤ Lam := by
    intro k
    have a0 := h0.dotProduct_mulVec_nonneg (PDE.basisVec k)
    have a1 := h1.dotProduct_mulVec_nonneg (PDE.basisVec k)
    simp [dotProduct, Matrix.mulVec, PDE.basisVec_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply] at a0 a1
    constructor <;> linarith
  have hpm : ∀ s, 0 ≤ A i i + s ^ 2 * A j j + 2 * s * A i j := by
    intro s
    have h := h0.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j s)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add,
      add_dotProduct, single_dotProduct, Pi.smul_apply, Matrix.col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    rw [hsymm j i] at h
    nlinarith [h]
  have hii := hdiag i
  have hjj := hdiag j
  rw [abs_le]
  constructor
  · have := hpm 1
    nlinarith
  · have := hpm (-1)
    nlinarith

/-- Coordinate basis vectors have sup-norm at most one. -/
theorem norm_basisVec_le i : ‖(PDE.basisVec i : PDE.Vec n)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [Real.norm_eq_abs, PDE.basisVec_apply]
  split_ifs <;> simp

/-- The embedded basis vector `(e_i, 0)` has norm at most one. -/
theorem norm_inl_basisVec_le i :
    ‖((PDE.basisVec i : PDE.Vec n), (0 : PDE.Vec n))‖ ≤ 1 := max_le (norm_basisVec_le i) (by simp)

/-- The embedded basis vector `(0, e_i)` has norm at most one. -/
theorem norm_inr_basisVec_le i :
    ‖((0 : PDE.Vec n), (PDE.basisVec i : PDE.Vec n))‖ ≤ 1 := max_le (by simp) (norm_basisVec_le i)

/-- The derivative of the embedding `z ↦ (y, z)`. -/
theorem hasFDerivAt_embedRight y z :
    HasFDerivAt (fun z' => (y, z'))
      ((0 : PDE.Vec n →L[ℝ] PDE.Vec n).prod (ContinuousLinearMap.id ℝ (PDE.Vec n))) z :=
  (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)

/-- The `z`-gradient is the partial Fréchet derivative. -/
theorem classicalGradient_velocity_eq {F}
    (hF : ContDiff ℝ 1 F) y z j :
    PDE.classicalGradient (fun z' => F (y, z')) z j =
      fderiv ℝ F (y, z) ((0 : PDE.Vec n), (PDE.basisVec j : PDE.Vec n)) := by
  rw [PDE.classicalGradient_apply]
  have e : fderiv ℝ (fun z' => F (y, z')) z = (fderiv ℝ F (y, z)).comp
      ((0 : PDE.Vec n →L[ℝ] PDE.Vec n).prod (ContinuousLinearMap.id ℝ (PDE.Vec n))) :=
        (((hF.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_embedRight y z)).fderiv)
  rw [e, ContinuousLinearMap.comp_apply]
  rfl

/-- The `z`-gradient is bounded by the first derivative bound. -/
theorem abs_classicalGradient_velocity_le {F}
    (hF : ContDiff ℝ 1 F) {K1} (hK1 : ∀ x, ‖fderiv ℝ F x‖ ≤ K1)
    (y z : PDE.Vec n) j :
    |PDE.classicalGradient (fun z' => F (y, z')) z j| ≤ K1 := by
  rw [PDE.classicalGradient_apply]
  have e : fderiv ℝ (fun z' => F (y, z')) z = (fderiv ℝ F (y, z)).comp
      ((0 : PDE.Vec n →L[ℝ] PDE.Vec n).prod (ContinuousLinearMap.id ℝ (PDE.Vec n))) :=
        (((hF.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_embedRight y z)).fderiv)
  rw [e, ContinuousLinearMap.comp_apply]
  have h := (fderiv ℝ F (y, z)).le_opNorm (0, (PDE.basisVec j))
  rw [Real.norm_eq_abs] at h
  have h2 := norm_inr_basisVec_le j
  have h3 := hK1 (y, z)
  have h5 := (ContinuousLinearMap.opNorm_nonneg _).trans h3
  calc _ ≤ _ := h
    _ ≤ K1 * 1 := by gcongr
    _ = K1 := by ring

/-- `M_F = sup_ε ‖L_ε F‖_∞` is finite for a smooth compactly supported `F`, for coefficients
with Loewner bounds and a Lipschitz drift. -/
theorem exists_terminalGenerator_bound {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcs : HasCompactSupport F)
    {lam Lam} (hlam : 0 < lam) {B}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb} {b}
    (hb : HasEuclideanLipschitzDrift Lb b) :
    ∃ M, ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ p,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M := by
  have hF2 :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hF1 :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨K1, hK1⟩ : ∃ K1, ∀ x, ‖fderiv ℝ F x‖ ≤ K1 :=
    (hF.continuous_fderiv (by simp)).bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨K2, hK2⟩ : ∃ K2, ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K2 :=
    ((hF.fderiv_right (m := 1) (by simp)).continuous_fderiv
      one_ne_zero).bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  have hK1nn := (ContinuousLinearMap.opNorm_nonneg _).trans (hK1 0)
  have hK2nn := (ContinuousLinearMap.opNorm_nonneg _).trans (hK2 0)
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.exists_norm_le
  set R' := max R 0 with hR'
  have hR'nn : 0 ≤ R' := le_max_right _ _
  set b0 := PDE.vecEuclideanNorm (b 0) with hb0
  set Bb := b0 + |Lb| * (Real.sqrt n * R') with hBb
  have hb0nn : 0 ≤ b0 := PDE.vecEuclideanNorm_nonneg _
  refine ⟨(n : ℝ) ^ 2 * |Lam| * K2 + n * Bb * K1 + n * K2, fun ε hε0 hε1 p => ?_⟩
  set Fe : KineticPoint n → ℝ := fun q => F (q.position, q.velocity) with hFe
  have htime : kineticTimeDerivative Fe p = 0 := by
    unfold kineticTimeDerivative
    simp [hFe]
  have hH : ∀ i j, |diffusedHessian Fe p i j| ≤ K2 := by
    intro i j
    rw [diffusedHessian_eq_sliceHessian]
    have hιc : ContDiff ℝ 2 (fun y' : PDE.Vec n => (y', p.3)) := contDiff_id.prodMk contDiff_const
    rw [sliceHessian_comp_embed hF2 hιc (fun x => ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p.3 x))) p.position i j]
    have h := (fderiv ℝ (fderiv ℝ (↑F)) (p.position, p.3)).le_opNorm₂
      ((PDE.basisVec i : PDE.Vec n), 0)
      ((PDE.basisVec j : PDE.Vec n), 0)
    rw [Real.norm_eq_abs] at h
    have h1 := norm_inl_basisVec_le i
    have h2 := norm_inl_basisVec_le j
    have h3 := hK2 (p.position, p.3)
    have h5 := (ContinuousLinearMap.opNorm_nonneg _).trans h3
    calc _ ≤ _ := h
      _ ≤ K2 * 1 * 1 := by
        gcongr
      _ = K2 := by ring
  have hHz : ∀ i j, |kineticVelocityHessian Fe p i j| ≤ K2 := by
    intro i j
    rw [kineticVelocityHessian_eq_sliceHessian]
    have hιc : ContDiff ℝ 2 (fun z' : PDE.Vec n => (p.2, z')) := contDiff_const.prodMk contDiff_id
    rw [sliceHessian_comp_embed hF2 hιc (hasFDerivAt_embedRight p.2) p.velocity i j]
    have h := (fderiv ℝ (fderiv ℝ (↑F)) (p.2, p.velocity)).le_opNorm₂
      (0, (PDE.basisVec i))
      (0, (PDE.basisVec j))
    rw [Real.norm_eq_abs] at h
    have h1 := norm_inr_basisVec_le i
    have h2 := norm_inr_basisVec_le j
    have h3 := hK2 (p.2, p.velocity)
    have h5 := (ContinuousLinearMap.opNorm_nonneg _).trans h3
    calc _ ≤ _ := h
      _ ≤ K2 * 1 * 1 := by
        gcongr
      _ = K2 := by ring
  have hc2 : |matrixContraction (B p.time p.position p.velocity) (diffusedHessian Fe p)| ≤
      (n : ℝ) ^ 2 * |Lam| * K2 := by
    unfold matrixContraction
    calc |∑ i, ∑ j, B p.time p.position p.velocity i j * diffusedHessian Fe p i j|
        ≤ ∑ i, |∑ j, B p.time p.position p.velocity i j * diffusedHessian Fe p i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Lam| * K2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
          rw [abs_mul]
          exact mul_le_mul ((fun i j =>
            (abs_apply_le_of_loewner (posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) (Matrix.le_iff.mp (hB _ _ _).2) i j).trans (le_abs_self _)) i j) (hH i j) (abs_nonneg _) (abs_nonneg _)
      _ = (n : ℝ) ^ 2 * |Lam| * K2 := by
          simp
          ring
  have hlap : |∑ i, kineticVelocityHessian Fe p i i| ≤ n * K2 := by
    calc |∑ i, kineticVelocityHessian Fe p i i| ≤ ∑ i, |kineticVelocityHessian Fe p i i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, K2 := Finset.sum_le_sum (fun i _ => hHz i i)
      _ = n * K2 := by simp
  have hdrift : |PDE.vecDot (b p.position) (kineticVelocityGradient Fe p)| ≤ n * Bb * K1 := by
    by_cases hmem : (p.position, p.velocity) ∈ tsupport F
    · have hyE : PDE.vecEuclideanNorm p.position ≤ Real.sqrt n * R' :=
        (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
          (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ((hR _ hmem).trans (le_max_left _ _))) (Real.sqrt_nonneg _))
      have hbj : ∀ j, |b p.position j| ≤ Bb := by
        intro j
        calc |b p.position j| ≤ PDE.vecEuclideanNorm (b p.position) :=
              PDE.abs_apply_le_vecEuclideanNorm _ _
          _ ≤ b0 + |Lb| * PDE.vecEuclideanNorm p.position :=
              vecEuclideanNorm_le_of_lipschitz hb _
          _ ≤ Bb := by
              rw [hBb]
              have := mul_le_mul_of_nonneg_left hyE (abs_nonneg Lb)
              linarith
      unfold PDE.vecDot
      calc |∑ j, b p.position j * kineticVelocityGradient Fe p j|
          ≤ ∑ j, |b p.position j * kineticVelocityGradient Fe p j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, Bb * K1 := Finset.sum_le_sum (fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hbj j) ((abs_classicalGradient_velocity_le hF1 hK1 _ _) j) (abs_nonneg _) (by positivity))
        _ = n * Bb * K1 := by simp; ring
    · have hz : fderiv ℝ F (p.position, p.velocity) = 0 := by
        by_contra hne
        exact hmem (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
      have hg0 : ∀ j, kineticVelocityGradient Fe p j = 0 := by
        intro j
        show PDE.classicalGradient (fun z' => F (p.position, z')) p.velocity j = 0
        rw [classicalGradient_velocity_eq hF1, hz]
        simp
      unfold PDE.vecDot
      simp only [hg0, mul_zero, Finset.sum_const_zero, abs_zero]
      positivity
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, htime]
  simp only [fullKineticCoefficientAt_apply, zero_add]
  have h1 := abs_le.mp hc2
  have h2 := abs_le.mp hdrift
  have h3 := abs_le.mp hlap
  have h4 : |ε * ∑ i, kineticVelocityHessian Fe p i i| ≤ n * K2 := by
    rw [abs_mul, abs_of_nonneg hε0]
    have : 0 ≤ n * K2 := by positivity
    calc ε * |∑ i, kineticVelocityHessian Fe p i i| ≤ 1 * (n * K2) :=
          mul_le_mul hε1 hlap (abs_nonneg _) zero_le_one
      _ = n * K2 := one_mul _
  have h5 := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]

end

end HypoellipticAleksandrov.KineticAleksandrov
