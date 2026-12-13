module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonGrowth
import Mathlib.Tactic.Positivity

/-!
# Comparison with the growth barrier

The abstract form of Proposition 2.1: on a closed region of kinetic
points with bounded times, a function bounded above, continuous, slice regular on the
active part and a subsolution of `L_ε` there, is `≤ 0` as soon as it is `≤ 0` on the rest of
the region.  The proof compares `u - δ Φ` on bounded truncations and lets `δ ↓ 0`, using
the Lyapunov inequality `L_ε Φ ≤ -Φ`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set Matrix
open scoped Topology MatrixOrder

/-- Continuity of the growth barrier. -/
theorem continuous_growthBarrier {n} C T : Continuous (growthBarrier (n := n) C T) := by
  unfold growthBarrier
  have := @continuous_radialSq n
  have h2 := @continuous_time n
  fun_prop

/-- Growth comparison on a closed region, for bounded-above functions. -/
theorem le_zero_of_viscous_nonneg_growth {n} {B}
    {b} {ε Lam Lb : ℝ} {K D : Set (KineticPoint n)}
    {u} {a T} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hBLam : ∀ σ y z, B σ y z ≤ Lam • 1)
    (hb : ∀ y y', PDE.vecEuclideanNorm (b y - b y') ≤ Lb * PDE.vecEuclideanNorm (y - y'))
    (hK : IsClosed K) (hKt : ∀ p ∈ K, a ≤ p.time ∧ p.time ≤ T)
    (hfut : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ K)
    (hcont : ContinuousOn u K) (hbdd : ∃ M, ∀ p ∈ K, u p ≤ M)
    (hreg : ∀ p ∈ D, IsSliceRegularAt u p)
    (hB : ∀ p ∈ D, (B p.time p.position p.velocity).PosSemidef)
    (hsub : ∀ p ∈ D, 0 ≤ viscousTransportedOperator B b ε u p)
    (hbdry : ∀ p ∈ K, p ∉ D → u p ≤ 0) :
    ∀ p ∈ K, u p ≤ 0 := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, hC⟩ : ∃ C, C = growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb := ⟨_, rfl⟩
  have hCpos : 0 ≤ C := by
    rw [hC]
    unfold growthConstant
    have : 0 ≤ PDE.vecEuclideanNorm (b 0) := PDE.vecEuclideanNorm_nonneg _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hΦ : ∀ p, viscousTransportedOperator B b ε (growthBarrier C T) p ≤
      -growthBarrier C T p := by
    intro p
    rw [hC]
    exact viscousTransportedOperator_growthBarrier_le hε1 hBLam hb T p
  have hR2nn : ∀ δ (p₀ : KineticPoint n),
      0 ≤ max (max M 0 / δ) (radialSq p₀) := fun δ p₀ =>
    le_trans (add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)) (le_max_right _ _)
  have key : ∀ δ : ℝ, 0 < δ → ∀ p₀ ∈ K, u p₀ ≤ δ * growthBarrier C T p₀ := by
    intro δ hδ p₀ hp₀
    obtain ⟨R2, hR2⟩ : ∃ R2, R2 = max (max M 0 / δ) (radialSq p₀) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = Real.sqrt R2 := ⟨_, rfl⟩
    have hRsq : R ^ 2 = R2 := by simp [*]
    have hMR : max M 0 ≤ δ * R2 := by
      have : max M 0 / δ ≤ R2 := hR2 ▸ le_max_left _ _
      rw [div_le_iff₀ hδ] at this
      linarith
    have hp₀R : radialSq p₀ ≤ R ^ 2 := by rw [hRsq, hR2]; exact le_max_right _ _
    have hKR := isCompact_inter_radialSq hK hKt R
    have hw := le_zero_of_strict_viscous_compact (B := B) (b := b) (ε := ε)
      (K := K ∩ {p | radialSq p ≤ R ^ 2}) (D := D ∩ {p | radialSq p < R ^ 2})
      (w := fun q => u q + (-δ) * growthBarrier C T q) hε0 hKR ?_ ?_ ?_ ?_ ?_ ?_
    · have : u p₀ + (-δ) * growthBarrier C T p₀ ≤ 0 := hw p₀ ⟨hp₀, hp₀R⟩
      linarith
    · exact (hcont.mono inter_subset_left).add
        (continuous_const.mul (continuous_growthBarrier C T)).continuousOn
    · intro p hp
      filter_upwards [hfut p hp.1, (isOpen_lt continuous_radialSq continuous_const).mem_nhds hp.2] with q hq1 hq2 hqt
      exact ⟨hq1 hqt, hq2.le⟩
    · intro p hp
      exact (hreg p hp.1).add ((isSliceRegularAt_growthBarrier C T p).const_mul (-δ))
    · intro p hp
      exact hB p hp.1
    · intro p hp
      rw [viscousTransportedOperator_add (hreg p hp.1)
        ((isSliceRegularAt_growthBarrier C T p).const_mul (-δ)),
        viscousTransportedOperator_const_mul (-δ) (isSliceRegularAt_growthBarrier C T p)]
      have h1 := hsub p hp.1
      have h2 := hΦ p
      have h3 := growthBarrier_pos C T p
      nlinarith
    · intro p hp hnot
      by_cases hpD : p ∈ D
      · have hu := hM p hp.1
        have h1 :=
          mul_le_mul_of_nonneg_left (one_add_radialSq_le_growthBarrier hCpos (hKt p hp.1).2) hδ.le
        have h2 := mul_le_mul_of_nonneg_left
          (not_lt.mp (hnot ⟨hpD, ·⟩)) hδ.le
        have h3 := le_max_left M 0
        show u p + (-δ) * growthBarrier C T p ≤ 0
        nlinarith
      · have h1 := hbdry p hp.1 hpD
        have h3 := growthBarrier_pos C T p
        show u p + (-δ) * growthBarrier C T p ≤ 0
        nlinarith
  intro p₀ hp₀
  by_contra hneg'
  have hneg := not_le.mp hneg'
  have hΦpos := growthBarrier_pos C T p₀
  have hδ : 0 < u p₀ / (2 * growthBarrier C T p₀) := by positivity
  have h := key _ hδ p₀ hp₀
  have : u p₀ / (2 * growthBarrier C T p₀) * growthBarrier C T p₀ = u p₀ / 2 := by
    field_simp
  linarith

/-!
# Comparison for the viscous terminal problem

Statements for the comparison clauses of Proposition 2.1 and
Proposition 2.1 in the carriers of `EvolutionProblem`.  The viscous
terminal-solution predicate is the one of `IsClassicalTerminalSolution` with `L_ε`
in place of `L`; at `ε = 0` they coincide.

The comparison is carried out in absolute coordinates `(σ, y, z)` on the moving
cylinder `{y ∈ γ(σ) + Ω}`.  This is equivalent to the straightened formulation of the
source (`Y = y - γ(σ)` adds the drift `-γ'(σ) · ∇_Y`) but needs neither piecewise
regularity of `γ` nor any derivative of it: only continuity of `γ` enters.
-/

section
variable {n : ℕ}

/-- Subtraction for the viscous operator at a slice-regular point. -/
theorem viscousTransportedOperator_sub {B}
    {b} {ε} {u v} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    viscousTransportedOperator B b ε (fun q => u q - v q) p =
      viscousTransportedOperator B b ε u p - viscousTransportedOperator B b ε v p := by
  have h : (fun q => u q - v q) = fun q => u q + (-1) * v q := by
    funext q
    ring
  rw [h, viscousTransportedOperator_add hu (hv.const_mul (-1)),
    viscousTransportedOperator_const_mul (-1) hv]
  ring

/-- A matrix coefficient with a positive lower Loewner bound is positive semidefinite. -/
theorem posSemidef_of_hasEverywhereLoewnerBounds {lam Lam} (hlam : 0 ≤ lam)
    {B} (hB : HasEverywhereLoewnerBounds lam Lam B)
    σ (y z : PDE.Vec n) : (B σ y z).PosSemidef := by
  have h0 : 0 ≤ lam • (1 : PDE.Mat n) := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul hlam
  exact Matrix.nonneg_iff_posSemidef.mp (h0.trans (hB σ y z).1)

/-- The viscous classical terminal-solution predicate: `IsClassicalTerminalSolution` with
`L_ε = L + ε Δ_z` in the equation. -/
def IsClassicalViscousTerminalSolution
    (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
    (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (ε : ℝ)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (u : KineticPoint n → ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, abs (u p) ≤ C) ∧
    ContinuousOn u (evolutionPastClosedCylinder Ω γ τ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => u ⟨q.1, q.2.1, q.2.2⟩)
      (evolutionPastInteriorRaw Ω γ τ) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ τ,
      viscousTransportedOperator B b ε u p = 0) ∧
    (∀ p ∈ evolutionTerminalClosure Ω γ τ,
      u p = F (p.position, p.velocity)) ∧
    (∀ p ∈ evolutionLateralFrontier Ω γ τ, u p = 0)

/-- At `ε = 0` the viscous predicate is `IsClassicalTerminalSolution`. -/
theorem isClassicalViscousTerminalSolution_zero_iff
    Ω γ
    (B : FullKineticCoefficient n) b
    τ F u :
    IsClassicalViscousTerminalSolution Ω γ B b 0 τ F u ↔
      IsClassicalTerminalSolution Ω γ B b τ F u := by
  unfold IsClassicalViscousTerminalSolution IsClassicalTerminalSolution
  simp

section
variable {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
include hΩ hγ

/-- The raw interior of the past moving cylinder is open. -/
theorem isOpen_evolutionPastInteriorRaw τ :
    IsOpen (evolutionPastInteriorRaw Ω γ τ) := by
  have h1 : IsOpen {q : ℝ × (PDE.Vec n × PDE.Vec n) | q.1 < τ} :=
    isOpen_lt continuous_fst continuous_const
  have := h1.inter (hΩ.preimage ((continuous_fst.comp continuous_snd).sub (hγ.comp continuous_fst)))
  convert this using 1
  ext q
  simp [evolutionPastInteriorRaw, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage,
    mem_movingDomain_iff]

/-- A viscous classical solution is slice regular at every point of the open cylinder. -/
theorem IsClassicalViscousTerminalSolution.isSliceRegularAt
    {B} {b} {ε τ}
    {F} {u}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u)
    {p : KineticPoint n} (hp : p ∈ evolutionPastOpenCylinder Ω γ τ) :
    IsSliceRegularAt u p := by
  apply IsSliceRegularAt.of_contDiffAt
  exact (hu.2.2.1.contDiffAt ((isOpen_evolutionPastInteriorRaw hΩ hγ τ).mem_nhds hp)).of_le (WithTop.coe_le_coe.mpr le_top)

end

end

/-!
# Comparison lemmas for Proposition 2.1

* `bounded_comparison` realises Proposition 2.1: the maximum principle for
  `L_ε` (`0 ≤ ε`, including `ε = 0`) on bounded truncations of the moving cylinder.
* `exists_growthConstant` and `growth_comparison` realise Proposition 2.1:
  the Lyapunov function `Φ = exp (C (T - σ)) (1 + |y|² + |z|²)` with `L_ε Φ ≤ -Φ` for all
  `0 ≤ ε ≤ 1`, and comparison for functions that are bounded on the full moving cylinder.
* `classical_comparison` and `classical_unique` apply the growth comparison to viscous
  classical terminal solutions.

All statements are in absolute coordinates; see `ComparisonEvolution` for the relation to
the straightened formulation.
-/

section
variable {n : ℕ}

/-- Proposition 2.1.  Maximum principle for `L_ε`, `ε ≥ 0`, on the bounded
truncation `{a ≤ σ ≤ T, y ∈ closure (γ(σ) + Ω), |y|² + |z|² ≤ R²}` of the moving cylinder:
a subsolution that is nonpositive on the terminal face, the lateral frontier and the
artificial boundary `|y|² + |z|² = R²` is nonpositive. -/
theorem bounded_comparison {Ω} (hΩ : IsOpen Ω)
    {γ} (hγ : Continuous γ) {lam Lam} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {b} {ε} (hε : 0 ≤ ε) {a T R} {u}
    (hcont : ContinuousOn u (movingClosedSlab Ω γ a T ∩ {p | radialSq p ≤ R ^ 2}))
    (hreg : ∀ p ∈ movingActiveSlab Ω γ a T ∩ {p | radialSq p < R ^ 2}, IsSliceRegularAt u p)
    (hsub : ∀ p ∈ movingActiveSlab Ω γ a T ∩ {p | radialSq p < R ^ 2},
      0 ≤ viscousTransportedOperator B b ε u p)
    (hterm : ∀ p ∈ movingClosedSlab Ω γ a T ∩ {p | radialSq p ≤ R ^ 2}, p.time = T → u p ≤ 0)
    (hlat : ∀ p ∈ movingClosedSlab Ω γ a T ∩ {p | radialSq p ≤ R ^ 2},
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0)
    (hart : ∀ p ∈ movingClosedSlab Ω γ a T ∩ {p | radialSq p ≤ R ^ 2},
      radialSq p = R ^ 2 → u p ≤ 0) :
    ∀ p ∈ movingClosedSlab Ω γ a T ∩ {p | radialSq p ≤ R ^ 2}, u p ≤ 0 := by
  refine le_zero_of_viscous_nonneg_compact hε
    (isCompact_movingClosedSlab_inter hγ a T R) (fun p hp => hp.1.2.1) hcont
    (fun p hp => by
        obtain ⟨⟨hat, htb, hpm⟩, hr⟩ := hp
        filter_upwards [(isOpen_setOf_mem_movingDomain hΩ hγ).mem_nhds hpm, (isOpen_lt continuous_time continuous_const).mem_nhds htb, (isOpen_lt continuous_radialSq continuous_const).mem_nhds hr] with q hq1 hq2 hq3 hqt
        exact ⟨⟨hat.trans hqt, hq2.le, subset_closure hq1⟩, hq3.le⟩) hreg
    (fun p _ => posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) hsub ?_
  intro p hp hnot
  rcases (show p.time = T ∨ p.position ∈ frontier (movingDomain Ω γ p.time) ∨ radialSq p = R ^ 2 from by
      obtain ⟨⟨hat, htb, hpc⟩, hr⟩ := hp
      by_cases h1 : p.time < T
      · by_cases h2 : p.position ∈ movingDomain Ω γ p.time
        · right; right
          by_contra h3
          exact hnot ⟨⟨hat, h1, h2⟩, lt_of_le_of_ne hr h3⟩
        · right; left
          rw [(isOpen_movingDomain hΩ p.time).frontier_eq]
          exact ⟨hpc, h2⟩
      · left
        exact le_antisymm htb (not_lt.mp h1)) with h | h | h
  · exact hterm p hp h
  · exact hlat p hp h
  · exact hart p hp h

section
variable {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
  {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
  (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : PDE.Vec n → PDE.Vec n}
  (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
include hΩ hγ hlam hB hb hε0 hε1

/-- Proposition 2.1, comparison part.  On the full moving cylinder
`{a ≤ σ ≤ T, y ∈ closure (γ(σ) + Ω)}` (all `z`), a function that is bounded (above),
continuous, slice regular and a subsolution of `L_ε` (`0 ≤ ε ≤ 1`) in the interior, and
nonpositive on the terminal face and the lateral frontier, is nonpositive. -/
theorem growth_comparison {a T} {u}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab Ω γ a T, u p ≤ M)
    (hcont : ContinuousOn u (movingClosedSlab Ω γ a T))
    (hreg : ∀ p ∈ movingActiveSlab Ω γ a T, IsSliceRegularAt u p)
    (hsub : ∀ p ∈ movingActiveSlab Ω γ a T, 0 ≤ viscousTransportedOperator B b ε u p)
    (hterm : ∀ p ∈ movingClosedSlab Ω γ a T, p.time = T → u p ≤ 0)
    (hlat : ∀ p ∈ movingClosedSlab Ω γ a T,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0) :
    ∀ p ∈ movingClosedSlab Ω γ a T, u p ≤ 0 := by
  refine le_zero_of_viscous_nonneg_growth hε0 hε1
    (fun σ y z => (hB σ y z).2)
    hb (isClosed_movingClosedSlab hγ a T) (fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun p ↦ eventually_future_mem_movingClosedSlab hΩ hγ) hcont hbdd hreg
    (fun p _ => posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) hsub ?_
  intro p hp hnot
  rcases mem_boundary_of_movingClosedSlab hΩ hp hnot with h | h
  · exact hterm p hp h
  · exact hlat p hp h

/-- Comparison of viscous classical terminal solutions: ordered terminal data give ordered
solutions on the whole past closed cylinder. -/
theorem classical_comparison {τ}
    {F₁ F₂} {u₁ u₂}
    (h₁ : IsClassicalViscousTerminalSolution Ω γ B b ε τ F₁ u₁)
    (h₂ : IsClassicalViscousTerminalSolution Ω γ B b ε τ F₂ u₂)
    (hF : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F₁ (y, z) ≤ F₂ (y, z)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p ≤ u₂ p := by
  intro p₀ hp₀
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C₁, -, hC₁⟩ := h₁.1
  obtain ⟨C₂, -, hC₂⟩ := h₂.1
  have hp₀slab : p₀ ∈ movingClosedSlab Ω γ p₀.time τ := ⟨le_rfl, hp₀.1, hp₀.2⟩
  have hres := growth_comparison (a := p₀.time) (T := τ) (u := fun q => u₁ q - u₂ q) hΩ hγ hlam
    hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀slab
  · linarith
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have h1 := hC₁ p (hslab _ hp)
    have h2 := hC₂ p (hslab _ hp)
    have := le_abs_self (u₁ p)
    have := neg_abs_le (u₂ p)
    linarith
  · exact (h₁.2.1.mono (hslab _)).sub (h₂.2.1.mono (hslab _))
  · intro p hp
    exact (h₁.isSliceRegularAt hΩ hγ (hact _ hp)).sub (h₂.isSliceRegularAt hΩ hγ (hact _ hp))
  · intro p hp
    rw [viscousTransportedOperator_sub (h₁.isSliceRegularAt hΩ hγ (hact _ hp)) (h₂.isSliceRegularAt hΩ hγ (hact _ hp)), h₁.2.2.2.1 p (hact _ hp),
      h₂.2.2.2.1 p (hact _ hp)]
    simp
  · intro p hp hpT
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have := hF p.position p.velocity hterm.2
    have e1 := h₁.2.2.2.2.1 p hterm
    have e2 := h₂.2.2.2.2.1 p hterm
    show u₁ p - u₂ p ≤ 0
    linarith
  · intro p hp hfr
    have hlat : p ∈ evolutionLateralFrontier Ω γ τ := ⟨hp.2.1, hfr⟩
    show u₁ p - u₂ p ≤ 0
    rw [h₁.2.2.2.2.2 p hlat, h₂.2.2.2.2.2 p hlat]
    simp

/-- Uniqueness of viscous classical terminal solutions for equal terminal data. -/
theorem classical_unique {τ}
    {F} {u₁ u₂}
    (h₁ : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u₁)
    (h₂ : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u₂) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p = u₂ p :=
      fun p hp => le_antisymm
        (classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₁ h₂ (fun _ _ _ => le_rfl) p hp)
        (classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₂ h₁ (fun _ _ _ => le_rfl) p hp)

end

end

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The point value of the terminal evolution

Companion paper, Proposition 2.1 (kernels): at a fixed starting point the map
`F ↦ u(σ, y, z)` is well defined on smooth compactly supported terminal data.

The classical existence theorem (`exists_classical_terminalSolution`, proved elsewhere)
enters only through the premise `ClassicalTerminalExistence`, which is exactly its
conclusion; the premise is discharged by that theorem.

* `ClassicalTerminalExistence`: the classical existence statement as a `Prop`.
* `exists_unique_terminalValue`: existence from the premise and uniqueness by comparison.
* `terminalValue`: the unique value, chosen from the `∃!` statement.
* `terminalValue_spec`, `terminalValue_eq_of_solution`: the full characterization.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

/-- Premise stating the conclusion of
`exists_classical_terminalSolution` (classical terminal solution for every smooth compactly
supported terminal datum, with the global bound by every uniform bound on the datum, and
uniqueness on the past closed cylinder).  It supplies the existence half of the statement below and
is discharged by that theorem. -/
def ClassicalTerminalExistence {n : ℕ} (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
    (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) : Prop :=
  ∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
    IsSmoothCompactTerminalDatum Ω γ τ F →
    ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ C : ℝ, 0 ≤ C → (∀ q, |F q| ≤ C) →
        ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ))

section Outside

variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}
  {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} {τ : ℝ}

/-- Real multiples of classical terminal solutions solve the problem for the scaled data. -/
theorem IsClassicalTerminalSolution.smul (hΩ : IsOpen Ω) (hγ : Continuous γ) c
    {F} {u}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    IsClassicalTerminalSolution Ω γ B b τ (c • F) (fun q => c * u q) := by
  refine (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ (c • F) _).1 ?_
  obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ :=
    (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  refine ⟨⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun p hp => ?_⟩,
    continuousOn_const.mul hc, contDiffOn_const.mul hs, ?_, ?_, ?_⟩
  · rw [abs_mul]
    bound
  · intro p hp
    rw [viscousTransportedOperator_const_mul c (IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ hp), hop p hp]
    simp
  · intro p hp
    simp [*]
  · intro p hp
    show c * u p = 0
    rw [hl p hp]
    simp

/-- Two classical terminal solutions with the same datum agree on the past closed cylinder. -/
theorem IsClassicalTerminalSolution.eqOn_of_lam {lam Lam} (hΩ : IsOpen Ω)
    (hγ : Continuous γ) (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb} (hb : HasEuclideanLipschitzDrift Lb b)
    {F} {u v}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b τ F v) :
    EqOn u v (evolutionPastClosedCylinder Ω γ τ) := fun _ hp =>
  classical_unique hΩ hγ hlam hB hb le_rfl zero_le_one
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu)
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F v).2 hv) _ hp

/-- A fixed-time source state at an earlier time lies in the past closed cylinder. -/
theorem mk_mem_evolutionPastClosedCylinder {σ} (hστ : σ ≤ τ)
    (p : EvolutionState Ω γ σ) :
    ⟨σ, p.1.1, p.1.2⟩ ∈ evolutionPastClosedCylinder Ω γ τ :=
  ⟨hστ, subset_closure p.2.1⟩

end Outside

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

/-- The point value of the terminal evolution at the source state `p` is well defined:
there is exactly one real number which is the value at `(σ, p)` of some classical terminal
solution with datum `F`. -/
theorem exists_unique_terminalValue
    σ τ (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃! x, ∃ u,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      u ⟨σ, p.1.1, p.1.2⟩ = x := by
  obtain ⟨u, hu, -, -⟩ := hEx τ F hF
  refine ⟨u ⟨σ, p.1.1, p.1.2⟩, ⟨u, hu, rfl⟩, ?_⟩
  rintro x ⟨v, hv, rfl⟩
  exact IsClassicalTerminalSolution.eqOn_of_lam
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hlam hB_ell hb_lipschitz hv hu
    (mk_mem_evolutionPastClosedCylinder hστ p)

/-- The unique real value `S σ τ hστ p F hF` of the terminal evolution at the source
state `p`, chosen from the `∃!` statement `exists_unique_terminalValue`. -/
def terminalValue
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) : ℝ :=
  (exists_unique_terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF).choose

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The chosen value is the value of some classical terminal solution. -/
theorem terminalValue_spec
    σ τ hστ p
    F
    hF :
    ∃ u,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      u ⟨σ, p.1.1, p.1.2⟩ = S σ τ hστ p F hF :=
  (exists_unique_terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    σ τ hστ p F hF).choose_spec.1

/-- The chosen value equals the value of every classical terminal solution. -/
theorem terminalValue_eq_of_solution
    σ τ hστ p
    F
    hF
    u
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    S σ τ hστ p F hF = u ⟨σ, p.1.1, p.1.2⟩ :=
  ((exists_unique_terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    σ τ hστ p F hF).choose_spec.2 _ ⟨u, hu, rfl⟩).symm

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Linearity, positivity and bounds of the terminal point value

Consequences of the unique characterization of `terminalValue` for smooth compactly
supported data: the value is additive, homogeneous, nonnegative on nonnegative data, bounded
by every uniform bound of the datum, equal to the datum at equal times, and continuous in the
source state.  All proofs identify `terminalValue` with the value of a supplied classical
solution (`terminalValue_eq_of_solution`) and use comparison.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

section Outside

variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}
  {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} {τ : ℝ}

/-- Sums of smooth compactly supported terminal data are smooth compactly supported data. -/
theorem IsSmoothCompactTerminalDatum.add {F G}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hG : IsSmoothCompactTerminalDatum Ω γ τ G) :
    IsSmoothCompactTerminalDatum Ω γ τ (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1,
    (tsupport_add F G).trans (union_subset hF.2.2 hG.2.2)⟩

/-- Real multiples of smooth compactly supported terminal data are such data. -/
theorem IsSmoothCompactTerminalDatum.smul (c : ℝ) {F}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    IsSmoothCompactTerminalDatum Ω γ τ (c • F) :=
  ⟨contDiff_const.smul hF.1, hF.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => c) F).trans hF.2.2⟩

/-- Comparison of classical terminal solutions with ordered data. -/
theorem IsClassicalTerminalSolution.le_of_le {lam Lam} (hΩ : IsOpen Ω)
    (hγ : Continuous γ) (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb} (hb : HasEuclideanLipschitzDrift Lb b)
    {F₁ F₂} {u₁ u₂}
    (h₁ : IsClassicalTerminalSolution Ω γ B b τ F₁ u₁)
    (h₂ : IsClassicalTerminalSolution Ω γ B b τ F₂ u₂)
    (hF : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F₁ (y, z) ≤ F₂ (y, z)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p ≤ u₂ p :=
  classical_comparison hΩ hγ hlam hB hb le_rfl zero_le_one
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₁ u₁).2 h₁)
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₂ u₂).2 h₂) hF

end Outside

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal point value is additive in the datum. -/
theorem terminalValue_add
    σ τ hστ p
    F G
    hF hG :
    S σ τ hστ p (F + G) (hF.add hG) = S σ τ hστ p F hF + S σ τ hστ p G hG := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
  obtain ⟨v, hv, hv'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p G hG
  have add : IsClassicalTerminalSolution Ω γ B b τ (F + G) (fun q => u q + v q) := by
    refine (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ (F + G) _).1 ?_
    obtain ⟨⟨C₁, hC₁0, hC₁⟩, hc₁, hs₁, hop₁, ht₁, hl₁⟩ :=
      (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
    obtain ⟨⟨C₂, hC₂0, hC₂⟩, hc₂, hs₂, hop₂, ht₂, hl₂⟩ :=
      (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ G v).2 hv
    refine ⟨⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun p hp => ?_⟩, hc₁.add hc₂, hs₁.add hs₂, ?_, ?_, ?_⟩
    · grind
    · intro p hp
      rw [viscousTransportedOperator_add
        (IsClassicalViscousTerminalSolution.isSliceRegularAt (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1
          ⟨⟨C₁, hC₁0, hC₁⟩, hc₁, hs₁, hop₁, ht₁, hl₁⟩ hp) (IsClassicalViscousTerminalSolution.isSliceRegularAt (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1
        ⟨⟨C₂, hC₂0, hC₂⟩, hc₂, hs₂, hop₂, ht₂, hl₂⟩ hp), hop₁ p hp, hop₂ p hp]
      simp
    · intro p hp
      simp [*]
    · simp_all
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p (F + G)
    (hF.add hG) _ add]
  simp [hu', hv']

/-- The terminal point value is homogeneous in the datum. -/
theorem terminalValue_smul
    σ τ hστ p c
    F
    hF :
    S σ τ hστ p (c • F) (hF.smul c) = c * S σ τ hστ p F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p (c • F)
    (hF.smul c) _ (IsClassicalTerminalSolution.smul
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 c hu)]
  simp [hu']

/-- The terminal point value is nonnegative on nonnegative data. -/
theorem terminalValue_nonneg
    σ τ hστ p
    F
    hF (hpos : ∀ q, 0 ≤ F q) :
    0 ≤ S σ τ hστ p F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
  have hle := IsClassicalTerminalSolution.le_of_le (isOpen_of_isAdmissibleEvolutionDomain hΩ)
    hγ.1 hlam hB_ell hb_lipschitz
      (IsClassicalTerminalSolution.smul (isOpen_of_isAdmissibleEvolutionDomain hΩ)
        hγ.1 0 hu) hu (fun y z _ => by
      simpa using hpos (y, z)) _ (mk_mem_evolutionPastClosedCylinder hστ p)
  rw [← hu']
  simpa using hle

/-- The terminal point value is bounded by every uniform bound of the datum. -/
theorem abs_terminalValue_le
    σ τ hστ p
    F
    hF C (hC : 0 ≤ C)
    (hFC : ∀ q, |F q| ≤ C) :
    |S σ τ hστ p F hF| ≤ C := by
  obtain ⟨u, hu, hbd, -⟩ := hEx τ F hF
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF u hu]
  exact hbd C hC hFC _ (mk_mem_evolutionPastClosedCylinder hστ p)

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

/-!
# Weighted comparison of an intermediate trace with compact terminal data

The first solution may have a later terminal time. Only its restriction to the slab
ending at the intermediate time is used. The terminal error is propagated by the
explicit Euclidean growth barrier, without applying existence to noncompact data.
-/

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
  {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
  (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : PDE.Vec n → PDE.Vec n}
  (hb : HasEuclideanLipschitzDrift Lb b) {r τ δ : ℝ} (hrτ : r ≤ τ) (hδ : 0 ≤ δ)
  {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
  (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
  (hv : IsClassicalTerminalSolution Ω γ B b r G v)
include hΩ hγ hlam hB hb hrτ hδ hu hv

/-- A weighted terminal error between two classical solutions propagates to every
point of the earlier closed cylinder. The first solution may end at a later time. -/
theorem classical_intermediate_sub_le_growth
    (hterm : ∀ p ∈ evolutionTerminalClosure Ω γ r,
      u p - v p ≤ δ * (1 + radialSq p)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ r,
      u p - v p ≤ δ *
        growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) r p := by
  have hu' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hv' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b r G v).2 hv
  let cg := growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg r
  have hcg : 0 ≤ cg := by
    dsimp [cg, growthConstant]
    have := PDE.vecEuclideanNorm_nonneg (b 0)
    positivity
  have hΦpos (p : KineticPoint n) := (growthBarrier_pos cg r p).le
  have hΦop p :=
    viscousTransportedOperator_growthBarrier_le zero_le_one
      (fun t y z => (hB t y z).2) hb r p
  obtain ⟨C₁, _, hC₁⟩ := hu'.1
  obtain ⟨C₂, _, hC₂⟩ := hv'.1
  intro p₀ hp₀
  have hclosed p (hp : p ∈ movingClosedSlab Ω γ p₀.time r) :
      p ∈ evolutionPastClosedCylinder Ω γ r := ⟨hp.2.1, hp.2.2⟩
  have hlater p (hp : p ∈ movingClosedSlab Ω γ p₀.time r) :
      p ∈ evolutionPastClosedCylinder Ω γ τ := ⟨hp.2.1.trans hrτ, hp.2.2⟩
  have hopen p (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :
      p ∈ evolutionPastOpenCylinder Ω γ r := ⟨hp.2.1, hp.2.2⟩
  have hlateopen p (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :
      p ∈ evolutionPastOpenCylinder Ω γ τ := ⟨hp.2.1.trans_le hrτ, hp.2.2⟩
  have hureg p hp :=
    hu'.isSliceRegularAt hΩ hγ (hlateopen p hp)
  have hvreg p hp :=
    hv'.isSliceRegularAt hΩ hγ (hopen p hp)
  have hmax := growth_comparison hΩ hγ hlam hB hb (le_refl 0) zero_le_one
    (a := p₀.time) (T := r) (u := fun p => u p - v p - δ * Φ p)
    ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀.1, hp₀.2⟩
  · linarith only [hmax]
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    linarith only [(abs_le.mp (hC₁ p (hlater p hp))).2, (abs_le.mp (hC₂ p (hclosed p hp))).1, mul_nonneg hδ (hΦpos p)]
  · exact ((hu'.2.1.mono hlater).sub
      (hv'.2.1.mono hclosed)).sub
      (continuous_const.mul (continuous_growthBarrier cg r)).continuousOn
  · intro p hp
    exact ((hureg p hp).sub (hvreg p hp)).sub
      ((isSliceRegularAt_growthBarrier cg r p).const_mul δ)
  · intro p hp
    rw [viscousTransportedOperator_sub ((hureg p hp).sub (hvreg p hp))
        ((isSliceRegularAt_growthBarrier cg r p).const_mul δ),
      viscousTransportedOperator_sub (hureg p hp) (hvreg p hp),
      hu'.2.2.2.1 p (hlateopen p hp), hv'.2.2.2.1 p (hopen p hp),
      viscousTransportedOperator_const_mul δ (isSliceRegularAt_growthBarrier cg r p)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hδ
      ((hΦop p).trans (neg_nonpos.mpr (hΦpos p)))]
  · intro p hp ht
    linarith only [((hterm p ⟨ht, ht ▸ hp.2.2⟩).trans (mul_le_mul_of_nonneg_left (one_add_radialSq_le_growthBarrier hcg hp.2.1) hδ))]
  · intro p hp hfr
    rw [hu'.2.2.2.2.2 p ⟨hp.2.1.trans hrτ, hfr⟩,
      hv'.2.2.2.2.2 p ⟨hp.2.1, hfr⟩, sub_self]
    exact sub_nonpos.mpr (mul_nonneg hδ (hΦpos p))

/-- Absolute weighted terminal errors propagate under the same Euclidean growth barrier. -/
theorem classical_intermediate_abs_sub_le_growth
    (hterm : ∀ p ∈ evolutionTerminalClosure Ω γ r,
      |u p - v p| ≤ δ * (1 + radialSq p)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ r,
      |u p - v p| ≤ δ *
        growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) r p := by
  have hupper := classical_intermediate_sub_le_growth hΩ hγ hlam hB hb hrτ hδ hu hv
    (fun p hp => (le_abs_self _).trans (hterm p hp))
  have hlower := classical_intermediate_sub_le_growth hΩ hγ hlam hB hb hrτ hδ
    (hu.smul hΩ hγ (-1)) (hv.smul hΩ hγ (-1)) (fun p hp => by
      linarith only [(abs_le.mp (hterm p hp)).1])
  intro p hp
  exact abs_le.mpr ⟨by linarith only [hlower p hp], hupper p hp⟩

end

end HypoellipticAleksandrov.KineticAleksandrov
