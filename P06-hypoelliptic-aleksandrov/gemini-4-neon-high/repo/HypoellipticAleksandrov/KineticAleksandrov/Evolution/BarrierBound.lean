module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Matrix
open Filter HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped MatrixOrder Topology

section
variable {n : ℕ}

/-- Continuity of the growth barrier. -/
theorem continuous_growthBarrier (C T : ℝ) : Continuous (growthBarrier (n := n) C T) := by
  unfold growthBarrier
  have := @continuous_radialSq n
  have h2 := @continuous_time n
  fun_prop

/-- Growth comparison on a closed region, for bounded-above functions. -/
theorem le_zero_of_viscous_nonneg_growth {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε Lam Lb : ℝ} {K D : Set (KineticPoint n)}
    {u : KineticPoint n → ℝ} {a T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hBLam : ∀ σ y z, B σ y z ≤ Lam • (1 : Mat n))
    (hb : ∀ y y', vecEuclideanNorm (b y - b y') ≤ Lb * vecEuclideanNorm (y - y'))
    (hK : IsClosed K) (hKt : ∀ p ∈ K, a ≤ p.time ∧ p.time ≤ T)
    (hfut : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ K)
    (hcont : ContinuousOn u K) (hbdd : ∃ M, ∀ p ∈ K, u p ≤ M)
    (hreg : ∀ p ∈ D, IsSliceRegularAt u p)
    (hB : ∀ p ∈ D, (B p.time p.position p.velocity).PosSemidef)
    (hsub : ∀ p ∈ D, 0 ≤ viscousTransportedOperator B b ε u p)
    (hbdry : ∀ p ∈ K, p ∉ D → u p ≤ 0) :
    ∀ p ∈ K, u p ≤ 0 := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, hC⟩ : ∃ C, C = growthConstant n Lam (vecEuclideanNorm (b 0)) Lb := ⟨_, rfl⟩
  have hCpos : 0 ≤ C := by
    rw [hC]
    unfold growthConstant
    have : 0 ≤ vecEuclideanNorm (b 0) := vecEuclideanNorm_nonneg _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hΦ : ∀ p : KineticPoint n, viscousTransportedOperator B b ε (growthBarrier C T) p ≤
      -growthBarrier C T p := by
    intro p
    rw [hC]
    exact viscousTransportedOperator_growthBarrier_le hε1 hBLam hb T p
  have hR2nn : ∀ (δ : ℝ) (p₀ : KineticPoint n),
      0 ≤ max (max M 0 / δ) (radialSq p₀) := fun δ p₀ =>
    le_trans (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)) (le_max_right _ _)
  have key : ∀ δ : ℝ, 0 < δ → ∀ p₀ ∈ K, u p₀ ≤ δ * growthBarrier C T p₀ := by
    intro δ hδ p₀ hp₀
    obtain ⟨R2, hR2⟩ : ∃ R2, R2 = max (max M 0 / δ) (radialSq p₀) := ⟨_, rfl⟩
    have hR2nn' := hR2 ▸ hR2nn δ p₀
    obtain ⟨R, hR⟩ : ∃ R, R = Real.sqrt R2 := ⟨_, rfl⟩
    have hRsq : R ^ 2 = R2 := by rw [hR]; exact Real.sq_sqrt hR2nn'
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
        ((continuous_const.mul (continuous_growthBarrier C T)).continuousOn)
    · intro p hp
      have h1 := hfut p hp.1
      have h2 :=
        (isOpen_lt continuous_radialSq continuous_const).mem_nhds hp.2
      filter_upwards [h1, h2] with q hq1 hq2 hqt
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
      · have hrad : ¬ radialSq p < R ^ 2 := fun h => hnot ⟨hpD, h⟩
        have heq := not_lt.mp hrad
        have hΦge := one_add_radialSq_le_growthBarrier hCpos (hKt p hp.1).2
        have hu := hM p hp.1
        have h1 :=
          mul_le_mul_of_nonneg_left hΦge hδ.le
        have h2 := mul_le_mul_of_nonneg_left heq hδ.le
        have h3 := le_max_left M 0
        show u p + (-δ) * growthBarrier C T p ≤ 0
        rw [hRsq] at h2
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
  rw [this] at h
  linarith

/-- Subtraction for the viscous operator at a slice-regular point. -/
theorem viscousTransportedOperator_sub {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε : ℝ} {u v : KineticPoint n → ℝ} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    viscousTransportedOperator B b ε (fun q => u q - v q) p =
      viscousTransportedOperator B b ε u p - viscousTransportedOperator B b ε v p := by
  have h : (fun q : KineticPoint n => u q - v q) = fun q => u q + (-1) * v q := by
    funext q
    ring
  rw [h, viscousTransportedOperator_add hu (hv.const_mul (-1)),
    viscousTransportedOperator_const_mul (-1) hv]
  ring

/-- A matrix coefficient with a positive lower Loewner bound is positive semidefinite. -/
theorem posSemidef_of_hasEverywhereLoewnerBounds {lam Lam : ℝ} (hlam : 0 ≤ lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    (σ : ℝ) (y z : Vec n) : (B σ y z).PosSemidef := by
  have h0 : (0 : Mat n) ≤ lam • (1 : Mat n) := by
    rw [nonneg_iff_posSemidef]
    exact PosSemidef.one.smul hlam
  exact nonneg_iff_posSemidef.mp (h0.trans (hB σ y z).1)

/-- The viscous classical terminal-solution predicate: `IsClassicalTerminalSolution` with
`L_ε = L + ε Δ_z` in the equation. -/
def IsClassicalViscousTerminalSolution
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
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
    (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)) (u : KineticPoint n → ℝ) :
    IsClassicalViscousTerminalSolution Ω γ B b 0 τ F u ↔
      IsClassicalTerminalSolution Ω γ B b τ F u := by
  unfold IsClassicalViscousTerminalSolution IsClassicalTerminalSolution
  simp

/-- The raw interior of the past moving cylinder is open. -/
theorem isOpen_evolutionPastInteriorRaw {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) (τ : ℝ) :
    IsOpen (evolutionPastInteriorRaw Ω γ τ) := by
  have h1 : IsOpen {q : ℝ × (Vec n × Vec n) | q.1 < τ} :=
    isOpen_lt continuous_fst continuous_const
  have hc : Continuous (fun q : ℝ × (Vec n × Vec n) => q.2.1 - γ q.1) :=
    (continuous_fst.comp continuous_snd).sub (hγ.comp continuous_fst)
  have h2 := hΩ.preimage hc
  have := h1.inter h2
  convert this using 1
  ext q
  simp only [evolutionPastInteriorRaw, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_movingDomain_iff]

/-- A viscous classical solution is slice regular at every point of the open cylinder. -/
theorem IsClassicalViscousTerminalSolution.isSliceRegularAt {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ)
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u)
    {p : KineticPoint n} (hp : p ∈ evolutionPastOpenCylinder Ω γ τ) :
    IsSliceRegularAt u p := by
  apply IsSliceRegularAt.of_contDiffAt
  have hmem : (p.time, p.position, p.velocity) ∈ evolutionPastInteriorRaw Ω γ τ := hp
  have hnhds := (isOpen_evolutionPastInteriorRaw hΩ hγ τ).mem_nhds hmem
  exact (hu.2.2.1.contDiffAt hnhds).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

/-- Proposition 2.1.  Maximum principle for `L_ε`, `ε ≥ 0`, on the bounded
truncation `{a ≤ σ ≤ T, y ∈ closure (γ(σ) + Ω), |y|² + |z|² ≤ R²}` of the moving cylinder:
a subsolution that is nonpositive on the terminal face, the lateral frontier and the
artificial boundary `|y|² + |z|² = R²` is nonpositive. -/
theorem bounded_comparison {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {b : Vec n → Vec n} {ε : ℝ} (hε : 0 ≤ ε) {a T R : ℝ} {u : KineticPoint n → ℝ}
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
  refine le_zero_of_viscous_nonneg_compact (B := B) (b := b) (ε := ε)
    (K := movingClosedSlab Ω γ a T ∩ {p | radialSq p ≤ R ^ 2})
    (D := movingActiveSlab Ω γ a T ∩ {p | radialSq p < R ^ 2}) (T := T) hε
    (isCompact_movingClosedSlab_inter hγ a T R) (fun p hp => hp.1.2.1) hcont
    (fun p hp => eventually_future_mem_truncated hΩ hγ hp) hreg
    (fun p _ => posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) hsub ?_
  intro p hp hnot
  rcases mem_boundary_of_truncated hΩ hp hnot with h | h | h
  · exact hterm p hp h
  · exact hlat p hp h
  · exact hart p hp h

/-- Proposition 2.1, Lyapunov part.  With the explicit constant
`C = 2 d (|Λ| + 1) + |b 0| + |L_b| + 1`, which depends only on `d`, `Λ`, `b 0` and `L_b`,
the function `Φ = exp (C (T - σ)) (1 + |y|² + |z|²)` satisfies `L_ε Φ ≤ -Φ` for every
`0 ≤ ε ≤ 1` and every terminal time `T`. -/
theorem exists_growthConstant {Lam Lb : ℝ} {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hLam : ∀ σ y z, B σ y z ≤ Lam • (1 : Mat n))
    (hb : HasEuclideanLipschitzDrift Lb b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ (T : ℝ) (p : KineticPoint n),
      viscousTransportedOperator B b ε (growthBarrier C T) p ≤ -growthBarrier C T p := by
  refine ⟨growthConstant n Lam (vecEuclideanNorm (b 0)) Lb, ?_, ?_⟩
  · unfold growthConstant
    have : 0 ≤ vecEuclideanNorm (b 0) := vecEuclideanNorm_nonneg _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  · intro ε _ hε1 T p
    exact viscousTransportedOperator_growthBarrier_le hε1 hLam hb T p

/-- Proposition 2.1, comparison part.  On the full moving cylinder
`{a ≤ σ ≤ T, y ∈ closure (γ(σ) + Ω)}` (all `z`), a function that is bounded (above),
continuous, slice regular and a subsolution of `L_ε` (`0 ≤ ε ≤ 1`) in the interior, and
nonpositive on the terminal face and the lateral frontier, is nonpositive. -/
theorem growth_comparison {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a T : ℝ} {u : KineticPoint n → ℝ}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab Ω γ a T, u p ≤ M)
    (hcont : ContinuousOn u (movingClosedSlab Ω γ a T))
    (hreg : ∀ p ∈ movingActiveSlab Ω γ a T, IsSliceRegularAt u p)
    (hsub : ∀ p ∈ movingActiveSlab Ω γ a T, 0 ≤ viscousTransportedOperator B b ε u p)
    (hterm : ∀ p ∈ movingClosedSlab Ω γ a T, p.time = T → u p ≤ 0)
    (hlat : ∀ p ∈ movingClosedSlab Ω γ a T,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0) :
    ∀ p ∈ movingClosedSlab Ω γ a T, u p ≤ 0 := by
  refine le_zero_of_viscous_nonneg_growth (B := B) (b := b) (ε := ε) (Lam := Lam) (Lb := Lb)
    (K := movingClosedSlab Ω γ a T) (D := movingActiveSlab Ω γ a T) hε0 hε1
    (fun σ y z => (hB σ y z).2)
    hb (isClosed_movingClosedSlab hγ a T) (fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun p hp => eventually_future_mem_movingClosedSlab hΩ hγ hp) hcont hbdd hreg
    (fun p _ => posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _) hsub ?_
  intro p hp hnot
  rcases mem_boundary_of_movingClosedSlab hΩ hp hnot with h | h
  · exact hterm p hp h
  · exact hlat p hp h

/-- Comparison of viscous classical terminal solutions: ordered terminal data give ordered
solutions on the whole past closed cylinder. -/
theorem classical_comparison {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
    {F₁ F₂ : BoundedBorel (EvolutionAmbientState n)} {u₁ u₂ : KineticPoint n → ℝ}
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
    have hr₁ := h₁.isSliceRegularAt hΩ hγ (hact _ hp)
    have hr₂ := h₂.isSliceRegularAt hΩ hγ (hact _ hp)
    rw [viscousTransportedOperator_sub hr₁ hr₂, h₁.2.2.2.1 p (hact _ hp),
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
theorem classical_unique {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u₁ u₂ : KineticPoint n → ℝ}
    (h₁ : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u₁)
    (h₂ : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u₂) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p = u₂ p := by
  intro p hp
  exact le_antisymm
    (classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₁ h₂ (fun _ _ _ => le_rfl) p hp)
    (classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₂ h₁ (fun _ _ _ => le_rfl) p hp)

/-- The viscous operator annihilates constants. -/
theorem viscousTransportedOperator_const (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε c : ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b ε (fun _ => c) p = 0 := by
  have h1 : kineticTimeDerivative (fun _ : KineticPoint n => c) p = 0 := by
    unfold kineticTimeDerivative
    simp
  have h2 : diffusedHessian (fun _ : KineticPoint n => c) p = 0 :=
    sliceHessian_const c p.position
  have h3 : kineticVelocityHessian (fun _ : KineticPoint n => c) p = 0 :=
    sliceHessian_const c p.velocity
  have h4 : kineticVelocityGradient (fun _ : KineticPoint n => c) p = 0 :=
    classicalGradient_const c p.velocity
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, h1, h2, h3, h4]
  simp [vecDot]

/-- The negative of a viscous classical solution solves the problem with negated datum. -/
theorem IsClassicalViscousTerminalSolution.neg {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    {u : KineticPoint n → ℝ} (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    IsClassicalViscousTerminalSolution Ω γ B b ε τ (-F) (fun q => -u q) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hu
  refine ⟨⟨C, hC0, fun p hp => by simpa using hC p hp⟩, hcont.neg, hsmooth.neg, ?_, ?_, ?_⟩
  · intro p hp
    have hreg := IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ hp
    have h := viscousTransportedOperator_const_mul (B := B) (b := b) (ε := ε) (-1) hreg
    have e : (fun q => -u q) = fun q => (-1 : ℝ) * u q := by
      funext q
      ring
    rw [e, h, hop p hp]
    simp
  · intro p hp
    simp
    rw [hterm p hp]
  · intro p hp
    show -u p = 0
    rw [hlat p hp]
    simp

/-- A viscous classical solution with terminal datum at most `c ≥ 0` is at most `c`. -/
theorem classical_le_const {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) {c : ℝ} (hc : 0 ≤ c)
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
  · have hres' : u p₀ - c ≤ 0 := hres
    linarith
  · refine ⟨C₁, fun p hp => ?_⟩
    have := hC₁ p (hslab _ hp)
    have := le_abs_self (u p)
    show u p - c ≤ C₁
    linarith
  · exact (hu.2.1.mono (hslab _)).sub continuousOn_const
  · intro p hp
    exact (hu.isSliceRegularAt hΩ hγ (hact _ hp)).sub (IsSliceRegularAt.const c p)
  · intro p hp
    have hr := hu.isSliceRegularAt hΩ hγ (hact _ hp)
    rw [viscousTransportedOperator_sub hr (IsSliceRegularAt.const c p),
      hu.2.2.2.1 p (hact _ hp), viscousTransportedOperator_const]
    simp
  · intro p hp hpT
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have e1 := hu.2.2.2.2.1 p hterm
    have := hFc p.position p.velocity hterm.2
    show u p - c ≤ 0
    linarith
  · intro p hp hfr
    have hlat : p ∈ evolutionLateralFrontier Ω γ τ := ⟨hp.2.1, hfr⟩
    show u p - c ≤ 0
    rw [hu.2.2.2.2.2 p hlat]
    linarith

/-- A viscous classical solution with terminal datum bounded by `c ≥ 0` is bounded by `c`. -/
theorem classical_abs_le_const {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) {c : ℝ}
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
      simp
      linarith) p hp
  have h2' := h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end

end HypoellipticAleksandrov.KineticAleksandrov
