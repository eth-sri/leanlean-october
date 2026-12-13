module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Realization
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Tactic.FunProp

/-!
# Literal notation for the Section 3 source proofs

These definitions specify curves, query lifts, polynomial barriers, phases, and
block constants. They assert no PDE existence or analytic estimate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open Set MeasureTheory
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal MatrixOrder Topology

section
variable {d : ℕ}

/-- Literal Section 3 notation: `TV`. -/
abbrev TV (ν : ComplexMeasure (PDE.Vec d)) : ℝ :=
  (ν.variation univ).toReal

/-- Literal Section 3 notation: `stationary`. -/
def stationary : ℝ → PDE.Vec d := fun _ => 0

/-- Literal Section 3 notation: `SourceCase`. -/
def SourceCase (D : Set (PDE.Vec d)) (b : PDE.Vec d → PDE.Vec d)
    (m Lb : ℝ) : Prop :=
  (D = univ ∧ b = id ∧ m = 1 ∧ Lb = 1) ∨
  (∃ hd : d = 1, ∃ a c : ℝ, a < c ∧ hd ▸ D = PDE.oneDimensionalAxisBox a c)

/-- Literal Section 3 notation: `SourceSetting`. -/
def SourceSetting (lam Lam m Lb : ℝ) (D : Set (PDE.Vec d))
    (B : CoefficientField d) (b : PDE.Vec d → PDE.Vec d) : Prop :=
  IsSectionTwoCoefficient lam Lam B ∧ IsSmoothDrift b ∧
  0 < m ∧ m ≤ Lb ∧ HasTransportBounds m Lb b ∧ SourceCase D b m Lb

section
variable {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (σ τ : ℝ)

/-- Literal Section 3 notation: `movingQuery`. -/
def movingQuery (hστ : σ ≤ τ) (v z : PDE.Vec d)
    (hv : v ∈ movingDomain Ω γ σ) : EvolutionQuery Ω γ :=
  ⟨(σ, τ, v, z), hστ, hv, mem_univ z⟩

/-- Literal Section 3 notation: `scalarQuery`. -/
def scalarQuery (hστ : σ ≤ τ) (v : PDE.Vec d)
    (hv : v ∈ movingDomain Ω γ σ) : ParabolicEvolutionQuery Ω γ :=
  ⟨(σ, τ, v), hστ, hv⟩

end

/-- Literal Section 3 notation: `P`. -/
abbrev P
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (q : ParabolicEvolutionQuery Ω γ) : Measure (PDE.Vec d) :=
  parabolicMarginalAmbientMeasure K hΩ q

end

/-- Literal Section 3 notation: `phaseCoordinate`. -/
def phaseCoordinate (ξ z0 : PDE.Vec d)
    (x : EvolutionAmbientState d) : ℝ := PDE.vecDot ξ (x.2 - z0)

/-- Literal Section 3 notation: `barrier`. -/
def barrier (N : ℕ) (s : ℝ) (Y : PDE.Vec d) : ℝ :=
  (max (1 - PDE.vecNormSq Y / s ^ 2) 0) ^ N

/-- Literal Section 3 notation: `Hess`. -/
abbrev Hess (f : PDE.Vec d → ℝ) (Y : PDE.Vec d) : PDE.Mat d :=
  scalarSpatialHessian (fun z : TimeVelocity d => f z.2) (0, Y)

end

/-- Literal Section 3 notation: `barrierC`. -/
def barrierC (d N : ℕ) (lam Lam : ℝ) : ℝ :=
  4 * N * (N - 1 : ℕ) * lam - 2 * N * d * Lam

/-- Literal Section 3 notation: `barrierRate`. -/
def barrierRate (d N : ℕ) (lam Lam s H : ℝ) : ℝ :=
  2 * N * d * Lam / s ^ 2 + (N : ℝ) ^ 2 * H ^ 2 / barrierC d N lam Lam

section
variable {d : ℕ}

/-- `HasCurveSpeedOn H γ σ τ`: at every differentiable interior time the Euclidean speed of `γ`
is at most `H`.  (Corners are excluded.) -/
def HasCurveSpeedOn (H : ℝ) (γ : ℝ → PDE.Vec d) (σ τ : ℝ) : Prop :=
  ∀ r ∈ Ioo σ τ, DifferentiableAt ℝ γ r → PDE.vecEuclideanNorm (deriv γ r) ≤ H

/-- The source phase center `∫_σ^τ ξ · b(γ(r)) dr`. -/
def phaseCenter (ξ : PDE.Vec d) (b : PDE.Vec d → PDE.Vec d)
    (γ : ℝ → PDE.Vec d) (σ τ : ℝ) : ℝ :=
  ∫ r in σ..τ, PDE.vecDot ξ (b (γ r))

end

/-- The source tent profile `𝖿(t) = min {t, 1, L₀ - t}`. -/
def tent (L0 t : ℝ) : ℝ := min t (min 1 (L0 - t))

/-- The source duration `L₀ = 2 + 2π / m` of the two opposite tubes. -/
def blockL0 (m : ℝ) : ℝ := 2 + 2 * Real.pi / m

/-- The source radius `ρ = min {1, (128 L_b)^(-1/3)}`. -/
def blockRho (Lb : ℝ) : ℝ := min 1 ((128 * Lb) ^ (-(1 / 3 : ℝ)))

/-- The source tube radius `η = min {ρ / 4, 1 / (8 L_b L₀)}`. -/
def blockEta (m Lb : ℝ) : ℝ :=
  min (blockRho Lb / 4) (1 / (8 * Lb * blockL0 m))

/-- The source block length `L = L₀ + 4ρ²`. -/
def blockTime (m Lb : ℝ) : ℝ := blockL0 m + 4 * blockRho Lb ^ 2

/-- The source fitting radius `R_* = 1 + 4ρ`. -/
def blockOuter (Lb : ℝ) : ℝ := 1 + 4 * blockRho Lb

/-- The source retained mass `m₀ = exp (-C_* (η⁻² + 1/4) L₀)`. -/
def blockMass (Cstar m Lb : ℝ) : ℝ :=
  Real.exp (-Cstar * ((blockEta m Lb)⁻¹ ^ 2 + 1 / 4) * blockL0 m)

section
variable {d : ℕ}

/-- The signed source phase comparison barrier. -/
def phaseBarrier (sgn : ℝ) (ξ z0 : PDE.Vec d)
    (b : PDE.Vec d → PDE.Vec d) (γ : ℝ → PDE.Vec d)
    (σ Lb ρ : ℝ) (p : KineticPoint d) : ℝ :=
  sgn * (PDE.vecDot ξ (p.velocity - z0) - phaseCenter ξ b γ σ p.time) -
    Lb * ρ * (p.time - σ)

/-- The source quadratic barrier controlling the transported infinity. -/
def infinityBarrier (η M τ : ℝ) (z0 : PDE.Vec d)
    (p : KineticPoint d) : ℝ :=
  η * (1 + PDE.vecNormSq (p.velocity - z0)) * Real.exp ((M + 1) * (τ - p.time))

end

/-! # The exact floor and exponential estimates in the source decay iteration -/

/-- The floor estimate includes the zero-block case without a lower bound on duration. -/
theorem decay_floor_power {a x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a ^ Nat.floor x ≤ a ^ (x - 1) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge ha ha1
  linarith only [Nat.lt_floor_add_one x]

/-- The source real power is exactly its exponential with prefactor a inverse. -/
theorem decay_power_exponential {a L} (ha : 0 < a) (hL : 0 < L) t N :
    a ^ (t * N / L - 1) = a⁻¹ * Real.exp (-(-Real.log a / L) * t * N) := by
  rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv, mul_comm,
    Real.rpow_def_of_pos ha]
  congr 2
  field_simp

/-- Block constants produce a prefactor at least one and a positive decay rate. -/
theorem decay_constants {δ L} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) :
    1 ≤ (1 - δ)⁻¹ ∧ 0 < -Real.log (1 - δ) / L := by
  have ha := sub_pos.mpr hδ1
  constructor
  · bound
  · exact div_pos (neg_pos.mpr (Real.log_neg ha (by linarith only [hδ]))) hL

/-!
# Constants of the unit-frequency block

The literal source constants of the proof of the contraction at unit frequency
((3.15), (3.16)):

```
L₀ = 2 + 2π / m,   ρ = min {1, (128 L_b)^(-1/3)},   η = min {ρ / 4, 1 / (8 L_b L₀)},
L = L₀ + 4 ρ²,   R_* = 1 + 4ρ,   m₀ = exp (-C_* (η⁻² + 1/4) L₀).
```

`tent L₀ t = min {t, 1, L₀ - t}` is the source profile `𝖿`.  `block_parameters`
(Proposition 3.9) proves positivity and the three smallness inequalities used in
Steps 1-4 of the source proof.  The constants `C_*`, `h`, `q₀` are the previously obtained
source constants and enter only as positive reals.
-/

section
variable {m : ℝ} (hm : 0 < m)
include hm

theorem blockL0_pos : 0 < blockL0 m := by
  unfold blockL0
  have : 0 < 2 * Real.pi / m := by positivity
  linarith

theorem two_le_blockL0 : 2 ≤ blockL0 m := by
  unfold blockL0
  have : 0 < 2 * Real.pi / m := by positivity
  linarith

end

theorem blockRho_pos {Lb} (hLb : 0 < Lb) : 0 < blockRho Lb := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)

theorem blockRho_le_one Lb : blockRho Lb ≤ 1 := min_le_left _ _

theorem blockEta_pos {m Lb} (hm : 0 < m) (hLb : 0 < Lb) : 0 < blockEta m Lb := by
  have hL0 := blockL0_pos hm
  exact lt_min (by have := blockRho_pos hLb; positivity) (by positivity)

theorem blockEta_le_rho_div_four m Lb : blockEta m Lb ≤ blockRho Lb / 4 :=
  min_le_left _ _

section
variable {m Lb : ℝ}

theorem blockEta_lt_rho (hLb : 0 < Lb) :
    blockEta m Lb < blockRho Lb := by
  have := blockRho_pos hLb
  have := blockEta_le_rho_div_four m Lb
  linarith

theorem blockEta_le_quarter : blockEta m Lb ≤ 1 / 4 := by
  have := blockRho_le_one Lb
  have := blockEta_le_rho_div_four m Lb
  linarith

theorem Lb_mul_blockEta_mul_blockL0_le (hm : 0 < m) (hLb : 0 < Lb) :
    Lb * blockEta m Lb * blockL0 m ≤ 1 / 8 := by
  have hL0 := blockL0_pos hm
  have hη : blockEta m Lb ≤ 1 / (8 * Lb * blockL0 m) := min_le_right _ _
  calc Lb * blockEta m Lb * blockL0 m = blockEta m Lb * (Lb * blockL0 m) := by ring
    _ ≤ 1 / (8 * Lb * blockL0 m) * (Lb * blockL0 m) :=
        mul_le_mul_of_nonneg_right hη (by positivity)
    _ = 1 / 8 := by field_simp

end

theorem sixteen_Lb_mul_blockRho_pow_three_le {Lb} (hLb : 0 < Lb) :
    16 * Lb * blockRho Lb ^ 3 ≤ 1 / 8 := by
  have h : blockRho Lb ^ 3 ≤ 1 / (128 * Lb) := by
    have h128 : 0 < 128 * Lb := by positivity
    have h0 := (blockRho_pos hLb).le
    have hle : blockRho Lb ≤ (128 * Lb) ^ (-(1 / 3 : ℝ)) := min_le_right _ _
    calc blockRho Lb ^ 3 ≤ ((128 * Lb) ^ (-(1 / 3 : ℝ))) ^ 3 := pow_le_pow_left₀ h0 hle 3
      _ = (128 * Lb) ^ (-(1 / 3 : ℝ) * (3 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h128.le]
      _ = 1 / (128 * Lb) := by
          rw [show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  calc 16 * Lb * blockRho Lb ^ 3 ≤ 16 * Lb * (1 / (128 * Lb)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / 8 := by field_simp; norm_num

/-- Proposition 3.9, (3.15), (3.16): positivity and the
smallness inequalities of the source block constants. -/
theorem block_parameters Cstar h q0 m Lb
    (hC : 0 < Cstar) (hh : 0 < h) (hq : 0 < q0) (hm : 0 < m) (hmLb : m ≤ Lb) :
    0 < blockRho Lb ∧ blockRho Lb ≤ 1 ∧
    0 < blockEta m Lb ∧ blockEta m Lb ≤ blockRho Lb / 4 ∧
    blockEta m Lb < blockRho Lb ∧ blockEta m Lb ≤ 1 / 4 ∧
    0 < blockTime m Lb ∧ 0 < blockOuter Lb ∧ 0 < blockMass Cstar m Lb ∧
    Lb * blockEta m Lb * blockL0 m ≤ 1 / 8 ∧ 16 * Lb * blockRho Lb ^ 3 ≤ 1 / 8 ∧
    Lb * blockEta m Lb * blockL0 m + 16 * Lb * blockRho Lb ^ 3 ≤ 1 / 4 ∧
    0 < (3 / 4) * blockMass Cstar m Lb * h * q0 := by
  have hLb := hm.trans_le hmLb
  have hρ := blockRho_pos hLb
  have hmass : 0 < blockMass Cstar m Lb := Real.exp_pos _
  have h1 := Lb_mul_blockEta_mul_blockL0_le hm hLb
  have h2 := sixteen_Lb_mul_blockRho_pow_three_le hLb
  refine ⟨hρ, blockRho_le_one Lb, blockEta_pos hm hLb, blockEta_le_rho_div_four m Lb,
    blockEta_lt_rho hLb, blockEta_le_quarter, ?_, ?_, hmass, h1, h2, by linarith, ?_⟩
  · unfold blockTime; have := blockL0_pos hm; positivity
  · unfold blockOuter; positivity
  · positivity

end HypoellipticAleksandrov.KineticAleksandrov.Decay

/-!
# Phase projections of positive measures and their variation

Let `N` be a finite positive measure on `α × β` and `ψ : α × β → ℝ` a phase function.
The *phase projection* of `N` is the complex measure `ν` on `α` characterised on every
measurable `E` by `ν E = ∫_{E × β} exp (-i ψ) dN`.  (The Fourier projection of the
Doeblin--Fourier cancellation lemma is the case `ψ (w, z') = ξ · (z' - z₀)`.)

This file contains the two elementary variation estimates behind the cancellation lemma:

* `variation_le_map_fst_of_isPhaseProjection` (companion paper, (3.11)): the variation of
  the phase projection of `N` is bounded by the first marginal of `N`;
* `variation_sub_phaseFactor_smul_le` and `variation_add_le_of_phase_opposite` (companion paper,
  Lemma 3.7): if the mass of `F` is carried by `{|ψ - Φ| ≤ ε}`, the
  phase projection of `F` differs from `exp (-iΦ) • (F.map Prod.fst)` by variation at most
  `ε * F(α × β)`, and two such projections with opposite central phases and a common
  marginal add up to variation at most `2ε Θ`.

Complex measures are `MeasureTheory.ComplexMeasure`, and total variation is
`VectorMeasure.variation` (an `ℝ≥0∞`-valued measure).  No integrability is assumed
beyond finiteness of the positive measures, because the phase has modulus one.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open MeasureTheory Set
open scoped ENNReal

/-- The phase factor `exp (-i θ)` of a real phase `θ`. -/
def phaseFactor (θ : ℝ) : ℂ := Complex.exp (-Complex.I * (θ : ℂ))

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `ν` is the phase projection of `N` for the phase `ψ`: on every measurable `E`, `ν E` is
`∫_{E × univ} exp (-i ψ) dN`. -/
def IsPhaseProjection (ψ : α × β → ℝ) (N : Measure (α × β)) (ν : ComplexMeasure α) : Prop :=
  ∀ E : Set α, MeasurableSet E → ν E = ∫ x in E ×ˢ (univ : Set β), phaseFactor (ψ x) ∂N

theorem norm_phaseFactor θ : ‖phaseFactor θ‖ = 1 := by
  unfold phaseFactor
  rw [show -Complex.I * θ = (-θ : ℝ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The phase factor is a `1`-Lipschitz function of the phase. -/
theorem norm_phaseFactor_sub_le θ Φ : ‖phaseFactor θ - phaseFactor Φ‖ ≤ |θ - Φ| := by
  have h : phaseFactor θ - phaseFactor Φ =
      phaseFactor Φ * (Complex.exp (Complex.I * (-(θ - Φ) : ℝ)) - 1) := by
    unfold phaseFactor
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    · push_cast; ring
  rw [h, norm_mul, norm_phaseFactor, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(θ - Φ))
  rwa [norm_neg, Real.norm_eq_abs] at h2

theorem continuous_phaseFactor : Continuous phaseFactor := by
  unfold phaseFactor
  fun_prop

theorem integrable_phaseFactor_comp {ψ : α × β → ℝ} (hψ : Measurable ψ)
    (N : Measure (α × β)) [IsFiniteMeasure N] :
    Integrable (fun x => phaseFactor (ψ x)) N :=
  Integrable.of_bound (continuous_phaseFactor.measurable.comp hψ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => (norm_phaseFactor _).le)

section
variable {N : Measure (α × β)} {E : Set α} (hE : MeasurableSet E)
include hE

/-- The first marginal of a measure of a measurable set is the mass of its cylinder. -/
theorem map_fst_apply_eq :
    (N.map Prod.fst) E = N (E ×ˢ univ) := by
  rw [Measure.map_apply measurable_fst hE]
  congr 1
  ext x
  simp

/-- The real mass of a cylinder is the real mass of the first marginal. -/
theorem real_map_fst_apply_eq :
    (N.map Prod.fst).real E = N.real (E ×ˢ univ) := by
  simp [Measure.real, map_fst_apply_eq hE]

end

/-- Setwise phase-error estimate: if `F` is carried by `{|ψ - Φ| ≤ ε}` then on every
cylinder the phase integral differs from `exp (-iΦ)` times the mass by at most `ε` times
the mass. -/
theorem norm_integral_phase_sub_le {ψ} (hψ : Measurable ψ)
    {F : Measure (α × β)} [IsFiniteMeasure F] {Φ ε}
    (hsupp : ∀ᵐ x ∂F, |ψ x - Φ| ≤ ε) (S : Set (α × β)) :
    ‖(∫ x in S, phaseFactor (ψ x) ∂F) - phaseFactor Φ * (F.real S)‖ ≤ ε * F.real S := by
  have hconst : (∫ _ in S, phaseFactor Φ ∂F) = phaseFactor Φ * (F.real S) := by
    rw [setIntegral_const, Complex.real_smul, mul_comm]
  rw [← hconst, ← integral_sub (integrable_phaseFactor_comp hψ F).integrableOn (integrableOn_const (measure_lt_top F S).ne)]
  refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top F S) ?_
  filter_upwards [ae_restrict_of_ae hsupp] with x hx
  exact (norm_phaseFactor_sub_le _ _).trans hx

end HypoellipticAleksandrov.KineticAleksandrov.Decay

/-!
# Doeblin--Fourier cancellation (companion paper, Lemma 3.7)

Companion paper, Lemma 3.7.

Let `M`, `F₁`, `F₂` be finite positive measures on `α × β` (`α` plays the role of the
velocity carrier `D`, `β` of the transported variable `ℝᵈ`) with `F₁ + F₂ ≤ M` and
`F_i.map Prod.fst = Θ`.  Let `ψ : α × β → ℝ` be measurable (for the paper,
`ψ (w, z') = ξ · (z' - z₀)`), `0 ≤ ε < 1`, and `Φ₁ Φ₂` with
`exp (-iΦ₁) + exp (-iΦ₂) = 0`, with `F_i` carried by `{|ψ - Φ_i| ≤ ε}`.  If `ν` is the
phase projection of `M` (`IsPhaseProjection ψ M ν`, i.e. the complex measure
`E ↦ ∫_{E × β} exp (-iψ) dM`), then
`‖ν‖_TV ≤ M(α × β) - 2 (1 - ε) Θ(α)`.

The proof is the source's: the remainder `M - F₁ - F₂` contributes at most its mass
((3.11)), while the two phase projections cancel up to `2ε Θ`
(Lemma 3.7).  We prove the stronger domination
`ν.variation ≤ (M - (F₁ + F₂)).map Prod.fst + ofReal (2ε) • Θ` of variation measures.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section
variable {ψ : α × β → ℝ} (hψ : Measurable ψ) {M F₁ F₂ : Measure (α × β)} [IsFiniteMeasure M]
  [IsFiniteMeasure F₁] [IsFiniteMeasure F₂] (hF : F₁ + F₂ ≤ M)
include hψ hF

variable {Θ : Measure α} (hΘ₁ : F₁.map Prod.fst = Θ) (hΘ₂ : F₂.map Prod.fst = Θ) {Φ₁ Φ₂ ε : ℝ}
include hΘ₁ hΘ₂

variable (hε : 0 ≤ ε)
include hε

/-- **Doeblin--Fourier cancellation (Lemma 3.7), domination form.**  The variation measure
of the phase projection of `M` is dominated by the first marginal of the remainder
`M - (F₁ + F₂)` plus `2ε Θ`. -/
theorem variation_le_remainder_add_of_cancellation
    (hΦ : phaseFactor Φ₁ + phaseFactor Φ₂ = 0)
    (hsupp₁ : ∀ᵐ x ∂F₁, |ψ x - Φ₁| ≤ ε) (hsupp₂ : ∀ᵐ x ∂F₂, |ψ x - Φ₂| ≤ ε)
    {ν} (hν : IsPhaseProjection ψ M ν) :
    ν.variation ≤ (M - (F₁ + F₂)).map Prod.fst + ENNReal.ofReal (2 * ε) • Θ := by
  have : IsFiniteMeasure (M - (F₁ + F₂)) := isFiniteMeasure_of_le M Measure.sub_le
  have : IsFiniteMeasure Θ := hΘ₁ ▸ inferInstance
  refine VectorMeasure.variation_le_of_forall_enorm_le fun E hE => ?_
  have h : ‖ν E‖ ≤ (M - (F₁ + F₂)).real (E ×ˢ univ) + 2 * ε * Θ.real E := by
    set S : Set (α × β) := E ×ˢ univ with hS
    have h₁ := norm_integral_phase_sub_le hψ hsupp₁ S
    have h₂ := norm_integral_phase_sub_le hψ hsupp₂ S
    have hr₁ : F₁.real S = Θ.real E := by rw [← hΘ₁, real_map_fst_apply_eq hE]
    have hr₂ : F₂.real S = Θ.real E := by rw [← hΘ₂, real_map_fst_apply_eq hE]
    rw [hr₁] at h₁
    rw [hr₂] at h₂
    have hν' : ν E = (∫ x in S, phaseFactor (ψ x) ∂(M - (F₁ + F₂))) +
        ((∫ x in S, phaseFactor (ψ x) ∂F₁) - phaseFactor Φ₁ * (Θ.real E)) +
        ((∫ x in S, phaseFactor (ψ x) ∂F₂) - phaseFactor Φ₂ * (Θ.real E)) +
        (phaseFactor Φ₁ + phaseFactor Φ₂) * (Θ.real E) := by
      rw [hν E hE, show ∫ x in S, phaseFactor (ψ x) ∂M = ∫ x in S, phaseFactor (ψ x) ∂(M - (F₁ + F₂)) + ∫ x in S, phaseFactor (ψ x) ∂F₁ + ∫ x in S, phaseFactor (ψ x) ∂F₂ from by
          have : IsFiniteMeasure (M - (F₁ + F₂)) := isFiniteMeasure_of_le M Measure.sub_le
          have hM : M = M - (F₁ + F₂) + F₁ + F₂ := by
            rw [add_assoc, Measure.sub_add_cancel_of_le hF]
          have hi : ∀ (N : Measure (α × β)) [IsFiniteMeasure N],
              Integrable (fun x => phaseFactor (ψ x)) (N.restrict S) := fun N _ =>
            (integrable_phaseFactor_comp hψ N).restrict
          conv_lhs => rw [hM]
          rw [Measure.restrict_add, Measure.restrict_add,
            integral_add_measure ((hi _).add_measure (hi _)) (hi _),
            integral_add_measure (hi _) (hi _)]]
      ring
    rw [hΦ, zero_mul, add_zero] at hν'
    have hR := by
      let N := M - (F₁ + F₂)
      have := norm_setIntegral_le_of_norm_le_const_ae
        (f := fun x => phaseFactor (ψ x)) (measure_lt_top N S)
        (Filter.Eventually.of_forall fun x => (norm_phaseFactor _).le)
      simpa using this
    have : IsFiniteMeasure (M - (F₁ + F₂)) := isFiniteMeasure_of_le M Measure.sub_le
    rw [hν']
    calc _ ≤ ‖∫ x in S, phaseFactor (ψ x) ∂(M - (F₁ + F₂))‖ +
          ‖(∫ x in S, phaseFactor (ψ x) ∂F₁) - phaseFactor Φ₁ * (Θ.real E)‖ +
          ‖(∫ x in S, phaseFactor (ψ x) ∂F₂) - phaseFactor Φ₂ * (Θ.real E)‖ :=
          (norm_add₃_le).trans_eq rfl
      _ ≤ _ := by linarith
  rw [← real_map_fst_apply_eq hE] at h
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ← ofReal_norm]
  calc ENNReal.ofReal ‖ν E‖
      ≤ ENNReal.ofReal (((M - (F₁ + F₂)).map Prod.fst).real E +
        2 * ε * Θ.real E) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [Measure.real, Measure.real,
        ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Doeblin--Fourier cancellation (companion paper, Lemma 3.7).**  With the hypotheses of
Lemma Lemma 3.7 (the phase projection `ν` of `M` being the complex measure
`E ↦ ∫_{E × β} exp (-iψ) dM`):
`‖ν‖_TV ≤ M(α × β) - 2 (1 - ε) Θ(α)`. -/
theorem totalVariation_toReal_le_of_cancellation
    (hε₁ : ε < 1) (hΦ : phaseFactor Φ₁ + phaseFactor Φ₂ = 0)
    (hsupp₁ : ∀ᵐ x ∂F₁, |ψ x - Φ₁| ≤ ε) (hsupp₂ : ∀ᵐ x ∂F₂, |ψ x - Φ₂| ≤ ε)
    {ν} (hν : IsPhaseProjection ψ M ν) :
    (ν.variation univ).toReal ≤ M.real univ - 2 * (1 - ε) * Θ.real univ := by
  have : IsFiniteMeasure Θ := hΘ₁ ▸ inferInstance
  have h : ν.variation univ + ENNReal.ofReal (2 * (1 - ε)) * Θ univ ≤ M univ := by
    have h := variation_le_remainder_add_of_cancellation hψ hF hΘ₁ hΘ₂ hε hΦ hsupp₁ hsupp₂ hν
      univ
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    have hM : M univ = (M - (F₁ + F₂)) univ + Θ univ + Θ univ := by
      have h := congrArg (· univ) (Measure.sub_add_cancel_of_le hF)
      have hu : ∀ F : Measure (α × β), F.map Prod.fst = Θ → F univ = Θ univ := fun F hF' => by
        rw [← hF', Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      simp only [Measure.add_apply] at h
      rw [← h, hu F₁ hΘ₁, hu F₂ hΘ₂, add_assoc]
    calc ν.variation univ + ENNReal.ofReal (2 * (1 - ε)) * Θ univ
        ≤ (M - (F₁ + F₂)) univ + ENNReal.ofReal (2 * ε) * Θ univ +
          ENNReal.ofReal (2 * (1 - ε)) * Θ univ := by gcongr
      _ = (M - (F₁ + F₂)) univ + (ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * (1 - ε))) *
          Θ univ := by rw [add_assoc, add_mul]
      _ = (M - (F₁ + F₂)) univ + 2 * Θ univ := by
        rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
        have : 2 * ε + 2 * (1 - ε) = 2 := by ring
        rw [this]
        simp
      _ = M univ := by rw [hM, two_mul, add_assoc]
  have h2 := ENNReal.toReal_mono (measure_ne_top M univ) h
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top (measure_ne_top M univ) (le_self_add.trans h)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h2
  simp only [Measure.real] at h2 ⊢
  linarith

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open Set MeasureTheory
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

/-! # Interior unit-block cancellation at phase error one quarter -/

/-- The source interior cancellation estimate, with the retained mass floor discharged. -/
theorem block_interior_cancellation {d}
    ξ z0 (M F1 F2 : Measure (EvolutionAmbientState d))
    [IsFiniteMeasure M] [IsFiniteMeasure F1] [IsFiniteMeasure F2]
    Θ m0 h q0 Φ1 Φ2
    (hM : M.real univ ≤ 1) (hF : F1 + F2 ≤ M)
    (hΘ1 : F1.map Prod.fst = Θ) (hΘ2 : F2.map Prod.fst = Θ)
    (hmass : m0 * h * q0 / 2 ≤ Θ.real univ)
    (hΦ : Φ2 - Φ1 = Real.pi)
    (hs1 : ∀ᵐ x ∂F1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4)
    (hs2 : ∀ᵐ x ∂F2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4)
    ν
    (hν : IsPhaseProjection (phaseCoordinate ξ z0) M ν) :
    TV ν ≤ 1 - (3 / 2) * Θ.real univ ∧ TV ν ≤ 1 - (3 / 4) * m0 * h * q0 := by
  have he := totalVariation_toReal_le_of_cancellation (by
    unfold phaseCoordinate PDE.vecDot
    fun_prop) hF hΘ1 hΘ2
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (by
      have he : Φ2 = Φ1 + Real.pi := by linarith only [hΦ]
      rw [he]
      unfold phaseFactor
      have hc : -Complex.I * (Φ1 + Real.pi : ℝ) =
          -Complex.I * Φ1 - Real.pi * Complex.I := by
        push_cast
        ring
      rw [hc, Complex.exp_sub_pi_mul_I]
      simp) hs1 hs2 hν
  constructor <;> linarith only [he, hM, hmass]

end HypoellipticAleksandrov.KineticAleksandrov.Decay
