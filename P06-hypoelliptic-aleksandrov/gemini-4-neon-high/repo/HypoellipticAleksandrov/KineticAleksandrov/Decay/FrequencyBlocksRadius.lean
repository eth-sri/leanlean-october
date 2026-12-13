module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Fourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.Cancellation
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlockFiber
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE

variable {d : ℕ}

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal MatrixOrder Topology
/-- Literal Section 3 notation: `TV`. -/
abbrev TV {d : ℕ} (ν : ComplexMeasure (Vec d)) : ℝ :=
  (ν.variation univ).toReal

section
variable {d : ℕ}

/-- Literal Section 3 notation: `stationary`. -/
def stationary : ℝ → Vec d := fun _ => 0

/-- Literal Section 3 notation: `SourceCase`. -/
def SourceCase (D : Set (Vec d)) (b : Vec d → Vec d)
    (m Lb : ℝ) : Prop :=
  (D = univ ∧ b = id ∧ m = 1 ∧ Lb = 1) ∨
  (∃ hd : d = 1, ∃ a c : ℝ, a < c ∧ hd ▸ D = oneDimensionalAxisBox a c)

/-- Literal Section 3 notation: `SourceSetting`. -/
def SourceSetting (lam Lam m Lb : ℝ) (D : Set (Vec d))
    (B : CoefficientField d) (b : Vec d → Vec d) : Prop :=
  IsSectionTwoCoefficient lam Lam B ∧ IsSmoothDrift b ∧
  0 < m ∧ m ≤ Lb ∧ HasTransportBounds m Lb b ∧ SourceCase D b m Lb

/-- Literal Section 3 notation: `movingQuery`. -/
def movingQuery {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) : EvolutionQuery Ω γ :=
  ⟨(σ, τ, v, z), hστ, hv, mem_univ z⟩

/-- Literal Section 3 notation: `scalarQuery`. -/
def scalarQuery {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) : ParabolicEvolutionQuery Ω γ :=
  ⟨(σ, τ, v), hστ, hv⟩

end

/-- Literal Section 3 notation: `P`. -/
abbrev P {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (q : ParabolicEvolutionQuery Ω γ) : Measure (Vec d) :=
  parabolicMarginalAmbientMeasure K hΩ q

/-- Literal Section 3 notation: `phaseCoordinate`. -/
def phaseCoordinate (ξ z0 : Vec d)
    (x : EvolutionAmbientState d) : ℝ := vecDot ξ (x.2 - z0)

/-- Literal Section 3 notation: `barrier`. -/
def barrier (N : ℕ) (s : ℝ) (Y : Vec d) : ℝ :=
  (max (1 - vecNormSq Y / s ^ 2) 0) ^ N

/-- Literal Section 3 notation: `Hess`. -/
abbrev Hess {d : ℕ} (f : Vec d → ℝ) (Y : Vec d) : Mat d :=
  scalarSpatialHessian (fun z : TimeVelocity d => f z.2) (0, Y)

/-- Literal Section 3 notation: `barrierC`. -/
def barrierC (d N : ℕ) (lam Lam : ℝ) : ℝ :=
  4 * N * (N - 1 : ℕ) * lam - 2 * N * d * Lam

/-- Literal Section 3 notation: `barrierRate`. -/
def barrierRate (d N : ℕ) (lam Lam s H : ℝ) : ℝ :=
  2 * N * d * Lam / s ^ 2 + (N : ℝ) ^ 2 * H ^ 2 / barrierC d N lam Lam

/-- `HasCurveSpeedOn H γ σ τ`: at every differentiable interior time the Euclidean speed of `γ`
is at most `H`.  (Corners are excluded.) -/
def HasCurveSpeedOn {d : ℕ} (H : ℝ) (γ : ℝ → Vec d) (σ τ : ℝ) : Prop :=
  ∀ r ∈ Ioo σ τ, DifferentiableAt ℝ γ r → vecEuclideanNorm (deriv γ r) ≤ H

/-- The source phase center `∫_σ^τ ξ · b(γ(r)) dr`. -/
def phaseCenter (ξ : Vec d) (b : Vec d → Vec d)
    (γ : ℝ → Vec d) (σ τ : ℝ) : ℝ :=
  ∫ r in σ..τ, vecDot ξ (b (γ r))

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

/-- The signed source phase comparison barrier. -/
def phaseBarrier (sgn : ℝ) (ξ z0 : Vec d)
    (b : Vec d → Vec d) (γ : ℝ → Vec d)
    (σ Lb ρ : ℝ) (p : KineticPoint d) : ℝ :=
  sgn * (vecDot ξ (p.velocity - z0) - phaseCenter ξ b γ σ p.time) -
    Lb * ρ * (p.time - σ)

/-- The source quadratic barrier controlling the transported infinity. -/
def infinityBarrier (η M τ : ℝ) (z0 : Vec d)
    (p : KineticPoint d) : ℝ :=
  η * (1 + vecNormSq (p.velocity - z0)) * Real.exp ((M + 1) * (τ - p.time))

/-- The query lift preserves the two times and both source coordinates. -/
@[simp]
theorem movingQuery_val {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d)
    (hv : v ∈ movingDomain Ω γ σ) :
    (movingQuery σ τ hστ v z hv).val = (σ, τ, v, z) := rfl
end

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
/-- Pi-separated phase factors are exact opposites. -/
theorem phaseFactor_add_eq_zero_of_sub_eq_pi {Φ1 Φ2 : ℝ}
    (hΦ : Φ2 - Φ1 = Real.pi) : phaseFactor Φ1 + phaseFactor Φ2 = 0 := by
  have he : Φ2 = Φ1 + Real.pi := by linarith only [hΦ]
  rw [he]
  unfold phaseFactor
  have hc : -Complex.I * ((Φ1 + Real.pi : ℝ) : ℂ) =
      -Complex.I * (Φ1 : ℂ) - Real.pi * Complex.I := by
    push_cast
    ring
  rw [hc, Complex.exp_sub_pi_mul_I]
  exact add_neg_cancel _

/-- The source interior cancellation estimate, with the retained mass floor discharged. -/
theorem block_interior_cancellation
    (ξ z0 : Vec d) (M F1 F2 : Measure (EvolutionAmbientState d))
    [IsFiniteMeasure M] [IsFiniteMeasure F1] [IsFiniteMeasure F2]
    (Θ : Measure (Vec d)) (m0 h q0 Φ1 Φ2 : ℝ)
    (hM : M.real univ ≤ 1) (hF : F1 + F2 ≤ M)
    (hΘ1 : F1.map Prod.fst = Θ) (hΘ2 : F2.map Prod.fst = Θ)
    (hmass : m0 * h * q0 / 2 ≤ Θ.real univ)
    (hΦ : Φ2 - Φ1 = Real.pi)
    (hs1 : ∀ᵐ x ∂F1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4)
    (hs2 : ∀ᵐ x ∂F2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4)
    (ν : ComplexMeasure (Vec d))
    (hν : IsPhaseProjection (phaseCoordinate ξ z0) M ν) :
    TV ν ≤ 1 - (3 / 2) * Θ.real univ ∧ TV ν ≤ 1 - (3 / 4) * m0 * h * q0 := by
  have hψ : Measurable (phaseCoordinate ξ z0) := by
    unfold phaseCoordinate vecDot
    fun_prop
  have he := totalVariation_toReal_le_of_cancellation hψ hF hΘ1 hΘ2
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (phaseFactor_add_eq_zero_of_sub_eq_pi hΦ) hs1 hs2 hν
  change TV ν ≤ _ at he
  constructor <;> linarith only [he, hM, hmass]
end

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

theorem blockRho_pos {Lb : ℝ} (hLb : 0 < Lb) : 0 < blockRho Lb := by
  unfold blockRho
  exact lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)

theorem blockRho_le_one (Lb : ℝ) : blockRho Lb ≤ 1 := min_le_left _ _

theorem blockRho_pow_three_le {Lb : ℝ} (hLb : 0 < Lb) :
    blockRho Lb ^ 3 ≤ 1 / (128 * Lb) := by
  have h128 : 0 < 128 * Lb := by positivity
  have h0 := (blockRho_pos hLb).le
  have hle : blockRho Lb ≤ (128 * Lb) ^ (-(1 / 3 : ℝ)) := min_le_right _ _
  calc blockRho Lb ^ 3 ≤ ((128 * Lb) ^ (-(1 / 3 : ℝ))) ^ 3 := pow_le_pow_left₀ h0 hle 3
    _ = (128 * Lb) ^ (-(1 / 3 : ℝ) * (3 : ℕ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h128.le]
    _ = 1 / (128 * Lb) := by
        rw [show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]

theorem blockEta_pos {m Lb : ℝ} (hm : 0 < m) (hLb : 0 < Lb) : 0 < blockEta m Lb := by
  unfold blockEta
  have hL0 := blockL0_pos hm
  exact lt_min (by have := blockRho_pos hLb; positivity) (by positivity)

theorem blockEta_le_rho_div_four (m Lb : ℝ) : blockEta m Lb ≤ blockRho Lb / 4 :=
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
  have h8 : 0 < 8 * Lb * blockL0 m := by positivity
  calc Lb * blockEta m Lb * blockL0 m = (blockEta m Lb) * (Lb * blockL0 m) := by ring
    _ ≤ 1 / (8 * Lb * blockL0 m) * (Lb * blockL0 m) :=
        mul_le_mul_of_nonneg_right hη (by positivity)
    _ = 1 / 8 := by field_simp

end

theorem sixteen_Lb_mul_blockRho_pow_three_le {Lb : ℝ} (hLb : 0 < Lb) :
    16 * Lb * blockRho Lb ^ 3 ≤ 1 / 8 := by
  have h := blockRho_pow_three_le hLb
  calc 16 * Lb * blockRho Lb ^ 3 ≤ 16 * Lb * (1 / (128 * Lb)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / 8 := by field_simp; norm_num

/-- Proposition 3.9, (3.15), (3.16): positivity and the
smallness inequalities of the source block constants. -/
theorem block_parameters (Cstar h q0 m Lb : ℝ)
    (hC : 0 < Cstar) (hh : 0 < h) (hq : 0 < q0) (hm : 0 < m) (hmLb : m ≤ Lb) :
    0 < blockRho Lb ∧ blockRho Lb ≤ 1 ∧
    0 < blockEta m Lb ∧ blockEta m Lb ≤ blockRho Lb / 4 ∧
    blockEta m Lb < blockRho Lb ∧ blockEta m Lb ≤ 1 / 4 ∧
    0 < blockTime m Lb ∧ 0 < blockOuter Lb ∧ 0 < blockMass Cstar m Lb ∧
    Lb * blockEta m Lb * blockL0 m ≤ 1 / 8 ∧ 16 * Lb * blockRho Lb ^ 3 ≤ 1 / 8 ∧
    Lb * blockEta m Lb * blockL0 m + 16 * Lb * blockRho Lb ^ 3 ≤ 1 / 4 ∧
    0 < (3 / 4) * blockMass Cstar m Lb * h * q0 := by
  have hLb : 0 < Lb := hm.trans_le hmLb
  have hρ := blockRho_pos hLb
  have hmass : 0 < blockMass Cstar m Lb := Real.exp_pos _
  have h1 := Lb_mul_blockEta_mul_blockL0_le hm hLb
  have h2 := sixteen_Lb_mul_blockRho_pow_three_le hLb
  refine ⟨hρ, blockRho_le_one Lb, blockEta_pos hm hLb, blockEta_le_rho_div_four m Lb,
    blockEta_lt_rho hLb, blockEta_le_quarter, ?_, ?_, hmass, h1, h2, by linarith, ?_⟩
  · unfold blockTime; have := blockL0_pos hm; positivity
  · unfold blockOuter; positivity
  · positivity

section
open Set MeasureTheory
/-- Changing the transported base point splits the phase coordinate additively. -/
theorem phaseCoordinate_split (ξ z0 : Vec d)
    (x y : EvolutionAmbientState d) :
    phaseCoordinate ξ z0 x = phaseCoordinate ξ z0 y + phaseCoordinate ξ y.2 x := by
  unfold phaseCoordinate vecDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp
  ring

/-- Source and conditional continuation phase errors add under kernel integration. -/
theorem continuation_phase_support {α : Type*} [MeasurableSpace α]
    (sourceState : α → EvolutionAmbientState d) (hsource : Measurable sourceState)
    (ξ z0 : Vec d) (a c e1 e2 : ℝ)
    (R : Measure α) [IsFiniteMeasure R]
    (κ : ProbabilityTheory.Kernel α (EvolutionAmbientState d))
    (hR : ∀ᵐ p ∂R, |phaseCoordinate ξ z0 (sourceState p) - a| ≤ e1)
    (hκ : ∀ᵐ p ∂R, ∀ᵐ x ∂κ p, |phaseCoordinate ξ (sourceState p).2 x - c| ≤ e2)
    (E : Measure (EvolutionAmbientState d))
    (hE : ∀ A, MeasurableSet A → E A = ∫⁻ p, κ p A ∂R) :
    ∀ᵐ x ∂E, |phaseCoordinate ξ z0 x - (a + c)| ≤ e1 + e2 := by
  have hmeas : MeasurableSet {x : EvolutionAmbientState d |
      ¬ |phaseCoordinate ξ z0 x - (a + c)| ≤ e1 + e2} := by
    have hq : Continuous (fun x : EvolutionAmbientState d =>
        |phaseCoordinate ξ z0 x - (a + c)|) := by
      unfold phaseCoordinate vecDot
      fun_prop
    exact (isClosed_le hq continuous_const).measurableSet.compl
  apply ae_iff.mpr
  rw [hE _ hmeas]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hR, hκ] with p hp hk
  apply ae_iff.mp
  filter_upwards [hk] with x hx
  have he : phaseCoordinate ξ z0 x - (a + c) =
      (phaseCoordinate ξ z0 (sourceState p) - a) +
      (phaseCoordinate ξ (sourceState p).2 x - c) := by
    rw [phaseCoordinate_split ξ z0 x (sourceState p)]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hp hx)
end

/-- The floor estimate includes the zero-block case without a lower bound on duration. -/
theorem decay_floor_power {a x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a ^ Nat.floor x ≤ a ^ (x - 1) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge ha ha1
  have hf := Nat.lt_floor_add_one x
  linarith only [hf]

/-- The source real power is exactly its exponential with prefactor a inverse. -/
theorem decay_power_exponential {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (t N : ℝ) :
    a ^ (t * N / L - 1) = a⁻¹ * Real.exp (-(-Real.log a / L) * t * N) := by
  rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv, mul_comm _ a⁻¹,
    Real.rpow_def_of_pos ha]
  congr 2
  field_simp

/-- Block constants produce a prefactor at least one and a positive decay rate. -/
theorem decay_constants {δ L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) :
    1 ≤ (1 - δ)⁻¹ ∧ 0 < -Real.log (1 - δ) / L := by
  have ha := sub_pos.mpr hδ1
  constructor
  · exact (one_le_inv₀ ha).mpr (by linarith only [hδ])
  · exact div_pos (neg_pos.mpr (Real.log_neg ha (by linarith only [hδ]))) hL

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
section
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) stationary)

/-- A characterized Fourier measure at a whole-space query is the canonical Fourier kernel. -/
theorem iteration_projection_eq (σ τ : ℝ) (hστ : σ ≤ τ)
    (v ξ : Vec d) (q : EvolutionQuery (wholeSpace d) stationary)
    (hq : q.1 = (σ, τ, v, 0)) (ν : ComplexMeasure (Vec d))
    (hν : IsFourierProjection K q ξ ν) : ν = fourierKernel K σ τ hστ ξ v := by
  have he : q = wholeSpaceQuery σ τ hστ v 0 := Subtype.ext hq
  subst q
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans ((fourierKernel_spec K σ τ hστ ξ v E hE).symm)

/-- Each full block contributes its contraction; the leftover interval contributes at most one. -/
theorem fourier_natural_block_iteration
    (hcomp : K.HasComposition MeasurableSet.univ)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) stationary MeasurableSet.univ K)
    (ξ : Vec d) {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hstep : ∀ (s : ℝ) (v : Vec d),
      totalVariationNorm (fourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤
        ENNReal.ofReal c) (k : ℕ) (σ τ : ℝ) (hστ : σ ≤ τ)
    (hk : (k : ℝ) * T ≤ τ - σ) (v : Vec d) :
    totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤ ENNReal.ofReal c ^ k := by
  induction k generalizing σ τ v with
  | zero => simpa only [pow_zero] using fourierKernel_totalVariation_le_one K σ τ hστ ξ v
  | succ k ih =>
    let r := σ + T
    have hσr : σ ≤ r := le_add_of_nonneg_right hT.le
    have hrτ : r ≤ τ := by
      have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Nat.cast_succ] at hk
      nlinarith only [hk, hT, hn]
    have hremain : (k : ℝ) * T ≤ τ - r := by
      rw [Nat.cast_succ] at hk
      dsimp [r]
      linarith only [hk]
    have htail :=
      iSup_le fun w => ih r τ hrτ hremain w
    calc
      _ ≤ totalVariationNorm (fourierKernel K σ r hσr ξ v) *
          ⨆ w : Vec d, totalVariationNorm (fourierKernel K r τ hrτ ξ w) :=
        fourierKernel_totalVariation_composition K hcomp hcov σ r τ hσr hrτ ξ v
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal c ^ k := mul_le_mul' (hstep σ v) htail
      _ = ENNReal.ofReal c ^ (k + 1) := by rw [pow_succ, mul_comm]
end

end

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ProbabilityTheory MatrixOrder
/-- The terminal evolution statement (companion paper, Proposition 2.1). -/
def IterationEvolutionStatement : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n)
    (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n))
    (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n)
    (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω)
    (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b)
    (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b),
    ∃ P : TerminalOperatorFamily Ω γ,
      ∃ K : MovingFiberKernel Ω γ,
        (∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
          IsSmoothCompactTerminalDatum Ω γ τ F →
            ∃ u : KineticPoint n → ℝ,
              IsClassicalTerminalSolution Ω γ B b τ F u ∧
              (∀ (σ : ℝ) (hστ : σ ≤ τ)
                  (p : EvolutionState Ω γ σ),
                u ⟨σ, p.1.1, p.1.2⟩ =
                  P σ τ hστ (terminalStateDatum F) p) ∧
              (∀ v : KineticPoint n → ℝ,
                IsClassicalTerminalSolution Ω γ B b τ F v →
                  EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
        (∀ (σ : ℝ),
          P σ σ le_rfl =
            (LinearMap.id :
              BoundedBorel (EvolutionState Ω γ σ) →ₗ[ℝ]
                BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          0 ≤ f → 0 ≤ P σ τ hστ f) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ),
          P σ τ hστ (1 : BoundedBorel (EvolutionState Ω γ τ)) ≤
            (1 : BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
          P σ τ (hσr.trans hrτ) =
            (P σ r hσr).comp (P r τ hrτ)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          P σ τ hστ f p =
            ∫ q, f q ∂(K.fiberKernel
              (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
              σ τ hστ p)) ∧
        (∀ q : EvolutionQuery Ω γ,
          (K.master q).restrict (evolutionStateSet Ω γ q.1.2.1) =
            K.master q) ∧
        (∀ q : EvolutionQuery Ω γ, K.master q univ ≤ 1) ∧
        (∀ (E : Set (EvolutionAmbientState n))
            (hE : MeasurableSet E),
          Measurable (fun q : EvolutionQuery Ω γ => K.master q E)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ),
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
            σ τ hστ p univ ≤ 1) ∧
        MovingFiberKernel.HasEndpoint K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        MovingFiberKernel.HasComposition K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        (∀ (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z'),
          IsTranslationCovariantEvolution Ω γ
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K) ∧
        IsDomainMonotoneEvolution Ω γ B b K ∧
        HasParabolicMarginalBundle Ω γ
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K

/-- The unit-frequency block statement in case W (`D = ℝ^d`), Proposition 3.9.
It is `UnitBlockStatement` restricted to the whole-space domain. -/
def UnitBlockStatementW (d : ℕ) (hd : 1 ≤ d)
    (lam Lam m Lb : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) : Prop :=
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (D : Set (Vec d)) (B : CoefficientField d) (b : Vec d → Vec d),
        SourceSetting lam Lam m Lb D B b → D = univ →
      ∀ (hD : MeasurableSet D) (S : TerminalOperatorFamily D stationary)
        (K : MovingFiberKernel D stationary),
        RealizesTerminalEvolution D stationary hD (zIndependentCoefficient B) b S K →
        IsDomainMonotoneEvolution D stationary (zIndependentCoefficient B) b K →
        HasParabolicMarginalBundle D stationary hD (zIndependentCoefficient B) K →
        IsTranslationCovariantEvolution D stationary hD K →
      ∀ (ξ : Vec d), vecNormSq ξ = 1 →
      ∀ (σ : ℝ) (v : Vec d) (hv : v ∈ movingDomain D stationary σ)
        (hL : σ ≤ σ + L) (ν : ComplexMeasure (Vec d)),
        IsFourierProjection K (movingQuery σ (σ + L) hL v 0 hv) ξ ν → TV ν ≤ 1 - δ
end

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- The authorized evolution premise supplies all structural clauses on the given kernel. -/
theorem iteration_evolution_clauses (hEvol : IterationEvolutionStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (S : TerminalOperatorFamily (wholeSpace d) stationary)
    (K : MovingFiberKernel (wholeSpace d) stationary)
    (hreal : RealizesTerminalEvolution (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) S K) :
    IsDomainMonotoneEvolution (wholeSpace d) stationary
      (zIndependentCoefficient B) (identityDrift d) K ∧
    HasParabolicMarginalBundle (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) K ∧
    IsTranslationCovariantEvolution (wholeSpace d) stationary MeasurableSet.univ K := by
  obtain ⟨hBs, hBy, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  obtain ⟨P, K₀, hclass, hendpointP, hpos, hcontract, hcompP, hint,
    hsupp, hmass, hmeas, hfiber, hend, hcomp, hcov, hmono, hmargin⟩ :=
    hEvol d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl
      (wholeSpace d) stationary (zIndependentCoefficient B) (identityDrift d)
      (wholeSpace_admissible d) (zeroCurve_piecewiseC1 d) hBs hBy hBell
      (identityDrift_smooth d) (identityDrift_bounds d).1 (identityDrift_bounds d).2
  have hr₀ : RealizesTerminalEvolution (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) P K₀ :=
    ⟨hclass, hint, hend, hcomp⟩
  have hK := (terminalEvolution_unique (wholeSpace d) stationary (wholeSpace_admissible d)
    (zIndependentCoefficient B) (identityDrift d) S P K K₀ hreal hr₀).2
  subst K₀
  exact ⟨hmono, hmargin, hcov (fun _ _ _ _ => rfl)⟩
end

/-- A nonzero Euclidean frequency has strictly positive Euclidean norm. -/
theorem frequency_norm_pos {d : ℕ} {ξ : Vec d} (hξ : ξ ≠ 0) :
    0 < vecEuclideanNorm ξ :=
  lt_of_le_of_ne (vecEuclideanNorm_nonneg ξ)
    (Ne.symm (fun h => hξ (vecEuclideanNorm_eq_zero_iff.mp h)))

/-- The source radius gives the required block duration and a unit rescaled frequency. -/
theorem frequency_radius_identities {d : ℕ} {ξ : Vec d} (hξ : ξ ≠ 0) :
    let r := vecEuclideanNorm ξ ^ (-(1 / 3 : ℝ))
    0 < r ∧ r ^ 2 = vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ)) ∧
      vecNormSq (r ^ 3 • ξ) = 1 := by
  dsimp only
  let N := vecEuclideanNorm ξ
  have hN : 0 < N := frequency_norm_pos hξ
  have hr : 0 < N ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hN _
  have h2 : (N ^ (-(1 / 3 : ℝ))) ^ 2 = N ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have h3 : (N ^ (-(1 / 3 : ℝ))) ^ 3 = N⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num [Real.rpow_neg_one]
  refine ⟨hr, h2, ?_⟩
  rw [← vecEuclideanNorm_sq, vecEuclideanNorm_smul, h3,
    abs_of_pos (inv_pos.mpr hN)]
  rw [inv_mul_cancel₀ hN.ne']
  norm_num

end HypoellipticAleksandrov.KineticAleksandrov.Decay
