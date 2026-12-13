module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.CompositionTraceComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Positive extension of a sup-norm bounded functional from a dense probe space

Abstract extension principle used for Let `T : P → C_c(X, ℝ)` be a linear map with
uniformly dense range closed under squaring, and `s : P → ℝ` a linear functional which is
bounded by the sup norm of `T F` and nonnegative on nonnegative `T F`.  Then `s` factors
through a positive linear functional on `C_c(X, ℝ)` bounded by the sup norm; two sup-norm
bounded functionals agreeing on the range of `T` coincide.

There is no norm instance on `C_c(X, ℝ)` in Mathlib, so the sup norm enters through the
seminorm `ccSupSeminorm`, pulled back from `X →ᵇ ℝ`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open scoped CompactlySupported BoundedContinuousFunction
open CompactlySupportedContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of `C_c(X, ℝ)` into bounded continuous functions, as a linear map. -/
def ccToBcfLinear : C_c(X, ℝ) →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun f := f.toBoundedContinuousFunction
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- The sup norm of a compactly supported continuous function, as a seminorm. -/
def ccSupSeminorm : Seminorm ℝ C_c(X, ℝ) :=
  (normSeminorm ℝ (X →ᵇ ℝ)).comp ccToBcfLinear

/-- A compactly supported function is pointwise bounded by its sup seminorm. -/
theorem abs_apply_le_ccSupSeminorm f (x : X) : |f x| ≤ ccSupSeminorm f :=
  BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x

/-- The sup seminorm is nonnegative. -/
theorem ccSupSeminorm_nonneg (f : C_c(X, ℝ)) : 0 ≤ ccSupSeminorm f :=
  norm_nonneg f.toBoundedContinuousFunction

/-- Two functionals bounded by the sup norm and agreeing on a uniformly dense family agree. -/
theorem eq_of_bounded_of_dense {P : Type*} (T : P → C_c(X, ℝ))
    (ℓ₁ ℓ₂ : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (h₁ : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ₁ f| ≤ c)
    (h₂ : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ₂ f| ≤ c)
    (hagree : ∀ F, ℓ₁ (T F) = ℓ₂ (T F))
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε, 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε) :
    ℓ₁ = ℓ₂ := by
  refine LinearMap.ext fun f => ?_
  have key : ∀ ε, 0 < ε → |ℓ₁ f - ℓ₂ f| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨F, hF⟩ := hdense f ε hε
    have e₁ := h₁ (f - T F) ε hε.le (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, abs_sub_comm]; exact hF x)
    have e₂ := h₂ (f - T F) ε hε.le (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, abs_sub_comm]; exact hF x)
    have hsub : ℓ₁ f - ℓ₂ f = ℓ₁ (f - T F) - ℓ₂ (f - T F) := by
      rw [map_sub, map_sub, hagree]; ring
    rw [hsub]
    calc |ℓ₁ (f - T F) - ℓ₂ (f - T F)| ≤ |ℓ₁ (f - T F)| + |ℓ₂ (f - T F)| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have : |ℓ₁ f - ℓ₂ f| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 2) (half_pos hε)
    linarith
  have h0 := abs_nonpos_iff.mp this
  linarith

/-- Positive extension from a dense probe family closed under squaring. -/
theorem exists_positive_extension_of_dense {P} [AddCommGroup P] [Module ℝ P]
    (T : P →ₗ[ℝ] C_c(X, ℝ)) (s : P →ₗ[ℝ] ℝ)
    (hbd : ∀ F c, 0 ≤ c → (∀ x, |T F x| ≤ c) → |s F| ≤ c)
    (hpos : ∀ F, (∀ x, 0 ≤ T F x) → 0 ≤ s F)
    (hsq : ∀ F, ∃ G, T G = T F * T F)
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε, 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε) :
    ∃ ℓ : C_c(X, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ f| ≤ c) ∧ ∀ F, ℓ (T F) = s F := by
  have hker : LinearMap.ker T ≤ LinearMap.ker s := by
    intro F hF
    have hT : T F = 0 := hF
    have := hbd F 0 le_rfl (fun x => by simp [hT])
    exact abs_nonpos_iff.mp this
  let ℓ₀ :=
    ((LinearMap.ker T).liftQ s hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hℓ₀ : ∀ F, ℓ₀ ⟨T F, LinearMap.mem_range_self T F⟩ = s F := by
    intro F
    simp only [ℓ₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (LinearMap.range T) ℓ₀ (by
      rintro ⟨_, F, rfl⟩
      rw [hℓ₀]
      exact (le_abs_self _).trans
        (hbd F _ (ccSupSeminorm_nonneg _) (abs_apply_le_ccSupSeminorm _)))
  have hgT : ∀ F, g (T F) = s F := fun F => by
    rw [← hℓ₀]; exact hg ⟨T F, LinearMap.mem_range_self T F⟩
  have hgbd : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |g f| ≤ c := fun f c hc h =>
    (hgp f).trans ((BoundedContinuousFunction.norm_le hc).2 h)
  have hgpos : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ g f := by
    intro f hf
    let k := f.compLeft ⟨Real.sqrt, Real.continuous_sqrt⟩
    have hkk : ∀ x, k x * k x = f x := fun x => by
      rw [compLeft_apply (g := ⟨Real.sqrt, Real.continuous_sqrt⟩) (by simp) f]; exact Real.mul_self_sqrt (hf x)
    set M : ℝ := ccSupSeminorm k with hM
    have hM0 : 0 ≤ M := ccSupSeminorm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := min 1 (ε / (2 * M + 1)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    obtain ⟨F, hF⟩ := hdense k δ hδ0
    obtain ⟨G, hG⟩ := hsq F
    have hGx : ∀ x, T G x = T F x * T F x := fun x => by rw [hG]; rfl
    have hbound : ∀ x, |f x - T G x| ≤ δ * (2 * M + 1) := by
      intro x
      have h1 := hF x
      have h2 := abs_apply_le_ccSupSeminorm k x
      have h3 : |T F x + k x| ≤ 2 * M + 1 := by
        have : T F x + k x = T F x - k x + 2 * k x := by ring
        rw [this]
        calc |T F x - k x + 2 * k x| ≤ |T F x - k x| + |2 * k x| := abs_add_le _ _
          _ ≤ 2 * M + 1 := by
            rw [abs_mul]; norm_num; linarith
      have h4 : f x - T G x = (k x - T F x) * (k x + T F x) := by
        rw [hGx, ← hkk]; ring
      rw [h4, abs_mul, abs_sub_comm, add_comm]
      exact mul_le_mul h1 h3 (abs_nonneg _) hδ0.le
    have hgGp := hpos G (fun x => by rw [hGx]; exact mul_self_nonneg _)
    rw [← hgT] at hgGp
    have hsplit : g f = g (T G) + g (f - T G) := by simp
    have hneg := (neg_le_neg
      ((hgbd (f - T G) (δ * (2 * M + 1)) (by positivity) hbound).trans (by
        have : δ ≤ ε / (2 * M + 1) := min_le_right _ _
        calc δ * (2 * M + 1) ≤ ε / (2 * M + 1) * (2 * M + 1) :=
              mul_le_mul_of_nonneg_right this (by linarith)
          _ = ε := by field_simp))).trans (neg_abs_le _)
    linarith
  exact ⟨PositiveLinearMap.mk₀ g (fun f hf =>
    hgpos f (CompactlySupportedContinuousMap.le_def.1 hf)), hgbd, hgT⟩

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Smooth compactly supported terminal probes

The smooth compactly supported terminal data of an open moving fiber form a real vector
space `terminalProbeSubmodule` of functions on the ambient state.  Restriction to the fiber is
an injective linear map `terminalProbeCc` into `C_c(EvolutionState Ω γ τ, ℝ)` whose range is
closed under squaring and uniformly dense.  A probe vanishes off its fiber.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov Set
open scoped CompactlySupported ContDiff

variable {n : ℕ} (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (τ : ℝ)

/-- Smooth compactly supported functions on the ambient state with support in the terminal
fiber, as a real vector space of functions. -/
def terminalProbeSubmodule : Submodule ℝ (EvolutionAmbientState n → ℝ) where
  carrier := {F | ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
    tsupport F ⊆ evolutionStateSet Ω γ τ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun {F G} hF hG =>
    ⟨hF.1.add hG.1, hF.2.1.add hG.2.1,
      (tsupport_add F G).trans (union_subset hF.2.2 hG.2.2)⟩
  smul_mem' := fun c F hF =>
    ⟨contDiff_const.smul hF.1, hF.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) F).trans hF.2.2⟩

variable {Ω γ τ}

/-- A probe vanishes outside the terminal fiber. -/
theorem terminalProbe_apply_eq_zero (F : terminalProbeSubmodule Ω γ τ)
    {q} (hq : q ∉ evolutionStateSet Ω γ τ) : F.1 q = 0 := by
  by_contra h
  exact hq (F.2.2.2 (subset_tsupport _ h))

/-- The bounded Borel datum underlying a probe. -/
def terminalProbeDatum (F : terminalProbeSubmodule Ω γ τ) :
    BoundedBorel (EvolutionAmbientState n) :=
  ⟨F.1, F.2.1.continuous.measurable, by
    obtain ⟨C, hC⟩ := F.2.2.1.exists_bound_of_continuous F.2.1.continuous
    exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩⟩

/-- The datum of a probe is a smooth compactly supported terminal datum. -/
theorem terminalProbeDatum_isSmoothCompact (F : terminalProbeSubmodule Ω γ τ) :
    IsSmoothCompactTerminalDatum Ω γ τ (terminalProbeDatum F) := F.2

/-- Every smooth compactly supported terminal datum is the datum of a probe. -/
def terminalProbeOfDatum (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) : terminalProbeSubmodule Ω γ τ :=
  ⟨F.1, hF⟩

/-- The restriction of a smooth compactly supported function with support in `U` to the
subtype `U` has compact support. -/
theorem hasCompactSupport_comp_subtype_val {E} [TopologicalSpace E] {U}
    {F : E → ℝ} (hF : HasCompactSupport F) (hFU : tsupport F ⊆ U) :
    HasCompactSupport (fun x : U => F x) := by
  have hK : IsCompact ((Subtype.val : U → E) ⁻¹' tsupport F) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr hFU]
    exact hF
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal (fun x hx => subset_tsupport F hx)
    ((isClosed_tsupport F).preimage continuous_subtype_val)

/-- The restriction of a probe to the terminal fiber, as a compactly supported continuous
function on the open state fiber. -/
def terminalProbeCc (F : terminalProbeSubmodule Ω γ τ) :
    C_c(EvolutionState Ω γ τ, ℝ) where
  toFun x := F.1 x.1
  continuous_toFun := F.2.1.continuous.comp continuous_subtype_val
  hasCompactSupport' := hasCompactSupport_comp_subtype_val F.2.2.1 F.2.2.2

/-- Restriction of probes to the terminal fiber, as a linear map. -/
def terminalProbeCcLinear :
    terminalProbeSubmodule Ω γ τ →ₗ[ℝ] C_c(EvolutionState Ω γ τ, ℝ) where
  toFun := terminalProbeCc
  map_add' F G := by ext x; rfl
  map_smul' c F := by ext x; rfl

/-- A probe is bounded by `c` everywhere iff its restriction to the fiber is. -/
theorem terminalProbe_abs_le {F} {c} (hc : 0 ≤ c)
    (h : ∀ x : EvolutionState Ω γ τ, |terminalProbeCc F x| ≤ c) q :
    |F.1 q| ≤ c := by
  by_cases hq : q ∈ evolutionStateSet Ω γ τ
  · exact h ⟨q, hq⟩
  · rw [terminalProbe_apply_eq_zero F hq]; simpa using hc

/-- A probe is nonnegative everywhere iff its restriction to the fiber is. -/
theorem terminalProbe_nonneg {F}
    (h : ∀ x : EvolutionState Ω γ τ, 0 ≤ terminalProbeCc F x) q :
    0 ≤ F.1 q := by
  by_cases hq : q ∈ evolutionStateSet Ω γ τ
  · exact h ⟨q, hq⟩
  · rw [terminalProbe_apply_eq_zero F hq]

/-- Squares of probes are probes, and restrict to the pointwise square. -/
theorem exists_terminalProbe_sq F :
    ∃ G : terminalProbeSubmodule Ω γ τ,
      terminalProbeCcLinear G = terminalProbeCcLinear F * terminalProbeCcLinear F := by
  refine ⟨⟨F.1 * F.1, F.2.1.mul F.2.1, F.2.2.1.mul_left,
    (tsupport_mul_subset_left (f := F.1) (g := F.1)).trans F.2.2.2⟩, ?_⟩
  ext x
  rfl

/-- Smooth probes are uniformly dense among compactly supported continuous tests on the open
fiber (the terminal functional in the `C_c` form). -/
theorem exists_terminalProbe_close (hΩ : IsOpen Ω) (f : C_c(EvolutionState Ω γ τ, ℝ))
    ε (hε : 0 < ε) :
    ∃ F, ∀ x, |terminalProbeCcLinear F x - f x| ≤ ε := by
  obtain ⟨F, hF, hFf⟩ :
    ∃ F,
    IsSmoothCompactTerminalDatum Ω γ τ F ∧
    ∀ p, |F p.1 - f p| ≤ ε := by
    obtain ⟨φ, hφs, hφc, hφU, hφε⟩ := exists_smooth_compactSupport_close
      ((isOpen_movingDomain hΩ τ).prod isOpen_univ) f ε hε
    have hcont := hφs.continuous
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hcont
    refine ⟨⟨φ, hcont.measurable, ⟨max C 0, le_max_right _ _,
      fun x => (hC x).trans (le_max_left _ _)⟩⟩, ⟨hφs, hφc, hφU⟩, hφε⟩
  exact ⟨terminalProbeOfDatum F hF, hFf⟩

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The positive terminal functional on `C_c` of the open fiber

Companion paper, Proposition 2.1 (kernels): at a fixed starting point `F ↦ u(σ, v, z)` is a
positive functional on `C_c(Ω_τ × ℝᵈ)` of norm at most one.

The point value `terminalValue` is a linear functional on the space of smooth compactly
supported probes, bounded by the sup norm and nonnegative on nonnegative probes.  The abstract
extension principle of `TerminalFunctionalExtension` (Hahn–Banach plus an approximate square
root) extends it to a positive functional on `C_c`.  There is no norm instance on
`C_c(X, ℝ)` in Mathlib, so the norm bound `|ℓ f| ≤ ‖f‖` is stated in the equivalent form
`|ℓ f| ≤ c` whenever `0 ≤ c` and `|f x| ≤ c` for all `x`.

* `exists_unique_terminalFunctional`: the terminal functional.
* `terminalFunctional`: the unique functional, chosen from the `∃!` statement.
* `terminalFunctional_spec`, `terminalFunctional_eq_of_spec`: its characterization.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped CompactlySupported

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
local notation "S_add" => terminalValue_add n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "S_smul" => terminalValue_smul n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "S_nonneg" => terminalValue_nonneg n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "S_abs_le" => abs_terminalValue_le n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

section
variable (σ τ : ℝ)

/-- The terminal point value depends only on the datum, not on the smoothness proof or the
presentation of the datum. -/
theorem terminalValue_congr hστ p
    {F G} (h : F = G)
    hF hG :
    S σ τ hστ p F hF = S σ τ hστ p G hG := by
  subst h
  rfl

/-- The terminal point value as a linear functional on smooth compactly supported probes. -/
def terminalProbeValue (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    terminalProbeSubmodule Ω γ τ →ₗ[ℝ] ℝ where
  toFun F := S σ τ hστ p (terminalProbeDatum F) F.2
  map_add' F G := by
    refine (terminalValue_congr n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p
      (BoundedBorel.ext fun _ => rfl) (terminalProbeDatum_isSmoothCompact (F + G))
      ((terminalProbeDatum_isSmoothCompact F).add
        (terminalProbeDatum_isSmoothCompact G))).trans ?_
    exact S_add σ τ hστ p _ _ (terminalProbeDatum_isSmoothCompact F)
      (terminalProbeDatum_isSmoothCompact G)
  map_smul' c F := by
    refine (terminalValue_congr n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p
      (F := terminalProbeDatum (c • F)) (G := c • terminalProbeDatum F)
      (BoundedBorel.ext fun _ => rfl) (terminalProbeDatum_isSmoothCompact (c • F))
      ((terminalProbeDatum_isSmoothCompact F).smul c)).trans ?_
    exact S_smul σ τ hστ p c _ (terminalProbeDatum_isSmoothCompact F)

/-- For each source state, the terminal point value extends uniquely to a positive
linear functional on `C_c` of the open terminal fiber, bounded by the sup norm. -/
theorem exists_unique_terminalFunctional hστ p :
    ∃! ℓ : C_c(EvolutionState Ω γ τ, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) →
        |ℓ f| ≤ c) ∧
      ∀ F
        hF
        f,
        (∀ q, f q = F q.1) → ℓ f = S σ τ hστ p F hF := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  obtain ⟨ℓ, hbd, hℓ⟩ := exists_positive_extension_of_dense
    (terminalProbeCcLinear)
    (terminalProbeValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p)
    (fun F c hc h => S_abs_le σ τ hστ p _ (terminalProbeDatum_isSmoothCompact F) c hc
      (terminalProbe_abs_le hc h))
    (fun F h => S_nonneg σ τ hστ p _ (terminalProbeDatum_isSmoothCompact F)
      (terminalProbe_nonneg h))
    exists_terminalProbe_sq
    (fun f ε hε => exists_terminalProbe_close hΩo f ε hε)
  have hprobe : ∀ (F : BoundedBorel (EvolutionAmbientState n))
      (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (f : C_c(EvolutionState Ω γ τ, ℝ)),
      (∀ q, f q = F q.1) → ℓ f = S σ τ hστ p F hF := by
    intro F hF f hf
    have hfeq : f = terminalProbeCcLinear (terminalProbeOfDatum F hF) :=
      CompactlySupportedContinuousMap.ext hf
    rw [hfeq, hℓ]
    rfl
  refine ⟨ℓ, ⟨hbd, hprobe⟩, ?_⟩
  rintro ℓ' ⟨hbd', hprobe'⟩
  refine PositiveLinearMap.ext (LinearMap.congr_fun ?_)
  refine eq_of_bounded_of_dense (terminalProbeCcLinear (Ω := Ω) (γ := γ) (τ := τ))
    ℓ'.toLinearMap ℓ.toLinearMap hbd' hbd (fun F => ?_)
    (exists_terminalProbe_close hΩo)
  exact (hprobe' (terminalProbeDatum F) F.2 (terminalProbeCcLinear F) (fun q => rfl)).trans (hprobe (terminalProbeDatum F) F.2 (terminalProbeCcLinear F) (fun q => rfl)).symm

/-- The unique positive terminal functional at the source state `p`, chosen from the
`∃!` statement `exists_unique_terminalFunctional`. -/
def terminalFunctional (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    C_c(EvolutionState Ω γ τ, ℝ) →ₚ[ℝ] ℝ :=
  (exists_unique_terminalFunctional n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p).choose

/-- The chosen functional is sup-norm bounded and reproduces the point value on
every smooth compactly supported probe. -/
theorem terminalFunctional_spec hστ p :
    (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) →
      |terminalFunctional n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p f| ≤ c) ∧
      ∀ F
        hF
        f,
        (∀ q, f q = F q.1) →
          terminalFunctional n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
            hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p f =
            S σ τ hστ p F hF :=
  (exists_unique_terminalFunctional n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p).choose_spec.1

end

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The Riesz measure of a sup-norm bounded positive functional on an open fiber

Outside-context measure theory for On the open subtype `U` of the Euclidean ambient
state, a positive functional `ℓ` on `C_c(U, ℝ)` bounded by the sup norm has a Riesz measure of
total mass at most one.  Its push-forward to the ambient state is supported on `U`.  A
subprobability measure whose integrals against `C_c(U, ℝ)` are the values of `ℓ` is the Riesz
measure (regularity on the second countable locally compact space `U`).
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov MeasureTheory Set
open scoped CompactlySupported ENNReal

section Fiber

variable {n : ℕ} {U : Set (EvolutionAmbientState n)} [LocallyCompactSpace U]

/-- A subprobability measure with the integrals of the Riesz functional is the Riesz measure. -/
theorem eq_rieszMeasure_of_integral_eq ℓ
    μ' [IsFiniteMeasure μ'] (hint : ∀ f : C_c(U, ℝ), ∫ x, f x ∂μ' = ℓ f) :
    μ' = RealRMK.rieszMeasure ℓ :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f => by
    rw [hint, RealRMK.integral_rieszMeasure]

end Fiber

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The unique Riesz measure of the terminal evolution

Companion paper, Proposition 2.1 (kernels): the positive terminal functional is
represented, by `RealRMK.integral_rieszMeasure`, by a Borel measure on the open terminal fiber of
mass at most one; mapped into the ambient state it is the unique measure with
`μ univ ≤ 1`, supported on the fiber, whose integrals against smooth compactly supported probes
are the point values `terminalValue`.

* `exists_unique_terminalMeasure`: existence and uniqueness of the terminal measure.
* `terminalMeasure`: the unique measure, chosen from the `∃!` statement; `terminalMeasure_spec`.
* `terminalMeasure_eq_dirac`: at equal times the measure is the Dirac mass at the source.
* `comap_terminalMeasure_eq_rieszMeasure`: its fiber part is the Riesz measure of the terminal
  functional.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped CompactlySupported ENNReal

section Outside

variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n} {τ : ℝ}

section
variable (hΩ : IsOpen Ω)
include hΩ

/-- The open state fiber is locally compact. -/
theorem locallyCompactSpace_evolutionState :
    LocallyCompactSpace (EvolutionState Ω γ τ) :=
  ((isOpen_movingDomain hΩ τ).prod isOpen_univ).locallyCompactSpace

/-- The state fiber is measurable for an open base domain. -/
theorem measurableSet_evolutionStateSet_of_isOpen :
    MeasurableSet (evolutionStateSet Ω γ τ) :=
  ((isOpen_movingDomain hΩ τ).prod isOpen_univ).measurableSet

end

/-- The push-forward of a measure on a measurable subtype is supported on the subtype. -/
theorem map_subtype_val_restrict {α} [MeasurableSpace α] {U : Set α}
    (hU : MeasurableSet U) (ν : Measure U) :
    (ν.map Subtype.val).restrict U = ν.map Subtype.val := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.map_apply measurable_subtype_coe (hA.inter hU),
    Measure.map_apply measurable_subtype_coe hA]
  congr 1
  ext x
  simp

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
local notation "ℓ_" => terminalFunctional n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "ℓ_spec" => terminalFunctional_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

section
variable (σ τ : ℝ)

/-- The Riesz measure on the open terminal fiber of the terminal functional of the source
state `p` (the terminal functional and `RealRMK.rieszMeasure`). -/
def terminalFiberRieszMeasure (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    Measure (EvolutionState Ω γ τ) :=
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  RealRMK.rieszMeasure (ℓ_ σ τ hστ p)

/-- The Riesz measure of the terminal functional has mass at most one. -/
theorem terminalFiberRieszMeasure_univ_le_one hστ p :
    terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p univ ≤ 1 :=
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  show RealRMK.rieszMeasure (ℓ_ σ τ hστ p) univ ≤ 1 from by
      rw [(MeasureTheory.Measure.Regular.innerRegular).measure_eq_iSup isOpen_univ]
      refine iSup_le fun K => iSup_le fun _ => iSup_le fun hKc => ?_
      obtain ⟨f, hf1, hfc, -, hf01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hKc isOpen_univ (subset_univ K)
      let g : C_c((evolutionStateSet Ω γ τ), ℝ) := ⟨f, hfc⟩
      have hg : ∀ x, 0 ≤ g x := fun x => (hf01 x).1
      refine (RealRMK.rieszMeasure_le_of_eq_one (ℓ_ σ τ hστ p) hg hKc fun x hx => hf1 hx).trans ?_
      have hb := ((ℓ_spec σ τ hστ p).1) g 1 zero_le_one fun x => by
        rw [abs_of_nonneg (hg x)]; exact (hf01 x).2
      calc ENNReal.ofReal ((ℓ_ σ τ hστ p) g) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (le_of_abs_le hb)
        _ = 1 := ENNReal.ofReal_one

/-- The Riesz measure of the terminal functional is finite. -/
theorem isFiniteMeasure_terminalFiberRieszMeasure hστ p :
    IsFiniteMeasure (terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p) :=
  ⟨(terminalFiberRieszMeasure_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p).trans_lt
    ENNReal.one_lt_top⟩

/-- The integral of a `C_c` test against the Riesz measure is the value of the functional. -/
theorem integral_terminalFiberRieszMeasure hστ p f :
    ∫ x, f x ∂(terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p) =
      ℓ_ σ τ hστ p f :=
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  RealRMK.integral_rieszMeasure (ℓ_ σ τ hστ p) f

end

section
variable (q : EvolutionQuery Ω γ)

/-- The pushed-forward Riesz measure satisfies the characterization of the terminal measure. -/
theorem map_terminalFiberRieszMeasure_spec :
    let ν := terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩
    ν.map Subtype.val univ ≤ 1 ∧
      ((ν.map Subtype.val).restrict (evolutionStateSet Ω γ q.1.2.1) = ν.map Subtype.val) ∧
      ∀ (F : BoundedBorel (EvolutionAmbientState n))
        (hF : IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F),
        (∫ x, F x ∂(ν.map Subtype.val)) =
          S q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF := by
  intro ν
  have hmass := terminalFiberRieszMeasure_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb
    Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simpa using hmass
  · exact map_subtype_val_restrict (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ)) ν
  · intro F hF
    rw [integral_map measurable_subtype_coe.aemeasurable F.measurable.aestronglyMeasurable]
    have h1 := integral_terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩
      (terminalProbeCc (terminalProbeOfDatum F hF))
    refine h1.trans ((ℓ_spec q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).2 F hF _
      fun x => rfl)

/-- Uniqueness half of Every subprobability measure supported on the open fiber with the
probe integrals `terminalValue` is the pushed-forward Riesz measure. -/
theorem eq_map_terminalFiberRieszMeasure
    μ' (hmass : μ' univ ≤ 1)
    (hres : μ'.restrict (evolutionStateSet Ω γ q.1.2.1) = μ')
    (hint : ∀ F
      hF,
      (∫ x, F x ∂μ') = S q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF) :
    μ' = (terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).map Subtype.val := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := q.1.2.1) hΩo
  set ν' : Measure (EvolutionState Ω γ q.1.2.1) := Measure.comap Subtype.val μ' with hν'
  have hmap : ν'.map Subtype.val = μ' := by
    rw [hν', map_comap_subtype_coe (measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := q.1.2.1) hΩo), hres]
  have hmassν : ν' univ = μ' univ := by
    conv_rhs => rw [← hmap]
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simp
  have : IsFiniteMeasure ν' := ⟨by rw [hmassν]; exact hmass.trans_lt ENNReal.one_lt_top⟩
  have hreal : ν'.real univ ≤ 1 := by
    rw [Measure.real, hmassν]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)
  let Λ :=
    CompactlySupportedContinuousMap.integralPositiveLinearMap ν'
  have hΛbd : ∀ f (c : ℝ), 0 ≤ c → (∀ x, |f x| ≤ c) →
      |Λ f| ≤ c := by
    intro f c hc h
    have := norm_integral_le_of_norm_le_const (μ := ν') (f := fun x => f x) (C := c)
      (Filter.Eventually.of_forall fun x => h x)
    calc |Λ f| = ‖∫ x, f x ∂ν'‖ := rfl
      _ ≤ c * ν'.real univ := this
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hreal hc
      _ = c := mul_one c
  have hagree : ∀ F : terminalProbeSubmodule Ω γ q.1.2.1,
      Λ.toLinearMap (terminalProbeCcLinear F) =
        (ℓ_ q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).toLinearMap
          (terminalProbeCcLinear F) := by
    intro F
    have h1 : Λ (terminalProbeCcLinear F) = ∫ x, (terminalProbeDatum F) x ∂μ' := by
      rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
        (terminalProbeDatum F).measurable.aestronglyMeasurable]
      rfl
    have h2 := (ℓ_spec q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).2
      (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
      (terminalProbeCcLinear F) fun x => rfl
    exact h1.trans ((hint _ (terminalProbeDatum_isSmoothCompact F)).trans h2.symm)
  have hlin := eq_of_bounded_of_dense (terminalProbeCcLinear (Ω := Ω) (γ := γ) (τ := q.1.2.1))
    Λ.toLinearMap (ℓ_ q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).toLinearMap hΛbd
    (ℓ_spec q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).1 hagree
    (fun f ε hε => exists_terminalProbe_close hΩo f ε hε)
  have hν : ν' = terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ :=
    eq_rieszMeasure_of_integral_eq (ℓ_ q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩) ν'
      fun f => by
        have := LinearMap.congr_fun hlin f
        exact this
  rw [← hmap, hν]

/-- For every query there is exactly one subprobability measure on the ambient state,
supported on the open terminal fiber, whose integrals against smooth compactly supported probes
are the terminal point values. -/
theorem exists_unique_terminalMeasure :
    ∃! μq : Measure (EvolutionAmbientState n),
      μq univ ≤ 1 ∧ (μq.restrict (evolutionStateSet Ω γ q.1.2.1) = μq) ∧
      ∀ F
        hF,
        (∫ x, F x ∂μq) =
          S q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF :=
  ⟨_, map_terminalFiberRieszMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q,
    fun μ' h => eq_map_terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q μ' h.1 h.2.1 h.2.2⟩

end

/-- The terminal measure `μ q` of the query `q`, chosen from the `∃!` statement
`exists_unique_terminalMeasure`. -/
def terminalMeasure (q : EvolutionQuery Ω γ) : Measure (EvolutionAmbientState n) :=
  (exists_unique_terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).choose

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The full characterization of `terminalMeasure`. -/
theorem terminalMeasure_spec q :
    μ q univ ≤ 1 ∧ ((μ q).restrict (evolutionStateSet Ω γ q.1.2.1) = μ q) ∧
    ∀ F
      hF,
      (∫ x, F x ∂(μ q)) =
        S q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF :=
  (exists_unique_terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).choose_spec.1

/-- A measure with the characterization is the terminal measure. -/
theorem terminalMeasure_eq_of_spec q μ'
    (hmass : μ' univ ≤ 1) (hres : μ'.restrict (evolutionStateSet Ω γ q.1.2.1) = μ')
    (hint : ∀ F
      hF,
      (∫ x, F x ∂μ') = S q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF) :
    μ' = μ q :=
  (exists_unique_terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).unique
    ⟨hmass, hres, hint⟩ (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q)

/-- The terminal measure is the push-forward of the Riesz measure of the terminal functional. -/
theorem terminalMeasure_eq_map_rieszMeasure q :
    μ q = (terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).map Subtype.val :=
  by
  have h := map_terminalFiberRieszMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q
  exact (terminalMeasure_eq_of_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q _
    h.1 h.2.1 h.2.2).symm

/-- The fiber part of the terminal measure is the Riesz measure of the terminal functional. -/
theorem comap_terminalMeasure_eq_rieszMeasure (q : EvolutionQuery Ω γ) :
    Measure.comap ((↑) : EvolutionState Ω γ q.1.2.1 → EvolutionAmbientState n) (μ q) =
      terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ := by
  rw [terminalMeasure_eq_map_rieszMeasure]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet_of_isOpen
    (isOpen_of_isAdmissibleEvolutionDomain hΩ))).comap_map _

/-- At equal times the terminal measure is the Dirac mass at the source. -/
theorem terminalMeasure_eq_dirac σ p :
    μ (evolutionQueryOfState Ω γ σ σ le_rfl p) = Measure.dirac p.1 := by
  refine (terminalMeasure_eq_of_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ σ le_rfl p) (Measure.dirac p.1) ?_ ?_ ?_).symm
  · simp
  · refine Measure.ext fun A hA => ?_
    show (Measure.dirac p.1).restrict (evolutionStateSet Ω γ σ) A = Measure.dirac p.1 A
    rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter
      (measurableSet_evolutionStateSet_of_isOpen
        (isOpen_of_isAdmissibleEvolutionDomain hΩ))),
      Measure.dirac_apply' _ hA]
    by_cases h : p.1 ∈ A
    · simp [h]
    · simp [h]
  · intro F hF
    rw [integral_dirac]
    have terminalValue_self : S σ σ le_rfl p F hF = F p.1 := by
      obtain ⟨u, hu, -, -⟩ := hEx σ F hF
      rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ σ le_rfl p F hF
        u hu]
      exact hu.2.2.2.2.1 ⟨σ, p.1.1, p.1.2⟩ ⟨rfl, subset_closure p.2.1⟩
    exact (terminalValue_self).symm

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Measure domination from smooth nonnegative probes (domain domination ingredient)

Outside-context measure theory.  On a finite-dimensional real normed space, a finite measure `ν`
supported on an open set `U` is dominated by a finite measure `μ` as soon as
`∫ f dν ≤ ∫ f dμ` for every smooth compactly supported `f ≥ 0` with `tsupport f ⊆ U`.

* `exists_smooth_bump_of_isCompact_subset_isOpen`: smooth Urysohn bump `1_K ≤ f ≤ 1_V`.
* `measure_le_of_smooth_integral_le`: the domination criterion.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Domination criterion: a finite measure `ν` supported on the open set `U` is dominated by the
finite measure `μ` if the integral inequality holds for all smooth compactly supported
nonnegative `f` with `tsupport f ⊆ U`. -/
theorem measure_le_of_smooth_integral_le {U} (hU : IsOpen U) {ν μ : Measure E}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hν : ν.restrict U = ν)
    (h : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ) :
    ν ≤ μ := by
  have hopen : ∀ V : Set E, IsOpen V → V ⊆ U → ν V ≤ μ V := by
    intro V hV hVU
    rw [hV.measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
    obtain ⟨f, hfs, hfc, hfV, hf01, hfK⟩ := HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff hK hV hKV
    have hcont := hfs.continuous
    have hnn := fun x => (hf01 x).1
    have hint_ν : Integrable f ν := hcont.integrable_of_hasCompactSupport hfc
    have hint_μ : Integrable f μ := hcont.integrable_of_hasCompactSupport hfc
    have hle := h f hfs hfc (hfV.trans hVU) hnn
    calc ν K = ∫⁻ x, K.indicator 1 x ∂ν := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, hfK x hx]
        · simp [indicator_of_notMem hx]
      _ = ENNReal.ofReal (∫ x, f x ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hint_ν (Filter.Eventually.of_forall hnn)).symm
      _ ≤ ENNReal.ofReal (∫ x, f x ∂μ) := ENNReal.ofReal_le_ofReal hle
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hint_μ (Filter.Eventually.of_forall hnn)
      _ ≤ ∫⁻ x, V.indicator 1 x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ V
        · simp_all
        · have : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hfV hx'))
          simp [this]
      _ = μ V := lintegral_indicator_one hV.measurableSet
  rw [Measure.le_iff]
  intro A hA
  have hνA : ν A = ν (A ∩ U) := by
    conv_lhs => rw [← hν]
    rw [Measure.restrict_apply hA]
  have hmain : ν (A ∩ U) ≤ μ (A ∩ U) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨W, hAW, hW, hμW⟩ := Set.exists_isOpen_lt_of_lt (A ∩ U) _ hlt
    exact absurd ((measure_mono (subset_inter hAW inter_subset_right)).trans ((hopen _ (hW.inter hU) inter_subset_right).trans (measure_mono inter_subset_left))) (not_le.2 hμW)
  rw [hνA]
  exact hmain.trans (measure_mono inter_subset_left)

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Comparison of a small-domain solution with a large-domain solution (domain domination ingredient)

Outside-context comparison.  Let `Ω'` (curve `γ'`) be a moving subdomain of `Ω` (curve `γ`) and let
`F ≥ 0` be a terminal datum.  If `u` solves the terminal problem on the large cylinder and `u'` on
the small one, then `u' ≤ u` on the small past closed cylinder.  Indeed `u ≥ 0` on the large
cylinder (comparison with `0 • u`), so `u' - u` is a subsolution of the small problem that is zero
at the terminal slice and nonpositive on the small lateral frontier; the
`growth_comparison` gives the sign.

* `IsClassicalTerminalSolution.nonneg_of_nonneg`: `F ≥ 0` gives `u ≥ 0`.
* `classical_le_of_subdomain`: the comparison.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

variable {n : ℕ}

/-- A classical terminal solution with nonnegative datum is nonnegative on the past closed
cylinder. -/
theorem IsClassicalTerminalSolution.nonneg_of_nonneg {Ω} {γ}
    (hΩ : IsOpen Ω) (hγ : Continuous γ) {lam Lam} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb}
    {b} (hb : HasEuclideanLipschitzDrift Lb b) {τ}
    {F} {u}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hF : ∀ q, 0 ≤ F q) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, 0 ≤ u p := by
  intro p hp
  simpa using IsClassicalTerminalSolution.le_of_le hΩ hγ hlam hB hb
    (IsClassicalTerminalSolution.smul hΩ hγ 0 hu) hu
    (fun y z _ => by simpa using hF (y, z)) p hp

/-- A solution on a moving subdomain is dominated by the solution on the large domain with the
same nonnegative datum. -/
theorem classical_le_of_subdomain {Ω Ω'} {γ γ'}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hγ : Continuous γ) (hγ' : Continuous γ')
    (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆ movingDomain Ω γ σ) {lam Lam} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb}
    {b} (hb : HasEuclideanLipschitzDrift Lb b) {τ}
    {F} {u u'}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hu' : IsClassicalTerminalSolution Ω' γ' B b τ F u') (hF : ∀ q, 0 ≤ F q) :
    ∀ p ∈ evolutionPastClosedCylinder Ω' γ' τ, u' p ≤ u p := by
  have hcl :=
    fun t => closure_mono (hsub t)
  have hu0 := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hu0' := (isClassicalViscousTerminalSolution_zero_iff Ω' γ' B b τ F u').2 hu'
  have hslab' : ∀ a, movingClosedSlab Ω' γ' a τ ⊆ evolutionPastClosedCylinder Ω' γ' τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hslab : ∀ a, movingClosedSlab Ω' γ' a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hcl _ hp.2.2⟩
  have hact' : ∀ a, movingActiveSlab Ω' γ' a τ ⊆ evolutionPastOpenCylinder Ω' γ' τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω' γ' a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hsub _ hp.2.2⟩
  obtain ⟨C', -, hC'⟩ := hu'.1
  obtain ⟨C, -, hC⟩ := hu.1
  intro p₀ hp₀
  have hp₀slab : p₀ ∈ movingClosedSlab Ω' γ' p₀.time τ := ⟨le_rfl, hp₀.1, hp₀.2⟩
  have hres := growth_comparison (a := p₀.time) (T := τ) (u := fun q => u' q - u q) hΩ' hγ'
    hlam hB hb le_rfl zero_le_one ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀slab
  · linarith
  · refine ⟨C' + C, fun p hp => ?_⟩
    have h1 := hC' p (hslab' _ hp)
    have h2 := hC p (hslab _ hp)
    have := le_abs_self (u' p)
    have := neg_abs_le (u p)
    linarith
  · exact (hu0'.2.1.mono (hslab' _)).sub (hu0.2.1.mono (hslab _))
  · intro p hp
    exact (hu0'.isSliceRegularAt hΩ' hγ' (hact' _ hp)).sub
      (hu0.isSliceRegularAt hΩ hγ (hact _ hp))
  · intro p hp
    rw [viscousTransportedOperator_sub (hu0'.isSliceRegularAt hΩ' hγ' (hact' _ hp)) (hu0.isSliceRegularAt hΩ hγ (hact _ hp)), hu0'.2.2.2.1 p (hact' _ hp),
      hu0.2.2.2.1 p (hact _ hp)]
    simp
  · intro p hp hpT
    show u' p - u p ≤ 0
    rw [hu0'.2.2.2.2.1 p ⟨hpT, hpT ▸ hp.2.2⟩, hu0.2.2.2.2.1 p ⟨hpT, hcl _ (hpT ▸ hp.2.2)⟩]
    simp
  · intro p hp hfr
    show u' p - u p ≤ 0
    rw [hu0'.2.2.2.2.2 p ⟨hp.2.1, hfr⟩]
    have := (hu.nonneg_of_nonneg hΩ hγ hlam hB hb hF) p (hslab _ hp)
    linarith

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Domination of every smaller admissible evolution by the terminal kernel

Companion paper, Proposition 2.1 (domain covariance), domination half.  Let `(Ω', γ')` be an
admissible moving subdomain of `(Ω, γ)` and let `(P', K')` be ANY terminal operator family and
moving fiber kernel for `(Ω', γ')` satisfying the full eight-clause antecedent of the
fourteenth conjunct.  Then the master measures of `K'` are dominated by those of the terminal
family `μ` of terminal measures on the large domain.

Proof: for nonnegative smooth compact data `F` in the small terminal fiber, clauses 1 and 6 give
`∫ F dK'.master q' = u'(σ, p')` for the small classical solution `u'`; the large solution
`u` satisfies `∫ F dμ q = u(σ, p')`; `classical_le_of_subdomain` gives `u' ≤ u`.
The smooth-probe domination criterion `measure_le_of_smooth_integral_le` upgrades the integral
inequalities to the measure inequality.  Clauses 2–5, 7, 8 of the antecedent are kept in the
statement (they are part of the conjunct) but are not needed.

* `terminalMeasure_domination`: the measure inequality from clauses 1 and 6 only.
* `terminalKernel_domain_domination_of_master_eq`: the domain domination statement for every `K`
  with `K.master q = μ q`; the master kernel `K₀` is such a kernel by definition.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped ENNReal ProbabilityTheory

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
local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Domain domination for every moving fiber kernel `K` whose master measures are the
terminal measures `μ q` (the master kernel `K₀` is such a kernel by definition): ANY
smaller admissible problem `(Ω', γ', P', K')` satisfying the complete eight-clause antecedent of
the fourteenth conjunct is zero-extension dominated by `K`. -/
theorem terminalKernel_domain_domination_of_master_eq
    K (hK : ∀ q, K.master q = μ q) :
    ∀ Ω' γ'
            hΩ'
            (hγ' : IsContinuousPiecewiseC1 γ')
            hsub
            (P' : TerminalOperatorFamily Ω' γ')
            K',
          ((∀ τ F,
              IsSmoothCompactTerminalDatum Ω' γ' τ F →
                ∃ u,
                  IsClassicalTerminalSolution Ω' γ' B b τ F u ∧
                  (∀ σ hστ
                      p,
                    u ⟨σ, p.1.1, p.1.2⟩ =
                      P' σ τ hστ (terminalStateDatum F) p) ∧
                  (∀ v,
                    IsClassicalTerminalSolution Ω' γ' B b τ F v →
                      EqOn v u (evolutionPastClosedCylinder Ω' γ' τ)))) ∧
           (∀ σ,
             P' σ σ le_rfl =
               LinearMap.id) ∧
           (∀ σ τ hστ
               f,
             0 ≤ f → 0 ≤ P' σ τ hστ f) ∧
           (∀ σ τ hστ,
             P' σ τ hστ 1 ≤
               1) ∧
           (∀ σ r τ hσr hrτ,
             P' σ τ (hσr.trans hrτ) =
               (P' σ r hσr).comp (P' r τ hrτ)) ∧
           (∀ σ τ hστ
               p
               f,
             P' σ τ hστ f p =
               ∫ q, f q ∂(K'.fiberKernel
                 (measurableSet_of_isAdmissibleEvolutionDomain hΩ')
                 σ τ hστ p)) ∧
           MovingFiberKernel.HasEndpoint K'
             (measurableSet_of_isAdmissibleEvolutionDomain hΩ') ∧
           MovingFiberKernel.HasComposition K'
             (measurableSet_of_isAdmissibleEvolutionDomain hΩ') →
          MovingFiberKernel.IsZeroExtensionDominatedBy K' K hsub := by
  rintro Ω' γ' hΩ' hγ' hsub P' K' ⟨h1, -, -, -, -, h6, -, -⟩ q'
  rw [hK]
  obtain ⟨⟨σ, τ, w⟩, hστ, hw⟩ := q'
  have hΩo' := isOpen_of_isAdmissibleEvolutionDomain hΩ'
  have hspec := terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)
  have hfinν : IsFiniteMeasure (K'.master ⟨(σ, τ, w), hστ, hw⟩) :=
    ⟨(K'.mass_le_one ⟨(σ, τ, w), hστ, hw⟩).trans_lt ENNReal.one_lt_top⟩
  have hfinμ : IsFiniteMeasure (μ (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)) :=
    ⟨hspec.1.trans_lt ENNReal.one_lt_top⟩
  refine measure_le_of_smooth_integral_le ((isOpen_movingDomain hΩo' τ).prod isOpen_univ) (K'.terminal_support ⟨(σ, τ, w), hστ, hw⟩) ?_
  intro f hfs hfc hfU hfnn
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hfs.continuous
  let F : BoundedBorel (EvolutionAmbientState n) :=
    ⟨f, hfs.continuous.measurable, ⟨max C 0, le_max_right _ _,
      fun x => (hC x).trans (le_max_left _ _)⟩⟩
  have hF : IsSmoothCompactTerminalDatum Ω γ τ F :=
    ⟨hfs, hfc, hfU.trans fun x hx => ⟨hsub τ hx.1, mem_univ _⟩⟩
  obtain ⟨u', hu', hrep, -⟩ := h1 τ F ⟨hfs, hfc, hfU⟩
  obtain ⟨u, hu, -, -⟩ := hEx τ F hF
  have hcmp := classical_le_of_subdomain (isOpen_of_isAdmissibleEvolutionDomain hΩ) hΩo' hγ.1 hγ'.1 hsub hlam hB_ell hb_lipschitz
    hu hu' hfnn ⟨σ, w.1, w.2⟩ ⟨hστ, subset_closure hw.1⟩
  have hlhs : ∫ x, f x ∂(K'.master ⟨(σ, τ, w), hστ, hw⟩) = u' ⟨σ, w.1, w.2⟩ :=
    ((hrep σ hστ ⟨w, hw⟩).trans (show P' σ (σ, τ, w).2.1 hστ (terminalStateDatum F) ⟨w, hw⟩ = ∫ x, F x ∂K'.master (evolutionQueryOfState Ω' γ' σ (σ, τ, w).2.1 hστ ⟨w, hw⟩) from by
        rw [h6,
          ← MovingFiberKernel.map_fiberKernel_eq_master K'
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ') σ ((σ, τ, w).2.1) hστ ⟨w, hw⟩,
          integral_map measurable_subtype_coe.aemeasurable F.measurable.aestronglyMeasurable]
        rfl)).symm
  have hS := terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
    ⟨w, ⟨hsub σ hw.1, hw.2⟩⟩ F hF u hu
  have hrhs := (hspec.2.2 F hF).trans hS
  rw [hlhs, hrhs]
  exact hcmp

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov
