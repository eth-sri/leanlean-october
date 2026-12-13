/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Rbar.Representation
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter _root_.Set Topology

/-!
# The analytic γ/2-crossing multiplier off the diagonal

For charges `(α', ε, α)` the Gauss parameters of the γ/2 crossing are
`A = (γ/4)(α' + ε + α - Q - γ) - 1/2`, `B = (γ/4)(α' + ε - α - Q) + 1/2`, `C = 1 - (γ/2)(Q - α')`,
with `A + B - C = γε/2 - γ²/4 - 1` and, on the crossing region `x = (α + α' + ε - γ/2 - 2Q)/γ > 0`,
`A = (γ²/4) x`. As on the diagonal, the unit multiplier `gammaHalfUnitCrossingMultiplier` is the
restriction of `T(α', ε, α) = -(4π/γ²) Γ(A+1) Γ(1-A)⁻¹ l(B) l(C)⁻¹ (l(-γ²/4) l(γε/2))⁻¹`,
holomorphic wherever `Re(A+1)`, `Re B`, `Re(1-C)` and `Re(1-γε/2)` are positive. Where `B` vanishes
the regularized multiplier `(4/γ) B T`, with `(4/γ) B l(B) = (4/γ) Γ(B+1)/Γ(1-B)`, stays
holomorphic.
-/

/-- The Gauss parameter `A` of the γ/2 crossing at charges `(a', e, a)`. -/
def crossA3 (γ : ℝ) (a' e a : ℂ) : ℂ :=
  (γ / 4 : ℂ) * (a' + e + a - Q γ - γ) - 1 / 2

/-- The Gauss parameter `B` of the γ/2 crossing. -/
def crossB3 (γ : ℝ) (a' e a : ℂ) : ℂ :=
  (γ / 4 : ℂ) * (a' + e - a - Q γ) + 1 / 2

/-- The Gauss parameter `C` of the γ/2 crossing. -/
def crossC3 (γ : ℝ) (a' : ℂ) : ℂ := 1 - (γ / 2 : ℂ) * (Q γ - a')

/-- The analytic γ/2-crossing multiplier. -/
def crossingMultiplier3 (γ : ℝ) (a' e a : ℂ) : ℂ :=
  -(4 * Real.pi / γ ^ 2 : ℂ) * Complex.Gamma (crossA3 γ a' e a + 1) *
    (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ * lFun (crossB3 γ a' e a) *
    (lFun (crossC3 γ a'))⁻¹ * (lFun (-(γ : ℂ) ^ 2 / 4) * lFun ((γ : ℂ) * e / 2))⁻¹

/-- The regularized multiplier `(4/γ) B T`, holomorphic across `B = 0`. -/
def crossingMultiplier3Reg (γ : ℝ) (a' e a : ℂ) : ℂ :=
  -(4 * Real.pi / γ ^ 2 : ℂ) * Complex.Gamma (crossA3 γ a' e a + 1) *
    (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ *
    (4 / γ * (Complex.Gamma (crossB3 γ a' e a + 1) *
      (Complex.Gamma (1 - crossB3 γ a' e a))⁻¹)) *
    (lFun (crossC3 γ a'))⁻¹ * (lFun (-(γ : ℂ) ^ 2 / 4) * lFun ((γ : ℂ) * e / 2))⁻¹

/-- The real closed form of the analytic multiplier. -/
def crossingMultiplier3Real (γ α' ε α : ℝ) : ℝ :=
  -(4 * Real.pi / γ ^ 2) *
    Real.Gamma (γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) + 1) *
    (Real.Gamma (1 - γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ)))⁻¹ *
    lR (γ / 4 * (α' + ε - α - Q γ) + 1 / 2) * (lR (1 - γ / 2 * (Q γ - α')))⁻¹ *
    (lR (-(γ ^ 2) / 4) * lR (γ * ε / 2))⁻¹

theorem crossA3_ofReal {γ : ℝ} (hγ : 0 < γ) (α' ε α : ℝ) :
    crossA3 γ α' ε α = (γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) := by
  unfold crossA3
  have hγ0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [Q]
  push_cast
  field_simp
  ring

theorem crossB3_ofReal (γ α' ε α : ℝ) :
    crossB3 γ α' ε α = (γ / 4 * (α' + ε - α - Q γ) + 1 / 2 : ℝ) := by
  unfold crossB3
  push_cast
  ring

theorem crossC3_ofReal (γ α' : ℝ) : crossC3 γ α' = (1 - γ / 2 * (Q γ - α') : ℝ) := by
  unfold crossC3
  push_cast
  ring

/-- **The analytic multiplier at real charges is the real closed form.** -/
theorem crossingMultiplier3_ofReal {γ : ℝ} (hγ : 0 < γ) (α' ε α : ℝ) :
    crossingMultiplier3 γ α' ε α = crossingMultiplier3Real γ α' ε α := by
  unfold crossingMultiplier3 crossingMultiplier3Real
  rw [crossA3_ofReal hγ, crossB3_ofReal, crossC3_ofReal,
    show (-γ ^ 2 / 4) = ((-(γ ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring,
    show (γ * ε / 2) = ((γ * ε / 2 : ℝ) : ℂ) by push_cast; ring, lFun_ofReal_eq_lR,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
  conv_lhs => lhs; lhs; lhs; lhs; rhs; rhs; equals ((γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) + 1 : ℝ) : ℂ) =>
    push_cast; ring
  conv_lhs => lhs; lhs; lhs; rhs; rhs; rhs; equals ((1 - γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) =>
    push_cast; ring
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  ring

/-- **On the crossing region the unit multiplier is the analytic one.** -/
theorem gammaHalfUnitCrossingMultiplier_eq_three {γ μ α' ε α : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hε₁ : γ / 2 < ε) (hε₂ : ε < 2 / γ) (hx : 0 < (α + α' + ε - γ / 2 - 2 * Q γ) / γ) :
    gammaHalfUnitCrossingMultiplier γ μ α' ε α = crossingMultiplier3 γ α' ε α := by
  /- **The unit crossing multiplier on the crossing region, in closed form.** -/
  have gammaHalfUnitCrossingMultiplier_real :
      gammaHalfUnitCrossingMultiplier γ μ α' ε α = crossingMultiplier3Real γ α' ε α := by
    have gaussParameters_three :
        gaussParameterA γ (γ / 2) α' ε α = γ ^ 2 / 4 * ((α + α' + ε - γ / 2 - 2 * Q γ) / γ) ∧
          gaussParameterB γ (γ / 2) α' ε α = γ / 4 * (α' + ε - α - Q γ) + 1 / 2 ∧
          gaussParameterC γ (γ / 2) α' = 1 - γ / 2 * (Q γ - α') ∧
          gaussParameterA γ (γ / 2) α' ε α + gaussParameterB γ (γ / 2) α' ε α -
              gaussParameterC γ (γ / 2) α' = γ * ε / 2 - γ ^ 2 / 4 - 1 := by
      unfold gaussParameterA gaussParameterB gaussParameterC Q
      refine ⟨by field_simp; ring, by ring, by ring, by ring⟩
    obtain ⟨hA, hB, hC, hy⟩ := gaussParameters_three
    obtain ⟨hyb, -, -, -⟩ := cross_bounds hγ hε₁ hε₂
    set x := (α + α' + ε - γ / 2 - 2 * Q γ) / γ with hxdef
    have hApos : 0 < γ ^ 2 / 4 * x := by positivity
    unfold gammaHalfUnitCrossingMultiplier gammaHalfCrossingMultiplier crossingMultiplier3Real
    conv_lhs => lhs; rhs; lhs; rhs; equals x + 1 =>
      rw [hxdef]
      field_simp
      ring
    rw [← hxdef, Real.Gamma_add_one hx.ne', mul_div_assoc,
      div_self (Real.Gamma_pos_of_pos hx).ne', mul_one, hy, hA, hB, hC]
    conv_lhs => rhs; rhs; rhs; rhs; rhs; rhs; equals 1 - (γ * ε / 2 - γ ^ 2 / 4 - 1) => ring
    simp only [lFun_ofReal_re_eq_lR]
    exact multiplier_algebra hμ.ne' (lR_mul_lR_one_sub hyb.1 hyb.2) (by
      unfold lR
      rw [Real.Gamma_add_one hApos.ne']
      field_simp)
  rw [crossingMultiplier3_ofReal hγ, gammaHalfUnitCrossingMultiplier_real]

/-- `l(w) = Γ(w) Γ(1-w)⁻¹`. -/
theorem lFun_eq_mul_inv (w : ℂ) : lFun w = Complex.Gamma w * (Complex.Gamma (1 - w))⁻¹ := by
  rfl

/-- The analytic multiplier as a product of Gamma factors. -/
theorem crossingMultiplier3_eq (γ : ℝ) (a' e a : ℂ) :
    crossingMultiplier3 γ a' e a =
      -(4 * Real.pi / γ ^ 2) * Complex.Gamma (crossA3 γ a' e a + 1) *
        (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ *
        (Complex.Gamma (crossB3 γ a' e a) * (Complex.Gamma (1 - crossB3 γ a' e a))⁻¹) *
        (Complex.Gamma (1 - crossC3 γ a') * (Complex.Gamma (crossC3 γ a'))⁻¹) *
        ((lFun (-γ ^ 2 / 4))⁻¹ *
          (Complex.Gamma (1 - γ * e / 2) * (Complex.Gamma (γ * e / 2))⁻¹)) := by
  unfold crossingMultiplier3
  rw [lFun_eq_mul_inv, lFun_inv, mul_inv, lFun_inv ((γ : ℂ) * e / 2)]

/-- The regularized multiplier as a product of Gamma factors. -/
theorem crossingMultiplier3Reg_eq (γ : ℝ) (a' e a : ℂ) :
    crossingMultiplier3Reg γ a' e a =
      -(4 * Real.pi / γ ^ 2) * Complex.Gamma (crossA3 γ a' e a + 1) *
        (Complex.Gamma (1 - crossA3 γ a' e a))⁻¹ *
        (4 / γ * (Complex.Gamma (crossB3 γ a' e a + 1) *
          (Complex.Gamma (1 - crossB3 γ a' e a))⁻¹)) *
        (Complex.Gamma (1 - crossC3 γ a') * (Complex.Gamma (crossC3 γ a'))⁻¹) *
        ((lFun (-γ ^ 2 / 4))⁻¹ *
          (Complex.Gamma (1 - γ * e / 2) * (Complex.Gamma (γ * e / 2))⁻¹)) := by
  unfold crossingMultiplier3Reg
  rw [lFun_inv, mul_inv, lFun_inv ((γ : ℂ) * e / 2)]

/-- Off `B = 0` the regularized multiplier is `(4/γ) B T`. -/
theorem crossingMultiplier3Reg_eq_mul {γ : ℝ} {a' e a : ℂ} (hB : crossB3 γ a' e a ≠ 0) :
    crossingMultiplier3Reg γ a' e a = 4 / γ * crossB3 γ a' e a * crossingMultiplier3 γ a' e a := by
  rw [crossingMultiplier3Reg_eq, crossingMultiplier3_eq, Complex.Gamma_add_one _ hB]
  ring

/-- Holomorphy of `Γ ∘ φ` at a point where `Re φ > 0`. -/
theorem differentiableAt_Gamma_comp {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z)
    (hre : 0 < (φ z).re) : DifferentiableAt ℂ (fun w => Complex.Gamma (φ w)) z :=
  (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hre)).comp z hφ

/-- Holomorphy of `1/Γ ∘ φ`. -/
theorem differentiableAt_inv_Gamma_comp {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) :
    DifferentiableAt ℂ (fun w => (Complex.Gamma (φ w))⁻¹) z :=
  (Complex.differentiable_one_div_Gamma _).comp z hφ

/-- **The analytic multiplier is holomorphic along holomorphic charge curves** where
`Re(A+1)`, `Re B`, `Re(1-C)` and `Re(1-γε/2)` are positive. -/
theorem differentiableAt_crossingMultiplier3 {γ : ℝ} {φ₁ φ₂ φ₃ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℂ φ₁ z) (h₂ : DifferentiableAt ℂ φ₂ z) (h₃ : DifferentiableAt ℂ φ₃ z)
    (hA : 0 < (crossA3 γ (φ₁ z) (φ₂ z) (φ₃ z) + 1).re)
    (hB : 0 < (crossB3 γ (φ₁ z) (φ₂ z) (φ₃ z)).re)
    (hC : 0 < (1 - crossC3 γ (φ₁ z)).re)
    (hE : 0 < (1 - γ * φ₂ z / 2).re) :
    DifferentiableAt ℂ (fun w => crossingMultiplier3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
  simp_rw [crossingMultiplier3_eq]
  have hAd : DifferentiableAt ℂ (fun w => crossA3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossA3
    fun_prop
  have hBd : DifferentiableAt ℂ (fun w => crossB3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossB3
    fun_prop
  have hCd : DifferentiableAt ℂ (fun w => crossC3 γ (φ₁ w)) z := by
    unfold crossC3
    fun_prop
  have hEd : DifferentiableAt ℂ (fun w => γ * φ₂ w / 2) z := by fun_prop
  exact (((((differentiableAt_const _).mul
    (differentiableAt_Gamma_comp (hAd.add_const 1) hA)).mul
    (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hAd))).mul
    ((differentiableAt_Gamma_comp hBd hB).mul
      (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hBd)))).mul
    ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hCd) hC).mul
      (differentiableAt_inv_Gamma_comp hCd))).mul
    ((differentiableAt_const _).mul
      ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hEd) hE).mul
        (differentiableAt_inv_Gamma_comp hEd)))

/-- **The regularized multiplier is holomorphic along holomorphic charge curves** where
`Re(A+1)`, `Re(B+1)`, `Re(1-C)` and `Re(1-γε/2)` are positive. -/
theorem differentiableAt_crossingMultiplier3Reg {γ : ℝ} {φ₁ φ₂ φ₃ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℂ φ₁ z) (h₂ : DifferentiableAt ℂ φ₂ z) (h₃ : DifferentiableAt ℂ φ₃ z)
    (hA : 0 < (crossA3 γ (φ₁ z) (φ₂ z) (φ₃ z) + 1).re)
    (hB : 0 < (crossB3 γ (φ₁ z) (φ₂ z) (φ₃ z) + 1).re)
    (hC : 0 < (1 - crossC3 γ (φ₁ z)).re)
    (hE : 0 < (1 - γ * φ₂ z / 2).re) :
    DifferentiableAt ℂ (fun w => crossingMultiplier3Reg γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
  simp_rw [crossingMultiplier3Reg_eq]
  have hAd : DifferentiableAt ℂ (fun w => crossA3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossA3
    fun_prop
  have hBd : DifferentiableAt ℂ (fun w => crossB3 γ (φ₁ w) (φ₂ w) (φ₃ w)) z := by
    unfold crossB3
    fun_prop
  have hCd : DifferentiableAt ℂ (fun w => crossC3 γ (φ₁ w)) z := by
    unfold crossC3
    fun_prop
  have hEd : DifferentiableAt ℂ (fun w => γ * φ₂ w / 2) z := by fun_prop
  exact (((((differentiableAt_const _).mul
    (differentiableAt_Gamma_comp (hAd.add_const 1) hA)).mul
    (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hAd))).mul
    ((differentiableAt_const _).mul ((differentiableAt_Gamma_comp (hBd.add_const 1) hB).mul
      (differentiableAt_inv_Gamma_comp ((differentiableAt_const 1).sub hBd))))).mul
    ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hCd) hC).mul
      (differentiableAt_inv_Gamma_comp hCd))).mul
    ((differentiableAt_const _).mul
      ((differentiableAt_Gamma_comp ((differentiableAt_const 1).sub hEd) hE).mul
        (differentiableAt_inv_Gamma_comp hEd)))

/-!
# The γ/2 crossing on the two-pole slice

Write `α' = Q - η` and `α = 2/γ + η` (the charges of the two-pole expansion
`structureConstant_two_pole_expansion`). The unit-volume γ/2 crossing holds on its crossing region
`2Q < α + α' + ε - γ/2`. Continuing first in the third charge (along `z ↦ (Q - η, ε, z)` for fixed
`γ/2 + η < ε < 2/γ`, on `2/γ < Re z < Q`) and then in the middle charge (along
`z ↦ (Q - η, z, 2/γ + η)`, on `2η < Re z < 2/γ`), where both sides are holomorphic
(`unitVolumeStructureConstant_holomorphic_near_extended_domain` and the analytic multiplier), gives
the crossing `C̄(Q - η - γ/2, x, 2/γ + η) = T(Q - η, x, 2/γ + η) C̄(Q - η, x + γ/2, 2/γ + η)` for
`2η < x < 2/γ` ([KRV, §10.2]).
-/

/-- **The identity theorem along a real interval.** -/
theorem eq_of_real_interval {D : Set ℂ} (hD : IsOpen D) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ D) (hg₂ : DifferentiableOn ℂ g₂ D) {a b c d : ℝ}
    (hJD : ∀ t : ℝ, a < t → t < b → (t : ℂ) ∈ D) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (heq : ∀ t : ℝ, c < t → t < d → g₁ t = g₂ t) {t : ℝ} (ht₁ : a < t) (ht₂ : t < b) :
    g₁ t = g₂ t := by
  set x₀ : ℝ := (c + d) / 2 with hx₀
  have hx₀D : (x₀ : ℂ) ∈ D := hJD x₀ (by linarith) (by linarith)
  set U := connectedComponentIn D x₀ with hU
  have hUo : IsOpen U := hD.connectedComponentIn
  have hUD : U ⊆ D := connectedComponentIn_subset D _
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] x₀, g₁ s = g₂ s :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Ioo_mem_nhds (show c < x₀ by linarith)
        (show x₀ < d by linarith)) fun s hs => heq s hs.1 hs.2)
  have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] x₀) (𝓝[≠] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs => by
        simpa using hs)
  exact ((hg₁.mono hUD).analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((hg₂.mono hUD).analyticOnNhd hUo) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hx₀D) (htend.frequently hev.frequently) ((isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
    (image_subset_iff.mpr fun s hs => hJD s hs.1 hs.2) ⟨t, ⟨ht₁, ht₂⟩, rfl⟩)

/-- The charge line `z ↦ (u, v, z)`. -/
def tripleThird (u v : ℂ) (z : ℂ) : Fin 3 → ℂ := ![u, v, z]

/-- The charge line `z ↦ (u, z + s, w)`. -/
def tripleSecond (u s w : ℂ) (z : ℂ) : Fin 3 → ℂ := ![u, z + s, w]

theorem differentiable_tripleThird (u v : ℂ) : Differentiable ℂ (tripleThird u v) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_id

theorem differentiable_tripleSecond (u s w : ℂ) : Differentiable ℂ (tripleSecond u s w) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_const _
  · exact differentiable_id.add_const _
  · exact differentiable_const _

theorem tripleThird_ofReal (u v t : ℝ) :
    tripleThird u v t = complexifyNCharges ![u, v, t] := by
  funext i
  fin_cases i <;> simp [tripleThird, complexifyNCharges]

theorem tripleSecond_ofReal (u s w t : ℝ) :
    tripleSecond u s w t = complexifyNCharges ![u, t + s, w] := by
  funext i
  fin_cases i <;> simp [tripleSecond, complexifyNCharges]

theorem crossA3_add_one_re (γ : ℝ) (a' e a : ℂ) :
    (crossA3 γ a' e a + 1).re = γ / 4 * (a'.re + e.re + a.re - Q γ - γ) + 1 / 2 := by
  unfold crossA3
  simp [Complex.mul_re]
  ring

theorem crossB3_re (γ : ℝ) (a' e a : ℂ) :
    (crossB3 γ a' e a).re = γ / 4 * (a'.re + e.re - a.re - Q γ) + 1 / 2 := by
  unfold crossB3
  simp

theorem one_sub_crossC3_re (γ : ℝ) (a' : ℂ) :
    (1 - crossC3 γ a').re = γ / 2 * (Q γ - a'.re) := by
  unfold crossC3
  simp

theorem one_sub_mul_half_re (γ : ℝ) (e : ℂ) : (1 - γ * e / 2).re = 1 - γ * e.re / 2 := by
  simp

/-- The basic window facts for the slice `(Q - η, ·, 2/γ + η)`. -/
theorem slice_facts {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    Q γ = 2 / γ + γ / 2 ∧ 2 * Q γ = 4 / γ + γ ∧ γ / 2 < 2 / γ ∧ 4 / γ = 2 * (2 / γ) ∧
      0 < 2 / γ := by
  refine ⟨rfl, by rw [Q]; ring, (by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith), by ring, by positivity⟩

theorem extendedSeiberg3_sliceA_left {γ η ε t : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hη : 0 < η)
    (hε₁ : γ / 2 + η < ε) (hε₂ : ε < 2 / γ) (ht₁ : 2 / γ < t) (ht₂ : t < Q γ) :
    ExtendedSeiberg3 γ (Q γ - η - γ / 2) ε t := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  refine extendedSeiberg3_of_lt hγ (by linarith) (by linarith) ht₂ ?_ ?_ ?_ ?_ <;>
    linarith

theorem extendedSeiberg3_sliceA_right {γ η ε t : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hη : 0 < η)
    (hε₁ : γ / 2 + η < ε) (hε₂ : ε < 2 / γ) (ht₁ : 2 / γ < t) (ht₂ : t < Q γ) :
    ExtendedSeiberg3 γ (Q γ - η) (ε + γ / 2) t := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  refine extendedSeiberg3_of_lt hγ (by linarith) (by linarith) ht₂ ?_ ?_ ?_ ?_ <;>
    linarith

theorem extendedSeiberg3_sliceB_left {γ η x : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hη : 0 < η)
    (hη2 : η < γ / 2) (hx₁ : 2 * η < x) (hx₂ : x < 2 / γ) :
    ExtendedSeiberg3 γ (Q γ - η - γ / 2) x (2 / γ + η) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  refine extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
    ?_ ?_ ?_ ?_ <;> rw [hQ] at * <;> linarith

theorem extendedSeiberg3_sliceB_right {γ η x : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hη : 0 < η)
    (hη4 : η < γ / 4) (hx₁ : -(2 * η) < x) (hx₂ : x < 2 / γ) :
    ExtendedSeiberg3 γ (Q γ - η) (x + γ / 2) (2 / γ + η) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  refine extendedSeiberg3_of_lt hγ (by linarith) (by linarith) (by linarith)
    ?_ ?_ ?_ ?_ <;> rw [hQ] at * <;> linarith

/-- `γ/4 · (2/γ) = 1/2`-type bound used for the multiplier conditions. -/
theorem quarter_mul_lt {γ u v : ℝ} (hγ : 0 < γ) (h : u < v) : γ / 4 * u < γ / 4 * v :=
  mul_lt_mul_of_pos_left h (by positivity)

/-- **Step A**: the crossing at `(Q - η, ε, t)` for `γ/2 + η < ε < 2/γ` and `2/γ < t < Q`,
continued from the crossing region in the third charge. -/
theorem unitVolume_crossing_sliceA {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (M : Ω → MeasureTheory.Measure ℂ) {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {η ε : ℝ} (hη : 0 < η) (hε₁ : γ / 2 + η < ε) (hε₂ : ε < 2 / γ)
    {t : ℝ} (ht₁ : 2 / γ < t) (ht₂ : t < Q γ) :
    unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) ε t =
      crossingMultiplier3Real γ (Q γ - η) ε t *
        unitVolumeStructureConstant P M γ (Q γ - η) (ε + γ / 2) t := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  set u₁ : ℂ := ((Q γ - η - γ / 2 : ℝ) : ℂ) with hu₁
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set v₂ : ℂ := ((ε + γ / 2 : ℝ) : ℂ) with hv₂
  set D : Set ℂ := {z | 2 / γ < z.re ∧ z.re < Q γ} ∩ tripleThird u₁ ε ⁻¹' V₃ ∩
    tripleThird u₂ v₂ ⁻¹' V₃ with hD
  have hDo : IsOpen D :=
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (hV₃.preimage (differentiable_tripleThird _ _).continuous)).inter
      (hV₃.preimage (differentiable_tripleThird _ _).continuous)
  have hL : ∀ s : ℝ, 2 / γ < s → s < Q γ → f₃ (tripleThird u₁ ε (s : ℂ)) =
      (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) ε s : ℂ) := fun s h1 h2 => by
    rw [hu₁, tripleThird_ofReal]
    exact hf₃eq _
      (extendedSeiberg3_sliceA_left hγ hγ2 hη hε₁ hε₂ h1 h2)
  have hR : ∀ s : ℝ, 2 / γ < s → s < Q γ → f₃ (tripleThird u₂ v₂ (s : ℂ)) =
      (unitVolumeStructureConstant P M γ (Q γ - η) (ε + γ / 2) s : ℂ) := fun s h1 h2 => by
    rw [hu₂, hv₂, tripleThird_ofReal]
    exact hf₃eq _
      (extendedSeiberg3_sliceA_right hγ hγ2 hη hε₁ hε₂ h1 h2)
  have hJD : ∀ s : ℝ, 2 / γ < s → s < Q γ → (s : ℂ) ∈ D := fun s h1 h2 => by
    refine ⟨⟨⟨by assumption, by assumption⟩, ?_⟩, ?_⟩
    · change _ ∈ V₃
      rw [hu₁, tripleThird_ofReal]
      exact hV₃mem _
        (extendedSeiberg3_sliceA_left hγ hγ2 hη hε₁ hε₂ h1 h2)
    · change _ ∈ V₃
      rw [hu₂, hv₂, tripleThird_ofReal]
      exact hV₃mem _
        (extendedSeiberg3_sliceA_right hγ hγ2 hη hε₁ hε₂ h1 h2)
  -- the multiplier is holomorphic on the domain
  have hT : DifferentiableOn ℂ (crossingMultiplier3 γ u₂ ε) D := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    obtain ⟨⟨⟨hz1, hz2⟩, -⟩, -⟩ := hz
    refine differentiableAt_crossingMultiplier3 (φ₁ := fun _ => u₂) (φ₂ := fun _ => (ε : ℂ))
      (φ₃ := id) (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id
      ?_ ?_ ?_ ?_
    · rw [crossA3_add_one_re, hu₂, Complex.ofReal_re, Complex.ofReal_re]
      have : 0 < γ / 4 * (Q γ - η + ε + (id z).re - Q γ - γ) :=
        mul_pos (by positivity) (by simp only [id]; linarith)
      linarith
    · rw [crossB3_re, hu₂, Complex.ofReal_re, Complex.ofReal_re]
      have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + ε - (id z).re - Q γ) hγ
        (by simp only [id]; linarith)
      have h2' : γ / 4 * -(2 / γ) = -(1 / 2) := by field_simp; ring
      linarith
    · rw [one_sub_crossC3_re, hu₂, Complex.ofReal_re]
      bound
    · rw [one_sub_mul_half_re, Complex.ofReal_re]
      have : γ * ε < γ * (2 / γ) := mul_lt_mul_of_pos_left hε₂ hγ
      rw [mul_div_cancel₀ _ hγ.ne'] at this
      linarith
  have hg₁ : DifferentiableOn ℂ (fun z => f₃ (tripleThird u₁ ε z)) D :=
    hf₃.comp (differentiable_tripleThird _ _).differentiableOn fun _ hz => hz.1.2
  have hg₂ : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ ε z *
      f₃ (tripleThird u₂ v₂ z)) D :=
    hT.mul (hf₃.comp (differentiable_tripleThird _ _).differentiableOn fun _ hz => hz.2)
  -- agreement on the crossing region
  set c₀ : ℝ := max (2 / γ) (Q γ + η + γ / 2 - ε) with hc₀
  have hc₀Q : c₀ < Q γ := max_lt (by linarith) (by linarith)
  have heq : ∀ s : ℝ, c₀ < s → s < Q γ → f₃ (tripleThird u₁ ε s) =
      crossingMultiplier3 γ u₂ ε s * f₃ (tripleThird u₂ v₂ s) := by
    intro s hs1 hs2
    have hs3 : 2 / γ < s := lt_of_le_of_lt (le_max_left _ _) hs1
    have hs4 : Q γ + η + γ / 2 - ε < s := lt_of_le_of_lt (le_max_right _ _) hs1
    rw [hL s hs3 hs2, hR s hs3 hs2, hu₂,
      ← gammaHalfUnitCrossingMultiplier_eq_three hγ one_pos (by linarith) hε₂ (div_pos (by linarith) hγ),
      ← Complex.ofReal_mul,
      hCross 1 (Q γ - η) ε s one_pos (by linarith) hε₂ hs2 (by linarith) (by linarith)]
  have h := eq_of_real_interval hDo hg₁ hg₂ hJD (le_max_left _ _) hc₀Q le_rfl heq ht₁ ht₂
  rw [hL t ht₁ ht₂, hR t ht₁ ht₂, hu₂, crossingMultiplier3_ofReal hγ] at h
  exact_mod_cast h

/-- **Step B**: the crossing on the two-pole slice, `C̄(Q - η - γ/2, x, 2/γ + η) =
T(Q - η, x, 2/γ + η) C̄(Q - η, x + γ/2, 2/γ + η)` for `2η < x < 2/γ`. -/
theorem unitVolume_crossing_slice {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (M : Ω → MeasureTheory.Measure ℂ) {γ : ℝ} (hγ : 0 < γ)
    (hγ2 : γ < 2)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {η : ℝ} (hη : 0 < η) (hη4 : η < γ / 4) (hηγ : η < 2 / γ - γ / 2)
    {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < 2 / γ) :
    unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) =
      crossingMultiplier3Real γ (Q γ - η) x (2 / γ + η) *
        unitVolumeStructureConstant P M γ (Q γ - η) (x + γ / 2) (2 / γ + η) := by
  obtain ⟨hQ, hQ2, hγh, h42, h2⟩ := slice_facts hγ hγ2
  have hη2 : η < γ / 2 := by linarith
  set u₁ : ℂ := ((Q γ - η - γ / 2 : ℝ) : ℂ) with hu₁
  set u₂ : ℂ := ((Q γ - η : ℝ) : ℂ) with hu₂
  set w : ℂ := ((2 / γ + η : ℝ) : ℂ) with hw
  set D : Set ℂ := {z | 2 * η < z.re ∧ z.re < 2 / γ} ∩ tripleSecond u₁ 0 w ⁻¹' V₃ ∩
    tripleSecond u₂ (γ / 2 : ℝ) w ⁻¹' V₃ with hD
  have hDo : IsOpen D :=
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (hV₃.preimage (differentiable_tripleSecond _ _ _).continuous)).inter
      (hV₃.preimage (differentiable_tripleSecond _ _ _).continuous)
  have hL : ∀ s : ℝ, 2 * η < s → s < 2 / γ → f₃ (tripleSecond u₁ 0 w (s : ℂ)) =
      (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) s (2 / γ + η) : ℂ) :=
    fun s h1 h2 => by
      rw [hu₁, hw, ← Complex.ofReal_zero, tripleSecond_ofReal, add_zero]
      exact hf₃eq _
        (extendedSeiberg3_sliceB_left hγ hγ2 hη hη2 h1 h2)
  have hR : ∀ s : ℝ, 2 * η < s → s < 2 / γ → f₃ (tripleSecond u₂ ((γ / 2 : ℝ) : ℂ) w (s : ℂ)) =
      (unitVolumeStructureConstant P M γ (Q γ - η) (s + γ / 2) (2 / γ + η) : ℂ) :=
    fun s h1 h2 => by
      rw [hu₂, hw, tripleSecond_ofReal]
      exact hf₃eq _
        (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 (by linarith) h2)
  have hJD : ∀ s : ℝ, 2 * η < s → s < 2 / γ → (s : ℂ) ∈ D := fun s h1 h2 => by
    refine ⟨⟨⟨by assumption, by assumption⟩, ?_⟩, ?_⟩
    · change _ ∈ V₃
      rw [hu₁, hw, ← Complex.ofReal_zero, tripleSecond_ofReal, add_zero]
      exact hV₃mem _
        (extendedSeiberg3_sliceB_left hγ hγ2 hη hη2 h1 h2)
    · change _ ∈ V₃
      rw [hu₂, hw, tripleSecond_ofReal]
      exact hV₃mem _
        (extendedSeiberg3_sliceB_right hγ hγ2 hη hη4 (by linarith) h2)
  have hT : DifferentiableOn ℂ (crossingMultiplier3 γ u₂ · w) D := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    obtain ⟨⟨⟨hz1, hz2⟩, -⟩, -⟩ := hz
    refine differentiableAt_crossingMultiplier3 (φ₂ := id)
      (differentiableAt_const _) differentiableAt_id (differentiableAt_const _)
      ?_ ?_ ?_ ?_
    · rw [crossA3_add_one_re, hu₂, hw, Complex.ofReal_re, Complex.ofReal_re]
      have : 0 < γ / 4 * (Q γ - η + (id z).re + (2 / γ + η) - Q γ - γ) + 1 / 2 := by
        have h1 := quarter_mul_lt (u := -(2 / γ)) (v := Q γ - η + (id z).re + (2 / γ + η) - Q γ - γ)
          hγ (by simp only [id]; linarith)
        have h2' : γ / 4 * -(2 / γ) = -(1 / 2) := by field_simp; ring
        linarith
      exact this
    · rw [crossB3_re, hu₂, hw, Complex.ofReal_re, Complex.ofReal_re]
      have : 0 < γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ + 2 / γ) := mul_pos
        (by positivity) (by simp only [id]; linarith)
      have h2' : γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ) + 1 / 2 =
          γ / 4 * (Q γ - η + (id z).re - (2 / γ + η) - Q γ + 2 / γ) := by field_simp; ring
      exact h2' ▸ this
    · rw [one_sub_crossC3_re, hu₂, Complex.ofReal_re]
      exact mul_pos (by positivity) (by linarith)
    · rw [one_sub_mul_half_re]
      have : γ * (id z).re < γ * (2 / γ) := mul_lt_mul_of_pos_left hz2 hγ
      rw [mul_div_cancel₀ _ hγ.ne'] at this
      linarith
  have hg₁ : DifferentiableOn ℂ (fun z => f₃ (tripleSecond u₁ 0 w z)) D :=
    hf₃.comp (differentiable_tripleSecond _ _ _).differentiableOn fun _ hz => hz.1.2
  have hg₂ : DifferentiableOn ℂ (fun z => crossingMultiplier3 γ u₂ z w *
      f₃ (tripleSecond u₂ (γ / 2 : ℝ) w z)) D :=
    hT.mul (hf₃.comp (differentiable_tripleSecond _ _ _).differentiableOn fun _ hz => hz.2)
  -- agreement from step A on `(γ/2 + η, 2/γ)`
  have heq : ∀ s : ℝ, γ / 2 + η < s → s < 2 / γ → f₃ (tripleSecond u₁ 0 w s) =
      crossingMultiplier3 γ u₂ s w * f₃ (tripleSecond u₂ (γ / 2 : ℝ) w s) := by
    intro s hs1 hs2
    have hs3 : 2 * η < s := by linarith
    rw [hL s hs3 hs2, hR s hs3 hs2, hu₂, hw, crossingMultiplier3_ofReal hγ, ← Complex.ofReal_mul,
      unitVolume_crossing_sliceA P M hγ hγ2 hCross hV₃ hV₃mem hf₃ hf₃eq hη hs1 hs2
        (t := 2 / γ + η) (by linarith) (by linarith)]
  have h := eq_of_real_interval hDo hg₁ hg₂ hJD (by linarith) (show γ / 2 + η < 2 / γ by linarith)
    le_rfl heq hx₁ hx₂
  rw [hL x hx₁ hx₂, hR x hx₁ hx₂, hu₂, hw, crossingMultiplier3_ofReal hγ] at h
  exact_mod_cast h

/-!
# Admissible two-pole windows exist for every small `η`

At the two-pole charges `α₂ = 2/γ + η`, `α₃ = 2/γ - η` the reflection exponents are
`1 ∓ 2η/γ`, the one-insertion error ceilings are positive (the first uniformly in `η`), and the
two-insertion tail ceiling exceeds `1 + 2η/γ` by a margin of order one. Hence for every
`0 < η < η₀` some `δ > 0` makes `TwoPoleWindow γ η δ` hold.
-/

theorem four_div_sq_gt_one {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) : 1 < 4 / γ ^ 2 := by
  rw [one_lt_div (by positivity)]
  nlinarith

/-- The one-insertion error ceiling is positive below the moment ceiling. -/
theorem oneInsertionErrorCeiling_pos {γ α : ℝ} (hγ : 0 < γ)
    (hp0 : 0 ≤ reflectionExponent γ α) (hp : reflectionExponent γ α < 4 / γ ^ 2) :
    0 < oneInsertionErrorCeiling γ α := by
  unfold oneInsertionErrorCeiling oneInsertionMomentCeiling
  have h2γ : 0 < 2 / γ ^ 2 := by positivity
  have h1 : reflectionExponent γ α < min (reflectionExponent γ α + 2 / γ ^ 2) (4 / γ ^ 2) :=
    lt_min (by linarith) hp
  have h2 : 0 < 1 + min (reflectionExponent γ α + 2 / γ ^ 2) (4 / γ ^ 2) := by
    have : 0 < min (reflectionExponent γ α + 2 / γ ^ 2) (4 / γ ^ 2) :=
      lt_of_le_of_lt hp0 h1
    linarith
  positivity

/-- **Admissible two-pole windows exist for every small `η`.** -/
theorem exists_twoPoleWindow {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∃ δ : ℝ, TwoPoleWindow γ η δ := by
  have h4 := four_div_sq_gt_one hγ hγ2
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  set e₀ := min (2 / γ ^ 2) (4 / γ ^ 2 - 1) / (1 + 4 / γ ^ 2) with he₀
  have he₀pos : 0 < e₀ := div_pos (lt_min (by positivity) (by linarith)) (by positivity)
  refine ⟨min (min (2 / γ - γ / 2) (min (γ / 4) (1 / (2 * γ)))) (γ * min e₀ (1 / 2) / 8),
    lt_min (lt_min (by linarith) (lt_min (by positivity) (by positivity))) (by positivity), ?_⟩
  intro η hη hη₀
  have hη1 :=
    lt_of_lt_of_le hη₀ (min_le_left _ _)
  have hη2 : η < γ * min e₀ (1 / 2) / 8 := lt_of_lt_of_le hη₀ (min_le_right _ _)
  have hηa : η < 2 / γ - γ / 2 := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hηb : η < γ / 4 :=
    lt_of_lt_of_le hη1 ((min_le_right _ _).trans (min_le_left _ _))
  have hηγ : 0 < η / γ := div_pos hη hγ
  have hp₂ : reflectionExponent γ (2 / γ + η) = 1 - 2 * η / γ := by
    unfold reflectionExponent Q
    field_simp
    ring
  have hp₃ : reflectionExponent γ (Q γ - η - γ / 2) = 1 + 2 * η / γ := by
    unfold reflectionExponent Q
    field_simp
    ring
  have h2ηγ : 2 * η / γ < 4 / γ ^ 2 - 1 := by
    conv_rhs => equals (2 / γ - γ / 2) * (2 / γ) =>
      symm
      field_simp
      ring
    conv_lhs => equals η * (2 / γ) => ring
    exact mul_lt_mul_of_pos_right hηa (by positivity)
  have h2ηγ' : 2 * η / γ < 1 / 2 := by
    rw [div_lt_iff₀ hγ]
    linarith
  have h2ηγ0 : 0 < 2 * η / γ := by positivity
  /- The one-insertion error ceiling is bounded below uniformly for exponents in `[0, 1]`. -/
  have hE₂ : e₀ ≤ oneInsertionErrorCeiling γ (2 / γ + η) :=
    by
    have hp0 : 0 ≤ reflectionExponent γ (2 / γ + η) := by linarith
    have hp : reflectionExponent γ (2 / γ + η) ≤ 1 := by linarith
    have h4 := four_div_sq_gt_one hγ hγ2
    have h2 : 0 < 2 / γ ^ 2 := by positivity
    unfold oneInsertionErrorCeiling oneInsertionMomentCeiling
    set p := reflectionExponent γ (2 / γ + η)
    have hk : min (2 / γ ^ 2) (4 / γ ^ 2 - 1) ≤ min (p + 2 / γ ^ 2) (4 / γ ^ 2) - p := by
      conv_rhs => equals min (2 / γ ^ 2) (4 / γ ^ 2 - p) =>
        rw [← min_sub_sub_right, add_sub_cancel_left]
      exact min_le_min le_rfl (by linarith)
    have hk0 : 0 ≤ min (2 / γ ^ 2) (4 / γ ^ 2 - 1) := le_min h2.le (by linarith)
    bound
  have hE₃ : 0 < oneInsertionErrorCeiling γ (Q γ - η - γ / 2) :=
    oneInsertionErrorCeiling_pos hγ (by linarith) (by linarith)
  set E₂ := oneInsertionErrorCeiling γ (2 / γ + η) with hE₂def
  set E₃ := oneInsertionErrorCeiling γ (Q γ - η - γ / 2) with hE₃def
  have hmE : min e₀ (1 / 2) ≤ min E₂ (1 / 2) := min_le_min hE₂ le_rfl
  set sa := 4 / γ - γ - 2 * η with hsa
  set sb := γ - 4 * η with hsb
  set sc := γ * min E₂ (1 / 2) - 4 * η with hsc
  set sd := γ * min E₃ (1 / 2 - η / γ) with hsd
  have h4γ : 4 / γ = 2 * (2 / γ) := by ring
  have hsa0 : 0 < sa := by linarith
  have hsb0 : 0 < sb := by linarith
  have hsc0 : 0 < sc := by
    rw [hsc]
    have : γ * min e₀ (1 / 2) ≤ γ * min E₂ (1 / 2) := mul_le_mul_of_nonneg_left hmE hγ.le
    linarith
  have hhalf : 0 < 1 / 2 - η / γ := by
    rw [sub_pos, div_lt_iff₀ hγ]
    linarith
  have hsd0 : 0 < sd := mul_pos hγ (lt_min hE₃ hhalf)
  set δ := min (min sa sb) (min sc sd) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδa : δ < sa := by
    have := min_le_left (min sa sb) (min sc sd)
    have := min_le_left sa sb
    linarith
  have hδb : δ < sb := by
    have := min_le_left (min sa sb) (min sc sd)
    have := min_le_right sa sb
    linarith
  have hδc : δ < sc := by
    have := min_le_right (min sa sb) (min sc sd)
    have := min_le_left sc sd
    linarith
  have hδd : δ < sd := by
    have := min_le_right (min sa sb) (min sc sd)
    have := min_le_right sc sd
    linarith
  refine ⟨δ, hη, hη1, hδ0, by grind, by grind, ?_⟩
  unfold twoInsertionTailCeiling twoInsertionPointLoss
  rw [hp₂, hp₃, show (Q γ - (2 / γ + η)) / γ = 1 / 2 - η / γ by
    unfold Q
    field_simp
    ring]
  conv_rhs => lhs; rhs; rhs; lhs; equals 1 / 2 + η / γ =>
    field_simp
    ring
  rw [← hE₂def, ← hE₃def]
  -- the first term
  have hX : (4 * η + δ) / γ < min E₂ (1 / 2) := by
    rw [div_lt_iff₀ hγ, mul_comm]
    rw [hsc] at hδc
    linarith
  have hY : δ / γ < min E₃ (1 / 2 - η / γ) := by
    rw [div_lt_iff₀ hγ, mul_comm]
    rw [hsd] at hδd
    linarith
  have hsplit₁ : 1 + (2 * η + δ) / γ = 1 - 2 * η / γ + (4 * η + δ) / γ := by
    field_simp
    ring
  have hsplit₂ : 1 + (2 * η + δ) / γ = 1 + 2 * η / γ + δ / γ := by
    ring
  refine lt_min ?_ ?_
  · grind
  · grind

end DOZZ.Proofs

section

/-!
# Meromorphic continuation by a shift equation

A function `g`, holomorphic on an open set `W` containing a real interval `(a, b)` longer than a
step `c`, which satisfies the shift equation `g (x - c) = m x * g x` on a real subinterval,
continues to a meromorphic function on a horizontal strip that still satisfies the shift
equation near every point (`exists_meromorphicOn_strip_of_shift`).

The proof is a gluing argument.

* The identity theorem for meromorphic functions on preconnected sets propagates the shift
  equation from the real subinterval to a complex rectangle around a base subinterval
  `(a', b')` of length strictly between `c` and `2 * c`.
* Continuing `g` by repeated use of the shift equation (division by `m` to the right,
  multiplication by `m` to the left) gives meromorphic pieces on the rectangles translated by
  multiples of `c`. Neighbouring pieces agree on punctured neighbourhoods, non-neighbouring
  rectangles are disjoint, and the rectangles cover a horizontal strip, so the pieces glue.
* Finally the glued function is modified on the real segment `(a, b)`, at a discrete set of
  points only, so that it agrees with `g` there exactly.

All auxiliary declarations live in the namespace `DOZZ.Proofs.ShiftGluing`.
-/

open Filter Topology _root_.Set

namespace DOZZ.Proofs

namespace ShiftGluing

/-! ### Identity theorem and nonvanishing of the multiplier -/

/-- Local meromorphic identity theorem: two functions meromorphic on a preconnected set which
agree frequently near one point of the set agree near every point of the set (punctured). -/
theorem meromorphicOn_eventuallyEq_of_frequently {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    {x₀ y : ℂ} (hx₀ : x₀ ∈ U) (hy : y ∈ U) (hfreq : ∃ᶠ z in 𝓝[≠] x₀, f z = g z) :
    f =ᶠ[𝓝[≠] y] g := by
  have hsub := hf.sub hg
  have := meromorphicOrderAt_eq_top_iff.mp (hsub.meromorphicOrderAt_eq_top_of_isPreconnected hU hx₀ hy (meromorphicOrderAt_eq_top_iff.mpr (by
    refine ((hsub x₀ hx₀).frequently_zero_iff_eventuallyEq_zero).mp ?_
    exact hfreq.mono fun z hz => by simp [hz])))
  exact this.mono fun z => sub_eq_zero.mp

/-- A function meromorphic on the whole plane, analytic and nonzero at one point, is nonzero on
a punctured neighbourhood of every point. -/
theorem eventually_ne_zero_nhdsNE_of_meromorphicOn_univ {m : ℂ → ℂ}
    (hm : MeromorphicOn m Set.univ) (hm0 : ∃ z₀ : ℂ, AnalyticAt ℂ m z₀ ∧ m z₀ ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, m w ≠ 0 := by
  obtain ⟨z₀, han, hne⟩ := hm0
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z (mem_univ z))).mp (hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀)
    (mem_univ z) (by
      rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z₀ (mem_univ z₀))]
      exact eventually_nhdsWithin_of_eventually_nhds (han.continuousAt.eventually_ne hne)))

/-- The shift relation, known on a real subinterval, propagates along preconnected subsets of
the common domain `W ∩ (· - c)⁻¹' W` that contain a real point of the interval `(a + c, b)`. -/
theorem shift_relation_eventually {c a b d₁ d₂ : ℝ} (hc : 0 < c)
    (hd₁ : a + c ≤ d₁) (hd : d₁ < d₂) (hd₂ : d₂ ≤ b) {W : Set ℂ} (hW : IsOpen W)
    (hWab : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∈ W) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g W)
    {m : ℂ → ℂ} (hm : MeromorphicOn m Set.univ)
    (hrel : ∀ x : ℝ, d₁ < x → x < d₂ → g (x - c) = m x * g x)
    {P : Set ℂ} (hP : IsPreconnected P) (hPO : P ⊆ W ∩ (· - c) ⁻¹' W)
    {x₁ : ℝ} (hx₁a : a + c < x₁) (hx₁b : x₁ < b) (hx₁P : (x₁ : ℂ) ∈ P) :
    ∀ y ∈ P, (fun z => g (z - c)) =ᶠ[𝓝[≠] y] (fun z => m z * g z) := by
  have hgan : AnalyticOnNhd ℂ g W := hg.analyticOnNhd hW
  have hR : MeromorphicOn (fun z => m z * g z) (W ∩ (· - c) ⁻¹' W) :=
    fun z hz => (hm z (mem_univ z)).mul (hgan z hz.1).meromorphicAt
  have hSpre : IsPreconnected ((fun t : ℝ => (t : ℂ)) '' Ioo (a + c) b) :=
    isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  have hSO : (fun t : ℝ => (t : ℂ)) '' Ioo (a + c) b ⊆ W ∩ (· - c) ⁻¹' W := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨hWab t (by linarith) ht2, ?_⟩
    show ((t : ℂ) - c) ∈ W
    conv_rhs => equals ((t - c : ℝ) : ℂ) => push_cast; ring
    exact hWab _ (by linarith) (by linarith)
  have hP'pre : IsPreconnected (P ∪ (fun t : ℝ => t) '' Ioo (a + c) b) :=
    hP.union (x₁ : ℂ) hx₁P ⟨x₁, ⟨hx₁a, hx₁b⟩, rfl⟩ hSpre
  have hP'O : P ∪ (fun t : ℝ => (t : ℂ)) '' Ioo (a + c) b ⊆
      W ∩ (· - c) ⁻¹' W := union_subset hPO hSO
  obtain ⟨x₀, hx₀1, hx₀2⟩ : ∃ x₀ : ℝ, d₁ < x₀ ∧ x₀ < d₂ :=
    ⟨(d₁ + d₂) / 2, by linarith, by linarith⟩
  have hx₀S : (x₀ : ℂ) ∈ (fun t : ℝ => (t : ℂ)) '' Ioo (a + c) b :=
    ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  have hfreq : ∃ᶠ z in 𝓝[≠] x₀, g (z - c) = m z * g z :=
    htend.frequently (eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hx₀1 hx₀2) fun t ht => hrel t ht.1 ht.2)).frequently
  intro y hy
  refine meromorphicOn_eventuallyEq_of_frequently (MeromorphicOn.mono_set ?_ hP'O) (hR.mono_set hP'O) hP'pre
    (Or.inr hx₀S) (Or.inl hy) hfreq
  intro z hz
  have hzc : z - c ∈ W := hz.2
  have hsub : AnalyticAt ℂ (· - (c : ℂ)) z := analyticAt_id.sub analyticAt_const
  exact ((hgan (z - c) hzc).comp_of_eq hsub rfl).meromorphicAt

/-! ### Translated rectangles and transport of punctured germs -/

/-- The open rectangle `{z | a + t < re z < b + t, |im z| < h}`. -/
def shiftRect (a b h t : ℝ) : Set ℂ := {z : ℂ | a + t < z.re ∧ z.re < b + t ∧ |z.im| < h}

/-- A translated rectangle is open. -/
theorem isOpen_shiftRect (a b h t : ℝ) : IsOpen (shiftRect a b h t) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

/-- A translated rectangle is convex, hence preconnected. -/
theorem convex_shiftRect (a b h t : ℝ) : Convex ℝ (shiftRect a b h t) := by
  have heq : shiftRect a b h t =
      Complex.reCLM ⁻¹' Ioo (a + t) (b + t) ∩ Complex.imCLM ⁻¹' Ioo (-h) h := by
    ext z
    simp [shiftRect, abs_lt, and_assoc]
  exact heq ▸ ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ h).linear_preimage Complex.imCLM.toLinearMap)

/-- A real point lies in a translated rectangle iff it lies in the translated interval. -/
theorem ofReal_mem_shiftRect_iff {a b h t x : ℝ} (hh : 0 < h) :
    (x : ℂ) ∈ shiftRect a b h t ↔ a + t < x ∧ x < b + t := by
  simp [shiftRect, hh]

/-- Subtracting a real step moves a point of the rectangle to the translated rectangle. -/
theorem sub_mem_shiftRect {a b h t t' c : ℝ} {z : ℂ} (hz : z ∈ shiftRect a b h t)
    (ht : t' = t - c) : z - c ∈ shiftRect a b h t' := by
  obtain ⟨h1, h2, h3⟩ := hz
  show a + t' < (z - c).re ∧ (z - c).re < b + t' ∧ |(z - c).im| < h
  rw [show (z - c).re = z.re - c by simp]
  simp
  exact ⟨by linarith, by linarith, h3⟩

/-- Adding a real step moves a point of the rectangle to the translated rectangle. -/
theorem add_mem_shiftRect {a b h t t' c : ℝ} {z : ℂ} (hz : z ∈ shiftRect a b h t)
    (ht : t' = t + c) : z + c ∈ shiftRect a b h t' := by
  obtain ⟨h1, h2, h3⟩ := hz
  show a + t' < (z + c).re ∧ (z + c).re < b + t' ∧ |(z + c).im| < h
  rw [show (z + c).re = z.re + c by simp]
  simp
  exact ⟨by linarith, by linarith, h3⟩

/-- Punctured germs are transported by the translation `w ↦ w - c`. -/
theorem eventually_comp_sub {p : ℂ → Prop} {z : ℂ} (c : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] (z - c), p w) : ∀ᶠ w in 𝓝[≠] z, p (w - c) := by
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_sub_right c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun w hw => by simpa using hw)).eventually h

/-- Punctured germs are transported by the translation `w ↦ w + c`. -/
theorem eventually_comp_add {p : ℂ → Prop} {z : ℂ} (c : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] (z + c), p w) : ∀ᶠ w in 𝓝[≠] z, p (w + c) := by
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun w hw => by simpa using hw)).eventually h

/-! ### The continuation pieces -/

/-- Continuation of `g` by `k` steps to the right, using `g z = g (z - c) / m z`. -/
def shiftUp (c : ℝ) (m g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | k + 1 => fun z => shiftUp c m g k (z - c) / m z

/-- Continuation of `g` by `k` steps to the left, using `g z = m (z + c) * g (z + c)`. -/
def shiftDown (c : ℝ) (m g : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => g
  | k + 1 => fun z => m (z + c) * shiftDown c m g k (z + c)

/-- The integer-indexed family of continuations: `n ≥ 0` steps right, `n < 0` steps left. -/
def shiftPiece (c : ℝ) (m g : ℂ → ℂ) : ℤ → ℂ → ℂ
  | Int.ofNat k => shiftUp c m g k
  | Int.negSucc k => shiftDown c m g (k + 1)

/-- Nonnegative indices select the right continuations. -/
theorem shiftPiece_natCast (c : ℝ) (m g : ℂ → ℂ) (k : ℕ) :
    shiftPiece c m g k = shiftUp c m g k := rfl

/-- Nonpositive indices select the left continuations. -/
theorem shiftPiece_neg_natCast (c : ℝ) (m g : ℂ → ℂ) (k : ℕ) :
    shiftPiece c m g (-k) = shiftDown c m g k := by
  cases k <;> rfl

/-- Neighbouring right continuations agree on punctured neighbourhoods of the overlap. -/
theorem shiftUp_compat {c a b h : ℝ} {m g : ℂ → ℂ} (hm0 : ∀ z, ∀ᶠ w in 𝓝[≠] z, m w ≠ 0)
    (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) (k : ℕ) :
    ∀ z ∈ shiftRect a b h (k * c), z ∈ shiftRect a b h ((k + 1) * c) →
      ∀ᶠ w in 𝓝[≠] z, shiftUp c m g (k + 1) w = shiftUp c m g k w := by
  induction k with
  | zero =>
    intro z hz₁ hz₂
    filter_upwards [hrel z ⟨(by simpa using hz₁), (by simpa using hz₂)⟩, hm0 z] with w hw hmw
    show g (w - c) / m w = g w
    grind
  | succ k ih =>
    intro z hz₁ hz₂
    filter_upwards [eventually_comp_sub
      c (ih _ (sub_mem_shiftRect hz₁ (by push_cast; ring)) (sub_mem_shiftRect hz₂ (by push_cast; ring)))] with w hw
    show shiftUp c m g (k + 1) (w - c) / m w = shiftUp c m g k (w - c) / m w
    rw [hw]

/-- Neighbouring left continuations agree on punctured neighbourhoods of the overlap. -/
theorem shiftDown_compat {c a b h : ℝ} {m g : ℂ → ℂ}
    (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) (k : ℕ) :
    ∀ z ∈ shiftRect a b h (-((k + 1) * c)), z ∈ shiftRect a b h (-(k * c)) →
      ∀ᶠ w in 𝓝[≠] z, shiftDown c m g (k + 1) w = shiftDown c m g k w := by
  induction k with
  | zero =>
    intro z hz₁ hz₂
    filter_upwards [eventually_comp_add c
      (hrel _ ⟨add_mem_shiftRect hz₁ (by ring), add_mem_shiftRect hz₂ (by ring)⟩)] with w hw
    show m (w + c) * g (w + c) = g w
    rw [← hw, add_sub_cancel_right]
  | succ k ih =>
    intro z hz₁ hz₂
    filter_upwards [eventually_comp_add
      c (ih _ (add_mem_shiftRect hz₁ (by push_cast; ring)) (add_mem_shiftRect hz₂ (by push_cast; ring)))] with w hw
    show m (w + c) * shiftDown c m g (k + 1) (w + c) = m (w + c) * shiftDown c m g k (w + c)
    rw [hw]

/-- Every piece is meromorphic on its rectangle. -/
theorem meromorphicOn_shiftPiece {c a b h : ℝ} {m g : ℂ → ℂ} (hm : MeromorphicOn m Set.univ)
    (hg : MeromorphicOn g (shiftRect a b h 0)) (n : ℤ) :
    MeromorphicOn (shiftPiece c m g n) (shiftRect a b h (n * c)) := by
  cases n with
  | ofNat k =>
    /- The `k`-th right continuation is meromorphic on the `k`-th translated rectangle. -/
    have hk : MeromorphicOn (shiftUp c m g k) (shiftRect a b h (k * c)) := by
      induction k with
      | zero => simpa [shiftUp] using hg
      | succ k ih =>
        intro z hz
        exact (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.mpr (ih _ (sub_mem_shiftRect hz (by push_cast; ring)))).div (hm z (mem_univ z))
    have e : Int.ofNat k * c = k * c := by simp
    assumption
  | negSucc k =>
    /- The `k`-th left continuation is meromorphic on the rectangle translated by `-k * c`. -/
    have meromorphicOn_shiftDown (k : ℕ) :
        MeromorphicOn (shiftDown c m g k) (shiftRect a b h (-(k * c))) := by
      induction k with
      | zero => simpa [shiftDown] using hg
      | succ k ih =>
        intro z hz
        exact (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (hm (z + c) (mem_univ _))).mul (meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (ih _ (add_mem_shiftRect hz (by push_cast; ring))))
    have e : Int.negSucc k * c = -((k + 1 : ℕ) * c) := by
      rw [Int.cast_negSucc]; push_cast; ring
    exact e ▸ meromorphicOn_shiftDown _

/-- Any two pieces agree on punctured neighbourhoods of the common points of their rectangles:
the rectangles of non-neighbouring pieces are disjoint because the base interval is shorter
than `2 * c`. -/
theorem shiftPiece_compat {c a b h : ℝ} {m g : ℂ → ℂ} (hc : 0 < c) (hlen : b - a < 2 * c)
    (hm0 : ∀ z, ∀ᶠ w in 𝓝[≠] z, m w ≠ 0)
    (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) (i j : ℤ) {z : ℂ}
    (hi : z ∈ shiftRect a b h (i * c)) (hj : z ∈ shiftRect a b h (j * c)) :
    ∀ᶠ w in 𝓝[≠] z, shiftPiece c m g i w = shiftPiece c m g j w := by
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi (le_of_not_ge hij)).mono fun w hw => hw.symm
  have hj1 : j ≤ i + 1 := by
    by_contra hcon
    have h2 : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega)
    obtain ⟨_, hi2, _⟩ := hi
    obtain ⟨hj1, _, _⟩ := hj
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ j - i - 2) hc.le]
  rcases (by omega : j = i ∨ j = i + 1) with rfl | rfl
  · simp
  · cases i with
    | ofNat k =>
      have e₁ : Int.ofNat k * c = k * c := by simp
      have e₂ : (Int.ofNat k + 1 : ℤ) * c = (k + 1) * c := by simp
      rw [e₁] at hi
      rw [e₂] at hj
      exact (shiftUp_compat hm0 hrel k z hi hj).mono fun w hw => hw.symm
    | negSucc k =>
      conv at hi => lhs; arg 4; equals -((k + 1) * c) => rw [Int.cast_negSucc]; push_cast; ring
      conv at hj => lhs; arg 4; equals -(k * c) =>
        have : Int.negSucc k + 1 = -k := by omega
        rw [this]; push_cast; ring
      rw [show Int.negSucc k + 1 = -k by omega, shiftPiece_neg_natCast]
      exact shiftDown_compat hrel k z hi hj

/-- The rectangles translated by the integer multiples of `c` cover the strip, because the base
interval is longer than `c`. -/
theorem iUnion_shiftRect_eq {a b c h : ℝ} (hc : 0 < c) (hlen : c < b - a) :
    (⋃ n : ℤ, shiftRect a b h (n * c)) = horizontalStrip h := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact hn.2.2
  · intro hz
    refine ⟨⌊(z.re - b) / c⌋ + 1, ?_⟩
    have h1 := Int.lt_floor_add_one ((z.re - b) / c)
    have h2 := Int.floor_le ((z.re - b) / c)
    rw [div_lt_iff₀ hc] at h1
    rw [le_div_iff₀ hc] at h2
    refine ⟨?_, ?_, hz⟩
    · push_cast
      nlinarith
    · push_cast
      nlinarith

/-- Gluing the pieces gives a meromorphic function on the strip which agrees with `g` near every
point of the base rectangle and satisfies the shift equation near every point of the strip. -/
theorem exists_meromorphicOn_strip_of_base_relation {c a b h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlen : c < b - a) (hlen2 : b - a < 2 * c) {m g : ℂ → ℂ}
    (hm : MeromorphicOn m Set.univ) (hm0 : ∀ z, ∀ᶠ w in 𝓝[≠] z, m w ≠ 0)
    (hg : MeromorphicOn g (shiftRect a b h 0))
    (hrel : ∀ y ∈ shiftRect a b h 0 ∩ shiftRect a b h c,
      ∀ᶠ w in 𝓝[≠] y, g (w - c) = m w * g w) :
    ∃ F : ℂ → ℂ, MeromorphicOn F (horizontalStrip h) ∧
      (∀ z ∈ shiftRect a b h 0, F =ᶠ[𝓝[≠] z] g) ∧
      ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, F (w - c) = m w * F w := by
  obtain ⟨F, hF, hpiece, -⟩ := exists_meromorphicOn_strip_gluing h hh
    _ (fun n => isOpen_shiftRect _ _ _ _)
    (iUnion_shiftRect_eq hc hlen) _ (meromorphicOn_shiftPiece hm hg)
    (fun i j z => shiftPiece_compat hc hlen2 hm0 hrel i j)
  refine ⟨F, hF, ?_, ?_⟩
  · intro z hz
    apply hpiece 0 z
    simpa using hz
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_shiftRect_eq hc hlen ▸ hz)
    filter_upwards [(hpiece n z hn), eventually_comp_sub c (hpiece (n - 1) (z - c) (sub_mem_shiftRect hn (by push_cast; ring))), hm0 z] with w h1w h3w hmw
    rw [h3w, h1w]
    /- The pieces satisfy the shift equation wherever the multiplier does not vanish. -/
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        show shiftDown c m g 1 (w - c) = m w * g w
        show m (w - c + c) * g (w - c + c) = m w * g w
        ring
      | succ k =>
        have e : (k + 1 : ℤ) - 1 = k := by omega
        have : Int.ofNat (k + 1) - 1 = k := e
        rw [this, shiftPiece_natCast]
        show shiftUp c m g k (w - c) = m w * (shiftUp c m g k (w - c) / m w)
        rw [mul_div_cancel₀ _ hmw]
    | negSucc k =>
      conv_lhs => arg 4; equals -((k + 2 : ℕ) : ℤ) => omega
      rw [shiftPiece_neg_natCast]
      show m (w - c + c) * shiftDown c m g (k + 1) (w - c + c) = m w * shiftDown c m g (k + 1) w
      ring

/-! ### Choosing the base rectangle -/

/-- A real compact interval inside an open set `W` has a rectangular neighbourhood inside `W`. -/
theorem exists_shiftRect_subset {a b : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hab : ∀ x : ℝ, a ≤ x → x ≤ b → (x : ℂ) ∈ W) :
    ∃ h : ℝ, 0 < h ∧ shiftRect a b h 0 ⊆ W := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hW (by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact hab t ht1 ht2)
  refine ⟨δ, hδ, fun z hz => hthick ?_⟩
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Metric.mem_thickening_iff]
  refine ⟨z.re, ⟨z.re, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  have hdist : dist z z.re = |z.im| := by
    simp [Complex.dist_eq_re_im, Real.sqrt_sq_eq_abs]
  exact hdist ▸ h3

/-- An interval `(a, b)` longer than `c` contains a subinterval `(a', b')` of length strictly
between `c` and `2 * c`. -/
theorem exists_base_interval {c a b : ℝ} (hc : 0 < c) (hab : c < b - a) :
    ∃ a' b' : ℝ, a < a' ∧ b' < b ∧ c < b' - a' ∧ b' - a' < 2 * c := by
  have hm0 : c < min (b - a) (2 * c) := lt_min hab (by linarith)
  have hm1 : min (b - a) (2 * c) ≤ b - a := min_le_left _ _
  have hm2 : min (b - a) (2 * c) ≤ 2 * c := min_le_right _ _
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℝ, c < L ∧ L < min (b - a) (2 * c) :=
    ⟨(c + min (b - a) (2 * c)) / 2, by linarith, by linarith⟩
  refine ⟨a + (b - a - L) / 2, a + (b - a - L) / 2 + L, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Overriding the values on the real segment -/

/-- A meromorphic function which agrees with `g` near every point of a real segment can be
modified on that segment (it differs from the original only on a discrete set) so that it
agrees with `g` exactly there. -/
theorem exists_override_on_segment {a b h : ℝ} {g F : ℂ → ℂ}
    (hgc : ∀ x : ℝ, a < x → x < b → ContinuousAt g x)
    (hF : MeromorphicOn F (horizontalStrip h))
    (hFg : ∀ x : ℝ, a < x → x < b → F =ᶠ[𝓝[≠] (x : ℂ)] g) :
    ∃ G : ℂ → ℂ, (∀ x : ℝ, a < x → x < b → G x = g x) ∧
      ∀ z ∈ horizontalStrip h, G =ᶠ[𝓝[≠] z] F := by
  classical
  refine ⟨fun z => if z.im = 0 ∧ a < z.re ∧ z.re < b then g z else F z, ?_, ?_⟩
  · intro x hx1 hx2
    simp [hx1, hx2]
  · intro z hz
    filter_upwards [(hF z hz).eventually_analyticAt] with w hw
    by_cases hcond : w.im = 0 ∧ a < w.re ∧ w.re < b
    · obtain ⟨him, hwa, hwb⟩ := hcond
      have hwe : w.re = w := Complex.ext (by simp) (by simp [him])
      have hcg : Tendsto g (𝓝[≠] w) (𝓝 (g w)) := by
        have := hgc w.re hwa hwb
        rw [hwe] at this
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      show (if w.im = 0 ∧ a < w.re ∧ w.re < b then g w else F w) = F w
      rw [ite_eq_left ⟨him, hwa, hwb⟩, tendsto_nhds_unique ((hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
        have := hFg w.re hwa hwb
        rwa [hwe] at this)) hcg]
    · show (if w.im = 0 ∧ a < w.re ∧ w.re < b then g w else F w) = F w
      rw [ite_eq_right hcond]

end ShiftGluing

open ShiftGluing

/-- **Meromorphic continuation by a shift equation.** A function holomorphic on an open set `W`
containing a real interval `(a, b)` longer than the step `c`, satisfying the shift equation
`g (x - c) = m x * g x` on a real subinterval, extends to a meromorphic function on a horizontal
strip which agrees with `g` on `(a, b)` and satisfies the shift equation near every point. -/
theorem exists_meromorphicOn_strip_of_shift {c a b d₁ d₂ : ℝ} (hc : 0 < c) (hab : c < b - a)
    (hd₁ : a + c ≤ d₁) (hd : d₁ < d₂) (hd₂ : d₂ ≤ b)
    {W : Set ℂ} (hW : IsOpen W) (hWab : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∈ W)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g W)
    {m : ℂ → ℂ} (hm : MeromorphicOn m Set.univ) (hm0 : ∃ z₀ : ℂ, AnalyticAt ℂ m z₀ ∧ m z₀ ≠ 0)
    (hrel : ∀ x : ℝ, d₁ < x → x < d₂ → g (x - c) = m x * g x) :
    ∃ h : ℝ, 0 < h ∧ ∃ G : ℂ → ℂ, MeromorphicOn G (horizontalStrip h) ∧
      (∀ x : ℝ, a < x → x < b → G x = g x) ∧
      ∀ z ∈ horizontalStrip h, ∀ᶠ w in 𝓝[≠] z, G (w - c) = m w * G w := by
  obtain ⟨a', b', haa', hb'b, hlen, hlen2⟩ := exists_base_interval hc hab
  obtain ⟨h, hh, hrectW⟩ := exists_shiftRect_subset (a := a') hW
    (fun x hx1 hx2 => hWab x (by linarith) (by linarith))
  have hgan := hg.analyticOnNhd hW
  -- the shift relation on the overlap of the base rectangle with its translate
  have hrelP := shift_relation_eventually hc hd₁ hd hd₂ hW hWab hg hm hrel ((convex_shiftRect _ _ _ _).inter (convex_shiftRect _ _ _ _)).isPreconnected (fun z hz => ⟨hrectW hz.1, hrectW (sub_mem_shiftRect hz.2 (by ring))⟩)
    (x₁ := (a' + c + b') / 2) (by linarith) (by linarith) ⟨(ofReal_mem_shiftRect_iff hh).mpr ⟨by linarith, by linarith⟩,
      (ofReal_mem_shiftRect_iff hh).mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨F, hF, hFg0, hFrel⟩ := exists_meromorphicOn_strip_of_base_relation hc hh hlen hlen2 hm
    (eventually_ne_zero_nhdsNE_of_meromorphicOn_univ hm hm0) (hgan.meromorphicOn.mono_set hrectW) hrelP
  -- `F` agrees with `g` near every point of the real segment `(a, b)`
  have hFseg : ∀ x : ℝ, a < x → x < b → F =ᶠ[𝓝[≠] (x : ℂ)] g := by
    intro x hx1 hx2
    exact meromorphicOn_eventuallyEq_of_frequently (hF.mono_set (by
      rintro _ ⟨t, _, rfl⟩
      simpa [horizontalStrip] using hh))
      (hgan.meromorphicOn.mono_set (by
        rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact hWab t ht1 ht2)) (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn) ⟨(a' + b') / 2, ⟨by linarith, by linarith⟩, rfl⟩ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      (hFg0 _ ((ofReal_mem_shiftRect_iff hh).mpr ⟨by linarith, by linarith⟩)).frequently
  obtain ⟨G, hGg, hGF⟩ := exists_override_on_segment
    (fun x hx1 hx2 => (hgan _ (hWab x hx1 hx2)).continuousAt) hF hFseg
  refine ⟨h, hh, G, ?_, hGg, ?_⟩
  · intro z hz
    exact (hF z hz).congr (hGF z hz).symm
  · intro z hz
    filter_upwards [hGF z hz, eventually_comp_sub c (hGF _ (by
      have hz' : |z.im| < h := hz
      show |(z - c).im| < h
      simpa using hz')), hFrel z hz] with w h1 h2 h3
    rw [h2, h1, h3]

end DOZZ.Proofs

end
