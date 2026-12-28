module

public import Mathlib
public import PottsDiscontinuity.Bethe.Theta

/-!
# The map `k` of arXiv:1611.09877v2, §2.1 (change of variable `x = k(α)`)

For `Δ < -1` let `λ > 0` with `cosh λ = -Δ`.  The paper defines `k` as "the unique continuous
function from `[-π, π]` to itself satisfying
`e^{ik(α)} = (e^λ - e^{-iα}) / (e^{λ-iα} - 1)`" (footnote 3: take the complex logarithm and fix
`k(±π) = ±π`).

Here `k = kMap λ` is given an explicit closed form.  Writing `w = e^{iα}` and `E = e^λ`, the
right-hand side equals `w (E - w̄)/(E - w)`, and `E - w = (E - cos α) - i sin α` has positive real
part, so

  `kMap λ α = α + 2 arctan (sin α / (e^λ - cos α))`.

This is defined for all real `α` (it is the continuous lift with `kMap λ 0 = 0` of the Möbius
map of the circle, extended `2π`-quasi-periodically, `kMap λ (α + 2π) = kMap λ α + 2π`).

Proved separately: the exponential identity, the uniqueness among continuous maps
`[-π, π] → [-π, π]`, `k(±π) = ±π`, oddness, strict monotonicity, bijectivity of
`[-π, π] → [-π, π]`, and `k' = Ξ_λ` with `Ξ_μ(α) = sinh μ / (cosh μ - cos α)`.
-/

@[expose] public section

open Complex Filter Topology Set

namespace PottsDiscontinuity.Bethe

/-- `Ξ_μ(α) = sinh μ / (cosh μ - cos α)` (source: `prop:rhoProp`, definition of `Ξ_μ`). -/
noncomputable def Xi (μ α : ℝ) : ℝ := μ.sinh / (μ.cosh - α.cos)

/-- The map `k = k_λ` of the source: `k_λ(α) = α + 2 arctan (sin α / (e^λ - cos α))`. -/
noncomputable def kMap (lam α : ℝ) : ℝ :=
  α + 2 * Real.arctan (α.sin / (lam.exp - α.cos))

theorem exp_sub_cos_pos {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : 0 < lam.exp - α.cos := by
  grind [Real.add_one_lt_exp, Real.cos_le_one]

theorem Xi_pos {μ : ℝ} (hμ : 0 < μ) (α : ℝ) : 0 < Xi μ α := by
  have h2  := Real.one_lt_cosh.mpr hμ.ne'
  have := α.cos_le_one
  exact div_pos (Real.sinh_pos_iff.mpr hμ) (by linarith)

/-! ### Basic symmetries -/

theorem kMap_zero (lam : ℝ) : kMap lam 0 = 0 := by simp [kMap]

/-- `k` is odd. -/
theorem kMap_neg (lam α : ℝ) : kMap lam (-α) = -kMap lam α := by
  simp  [kMap, Real.sin_neg, Real.cos_neg, neg_div, Real.arctan_neg]
  ring

theorem kMap_add_two_pi (lam α : ℝ) : kMap lam (α + 2 * Real.pi) = kMap lam α + 2 * Real.pi := by
  grind [kMap, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- `k(π) = π`. -/
theorem kMap_pi (lam : ℝ) : kMap lam Real.pi = Real.pi := by simp [kMap]

/-- `k(-π) = -π`. -/
theorem kMap_neg_pi (lam : ℝ) : kMap lam (-Real.pi) = -Real.pi := by
  rw [kMap_neg, kMap_pi]

/-! ### The parameter `λ` and analyticity -/

/-- `λ(Δ) = arcosh(-Δ)`: for `Δ < -1` the unique `λ > 0` with `cosh λ = -Δ`. -/
noncomputable def lamOf (Δ : ℝ) : ℝ := Real.arcosh (-Δ)

theorem lamOf_pos {Δ : ℝ} (hΔ : Δ < -1) : 0 < lamOf Δ :=
  Real.arcosh_pos (by linarith)

theorem cosh_lamOf {Δ : ℝ} (hΔ : Δ < -1) : Real.cosh (lamOf Δ) = -Δ :=
  Real.cosh_arcosh (by linarith)

/-! ### The exponential identity -/

theorem norm_exp_I_mul' (α : ℝ) : ‖Complex.exp (I * α)‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal α

theorem ofReal_sub_ne_zero {E : ℝ} (hE : 1 < E) {w : ℂ} (hw : ‖w‖ = 1) : E - w ≠ 0 := by
  grind [Complex.norm_real, Real.norm_eq_abs]

theorem ofReal_mul_sub_one_ne_zero {E : ℝ} (hE : 1 < E) {w : ℂ} (hw : ‖w‖ = 1) :
    E * w - 1 ≠ 0 := by
  intro h
  have  := sub_eq_zero.mp h
  have h2 : ‖E * w‖ = ‖(1 : ℂ)‖ := by grind
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
  simp_all

/-- The exponential identity of `k` in unit-circle form with `w = e^{iα}` and `E = e^λ`:
`e^{ik(α)} = w (E - w⁻¹) / (E - w)`. -/
theorem exp_I_mul_kMap_aux {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Complex.exp (I * (kMap lam α)) =
      Complex.exp (I * α) * (lam.exp - Complex.exp (-(I * α))) /
        (lam.exp - Complex.exp (I * α)) := by
  set a : ℝ := lam.exp - α.cos with ha
  set b : ℝ := α.sin with hb
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (exp_sub_cos_pos hlam α).ne'
  have hD1 : lam.exp - Complex.exp (I * α) = a - b * I := by
    rw [exp_I_mul_ofReal, ha, hb]; push_cast; ring
  have hD2 : lam.exp - Complex.exp (-(I * α)) = a + b * I := by
    rw [exp_neg_I_mul_ofReal, ha, hb]; push_cast; ring
  have hth : kMap lam α = α + 2 * Real.arctan (b / a) := rfl
  have h1 : I * (kMap lam α) = I * α + (2 * Real.arctan (b / a) : ℝ) * I := by
    rw [hth]; push_cast; ring
  rw [h1, Complex.exp_add, exp_two_arctan_mul_I, hD1, hD2]
  push_cast
  field_simp

/-! ### Derivative `k' = Ξ_λ`, monotonicity -/

/-- Footnote 5: `k'(α) = Ξ_λ(α) = sinh λ / (cosh λ - cos α)`. -/
theorem hasDerivAt_kMap {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    HasDerivAt (kMap lam) (Xi lam α) α := by
  have ha := (exp_sub_cos_pos hlam α).ne'
  refine ((hasDerivAt_id' α).add ((α.hasDerivAt_sin.div ((hasDerivAt_const α lam.exp).sub α.hasDerivAt_cos) ha).arctan.const_mul 2)).congr_deriv ?_
  have hE : lam.exp ≠ 0 := by simp
  have hs  := α.sin_sq_add_cos_sq
  simp  [Xi, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < (lam.exp - α.cos)^2 + α.sin ^2 := by
    positivity
  have h1'  := hpos.ne'
  have h2' : lam.exp ^ 2 + 1 - 2 * lam.exp * α.cos =
      (lam.exp - α.cos)^2 + α.sin ^2 := by linarith
  field_simp
  grind

theorem deriv_kMap {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : deriv (kMap lam) α = Xi lam α :=
  (hasDerivAt_kMap hlam α).deriv

theorem continuous_kMap {lam : ℝ} (hlam : 0 < lam) : Continuous (kMap lam) :=
  continuous_iff_continuousAt.mpr fun α => (hasDerivAt_kMap hlam α).continuousAt

/-- `k` is strictly increasing on all of `ℝ`. -/
theorem strictMono_kMap {lam : ℝ} (hlam : 0 < lam) : StrictMono (kMap lam) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_kMap hlam) fun α => Xi_pos hlam α

/-- `k` maps `[-π, π]` into itself. -/
theorem mapsTo_kMap {lam : ℝ} (hlam : 0 < lam) :
    MapsTo (kMap lam) (Icc (-Real.pi) Real.pi) (Icc (-Real.pi) Real.pi) := by
  intro α hα
  have hm := (strictMono_kMap hlam).monotone
  constructor
  · calc -Real.pi = kMap lam _ := (kMap_neg_pi lam).symm
      _ ≤ kMap lam α := hm hα.1
  calc kMap lam α ≤ kMap lam Real.pi := hm hα.2
    _ = Real.pi := kMap_pi lam

/-- `k : [-π, π] → [-π, π]` is a bijection (footnote 3: "`k` is invertible"). -/
theorem bijOn_kMap {lam : ℝ} (hlam : 0 < lam) :
    BijOn (kMap lam) (Icc (-Real.pi) Real.pi) (Icc (-Real.pi) Real.pi) := by
  refine ⟨mapsTo_kMap hlam, (strictMono_kMap hlam).injective.injOn, ?_⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have := intermediate_value_Icc hpi (continuous_kMap hlam).continuousOn
  rwa [kMap_neg_pi, kMap_pi] at this

/-- The derivative of `k` is bounded away from `0` and `∞`: it lies between the explicit positive
constants `sinh λ / (cosh λ + 1)` and `sinh λ / (cosh λ - 1)`. -/
theorem Xi_bounds {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    μ.sinh / (μ.cosh + 1) ≤ Xi μ α ∧ Xi μ α ≤ μ.sinh / (μ.cosh - 1) := by
  have h2  := Real.one_lt_cosh.mpr hμ.ne'
  have hc1 := α.cos_le_one
  have hc2 := α.neg_one_le_cos
  unfold Xi
  constructor
  · exact div_le_div_of_nonneg_left (Real.sinh_pos_iff.mpr hμ).le (by linarith) (by linarith)
  gcongr

/-! ### Uniqueness (footnote 3) -/

end PottsDiscontinuity.Bethe
