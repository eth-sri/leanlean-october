module

public import PottsDiscontinuity.Bethe.Theta

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Bethe

open Complex Filter Topology Set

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

/-- `Ξ_μ(α) = sinh μ / (cosh μ - cos α)` (source: `prop:rhoProp`, definition of `Ξ_μ`). -/
def Xi (μ α : ℝ) : ℝ := Real.sinh μ / (Real.cosh μ - Real.cos α)

/-- The map `k = k_λ` of the source: `k_λ(α) = α + 2 arctan (sin α / (e^λ - cos α))`. -/
def kMap (lam α : ℝ) : ℝ :=
  α + 2 * Real.arctan (Real.sin α / (Real.exp lam - Real.cos α))

theorem exp_sub_cos_pos {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : 0 < Real.exp lam - Real.cos α := by
  have := Real.add_one_lt_exp hlam.ne'
  have := Real.cos_le_one α
  linarith

theorem Xi_pos {μ : ℝ} (hμ : 0 < μ) (α : ℝ) : 0 < Xi μ α := by
  unfold Xi
  have h2 : 1 < Real.cosh μ := Real.one_lt_cosh.mpr hμ.ne'
  have := Real.cos_le_one α
  exact div_pos (Real.sinh_pos_iff.mpr hμ) (by linarith)

/-! ### Basic symmetries -/

theorem kMap_zero (lam : ℝ) : kMap lam 0 = 0 := by simp [kMap]

/-- `k` is odd. -/
theorem kMap_neg (lam α : ℝ) : kMap lam (-α) = -kMap lam α := by
  simp [kMap, Real.sin_neg, Real.cos_neg, neg_div, Real.arctan_neg]
  ring

theorem kMap_add_two_pi (lam α : ℝ) : kMap lam (α + 2 * Real.pi) = kMap lam α + 2 * Real.pi := by
  simp [kMap, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- `k(π) = π`. -/
theorem kMap_pi (lam : ℝ) : kMap lam Real.pi = Real.pi := by simp [kMap]

/-- `k(-π) = -π`. -/
theorem kMap_neg_pi (lam : ℝ) : kMap lam (-Real.pi) = -Real.pi := by
  rw [kMap_neg, kMap_pi]

/-! ### The parameter `λ` and analyticity -/

/-- `λ(Δ) = arcosh(-Δ)`: for `Δ < -1` the unique `λ > 0` with `cosh λ = -Δ`. -/
def lamOf (Δ : ℝ) : ℝ := Real.arcosh (-Δ)

theorem lamOf_pos {Δ : ℝ} (hΔ : Δ < -1) : 0 < lamOf Δ :=
  Real.arcosh_pos (by linarith)

theorem cosh_lamOf {Δ : ℝ} (hΔ : Δ < -1) : Real.cosh (lamOf Δ) = -Δ :=
  Real.cosh_arcosh (by linarith)

theorem eq_lamOf {Δ lam : ℝ} (hlam : 0 < lam) (hcosh : Real.cosh lam = -Δ) : lam = lamOf Δ := by
  rw [lamOf, ← hcosh, Real.arcosh_cosh hlam.le]

/-! ### The exponential identity -/

theorem norm_exp_I_mul' (α : ℝ) : ‖Complex.exp (I * (α : ℂ))‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal α

theorem ofReal_sub_ne_zero {E : ℝ} (hE : 1 < E) {w : ℂ} (hw : ‖w‖ = 1) : (E : ℂ) - w ≠ 0 := by
  intro h
  have := sub_eq_zero.mp h
  have h2 : ‖(E : ℂ)‖ = ‖w‖ := by simp_all
  rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
  linarith

theorem ofReal_mul_sub_one_ne_zero {E : ℝ} (hE : 1 < E) {w : ℂ} (hw : ‖w‖ = 1) :
    (E : ℂ) * w - 1 ≠ 0 := by
  intro h
  have := sub_eq_zero.mp h
  have h2 : ‖(E : ℂ) * w‖ = ‖(1 : ℂ)‖ := by simp_all
  rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
  simp_all

/-- The exponential identity of `k` in unit-circle form with `w = e^{iα}` and `E = e^λ`:
`e^{ik(α)} = w (E - w⁻¹) / (E - w)`. -/
theorem exp_I_mul_kMap_aux {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Complex.exp (I * (kMap lam α : ℂ)) =
      Complex.exp (I * α) * ((Real.exp lam : ℂ) - Complex.exp (-(I * α))) /
        ((Real.exp lam : ℂ) - Complex.exp (I * α)) := by
  set a : ℝ := Real.exp lam - Real.cos α with ha
  set b : ℝ := Real.sin α with hb
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (exp_sub_cos_pos hlam α).ne'
  have hD1 : (Real.exp lam : ℂ) - Complex.exp (I * α) = (a : ℂ) - (b : ℂ) * I := by
    simp [exp_I_mul_ofReal, ha, hb] <;> ring
  have hD2 : (Real.exp lam : ℂ) - Complex.exp (-(I * α)) = (a : ℂ) + (b : ℂ) * I := by
    simp [exp_neg_I_mul_ofReal, ha, hb] <;> ring
  have hth : kMap lam α = α + 2 * Real.arctan (b / a) := rfl
  have h1 : I * (kMap lam α : ℂ) = I * α + (((2 * Real.arctan (b / a) : ℝ) : ℂ)) * I := by
    rw [hth]; push_cast; ring
  rw [h1, Complex.exp_add, exp_two_arctan_mul_I, hD1, hD2]
  push_cast
  field_simp

/-! ### Derivative `k' = Ξ_λ`, monotonicity -/

/-- Footnote 5: `k'(α) = Ξ_λ(α) = sinh λ / (cosh λ - cos α)`. -/
theorem hasDerivAt_kMap {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    HasDerivAt (kMap lam) (Xi lam α) α := by
  have ha := (exp_sub_cos_pos hlam α).ne'
  have h1 : HasDerivAt (fun x => Real.sin x / (Real.exp lam - Real.cos x))
      ((Real.cos α * (Real.exp lam - Real.cos α) - Real.sin α * (0 - -Real.sin α)) /
        (Real.exp lam - Real.cos α) ^ 2) α :=
    (Real.hasDerivAt_sin α).div ((hasDerivAt_const α (Real.exp lam)).sub (Real.hasDerivAt_cos α)) ha
  have h2 := (h1.arctan.const_mul 2)
  have h3 := (hasDerivAt_id' α).add h2
  refine h3.congr_deriv ?_
  have hs := Real.sin_sq_add_cos_sq α
  simp [Xi, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have h2' : Real.exp lam ^ 2 + 1 - 2 * Real.exp lam * Real.cos α =
      (Real.exp lam - Real.cos α)^2 + Real.sin α ^2 := by linarith
  field_simp
  rw [h2']
  field_simp
  linarith

theorem deriv_kMap {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : deriv (kMap lam) α = Xi lam α :=
  (hasDerivAt_kMap hlam α).deriv

theorem continuous_kMap {lam : ℝ} (hlam : 0 < lam) : Continuous (kMap lam) :=
  continuous_iff_continuousAt.mpr fun α => (hasDerivAt_kMap hlam α).continuousAt

/-- `k` is strictly increasing on all of `ℝ`. -/
theorem strictMono_kMap {lam : ℝ} (hlam : 0 < lam) : StrictMono (kMap lam) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_kMap hlam) (fun α => Xi_pos hlam α)

/-- `k` maps `[-π, π]` into itself. -/
theorem mapsTo_kMap {lam : ℝ} (hlam : 0 < lam) :
    MapsTo (kMap lam) (Icc (-Real.pi) Real.pi) (Icc (-Real.pi) Real.pi) := by
  intro α hα
  have hm := (strictMono_kMap hlam).monotone
  constructor
  · calc -Real.pi = kMap lam (-Real.pi) := (kMap_neg_pi lam).symm
      _ ≤ kMap lam α := hm hα.1
  · calc kMap lam α ≤ kMap lam Real.pi := hm hα.2
      _ = Real.pi := kMap_pi lam

/-- `k : [-π, π] → [-π, π]` is a bijection (footnote 3: "`k` is invertible"). -/
theorem bijOn_kMap {lam : ℝ} (hlam : 0 < lam) :
    BijOn (kMap lam) (Icc (-Real.pi) Real.pi) (Icc (-Real.pi) Real.pi) := by
  refine ⟨mapsTo_kMap hlam, (strictMono_kMap hlam).injective.injOn, ?_⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have := intermediate_value_Icc hpi (continuous_kMap hlam).continuousOn
  rw [kMap_neg_pi, kMap_pi] at this
  exact this

/-- The derivative of `k` is bounded away from `0` and `∞`: it lies between the explicit positive
constants `sinh λ / (cosh λ + 1)` and `sinh λ / (cosh λ - 1)`. -/
theorem Xi_bounds {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    Real.sinh μ / (Real.cosh μ + 1) ≤ Xi μ α ∧ Xi μ α ≤ Real.sinh μ / (Real.cosh μ - 1) := by
  have h1 := Real.sinh_pos_iff.mpr hμ
  have h2 := Real.one_lt_cosh.mpr hμ.ne'
  have hc1 := Real.cos_le_one α
  have hc2 := Real.neg_one_le_cos α
  unfold Xi
  constructor
  · exact div_le_div_of_nonneg_left h1.le (by linarith) (by linarith)
  · exact div_le_div_of_nonneg_left h1.le (by linarith) (by linarith)

/-! ### Uniqueness (footnote 3) -/

/-!
# Footnote 5: `Θ(k(α), k(β))` and the derivative identities

For `Δ < -1` and `λ > 0` with `cosh λ = -Δ`, the Bethe phase composed with the change of variable
`x = k(α)`, `y = k(β)` is a function of `α - β` only:

  `Θ_Δ(k_λ(α), k_λ(β)) = -k_{2λ}(α - β)`   for all real `α, β`

(`theta_kMap_kMap`; equivalently `exp(-iΘ(k(α),k(β))) = (e^{2λ} - e^{-i(α-β)}) /
(e^{2λ - i(α-β)} - 1)`, the Möbius identity which the source only records in a commented-out
draft).  Differentiating, with `k_{2λ}' = Ξ_{2λ}`, gives the identities of footnote 5,

  `Ξ_{2λ}(α - β) = -d/dα Θ(k(α),k(β)) = d/dβ Θ(k(α),k(β))`,

equivalently `∂₁Θ(k(α),k(β)) = -Ξ_{2λ}(α-β)/k'(α)` and `∂₂Θ(k(α),k(β)) = Ξ_{2λ}(α-β)/k'(β)`
(`k' = Ξ_λ`).  All statements hold for every real `α, β` (in particular on `[-π, π]`).
-/

/-! ### Algebra -/

theorem key_algebra {K : Type*} [Field K] (E w w' u v : K) (hE : E ≠ 0) (hE2 : E ^ 2 - 1 ≠ 0)
    (hu : u = (E * w - 1) / (E - w)) (hv : v = (E * w' - 1) / (E - w'))
    (h1 : E - w ≠ 0) (h2 : E * w - 1 ≠ 0) (h3 : E - w' ≠ 0) (h4 : E * w' - 1 ≠ 0)
    (h5 : E ^ 2 * w' - w ≠ 0) (h6 : E ^ 2 * w - w' ≠ 0) (hw' : w' ≠ 0) :
    u / v * ((u⁻¹ + v + (E + E⁻¹)) / (u + v⁻¹ + (E + E⁻¹))) =
      (E ^ 2 * (w / w') - 1) / (E ^ 2 - w / w') := by
  have hden : u + v⁻¹ + (E + E⁻¹) =
      (E ^ 2 - 1) * (E ^ 2 * w' - w) / (E * (E - w) * (E * w' - 1)) := by
    rw [hu, hv]
    field_simp
    ring
  have hnum : u⁻¹ + v + (E + E⁻¹) =
      (E ^ 2 - 1) * (E ^ 2 * w - w') / (E * (E - w') * (E * w - 1)) := by
    rw [hu, hv]
    field_simp
    ring
  rw [hden, hnum, hu, hv]
  field_simp

theorem ofReal_mul_sub_ne_zero {r : ℝ} (hr : 1 < r) {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) :
    (r : ℂ) * w' - w ≠ 0 := by
  intro h
  have := sub_eq_zero.mp h
  have h2 : ‖(r : ℂ) * w'‖ = ‖w‖ := by simp_all
  rw [norm_mul, hw, hw', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
  linarith

/-- `e^{ik(α)} = (E w - 1)/(E - w)` with `w = e^{iα}`, `E = e^λ`. -/
theorem exp_I_mul_kMap_unit {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    Complex.exp (I * (kMap lam α : ℂ)) =
      ((Real.exp lam : ℂ) * Complex.exp (I * α) - 1) /
        ((Real.exp lam : ℂ) - Complex.exp (I * α)) := by
  grind [exp_I_mul_kMap_aux, Complex.exp_neg, ofReal_sub_ne_zero, Complex.exp_ne_zero]

theorem cosh_eq_neg_iff_lt {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : Real.cosh lam = -Δ) : Δ < -1 := by
  have := Real.one_lt_cosh.mpr hlam.ne'
  linarith

/-! ### The Möbius identity for `Θ(k(α), k(β))` -/

/-- `exp(-iΘ(k(α),k(β))) = e^{i k_{2λ}(α-β)} = (e^{2λ} - e^{-i(α-β)}) / (e^{2λ-i(α-β)} - 1)`. -/
theorem exp_neg_I_theta_kMap {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : Real.cosh lam = -Δ)
    (α β : ℝ) :
    Complex.exp (-(I * (theta Δ (kMap lam α) (kMap lam β) : ℂ))) =
      Complex.exp (I * (kMap (2 * lam) (α - β) : ℂ)) := by
  have hlam2 : 0 < 2 * lam := by linarith
  have hE : (1 : ℝ) < Real.exp lam := by simpa
  have hE2 : (1 : ℝ) < Real.exp lam ^ 2 := by nlinarith
  have hw := norm_exp_I_mul' α
  have hw' := norm_exp_I_mul' β
  rw [exp_neg_I_theta (cosh_eq_neg_iff_lt hlam hΔ), thetaRhs, exp_I_mul_kMap_unit hlam2]
  have e1 : Complex.exp (I * (((kMap lam α : ℝ) : ℂ) - ((kMap lam β : ℝ) : ℂ))) =
      Complex.exp (I * (kMap lam α : ℂ)) / Complex.exp (I * (kMap lam β : ℂ)) := by
    rw [mul_sub, Complex.exp_sub]
  have hd : 2 * (Δ : ℂ) = -((Real.exp lam : ℂ) + (Real.exp lam : ℂ)⁻¹) := by
    have h1 : Δ = -((Real.exp lam + (Real.exp lam)⁻¹) / 2) := by
      have := Real.cosh_eq lam
      rw [Real.exp_neg] at this
      linarith
    rw [h1]
    push_cast
    ring
  have e4 : Complex.exp (I * (((α - β : ℝ) : ℂ))) = Complex.exp (I * α) / Complex.exp (I * β) := by
    simp [mul_sub, Complex.exp_sub]
  have e5 : (Real.exp (2 * lam) : ℂ) = (Real.exp lam : ℂ) ^ 2 := by
    simp [two_mul, Real.exp_add] <;> ring
  rw [e1, Complex.exp_neg _, Complex.exp_neg _, hd, sub_neg_eq_add, sub_neg_eq_add, e4, e5]
  set E : ℂ := (Real.exp lam : ℂ) with hEdef
  have hE2c : E ^ 2 - 1 ≠ 0 := by
    have h : E ^ 2 - 1 = (((Real.exp lam ^ 2 - 1 : ℝ)) : ℂ) := by
      simp [hEdef]
    rw [h]
    exact Complex.ofReal_ne_zero.mpr (by linarith : Real.exp lam ^ 2 - 1 ≠ 0)
  have hE2r : (((Real.exp lam ^ 2 : ℝ)) : ℂ) = E ^ 2 := by simp [hEdef]
  have a5 := ofReal_mul_sub_ne_zero hE2 hw hw'
  have a6 := ofReal_mul_sub_ne_zero hE2 hw' hw
  rw [hE2r] at a5 a6
  have := key_algebra E (Complex.exp (I * α)) (Complex.exp (I * β))
    (Complex.exp (I * (kMap lam α : ℂ))) (Complex.exp (I * (kMap lam β : ℂ)))
    (by
      simp_all) hE2c (exp_I_mul_kMap_unit hlam α) (exp_I_mul_kMap_unit hlam β) (ofReal_sub_ne_zero hE hw) (ofReal_mul_sub_one_ne_zero hE hw) (ofReal_sub_ne_zero hE hw') (ofReal_mul_sub_one_ne_zero hE hw') a5 a6 (Complex.exp_ne_zero (I * (β : ℂ)))
  assumption

/-- Footnote 5 (integrated form): `Θ_Δ(k_λ(α), k_λ(β)) = -k_{2λ}(α - β)`, for `Δ < -1`,
`λ > 0`, `cosh λ = -Δ`, and all real `α, β`. -/
theorem theta_kMap_kMap {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : Real.cosh lam = -Δ) (α β : ℝ) :
    theta Δ (kMap lam α) (kMap lam β) = -kMap (2 * lam) (α - β) := by
  have key : (fun p : ℝ × ℝ => theta Δ (kMap lam p.1) (kMap lam p.2)) =
      fun p : ℝ × ℝ => -kMap (2 * lam) (p.1 - p.2) := by
    refine eq_of_exp_eq (X := ℝ × ℝ) ?_ ?_ ?_ (0, 0) ?_
    · exact (continuous_theta
      (cosh_eq_neg_iff_lt hlam hΔ)).comp (((continuous_kMap hlam).comp continuous_fst).prodMk ((continuous_kMap hlam).comp continuous_snd))
    · exact ((continuous_kMap (by linarith)).comp (continuous_fst.sub continuous_snd)).neg
    · intro p
      have h2 : Complex.exp (((-kMap (2 * lam) (p.1 - p.2) : ℝ) : ℂ) * I) =
          (Complex.exp (I * (kMap (2 * lam) (p.1 - p.2) : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      rw [h2, ← exp_neg_I_theta_kMap hlam hΔ p.1 p.2, Complex.exp_neg, inv_inv, mul_comm]
    · simp [kMap_zero, theta_self]
  exact congrFun key (α, β)

/-! ### The derivative identities of footnote 5 -/

/-- `d/dα Θ(k(α), k(β)) = -Ξ_{2λ}(α - β)`. -/
theorem hasDerivAt_theta_kMap_left {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : Real.cosh lam = -Δ)
    (α β : ℝ) :
    HasDerivAt (fun a => theta Δ (kMap lam a) (kMap lam β)) (-Xi (2 * lam) (α - β)) α := by
  rw [funext fun a => theta_kMap_kMap hlam hΔ a β]
  exact ((hasDerivAt_kMap (by linarith) (α - β)).comp_sub_const α β).neg

/-- Chain-rule form: `∂₁Θ(k(α), k(β)) = -Ξ_{2λ}(α - β) / k'(α)` with `k' = Ξ_λ`. -/
theorem deriv_theta_left_kMap {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : Real.cosh lam = -Δ)
    (α β : ℝ) :
    deriv (fun s => theta Δ s (kMap lam β)) (kMap lam α) =
      -Xi (2 * lam) (α - β) / Xi lam α := by
  have h2 :=
    (analyticAt_theta_left
      (cosh_eq_neg_iff_lt hlam hΔ) (kMap lam α) (kMap lam β)).differentiableAt.hasDerivAt.comp α (hasDerivAt_kMap hlam α)
  have h4 := h2.unique (hasDerivAt_theta_kMap_left hlam hΔ α β)
  have hpos := Xi_pos hlam α
  field_simp
  linarith

end PottsDiscontinuity.Bethe
