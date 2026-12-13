/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Reflection.EndpointContinuity

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology

/-!
# The analytic γ/2-crossing multiplier on the diagonal

Along `α' = α = a` the Gauss parameters of the γ/2 crossing (`χ = γ/2`) are
`A = (γ/4)(2a + ε - Q - γ) - 1/2`, `B = (γ/4)(ε - γ/2)`, `C = 1 - (γ/2)(Q - a)`,
`A + B - C = y = γε/2 - γ²/4 - 1` and `2 + γ²/4 - γε/2 = 1 - y`. With `x = (2a + ε - γ/2 - 2Q)/γ`
one has `A = (γ²/4) x`, so on the crossing region `x > 0`
`Γ(x+1)/Γ(x) · l(A) = (4/γ²) Γ(A+1)/Γ(1-A)` and `l(y) l(1-y) = 1`. The multiplier
`gammaHalfUnitCrossingMultiplier` is therefore the restriction of the function
`T(z) = -(4π/γ²) Γ(A(z)+1) Γ(1-A(z))⁻¹ l(B) l(C(z))⁻¹ (l(-γ²/4) l(γε/2))⁻¹`, which is holomorphic on
`γ/2 < Re z < Q` (in particular across the crossing edge `x = 0`, where the real formula takes the
value `0/0`). As `ε ↓ γ/2`, `(ε - γ/2) l(B) → 4/γ`.
-/

/-- The Gauss parameter `A` on the diagonal, as a function of the charge. -/
def crossA (γ ε : ℝ) (z : ℂ) : ℂ :=
  (γ / 4 : ℂ) * (2 * z + ε - Q γ - γ) - 1 / 2

/-- The Gauss parameter `C` on the diagonal. -/
def crossC (γ : ℝ) (z : ℂ) : ℂ := 1 - (γ / 2 : ℂ) * (Q γ - z)

/-- The analytic γ/2-crossing multiplier on the diagonal. -/
def crossingMultiplierDiag (γ ε : ℝ) (z : ℂ) : ℂ :=
  -(4 * Real.pi / γ ^ 2 : ℂ) * Complex.Gamma (crossA γ ε z + 1) *
    (Complex.Gamma (1 - crossA γ ε z))⁻¹ * lFun ((γ / 4 * (ε - γ / 2) : ℝ) : ℂ) *
    (lFun (crossC γ z))⁻¹ * (lFun (-(γ : ℂ) ^ 2 / 4) * lFun ((γ : ℂ) * ε / 2))⁻¹

/-- `l` at a real point is the real ratio of Gamma values. -/
theorem lFun_ofReal (r : ℝ) :
    lFun r = (Real.Gamma r / Real.Gamma (1 - r) : ℝ) := by
  simp only [lFun, show 1 - r = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast
  ring

theorem lFun_ofReal_re (r : ℝ) : (lFun r).re = Real.Gamma r / Real.Gamma (1 - r) := by
  rw [lFun_ofReal, Complex.ofReal_re]

/-- A real number strictly between two consecutive integers is not a non-positive integer. -/
theorem real_ne_neg_nat_of_frac {r : ℝ} {k : ℤ} (h1 : k < r) (h2 : r < k + 1) :
    ∀ m : ℕ, r ≠ -m := by
  intro m hm
  rw [hm] at h1 h2
  have h3 : k < -m := by exact_mod_cast h1
  have h4 : -m < k + 1 := by exact_mod_cast h2
  omega

/-- The real `l`-function `l(r) = Γ(r)/Γ(1-r)`. -/
def lR (r : ℝ) : ℝ := Real.Gamma r / Real.Gamma (1 - r)

theorem lFun_ofReal_eq_lR (r : ℝ) : lFun r = lR r := lFun_ofReal r

theorem lFun_ofReal_re_eq_lR (r : ℝ) : (lFun r).re = lR r := lFun_ofReal_re r

/-- `l` is nonzero on `(0, 1)`. -/
theorem lR_ne_zero_of_mem_unit {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : lR r ≠ 0 :=
  div_ne_zero (Real.Gamma_pos_of_pos h0).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- `l` is nonzero on `(-1, 0)`. -/
theorem lR_ne_zero_of_mem_neg {r : ℝ} (h0 : -1 < r) (h1 : r < 0) : lR r ≠ 0 := by
  refine div_ne_zero (Real.Gamma_ne_zero (real_ne_neg_nat_of_frac (k := -1) ?_ ?_))
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  · push_cast
    linarith
  · push_cast
    linarith

/-- `l(y) l(1-y) = 1` on `(-1, 0)`. -/
theorem lR_mul_lR_one_sub {y : ℝ} (h0 : -1 < y) (h1 : y < 0) : lR y * lR (1 - y) = 1 := by
  have hy1 : ∀ m : ℕ, y ≠ -m := real_ne_neg_nat_of_frac (k := -1) (by push_cast; linarith)
    (by push_cast; linarith)
  have hy2 : Real.Gamma (1 - y) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have := Real.Gamma_ne_zero hy1
  unfold lR
  rw [sub_sub_cancel]
  field_simp

/-- The pure algebra of the multiplier identity, over opaque values. -/
theorem multiplier_algebra {μ π x γ GA1 G1A lA lB lC ly l1y lm le : ℝ} (hμ : μ ≠ 0)
    (hly : ly * l1y = 1) (hlA : x * lA = 4 / γ ^ 2 * (GA1 / G1A)) :
    μ⁻¹ * x * (-μ * π * (lA * lB) / (lC * ly * lm * le * l1y)) =
      -(4 * π / γ ^ 2) * GA1 * G1A⁻¹ * lB * lC⁻¹ * (lm * le)⁻¹ := by
  conv_lhs => rhs; rhs; equals lC * lm * le * (ly * l1y) => ring
  rw [hly, mul_one]
  trans μ⁻¹ * μ * (-π * (x * lA) * lB / (lC * lm * le))
  · ring
  trans -π * (4 / γ ^ 2 * (GA1 / G1A)) * lB / (lC * lm * le)
  · grind
  ring

/-- The bounds on the diagonal parameters. -/
theorem cross_bounds {γ ε : ℝ} (hγ : 0 < γ) (hε₁ : γ / 2 < ε)
    (hε₂ : ε < 2 / γ) :
    (-1 < γ * ε / 2 - γ ^ 2 / 4 - 1 ∧ γ * ε / 2 - γ ^ 2 / 4 - 1 < 0) ∧
      (0 < γ * ε / 2 ∧ γ * ε / 2 < 1) ∧ (-1 < -(γ ^ 2) / 4 ∧ -(γ ^ 2) / 4 < 0) ∧
      (0 < γ / 4 * (ε - γ / 2) ∧ γ / 4 * (ε - γ / 2) < 1) := by
  have h1 := mul_lt_mul_of_pos_left hε₁ hγ
  have h2 : γ * ε / 2 < 1 := by
    have := mul_lt_mul_of_pos_left hε₂ hγ
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hγ.ne'] at this
    linarith
  have h3 : 0 < γ ^ 2 := by positivity
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, h2⟩, ⟨by linarith, by linarith⟩,
    ⟨by nlinarith, by nlinarith⟩⟩

/-- **The unit crossing multiplier on the crossing region, in closed form.** -/
theorem gammaHalfUnitCrossingMultiplier_diag_real {γ μ ε a : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hε₁ : γ / 2 < ε) (hε₂ : ε < 2 / γ)
    (hx : 0 < (2 * a + ε - γ / 2 - 2 * Q γ) / γ) :
    gammaHalfUnitCrossingMultiplier γ μ a ε a =
      -(4 * Real.pi / γ ^ 2) * Real.Gamma (γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) + 1) *
        (Real.Gamma (1 - γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ)))⁻¹ *
        lR (γ / 4 * (ε - γ / 2)) * (lR (1 - γ / 2 * (Q γ - a)))⁻¹ *
        (lR (-(γ ^ 2) / 4) * lR (γ * ε / 2))⁻¹ := by
  /- The Gauss parameters of the diagonal γ/2 crossing. -/
  have gaussParameters_diag :
      gaussParameterA γ (γ / 2) a ε a = γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) ∧
        gaussParameterB γ (γ / 2) a ε a = γ / 4 * (ε - γ / 2) ∧
        gaussParameterC γ (γ / 2) a = 1 - γ / 2 * (Q γ - a) ∧
        gaussParameterA γ (γ / 2) a ε a + gaussParameterB γ (γ / 2) a ε a -
            gaussParameterC γ (γ / 2) a = γ * ε / 2 - γ ^ 2 / 4 - 1 := by
    unfold gaussParameterA gaussParameterB gaussParameterC Q
    refine ⟨by field_simp; ring, by field_simp; ring, by ring, by ring⟩
  obtain ⟨hA, hB, hC, hy⟩ := gaussParameters_diag
  obtain ⟨hyb, -, -, -⟩ := cross_bounds hγ hε₁ hε₂
  have hden : (a + a + ε - γ / 2 - 2 * Q γ) / γ = (2 * a + ε - γ / 2 - 2 * Q γ) / γ := by
    ring_nf
  have hApos : 0 < γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) := by positivity
  unfold gammaHalfUnitCrossingMultiplier gammaHalfCrossingMultiplier
  conv_lhs => lhs; rhs; lhs; rhs; equals (2 * a + ε - γ / 2 - 2 * Q γ) / γ + 1 =>
    field_simp
    ring
  rw [hden, Real.Gamma_add_one hx.ne', mul_div_assoc,
    div_self (Real.Gamma_pos_of_pos hx).ne', mul_one, hy, hA, hB, hC]
  conv_lhs => rhs; rhs; rhs; rhs; rhs; rhs; equals 1 - (γ * ε / 2 - γ ^ 2 / 4 - 1) => ring
  simp only [lFun_ofReal_re_eq_lR]
  exact multiplier_algebra hμ.ne' (lR_mul_lR_one_sub hyb.1 hyb.2) (by
    unfold lR
    rw [Real.Gamma_add_one hApos.ne']
    field_simp)

/-- The real closed form of the analytic multiplier at a real charge. -/
def crossingMultiplierReal (γ ε a : ℝ) : ℝ :=
  -(4 * Real.pi / γ ^ 2) * Real.Gamma (γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) + 1) *
    (Real.Gamma (1 - γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ)))⁻¹ *
    lR (γ / 4 * (ε - γ / 2)) * (lR (1 - γ / 2 * (Q γ - a)))⁻¹ *
    (lR (-(γ ^ 2) / 4) * lR (γ * ε / 2))⁻¹

theorem crossA_ofReal {γ : ℝ} (hγ : 0 < γ) (ε a : ℝ) :
    crossA γ ε a = (γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) := by
  unfold crossA
  have hγ0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [Q]
  push_cast
  field_simp
  ring

/-- **The analytic multiplier at a real charge is the real closed form.** -/
theorem crossingMultiplierDiag_ofReal {γ : ℝ} (hγ : 0 < γ) (ε a : ℝ) :
    crossingMultiplierDiag γ ε a = crossingMultiplierReal γ ε a := by
  unfold crossingMultiplierDiag crossingMultiplierReal crossC
  rw [crossA_ofReal hγ]
  conv_lhs => lhs; rhs; rhs; rhs; equals ((1 - γ / 2 * (Q γ - a) : ℝ) : ℂ) => push_cast; ring
  rw [show (-γ ^ 2 / 4) = ((-(γ ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring,
    show (γ * ε / 2) = ((γ * ε / 2 : ℝ) : ℂ) by push_cast; ring, lFun_ofReal_eq_lR,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
  conv_lhs => lhs; lhs; lhs; lhs; rhs; rhs; equals ((γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) + 1 : ℝ) : ℂ) =>
    push_cast; ring
  conv_lhs => lhs; lhs; lhs; rhs; rhs; rhs; equals ((1 - γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ) : ℝ) : ℂ) =>
    push_cast; ring
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  ring

/-- The strip `γ/2 < Re z < Q` of the reflection charges. -/
def reflectionStrip (γ : ℝ) : Set ℂ := {z | γ / 2 < z.re ∧ z.re < Q γ}

theorem isOpen_reflectionStrip (γ : ℝ) : IsOpen (reflectionStrip γ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- A complex number of positive real part is not a non-positive integer. -/
theorem ne_neg_nat_of_re_pos {w : ℂ} (h : 0 < w.re) : ∀ m : ℕ, w ≠ -m := by
  intro m hm
  rw [hm] at h
  simp only [Complex.neg_re, Complex.natCast_re] at h
  linarith

theorem crossA_add_one_re (γ ε : ℝ) (z : ℂ) :
    (crossA γ ε z + 1).re = γ / 4 * (2 * z.re + ε - Q γ - γ) + 1 / 2 := by
  unfold crossA
  simp [Complex.mul_re]
  ring

theorem one_sub_crossC_re (γ : ℝ) (z : ℂ) : (1 - crossC γ z).re = γ / 2 * (Q γ - z.re) := by
  unfold crossC
  simp

/-- `l(w)⁻¹ = Γ(1-w) Γ(w)⁻¹`. -/
theorem lFun_inv (w : ℂ) : (lFun w)⁻¹ = Complex.Gamma (1 - w) * (Complex.Gamma w)⁻¹ := by
  unfold lFun
  rw [inv_div, div_eq_mul_inv]

/-- **The analytic multiplier is holomorphic on the reflection strip** (for `ε > γ/2`). -/
theorem differentiableOn_crossingMultiplierDiag {γ ε : ℝ} (hγ : 0 < γ) (hε₁ : γ / 2 < ε) :
    DifferentiableOn ℂ (crossingMultiplierDiag γ ε) (reflectionStrip γ) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hA : DifferentiableAt ℂ (crossA γ ε · + 1) z := by
    unfold crossA
    fun_prop
  have hApos : 0 < (crossA γ ε z + 1).re := by
    rw [crossA_add_one_re]
    have h1 : γ / 4 * (2 * (γ / 2) + ε - Q γ - γ) < γ / 4 * (2 * z.re + ε - Q γ - γ) :=
      mul_lt_mul_of_pos_left (by linarith [hz.1]) (by positivity)
    have h2 : γ / 4 * (2 * (γ / 2) + ε - Q γ - γ) + 1 / 2 = γ / 4 * (ε - γ / 2) := by
      rw [Q]
      field_simp
      ring
    have h3 : 0 < γ / 4 * (ε - γ / 2) := mul_pos (by positivity) (by linarith)
    linarith
  have hGA :=
    (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hApos)).comp z hA
  have hG1A : DifferentiableAt ℂ (fun w => (Complex.Gamma (1 - crossA γ ε w))⁻¹) z := by
    exact (Complex.differentiable_one_div_Gamma _).comp z (by
      unfold crossA
      fun_prop)
  have hlC : DifferentiableAt ℂ (fun w => (lFun (crossC γ w))⁻¹) z := by
    simp_rw [lFun_inv]
    exact ((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos (by
      rw [one_sub_crossC_re]
      exact mul_pos (by positivity) (by linarith [hz.2])))).comp z (by
      unfold crossC
      fun_prop)).mul
      ((Complex.differentiable_one_div_Gamma _).comp z (by
        unfold crossC
        fun_prop))
  show DifferentiableAt ℂ (crossingMultiplierDiag γ ε) z
  unfold crossingMultiplierDiag
  fun_prop

/-!
# The diagonal γ/2 crossing, continued in the charge

The unit-volume γ/2 crossing on the diagonal `α' = α = a` holds on the crossing region
`2Q < 2a + ε - γ/2`. Both sides are restrictions of holomorphic functions of `a`: the left side is
the holomorphic extension of `C̄` (`unitVolumeStructureConstant_holomorphic_near_extended_domain`)
along `z ↦ (z - γ/2, ε, z)`, the right side the analytic multiplier times the extension along
`z ↦ (z, ε + γ/2, z)`. Both triples lie in the extended domain for `γ/4 + ε/2 < a < Q`, an interval
containing the crossing region, so the identity theorem continues the crossing to that whole
interval.
-/

/-- Sufficient linear conditions for the extended Seiberg bounds. -/
theorem extendedSeiberg3_of_lt {γ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (h₁ : α₁ < Q γ) (h₂ : α₂ < Q γ)
    (h₃ : α₃ < Q γ) (h0 : 2 * Q γ - (α₁ + α₂ + α₃) < 4 / γ)
    (hk₁ : 2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₁))
    (hk₂ : 2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₂))
    (hk₃ : 2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₃)) :
    ExtendedSeiberg3 γ α₁ α₂ α₃ := by
  refine ⟨h₁, h₂, h₃, ?_⟩
  conv_lhs => equals (2 * Q γ - (α₁ + α₂ + α₃)) / γ =>
    unfold sExp
    ring
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
  · have h := div_lt_div_of_pos_right h0 hγ
    rwa [div_div, ← sq] at h
  · have h := div_lt_div_of_pos_right hk₁ hγ
    grind
  · have h := div_lt_div_of_pos_right hk₂ hγ
    grind
  · have h := div_lt_div_of_pos_right hk₃ hγ
    grind

/-- The shifted triple `(a - γ/2, ε, a)` is in the extended domain for `γ/4 + ε/2 < a < Q`. -/
theorem extendedSeiberg3_shift {γ ε a : ℝ} (hγ : 0 < γ) (hε₁ : γ / 2 < ε) (hε₂ : ε < 2 / γ)
    (ha₁ : γ / 4 + ε / 2 < a) (ha₂ : a < Q γ) : ExtendedSeiberg3 γ (a - γ / 2) ε a := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hQ2 : 2 * Q γ = 4 / γ + γ := by
    rw [hQ]
    ring
  refine extendedSeiberg3_of_lt hγ (by linarith) (by linarith) ha₂ ?_ ?_ ?_ ?_ <;>
    linarith

/-- The raised triple `(a, ε + γ/2, a)` is in the extended domain for `γ/4 + ε/2 < a < Q`. -/
theorem extendedSeiberg3_raise {γ ε a : ℝ} (hγ : 0 < γ) (hε₁ : γ / 2 < ε) (hε₂ : ε < 2 / γ)
    (ha₁ : γ / 4 + ε / 2 < a) (ha₂ : a < Q γ) : ExtendedSeiberg3 γ a (ε + γ / 2) a := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hQ2 : 2 * Q γ = 4 / γ + γ := by
    rw [hQ]
    ring
  refine extendedSeiberg3_of_lt hγ ha₂ (by linarith) ha₂ ?_ ?_ ?_ ?_ <;> linarith

/-- The charge triple `(z - γ/2, ε, z)`. -/
def shiftTriple (γ ε : ℝ) (z : ℂ) : Fin 3 → ℂ := ![z - (γ : ℂ) / 2, (ε : ℂ), z]

/-- The charge triple `(z, ε + γ/2, z)`. -/
def raiseTriple (γ ε : ℝ) (z : ℂ) : Fin 3 → ℂ := ![z, (ε : ℂ) + (γ : ℂ) / 2, z]

theorem differentiable_shiftTriple (γ ε : ℝ) : Differentiable ℂ (shiftTriple γ ε) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id.sub_const _
  · exact differentiable_const _
  · exact differentiable_id

theorem differentiable_raiseTriple (γ ε : ℝ) : Differentiable ℂ (raiseTriple γ ε) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_id

theorem shiftTriple_ofReal (γ ε t : ℝ) :
    shiftTriple γ ε t = complexifyNCharges ![t - γ / 2, ε, t] := by
  funext i
  fin_cases i <;> simp [shiftTriple, complexifyNCharges]

theorem raiseTriple_ofReal (γ ε t : ℝ) :
    raiseTriple γ ε t = complexifyNCharges ![t, ε + γ / 2, t] := by
  funext i
  fin_cases i <;> simp [raiseTriple, complexifyNCharges]

/-- **The diagonal γ/2 crossing, continued in the charge** from the crossing region
`2Q < 2a + ε - γ/2` to `γ/4 + ε/2 < a < Q`, by the identity theorem. -/
theorem unitVolume_crossing_diag_continued {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (M : Ω → MeasureTheory.Measure ℂ) {γ ε : ℝ} (hγ : 0 < γ)
    (hε₁ : γ / 2 < ε) (hε₂ : ε < 2 / γ)
    (hCross : ∀ a : ℝ, a < Q γ → 2 * Q γ < a + a + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (a - γ / 2) ε a =
        gammaHalfUnitCrossingMultiplier γ 1 a ε a *
          unitVolumeStructureConstant P M γ a (ε + γ / 2) a)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {a : ℝ} (ha₁ : γ / 4 + ε / 2 < a) (ha₂ : a < Q γ) :
    unitVolumeStructureConstant P M γ (a - γ / 2) ε a =
      crossingMultiplierReal γ ε a * unitVolumeStructureConstant P M γ a (ε + γ / 2) a := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have h2γ : 0 < 2 / γ := by positivity
  set J : Set ℝ := Ioo (γ / 4 + ε / 2) (Q γ) with hJ
  -- the domain of both holomorphic sides
  set D : Set ℂ := reflectionStrip γ ∩ shiftTriple γ ε ⁻¹' V₃ ∩ raiseTriple γ ε ⁻¹' V₃ with hD
  have hDo : IsOpen D := ((isOpen_reflectionStrip γ).inter
    (hV₃.preimage (differentiable_shiftTriple γ ε).continuous)).inter
      (hV₃.preimage (differentiable_raiseTriple γ ε).continuous)
  have hS : ∀ t ∈ J, f₃ (shiftTriple γ ε (t : ℂ)) =
      (unitVolumeStructureConstant P M γ (t - γ / 2) ε t : ℂ) := fun t ht => by
    rw [shiftTriple_ofReal]
    exact hf₃eq _ (extendedSeiberg3_shift hγ hε₁ hε₂ ht.1 ht.2)
  have hR : ∀ t ∈ J, f₃ (raiseTriple γ ε (t : ℂ)) =
      (unitVolumeStructureConstant P M γ t (ε + γ / 2) t : ℂ) := fun t ht => by
    rw [raiseTriple_ofReal]
    exact hf₃eq _ (extendedSeiberg3_raise hγ hε₁ hε₂ ht.1 ht.2)
  have hJD : ∀ t ∈ J, (t : ℂ) ∈ D := fun t ht => by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Complex.ofReal_re]
      linarith [ht.1]
    · exact ht.2
    · change _ ∈ V₃
      rw [shiftTriple_ofReal]
      exact hV₃mem _ (extendedSeiberg3_shift hγ hε₁ hε₂ ht.1 ht.2)
    · change _ ∈ V₃
      rw [raiseTriple_ofReal]
      exact hV₃mem _ (extendedSeiberg3_raise hγ hε₁ hε₂ ht.1 ht.2)
  -- the two holomorphic sides
  set g₁ : ℂ → ℂ := fun z => f₃ (shiftTriple γ ε z) with hg₁
  set g₂ : ℂ → ℂ := fun z => crossingMultiplierDiag γ ε z * f₃ (raiseTriple γ ε z) with hg₂
  have hg₁d : DifferentiableOn ℂ g₁ D :=
    hf₃.comp (differentiable_shiftTriple γ ε).differentiableOn fun _ hz => hz.1.2
  have hg₂d : DifferentiableOn ℂ g₂ D :=
    ((differentiableOn_crossingMultiplierDiag hγ hε₁).mono fun _ hz => hz.1.1).mul
      (hf₃.comp (differentiable_raiseTriple γ ε).differentiableOn fun _ hz => hz.2)
  -- they agree on the crossing region
  have hcross : ∀ t : ℝ, Q γ - (ε - γ / 2) / 2 < t → t < Q γ → g₁ t = g₂ t := by
    intro t ht1 ht2
    have htJ : t ∈ J := ⟨by linarith, ht2⟩
    have hx : 0 < (2 * t + ε - γ / 2 - 2 * Q γ) / γ := div_pos (by linarith) hγ
    simp [hg₁, hg₂, hS t htJ, hR t htJ, hCross t ht2 (by linarith), Complex.ofReal_mul,
      show gammaHalfUnitCrossingMultiplier γ (1) t ε t = crossingMultiplierDiag γ ε t by
          rw [crossingMultiplierDiag_ofReal hγ,
            gammaHalfUnitCrossingMultiplier_diag_real hγ one_pos hε₁ hε₂ hx]
          rfl]
  -- the identity theorem on the component of `D` through a crossing point
  set a₀ : ℝ := Q γ - (ε - γ / 2) / 4 with ha₀
  have ha₀J : a₀ ∈ J := ⟨by linarith, by linarith⟩
  set U := connectedComponentIn D a₀ with hU
  have hUo : IsOpen U := hDo.connectedComponentIn
  have hUD : U ⊆ D := connectedComponentIn_subset D _
  have ha₀U : (a₀ : ℂ) ∈ U := mem_connectedComponentIn (hJD a₀ ha₀J)
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a₀) (𝓝[≠] a₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simpa using ht)
  have hEq : EqOn g₁ g₂ U :=
    ((hg₁d.mono hUD).analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
      ((hg₂d.mono hUD).analyticOnNhd hUo) isPreconnected_connectedComponentIn ha₀U
      (htend.frequently (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (Ioo_mem_nhds (show Q γ - (ε - γ / 2) / 2 < a₀ by linarith)
          (show a₀ < Q γ by linarith)) fun t ht => hcross t ht.1 ht.2)).frequently)
  -- the real interval lies in that component
  have hJU : (fun t : ℝ => (t : ℂ)) '' J ⊆ U :=
    (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨a₀, ha₀J, rfl⟩ (image_subset_iff.mpr hJD)
  have haJ : a ∈ J := ⟨ha₁, ha₂⟩
  have h := hEq (hJU ⟨a, haJ, rfl⟩)
  simp only [hg₁, hg₂] at h
  rw [hS a haJ, hR a haJ, crossingMultiplierDiag_ofReal hγ] at h
  exact_mod_cast h

/-!
# The residue of the γ/2-crossing multiplier at `ε = γ/2`

With `B = (γ/4)(ε - γ/2)`, `(ε - γ/2) l(B) = (4/γ) Γ(B+1)/Γ(1-B) → 4/γ`, while the other factors are
continuous at `ε = γ/2`. At `A₀ = γα/2 - γ²/4 - 1 = -(γ²/4) p`, `Γ(A₀+1)/Γ(1-A₀) = A₀ l(A₀)`, so the
limit of `(ε - γ/2) T(α, ε, α)` is `2p · (2π/γ) l(A₀) / (l(C) l(-γ²/4) l(γ²/4))`, `p = 2(Q - α)/γ`:
twice the reflection exponent times the coefficient of [KRV, (formulaforbarR)] (erratum K29,
see docs/ERRATA-AND-DEVIATIONS.md).
-/

/-- The real form of the `formulaforbarR` coefficient. -/
def rbarCoefficientReal (γ α : ℝ) : ℝ :=
  2 * Real.pi / γ * lR (γ / 2 * α - γ ^ 2 / 4 - 1) /
    (lR (1 + γ / 2 * (α - Q γ)) * lR (-(γ ^ 2) / 4) * lR (γ ^ 2 / 4))

/-- **The coefficient is real at real charges.** -/
theorem rbarCoefficient_ofReal (γ α : ℝ) :
    rbarCoefficient γ α = rbarCoefficientReal γ α := by
  unfold rbarCoefficient rbarCoefficientReal
  conv_lhs => lhs; rhs; rhs; equals ((γ / 2 * α - γ ^ 2 / 4 - 1 : ℝ) : ℂ) => push_cast; ring
  conv_lhs => rhs; lhs; lhs; rhs; equals ((1 + γ / 2 * (α - Q γ) : ℝ) : ℂ) => push_cast; ring
  rw [show -(γ ^ 2) / 4 = ((-(γ ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring,
    show γ ^ 2 / 4 = ((γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, lFun_ofReal_eq_lR,
    lFun_ofReal_eq_lR, lFun_ofReal_eq_lR, lFun_ofReal_eq_lR]
  push_cast
  ring

/-- `Real.Gamma` is continuous at points off its poles. -/
theorem continuousAt_realGamma {r : ℝ} (h : ∀ m : ℕ, r ≠ -m) : ContinuousAt Real.Gamma r :=
  (Real.differentiableAt_Gamma h).continuousAt

/-- `l` is continuous on `(0, 1)`. -/
theorem continuousAt_lR {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ContinuousAt lR r := by
  unfold lR
  have hr := real_ne_neg_nat_of_frac (k := 0) (by simpa using h0)
    (by simpa using h1)
  have h1r : ∀ m : ℕ, 1 - r ≠ -m := real_ne_neg_nat_of_frac (k := 0) (by push_cast; linarith)
    (by push_cast; linarith)
  exact (continuousAt_realGamma hr).div ((continuousAt_realGamma h1r).comp
    (continuous_const.sub continuous_id).continuousAt) (Real.Gamma_ne_zero h1r)

/-- A complex number with real part in `(-1, 0)` is not a non-positive integer. -/
theorem ne_neg_nat_of_re_mem_neg {w : ℂ} (h1 : -1 < w.re) (h2 : w.re < 0) :
    ∀ m : ℕ, w ≠ -m := by
  intro m hm
  rw [hm] at h1 h2
  simp only [Complex.neg_re, Complex.natCast_re] at h1 h2
  have h3 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  have h4 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  omega

/-- `Γ ∘ φ` converges where `φ` does, off the poles. -/
theorem tendsto_realGamma_comp {l : Filter ℝ} {φ : ℝ → ℝ} {s : ℝ} (hφ : Tendsto φ l (𝓝 s))
    (h : ∀ m : ℕ, s ≠ -m) : Tendsto (fun ε => Real.Gamma (φ ε)) l (𝓝 (Real.Gamma s)) :=
  (continuousAt_realGamma h).tendsto.comp hφ

/-- `(ε - γ/2) l((γ/4)(ε - γ/2)) = (4/γ) Γ(B+1)/Γ(1-B)`. -/
theorem sub_mul_lR_eq {γ ε : ℝ} (hγ : 0 < γ) (hε : γ / 2 < ε) :
    (ε - γ / 2) * lR (γ / 4 * (ε - γ / 2)) =
      4 / γ * (Real.Gamma (γ / 4 * (ε - γ / 2) + 1) / Real.Gamma (1 - γ / 4 * (ε - γ / 2))) := by
  rw [Real.Gamma_add_one (mul_pos (by positivity) (by linarith)).ne']
  unfold lR
  field_simp

/-- **`(ε - γ/2) l(B) → 4/γ`** as `ε ↓ γ/2`. -/
theorem tendsto_sub_mul_lR {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun ε => (ε - γ / 2) * lR (γ / 4 * (ε - γ / 2))) (𝓝[>] (γ / 2)) (𝓝 (4 / γ)) := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -m := fun m h => by
    linarith
  have hB : Tendsto (fun ε : ℝ => γ / 4 * (ε - γ / 2)) (𝓝 (γ / 2)) (𝓝 0) := by
    have h := (by fun_prop : Continuous fun ε => γ / 4 * (ε - γ / 2)).tendsto (γ / 2)
    rwa [sub_self, mul_zero] at h
  have h := ((tendsto_realGamma_comp (by simpa using hB.add_const 1) h1).div (tendsto_realGamma_comp (by simpa using (tendsto_const_nhds).sub hB) h1) (by positivity)).const_mul (4 / γ)
  rw [Real.Gamma_one, div_one, mul_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (sub_mul_lR_eq hγ hε).symm

/-- **The residue of the diagonal crossing multiplier at `ε = γ/2`**: twice the reflection exponent
times the `formulaforbarR` coefficient. -/
theorem tendsto_sub_mul_crossingMultiplierReal {γ a : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (ha1 : γ / 2 < a) (ha2 : a < Q γ) :
    Tendsto (fun ε => (ε - γ / 2) * crossingMultiplierReal γ ε a) (𝓝[>] (γ / 2))
      (𝓝 (2 * reflectionExponent γ a * rbarCoefficientReal γ a)) := by
  /- The Gauss parameter `A` at `ε = γ/2`. -/
  have crossA_real_at_half :
      γ ^ 2 / 4 * ((2 * a + γ / 2 - γ / 2 - 2 * Q γ) / γ) = γ / 2 * a - γ ^ 2 / 4 - 1 := by
    rw [Q]
    field_simp
    ring
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hA₀q : γ / 2 * a - γ ^ 2 / 4 - 1 = -(γ / 2) * (Q γ - a) := by
    rw [hQ]
    field_simp
    ring
  have hqpos : 0 < γ / 2 * (Q γ - a) := mul_pos (by positivity) (by linarith)
  have hqlt : γ / 2 * (Q γ - a) < 1 := by
    nlinarith
  have hA₀hi : γ / 2 * a - γ ^ 2 / 4 - 1 < 0 := by linarith
  -- the Gauss parameter `A` and the factor `Γ(A+1)/Γ(1-A)`
  have hA := (crossA_real_at_half).symm ▸ (by fun_prop : Continuous fun ε =>
    γ ^ 2 / 4 * ((2 * a + ε - γ / 2 - 2 * Q γ) / γ)).tendsto _
  have hpA1 : ∀ m : ℕ, γ / 2 * a - γ ^ 2 / 4 - 1 + 1 ≠ -m :=
    real_ne_neg_nat_of_frac (k := 0) (by linarith) (by linarith)
  have hp1A : ∀ m : ℕ, 1 - (γ / 2 * a - γ ^ 2 / 4 - 1) ≠ -m :=
    real_ne_neg_nat_of_frac (k := 1) (by linarith) (by linarith)
  have hF1 := ((tendsto_realGamma_comp (hA.add_const 1) hpA1).const_mul
    (-(4 * Real.pi / γ ^ 2))).mul
      ((tendsto_realGamma_comp ((tendsto_const_nhds).sub hA) hp1A).inv₀
        (Real.Gamma_ne_zero hp1A))
  -- the constant factors
  have hp0 : 0 < γ ^ 2 / 4 := by positivity
  have hp1 : γ ^ 2 / 4 < 1 := by nlinarith
  have hF3 := (tendsto_const_nhds (x := (lR (1 - γ / 2 * (Q γ - a)))⁻¹)).mul
    (((tendsto_const_nhds (x := lR (-(γ ^ 2) / 4))).mul
      ((continuousAt_lR hp0 hp1).tendsto.comp (by
        conv => arg 3; arg 1; equals γ * (γ / 2) / 2 => ring
        exact (by fun_prop : Continuous (γ * · / 2)).tendsto _))).inv₀ (mul_ne_zero (lR_ne_zero_of_mem_neg (by linarith) (by linarith))
        (lR_ne_zero_of_mem_unit hp0 hp1)))
  -- the limit value
  conv => arg 3; rhs; equals -(4 * Real.pi / γ ^ 2) * Real.Gamma (γ / 2 * a - γ ^ 2 / 4 - 1 + 1) *
    (Real.Gamma (1 - (γ / 2 * a - γ ^ 2 / 4 - 1)))⁻¹ * (4 / γ) *
    ((lR (1 - γ / 2 * (Q γ - a)))⁻¹ * (lR (-(γ ^ 2) / 4) * lR (γ ^ 2 / 4))⁻¹) =>
    symm
    rw [Real.Gamma_add_one hA₀hi.ne]
    unfold reflectionExponent rbarCoefficientReal
    rw [show lR (γ / 2 * a - γ ^ 2 / 4 - 1) = Real.Gamma (γ / 2 * a - γ ^ 2 / 4 - 1) /
        Real.Gamma (1 - (γ / 2 * a - γ ^ 2 / 4 - 1)) from rfl,
      show 1 - γ / 2 * (Q γ - a) = 1 + γ / 2 * (a - Q γ) by ring]
    generalize Real.Gamma (γ / 2 * a - γ ^ 2 / 4 - 1) = G0
    generalize Real.Gamma (1 - (γ / 2 * a - γ ^ 2 / 4 - 1)) = G1
    generalize lR (1 + γ / 2 * (a - Q γ)) = LC
    generalize lR (-(γ ^ 2) / 4) = Lm
    generalize lR (γ ^ 2 / 4) = Lp
    rw [hA₀q]
    field_simp
    ring
  refine Tendsto.congr (fun ε => ?_) (((hF1.mono_left nhdsWithin_le_nhds).mul (tendsto_sub_mul_lR hγ)).mul
    (hF3.mono_left nhdsWithin_le_nhds))
  simp only [Function.comp_apply]
  unfold crossingMultiplierReal
  ring

/-- **The `formulaforbarR` coefficient is holomorphic on the reflection strip.** -/
theorem differentiableOn_rbarCoefficient {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ (rbarCoefficient γ) (reflectionStrip γ) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hw : DifferentiableAt ℂ ((γ : ℂ) / 2 * · - (γ : ℂ) ^ 2 / 4 - 1) z := by
    fun_prop
  have hwre : (γ / 2 * z - γ ^ 2 / 4 - 1).re = γ / 2 * z.re - γ ^ 2 / 4 - 1 := by
    simp [Complex.mul_re, pow_two]
  have hw1 : -1 < γ / 2 * z.re - γ ^ 2 / 4 - 1 := by
    have : γ / 2 * (γ / 2) < γ / 2 * z.re := mul_lt_mul_of_pos_left hz.1 (by positivity)
    nlinarith
  have hnum : DifferentiableAt ℂ
      (fun u => lFun (γ / 2 * u - γ ^ 2 / 4 - 1)) z := by
    unfold lFun
    simp_rw [div_eq_mul_inv]
    exact ((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_mem_neg (by linarith)
      (by refine hwre ▸ ?_
          have : γ / 2 * z.re < γ / 2 * Q γ := mul_lt_mul_of_pos_left hz.2 (by positivity)
          have hγQ : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by
            rw [hQ]
            field_simp
            ring
          linarith))).comp z hw).mul
      ((Complex.differentiable_one_div_Gamma _).comp z ((differentiableAt_const _).sub hw))
  have hden : DifferentiableAt ℂ (fun u => (lFun (crossC γ u))⁻¹) z := by
    simp_rw [lFun_inv]
    exact ((Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos (by
      rw [one_sub_crossC_re]
      exact mul_pos (by positivity) (by linarith [hz.2])))).comp z (by
      unfold crossC
      fun_prop)).mul
      ((Complex.differentiable_one_div_Gamma _).comp z (by
        unfold crossC
        fun_prop))
  rw [show rbarCoefficient γ = fun u => 2 * Real.pi / γ *
      lFun (γ / 2 * u - γ ^ 2 / 4 - 1) * (lFun (crossC γ u))⁻¹ *
        (lFun (-(γ ^ 2) / 4) * lFun (γ ^ 2 / 4))⁻¹ by
    funext u
    unfold rbarCoefficient crossC
    ring]
  fun_prop

/-!
# The `R̄` representation from the γ/2 crossing, the residue bridge and the holomorphic extension

Fix `γ/2 < a < Q`. For `γ/2 < ε < min (2/γ) (2a - γ/2)` the continued diagonal crossing gives
`(ε - γ/2) C̄(a - γ/2, ε, a) = [(ε - γ/2) T(a, ε, a)] C̄(a, ε + γ/2, a)`. As `ε ↓ γ/2` the left side
tends to `2 p R̄(a)` by the residue bridge (with `α₂ = a - γ/2 ≠ α₃ = a`, after swapping the first
two charges), and the right side to `2 p · coefficient(a) · C̄(a, γ, a)` by the residue of the
multiplier and the continuity of the holomorphic extension of `C̄` at `(a, γ, a)`. Since `p > 0`,
`R̄(a) = coefficient(a) · C̄(a, γ, a)` ([KRV, §10.1], erratum K29,
see docs/ERRATA-AND-DEVIATIONS.md). The holomorphic representation is `f(z) = C̄ₕ(z, γ, z)` on
`{γ/2 < Re z < Q} ∩ {(z, γ, z) ∈ V}`, where the coefficient is holomorphic.
-/

/-- The charges `(a, γ, a)` lie in the extended domain for `γ/2 < a < Q`. -/
theorem extendedSeiberg3_diag_gamma {γ a : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (ha₁ : γ / 2 < a)
    (ha₂ : a < Q γ) : ExtendedSeiberg3 γ a γ a := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hQ2 : 2 * Q γ = 4 / γ + γ := by
    rw [hQ]
    ring
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  refine extendedSeiberg3_of_lt hγ ha₂ (by linarith) ha₂ ?_ ?_ ?_ ?_ <;> linarith

/-- The charge triple `(z, γ, z)` of the `R̄` representation. -/
def reflectionTriple (γ : ℝ) (z : ℂ) : Fin 3 → ℂ := ![z, (γ : ℂ), z]

theorem differentiable_reflectionTriple (γ : ℝ) : Differentiable ℂ (reflectionTriple γ) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_id

theorem reflectionTriple_ofReal (γ t : ℝ) :
    reflectionTriple γ t = complexifyNCharges ![t, γ, t] := by
  funext i
  fin_cases i <;> simp [reflectionTriple, complexifyNCharges]

/-- **`R̄ = coefficient · C̄(a, γ, a)`** from the diagonal crossing, the holomorphic extension of
`C̄`, and a residue-bridge limit with value `R`. -/
theorem eq_rbarCoefficientReal_mul_of_bridge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ ε a : ℝ, γ / 2 < ε → ε < 2 / γ → a < Q γ → 2 * Q γ < a + a + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (a - γ / 2) ε a =
        gammaHalfUnitCrossingMultiplier γ 1 a ε a *
          unitVolumeStructureConstant P M γ a (ε + γ / 2) a)
    {V₃ : Set (Fin 3 → ℂ)} (hV₃ : IsOpen V₃)
    (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      complexifyNCharges α ∈ V₃)
    {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃)
    (hf₃eq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    {a : ℝ} (ha₁ : γ / 2 < a) (ha₂ : a < Q γ) {R : ℝ}
    (hLim : Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
        (a - (a - γ / 2) + ε) (a - γ / 2) a) (𝓝[>] 0)
      (𝓝 (bridgeMultiplicity (a - γ / 2) a * reflectionExponent γ a * R))) :
    R = rbarCoefficientReal γ a * unitVolumeStructureConstant P M γ a γ a := by
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have hlt : γ / 2 < min (2 / γ) (2 * a - γ / 2) := lt_min hγh (by linarith)
  -- the left side: the residue bridge, shifted and with the first two charges swapped
  have hLeft : Tendsto (fun ε : ℝ => (ε - γ / 2) * unitVolumeStructureConstant P M γ
      (a - γ / 2) ε a) (𝓝[>] (γ / 2))
      (𝓝 (bridgeMultiplicity (a - γ / 2) a * reflectionExponent γ a * R)) := by
    refine (hLim.comp (by
      have h := (by fun_prop : Continuous fun ε : ℝ => ε - γ / 2).tendsto (γ / 2)
      rw [sub_self] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hε => sub_pos.mpr hε))).congr fun ε => ?_
    simp only [Function.comp_apply]
    conv_lhs => arg 2; arg 4; equals ε => ring
    rw [unitVolumeStructureConstant_swap12 P X M γ ε (a - γ / 2) a hγ hγ2 hX hM]
  -- on the right: the continued crossing
  have hev : ∀ᶠ ε in 𝓝[>] (γ / 2),
      (ε - γ / 2) * unitVolumeStructureConstant P M γ (a - γ / 2) ε a =
        (ε - γ / 2) * crossingMultiplierReal γ ε a *
          unitVolumeStructureConstant P M γ a (ε + γ / 2) a := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with ε hε
    have hε₂ : ε < 2 / γ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεa : ε < 2 * a - γ / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    rw [unitVolume_crossing_diag_continued P M hγ hε.1 hε₂
      (fun a' h1 h2 => hCross ε a' hε.1 hε₂ h1 h2) hV₃ hV₃mem hf₃ hf₃eq (by linarith) ha₂]
    ring
  -- continuity of `C̄(a, ε + γ/2, a)` at `ε = γ/2`, through the holomorphic extension
  have hES0 := extendedSeiberg3_diag_gamma hγ hγ2 ha₁ ha₂
  have hcurve : Continuous (complexifyNCharges ![a, · + γ / 2, a]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun _ : ℝ => (a : ℂ)
      exact continuous_const
    · show Continuous fun ε : ℝ => ((ε + γ / 2 : ℝ) : ℂ)
      fun_prop
    · show Continuous fun _ : ℝ => (a : ℂ)
      exact continuous_const
  have hval : (f₃ (complexifyNCharges ![a, γ, a])).re = unitVolumeStructureConstant P M γ a γ a :=
    (congrArg Complex.re (hf₃eq _ hES0)).trans (Complex.ofReal_re _)
  have hRight0 : Tendsto (fun ε : ℝ => unitVolumeStructureConstant P M γ a (ε + γ / 2) a)
      (𝓝[>] (γ / 2)) (𝓝 (unitVolumeStructureConstant P M γ a γ a)) := by
    rw [← hval]
    refine (((Complex.continuous_re.tendsto _).comp ((hf₃.differentiableAt (hV₃.mem_nhds (hV₃mem ![a, γ, a] hES0))).continuousAt.tendsto.comp
      (hcurve.tendsto' (γ / 2) _ ?_))).mono_left nhdsWithin_le_nhds).congr' ?_
    · simp
    filter_upwards [Ioo_mem_nhdsGT hlt] with ε hε
    have hε₂ : ε < 2 / γ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεa : ε < 2 * a - γ / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    exact (congrArg Complex.re (hf₃eq _
      (extendedSeiberg3_raise hγ hε.1 hε₂ (by linarith) ha₂))).trans
        (Complex.ofReal_re _)
  have hRight := (tendsto_sub_mul_crossingMultiplierReal hγ hγ2 ha₁ ha₂).mul hRight0
  have huniq := tendsto_nhds_unique (hLeft.congr' hev) hRight
  conv at huniq => lhs; lhs; lhs; equals 2 =>
    have hne : a - γ / 2 ≠ a := fun h => by linarith
    simp only [bridgeMultiplicity, hne, ↓reduceIte]
  have hp : 0 < reflectionExponent γ a := by
    exact div_pos (by linarith) hγ
  have h2p : 2 * reflectionExponent γ a ≠ 0 := by positivity
  grind

/-- **`DOZZ.reflectionBarR_holomorphic_representation` from its inputs.** The hypotheses are, at the
given field and chaos, the unit-volume conjunct of `gammaHalf_crossing`, the conclusion of
`unitVolumeStructureConstant_threeToTwo_residue_bridge`, and the conclusion of
`unitVolumeStructureConstant_holomorphic_near_extended_domain`. -/
theorem reflectionBarR_holomorphic_representation_of_deps
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hCross : ∀ μ α' ε α : ℝ, 0 < μ → γ / 2 < ε → ε < 2 / γ → α < Q γ → α' < Q γ →
      2 * Q γ < α + α' + ε - γ / 2 →
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α)
    (hBridge : ∀ α2 α3 : ℝ, 0 < α2 ∧ α2 ≤ α3 ∧ γ / 2 < α3 ∧ α3 < Q γ →
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α3 (B α3) Z ∧
        Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
            (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
          (𝓝 (bridgeMultiplicity α2 α3 * reflectionExponent γ α3 *
            reflectionBarR P γ α3 (B α3) Z)))
    (hHolo : ∃ V : Set (Fin 3 → ℂ), IsOpen V ∧
      (∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V) ∧
      ∃ f : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ f V ∧
        ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
          f (complexifyNCharges α) =
            (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
    (I : Set ℝ) (hI : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α ∈ I,
            IsReflectionData P γ α (B α) Z) ∧
            ∃ V : Set ℂ, IsOpen V ∧
              (∀ α ∈ I, (α : ℂ) ∈ V) ∧
              ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
                (∀ α ∈ I,
                  f (α : ℂ) =
                    (unitVolumeStructureConstant P M γ α γ α : ℂ)) ∧
                DifferentiableOn ℂ
                  (fun z => rbarCoefficient γ z * f z) V ∧
                (∀ α ∈ I,
                  rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                    (reflectionBarR P γ α (B α) Z : ℂ)) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ := hHolo
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  -- the witnesses: one bridge datum, extended to a family over all charges below `Q`
  set a₀ : ℝ := (γ / 2 + Q γ) / 2 with ha₀
  obtain ⟨B₀, Z, hSLP, hRD₀, -⟩ := hBridge _ a₀
    ⟨by linarith, by linarith, by linarith,
      by linarith⟩
  obtain ⟨B, hB⟩ := (exists_reflectionData_family P X γ M Z hSLP hRD₀.2.1)
  -- the representation
  have hf : ∀ α : ℝ, γ / 2 < α → α < Q γ →
      f₃ (reflectionTriple γ (α : ℂ)) = (unitVolumeStructureConstant P M γ α γ α : ℂ) :=
    fun α h1 h2 => by
      rw [reflectionTriple_ofReal]
      exact hf₃eq _ (extendedSeiberg3_diag_gamma hγ hγ2 h1 h2)
  have hR : ∀ α : ℝ, γ / 2 < α → α < Q γ →
      reflectionBarR P γ α (B α) Z =
        rbarCoefficientReal γ α * unitVolumeStructureConstant P M γ α γ α := fun α h1 h2 => by
    obtain ⟨B', Z', -, hRD', hLim⟩ := hBridge (α - γ / 2) α ⟨by linarith, by linarith, h1, h2⟩
    exact reflectionBarR_eq_of_isReflectionData P P γ α (B α) Z (B' α) Z' (hB α h2) hRD' ▸ eq_rbarCoefficientReal_mul_of_bridge P X M hγ hγ2 hX hM (fun ε a h1 h2 h3 => hCross 1 a ε a one_pos h1 h2 h3 h3) hV₃ hV₃mem hf₃
      hf₃eq h1 h2 hLim
  refine ⟨B, Z, hSLP, fun α hα => hB α (hI α hα).2,
    reflectionStrip γ ∩ reflectionTriple γ ⁻¹' V₃,
    (isOpen_reflectionStrip γ).inter (hV₃.preimage (differentiable_reflectionTriple γ).continuous),
    fun α hα => ⟨⟨(hI α hα).1,
      (hI α hα).2⟩, by
        change _ ∈ V₃
        rw [reflectionTriple_ofReal]
        exact hV₃mem _ (extendedSeiberg3_diag_gamma hγ hγ2 (hI α hα).1 (hI α hα).2)⟩,
    fun z => f₃ (reflectionTriple γ z),
    hf₃.comp (differentiable_reflectionTriple γ).differentiableOn fun _ hz => hz.2,
    fun α hα => hf α (hI α hα).1 (hI α hα).2,
    ((differentiableOn_rbarCoefficient hγ).mono inter_subset_left).mul
      (hf₃.comp (differentiable_reflectionTriple γ).differentiableOn fun _ hz => hz.2),
    fun α hα => ?_⟩
  beta_reduce
  rw [hf α (hI α hα).1 (hI α hα).2, hR α (hI α hα).1 (hI α hα).2, rbarCoefficient_ofReal]
  push_cast
  ring

end DOZZ.Proofs
