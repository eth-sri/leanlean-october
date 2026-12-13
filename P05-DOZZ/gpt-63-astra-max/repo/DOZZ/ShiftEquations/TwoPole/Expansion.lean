/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Reflection.RtheorAnalytic
public import DOZZ.Complex.TwoTail
public import DOZZ.Correlations.Symmetry.ReflectionChaosMeasure
public import DOZZ.GMC.Moments.WeightedCutoffPositiveSubunit
public import DOZZ.ShiftEquations.PoleSubtracted.RealLimit
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The local mass as two local singular masses

On `B(2,1)` the two-pole weight is `F₂(x) |x - 2|^{-γα₂}` with the smooth positive factor
`F₂(x) = |x|^{γα₂} (|x|/|x+2|)^{γα₃}`, and symmetrically at `-2`. Clamping `|x|` and `|x ± 2|`
outside the balls makes the factors globally bounded without changing them near the poles, so they
form the uniform positive `C¹` families required by the tail estimates. Their values at the poles
are `F₂(2) = 2^{2γη}` and `F₃(-2) = 2^{-2γη}`; these are the separated-insertion position factors
that cancel in the two residues (erratum K26, see docs/ERRATA-AND-DEVIATIONS.md).
-/

/-- The smooth factor of the local mass at the pole `2`, clamped to be globally bounded. -/
def poleFactorTwo (γ η : ℝ) (x : ℂ) : ℝ :=
  min ‖x‖ 3 ^ (γ * (2 / γ + η)) * (min ‖x‖ 3 / max ‖x + 2‖ 1) ^ (γ * (2 / γ - η))

/-- The smooth factor of the local mass at the pole `-2`, clamped to be globally bounded. -/
def poleFactorNegTwo (γ η : ℝ) (x : ℂ) : ℝ :=
  min ‖x‖ 3 ^ (γ * (2 / γ - η)) * (min ‖x‖ 3 / max ‖x - 2‖ 1) ^ (γ * (2 / γ + η))

/-! ### Exponent arithmetic -/

private theorem mul_two_div_add {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    γ * (2 / γ + η) = 2 + γ * η := by
  field_simp

private theorem mul_two_div_sub {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    γ * (2 / γ - η) = 2 - γ * η := by
  field_simp

private theorem mul_le_two_of_le_two_div {γ η : ℝ} (hγ : 0 < γ) (hηγ : η ≤ 2 / γ) :
    γ * η ≤ 2 := by
  have h := mul_le_mul_of_nonneg_left hηγ hγ.le
  grind

private theorem exponent_add_nonneg {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) :
    0 ≤ γ * (2 / γ + η) := by
  positivity

private theorem exponent_sub_nonneg {γ η : ℝ} (hγ : 0 < γ) (hηγ : η ≤ 2 / γ) :
    0 ≤ γ * (2 / γ - η) := by
  bound

/-! ### The values at the poles -/

private theorem two_rpow_mul_half_rpow (a b : ℝ) : (2 : ℝ) ^ a * (2 / 4) ^ b = 2 ^ (a - b) := by
  conv_lhs => arg 2; arg 1; equals 2⁻¹ => norm_num
  rw [Real.inv_rpow (by norm_num), Real.rpow_sub (by norm_num), div_eq_mul_inv]

theorem poleFactorTwo_two {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    poleFactorTwo γ η 2 = 2 ^ (2 * γ * η) := by
  unfold poleFactorTwo
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  conv_lhs => rhs; lhs; rhs; lhs; norm_num
  rw [min_eq_left (by norm_num : (2 : ℝ) ≤ 3), max_eq_left (by norm_num : (1 : ℝ) ≤ 4),
    mul_two_div_add hγ, mul_two_div_sub hγ, two_rpow_mul_half_rpow]
  congr 1
  ring

theorem poleFactorNegTwo_negTwo {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    poleFactorNegTwo γ η (-2) = 2 ^ (-(2 * γ * η)) := by
  unfold poleFactorNegTwo
  rw [show ‖(-2 : ℂ)‖ = 2 by norm_num]
  conv_lhs => rhs; lhs; rhs; lhs; norm_num
  rw [min_eq_left (by norm_num : (2 : ℝ) ≤ 3), max_eq_left (by norm_num : (1 : ℝ) ≤ 4),
    mul_two_div_add hγ, mul_two_div_sub hγ, two_rpow_mul_half_rpow]
  congr 1
  ring

/-! ### The pointwise identity near a pole -/

private theorem ennrpow_pole_eq {p r s a b : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hs : 0 < s)
    (ha : 0 ≤ a) :
    ENNReal.rpow (ENNReal.ofReal p / ENNReal.ofReal r) a *
        ENNReal.rpow (ENNReal.ofReal p / ENNReal.ofReal s) b =
      ENNReal.ofReal (p ^ a * (p / s) ^ b) * ENNReal.rpow (ENNReal.ofReal r) (-a) := by
  have hps := div_pos hp hs
  conv_lhs => rhs; rw [ENNReal.rpow_eq_pow, ← ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_rpow_of_pos hps]
  rcases hr.eq_or_lt with hr0 | hrpos
  · subst hr0
    rcases ha.eq_or_lt with ha0 | hapos
    · subst ha0
      simp
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hp).ne', ENNReal.rpow_eq_pow,
        ENNReal.top_rpow_of_pos hapos, ENNReal.rpow_eq_pow,
        ENNReal.zero_rpow_of_neg (neg_neg_of_pos hapos), ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hps b)).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hp a)
          (Real.rpow_pos_of_pos hps b))).ne']
  · have hpr := div_pos hp hrpos
    rw [ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ← ENNReal.ofReal_div_of_pos hrpos,
      ENNReal.ofReal_rpow_of_pos hpr, ENNReal.ofReal_rpow_of_pos hrpos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpr.le a),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hp.le a) (Real.rpow_nonneg hps.le b))]
    congr 1
    rw [Real.div_rpow hp.le hrpos.le, Real.rpow_neg hrpos.le]
    ring

private theorem norm_bounds {z x : ℂ} (hz : ‖z‖ = 2) {r : ℝ} (hx : ‖x - z‖ < r) :
    2 - r < ‖x‖ ∧ ‖x‖ < 2 + r ∧ 4 - r < ‖x + z‖ := by
  have h1 := norm_sub_norm_le z x
  have h2 := norm_sub_norm_le x z
  have h3 : ‖(x + z) - (x - z)‖ ≤ ‖x + z‖ + ‖x - z‖ := norm_sub_le _ _
  conv at h3 => lhs; rhs; equals 2 * z => ring
  rw [norm_mul, hz] at h3
  conv at h3 => lhs; lhs; norm_num
  rw [norm_sub_rev, hz] at h1
  rw [hz] at h2
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem localSingularMass_eq_setLIntegral {Ω : Type*} (M : Ω → Measure ℂ) (F : ℂ → ℝ)
    (z : ℂ) (γ α : ℝ) (ω : Ω) :
    localSingularMass M F z γ α ω =
      ∫⁻ x in Metric.ball z 1,
        ENNReal.ofReal (F x) * ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) ∂M ω := by
  unfold localSingularMass
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  rfl

private theorem poleWeight_eq_of_mem_ball_two {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    {x : ℂ} (hx : x ∈ Metric.ball 2 1) :
    poleWeight γ η x = ENNReal.ofReal (poleFactorTwo γ η x) *
      ENNReal.rpow (ENNReal.ofReal ‖x - 2‖) (-γ * (2 / γ + η)) := by
  have hx' : ‖x - 2‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨h1, h2, h3⟩ := norm_bounds (by norm_num) hx'
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  have hmin : min ‖x‖ 3 = ‖x‖ := min_eq_left (by linarith)
  have hmax : max ‖x + 2‖ 1 = ‖x + 2‖ := max_eq_left (by linarith)
  unfold poleWeight poleFactorTwo
  rw [hnp, hmin, hmax, neg_mul]
  exact ennrpow_pole_eq (by linarith) (norm_nonneg _) (by linarith) (exponent_add_nonneg hγ hη)

private theorem poleWeight_eq_of_mem_ball_neg_two {γ η : ℝ} (hγ : 0 < γ)
    (hηγ : η ≤ 2 / γ) {x : ℂ} (hx : x ∈ Metric.ball (-2) 1) :
    poleWeight γ η x = ENNReal.ofReal (poleFactorNegTwo γ η x) *
      ENNReal.rpow (ENNReal.ofReal ‖x - -2‖) (-γ * (2 / γ - η)) := by
  have hx' : ‖x - -2‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨h1, h2, h3⟩ := norm_bounds (by norm_num) hx'
  have e' : x - -2 = x + 2 := by ring
  conv at h3 => rhs; rhs; equals x - 2 => ring
  rw [e'] at hx' ⊢
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  have hmin : min ‖x‖ 3 = ‖x‖ := min_eq_left (by linarith)
  have hmax : max ‖x - 2‖ 1 = ‖x - 2‖ := max_eq_left (by linarith)
  unfold poleWeight poleFactorNegTwo
  rw [hnp, hmin, hmax, neg_mul, mul_comm]
  exact ennrpow_pole_eq (by linarith) (norm_nonneg _) (by linarith) (exponent_sub_nonneg hγ hηγ)

/-- **The local mass is the sum of the two local singular masses.** -/
theorem poleLocalMass_eq_localSingularMass {Ω : Type*} (M : Ω → Measure ℂ) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 ≤ η) (hηγ : η ≤ 2 / γ) (ω : Ω) :
    poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) =
      localSingularMass M (poleFactorTwo γ η) 2 γ (2 / γ + η) ω +
        localSingularMass M (poleFactorNegTwo γ η) (-2) γ (2 / γ - η) ω := by
  rw [poleLocalMass_eq, poleBalls, lintegral_union Metric.isOpen_ball.measurableSet
    (by
        refine Metric.ball_disjoint_ball ?_
        rw [dist_eq_norm]
        norm_num), localSingularMass_eq_setLIntegral, localSingularMass_eq_setLIntegral]
  congr 1
  · exact setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
      fun x => poleWeight_eq_of_mem_ball_two hγ hη
  · exact setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
      fun x => poleWeight_eq_of_mem_ball_neg_two hγ hηγ

/-! ### The uniform positive `C¹` families -/

private theorem exists_fderiv_bound {F : ℂ → ℝ} {z : ℂ}
    (hF : ContDiffOn ℝ 1 F (Metric.ball z (1 / 2))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w ∈ Metric.closedBall z (1 / 4), ‖fderiv ℝ F w‖ ≤ D := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall z (1 / 4)).exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono (Metric.closedBall_subset_ball (by norm_num)))
  exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩

private theorem clamp_nonneg (a b : ℝ) (z x : ℂ) :
    0 ≤ min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b := by
  positivity

private theorem contDiffOn_clamp (a b : ℝ) {z : ℂ} (hz : ‖z‖ = 2) :
    ContDiffOn ℝ 1 (fun x => min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b)
      (Metric.ball z (1 / 2)) := by
  have hx : ∀ x ∈ Metric.ball z (1 / 2), 3 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2 ∧ 7 / 2 < ‖x + z‖ := by
    intro x hx
    have hx' : ‖x - z‖ < 1 / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨h1, h2, h3⟩ := norm_bounds hz hx'
    refine ⟨by linarith, by linarith, by linarith⟩
  refine ContDiffOn.congr ?_ (by
    intro x hxb
    obtain ⟨h1, h2, h3⟩ := hx x hxb
    rw [min_eq_left (by linarith), max_eq_left (by linarith)])
  intro x hxb
  obtain ⟨h1, h2, h3⟩ := hx x hxb
  have hn1 : ContDiffAt ℝ 1 (‖·‖) x :=
    contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith))
  have hxz := norm_pos_iff.mp (by linarith)
  have hne1 : ‖x‖ ≠ 0 := by linarith
  have hne2 : ‖x + z‖ ≠ 0 := by linarith
  exact ((hn1.rpow_const_of_ne hne1).mul
    ((hn1.fun_div ((contDiffAt_id.add contDiffAt_const).norm ℝ hxz) hne2).rpow_const_of_ne (div_ne_zero hne1 hne2))).contDiffWithinAt

private theorem uniform_of_clamp {a b : ℝ} {z : ℂ} {F : ℂ → ℝ}
    (hF : F = fun x => min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b)
    (hz : ‖z‖ = 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 4) (hlow : 1 / 16 ≤ F z)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ w ∈ Metric.closedBall z (1 / 4), ‖fderiv ℝ F w‖ ≤ D) :
    UniformPositiveC1Family {z} (fun _ => {F}) (1 / 4) 81 D (1 / 16) := by
  subst hF
  refine ⟨by norm_num, by norm_num, hD0, by norm_num, ?_⟩
  intro z' hz' F' hF'
  rw [hz', hF']
  refine ⟨by fun_prop, fun x => ⟨clamp_nonneg a b z x, ?_⟩, hlow, ?_, hD⟩
  · have clamp_le : min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b ≤ 3 ^ (a + b) := by
      have h0 : 0 ≤ min ‖x‖ 3 := le_min (norm_nonneg x) (by norm_num)
      have h1 : 1 ≤ max ‖x + z‖ 1 := le_max_right _ _
      have h3 : min ‖x‖ 3 ≤ 3 := min_le_right _ _
      have h4 := (div_le_self h0 h1).trans h3
      rw [Real.rpow_add (by norm_num)]
      gcongr
    rw [abs_of_nonneg (clamp_nonneg a b z x)]
    refine le_of_le_of_eq (clamp_le) ?_
    rw [hab]; norm_num
  · have e : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
    exact e ▸ contDiffOn_clamp a b hz

/-- **The two smooth factors form uniform positive `C¹` families** at the two poles, with
common constants. -/
theorem exists_uniformPositiveC1Family_poleFactors {γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hηγ : η ≤ 2 / γ) :
    ∃ radius supBound derivBound lowerBound : ℝ,
      UniformPositiveC1Family {2} (fun _ => {poleFactorTwo γ η}) radius supBound derivBound
          lowerBound ∧
        UniformPositiveC1Family {-2} (fun _ => {poleFactorNegTwo γ η}) radius supBound
          derivBound lowerBound := by
  have ha := exponent_add_nonneg hγ hη
  have hb := exponent_sub_nonneg hγ hηγ
  have hab : γ * (2 / γ + η) + γ * (2 / γ - η) = 4 := by
    rw [mul_two_div_add hγ, mul_two_div_sub hγ]; ring
  have hF2 : poleFactorTwo γ η = fun x => min ‖x‖ 3 ^ (γ * (2 / γ + η)) *
      (min ‖x‖ 3 / max ‖x + 2‖ 1) ^ (γ * (2 / γ - η)) := rfl
  have hF3 : poleFactorNegTwo γ η = fun x => min ‖x‖ 3 ^ (γ * (2 / γ - η)) *
      (min ‖x‖ 3 / max ‖x + -2‖ 1) ^ (γ * (2 / γ + η)) := by
    funext x
    unfold poleFactorNegTwo
    rw [← sub_eq_add_neg]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hn3 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  obtain ⟨D₂, hD₂0, hD₂⟩ := exists_fderiv_bound (contDiffOn_clamp _ _ hn2)
  obtain ⟨D₃, hD₃0, hD₃⟩ := exists_fderiv_bound (hF3 ▸ contDiffOn_clamp _ _ hn3)
  refine ⟨1 / 4, 81, max D₂ D₃, 1 / 16, ?_, ?_⟩
  · exact uniform_of_clamp hF2 hn2 ha hb hab (by
    rw [poleFactorTwo_two hγ]
    exact (by norm_num : (1 / 16 : ℝ) ≤ 1).trans (Real.one_le_rpow (by norm_num) (by positivity))) (le_max_of_le_left hD₂0)
      (fun w hw => (hD₂ w hw).trans (le_max_left _ _))
  · exact uniform_of_clamp hF3 hn3 hb ha (by linarith) (by
    rw [poleFactorNegTwo_negTwo hγ]
    refine le_of_eq_of_le (b := 2 ^ (-4 : ℝ)) ?_ ?_
    · norm_num
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (le_max_of_le_right hD₃0)
      (fun w hw => (hD₃ w hw).trans (le_max_right _ _))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# The tail coefficients and the residues

At the pole `2` the one-insertion tail coefficient is `|2|^{-4α₂(Q-α₂)} F₂(2)^{p₂} R̄ = 2^{-4p₂} R̄`
with `p₂ = 1 - 2η/γ`, because `F₂(2) = 2^{2γη}`; at `-2` it is `2^{-4p₃} R̄` with `p₃ = 1 + 2η/γ`.
The frame factor `(2/γ) 2^{4(1-z/γ)}` cancels these position factors, leaving the residues
`2 p R̄ = (4/γ)(Q - α) R̄` (erratum K26, see docs/ERRATA-AND-DEVIATIONS.md).
-/

theorem reflectionExponent_pole_neg {γ : ℝ} (hγ : 0 < γ) (η : ℝ) :
    reflectionExponent γ (2 / γ - η) = 1 + 2 * η / γ := by
  rw [reflectionExponent, Q]
  field_simp
  ring

/-- The tail coefficient at `-2` is `2^{-4p₃} R̄`. -/
theorem tailCoefficient_negTwo {γ : ℝ} (hγ : 0 < γ) (η R : ℝ) :
    oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R =
      2 ^ (-(4 * (1 + 2 * η / γ))) * R := by
  unfold oneInsertionTailCoefficient
  rw [poleFactorNegTwo_negTwo hγ, reflectionExponent_pole_neg hγ η]
  conv_lhs => lhs; lhs; lhs; simp
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  rw [Q]
  field_simp
  ring

/-- The first residue: `γ c₂ (2/γ) 2^{4p₂} p₂ = (4/γ)(Q - α₂) R̄`. -/
theorem firstResidue_eq {γ : ℝ} (hγ : 0 < γ) (η R : ℝ) :
    γ * (2 ^ (-(4 * (1 - 2 * η / γ))) * R) *
        (2 / γ * 2 ^ (4 * (1 - 2 * η / γ)) * (1 - 2 * η / γ)) =
      4 / γ * (Q γ - (2 / γ + η)) * R := by
  have h : (2 : ℝ) ^ (-(4 * (1 - 2 * η / γ))) * 2 ^ (4 * (1 - 2 * η / γ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hA0 : (2 : ℝ) ^ (-(4 * (1 - 2 * η / γ))) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ (-(4 * (1 - 2 * η / γ))) = A at h hA0 ⊢
  generalize (2 : ℝ) ^ (4 * (1 - 2 * η / γ)) = B at h ⊢
  have hB := eq_inv_of_mul_eq_one_right h
  subst hB
  rw [Q]
  field_simp
  ring

/-- The second residue: `γ c₃ (2/γ) 2^{4p₃} p₃ = (4/γ)(Q - (Q - η) + γ/2) R̄`. -/
theorem secondResidue_eq {γ : ℝ} (hγ : 0 < γ) (η R : ℝ) :
    γ * (2 ^ (-(4 * (1 + 2 * η / γ))) * R) *
        (2 / γ * 2 ^ (4 * (1 + 2 * η / γ)) * (1 + 2 * η / γ)) =
      4 / γ * (Q γ - (Q γ - η) + γ / 2) * R := by
  have h : (2 : ℝ) ^ (-(4 * (1 + 2 * η / γ))) * 2 ^ (4 * (1 + 2 * η / γ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  grind

/-!
# The frame of the two-pole expansion

The structure constant is defined in the frame `(0, 1, ∞)`, while the pole-subtracted masses live in
the frame `(0, 2, -2)` of [KRV, (defgepsi)]. The Möbius map `ψ(y) = 2y/(y+2)` sending `0, 2, -2` to
`0, 1, ∞` is inversion, translation by `1/2`, inversion. Inversion exchanges the charges at `0` and
`∞` and costs `∏ₖ|zₖ|^{-γαₖ q}`; translations preserve the moments. With `α₂ + α₃ = 4/γ` this gives
`E[Z_ℂ(x)^{1-x/γ}] = 2^{-4(1-x/γ)} E[ρ(x, α₂, α₃)^{1-x/γ}]`, so
`C̄(x, α₂, α₃) = (2/γ) 2^{4(1-x/γ)} E[Z_ℂ(x)^{1-x/γ}]`.
-/

/-- A root of zero charge does not change the Coulomb weight. -/
theorem coulombWeight_cons_zero {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z₀ : ℂ) (z : Fin N → ℂ)
    (αinf : ℝ) (x : ℂ) :
    coulombWeight γ (Fin.cons 0 α) (Fin.cons z₀ z) αinf x =
      coulombWeight γ α z αinf x := by
  unfold coulombWeight
  simp [Fin.prod_univ_succ]

theorem coulombMass_cons_zero {N : ℕ} (γ : ℝ) (μ : Measure ℂ) (α : Fin N → ℝ) (z₀ : ℂ)
    (z : Fin N → ℂ) (αinf : ℝ) :
    coulombMass γ μ (Fin.cons 0 α) (Fin.cons z₀ z) αinf =
      coulombMass γ μ α z αinf := by
  simp [coulombMass_eq_lintegral_coulombWeight, coulombWeight_cons_zero]

/-- The two roots of a two-root Coulomb mass may be listed in either order. -/
theorem coulombMass_swap (γ : ℝ) (μ : Measure ℂ) (a₁ a₂ : ℝ) (z₁ z₂ : ℂ) (αinf : ℝ) :
    coulombMass γ μ ![a₁, a₂] ![z₁, z₂] αinf = coulombMass γ μ ![a₂, a₁] ![z₂, z₁] αinf := by
  rw [coulombMass_eq_lintegral_coulombWeight, coulombMass_eq_lintegral_coulombWeight]
  refine lintegral_congr fun x => ?_
  unfold coulombWeight
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Without atoms at the roots, the total mass at charge `x` is the three-root Coulomb mass. -/
theorem totalMass_eq_coulombMass (γ η x : ℝ) (μ : Measure ℂ) (h0 : μ {0} = 0)
    (h2 : μ {2} = 0) (h2' : μ {-2} = 0) :
    poleTotalMass γ x (2 / γ + η) (2 / γ - η) μ =
      coulombMass γ μ (Fin.cons x ![2 / γ + η, 2 / γ - η])
        (Fin.cons 0 ![2, -2]) 0 := by
  rw [poleTotalMass_eq, coulombMass_eq_lintegral_coulombWeight]
  have e0 : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]
    simpa using h0
  have e1 : ∀ᵐ y ∂μ, y ≠ 2 := by
    rw [ae_iff]
    simpa using h2
  have e2 : ∀ᵐ y ∂μ, y ≠ -2 := by
    rw [ae_iff]
    simpa using h2'
  refine lintegral_congr_ae ?_
  filter_upwards [e0, e1, e2] with y hy0 hy1 hy2
  have hw := poleWeight_eq_coulombWeight γ η hy1 hy2
  unfold coulombWeight at hw ⊢
  rw [Fin.prod_univ_succ, hw]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_zero, zeroTilt, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hy0),
    mul_zero, ENNReal.rpow_eq_pow, ENNReal.rpow_zero, mul_one]

/-- `α₂ + α₃ = 4/γ` turns the inversion constant into `2^{-4q}`. -/
theorem frame_inversion_constant {γ : ℝ} (hγ : 0 < γ) (η q : ℝ) :
    ENNReal.rpow (∏ k, ENNReal.rpow (ENNReal.ofReal ‖(![2, -2] : Fin 2 → ℂ) k‖)
      (-(γ * (![2 / γ + η, 2 / γ - η]) k))) q =
      ENNReal.ofReal (2 ^ (-(4 * q))) := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_neg]
  rw [show ‖(2 : ℂ)‖ = 2 by simp, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
    ENNReal.rpow_eq_pow, ← ENNReal.rpow_add _ _ (by simp) ENNReal.ofReal_ne_top,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  congr 2
  field_simp
  ring

/-- The translated roots. -/
theorem frame_translate_roots :
    (fun k => 1 * (![1 / 2, -1 / 2] : Fin 2 → ℂ) k + 1 / 2) = ![1, 0] := by
  funext k
  fin_cases k <;> norm_num

theorem frame_inverse_roots :
    (fun k => ((![2, -2] : Fin 2 → ℂ) k)⁻¹) = ![1 / 2, -1 / 2] := by
  funext k
  fin_cases k <;> norm_num

/-- **The frame identity** `E[Z_ℂ(x)^w] = 2^{-4w} E[ρ(x, α₂, α₃)^w]`, `w = 1 - x/γ`. -/
theorem lintegral_totalMass_rpow_eq_rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (η x : ℝ) :
    ∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P =
      ENNReal.ofReal (2 ^ (-(4 * (1 - x / γ)))) *
        ∫⁻ ω, rho γ (M ω) x (2 / γ + η) (2 / γ - η) ^ (1 - x / γ) ∂P := by
  -- step 0: the total mass as a three-root Coulomb mass
  -- step 1: inversion sends `x` to infinity; the zero-charge root drops
  have h1 := coulombMass_inv_moment_cons P X hX γ hγ hγ2 M hM x 0
    ![2 / γ + η, 2 / γ - η] ![2, -2] (by
      intro k
      fin_cases k <;> norm_num) (1 - x / γ)
  rw [frame_inversion_constant hγ η _, frame_inverse_roots] at h1
  simp_rw [coulombMass_cons_zero] at h1
  -- step 2: translation by `1/2`
  have h2 := coulombMass_affine_moment_inf P X hX γ hγ hγ2 M hM ![2 / γ + η, 2 / γ - η]
    ![1 / 2, -1 / 2] x 1 (1 / 2) one_ne_zero
  rw [show -infSExp γ (![2 / γ + η, 2 / γ - η]) x = 1 - x / γ by
      unfold infSExp
      simp only [Fin.sum_univ_two, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp
      ring, frame_translate_roots, norm_one, Real.one_rpow, ENNReal.ofReal_one,
    one_mul] at h2
  -- step 3: the root `0` first, then inversion sends `α₃` to infinity
  have h3 := coulombMass_inv_moment_cons P X hX γ hγ hγ2 M hM (2 / γ - η) x ![2 / γ + η] ![1]
    (by
      intro k
      fin_cases k
      norm_num) (1 - x / γ)
  have hinv3 : (fun k => ((![1] : Fin 1 → ℂ) k)⁻¹) = ![1] := by
    funext k
    fin_cases k
    norm_num
  conv at h3 => rhs; lhs; simp
  rw [one_mul, hinv3] at h3
  have hswap : ∀ ω, coulombMass γ (M ω) ![2 / γ + η, 2 / γ - η] ![1, 0] x =
      coulombMass γ (M ω) (Fin.cons (2 / γ - η) ![2 / γ + η])
        (Fin.cons 0 ![1]) x :=
    fun ω => coulombMass_swap γ _ _ _ 1 0 x
  simp_rw [hswap] at h2
  -- step 4: the structure-constant mass
  conv_lhs => equals ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω)
    (Fin.cons x ![2 / γ + η, 2 / γ - η])
    (Fin.cons 0 ![2, -2]) 0) (1 - x / γ) ∂P =>
    refine lintegral_congr_ae ?_
    filter_upwards [gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM 0,
      gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM 2,
      gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM (-2)] with ω e0 e2 e2'
    rw [totalMass_eq_coulombMass γ η x _ e0 e2 e2', ENNReal.rpow_eq_pow]
  rw [h1, ← h2, h3]
  congr 1
  symm
  refine lintegral_congr_ae ?_
  filter_upwards [gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM x (2 / γ + η)
    (2 / γ - η)] with ω hω
  rw [hω, ENNReal.rpow_eq_pow]
  rfl

/-- **The structure constant in the pole frame**:
`C̄(x, α₂, α₃) = (2/γ) (2^{4(1-x/γ)} E[Z_ℂ(x)^{1-x/γ}])`. -/
theorem unitVolumeStructureConstant_eq_frame {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (η x : ℝ) :
    unitVolumeStructureConstant P M γ x (2 / γ + η) (2 / γ - η) =
      2 / γ * (ENNReal.ofReal (2 ^ (4 * (1 - x / γ))) *
        ∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P).toReal := by
  unfold unitVolumeStructureConstant
  rw [show -sExp γ x (2 / γ + η) (2 / γ - η) = 1 - x / γ by
    unfold sExp Q
    field_simp
    ring,
    lintegral_totalMass_rpow_eq_rho P X hX γ hγ hγ2 M hM η x, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

theorem extendedSeiberg3_swap12 {γ a b c : ℝ} (h : ExtendedSeiberg3 γ a b c) :
    ExtendedSeiberg3 γ b a c := by
  obtain ⟨ha, hb, hc, hs⟩ := h
  refine ⟨hb, ha, hc, ?_⟩
  conv_lhs => rhs; equals sExp γ a b c =>
    unfold sExp
    ring_nf
  rw [min_left_comm (2 / γ * (Q γ - b))]
  exact hs

theorem extendedSeiberg3_swap23 {γ a b c : ℝ} (h : ExtendedSeiberg3 γ a b c) :
    ExtendedSeiberg3 γ a c b := by
  obtain ⟨ha, hb, hc, hs⟩ := h
  refine ⟨ha, hc, hb, ?_⟩
  conv_lhs => rhs; equals sExp γ a b c =>
    unfold sExp
    ring_nf
  rw [min_comm (2 / γ * (Q γ - c))]
  exact hs

/-- The structure constant of the two-pole expansion in the order of the pole frame. -/
theorem unitVolumeStructureConstant_pole_order {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η x : ℝ}
    (hα : ExtendedSeiberg3 γ x (2 / γ + η) (2 / γ - η)) :
    unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) =
      unitVolumeStructureConstant P M γ x (2 / γ + η) (2 / γ - η) := by
  conv_lhs => arg 4; equals 2 / γ - η =>
    rw [Q]
    ring
  have h23 := extendedSeiberg3_swap23 hα
  rw [(unitVolumeStructureConstant_symmetric_extended P X M γ _ x _ hγ hγ2
    hX hM (extendedSeiberg3_swap12 h23)).1, (unitVolumeStructureConstant_symmetric_extended P X M γ x (2 / γ - η)
    (2 / γ + η) hγ hγ2 hX hM h23).2.1]

/-!
# The structure constant in a finite frame

For arbitrary charges the inversion–translation–inversion chain of `Frame` gives
`E[I_{(0,2,-2)}^{q}] = 2^{-γ(α₂+α₃) q} E[ρ(α₁, α₂, α₃)^{q}]` with `q = -s`, so the unit-volume
structure constant in the frame `(0, 1, ∞)` is an explicit positive multiple of the finite-position
unit-volume moment at `(0, 2, -2)`:
`C̄(α₁, α₂, α₃) = 2^{γ(α₂+α₃)(-s)} / C(α, z) · C̄_{(0,2,-2)}(α)`.
-/

/-- The general inversion constant `2^{-γ(α₂+α₃) q}`. -/
theorem frame_inversion_constant_gen (γ α₂ α₃ q : ℝ) :
    ENNReal.rpow (∏ k, ENNReal.rpow (ENNReal.ofReal ‖(![2, -2] : Fin 2 → ℂ) k‖)
      (-(γ * (![α₂, α₃]) k))) q =
      ENNReal.ofReal (2 ^ (-(γ * (α₂ + α₃) * q))) := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_neg]
  rw [show ‖(2 : ℂ)‖ = 2 by simp, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
    ENNReal.rpow_eq_pow, ← ENNReal.rpow_add _ _ (by simp) ENNReal.ofReal_ne_top,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  congr 2
  ring

theorem frame_infSExp_gen (γ α₁ α₂ α₃ : ℝ) :
    -infSExp γ (![α₂, α₃]) α₁ = -sExp γ α₁ α₂ α₃ := by
  unfold infSExp sExp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- **The general frame identity** `E[I_{(0,2,-2)}^q] = 2^{-γ(α₂+α₃)q} E[ρ^q]`, `q = -s`. -/
theorem lintegral_coulombMass_frame_eq_rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₁, α₂, α₃] ![0, 2, -2] 0)
        (-sExp γ α₁ α₂ α₃) ∂P =
      ENNReal.ofReal (2 ^ (-(γ * (α₂ + α₃) * (-sExp γ α₁ α₂ α₃)))) *
        ∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P := by
  have hz1 : ∀ k, (![2, -2] : Fin 2 → ℂ) k ≠ 0 := by
    intro k
    fin_cases k <;> norm_num
  have hz2 : ∀ k, (![1] : Fin 1 → ℂ) k ≠ 0 := by
    intro k
    fin_cases k
    norm_num
  -- step 1: inversion sends `α₁` to infinity; the zero-charge root drops
  have h1 := coulombMass_inv_moment_cons P X hX γ hγ hγ2 M hM α₁ 0 ![α₂, α₃] ![2, -2] hz1
    (-sExp γ α₁ α₂ α₃)
  rw [frame_inversion_constant_gen, frame_inverse_roots] at h1
  simp_rw [coulombMass_cons_zero] at h1
  -- step 2: translation by `1/2`
  have h2 := coulombMass_affine_moment_inf P X hX γ hγ hγ2 M hM ![α₂, α₃] ![1 / 2, -1 / 2] α₁ 1
    (1 / 2) one_ne_zero
  rw [frame_infSExp_gen, frame_translate_roots, norm_one, Real.one_rpow, ENNReal.ofReal_one,
    one_mul] at h2
  -- step 3: inversion sends `α₃` to infinity
  have h3 := coulombMass_inv_moment_cons P X hX γ hγ hγ2 M hM α₃ α₁ ![α₂] ![1] hz2
    (-sExp γ α₁ α₂ α₃)
  have hinv3 : (fun k => ((![1] : Fin 1 → ℂ) k)⁻¹) = ![1] := by
    funext k
    fin_cases k
    norm_num
  conv at h3 => rhs; lhs; simp
  rw [one_mul, hinv3] at h3
  have hswap : ∀ ω, coulombMass γ (M ω) ![α₂, α₃] ![1, 0] α₁ =
      coulombMass γ (M ω) (Fin.cons α₃ ![α₂]) (Fin.cons 0 ![1]) α₁ :=
    fun ω => coulombMass_swap γ _ α₂ α₃ 1 0 α₁
  simp_rw [hswap] at h2
  -- step 4: the structure-constant mass
  have h0 : (![α₁, α₂, α₃]) = Fin.cons α₁ ![α₂, α₃] := rfl
  have h0' : (![0, 2, -2] : Fin 3 → ℂ) = Fin.cons 0 ![2, -2] := rfl
  rw [h0, h0', h1, ← h2, h3]
  congr 1
  symm
  refine lintegral_congr_ae ?_
  filter_upwards [gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃] with ω hω
  rw [hω, ENNReal.rpow_eq_pow]
  rfl

/-- **The structure constant through a finite frame.** -/
theorem unitVolumeStructureConstant_eq_nPoint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) :
    unitVolumeStructureConstant P M γ α₁ α₂ α₃ =
      2 ^ (γ * (α₂ + α₃) * (-sExp γ α₁ α₂ α₃)) /
          nPointCoulombPrefactor ![α₁, α₂, α₃] ![0, 2, -2] *
        unitVolumeNPointCorrelation P M γ ![α₁, α₂, α₃] ![0, 2, -2] := by
  have hpref : 0 < nPointCoulombPrefactor ![α₁, α₂, α₃] ![0, 2, -2] := by
    unfold nPointCoulombPrefactor
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs with hij
    · refine Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) _
      fin_cases i <;> fin_cases j
      all_goals first | (simp_all; done) | norm_num
    · exact one_pos
  have hrho : ∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P =
      ENNReal.ofReal (2 ^ (γ * (α₂ + α₃) * (-sExp γ α₁ α₂ α₃))) *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₁, α₂, α₃] ![0, 2, -2] 0)
          (-sExp γ α₁ α₂ α₃) ∂P := by
    rw [lintegral_coulombMass_frame_eq_rho P X hX γ hγ hγ2 M hM α₁ α₂ α₃, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  unfold unitVolumeStructureConstant unitVolumeNPointCorrelation
  rw [show nPointSExp γ ![α₁, α₂, α₃] = sExp γ α₁ α₂ α₃ by
    unfold nPointSExp sExp
    rw [Fin.sum_univ_three]
    simp,
    hrho, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-!
# The real identity of the two-pole expansion

For `2η < x < 1/γ` the three charges `(x, 2/γ + η, 2/γ - η)` lie in the extended Seiberg domain,
so the structure-constant moment is finite, and by the frame identity so is the total moment
`E[Z_ℂ(x)^{1-x/γ}]`. The pole-subtracted observable plus the local moment is then the total
moment, which is `(γ/2) 2^{-4(1-x/γ)} C̄(x, α₂, α₃)`.
-/

/-- The charges of the two-pole expansion lie in the extended Seiberg domain. -/
theorem extendedSeiberg3_pole {γ η δ x : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hW : TwoPoleWindow γ η δ) (hx₁ : 2 * η < x) (hx₂ : x < 1 / γ) :
    ExtendedSeiberg3 γ x (2 / γ + η) (2 / γ - η) := by
  have hη := window_eta_pos hW
  have hη4 := window_eta_lt_quarter hW
  have hxγ : x / γ < 1 / γ ^ 2 := by
    rw [div_lt_iff₀ hγ]
    refine lt_of_lt_of_eq hx₂ ?_
    field_simp
  have h4 : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQ]
    grind
  · linarith
  · linarith
  · conv_lhs => equals 1 - x / γ =>
      unfold sExp Q
      field_simp
      ring
    have hxpos : 0 < x / γ := div_pos (by linarith) hγ
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
    · linarith
    · have : 2 / γ * (Q γ - x) = 1 + 4 / γ ^ 2 - 2 * (x / γ) := by
        rw [hQ]
        field_simp
        ring
      grind
    · have : 2 / γ * (Q γ - (2 / γ + η)) = 1 - 2 * η / γ := by
        rw [hQ]
        field_simp
        ring
      rw [this]
      gcongr
    · have : 2 / γ * (Q γ - (2 / γ - η)) = 1 + 2 * η / γ := by
        rw [hQ]
        field_simp
        ring
      rw [this]
      have : 0 < 2 * η / γ := by positivity
      linarith

/-- **The real identity**: the pole-subtracted observable plus the local moment is the total
moment. -/
theorem observable_add_localMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ x : ℝ} (hW : TwoPoleWindow γ η δ)
    (hx₁ : 2 * η < x) (hx₂ : x < 1 / γ)
    (hLint : Integrable (localMassReal M γ η · ^ (1 - x / γ)) P) :
    poleSubtractedObservable P M γ η x + ∫ ω, localMassReal M γ η ω ^ (1 - x / γ) ∂P =
      (∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P).toReal := by
  have hxQ : x < Q γ := by
    have : 1 / γ < Q γ := by
      rw [Q]
      have : 1 / γ < 2 / γ := by
        rw [div_lt_div_iff_of_pos_right hγ]
        norm_num
      linarith [half_pos hγ]
    linarith
  have hgood := ae_cutoffGood P X hX γ hγ hγ2 M hM hW
  have hfin := ae_totalMass_lt_top_of_lt P X hX γ hγ hγ2 M hM hW hxQ
  have hTpos : ∀ᵐ ω ∂P, 0 < poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) := by
    filter_upwards [hgood] with ω hω
    exact hω.1.trans_le ((localMass_le_cutoffTiltedMass γ η x 0 _).trans
      (cutoffTiltedMass_le_totalMass γ η x 0 _))
  set T : Ω → ℝ := fun ω =>
    (poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ) with hT
  have hTmeas : AEMeasurable T P :=
    ((aemeasurable_measure_functional P X hX γ hγ hγ2 M hM
      (measurable_poleTotalMass γ η x)).ennreal_toReal).pow_const _
  have hTofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (T ω) =
      poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) := by
    filter_upwards [hTpos, hfin] with ω h1 h2
    rw [hT, ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h1.ne' h2.ne),
      ENNReal.ofReal_toReal h2.ne]
  have hTnn : 0 ≤ᵐ[P] T := Eventually.of_forall fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hTint : Integrable T P := by
    /- The total moment at a real charge of the expansion is finite. -/
    have lintegral_totalMass_rpow_lt_top_pole :
        ∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P < ⊤ := by
      have hrho := (equatorGFF_extendedSeiberg_rho_moment P X hX γ hγ hγ2 M hM x (2 / γ + η)
        (2 / γ - η) (extendedSeiberg3_pole hγ hγ2 hW hx₁ hx₂)).2
      have hs : -sExp γ x (2 / γ + η) (2 / γ - η) = 1 - x / γ := by
        unfold sExp Q
        field_simp
        ring
      simp only [hs, ENNReal.rpow_eq_pow] at hrho
      rw [lintegral_totalMass_rpow_eq_rho P X hX γ hγ hγ2 M hM η x]
      finiteness
    refine ⟨hTmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hTnn).2 ?_⟩
    exact lintegral_congr_ae hTofReal ▸ lintegral_totalMass_rpow_lt_top_pole
  have hobs : poleSubtractedObservable P M γ η x =
      ∫ ω, (T ω - localMassReal M γ η ω ^ (1 - x / γ)) ∂P := rfl
  rw [hobs, integral_sub hTint hLint, sub_add_cancel,
    integral_eq_lintegral_of_nonneg_ae hTnn hTmeas.aestronglyMeasurable,
    lintegral_congr_ae hTofReal]

/-!
# The Mellin transform of the local mass

Given the two-insertion tail expansion of the local mass `R₁ = R_{z₂} + R_{z₃}` at the poles `2, -2`
(the estimate `twoInsertion_tail_sum_uniform`, here as a hypothesis), the complex moments `E[R₁^s]`
continue meromorphically to `Re s < β₃` (any `β₃` below the double-tail ceiling) with simple poles
at the two reflection exponents and residues `-β c` (the theorem
`complexMoment_two_tail_residues_of_inverse_moments`). The local mass is positive and has negative
moments of all orders.
-/

/-- The local mass is almost surely positive and finite. -/
theorem ae_localMassReal_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ) :
    ∀ᵐ ω ∂P, 0 < localMassReal M γ η ω ∧
      poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) < ⊤ := by
  filter_upwards [ae_cutoffGood P X hX γ hγ hγ2 M hM hW] with ω hω
  exact ⟨hω.localMassReal_pos, hω.localMass_lt_top⟩

/-- The local mass has negative real moments of all orders. -/
theorem integrable_localMassReal_rpow_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    {q : ℝ} (hq : 0 < q) : Integrable (localMassReal M γ η · ^ (-q)) P := by
  have hη := (window_eta_pos hW).le
  have hfin := lintegral_localMass_rpow_neg_lt_top P X hX γ hγ hγ2 M hM hη (window_eta_le_two_div hγ hγ2 hW) hq
  refine ⟨((aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η).pow_const _).aestronglyMeasurable, ?_⟩
  have hnn : 0 ≤ᵐ[P] (localMassReal M γ η · ^ (-q)) :=
    Eventually.of_forall fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [hasFiniteIntegral_iff_ofReal hnn]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hfin
  filter_upwards [ae_localMassReal_pos P X hX γ hγ hγ2 M hM hW] with ω hω
  rw [← ENNReal.ofReal_rpow_of_pos hω.1, localMassReal, ENNReal.ofReal_toReal hω.2.ne]

/-- The tail coefficient of a pole is positive. -/
theorem oneInsertionTailCoefficient_pos {γ α R F : ℝ} {z : ℂ} (hz : z ≠ 0) (hF : 0 < F)
    (hR : 0 < R) : 0 < oneInsertionTailCoefficient γ α z F R := by
  unfold oneInsertionTailCoefficient
  have h1 : 0 < Real.rpow ‖z‖ (-4 * α * (Q γ - α)) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
  have h2 : 0 < Real.rpow F (reflectionExponent γ α) := Real.rpow_pos_of_pos hF _
  positivity

/-- **The Mellin transform of the local mass**, from its two-insertion tail expansion. -/
theorem exists_localMass_mellin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ)
    {R₂ R₃ θ C : ℝ} (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (htail : ∀ x : ℝ, 1 ≤ x →
      |(P {ω | ENNReal.ofReal x <
          localSingularMass M (poleFactorTwo γ η) 2 γ (2 / γ + η) ω +
            localSingularMass M (poleFactorNegTwo γ η) (-2) γ (2 / γ - η) ω}).toReal -
        (oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ *
            Real.rpow x (-reflectionExponent γ (2 / γ + η)) +
          oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃ *
            Real.rpow x (-reflectionExponent γ (2 / γ - η)))| ≤
        C * Real.rpow x (-(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ)))
    (hβ : reflectionExponent γ (2 / γ - η) <
      twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ) :
    ∃ r : ℂ → ℂ, DifferentiableOn ℂ r
        {s | s.re < twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ} ∧
      ∀ s : ℂ, s.re < reflectionExponent γ (2 / γ + η) →
        Integrable (fun ω => (localMassReal M γ η ω : ℂ) ^ s) P ∧
        ∫ ω, (localMassReal M γ η ω : ℂ) ^ s ∂P =
          twoTailRational
            (oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂)
            (oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃)
            (reflectionExponent γ (2 / γ + η)) (reflectionExponent γ (2 / γ - η)) s + r s := by
  have := hX.1
  have hη := window_eta_pos hW
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hp := window_threshold_pos hγ hW
  set Lr : Ω → ℝ := localMassReal M γ η with hLr
  have hY := aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η
  have hgood := ae_localMassReal_pos P X hX γ hγ hγ2 M hM hW
  have hF₂ : 0 < poleFactorTwo γ η 2 := by
    rw [poleFactorTwo_two hγ]
    positivity
  have hF₃ : 0 < poleFactorNegTwo γ η (-2) := by
    rw [poleFactorNegTwo_negTwo hγ]
    positivity
  have htail' : ∀ t : ℝ, 1 ≤ t →
      |realUpperTail P Lr hY t -
          oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ *
            t ^ (-reflectionExponent γ (2 / γ + η)) -
          oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃ *
            t ^ (-reflectionExponent γ (2 / γ - η))| ≤
        max C 1 * t ^ (-(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ)) := by
    intro t ht
    have h := htail t ht
    conv at h => lhs; rhs; lhs; rhs; equals P {ω | t < Lr ω} =>
      symm
      refine measure_congr ?_
      rw [eventuallyEqSet_iff]
      filter_upwards [hgood] with ω hω
      rw [← poleLocalMass_eq_localSingularMass M hγ hη.le hηγ ω, hLr, localMassReal,
        ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hω.2.ne]
    simp only [Real.rpow_eq_pow] at h
    rw [realUpperTail, sub_sub]
    exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨hint, -, r, hr, -, hform, -⟩ := complexMoment_two_tail_residues_of_inverse_moments
    P Lr hY (by
      filter_upwards [hgood] with ω hω
      exact hω.1) (fun q hq =>
      integrable_localMassReal_rpow_neg P X hX γ hγ hγ2 M hM hW hq) _ _ (max C 1) _ _ _ (oneInsertionTailCoefficient_pos
      two_ne_zero hF₂ hR₂) (oneInsertionTailCoefficient_pos
      (by norm_num) hF₃ hR₃) (lt_max_of_lt_right one_pos) (by
      exact reflectionExponent_pole hγ η ▸ hp) (by
      rw [reflectionExponent_pole hγ η]
      have : reflectionExponent γ (2 / γ - η) = 1 + 2 * η / γ := by
        rw [reflectionExponent, Q]
        field_simp
        ring
      rw [this]
      have : 0 < 2 * η / γ := by positivity
      linarith) hβ htail'
  grind

/-!
# The two-pole expansion from the two-insertion tail estimate

This is the proof of [KRV, Proposition 10.1], with the coefficients of erratum K26
(see docs/ERRATA-AND-DEVIATIONS.md). In the pole frame `(0, 2, -2)`,
`C̄(α₃, x, α₂) = (2/γ) 2^{4(1-x/γ)} (E[Z_ℂ(x)^{w} - R₁^{w}] + E[R₁^{w}])`, `w = 1 - x/γ`. The first
expectation is the function shown to be holomorphic by `poleSubtractedObservable_holomorphic`; the
second is the Mellin transform of the local mass, meromorphic below the double-tail ceiling with
simple poles at the reflection exponents `w = 1 ∓ 2η/γ`, i.e. `x = ±2η`. Its residues, multiplied by
the frame factor, are `(4/γ)(Q - α) R̄(α)`; the remainder is analytic across both poles (it differs
from the meromorphic part by difference quotients of an entire function).

The two-insertion tail estimate `twoInsertion_tail_sum_uniform` enters as the hypothesis `hTail`,
its conclusion at the given field and chaos.
-/

/-- **The two-pole expansion from the two-insertion tail estimate.** -/
theorem structureConstant_two_pole_expansion_of_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ η δ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X)
    (hM : IsGMCOf P X γ M)
    (hWindow : TwoPoleWindow γ η δ)
    (hTail : ∀ (K2 K3 : Set ℂ) (_ : IsCompact K2) (_ : IsCompact K3)
      (_ : ∀ z ∈ K2, 2 ≤ ‖z‖) (_ : ∀ z ∈ K3, 2 ≤ ‖z‖)
      (_ : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
      (A2 A3 : Set ℝ) (_ : IsCompact A2) (_ : IsCompact A3)
      (_ : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
      (_ : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
      (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
      (_ : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
      (_ : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧
          ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
            ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
              ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x : ℝ, 1 ≤ x →
                |(P {ω | ENNReal.ofReal x <
                    localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                  (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                      Real.rpow x (-reflectionExponent γ α2) +
                    oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                      Real.rpow x (-reflectionExponent γ α3))| ≤
                  C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ))) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ (2 / γ + η)
            (B (2 / γ + η)) Z ∧
          IsReflectionData P γ (Q γ - η - γ / 2)
            (B (Q γ - η - γ / 2)) Z ∧
            ∃ V : Set ℂ, IsOpen V ∧
              (∀ x : ℝ, -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V) ∧
              ∃ F r : ℂ → ℂ,
                MeromorphicOn F V ∧ DifferentiableOn ℂ r V ∧
                (∀ x : ℝ, 2 * η < x ∧ x < 1 / γ →
                  F (x : ℂ) =
                    (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x
                      (2 / γ + η) : ℂ)) ∧
                ∀ᶠ z in codiscrete ℂ, z ∈ V →
                  F z =
                    (twoPoleFirstResidue P γ B Z η : ℂ) / (z - 2 * η) +
                    (twoPoleSecondResidue P γ B Z η : ℂ) / (z + 2 * η) + r z := by
  have hη := window_eta_pos hWindow
  have hηγ := window_eta_le_two_div hγ hγ2 hWindow
  have hη4 := window_eta_lt_quarter hWindow
  have hδ := hWindow.2.2.1
  have hηlt : η < 2 / γ - γ / 2 := lt_of_lt_of_le hWindow.2.1 (min_le_left _ _)
  have hceil := hWindow.2.2.2.2.2
  have hQ : Q γ - η - γ / 2 = 2 / γ - η := by
    rw [Q]
    ring
  have hα₂ : γ / 2 < 2 / γ + η ∧ 2 / γ + η < Q γ := by
    refine ⟨by linarith, ?_⟩
    linarith
  have hα₃ : γ / 2 < Q γ - η - γ / 2 ∧ Q γ - η - γ / 2 < Q γ := by
    rw [hQ]
    refine ⟨by linarith, ?_⟩
    linarith
  -- the tail estimate at the two poles
  obtain ⟨rad, sup, der, low, hF2, hF3⟩ :=
    exists_uniformPositiveC1Family_poleFactors hγ hη.le hηγ
  obtain ⟨B, Z, hSLP, hRD, htailθ⟩ := hTail _ _ isCompact_singleton isCompact_singleton
    (by simp) (by simp)
    (by intro z2 hz2 z3 hz3; rw [hz2, hz3]; norm_num)
    _ _ isCompact_singleton isCompact_singleton
    (by intro α hα; exact hα ▸ hα₂) (by intro α hα; exact hα ▸ hα₃)
    _ _ rad sup der low hF2 hF3
  have hRD₂ := hRD _ (Or.inl rfl)
  have hRD₃ := hRD _ (Or.inr rfl)
  refine ⟨B, Z, hSLP, hRD₂, hRD₃, ?_⟩
  have hR₂ := (reflectionBarR_positive_finite P γ (2 / γ + η) hγ hγ2 hα₂ _ Z hRD₂).1
  have hR₃ := (reflectionBarR_positive_finite P γ (Q γ - η - γ / 2) hγ hγ2 hα₃ _ Z hRD₃).1
  generalize hR₂def : reflectionBarR P γ (2 / γ + η) (B (2 / γ + η)) Z = R₂ at hR₂
  generalize hR₃def : reflectionBarR P γ (Q γ - η - γ / 2) (B (Q γ - η - γ / 2)) Z = R₃ at hR₃
  -- the cut below the double-tail ceiling
  rw [hQ] at hceil
  obtain ⟨θ, hθ, hθβ⟩ : ∃ θ : ℝ, 0 < θ ∧
      1 + (2 * η + δ) / γ < twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ :=
    ⟨(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - (1 + (2 * η + δ) / γ)) / 2,
      by linarith, by linarith⟩
  obtain ⟨C, -, hC⟩ := htailθ θ hθ
  have hβ : reflectionExponent γ (2 / γ - η) <
      twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ := by
    rw [reflectionExponent_pole_neg hγ η]
    have : 2 * η / γ < (2 * η + δ) / γ := by
      rw [div_lt_div_iff_of_pos_right hγ]
      linarith
    linarith
  obtain ⟨rL, hrL, hmellin⟩ :=
    exists_localMass_mellin P X hX γ hγ hγ2 M hM hWindow hR₂ hR₃ (by
      intro x hx
      have h := hC 2 rfl _ rfl _ rfl _ rfl _ rfl
        _ rfl x hx
      rw [hR₂def, hR₃def, hQ] at h
      exact h) hβ
  -- the holomorphic pole-subtracted part
  obtain ⟨-, Xc, hXc, -⟩ := id hM
  obtain ⟨V₁, hV₁o, hV₁int, F₁, hF₁d, hF₁real, -⟩ :=
    poleSubtractedObservable_holomorphic P X M γ η δ hγ hγ2 hX Xc hXc hM hWindow
  -- notation
  have hβ₁v : reflectionExponent γ (2 / γ + η) = 1 - 2 * η / γ := reflectionExponent_pole hγ η
  have hβ₂v : reflectionExponent γ (2 / γ - η) = 1 + 2 * η / γ := reflectionExponent_pole_neg hγ η
  /- The tail coefficient at `2` is `2^{-4p₂} R̄`. -/
  have hc₁v :
      oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ =
        2 ^ (-(4 * (1 - 2 * η / γ))) * R₂ := by
    unfold oneInsertionTailCoefficient
    rw [poleFactorTwo_two hγ, reflectionExponent_pole hγ η]
    conv_lhs => lhs; lhs; lhs; simp
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    rw [Q]
    field_simp
    ring
  have hc₂v := tailCoefficient_negTwo hγ η R₃
  generalize hc₁def : oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ = c₁
    at hmellin hc₁v
  generalize hc₂def : oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2))
    R₃ = c₂ at hmellin hc₂v
  rw [hβ₁v, hβ₂v] at hmellin
  set β₃ : ℝ := twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ with hβ₃def
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ,
      G = fun z : ℂ => (2 / (γ : ℂ)) * (2 : ℂ) ^ (4 * (1 - z / (γ : ℂ))) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => G z * (1 - z / γ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, T = fun z =>
      twoTailRational c₁ c₂ (1 - 2 * η / γ) (1 + 2 * η / γ) (1 - z / γ) := ⟨_, rfl⟩
  obtain ⟨Rl, hRl⟩ : ∃ Rl : ℂ → ℂ, Rl = fun z => rL (1 - z / γ) := ⟨_, rfl⟩
  set V : Set ℂ := V₁ ∩ {z : ℂ | (1 - z / γ).re < β₃} with hVdef
  -- regularity
  have hwd : Differentiable ℂ fun z : ℂ => 1 - z / γ := by fun_prop
  have hGd : Differentiable ℂ G := by
    rw [hG]
    intro z
    exact (differentiableAt_const _).mul (((hwd z).const_mul 4).const_cpow (Or.inl two_ne_zero))
  have hhd : Differentiable ℂ h := by
    exact hh ▸ hGd.mul hwd
  have hVopen : IsOpen V :=
    hV₁o.inter (isOpen_lt (Complex.continuous_re.comp hwd.continuous) continuous_const)
  have hRld : DifferentiableOn ℂ Rl V := by
    exact hRl ▸ hrL.comp hwd.differentiableOn fun z hz => hz.2
  have hF₁V : DifferentiableOn ℂ F₁ V := hF₁d.mono inter_subset_left
  have hdslope : ∀ a : ℂ, DifferentiableOn ℂ (dslope h a) V := fun a =>
    ((Complex.differentiableOn_dslope Filter.univ_mem).2 hhd.differentiableOn).mono
      (subset_univ V)
  have hTform : ∀ z : ℂ, z ≠ 2 * η → z ≠ -(2 * η) →
      T z = ((γ * c₁ : ℝ) : ℂ) * (1 - z / (γ : ℂ)) / (z - 2 * η) +
        ((γ * c₂ : ℝ) : ℂ) * (1 - z / (γ : ℂ)) / (z + 2 * η) := by
    intro z hz1 hz2
    have h1 : z - 2 * η ≠ 0 := sub_ne_zero.mpr hz1
    have h2 : z + 2 * η ≠ 0 := by
      intro h
      exact hz2 (eq_neg_of_add_eq_zero_left h)
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    simp only [hT, twoTailRational]
    push_cast
    conv_lhs => lhs; rhs; equals (z - 2 * η) / γ =>
      field_simp
      ring
    conv_lhs => rhs; rhs; equals (z + 2 * η) / γ =>
      field_simp
      ring
    field_simp
  -- the residues
  have hres₁ : ((γ * c₁ : ℝ) : ℂ) * h (2 * η) = (twoPoleFirstResidue P γ B Z η : ℂ) := by
    simp only [twoPoleFirstResidue, hR₂def, ← firstResidue_eq hγ η R₂, ← hc₁v, hh, hG]
    conv_lhs => rhs; lhs; rhs; equals (((2 : ℝ) ^ (4 * (1 - 2 * η / γ)) : ℝ) : ℂ) =>
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    push_cast
    ring
  have hres₂ : ((γ * c₂ : ℝ) : ℂ) * h (-(2 * η)) =
      (twoPoleSecondResidue P γ B Z η : ℂ) := by
    simp only [twoPoleSecondResidue, hR₃def, ← secondResidue_eq hγ η R₃, ← hc₂v, hh, hG]
    conv_lhs => rhs; lhs; rhs; equals (((2 : ℝ) ^ (4 * (1 + 2 * η / γ)) : ℝ) : ℂ) =>
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      ring_nf
    push_cast
    ring
  refine ⟨V, hVopen, ?_, fun z => G z * (F₁ z + (T z + Rl z)),
    fun z => G z * (F₁ z + Rl z) + ((γ * c₁ : ℝ) : ℂ) * dslope h (2 * η) z +
      ((γ * c₂ : ℝ) : ℂ) * dslope h (-(2 * η)) z, ?_, ?_, ?_, ?_⟩
  · -- the interval lies in `V`
    intro x hx
    refine ⟨hV₁int x hx, ?_⟩
    show (1 - (x : ℂ) / γ).re < β₃
    rw [re_one_sub_div, Complex.ofReal_re]
    have : -(x / γ) < (2 * η + δ) / γ := by
      rw [← neg_div, div_lt_div_iff_of_pos_right hγ]
      linarith [hx.1]
    linarith
  · -- meromorphy
    intro z hz
    have hGm := (hGd.analyticAt z).meromorphicAt
    have hF₁m := (hF₁d.analyticAt (hV₁o.mem_nhds hz.1)).meromorphicAt
    have hRlm := (hRld.analyticAt (hVopen.mem_nhds hz)).meromorphicAt
    have hTm : MeromorphicAt T z := by
      simp only [hT, twoTailRational]
      apply MeromorphicAt.add <;> apply MeromorphicAt.div <;>
        exact (Differentiable.analyticAt (by fun_prop) z).meromorphicAt
    exact hGm.mul (hF₁m.add (hTm.add hRlm))
  · -- the remainder is holomorphic
    exact ((hGd.differentiableOn.mul (hF₁V.add hRld)).add
      ((differentiableOn_const _).mul (hdslope _))).add ((differentiableOn_const _).mul (hdslope _))
  · -- the real identity
    rintro x ⟨hx₁, hx₂⟩
    have hxI : -2 * η - δ < x := by linarith
    have hLnn : ∀ ω, 0 ≤ localMassReal M γ η ω := fun ω => ENNReal.toReal_nonneg
    have hwre : ((1 - x / γ : ℝ) : ℂ).re < 1 - 2 * η / γ := by
      rw [Complex.ofReal_re]
      have : 2 * η / γ < x / γ := by
        rw [div_lt_div_iff_of_pos_right hγ]
        exact hx₁
      linarith
    obtain ⟨hLint_c, hLeq⟩ := hmellin _ hwre
    have hfun : (fun ω => ((localMassReal M γ η ω : ℝ) : ℂ) ^ (((1 - x / γ : ℝ)) : ℂ)) =
        fun ω => ((localMassReal M γ η ω ^ (1 - x / γ) : ℝ) : ℂ) :=
      funext fun ω => (Complex.ofReal_cpow (hLnn ω) _).symm
    have hLint : Integrable (localMassReal M γ η · ^ (1 - x / γ)) P := by
      rw [hfun] at hLint_c
      exact hLint_c.re
    have hobs := observable_add_localMoment P X hX γ hγ hγ2 M hM hWindow hx₁ hx₂ hLint
    have hF₁x := hF₁real x ⟨hxI, hx₂⟩
    have hTR : T x + Rl x = ∫ ω, localMassReal M γ η ω ^ (1 - x / γ) ∂P := by
      simp only [hT, hRl]
      rw [show (1 - x / γ) = ((1 - x / γ : ℝ) : ℂ) by push_cast; ring, ← integral_complex_ofReal,
        ← hfun, hLeq]
    rw [unitVolumeStructureConstant_pole_order P X hX γ hγ hγ2 M hM
      (extendedSeiberg3_pole hγ hγ2 hWindow hx₁ hx₂),
      unitVolumeStructureConstant_eq_frame P X hX γ hγ hγ2 M hM η x]
    show G x * (F₁ x + (T x + Rl x)) = _
    rw [show G x = ((2 / γ) * 2 ^ (4 * (1 - x / γ)) : ℝ) by
      simp only [hG]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      ring,
      hF₁x, hTR, ← Complex.ofReal_add, ← Complex.ofReal_mul, hobs]
    congr 1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  · -- the pole decomposition off the poles
    have hfin : ({2 * (η : ℂ), -(2 * (η : ℂ))} : Set ℂ).Finite := Set.toFinite _
    filter_upwards [(compl_finite_mem_codiscreteWithin hfin)] with z hz _
    have hz1 : z ≠ 2 * η := fun h => hz (by simp [h])
    have hz2 : z ≠ -(2 * η) := fun h => hz (by simp [h])
    have h1 : z - 2 * η ≠ 0 := sub_ne_zero.mpr hz1
    have h2 : z + 2 * η ≠ 0 := fun h => hz2 (eq_neg_of_add_eq_zero_left h)
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    rw [← hres₁, ← hres₂]
    show G z * (F₁ z + (T z + Rl z)) = _
    rw [hTform z hz1 hz2, dslope_of_ne _ hz1, dslope_of_ne _ hz2, slope_def_field,
      slope_def_field, show h z = G z * (1 - z / γ) by rw [hh]]
    field_simp
    ring

end DOZZ.Proofs
