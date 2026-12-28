module

public import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.PoleSubtracted.CutoffGood
public import DOZZ.Statements.FourPoint.GammaHalfMoment
import DOZZ.Complex.TwoTail
import DOZZ.Brownian.Reflection.PositiveFinite
public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.ShiftEquations.PoleSubtracted.MomentBounds
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.ShiftEquations.TwoPole.Frame
import DOZZ.GMC.Moments.RhoMoment
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
import DOZZ.ShiftEquations.PoleSubtracted.Holomorphy
import Mathlib.Analysis.Complex.RemovableSingularity
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The smooth factor of the local mass at the pole `2`, clamped to be globally bounded. -/
def poleFactorTwo (γ η : ℝ) (x : ℂ) : ℝ :=
  min ‖x‖ 3 ^ (γ * (2 / γ + η)) * (min ‖x‖ 3 / max ‖x + 2‖ 1) ^ (γ * (2 / γ - η))

/-- The smooth factor of the local mass at the pole `-2`, clamped to be globally bounded. -/
def poleFactorNegTwo (γ η : ℝ) (x : ℂ) : ℝ :=
  min ‖x‖ 3 ^ (γ * (2 / γ - η)) * (min ‖x‖ 3 / max ‖x - 2‖ 1) ^ (γ * (2 / γ + η))

variable {Ω : Type*} [MeasurableSpace Ω] {a γ : ℝ} {P : Measure Ω} {F : ℂ → ℝ} {X : Ω → Distr}
  {b : ℝ} {z : ℂ} {r : ℝ} (hX : IsEquatorGFF P X) (hγ : 0 < γ) {M : Ω → Measure ℂ} {η : ℝ}
  (hγ2 : γ < 2) (hz : ‖z‖ = 2) {δ : ℝ} (hM : IsGMCOf P X γ M) (R : ℝ) (hη : 0 ≤ η) (ha : 0 ≤ a)
  (hW : TwoPoleWindow γ η δ) (hηγ : η ≤ 2 / γ)

include hγ

theorem mul_two_div_add :
    γ * (2 / γ + η) = 2 + γ * η := by
  field_simp

theorem mul_two_div_sub :
    γ * (2 / γ - η) = 2 - γ * η := by
  field_simp

include hη in
theorem exponent_add_nonneg :
    0 ≤ γ * (2 / γ + η) := by
  positivity

include hηγ in
theorem exponent_sub_nonneg :
    0 ≤ γ * (2 / γ - η) := by
  positivity

omit hγ in
theorem two_rpow_mul_half_rpow : (2 : ℝ) ^ a * (2 / 4) ^ b = 2 ^ (a - b) := by
  rw [show  2 / 4  = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.rpow_sub (by norm_num), div_eq_mul_inv]

theorem poleFactorTwo_two :
    poleFactorTwo γ η 2 = 2 ^ (2 * γ * η) := by
  unfold poleFactorTwo
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(2 : ℂ) + 2‖ = 4 by norm_num, min_eq_left (by linarith),
    max_eq_left (by linarith), mul_two_div_add hγ, mul_two_div_sub hγ,
    two_rpow_mul_half_rpow]
  ring_nf

theorem poleFactorNegTwo_negTwo :
    poleFactorNegTwo γ η (-2) = 2 ^ (-(2 * γ * η)) := by
  unfold poleFactorNegTwo
  rw [show ‖(-2 : ℂ)‖ = 2 by norm_num, show ‖(-2 : ℂ) - 2‖ = 4 by norm_num, min_eq_left (by linarith),
    max_eq_left (by linarith), mul_two_div_add hγ, mul_two_div_sub hγ,
    two_rpow_mul_half_rpow]
  ring_nf

omit hγ

include ha in
theorem ennrpow_pole_eq {p s : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hs : 0 < s) :
    ENNReal.rpow (ENNReal.ofReal p / ENNReal.ofReal r) a *
        ENNReal.rpow (ENNReal.ofReal p / ENNReal.ofReal s) b =
      ENNReal.ofReal (p ^ a * (p / s) ^ b) * ENNReal.rpow (ENNReal.ofReal r) (-a) := by
  rw [show ENNReal.rpow _ b =
      ENNReal.ofReal ((p / s) ^ b) by simp [← ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_rpow_of_pos (div_pos hp hs)]]
  rcases hr.eq_or_lt with hr0 | hrpos
  · subst hr0
    rcases ha.eq_or_lt with ha0 | hapos
    · subst ha0
      simp
    · rw [ENNReal.ofReal_zero, ENNReal.div_zero (by positivity), ENNReal.rpow_eq_pow,
        ENNReal.top_rpow_of_pos hapos, ENNReal.rpow_eq_pow,
        ENNReal.zero_rpow_of_neg (neg_neg_of_pos hapos), ENNReal.top_mul (by positivity),
        ENNReal.mul_top (by positivity)]
  · rw [ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ← ENNReal.ofReal_div_of_pos hrpos,
      ENNReal.ofReal_rpow_of_pos (div_pos hp hrpos), ENNReal.ofReal_rpow_of_pos hrpos,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    grind [Real.div_rpow, Real.rpow_neg]

include hz in
theorem norm_bounds {x : ℂ} (hx : ‖x - z‖ < r) :
    2 - r < ‖x‖ ∧ ‖x‖ < 2 + r ∧ 4 - r < ‖x + z‖ := by
  have h1 := norm_sub_norm_le z x
  have h2 := norm_sub_norm_le x z
  have h3 : ‖_ - (x - z)‖ ≤ ‖x + z‖ + ‖x - z‖ := norm_sub_le ..
  rw [show  x + z  - (x - z) = 2 * z by ring, norm_mul, hz, show ‖(2 : ℂ)‖ = 2 by norm_num] at h3
  grind [norm_sub_rev]

theorem localSingularMass_eq_setLIntegral {Ω : Type*} (M : Ω → Measure ℂ) (F : ℂ → ℝ)
    (z : ℂ) (γ α : ℝ) (ω : Ω) :
    localSingularMass M F z γ α ω =
      ∫⁻ x in Metric.ball z 1,
        ENNReal.ofReal (F x) * ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α) ∂ M ω  := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  rfl

theorem exists_fderiv_bound (hF : ContDiffOn ℝ 1 F (Metric.ball z (1 / 2))) :
    ∃ D , 0 ≤ D ∧ ∀ w ∈ Metric.closedBall z (1 / 4), ‖fderiv ℝ F w‖ ≤ D := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall z (1 / 4)).exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono (Metric.closedBall_subset_ball (by norm_num)))
  exact ⟨max C 0, by positivity, fun w hw => (hC w hw).trans (by simp)⟩

include hz

theorem contDiffOn_clamp :
    ContDiffOn ℝ 1 (fun x  => min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b)
      (Metric.ball z (1 / 2)) := by
  have hx : ∀ x ∈ Metric.ball z (1 / 2), 3 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2 ∧ 7 / 2 < ‖x + z‖ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := norm_bounds hz (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
    grind
  have hcongr : ∀ x ∈ Metric.ball z (1 / 2),
      min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b = ‖x‖ ^ a * (‖x‖ / ‖x + z‖) ^ b := by
    grind
  refine ContDiffOn.congr ?_ hcongr
  intro x hxb
  obtain ⟨h1, h2, h3⟩ := hx x hxb
  have hn1 : ContDiffAt ℝ 1 (fun y : ℂ => ‖y‖) x :=
    contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith))
  have hxz  := norm_pos_iff.mp (by linarith)
  have hne2 : ‖x + z‖ ≠ 0 := by linarith
  exact ((hn1.rpow_const_of_ne (by linarith)).mul
    ((hn1.fun_div ((contDiffAt_id.add contDiffAt_const).norm ℝ hxz) hne2).rpow_const_of_ne (by positivity))).contDiffWithinAt

include ha

theorem uniform_of_clamp (hF : F = fun x : ℂ => min ‖x‖ 3 ^ a * (min ‖x‖ 3 / max ‖x + z‖ 1) ^ b) (hb : 0 ≤ b) (hab : a + b = 4) (hlow : 1 / 16 ≤ F z) {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ w ∈ Metric.closedBall z (1 / 4), ‖fderiv ℝ F w‖ ≤ D) :
    UniformPositiveC1Family {z} (fun _ => {F}) (1 / 4) 81 D (1 / 16) := by
  subst hF
  refine ⟨by norm_num, by norm_num, hD0, by norm_num, ?_⟩
  intro z' hz' F' hF'
  rw [hz', hF']
  refine ⟨by fun_prop, fun x => ⟨by positivity, ?_⟩, hlow, ?_, hD⟩
  · rw [abs_of_nonneg (by positivity)]
    exact (show min _ 3 ^ a * (min _ 3 / max ‖x + z‖ 1) ^ b ≤ 3 ^ (a + b) by
        have h0 : 0 ≤ min ‖x‖ 3 := le_min (norm_nonneg x) (by norm_num)
        have h1 : 1 ≤ max ‖x + z‖ 1 := le_max_right ..
        have h3 : min ‖x‖ 3 ≤ 3 := min_le_right ..
        have h4  := (div_le_self h0 h1).trans h3
        rw [Real.rpow_add (by norm_num)]
        gcongr).trans_eq (by rw [hab]; norm_num)
  · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    exact contDiffOn_clamp hz

omit ha hz

include hγ

include hη hηγ in
/-- **The two smooth factors form uniform positive `C¹` families** at the two poles, with
common constants. -/
theorem exists_uniformPositiveC1Family_poleFactors :
    ∃ radius supBound derivBound lowerBound : ℝ,
      UniformPositiveC1Family {2} (fun _ => {poleFactorTwo γ η}) radius supBound derivBound
          lowerBound ∧
        UniformPositiveC1Family {-2} (fun _ => {poleFactorNegTwo γ η}) radius supBound
          derivBound lowerBound := by
  have ha := exponent_add_nonneg hγ hη
  have hb := exponent_sub_nonneg hγ hηγ
  have hab : γ * (2 / γ + η) + γ * (2 / γ - η) = 4 := by
    grind
  have hF2 : poleFactorTwo γ η = fun x  => min _ 3 ^ (γ * (2 / γ + η)) *
      (min _ 3 / max ‖x + 2‖ 1) ^ (γ * (2 / γ - η)) := rfl
  have hF3 : poleFactorNegTwo γ η = fun x : ℂ => min ‖x‖ 3 ^ (γ * (2 / γ - η)) *
      (min ‖x‖ 3 / max ‖x + -2‖ 1) ^ (γ * (2 / γ + η)) := by
    rfl
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hsm2 : ContDiffOn ℝ 1 (poleFactorTwo γ η) (Metric.ball 2 (1 / 2)) := by
    rw [hF2]; exact contDiffOn_clamp hn2
  have hsm3 : ContDiffOn ℝ 1 (poleFactorNegTwo γ η) (Metric.ball (-2) (1 / 2)) := by
    rw [hF3]; exact contDiffOn_clamp (by norm_num)
  obtain ⟨D₂, hD₂0, hD₂⟩ := exists_fderiv_bound hsm2
  obtain ⟨D₃, hD₃0, hD₃⟩ := exists_fderiv_bound hsm3
  exact ⟨1 / 4, 81, max D₂ D₃, 1 / 16, uniform_of_clamp hn2 ha hF2 hb hab (by
      rw [poleFactorTwo_two hγ]
      exact (by norm_num : (1 / 16 : ℝ) ≤ 1).trans (Real.one_le_rpow (by norm_num) (by positivity))) (le_max_of_le_left hD₂0) fun w hw => (hD₂ w hw).trans (by simp), uniform_of_clamp (by norm_num) hb hF3 ha (by linarith) (by
      rw [poleFactorNegTwo_negTwo hγ]
      calc _ = 2 ^ (-4 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (le_max_of_le_right hD₃0) fun w hw => (hD₃ w hw).trans (by simp)⟩

theorem reflectionExponent_pole_neg :
    reflectionExponent γ (2 / γ - η) = 1 + 2 * η / γ := by
  grind [reflectionExponent, Q]

/-- The tail coefficient at `2` is `2^{-4p₂} R̄`. -/
theorem tailCoefficient_two :
    oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R =
      2 ^ (-(4 * (1 - 2 * η / γ))) * R := by
  unfold oneInsertionTailCoefficient
  rw [poleFactorTwo_two hγ, reflectionExponent_pole (η := η) hγ, show ‖(2 : ℂ)‖ = 2 by simp, Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity)]
  congr 2
  rw [Q]
  grind

/-- The tail coefficient at `-2` is `2^{-4p₃} R̄`. -/
theorem tailCoefficient_negTwo :
    oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R =
      2 ^ (-(4 * (1 + 2 * η / γ))) * R := by
  unfold oneInsertionTailCoefficient
  rw [poleFactorNegTwo_negTwo hγ, reflectionExponent_pole_neg (η := η) hγ, show ‖(-2 : ℂ)‖ = 2 by simp, Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity)]
  congr 2
  rw [Q]
  grind

/-- The first residue: `γ c₂ (2/γ) 2^{4p₂} p₂ = (4/γ)(Q - α₂) R̄`. -/
theorem firstResidue_eq :
    γ * (2 ^ (-(4 * (1 - 2 * η / γ))) * R) *
        (2 / γ * 2 ^ (4 * (1 - 2 * η / γ)) * (1 - 2 * η / γ)) =
      4 / γ * (Q γ - (2 / γ + η)) * R := by
  have h : (2 : ℝ) ^ (-(4 * (1 - 2 * η / γ))) * 2 ^ (4 * (1 - 2 * η / γ)) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have hA0 : (2 : ℝ) ^ (-(4 * (1 - 2 * η / γ))) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ (-(4 * (1 - 2 * η / γ))) = A at h hA0 ⊢
  generalize (2 : ℝ) ^ (4 * (1 - 2 * η / γ)) = B at h ⊢
  have hB  := eq_inv_of_mul_eq_one_right h
  subst hB
  rw [Q]
  grind

/-- The second residue: `γ c₃ (2/γ) 2^{4p₃} p₃ = (4/γ)(Q - (Q - η) + γ/2) R̄`. -/
theorem secondResidue_eq :
    γ * (2 ^ (-(4 * (1 + 2 * η / γ))) * R) *
        (2 / γ * 2 ^ (4 * (1 + 2 * η / γ)) * (1 + 2 * η / γ)) =
      4 / γ * (Q γ - (Q γ - η) + γ / 2) * R := by
  have h : (2 : ℝ) ^ (-(4 * (1 + 2 * η / γ))) * 2 ^ (4 * (1 + 2 * η / γ)) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  grind

include hX hγ2 hM hW

/-- The local mass is almost surely positive and finite. -/
theorem ae_localMassReal_pos :
    ∀ᵐ ω ∂P, 0 < localMassReal M γ η ω ∧
      poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) < ⊤ := by
  filter_upwards [ae_cutoffGood P X hX γ hγ hγ2 M hM hW] with ω hω
  exact ⟨hω.localMassReal_pos, hω.localMass_lt_top⟩

omit hγ hX hγ2 hM hW in
/-- The tail coefficient of a pole is positive. -/
theorem oneInsertionTailCoefficient_pos {α F : ℝ} (hz : z ≠ 0) (hF : 0 < F) (hR : 0 < R) : 0 < oneInsertionTailCoefficient γ α z F R := by
  unfold oneInsertionTailCoefficient
  have h1 : 0 < Real.rpow ‖z‖ (-4 * α * (Q γ - α)) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
  have h2 : 0 < Real.rpow F (reflectionExponent γ α) := Real.rpow_pos_of_pos hF _
  positivity

/-- **The Mellin transform of the local mass**, from its two-insertion tail expansion. -/
theorem exists_localMass_mellin {R₂ R₃ θ C : ℝ} (hR₂ : 0 < R₂) (hR₃ : 0 < R₃) (htail : ∀ x , 1 ≤ x →
      |(P {ω | ENNReal.ofReal x <
          localSingularMass M (poleFactorTwo γ η) 2 γ (2 / γ + η) ω +
            localSingularMass M (poleFactorNegTwo γ η) (-2) γ (2 / γ - η) ω}).toReal -
        (oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ *
            Real.rpow x (-reflectionExponent γ (2 / γ + η)) +
          oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃ *
            Real.rpow x (-reflectionExponent γ (2 / γ - η)))| ≤
        C * Real.rpow x (-(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ))) (hβ : reflectionExponent γ (2 / γ - η) <
      twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ) :
    ∃ r , DifferentiableOn ℂ r
        {s | s.re < twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ} ∧
      ∀ s , s.re < reflectionExponent γ (2 / γ + η) →
        Integrable (fun ω => ((localMassReal M γ η ω : ℝ) : ℂ) ^ s) P ∧
        ∫ ω, ((localMassReal M γ η ω : ℝ) : ℂ) ^ s ∂P =
          twoTailRational
            (oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂)
            (oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃)
            (reflectionExponent γ (2 / γ + η)) (reflectionExponent γ (2 / γ - η)) s + r s := by
  have := hX.1
  have hη :=  window_eta_pos hW 
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hp := window_threshold_pos hγ hW
  set Lr : Ω → ℝ := localMassReal M γ η with hLr
  have hY : AEMeasurable Lr P := aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η
  have hgood := ae_localMassReal_pos hX hγ hγ2 hM hW
  have hβ₁ : 0 < reflectionExponent γ (2 / γ + η) := by
    grind [reflectionExponent_pole]
  have hβ₁₂ : reflectionExponent γ (2 / γ + η) < reflectionExponent γ (2 / γ - η) := by
    rw [reflectionExponent_pole (η := η) hγ]
    have : reflectionExponent γ (2 / γ - η) = 1 + 2 * η / γ := by
      grind [reflectionExponent, Q]
    rw [this]
    have : 0 < 2 * η / γ := by positivity
    linarith
  have hF₂ : 0 < poleFactorTwo γ η 2 := by
    rw [poleFactorTwo_two hγ]
    positivity
  have hF₃ : 0 < poleFactorNegTwo γ η (-2) := by
    rw [poleFactorNegTwo_negTwo hγ]
    positivity
  have hc₁ := oneInsertionTailCoefficient_pos (γ := γ) (α := 2 / γ + η) (z := (2 : ℂ)) _ two_ne_zero hF₂ hR₂
  have hc₂ := oneInsertionTailCoefficient_pos (γ := γ) (α := 2 / γ - η) (z := (-2 : ℂ)) _ (by norm_num) hF₃ hR₃
  obtain ⟨hint, -, r, hr, -, hform, -⟩ := complexMoment_two_tail_residues_of_inverse_moments _ hY (by simp_all)  fun q =>
 by
      intro hq
      refine ⟨((aemeasurable_localMassReal P X hX γ hγ hγ2 M hM η).pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _ : 0 ≤ᵐ[P] fun ω => localMassReal M γ η ω ^ (-q))]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (lintegral_localMass_rpow_neg_lt_top hX hγ hγ2 hM (window_eta_pos hW).le (window_eta_le_two_div hγ hγ2 hW) hq)
      filter_upwards [ae_localMassReal_pos hX hγ hγ2 hM hW] with ω hω
      rw [← ENNReal.ofReal_rpow_of_pos hω.1, localMassReal, ENNReal.ofReal_toReal hω.2.ne]   hc₁ hc₂ (lt_max_of_lt_right one_pos) hβ₁ hβ₁₂ hβ (by
      intro t ht
      have hevent :  P {ω | t < Lr ω}  = P {ω | ENNReal.ofReal t <
          localSingularMass M (poleFactorTwo γ η) 2 γ (2 / γ + η) ω +
            localSingularMass M (poleFactorNegTwo γ η) (-2) γ (2 / γ - η) ω} := by
        refine measure_congr ?_
        rw [eventuallyEqSet_iff]
        filter_upwards [hgood] with ω hω
        rw [← show poleLocalMass γ _ (2 / γ - η) _ = localSingularMass M _ 2 γ _ ω + localSingularMass M _ _ γ _ ω by
            rw [poleLocalMass_eq, poleBalls, lintegral_union Metric.isOpen_ball.measurableSet
              (by
                refine Metric.ball_disjoint_ball ?_
                rw [dist_eq_norm, show (2 : ℂ) - -2 = 4 by ring]
                norm_num), localSingularMass_eq_setLIntegral, localSingularMass_eq_setLIntegral]
            congr 1
            · exact setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
                fun x =>  by
                  intro hx
                  have hx' : ‖x - 2‖ < 1 := by grind [Metric.mem_ball, dist_eq_norm]
                  obtain ⟨h1, h2, h3⟩ := norm_bounds  (by norm_num) hx'
                  have hnp : normPlus x = _ := max_eq_right (by linarith)
                  unfold poleWeight poleFactorTwo
                  grind [ennrpow_pole_eq, exponent_add_nonneg] 
            · exact setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
                fun x =>  by
                  intro hx
                  have hx' : ‖x - -2‖ < 1 := by grind [Metric.mem_ball, dist_eq_norm]
                  obtain ⟨h1, h2, h3⟩ := norm_bounds  (by norm_num) hx'
                  rw [show x + -2 = x - 2 by ring] at h3
                  rw [show x - -2 = x + 2 by ring] at hx' ⊢
                  have hnp : normPlus x = _ := max_eq_right (by linarith)
                  unfold poleWeight poleFactorNegTwo
                  grind [mul_comm, ennrpow_pole_eq, exponent_sub_nonneg] , hLr, localMassReal,
          ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hω.2.ne]
      have h := htail t ht
      rw [← hevent] at h
      calc _ = |(P {ω | t < Lr ω}).toReal -
            (oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ *
                t ^ (-reflectionExponent γ (2 / γ + η)) +
              oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃ *
                t ^ (-reflectionExponent γ (2 / γ - η)))| := by
            rw [realUpperTail, sub_sub]
        _ ≤ C * t ^ (-(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ)) := h
        _ ≤ max C 1 * t ^ (-(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  grind

omit hX hM in
/-- The charges of the two-pole expansion lie in the extended Seiberg domain. -/
theorem extendedSeiberg3_pole {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < 1 / γ) :
    ExtendedSeiberg3 γ x (2 / γ + η) (2 / γ - η) := by
  have hη := window_eta_pos hW
  have hη4 := window_eta_lt_quarter hW
  have hxγ : x / γ < 1 / γ ^ 2 := by
    rw [div_lt_iff₀ hγ]
    exact hx₂.trans_eq (by field_simp)
  have h4 : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · linarith
  · linarith
  · rw [show -sExp .. = 1 - x / γ by
        unfold sExp Q
        grind]
    have hxpos : 0 < x / γ := div_pos (by linarith) hγ
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
    · linarith
    · have : 2 / γ * (Q γ - x) = 1 + 4 / γ ^ 2 - 2 * (x / γ) := by
        grind
      grind
    · rw [show 2 / γ * (Q γ - (2 / γ + η)) = 1 - 2 * η / γ by grind]
      gcongr
    · rw [show 2 / γ * (Q γ - (2 / γ - η)) = 1 + 2 * η / γ by grind]
      have : 0 < 2 * η / γ := by positivity
      linarith

/-- **The real identity**: the pole-subtracted observable plus the local moment is the total
moment. -/
theorem observable_add_localMoment {x : ℝ} (hx₁ : 2 * η < x) (hx₂ : x < 1 / γ) (hLint : Integrable (fun ω => localMassReal M γ η ω ^ (1 - x / γ)) P) :
    poleSubtractedObservable P M γ η x + ∫ ω, localMassReal M γ η ω ^ (1 - x / γ) ∂P =
      (∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P).toReal := by
  have hxQ : x < Q γ := by
    have : 1 / γ < Q γ := by
      rw [Q]
      have : 1 / γ < 2 / γ := by
        rw [div_lt_div_iff_of_pos_right hγ]
        norm_num
      linarith
    linarith
  have hTpos : ∀ᵐ ω ∂P, 0 < poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) := by
    filter_upwards [ ae_cutoffGood P X hX γ hγ hγ2 M hM hW ] with ω hω
    exact hω.1.trans_le ((localMass_le_cutoffTiltedMass γ η 0 x).trans
      (cutoffTiltedMass_le_totalMass ..))
  set T : Ω → ℝ := fun ω =>
    (poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω)).toReal ^ (1 - x / γ) with hT
  have hTmeas : AEMeasurable T P :=
    ((aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleTotalMass ..)).ennreal_toReal).pow_const _
  have hTofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (T ω) =
      poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) := by
    filter_upwards [hTpos,  ae_totalMass_lt_top_of_lt γ hX hγ hγ2 hM hW hxQ ] with ω h1 h2
    grind [ENNReal.ofReal_rpow_of_pos, ENNReal.toReal_pos, h2.ne, ENNReal.ofReal_toReal]
  have hTnn : 0 ≤ᵐ[P] T := Eventually.of_forall fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hobs : poleSubtractedObservable .. =
      ∫ ω,  T ω - localMassReal .. ^ (1 - x / γ)  ∂P := rfl
  rw [hobs, integral_sub (by
      refine ⟨hTmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hTnn).2 ?_⟩
      rw [lintegral_congr_ae hTofReal]
      have hrho := (equatorGFF_extendedSeiberg_rho_moment hX hγ hγ2 hM (extendedSeiberg3_pole hγ hγ2 hW hx₁ hx₂)).2
      simp only [show -sExp γ x (2 / γ + η) (2 / γ - η) = 1 - x / γ by
          unfold sExp Q
          grind, ENNReal.rpow_eq_pow] at hrho
      rw [lintegral_totalMass_rpow_eq_rho (η := η) (x := x) γ hX hγ hγ2 hM]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrho) hLint, sub_add_cancel,
    integral_eq_lintegral_of_nonneg_ae hTnn hTmeas.aestronglyMeasurable,
    lintegral_congr_ae hTofReal]

omit hW

/-- **The two-pole expansion from the two-insertion tail estimate.** -/
theorem structureConstant_two_pole_expansion_of_tail (hWindow : TwoPoleWindow γ η δ) (hTail : ∀ (K2 K3 : Set ℂ) (_ : IsCompact K2) (_ : IsCompact K3)
      (_ : ∀ z ∈ K2, 2 ≤ ‖z‖) (_ : ∀ z ∈ K3, 2 ≤ ‖z‖)
      (_ : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
      (A2 A3 : Set ℝ) (_ : IsCompact A2) (_ : IsCompact A3)
      (_ : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
      (_ : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
      (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
      (_ : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
      (_ : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α,  α ∈ A2 ∨ α ∈ A3  → IsReflectionData P γ α (B α) Z) ∧
          ∀ θ , 0 < θ → ∃ C , 0 ≤ C ∧
            ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
              ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x , 1 ≤ x →
                |(P {ω | ENNReal.ofReal x <
                    localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                  (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                      Real.rpow x (-reflectionExponent γ α2) +
                    oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                      Real.rpow x (-reflectionExponent γ α3))| ≤
                  C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ))) :
    ∃ B ,
      ∃ Z ,
        IsSourceLateralProjection P X γ M Z ∧
          IsReflectionData P γ (2 / γ + η)
            (B (2 / γ + η)) Z ∧
          IsReflectionData P γ (Q γ - η - γ / 2)
            (B (Q γ - η - γ / 2)) Z ∧
            ∃ V , IsOpen V ∧
              (∀ x , -2 * η - δ < x ∧ x < 1 / γ → (x : ℂ) ∈ V) ∧
              ∃ F r ,
                MeromorphicOn F V ∧ DifferentiableOn ℂ r V ∧
                (∀ x , 2 * η < x ∧ x < 1 / γ →
                  F x =
                    (unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x
                      (2 / γ + η) : ℂ)) ∧
                ∀ᶠ z in codiscrete ℂ, z ∈ V →
                  F z =
                     twoPoleFirstResidue P γ B Z η  / (z - 2 * η) +
                     twoPoleSecondResidue P γ B Z η  / (z + 2 * η) + r z := by
  have hη := window_eta_pos hWindow
  have hηγ := window_eta_le_two_div hγ hγ2 hWindow
  have hη4 := window_eta_lt_quarter hWindow
  have hδ := window_delta_pos hWindow
  have hηlt : η < 2 / γ - γ / 2 := lt_of_lt_of_le hWindow.2.1 (by simp)
  have hceil := hWindow.2.2.2.2.2
  have hQ : Q γ - η - γ / 2 = 2 / γ - η := by
    rw [Q]
    ring
  have hα₂ : γ / 2 < 2 / γ + η ∧ 2 / γ + η < Q γ := by
    grind
  have hα₃ : γ / 2 < Q γ - η - γ / 2 ∧ Q γ - η - γ / 2 < Q γ := by
    grind
  -- the tail estimate at the two poles
  obtain ⟨rad, sup, der, low, hF2, hF3⟩ :=
    exists_uniformPositiveC1Family_poleFactors hγ hη.le hηγ
  obtain ⟨B, Z, hSLP, hRD, htailθ⟩ := hTail {2} {-2} isCompact_singleton isCompact_singleton
    (by norm_num) (by norm_num)
    (by norm_num)
    {2 / γ + η} {Q γ - η - γ / 2} isCompact_singleton isCompact_singleton
    (by grind) (by grind)
    (fun _ => {poleFactorTwo γ η}) (fun _ => {poleFactorNegTwo γ η}) rad sup der low hF2 hF3
  have hRD₂ := hRD (2 / γ + η) (Or.inl rfl)
  have hRD₃ := hRD (Q γ - η - γ / 2) (Or.inr rfl)
  refine ⟨B, Z, hSLP, hRD₂, hRD₃, ?_⟩
  have hR₂ := (reflectionBarR_positive_finite hγ hγ2 hα₂ hRD₂).1
  have hR₃ := (reflectionBarR_positive_finite hγ hγ2 hα₃ hRD₃).1
  generalize hR₂def : reflectionBarR P γ (2 / γ + η) (B (2 / γ + η)) Z = R₂ at hR₂
  generalize hR₃def : reflectionBarR P γ (Q γ - η - γ / 2) (B (Q γ - η - γ / 2)) Z = R₃ at hR₃
  -- the cut below the double-tail ceiling
  rw [hQ] at hceil
  obtain ⟨θ, hθ, hθβ⟩ : ∃ θ : ℝ, 0 < θ ∧
      1 + (2 * η + δ) / γ < twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ :=
    ⟨(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - (1 + (2 * η + δ) / γ)) / 2,
      by linarith, by linarith⟩
  obtain ⟨C, -, hC⟩ := htailθ θ hθ
  have htail : ∀ x : ℝ, 1 ≤ x →
      |(P {ω | ENNReal.ofReal x <
          localSingularMass M (poleFactorTwo γ η) 2 γ (2 / γ + η) ω +
            localSingularMass M (poleFactorNegTwo γ η) (-2) γ (2 / γ - η) ω}).toReal -
        (oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ *
            Real.rpow x (-reflectionExponent γ (2 / γ + η)) +
          oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2)) R₃ *
            Real.rpow x (-reflectionExponent γ (2 / γ - η)))| ≤
        C * Real.rpow x (-(twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ)) := by
    intro x hx
    have h := hC 2 rfl (-2) rfl (2 / γ + η) rfl (Q γ - η - γ / 2) rfl (poleFactorTwo γ η) rfl
      (poleFactorNegTwo γ η) rfl x hx
    grind
  have hβ : reflectionExponent γ (2 / γ - η) <
      twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ := by
    rw [reflectionExponent_pole_neg (η := η) hγ]
    have : 2 * η / γ < (2 * η + δ) / γ := by
      rw [div_lt_div_iff_of_pos_right hγ]
      linarith
    linarith
  obtain ⟨rL, hrL, hmellin⟩ :=
    exists_localMass_mellin hX hγ hγ2 hM hWindow hR₂ hR₃ htail hβ
  -- the holomorphic pole-subtracted part
  obtain ⟨-, Xc, hXc, -⟩ := id hM
  obtain ⟨V₁, hV₁o, hV₁int, F₁, hF₁d, hF₁real, -⟩ :=
    poleSubtractedObservable_holomorphic hγ hγ2 hX hXc hM hWindow
  -- notation
  have hβ₁v : reflectionExponent γ (2 / γ + η) = 1 - 2 * η / γ := reflectionExponent_pole (η := η) hγ
  have hβ₂v : reflectionExponent γ (2 / γ - η) = 1 + 2 * η / γ := reflectionExponent_pole_neg (η := η) hγ
  have hc₁v := tailCoefficient_two (η := η) hγ R₂
  have hc₂v := tailCoefficient_negTwo (η := η) hγ R₃
  generalize hc₁def : oneInsertionTailCoefficient γ (2 / γ + η) 2 (poleFactorTwo γ η 2) R₂ = c₁
    at hmellin hc₁v
  generalize hc₂def : oneInsertionTailCoefficient γ (2 / γ - η) (-2) (poleFactorNegTwo γ η (-2))
    R₃ = c₂ at hmellin hc₂v
  rw [hβ₁v, hβ₂v] at hmellin
  set β₃ : ℝ := twoInsertionTailCeiling γ (2 / γ + η) (2 / γ - η) - θ with hβ₃def
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ,
      G = fun z : ℂ =>  2 / (γ : ℂ)  * (2 : ℂ) ^ (4 * (1 - z / (γ : ℂ))) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z : ℂ => G z * (1 - z / (γ : ℂ)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ → ℂ, T = fun z : ℂ =>
      twoTailRational c₁ c₂ (1 - 2 * η / γ) (1 + 2 * η / γ) (1 - z / (γ : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Rl, hRl⟩ : ∃ Rl : ℂ → ℂ, Rl = fun z : ℂ => rL (1 - z / (γ : ℂ)) := ⟨_, rfl⟩
  set V : Set ℂ := V₁ ∩ {z : ℂ | (1 - z / (γ : ℂ)).re < β₃} with hVdef
  -- regularity
  have hwd : Differentiable ℂ fun z : ℂ => 1 - z / (γ : ℂ) := by fun_prop
  have hGd : Differentiable ℂ G := by
    rw [hG]
    fun_prop
  have hhd : Differentiable ℂ h := by
    rw [hh]
    fun_prop
  have hVopen : IsOpen V :=
    hV₁o.inter (isOpen_lt (Complex.continuous_re.comp hwd.continuous) continuous_const)
  have hRld : DifferentiableOn ℂ Rl V := by
    rw [hRl]
    exact hrL.comp hwd.differentiableOn fun z hz => hz.2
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
      grind
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    simp only [hT, twoTailRational]
    push_cast
    grind
  -- the residues
  have hres₁ : ((γ * c₁ : ℝ) : ℂ) * h (2 * η) = (twoPoleFirstResidue P γ B Z η : ℂ) := by
    have hpw : (2 : ℂ) ^ (4 * (1 - 2 * (η : ℂ) / (γ : ℂ))) =
        (((2 : ℝ) ^ (4 * (1 - 2 * η / γ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [twoPoleFirstResidue, hR₂def, ← firstResidue_eq (η := η) hγ R₂, ← hc₁v]
    simp only [hh, hG]
    rw [hpw]
    push_cast
    ring
  have hres₂ : ((γ * c₂ : ℝ) : ℂ) * h (-(2 * η)) =
      (twoPoleSecondResidue P γ B Z η : ℂ) := by
    have hpw : (2 : ℂ) ^ (4 * (1 - -(2 * (η : ℂ)) / (γ : ℂ))) =
        (((2 : ℝ) ^ (4 * (1 + 2 * η / γ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      ring_nf
    rw [twoPoleSecondResidue, hR₃def, ← secondResidue_eq (η := η) hγ R₃, ← hc₂v]
    simp only [hh, hG]
    rw [hpw]
    push_cast
    ring
  refine ⟨V, hVopen, ?_, fun z => G z * (F₁ z + (T z + Rl z)),
    fun z => G z * (F₁ z + Rl z) + ((γ * c₁ : ℝ) : ℂ) * dslope h (2 * η) z +
      ((γ * c₂ : ℝ) : ℂ) * dslope h (-(2 * η)) z, ?_, ?_, ?_, ?_⟩
  · -- the interval lies in `V`
    intro x hx
    refine ⟨hV₁int x hx, ?_⟩
    show (1 - (x : ℂ) / (γ : ℂ)).re < β₃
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
      rw [hT]
      simp only [twoTailRational]
      apply MeromorphicAt.add <;> apply MeromorphicAt.div <;>
        exact (Differentiable.analyticAt (by fun_prop) z).meromorphicAt
    apply hGm.mul <;> fun_prop
  · -- the remainder is holomorphic
    exact ((hGd.differentiableOn.mul (hF₁V.add hRld)).add
      (by fun_prop)).add (by fun_prop)
  · -- the real identity
    rintro x ⟨hx₁, hx₂⟩
    have hxI : -2 * η - δ < x := by linarith
    have hLnn : ∀ ω, 0 ≤ localMassReal M γ η ω := fun ω => ENNReal.toReal_nonneg
    have hws :  1 - (x : ℂ) / (γ : ℂ)  = ((1 - x / γ : ℝ) : ℂ) := by push_cast; ring
    have hwre : ((1 - x / γ : ℝ) : ℂ).re < 1 - 2 * η / γ := by
      rw [Complex.ofReal_re]
      have : 2 * η / γ < x / γ := by
        rw [div_lt_div_iff_of_pos_right hγ]
        exact hx₁
      linarith
    obtain ⟨hLint_c, hLeq⟩ := hmellin _ hwre
    have hfun : (fun ω => ((localMassReal M γ η ω : ℝ) : ℂ) ^ ( (1 - x / γ : ℝ)  : ℂ)) =
        fun ω => ((localMassReal M γ η ω ^ (1 - x / γ) : ℝ) : ℂ) :=
      funext fun ω => (Complex.ofReal_cpow (hLnn ω) _).symm
    have hLint : Integrable (fun ω => localMassReal M γ η ω ^ (1 - x / γ)) P := by
      rw [hfun] at hLint_c
      exact hLint_c.re
    have hLreal : ∫ ω, ((localMassReal M γ η ω : ℝ) : ℂ) ^ ( (1 - x / γ : ℝ)  : ℂ) ∂P =
        ((∫ ω, localMassReal M γ η ω ^ (1 - x / γ) ∂P : ℝ) : ℂ) := by
      rw [hfun, integral_complex_ofReal]
    have hobs := observable_add_localMoment hX hγ hγ2 hM hWindow hx₁ hx₂ hLint
    have hF₁x := hF₁real x ⟨hxI, hx₂⟩
    have hTR : T x + Rl x = ((∫ ω, localMassReal M γ η ω ^ (1 - x / γ) ∂P : ℝ) : ℂ) := by
      simp only [hT, hRl]
      rw [hws, ← hLreal, hLeq]
    have hGx : G x = (( 2 / γ  * (2 : ℝ) ^ (4 * (1 - x / γ)) : ℝ) : ℂ) := by
      simp only [hG]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
      push_cast
      ring
    rw [unitVolumeStructureConstant_pole_order γ hX hγ hγ2 hM (extendedSeiberg3_pole hγ hγ2 hWindow hx₁ hx₂),
      unitVolumeStructureConstant_eq_frame (η := η) (x := x) γ hX hγ hγ2 hM]
    show G x * (F₁ x + (T x + Rl x)) = _
    rw [hGx, hF₁x, hTR, ← Complex.ofReal_add, ← Complex.ofReal_mul, hobs]
    congr 1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  · -- the pole decomposition off the poles
    have hfin : ({2 * (η : ℂ), -(2 * (η : ℂ))} : Set ℂ).Finite := Set.toFinite _
    filter_upwards [(compl_finite_mem_codiscreteWithin (s := Set.univ) hfin :
      _ ∈ codiscrete ℂ)] with z hz _
    have hz1 : z ≠ 2 * η := fun h => hz (by simp [h])
    have hz2 : z ≠ -(2 * η) := fun h => hz (by simp [h])
    have h1 : z - 2 * η ≠ 0 := sub_ne_zero.mpr hz1
    have h2 : z + 2 * η ≠ 0 := fun h => hz2 (eq_neg_of_add_eq_zero_left h)
    have hγ0  := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hhz : h z = G z * (1 - z / (γ : ℂ)) := by rw [hh]
    rw [← hres₁, ← hres₂, hTform z hz1 hz2, dslope_of_ne _ hz1, dslope_of_ne _ hz2, slope_def_field,
      slope_def_field, hhz]
    field_simp
    ring

end DOZZ.Proofs
