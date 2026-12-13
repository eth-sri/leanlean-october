module

public import NearlyMinimax.IncrementPilotFeatures

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Matrix MeasureTheory ProbabilityTheory Set

namespace NearlyMinimax

section
/-! Actual population normal equations, polynomial reproduction and telescoping. -/

open scoped Matrix.Norms.L2Operator

section
variable {d ℓ : ℕ} (j : ℕ) (x z u : Covariate d) (c : AnchoredIndex d ℓ → ℝ)
  (p g : Covariate d → ℝ) (hpmeas : Measurable p) {a b : ℝ}

def anchoredPopulationFit :
    AnchoredIndex d ℓ → ℝ := (anchoredDensityGram u p)⁻¹ *ᵥ anchoredVectorMoment u p g

def anchoredFitPolynomial :
    Covariate d → ℝ := fun w => ∑ γ, c γ * anchoredFeature u w γ

theorem anchoredFitPolynomial_continuous : Continuous (anchoredFitPolynomial u c) := by
  apply continuous_finsetSum
  intro γ _
  exact ((anchoredMonomial_continuous γ).comp (continuous_id.sub continuous_const)).const_mul _

include hpmeas

theorem anchoredPopulationFit_normal_equation
    (ha : 0 < a)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) :
    anchoredDensityGram (ℓ := ℓ) u p *ᵥ anchoredPopulationFit u p g =
      anchoredVectorMoment u p g := by
  have anchoredDensityGram_posDef : (anchoredDensityGram (ℓ := ℓ) u p).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (anchoredDensityGram_isHermitian u p)
    intro c hc
    simp only [star_trivial]
    refine (mul_pos ha ?_).trans_le
      (anchoredDensityGram_quadratic_bounds u hpmeas ha.le hp c).1
    simpa only [star_trivial] using (anchoredGram_posDef u).dotProduct_mulVec_pos hc
  rw [anchoredPopulationFit, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp
      anchoredDensityGram_posDef.isUnit), Matrix.one_mulVec]

theorem anchoredVectorMoment_polynomial
    (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b) (c : AnchoredIndex d ℓ → ℝ) :
    anchoredVectorMoment u p (anchoredFitPolynomial u c) = anchoredDensityGram u p *ᵥ c := by
  classical
  ext γ
  unfold anchoredVectorMoment anchoredFitPolynomial
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · change (∑ δ, ∫ w, p w * anchoredFeature u w γ * (c δ * anchoredFeature u w δ)
      ∂cubeVolume d) = ∑ δ, anchoredDensityGram u p γ δ * c δ
    apply Finset.sum_congr rfl
    intro δ _
    have he : (fun w => p w * anchoredFeature u w γ * (c δ * anchoredFeature u w δ)) =
        fun w => (p w * (anchoredFeature u w γ * anchoredFeature u w δ)) * c δ := by
      funext w; ring
    rw [he, integral_mul_const]
    rfl
  · intro δ _
    have he : (fun w => p w * anchoredFeature u w γ * (c δ * anchoredFeature u w δ)) =
        fun w => (p w * (anchoredFeature u w γ * anchoredFeature u w δ)) * c δ := by
      funext w; ring
    rw [he]
    exact (anchoredDensityGram_product_integrable u hpmeas hp γ δ).mul_const _

omit hpmeas

theorem dyadicAnchoredFeature_transport_dot :
    dyadicAnchoredFeature (j + 1) x z ⬝ᵥ (anchoredTransport d ℓ *ᵥ c) =
      dyadicAnchoredFeature j x z ⬝ᵥ c := by
  rw [Matrix.dotProduct_mulVec]
  have hT : (anchoredTransport d ℓ)ᵀ = anchoredTransport d ℓ := Matrix.diagonal_transpose _
  rw [← hT, Matrix.vecMul_transpose, dyadicAnchoredFeature_transport]

end

def anchoredIncrement {d ℓ : ℕ} (a : ℕ → AnchoredIndex d ℓ → ℝ) :
    ℕ → AnchoredIndex d ℓ → ℝ
  | 0 => a 0
  | j + 1 => a (j + 1) - anchoredTransport d ℓ *ᵥ a j

/-- Exact feature transport makes the actual increment field telescope. -/
theorem anchored_increment_telescope {d ℓ : ℕ} (a : ℕ → AnchoredIndex d ℓ → ℝ)
    (x z : Covariate d) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), dyadicAnchoredFeature j x z ⬝ᵥ anchoredIncrement a j) =
      dyadicAnchoredFeature J x z ⬝ᵥ a J := by
  induction J with
  | zero => simp [anchoredIncrement]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    change dyadicAnchoredFeature J x z ⬝ᵥ a J +
      dyadicAnchoredFeature (J + 1) x z ⬝ᵥ
        (a (J + 1) - anchoredTransport d ℓ *ᵥ a J) = _
    rw [dotProduct_sub, dyadicAnchoredFeature_transport_dot]
    ring
end

section
/-! Population projection error derived from the actual normal equations. -/

open scoped Matrix.Norms.L2Operator

section
variable {d ℓ : ℕ} {u : Covariate d} {p g h : Covariate d → ℝ} (hpmeas : Measurable p)
  {a b cB : ℝ} (ha : 0 < a) (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b)
  (hg : ContinuousOn g (unitCube d))
include hpmeas hp hg

theorem anchoredVectorMoment_integrable
    {γ : AnchoredIndex d ℓ} :
    Integrable (fun w => p w * anchoredFeature u w γ * g w) (cubeVolume d) := by
  have hc : ContinuousOn (fun w => anchoredFeature u w γ * g w) (unitCube d) :=
    (((anchoredMonomial_continuous γ).comp (continuous_id.sub continuous_const)).continuousOn).mul hg
  have hi := ContinuousOn.integrableOn_compact (μ := volume) (unitCube_isCompact d) hc
  convert hi.bdd_mul hpmeas.aestronglyMeasurable
      (hp.mono (fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2)) using 1
  · funext w; ring
  rfl

theorem anchoredVectorMoment_sub
    (hh : ContinuousOn h (unitCube d)) :
    anchoredVectorMoment (ℓ := ℓ) u p (g - h) =
      anchoredVectorMoment u p g - anchoredVectorMoment u p h := by
  ext γ
  change (∫ w, p w * anchoredFeature u w γ * (g w - h w) ∂cubeVolume d) = _
  simp only [mul_sub]
  exact integral_sub (anchoredVectorMoment_integrable hpmeas hp hg)
    (anchoredVectorMoment_integrable hpmeas hp hh)

omit hp hg
include ha

theorem anchoredDensityGram_solve_norm_bound
    (hcB : 0 < cB)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hB : ∀ c : AnchoredCoefficientSpace d ℓ,
      cB * ‖c‖ ^ 2 ≤ anchoredQuadratic u c)
    {e r : AnchoredIndex d ℓ → ℝ} (her : anchoredDensityGram u p *ᵥ e = r) :
    ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm e‖ ≤
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm r‖ / (a * cB) := by
  let E := (EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm e
  let R := (EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm r
  have hq := (anchoredDensityGram_quadratic_bounds u hpmeas ha.le hp e).1
  have hb := hB E
  have hinner : e ⬝ᵥ r ≤ ‖E‖ * ‖R‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, E, R,
      EuclideanSpace.equiv]
      using real_inner_le_norm E R
  have hcoer : a * cB * ‖E‖ ^ 2 ≤ e ⬝ᵥ r := by
    refine Eq.trans_le ?_ <| le_trans (mul_le_mul_of_nonneg_left hb ha.le) ?_
    · ring
    · bound
  change ‖E‖ ≤ ‖R‖ / (a * cB)
  by_cases he : ‖E‖ = 0
  · rw [he]; positivity
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
    apply (le_div_iff₀ (mul_pos ha hcB)).2
    nlinarith

end

variable {d ℓ : ℕ} [Nonempty (AnchoredIndex d ℓ)] {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
include ha hb in
/-- A uniform coefficient-error constant derived from density bounds and the
known Gram. The approximation premise is solely a genuine polynomial residual. -/
theorem anchoredPopulationFit_coefficient_error :
    ∃ D : ℝ, 0 < D ∧ ∀ u ∈ unitCube d, ∀ p g : Covariate d → ℝ,
      Measurable p → (∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) →
      ContinuousOn g (unitCube d) → ∀ c : AnchoredIndex d ℓ → ℝ,
      ∀ R : ℝ, 0 ≤ R → (∀ w ∈ unitCube d, |g w - anchoredFitPolynomial u c w| ≤ R) →
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredPopulationFit u p g - c)‖ ≤ D * R := by
  obtain ⟨cB, CB, hcB, hCB, hGram⟩ := anchoredGram_uniform_bounds (d := d) (ℓ := ℓ)
  let D := max 1 (Real.sqrt (Fintype.card (AnchoredIndex d ℓ) : ℝ) * b / (a * cB))
  refine ⟨D, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro u hu p g hpmeas hp hg c R hR hres
  have heq :
      anchoredDensityGram u p *ᵥ (anchoredPopulationFit u p g - c) =
        anchoredVectorMoment u p (g - anchoredFitPolynomial u c) := by
    rw [Matrix.mulVec_sub, anchoredPopulationFit_normal_equation u p g hpmeas ha hp,
      anchoredVectorMoment_sub hpmeas
        (hp.mono (fun w hw => ⟨ha.le.trans hw.1, hw.2⟩)) hg
        (anchoredFitPolynomial_continuous u c).continuousOn,
      anchoredVectorMoment_polynomial u p hpmeas
        (hp.mono (fun w hw => ⟨ha.le.trans hw.1, hw.2⟩))]
  have hr := anchoredVectorMoment_norm_bound (ℓ := ℓ) u hu p hb hR (hp.mono (fun w hw => ⟨ha.le.trans hw.1, hw.2⟩)) hres
  apply
    (anchoredDensityGram_solve_norm_bound hpmeas ha hcB hp
      (fun v => (hGram u hu v).1) heq).trans
  refine le_trans (div_le_div_of_nonneg_right hr (mul_pos ha hcB).le) <| Eq.trans_le ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  ring

theorem anchoredFitPolynomial_abs_le_distance {ℓ : ℕ} {u w : Covariate d}
    (hu : u ∈ unitCube d) (hw : w ∈ unitCube d) (c : AnchoredIndex d ℓ → ℝ) :
    |anchoredFitPolynomial u c w| ≤ (Fintype.card (AnchoredIndex d ℓ) : ℝ) *
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm c‖ * euclideanNorm (w - u) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _γ : AnchoredIndex d ℓ,
        ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm c‖ * euclideanNorm (w - u) := by
      apply Finset.sum_le_sum
      intro γ _
      rw [abs_mul]
      apply mul_le_mul _ (by
          apply anchoredMonomial_abs_le_euclideanNorm
          intro i
          change |w i - u i| ≤ 1
          rw [abs_le]
          constructor <;> linarith [(hu i).1, (hu i).2, (hw i).1, (hw i).2])
        (abs_nonneg _) (norm_nonneg _)
      simpa [Real.norm_eq_abs, EuclideanSpace.equiv] using
        PiLp.norm_apply_le ((EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm c) γ
    _ = _ := by simp; ring

theorem anchoredFitPolynomial_sub {ℓ : ℕ} (u w : Covariate d)
    (c e : AnchoredIndex d ℓ → ℝ) :
    anchoredFitPolynomial u (c - e) w = anchoredFitPolynomial u c w - anchoredFitPolynomial u e w := by
  simp only [anchoredFitPolynomial, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

include ha hb

end

section
/-! Genuine original-law local polynomial fits and their Taylor approximation. -/

open MvPolynomial
open scoped Matrix.Norms.L2Operator

section
variable {d ℓ : ℕ} (θ : RegressionParameter d) (j : ℕ) (x : Covariate d)

def dyadicRegressionDifference : Covariate d → ℝ :=
  fun w => θ.regression (dyadicCellAffine j x w) - θ.regression x

/-- The actual local fit, formed from original-law response and density means. -/
def dyadicPopulationFit : AnchoredIndex d ℓ → ℝ :=
  (dyadicPopulationGram θ j x)⁻¹ *ᵥ
    (dyadicResponseMoment θ j x - θ.regression x • dyadicConstantMoment θ j x)

end

variable {d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) (j : ℕ) (x w : Covariate d) (hx : x ∈ unitCube d)
  (hw : w ∈ unitCube d)

theorem dyadicCellAffine_continuous :
    Continuous (dyadicCellAffine j x) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_const.mul (continuous_apply i))

include hw in
theorem dyadicCellAffine_mem_cube : dyadicCellAffine j x w ∈ unitCube d := by
  apply gridClosedBox_subset_cube (k := (2 : ℕ) ^ j) (by positivity)
  change w ∈ gridAffine _ ⁻¹' gridClosedBox _
  rwa [gridAffine_preimage_box (by positivity)]

theorem dyadicCellAffine_anchor :
    dyadicCellAffine j x (dyadicNormalizedAnchor j x) = x := by
  funext i
  simp only [dyadicCellAffine, gridAffine, dyadicNormalizedAnchor, gridNormalizedAnchor,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp

theorem dyadicCellAffine_difference :
    dyadicCellAffine j x w - x = ((2 : ℝ) ^ j)⁻¹ • (w - dyadicNormalizedAnchor j x) := by
  funext i
  simp only [dyadicCellAffine, gridAffine, dyadicNormalizedAnchor, gridNormalizedAnchor,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

include hx hw

omit hx hw
include hθ

theorem admissible_regression_continuousOn_cube :
    ContinuousOn θ.regression (unitCube d) := by
  obtain ⟨F, hF, hreg, hNorm⟩ := hθ.2.2.2.2.1
  exact (hreg.continuousOn.mono C.cube_subset).congr (fun x hx => (hF x hx).symm)

theorem dyadicRegressionDifference_continuousOn :
    ContinuousOn (dyadicRegressionDifference θ j x) (unitCube d) := ((admissible_regression_continuousOn_cube hθ).comp
    (dyadicCellAffine_continuous j x).continuousOn (dyadicCellAffine_mem_cube j x)).sub continuousOn_const

theorem dyadicPopulationFit_eq_normalized :
    dyadicPopulationFit (ℓ := ℓ) θ j x = anchoredPopulationFit (dyadicNormalizedAnchor j x)
      (dyadicNormalizedDensity θ j x) (dyadicRegressionDifference θ j x) := by
  unfold dyadicPopulationFit anchoredPopulationFit
  rw [dyadicPopulationGram_eq_normalized hθ,
    dyadicResponseMoment_eq_normalized hθ, dyadicConstantMoment_eq_normalized hθ]
  congr 1
  rw [show dyadicRegressionDifference θ j x =
    (θ.regression ∘ dyadicCellAffine j x) - (fun _ => θ.regression x) by rfl,
    anchoredVectorMoment_sub (dyadicNormalizedDensity_measurable hθ)
        ((dyadicNormalizedDensity_bounds hθ x).mono
        (fun w hw => ⟨C.densityLower_pos.le.trans hw.1, hw.2⟩))
        ((admissible_regression_continuousOn_cube hθ).comp
          (dyadicCellAffine_continuous j x).continuousOn (dyadicCellAffine_mem_cube j x)) continuousOn_const]
  congr 1
  ext γ
  change θ.regression x * (∫ w, dyadicNormalizedDensity θ j x w *
    anchoredFeature (dyadicNormalizedAnchor j x) w γ * 1 ∂cubeVolume d) =
      ∫ w, dyadicNormalizedDensity θ j x w *
        anchoredFeature (dyadicNormalizedAnchor j x) w γ * θ.regression x ∂cubeVolume d
  rw [integral_mul_const]
  simp only [mul_one]
  rw [integral_mul_const]
  ring
end

section
/-! A common actual Taylor polynomial across all dyadic levels. -/

open MvPolynomial
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
  {ℓ : ℕ} (c : AnchoredIndex d ℓ → ℝ) (j : ℕ) (x w : Covariate d)

def dyadicTaylorCoefficients :
    AnchoredIndex d ℓ → ℝ := (anchoredTransport d ℓ) ^ j *ᵥ c

theorem dyadicTaylorCoefficients_succ :
    dyadicTaylorCoefficients c (j + 1) = anchoredTransport d ℓ *ᵥ dyadicTaylorCoefficients c j := by
  rw [dyadicTaylorCoefficients, pow_succ', ← Matrix.mulVec_mulVec]
  rfl

theorem dyadicTaylorCoefficients_evaluation (z : Covariate d) :
    dyadicAnchoredFeature j x z ⬝ᵥ dyadicTaylorCoefficients c j = anchoredFitPolynomial x c z := by
  induction j with
  | zero =>
    simp only [dyadicTaylorCoefficients, pow_zero, Matrix.one_mulVec, dyadicAnchoredFeature,
      one_mul, anchoredFeature, anchoredFitPolynomial, dotProduct]
    apply Finset.sum_congr rfl
    intro γ _
    rw [show (fun i => z i - x i) = z - x by rfl]
    ring
  | succ j ih =>
    rw [dyadicTaylorCoefficients_succ, dyadicAnchoredFeature_transport_dot, ih]

theorem dyadicTaylorCoefficients_normalized_evaluation :
    anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w =
      anchoredFitPolynomial x c (dyadicCellAffine j x w) := by
  have he := dyadicTaylorCoefficients_evaluation c j x (dyadicCellAffine j x w)
  have hφ : dyadicAnchoredFeature (ℓ := ℓ) j x (dyadicCellAffine j x w) =
      anchoredFeature (dyadicNormalizedAnchor j x) w := by
    funext γ
    exact dyadicAnchoredFeature_affine w γ
  rw [hφ] at he
  refine Eq.trans ?_ he
  unfold anchoredFitPolynomial dotProduct
  grind

theorem euclideanNorm_smul (a : ℝ) (v : Covariate d) :
    euclideanNorm (a • v) = |a| * euclideanNorm v := by
  unfold euclideanNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem dyadicCellAffine_euclidean_distance :
    euclideanNorm (dyadicCellAffine j x w - x) =
      ((2 : ℝ) ^ j)⁻¹ * euclideanNorm (w - dyadicNormalizedAnchor j x) := by
  rw [dyadicCellAffine_difference, euclideanNorm_smul, abs_of_nonneg (by positivity)]

include hθ

/-- One actual Taylor polynomial generates a coherent coefficient family at
every level and a genuine residual bound, uniformly in the original model. -/
theorem admissible_dyadic_taylor_family
    (hx : x ∈ unitCube d) :
    ∃ c : AnchoredIndex d C.order → ℝ, ∀ j : ℕ, ∀ w ∈ unitCube d,
      |dyadicRegressionDifference θ j x w -
        anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w| ≤
          taylorErrorFactor C * C.holderBound * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness ∧
      |dyadicRegressionDifference θ j x w -
        anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w| ≤
          ((d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial) *
            (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness *
              euclideanNorm (w - dyadicNormalizedAnchor j x) ^ C.smoothness := by
  obtain ⟨P, hP, herr⟩ := admissible_regression_taylor C hθ x hx
  have hxP : eval x P = θ.regression x := by
    have h := herr x hx
    simp [euclideanNorm, Real.zero_rpow C.smoothness_pos.ne'] at h
    linarith
  have hzero : eval x (P - MvPolynomial.C (θ.regression x)) = 0 := by
    simp [*]
  obtain ⟨c, hc⟩ := polynomial_centered_representation x
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le hP (by simp))) hzero
  refine ⟨c, ?_⟩
  intro j w hw
  have heq : dyadicRegressionDifference θ j x w -
      anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w =
        θ.regression (dyadicCellAffine j x w) - eval (dyadicCellAffine j x w) P := by
    rw [dyadicTaylorCoefficients_normalized_evaluation,
      show anchoredFitPolynomial x c (dyadicCellAffine j x w) =
        eval (dyadicCellAffine j x w) (P - MvPolynomial.C (θ.regression x)) from (hc _).symm,
      map_sub, eval_C]
    unfold dyadicRegressionDifference
    ring
  rw [heq]
  have hy := dyadicCellAffine_mem_cube j x w hw
  constructor
  · have dyadicCellAffine_radius (i : Fin d) : |dyadicCellAffine j x w i - x i| ≤ ((2 : ℝ) ^ j)⁻¹ := by
      have hu : dyadicNormalizedAnchor j x ∈ unitCube d :=
        gridNormalizedAnchor_mem_cube hx
      have hi : |w i - dyadicNormalizedAnchor j x i| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hw i).1, (hu i).2], by linarith [(hw i).2, (hu i).1]⟩
      have he := congrFun (dyadicCellAffine_difference j x w) i
      change dyadicCellAffine j x w i - x i = ((2 : ℝ) ^ j)⁻¹ *
        (w i - dyadicNormalizedAnchor j x i) at he
      simp [*]
    have hpow := Real.rpow_le_rpow (by unfold euclideanNorm; positivity)
      (euclideanNorm_le_coordinate_radius (by positivity) dyadicCellAffine_radius) C.smoothness_pos.le
    apply (herr _ hy).trans
    apply (mul_le_mul_of_nonneg_left hpow
      (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _)
        (mul_nonneg (by norm_num) C.holderBound_pos.le)) (Nat.cast_nonneg _))).trans_eq
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
    unfold taylorErrorFactor
    ring
  · convert herr _ hy using 1
    rw [dyadicCellAffine_euclidean_distance, Real.mul_rpow (by positivity)
      (by unfold euclideanNorm; positivity)]
    ring
end

section
/-! The original population increment and spatial approximation bounds in U2. -/

open scoped Matrix.Norms.L2Operator

variable {d ℓ : ℕ} (θ : RegressionParameter d) (x : Covariate d)
  (c : AnchoredIndex d ℓ → ℝ)

theorem anchoredTransport_euclidean_norm :
    ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredTransport d ℓ *ᵥ c)‖ ≤
      (1 / 2) * ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm c‖ := by
  have h := Matrix.l2_opNorm_mulVec (anchoredTransport d ℓ)
    ((EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm c)
  have h' : ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredTransport d ℓ *ᵥ c)‖ ≤
      ‖anchoredTransport d ℓ‖ * ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm c‖ := by
    bound
  apply h'.trans
  exact mul_le_mul_of_nonneg_right (by
      classical
      rw [anchoredTransport, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
      intro γ
      exact anchoredTransport_entry_bound γ) (norm_nonneg _)

def dyadicPopulationIncrement :
    ℕ → AnchoredIndex d ℓ → ℝ := anchoredIncrement (fun j => dyadicPopulationFit θ j x)

end

section
/-! U2's approximation bound in the original physical cell coordinates. -/

open scoped Matrix.Norms.L2Operator

variable {d ℓ : ℕ} (C : ModelConstants d) (θ : RegressionParameter d)
  (hθ : Admissible C θ) {j : ℕ} {x y : Covariate d} (hcell : y ∈ dyadicPilotCell j x)
include hcell

theorem dyadicCellAffine_same_cell :
    dyadicCellAffine j x (dyadicNormalizedAnchor j y) = y := by
  have hc : regularGridCell (by positivity) y =
      regularGridCell (k := (2 : ℕ) ^ j) (by positivity) x := hcell
  simpa only [dyadicCellAffine, hc] using dyadicCellAffine_anchor j y

theorem dyadicPopulationFit_physical_evaluation
    (c : AnchoredIndex d ℓ → ℝ) :
    anchoredFitPolynomial (dyadicNormalizedAnchor j x) c (dyadicNormalizedAnchor j y) =
      dyadicAnchoredFeature j x y ⬝ᵥ c := by
  unfold anchoredFitPolynomial dotProduct
  apply Finset.sum_congr rfl
  intro γ _
  have h := @dyadicAnchoredFeature_affine _ _ j x (dyadicNormalizedAnchor j y) γ
  change dyadicAnchoredFeature j x (dyadicCellAffine j x (dyadicNormalizedAnchor j y)) γ = _ at h
  rw [dyadicCellAffine_same_cell hcell] at h
  change dyadicAnchoredFeature j x y γ =
    anchoredFeature (dyadicNormalizedAnchor j x) (dyadicNormalizedAnchor j y) γ at h
  rw [h]
  ring

omit hcell

theorem positive_rpow_times_distance (h s r : ℝ) (hh : 0 < h) :
    h ^ s * r = (h * r) * h ^ (s - 1) := by
  have he : s = (s - 1) + 1 := by ring
  conv_lhs => rw [he, Real.rpow_add hh, Real.rpow_one]
  ring

include hθ

end

section
/-! Joint Borel measurability of the actual anchored charts and pilot fields. -/

open scoped Matrix.Norms.L2Operator

variable {d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) (j : ℕ) (a : LocalPilotIndex d ℓ)

theorem dyadicNormalizedAnchor_measurable :
    Measurable (dyadicNormalizedAnchor (d := d) j) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.mul ((measurable_pi_apply i).sub
    ((measurable_of_countable (fun c : Fin d → Fin ((2 : ℕ) ^ j) => regularGridCorner ((2 : ℕ) ^ j) c i)).comp
      (regular_grid_cell_measurable (by positivity))))

theorem dyadicAnchoredFeature_joint_measurable (γ : AnchoredIndex d ℓ) :
    Measurable (fun z : Covariate d × Covariate d => dyadicAnchoredFeature j z.1 z.2 γ) := by
  apply Continuous.measurable
  apply (anchoredMonomial_continuous γ).comp
  fun_prop

theorem dyadic_cell_pair_measurable :
    MeasurableSet {z : Covariate d × Covariate d | z.2 ∈ dyadicPilotCell j z.1} := measurableSet_eq_fun ((regular_grid_cell_measurable (by positivity)).comp measurable_snd)
    ((regular_grid_cell_measurable (by positivity)).comp measurable_fst)

theorem matrix_nonsing_inverse_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ => A⁻¹) := by
  apply Measurable.of_eval_matrix
  intro i k
  have hd : Measurable (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det.measurable
  convert hd.inv.mul continuous_id.matrix_adjugate.measurable.eval_matrix using 1
  funext A
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

theorem dyadicKnownGram_inverse_measurable :
    Measurable (fun x : Covariate d => (dyadicKnownGram (ℓ := ℓ) j x)⁻¹) :=
  matrix_nonsing_inverse_measurable.comp (by
      rw [funext (@dyadicKnownGram_eq_normalized _ _ j)]
      exact anchoredGram_continuous.measurable.comp (dyadicNormalizedAnchor_measurable j))

theorem dyadicPilotScalar_joint_measurable :
    Measurable (fun v : Covariate d × Observation d => dyadicPilotScalar j v.1 a v.2) := by
  have hpair : Measurable (fun v : Covariate d × Observation d => (v.1, v.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hφ (γ : AnchoredIndex d ℓ) := (dyadicAnchoredFeature_joint_measurable j γ).comp hpair
  cases a with
  | inl a => exact (hφ a.1).mul (hφ a.2)
  | inr a =>
    cases a with
    | inl γ => exact (measurable_snd.comp measurable_snd).mul (hφ γ)
    | inr γ => exact hφ γ

theorem preconditionedPilotFeature_joint_measurable :
    Measurable (fun v : Covariate d × Observation d => preconditionedPilotFeature j v.1 a v.2) := by
  unfold preconditionedPilotFeature
  apply Finset.measurable_sum
  intro β _
  exact (((dyadicKnownGram_inverse_measurable j).eval_matrix (i := localPilotRow a) (j := β)).comp
    measurable_fst).mul (by
        let a := localPilotReplaceRow a β
        let S := {v : Covariate d × Observation d | v.2.1 ∈ dyadicPilotCell j v.1}
        have h : Measurable (fun v : Covariate d × Observation d => dyadicPilotScale d j *
            S.indicator (fun v => dyadicPilotScalar j v.1 a v.2) v) :=
          measurable_const.mul ((dyadicPilotScalar_joint_measurable j a).indicator
            ((dyadic_cell_pair_measurable j).preimage
              (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
        measurability)

theorem dyadicIncrementFeature_joint_measurable
    {a : incrementVariables (anchoredDimension d ℓ)} :
    Measurable (fun v : Covariate d × Observation d => dyadicIncrementFeature j v.1 a v.2) := by
  cases a with
  | inl a =>
    cases a with
    | inl a => exact preconditionedPilotFeature_joint_measurable j _
    | inr a =>
      change Measurable (fun v : Covariate d × Observation d => if j = 0 then
        (if a.2.1 = a.2.2 then (1 : ℝ) else 0) else
        preconditionedPilotFeature (j - 1) v.1
          (Sum.inl (anchoredFinIndex a.2.1, anchoredFinIndex a.2.2)) v.2)
      split_ifs <;> first | fun_prop | exact preconditionedPilotFeature_joint_measurable _ _
  | inr a =>
    rcases a with ⟨parent, response, i⟩
    change Measurable (fun v : Covariate d × Observation d => if parent && (j == 0) then (0 : ℝ) else
      preconditionedPilotFeature (if parent then j - 1 else j) v.1
        (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
          else Sum.inr (Sum.inl (anchoredFinIndex i))) v.2)
    split_ifs <;> first | fun_prop | exact preconditionedPilotFeature_joint_measurable _ _

theorem dyadicIncrementRawVector_joint_measurable :
    Measurable (fun v : Covariate d × Observation d => dyadicIncrementRawVector (ℓ := ℓ) j v.1 v.2) :=
  measurable_pi_iff.mpr (fun _ => dyadicIncrementFeature_joint_measurable j)

include hθ

theorem dyadicIncrementRawMean_measurable :
    Measurable (dyadicIncrementRawMean (ℓ := ℓ) θ j) := by
  let := observationLaw_isProbability C θ hθ
  apply measurable_pi_iff.mpr
  intro a
  exact (((dyadicIncrementRawVector_joint_measurable (ℓ := ℓ) j).eval (a := a)).stronglyMeasurable.integral_prod_right'
    (ν := observationLaw θ)).measurable
end

/-! The three original U2 conclusions for the actual population coefficients,
with feature nonemptiness derived from the paper's s>1 regime. -/

theorem anchoredIndex_nonempty_of_one_lt_smoothness {d : ℕ} {C : ModelConstants d}
    (hs : 1 < C.smoothness) : Nonempty (AnchoredIndex d C.order) := by
  have horder : 0 < C.order := by
    by_contra h
    have hz : C.order = 0 := by omega
    have hle := C.smoothness_le_order_add_one
    simp only [hz, Nat.cast_zero, zero_add] at hle
    linarith
  classical
  let γ : PolynomialBox d C.order := fun i => if i = ⟨0, C.dimension_pos⟩ then ⟨1, by omega⟩ else 0
  have hs : (∑ i, (γ i).val) = 1 := by
    simp only [γ, apply_ite]
    simp
  exact ⟨⟨γ, by grind⟩⟩

section
/-! Actual original-law factorial pilots at a dyadic anchor.  Their population
point and derivative constants are derived from the original admissibility
conditions, rather than supplied as stochastic budget assumptions. -/

open MvPolynomial
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

section
variable {d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) {j : ℕ} (hj : j ≠ 0) {x : Covariate d} (hx : x ∈ unitCube d)
include hθ hx

theorem dyadicFinPilotMoments_eq_anchored :
    dyadicFinPilotMoments (ℓ := ℓ) θ j x = anchoredFinMomentFamilies
      (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
      (θ.regression ∘ dyadicCellAffine j x) := by
  funext t i
  cases t
  · exact preconditionedPilotPopulation_response hθ hx
  · exact preconditionedPilotPopulation_constant hθ hx

include hj

theorem dyadicIncrementRawMean_eq_normalized :
    dyadicIncrementRawMean (ℓ := ℓ) θ j x = fun a =>
      incrementValuation
        (anchoredFinNormalizedGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x))
        (anchoredFinNormalizedGram (dyadicNormalizedAnchor (j - 1) x) (dyadicNormalizedDensity θ (j - 1) x))
        (anchoredFinMomentFamilies (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
          (θ.regression ∘ dyadicCellAffine j x))
        (anchoredFinMomentFamilies (dyadicNormalizedAnchor (j - 1) x) (dyadicNormalizedDensity θ (j - 1) x)
          (θ.regression ∘ dyadicCellAffine (j - 1) x))
        ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) := by
  rw [dyadicIncrementRawMean_eq_population hθ j x hx]
  simp only [dyadicIncrementPopulation, if_neg hj,
    dyadicFinPilotGram_eq_normalized hθ,
    dyadicFinPilotMoments_eq_anchored hθ hx,
    dyadicFinPilotMoments_eq_anchored hθ hx]

omit hθ hj hx

end

section
variable {d ℓ : ℕ} {r : ℕ} (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ)
  (row : Fin r → ℝ)

def rowIncrementPolynomial :
    MvPolynomial (Fin (Fintype.card (incrementVariables r))) ℝ :=
  ∑ i, C (row i) * incrementFinPolynomial a b T y m i

theorem rowIncrementPolynomial_eval
    {z : Fin (Fintype.card (incrementVariables r)) → ℝ} :
    eval z (rowIncrementPolynomial a b T y m row) = incrementFinScalar a b T y m row z := by
  simp [rowIncrementPolynomial, incrementFinScalar, incrementFinVector, dotProduct]

theorem rowIncrementPolynomial_degree [NeZero r] {a b : ℝ}
    {T : Matrix (Fin r) (Fin r) ℝ} {y : ℝ} {m : ℕ} {row : Fin r → ℝ} :
    (rowIncrementPolynomial a b T y m row).totalDegree ≤ m + r + 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  simpa only [totalDegree_C, zero_add, incrementFinPolynomial] using
    (totalDegree_rename_le _ _).trans (incrementEntryPolynomial_degree)

theorem anchoredFinNormalizedGram_one (u : Covariate d) :
    anchoredFinNormalizedGram (ℓ := ℓ) u (fun _ => 1) = 1 := by
  have hG : anchoredDensityGram (ℓ := ℓ) u (fun _ => 1) = anchoredGram u := by
    ext γ δ
    simp [anchoredDensityGram, anchoredGram]
  unfold anchoredFinNormalizedGram
  rw [hG, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_posDef u).isUnit)]
  simp

end

variable {d : ℕ} (C : ModelConstants d) [Nonempty (AnchoredIndex d C.order)]

/-- The deterministic virtual parent is a genuine unit-density normalized
Gram with zero vector families; its derivative constants are uniform too. -/
theorem admissible_dyadic_increment_root_derivative_bound :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧
      ∀ θ : RegressionParameter d, Admissible C θ → ∀ x ∈ unitCube d,
      ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ,
        ‖iteratedFDeriv ℝ k
          (incrementFinScalar C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ 0 x)‖ ≤
          (∑ i, |row i|) * D * (k.factorial : ℝ) * A ^ k := by
  obtain ⟨W, hW, hmom⟩ := anchoredFinMomentFamilies_uniform_bound
    (d := d) (ℓ := C.order) (zero_le_one.trans C.one_lt_densityUpper.le) C.holderBound_pos.le
  obtain ⟨D, A, hD, hA, hder⟩ := anchored_population_inverse_derivatives
    (d := d) (ℓ := C.order)
    C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper) hW.le C.holderBound_pos.le
  refine ⟨D, A, hD, hA, ?_⟩
  intro θ hθ x hx y hy m k row
  have hu : dyadicNormalizedAnchor 0 x ∈ unitCube d :=
    gridNormalizedAnchor_mem_cube hx
  have hp := dyadicNormalizedDensity_bounds hθ (j := 0) x
  have hU := hmom _ hu _ _
    (hp.mono (fun w hw => ⟨C.densityLower_pos.le.trans hw.1, hw.2⟩))
      (fun w hw => admissible_regression_value_bound hθ (dyadicCellAffine_mem_cube 0 x w hw))
  have hV (t : Bool) : ‖(0 : Bool → Fin (anchoredDimension d C.order) → ℝ) t‖ ≤ W := by
    simpa using hW.le
  have hrow : 0 ≤ ∑ i, |row i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro directions
  have dyadicIncrementRawMean_root_eq_normalized :
      dyadicIncrementRawMean (ℓ := C.order) θ 0 x = fun a =>
        incrementValuation
          (anchoredFinNormalizedGram (dyadicNormalizedAnchor 0 x) (dyadicNormalizedDensity θ 0 x))
          (anchoredFinNormalizedGram (dyadicNormalizedAnchor 0 x) (fun _ => 1))
          (anchoredFinMomentFamilies (dyadicNormalizedAnchor 0 x) (dyadicNormalizedDensity θ 0 x)
            (θ.regression ∘ dyadicCellAffine 0 x)) 0
          ((Fintype.equivFin (incrementVariables (anchoredDimension d C.order))).symm a) := by
    rw [dyadicIncrementRawMean_eq_population hθ 0 x hx]
    simp only [dyadicIncrementPopulation, ite_true, anchoredFinNormalizedGram_one,
      dyadicFinPilotGram_eq_normalized hθ, dyadicFinPilotMoments_eq_anchored hθ hx]
  rw [incrementFinScalar_iteratedFDeriv, dyadicIncrementRawMean_root_eq_normalized]
  have hd := hder _ _ hu hu _ (fun _ => 1)
    (dyadicNormalizedDensity_measurable hθ) measurable_const hp
    (Filter.Eventually.of_forall (fun _ => ⟨C.densityLower_lt_one.le, C.one_lt_densityUpper.le⟩))
    _ 0 hU hV y hy m k directions
  apply le_trans ((rowFunctional row).le_opNorm _)
  apply LE.le.trans_eq (mul_le_mul (rowFunctional_norm_le row) hd (norm_nonneg _) hrow)
  ring

theorem admissible_dyadic_increment_all_derivative_bound :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧
      ∀ θ : RegressionParameter d, Admissible C θ → ∀ j : ℕ,
      ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ,
        ‖iteratedFDeriv ℝ k
          (incrementFinScalar C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ j x)‖ ≤
          (∑ i, |row i|) * D * (k.factorial : ℝ) * A ^ k := by
  obtain ⟨D₀, A₀, hD₀, hA₀, hroot⟩ := admissible_dyadic_increment_root_derivative_bound C
  obtain ⟨D₁, A₁, hD₁, hA₁, hnext⟩ :
      ∃ D A : ℝ, 0 < D ∧ 0 < A ∧
        ∀ θ : RegressionParameter d, Admissible C θ → ∀ j : ℕ, j ≠ 0 →
        ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ C.holderBound → ∀ m k : ℕ,
        ∀ row : Fin (anchoredDimension d C.order) → ℝ,
          ‖iteratedFDeriv ℝ k
            (incrementFinScalar C.densityLower C.densityUpper
              (anchoredFinTransport d C.order) y m row)
            (dyadicIncrementRawMean θ j x)‖ ≤
            (∑ i, |row i|) * D * (k.factorial : ℝ) * A ^ k := by
    obtain ⟨D, A, hD, hA, hder⟩ := anchored_actual_population_row_derivative_operator_bound
      (d := d) (ℓ := C.order)
      C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)
      C.holderBound_pos.le C.holderBound_pos.le
    refine ⟨D, A, hD, hA, ?_⟩
    intro θ hθ j hj x hx y hy m k row
    rw [dyadicIncrementRawMean_eq_normalized hθ hj hx]
    exact hder _ _ (gridNormalizedAnchor_mem_cube hx)
      (gridNormalizedAnchor_mem_cube hx) _ _ _ _
      (dyadicNormalizedDensity_measurable hθ)
      (dyadicNormalizedDensity_measurable hθ)
      (dyadicNormalizedDensity_bounds hθ x)
      (dyadicNormalizedDensity_bounds hθ x)
      (fun w hw => admissible_regression_value_bound hθ (dyadicCellAffine_mem_cube j x w hw))
      (fun w hw => admissible_regression_value_bound hθ (dyadicCellAffine_mem_cube (j - 1) x w hw))
      y hy m k row
  refine ⟨max D₀ D₁, max A₀ A₁, hD₀.trans_le (le_max_left _ _), hA₀.trans_le (le_max_left _ _), ?_⟩
  intro θ hθ j x hx y hy m k row
  by_cases hj : j = 0
  · subst j
    apply (hroot θ hθ x hx y hy m k row).trans
    gcongr <;> exact le_max_left _ _
  · apply (hnext θ hθ j hj x hx y hy m k row).trans
    gcongr <;> exact le_max_right _ _

def dyadicPolynomialPilot (C : ModelConstants d) (n j : ℕ) (x : Covariate d)
    (y : ℝ) (m : ℕ) (row : Fin (anchoredDimension d C.order) → ℝ)
    (z : Fin n → Observation d) : ℝ :=
  RoughRegime.Upper.polynomialLift
    (rowIncrementPolynomial C.densityLower C.densityUpper
      (anchoredFinTransport d C.order) y m row)
    (fun i z => dyadicIncrementRawVector j x (z i)) z

/-- The concrete coefficient lift is L² and exactly unbiased at its genuine
population polynomial, even though the observed responses are unbounded. -/
theorem dyadicPolynomialPilot_moment_facts
    {θ : RegressionParameter d} (hθ : Admissible C θ)
    (n j : ℕ) {x : Covariate d} (hx : x ∈ unitCube d) (y : ℝ) {m : ℕ}
    (row : Fin (anchoredDimension d C.order) → ℝ)
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n) :
    MemLp (dyadicPolynomialPilot C n j x y m row) 2 (sampleLaw θ n) ∧
    (∫ z, dyadicPolynomialPilot C n j x y m row z ∂sampleLaw θ n) =
      incrementFinScalar C.densityLower C.densityUpper
        (anchoredFinTransport d C.order) y m row (dyadicIncrementRawMean θ j x) := by
  let := sampleLaw_isProbability C θ hθ n
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts hθ j x hx
  refine ⟨LiftL2.polynomialLift_memLp_two_l2 (dyadicIncrementRawMean θ j x)
    (rowIncrementPolynomial_degree) hdegree hind hmeas hL2, ?_⟩
  rw [← rowIncrementPolynomial_eval]
  exact LiftL2.polynomialLift_expectation_l2
    (rowIncrementPolynomial_degree) hdegree hind hmeas hid hL2 hmean
end

section
/-! The true population increment in finite coordinates and its actual
inverse-polynomial approximation error. -/

open MvPolynomial
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {r : ℕ} [NeZero r] {d ℓ : ℕ} {C : ModelConstants d} {θ : RegressionParameter d}
  (hθ : Admissible C θ) {j : ℕ} {x : Covariate d} (hx : x ∈ unitCube d) (a : ℝ)
  (A : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ) (v : AnchoredIndex d ℓ → ℝ)

def anchoredFinVector :
    Fin (anchoredDimension d ℓ) → ℝ := fun i => v (anchoredFinIndex i)

theorem anchoredFinVector_norm :
    ‖(EuclideanSpace.equiv (Fin (anchoredDimension d ℓ)) ℝ).symm (anchoredFinVector v)‖ =
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm v‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (AnchoredIndex d ℓ))
  have he : e ((EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm v) =
      (EuclideanSpace.equiv (Fin (anchoredDimension d ℓ)) ℝ).symm (anchoredFinVector v) := rfl
  rw [← he]
  exact e.norm_map _

theorem anchoredFinReindex_mulVec :
    anchoredFinReindex d ℓ A *ᵥ anchoredFinVector v = anchoredFinVector (A *ᵥ v) := by
  ext i
  simp only [anchoredFinReindex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    anchoredFinVector, anchoredFinIndex, Matrix.mulVec, dotProduct]
  exact (Fintype.equivFin (AnchoredIndex d ℓ)).symm.sum_comp
    (fun γ : AnchoredIndex d ℓ => A (anchoredFinIndex i) γ * v γ)

theorem anchoredFinReindex_inv :
    (anchoredFinReindex d ℓ A)⁻¹ = anchoredFinReindex d ℓ A⁻¹ :=
  Matrix.inv_reindex _ _ A

theorem anchoredFinVector_sub (w : AnchoredIndex d ℓ → ℝ) :
    anchoredFinVector (v - w) = anchoredFinVector v - anchoredFinVector w := rfl

theorem anchoredFinVector_smul :
    anchoredFinVector (a • v) = a • anchoredFinVector v := rfl

include hθ hx

theorem dyadicFinPilotMoments_eq_actual
    {t : Bool} :
    dyadicFinPilotMoments (ℓ := ℓ) θ j x t = anchoredFinVector
      ((dyadicKnownGram j x)⁻¹ *ᵥ (if t then dyadicConstantMoment θ j x else dyadicResponseMoment θ j x)) := by
  ext i
  cases t
  all_goals simp only [dyadicFinPilotMoments, Bool.false_eq_true, ↓reduceIte,
    anchoredFinVector]
  all_goals rw [preconditionedPilotPopulation_eq_sum hθ hx]
  all_goals simp only [localPilotRow, localPilotReplaceRow, Matrix.mulVec, dotProduct,
    dyadicPilotPopulation_response hθ hx, dyadicPilotPopulation_constant hθ]

theorem dyadicFinPilot_fit :
    (dyadicFinPilotGram (ℓ := ℓ) θ j x)⁻¹ *ᵥ
      (dyadicFinPilotMoments θ j x false - θ.regression x • dyadicFinPilotMoments θ j x true) =
        anchoredFinVector (dyadicPopulationFit θ j x) := by
  rw [dyadicFinPilotMoments_eq_actual hθ hx,
    dyadicFinPilotMoments_eq_actual hθ hx]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← anchoredFinVector_smul, ← anchoredFinVector_sub,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  have dyadicPopulationFit_preconditioner_cancels :
      (dyadicPreconditionedGram (ℓ := ℓ) θ j x)⁻¹ *ᵥ
        ((dyadicKnownGram j x)⁻¹ *ᵥ (dyadicResponseMoment θ j x - θ.regression x • dyadicConstantMoment θ j x)) =
          dyadicPopulationFit θ j x := by
    letI := (dyadicKnownGram_posDef (ℓ := ℓ) j x).isUnit.invertible
    unfold dyadicPreconditionedGram dyadicPopulationFit
    rw [Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible, Matrix.mulVec_mulVec,
      Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (dyadicKnownGram_posDef (ℓ := ℓ) j x).isUnit), Matrix.mul_one]
  rw [dyadicFinPilotGram, anchoredFinReindex_inv, anchoredFinReindex_mulVec,
    dyadicPopulationFit_preconditioner_cancels]

omit hθ hx

theorem incrementFinVector_eval_population (b : ℝ)
    (A B T : Matrix (Fin r) (Fin r) ℝ) (U V : Bool → Fin r → ℝ)
    (y : ℝ) (m : ℕ) :
    incrementFinVector r a b T y m
      (fun i => incrementValuation A B U V ((Fintype.equivFin (incrementVariables r)).symm i)) =
        fun i => eval (incrementValuation A B U V) (incrementEntryPolynomial a b T y m i) := by
  ext i
  simp only [incrementFinVector, incrementFinPolynomial, eval_rename, Function.comp_def,
    Equiv.symm_apply_apply]

/-- Density bounds yield the actual Hermitian charts used in the inverse
approximation. Only the explicitly displayed small increment enters this
generic deterministic helper. -/
theorem anchoredNormalized_increment_error [Nonempty (AnchoredIndex d ℓ)]
    {u v : Covariate d} {p q : Covariate d → ℝ} (hpmeas : Measurable p) (hqmeas : Measurable q)
    {a b χ ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hq : ∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b)
    (hχ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ *
      ‖((anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹).val‖ ≤ χ)
    {U V : Bool → Fin (anchoredDimension d ℓ) → ℝ}
    {y : ℝ} {T : Matrix (Fin (anchoredDimension d ℓ)) (Fin (anchoredDimension d ℓ)) ℝ}
    (hδ : ‖(EuclideanSpace.equiv (Fin (anchoredDimension d ℓ)) ℝ).symm
      ((anchoredFinNormalizedGram u p)⁻¹ *ᵥ (U false - y • U true) -
        T *ᵥ ((anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - y • V true)))‖ ≤ ε)
    (m : ℕ) :
    ‖(EuclideanSpace.equiv (Fin (anchoredDimension d ℓ)) ℝ).symm
      ((fun i => eval (incrementValuation (anchoredFinNormalizedGram u p)
        (anchoredFinNormalizedGram v q) U V)
          (@incrementEntryPolynomial (anchoredDimension d ℓ) a b T y m i)) -
        ((anchoredFinNormalizedGram u p)⁻¹ *ᵥ (U false - y • U true) -
          T *ᵥ ((anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - y • V true))))‖ ≤
      (χ ^ 2 * b ^ (anchoredDimension d ℓ + 1) * parentInverseErrorConstant a b (anchoredDimension d ℓ)) * ε *
        ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d ℓ * Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  let Q := anchoredFinSimilarityUnit (ℓ := ℓ) u
  let R := anchoredFinSimilarityUnit (ℓ := ℓ) v
  let G := anchoredFinNormalizedGram (ℓ := ℓ) u p
  let H := anchoredFinNormalizedGram (ℓ := ℓ) v q
  have hG : matrixSimilarity Q (matrixSimilarity Q⁻¹ G) = G := by
    simp [matrixSimilarity, Matrix.mul_assoc]
  have hH : matrixSimilarity R (matrixSimilarity R⁻¹ H) = H := by
    simp [matrixSimilarity, Matrix.mul_assoc]
  simpa only [hG, hH] using incrementEntryPolynomial_error a b ha hab
      (matrixSimilarity Q⁻¹ G) (matrixSimilarity R⁻¹ H) T
      (anchoredFin_similarity_isHermitian p) (anchoredFin_similarity_isHermitian q)
      (anchoredFin_similarity_spectrum p hpmeas ha.le hp)
      (anchoredFin_similarity_spectrum q hqmeas ha.le hq)
      Q R χ hχ U V y ε (by grind) m
end

end NearlyMinimax
