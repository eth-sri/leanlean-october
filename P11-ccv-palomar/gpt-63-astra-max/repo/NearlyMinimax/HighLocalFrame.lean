module

public import NearlyMinimax.CardinalSeparatedComposition

@[expose] public section

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual finite feature expansions and joint measurability of frame fields. -/

open Function MvPolynomial
open scoped ContDiff

attribute [local instance] Classical.propDecidable

section
variable {d D : ℕ}

def highFrameMonomial (γ : HighFrameIndex d D) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.monomial (polynomialBoxExponent γ.val) 1

theorem highFrameProfile_evaluation {c : HighFrameIndex d D → ℝ} {x : Covariate d} :
    highFrameProfile (highFramePolynomial c) x =
      ∑ γ, c γ * highFrameProfile (highFrameMonomial γ) x := by
  unfold highFrameProfile
  have highFramePolynomial_scaled_eval :
      MvPolynomial.eval x (frameScaledPolynomial (highFramePolynomial c)) =
        ∑ γ, c γ * highFrameFeature x γ := by
    classical
    rw [frameScaledPolynomial_eval]
    simp only [highFramePolynomial, map_sum, MvPolynomial.eval_monomial,
      highFrameFeature]
    simp
  rw [highFramePolynomial_scaled_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  have hm : MvPolynomial.eval x (frameScaledPolynomial (highFrameMonomial γ)) =
      highFrameFeature x γ := by
    rw [frameScaledPolynomial_eval]
    unfold highFrameMonomial highFrameFeature
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hm]
  ring

end

theorem highPeriodizedFrame_evaluation (d k D : ℕ) (j : HighWindowLabels d k)
    (c : HighFrameIndex d D → ℝ) (x : Covariate d) :
    highPeriodizedChart j (highFrameProfile (highFramePolynomial c)) x =
      ∑ γ, c γ * highPeriodizedChart j (highFrameProfile (highFrameMonomial γ)) x := by
  have hfinite (γ : HighFrameIndex d D) : HasFiniteSupport (fun z : Fin d → ℤ =>
      c γ * (if (∀ r, (z r : ZMod k) = j r) then
        highFrameProfile (highFrameMonomial γ) (fun r => (k : ℝ) * x r - z r) else 0)) := by
    apply HasFiniteSupport.mul_right (fun _ => c γ)
    exact (highPeriodizedChart_locallyFinite j
      (highFrameProfile_zero_of_window_zero)).point_finite x
  unfold highPeriodizedChart
  refine Eq.trans ?_ <| Eq.trans (sum_finsum_comm Finset.univ _ (fun γ _ => hfinite γ)).symm ?_
  · apply finsum_congr
    intro z
    by_cases hz : ∀ r, (z r : ZMod k) = j r
    · simp only [ite_eq_left hz]
      exact highFrameProfile_evaluation
    simp [*]
  · simp_rw [← mul_finsum]

variable {Ω : Type*} [MeasurableSpace Ω] (d k D : ℕ) [NeZero k] (η : ℝ)

theorem highFrameField_finite_evaluation
    (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) (x : Covariate d) :
    highFrameField d k η (fun j => highFramePolynomial (c j)) x =
      η * ∑ j, ∑ γ, c j γ * highPeriodizedChart j (highFrameProfile (highFrameMonomial γ)) x := by
  unfold highFrameField
  simp_rw [highPeriodizedFrame_evaluation]

end

section
/-! Actual finite density-marked response updates and their local scores.
All likelihood and score bounds are proved from legal density/response
factors and the finite atomic rules. -/

open Polynomial

section Packet
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

/-- Density marks are kept separate from the response covariance marks. -/
def highDensityResponseAction (q : ℕ) (C : ℝ) (weights : E → ℝ)
    (A : E → ι → ι → ℝ) (c : ι → ℝ) (b : E → ℝ)
    (Φ : (ι → ℝ) → ℝ) : ℝ :=
  ∑ e, weights e * b e * responseMatrixAction q C (A e) c Φ

omit [DecidableEq ι] in
theorem high_response_product_normalized {n : ℕ} {a V η : ℝ} (ha : a ≠ 0)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) :
    ∑ y : Fin n → Fin 3, highResponseProduct a V η g w φ c y = 1 := by
  unfold highResponseProduct
  rw [← Fintype.prod_sum]
  simp [ternary_normalized ha]

/-- The explicit finite covariance-mark variation entering the response
packet; it is determined by the actual matrices and density weights. -/
def highResponsePacketCost (C : ℝ) (weights : E → ℝ) (A : E → ι → ι → ℝ) : ℝ :=
  ∑ e, |weights e| * (2 * C ^ 2 * ∑ k, ∑ l, |A e k l|)

def highLocalDerivativeConstant (q : ℕ) (a ρ : ℝ) : ℝ :=
  (∑ j : Fin (2 * q + 2), |responseWeight j|) *
    (4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2))

theorem finite_density_product_abs_bound {n : ℕ} {p : Fin n → ℝ} {pPlus : ℝ}
    (_hpPlus : 0 ≤ pPlus) (hp : ∀ i, |p i| ≤ pPlus) :
    |∏ i, p i| ≤ pPlus ^ n := by
  rw [Finset.abs_prod]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => abs_nonneg (p i))
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hp i)

omit [DecidableEq ι] in
theorem high_response_variance_term_abs_bound {n : ℕ} {a V η : ℝ} (ha : 0 < a)
    {g w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c : ι → ℝ}
    (hp : ∀ i u, 0 ≤ ternaryMass a (coefficientRegression η g w φ c i) V u)
    {y : Fin n → Fin 3} {i : Fin n} :
    |highResponseVarianceTerm a V η g w φ c y i| ≤ 1 / a ^ 2 := by
  unfold highResponseVarianceTerm
  rw [abs_mul]
  refine (mul_le_mul (ternary_variance_derivative_abs_bound ha) ?_
    (abs_nonneg _) (by positivity : 0 ≤ 1 / a ^ 2)).trans_eq (mul_one _)
  rw [Finset.abs_prod]
  apply (Finset.prod_le_prod₀ (fun l _ => abs_nonneg _)
    (fun l _ => show |ternaryMass a (coefficientRegression η g w φ c l) V (y l)| ≤ 1 from by
      rw [abs_of_nonneg (hp l (y l))]
      exact ternary_mass_le_one ha.ne' (hp l))).trans_eq
  exact Finset.prod_const_one

theorem high_density_response_product_abs_bound {n : ℕ} (q : ℕ) (hn : 1 ≤ n)
    {C a V η ρ pPlus : ℝ} (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η)
    (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ / 2) (hpPlus : 0 ≤ pPlus)
    (weights : E → ℝ) (A : E → ι → ι → ℝ) {pReset : E → Fin n → ℝ}
    {g w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c : ι → ℝ}
    (hc : ∑ k, |c k| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ / 2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ k, |v k|) ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u)
    (hReset : ∀ e i, |pReset e i| ≤ pPlus) (y : Fin n → Fin 3) :
    |highDensityResponseAction q C weights A c (fun e => ∏ i, pReset e i)
      (fun c => highResponseProduct a V η g w φ c y)| ≤
      pPlus ^ n * highResponsePacketCost C weights A *
        (highLocalDerivativeConstant q a ρ * (n : ℝ) ^ 2 * η ^ 2) := by
  unfold highDensityResponseAction
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  trans ∑ e, (|weights e| * pPlus ^ n) *
      ((2 * C ^ 2 * ∑ k, ∑ l, |A e k l|) *
        (highLocalDerivativeConstant q a ρ * (n : ℝ) ^ 2 * η ^ 2))
  · apply Finset.sum_le_sum
    intro e _
    rw [abs_mul, abs_mul]
    apply mul_le_mul
      (mul_le_mul_of_nonneg_left
        (finite_density_product_abs_bound hpPlus (hReset e)) (abs_nonneg _))
      _ (abs_nonneg _) (by positivity)
    exact (high_response_matrix_all_count_bound q hn hC ha hη hρ hηρ y hc hg hw hφ hp).trans_eq (by
        unfold highLocalDerivativeConstant
        ring)
  unfold highResponsePacketCost
  rw [Finset.mul_sum, Finset.sum_mul]
  grind

end Packet
end

section
/-! Locality and disjoint-patch orthogonality of the actual high-regime
density-response score. Density resets need not be independent: conditioning
on the design leaves independent response coordinates, and the outside
response likelihood cancels from each true signed-packet ratio. -/

attribute [local instance] Classical.propDecidable

section FinitePacket
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

variable {n : ℕ} {a V η : ℝ} {g w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c v : ι → ℝ}
  (S : Finset (Fin n)) (hw : ∀ i, i ∉ S → w i = 0) {y : Fin n → Fin 3}

theorem high_response_variance_ratio
    {i : Fin n}
    (hp : ∀ k, 0 < ternaryMass a (coefficientRegression η g w φ c k) V (y k)) :
    highResponseVarianceTerm a V η g w φ c y i / highResponseProduct a V η g w φ c y =
      ternaryVarianceDerivative a (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i) := by
  unfold highResponseVarianceTerm highResponseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i,
      ternaryMass a (coefficientRegression η g w φ c k) V (y k)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun k _ => hp k))
  field_simp

end FinitePacket

/-- Product-law orthogonality from local response dependence and actual
conditional centering. This helper is used below only with properties proved
from the explicit signed density-response packet. -/
theorem local_response_scores_orthogonal {n : ℕ}
    {μ : Fin n → Measure (Fin 3)} [∀ i, IsProbabilityMeasure (μ i)]
    {r s : (Fin n → Fin 3) → ℝ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hr : ∀ y y', (∀ i ∈ S, y i = y' i) → r y = r y')
    (hs : ∀ y y', (∀ i ∈ T, y i = y' i) → s y = s y')
    (hc : (∫ y, r y ∂Measure.pi μ) = 0) :
    (∫ y, r y * s y ∂Measure.pi μ) = 0 := by
  let R (y : S → Fin 3) := r (extendPatchResponses n S y)
  let Q (y : T → Fin 3) := s (extendPatchResponses n T y)
  have hR (y : Fin n → Fin 3) : r y = R (fun i : S => y i) := by
    apply hr
    intro i hi
    simp [extendPatchResponses, hi]
  have hQ (y : Fin n → Fin 3) : s y = Q (fun i : T => y i) := by
    apply hs
    intro i hi
    simp [extendPatchResponses, hi]
  simp_rw [hR, hQ]
  apply finite_product_local_scores_orthogonal μ S T hST R Q
  grind

variable {d k n : ℕ} (j : HighWindowLabels d k) (x : Fin n → Covariate d)

/-- The actual observation indices in a torus patch. -/
def highPatchSampleIndices : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ∈ highTorusPatch d k j)

end

section
/-! Genuine Borel local coordinates and exact local regression decomposition
for the original periodic polynomial frame. Coordinates are bounded globally;
on an active window they are the actual affine torus chart coordinates. -/

open Function MvPolynomial

attribute [local instance] Classical.propDecidable

section
variable {k : ℕ} (j : ZMod k)

/-- The nearest representative of the residue j in the scaled coordinate. -/
def highChartLift (x : ℝ) : ℤ :=
  (j.val : ℤ) + (k : ℤ) * Int.floor (x - (j.val : ℝ) / k + 1 / 2)

end

section
variable {k : ℕ} [NeZero k] (hk : 4 ≤ k) {j : ZMod k} {x : ℝ}

theorem highChartLift_residue :
    (highChartLift j x : ZMod k) = j := by
  simp [highChartLift]

include hk

/-- Every point inside the source patch selects the unique nearby lift. -/
theorem highChartLift_eq_of_close
    {z : ℤ} (hz : (z : ZMod k) = j)
    (hclose : |(k : ℝ) * x - z| < 1) : highChartLift j x = z := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_iff k z j).mp hz
  have htR : (z : ℝ) = (j.val : ℝ) + (k : ℝ) * t := by exact_mod_cast ht
  have harg : (k : ℝ) * (x - (j.val : ℝ) / k + 1/2) =
      (k : ℝ) * x - j.val + k/2 := by field_simp
  have hbounds := abs_lt.mp hclose
  have hf : Int.floor (x - (j.val : ℝ) / k + 1/2) = t := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hkR).mp
      nlinarith
    · apply (mul_lt_mul_iff_right₀ hkR).mp
      nlinarith
  simp only [highChartLift, hf]
  omega

theorem highPeriodicWindow_eq_chart_lift :
    highPeriodicWindow j x = highWindowProfile ((k : ℝ) * x - highChartLift j x) := by
  unfold highPeriodicWindow
  rw [finsum_eq_single _ (highChartLift j x)]
  · simp only [ite_eq_left (highChartLift_residue)]
  · intro z hz
    by_cases hj : (z : ZMod k) = j
    · simp only [ite_eq_left hj]
      by_contra hp
      refine hz (highChartLift_eq_of_close hk hj ?_).symm
      have hc : |(k : ℝ) * x - z| < 3/4 := by
        by_contra h
        exact hp (highWindowProfile_eq_zero (not_lt.mp h))
      linarith
    simp [*]

end

section
variable {d k : ℕ} (j : ZMod k) (x : ℝ)

def highRawChartCoordinate : ℝ :=
  (k : ℝ) * x - highChartLift j x

def highLocalCoordinate : ℝ :=
  if |highRawChartCoordinate j x| ≤ 1 then highRawChartCoordinate j x else 0

def highLocalCoordinates (j : HighWindowLabels d k) (x : Covariate d) : Covariate d :=
  fun r => highLocalCoordinate (j r) (x r)

theorem highRawChartCoordinate_measurable :
    Measurable (highRawChartCoordinate j) := (measurable_const.mul measurable_id).sub
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (by
        unfold highChartLift
        fun_prop))

theorem highLocalCoordinate_measurable :
    Measurable (highLocalCoordinate j) := by
  unfold highLocalCoordinate
  apply Measurable.ite
  · exact measurableSet_le (highRawChartCoordinate_measurable j).abs measurable_const
  · exact highRawChartCoordinate_measurable j
  fun_prop

end

section
variable {d k : ℕ} (j : HighWindowLabels d k) (x : Covariate d)

theorem highLocalCoordinates_measurable :
    Measurable (highLocalCoordinates j) := by
  apply measurable_pi_iff.mpr
  intro r
  exact (highLocalCoordinate_measurable (j r)).comp (measurable_pi_apply r)

theorem highLocalCoordinates_abs_le_one
    (r : Fin d) : |highLocalCoordinates j x r| ≤ 1 :=
  show |highLocalCoordinate (j r) (x r)| ≤ 1 by
    unfold highLocalCoordinate
    bound

def highRawChartCoordinates : Covariate d :=
  fun r => highRawChartCoordinate (j r) (x r)

end

section
variable {d k : ℕ} [NeZero k] (hk : 4 ≤ k) {j : HighWindowLabels d k}
  {G : Covariate d → ℝ} (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) {x : Covariate d}
  (hw : highPeriodicTensor j x ≠ 0)
include hk

theorem highPeriodicTensor_eq_chart_lift :
    highPeriodicTensor j x = highWindowTensor d (highRawChartCoordinates j x) := by
  unfold highPeriodicTensor highWindowTensor highRawChartCoordinates highRawChartCoordinate
  simp_rw [highPeriodicWindow_eq_chart_lift hk]

include hG0

theorem highPeriodizedChart_eq_chart_lift :
    highPeriodizedChart j G x = G (highRawChartCoordinates j x) := by
  unfold highPeriodizedChart
  rw [finsum_eq_single _ (fun r => highChartLift (j r) (x r))]
  · simp only [highChartLift_residue, implies_true, ite_true]
    rfl
  · intro z hz
    by_cases hres : ∀ r, (z r : ZMod k) = j r
    · simp only [ite_eq_left hres]
      by_contra hG
      apply hz
      funext r
      have hpr : highWindowProfile ((k : ℝ) * x r - z r) ≠ 0 := fun hp =>
        (fun hp => hG (hG0 _ hp)) (Finset.prod_eq_zero (Finset.mem_univ r) hp)
      refine (highChartLift_eq_of_close hk (hres r) ?_).symm
      have hpclose : |(k : ℝ) * x r - z r| < 3/4 := by
        by_contra hp
        exact hpr (highWindowProfile_eq_zero (not_lt.mp hp))
      linarith
    simp [*]

omit hG0
include hw

theorem highLocalCoordinates_eq_raw_of_active :
    highLocalCoordinates j x = highRawChartCoordinates j x := by
  funext r
  apply if_pos
  have h : |highRawChartCoordinates j x r| < 3/4 := by
    rw [highPeriodicTensor_eq_chart_lift hk] at hw
    have hp : highWindowProfile (highRawChartCoordinates j x r) ≠ 0 := fun hp =>
      hw (Finset.prod_eq_zero (Finset.mem_univ r) hp)
    by_contra h
    exact hp (highWindowProfile_eq_zero (not_lt.mp h))
  change |highRawChartCoordinate (j r) (x r)| < 3/4 at h
  linarith

end

section
variable {d D : ℕ} {k : ℕ} (j : HighWindowLabels d k) (x : Covariate d)
  (γ : HighFrameIndex d D)

def highLocalFrameFeature : ℝ :=
  highFrameFeature (highLocalCoordinates j x) γ

theorem highLocalFrameFeature_measurable :
    Measurable (fun x => highLocalFrameFeature j x γ) := by
  unfold highLocalFrameFeature highFrameFeature
  apply Finset.measurable_fun_prod
  intro r _
  exact (((measurable_pi_apply r).comp (highLocalCoordinates_measurable j)).div_const 8).pow_const _

end

section
variable {d D : ℕ} {k : ℕ} [NeZero k] (hk : 4 ≤ k) {j : HighWindowLabels d k}
  {x : Covariate d} {γ : HighFrameIndex d D}

theorem highFrameMonomial_scaled_eval (u : Covariate d) :
    MvPolynomial.eval u (frameScaledPolynomial (highFrameMonomial γ)) = highFrameFeature u γ := by
  rw [frameScaledPolynomial_eval]
  unfold highFrameMonomial highFrameFeature
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

include hk

/-- The true periodized monomial chart equals its actual window times the
bounded Borel local monomial feature, including window zeros. -/
theorem highPeriodizedFrameMonomial_local_feature :
    highPeriodizedChart j (highFrameProfile (highFrameMonomial γ)) x =
      highPeriodicTensor j x * highLocalFrameFeature j x γ := by
  rw [highPeriodizedChart_eq_chart_lift hk
    (highFrameProfile_zero_of_window_zero)]
  unfold highFrameProfile
  rw [highFrameMonomial_scaled_eval, ← highPeriodicTensor_eq_chart_lift hk]
  by_cases hw : highPeriodicTensor j x = 0
  · simp [*]
  · rw [highLocalFrameFeature, highLocalCoordinates_eq_raw_of_active hk hw]

end

section
variable {d k D n : ℕ} [NeZero k] (hk : 4 ≤ k) (η : ℝ)
  (c : HighWindowLabels d k → HighFrameIndex d D → ℝ) (j : HighWindowLabels d k)
  (x : Covariate d)

/-- The actual regression field with one window coefficient block removed. -/
def highLocalFieldWithout : ℝ :=
  η * ∑ l ∈ (Finset.univ : Finset (HighWindowLabels d k)).erase j,
    highPeriodizedChart l (highFrameProfile (highFramePolynomial (c l))) x

include hk

theorem highFrameField_local_decomposition :
    highFrameField d k η (fun l => highFramePolynomial (c l)) x =
      highLocalFieldWithout η c j x + η * highPeriodicTensor j x *
        ∑ γ, highLocalFrameFeature j x γ * c j γ := by
  have hs := Finset.sum_erase_add (Finset.univ : Finset (HighWindowLabels d k))
    (fun l => highPeriodizedChart l (highFrameProfile (highFramePolynomial (c l))) x)
    (Finset.mem_univ j)
  let c' := c j
  have highPeriodizedFrame_local_feature :
      highPeriodizedChart j (highFrameProfile (highFramePolynomial c')) x =
        highPeriodicTensor j x * ∑ γ, highLocalFrameFeature j x γ * c' γ := by
    rw [highPeriodizedFrame_evaluation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [highPeriodizedFrameMonomial_local_feature hk]
    ring
  rw [highPeriodizedFrame_local_feature] at hs
  unfold highFrameField highLocalFieldWithout
  grind

/-- The source's local coefficient regression representation is a theorem
about the actual periodic field, not an additional model premise. -/
theorem highFrameField_coefficientRegression
    (x : Fin n → Covariate d) :
    coefficientRegression η (fun i => highLocalFieldWithout η c j (x i))
      (fun i => highPeriodicTensor j (x i))
      (fun i => highLocalFrameFeature j (x i)) (c j) =
      fun i => highFrameField d k η (fun l => highFramePolynomial (c l)) (x i) := by
  funext i
  exact (highFrameField_local_decomposition hk η c j (x i)).symm

omit hk

theorem highLocalFieldWithout_continuous :
    Continuous (highLocalFieldWithout η c j) := by
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro l _
  exact (highPeriodizedChart_contDiff l
    (highFrameProfile_contDiff)
    (highFrameProfile_zero_of_window_zero)).continuous

end

variable {d D : ℕ} (k : ℕ) (j : HighWindowLabels d k) (x : Covariate d) {C : ℝ}
  (hC : 1 ≤ C) (c : HighFrameIndex d D → ℝ)

/-- The coefficient ball gives the actual uniformly bounded local profile. -/
theorem highLocalFrameFeature_linear_abs_bound :
    |∑ γ, highLocalFrameFeature j x γ * c γ| ≤ ∑ γ, |c γ| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro γ _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (by
      unfold highLocalFrameFeature highFrameFeature
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀
      · simp
      · intro r _
        rw [abs_pow]
        apply pow_le_one₀ (abs_nonneg _)
        rw [abs_div]
        norm_num
        linarith [highLocalCoordinates_abs_le_one j x r])
    (abs_nonneg (c γ))).trans_eq (one_mul _)

include hC

theorem highLocalFrameFeature_ball_abs_le_one
    (hc : ∑ γ, |c γ| ≤ C⁻¹) :
    |∑ γ, highLocalFrameFeature j x γ * c γ| ≤ 1 := by
  apply (highLocalFrameFeature_linear_abs_bound k j x c).trans
  exact hc.trans ((inv_le_one₀ (by linarith : 0 < C)).mpr hC)
end

/-! Actual coordinatewise chart bounds for the finite polynomial frame. -/

section
variable {d n F : ℕ} {C η ρ : ℝ} (hC : 1 ≤ C) {x : Covariate d} (hx : ∀ i, |x i| ≤ 2)
  {v : HighFrameIndex d F → ℝ}
include hx

theorem highFrameProfile_abs_le_coefficients :
    |∑ γ, highFrameFeature x γ * v γ| ≤ ∑ γ, |v γ| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro γ _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans_eq (one_mul _)
  unfold highFrameFeature
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀
  · simp
  · intro i _
    rw [abs_pow]
    have hb : |x i / 8| ≤ 1 := by
      rw [abs_div]
      rw [show |(8 : ℝ)| = 8 by norm_num]
      apply (div_le_one (by norm_num : (0 : ℝ) < 8)).mpr
      exact (hx i).trans (by norm_num)
    bound

include hC

theorem highFrameProfile_abs_le_one
    (hv : ∑ γ, |v γ| ≤ C⁻¹) :
    |∑ γ, highFrameFeature x γ * v γ| ≤ 1 :=
  (highFrameProfile_abs_le_coefficients hx).trans (hv.trans (inv_le_one_of_one_le₀ hC))

omit hx

end

section
/-! Genuine pushforward control for torus patches and their affine local charts.
The bound includes a harmless factor 2^d for wrapping patches. -/

open Function

attribute [local instance] Classical.propDecidable

section
variable {d : ℕ} (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ)

def highAffineChart (x : Covariate d) : Covariate d :=
  fun r => (k : ℝ) * x r - z r

include hk in
theorem highAffineChart_map_volume :
    Measure.map (highAffineChart k z) volume =
      ENNReal.ofReal ((k : ℝ)^d)⁻¹ • (volume : Measure (Covariate d)) := by
  let f : Covariate d →ₗ[ℝ] Covariate d := (k : ℝ) • LinearMap.id
  have hdet : LinearMap.det f = (k : ℝ)^d := by
    simp [f, LinearMap.det_smul, LinearMap.det_id]
  have heq : highAffineChart k z = (fun x : Covariate d => (fun r => -(z r : ℝ)) + x) ∘ f := by
    funext x r
    simp [highAffineChart, f]
    ring
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := f)
      (by rw [hdet]; positivity), hdet,
    Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  simp

end

def highPatchWrapLift {d k : ℕ} (j : HighWindowLabels d k) (b : Fin d → Bool) : Fin d → ℤ :=
  fun r => if b r then (j r).val+(k : ℤ) else (j r).val

variable {d k : ℕ} [NeZero k] (hk : 4 ≤ k) {j : HighWindowLabels d k} {x : Covariate d}
  (hx : x ∈ highTorusPatch d k j)
include hk hx

theorem highLocalCoordinates_eq_affine_on_patch
    {z : Fin d → ℤ} (hz : ∀ r, (z r : ZMod k)=j r)
    (hc : ∀ r, |(k : ℝ)*x r-z r| < 1) :
    highLocalCoordinates j x = highAffineChart k z x := by
  funext r
  simp only [highLocalCoordinates, highLocalCoordinate, highRawChartCoordinate, highChartLift_eq_of_close hk (hz r) (hc r),
    if_pos (hc r).le, highAffineChart]

omit hx

/-- The genuine local-coordinate pushforward on a torus patch is dominated
by the scaled Lebesgue measure on [-1,1]^d.  The factor 2^d counts wrapping
chart lifts and is independent of the polynomial and all sample sizes. -/
theorem highLocalCoordinates_patch_map_le :
    Measure.map (highLocalCoordinates j)
      ((cubeVolume d).restrict (highTorusPatch d k j)) ≤
      ENNReal.ofReal ((2 / (k : ℝ))^d) • volume.restrict (spatialPatchBox d) := by
  have hbox : MeasurableSet (spatialPatchBox d) := measurableSet_Icc
  apply Measure.le_iff.mpr
  intro S hS
  have hcover : (highLocalCoordinates j ⁻¹' S ∩ highTorusPatch d k j) ∩ unitCube d ⊆
      ⋃ b : Fin d → Bool, highAffineChart k (highPatchWrapLift j b) ⁻¹' (S ∩ spatialPatchBox d) := by
    intro x hx
    obtain ⟨z, hz, hc⟩ := hx.1.2
    have hzcase (r : Fin d) : ∃ b : Bool,
        z r = if b then ((j r).val : ℤ)+(k : ℤ) else ((j r).val : ℤ) := by
      have highPatch_lift_cube_cases :
          (z r) = ((j r).val : ℤ) ∨ (z r) = ((j r).val : ℤ)+(k : ℤ) := by
        let j := j r
        have hx := hx.2 r
        let z := z r
        have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hkv : (j.val : ℤ) < k := by exact_mod_cast ZMod.val_lt j
        obtain ⟨q, hq⟩ := (ZMod.intCast_eq_iff k z j).mp (hz r)
        have hzz : 0 ≤ z ∧ z ≤ (k : ℤ) := by
          have hh := abs_lt.mp (hc r)
          have hzL : (-1 : ℝ) < z := by nlinarith [mul_nonneg hkR.le hx.1]
          have hzU : (z : ℝ) < k+1 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hkR.le]
          have hzLZ : (-1 : ℤ) < z := by exact_mod_cast hzL
          have hzUZ : z < (k : ℤ)+1 := by exact_mod_cast hzU
          omega
        have hqcases : q = 0 ∨ q = 1 := by
          have hj0 : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
          have hkZ : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
          have hqL : 0 ≤ q := by
            by_contra h
            have hqneg : q ≤ -1 := by omega
            nlinarith
          have hqU : q ≤ 1 := by
            by_contra h
            have hqbig : 2 ≤ q := by omega
            nlinarith
          omega
        grind
      rcases highPatch_lift_cube_cases with h | h
      · exact ⟨false, h⟩
      simp [*]
    choose b hb using hzcase
    have hzb : z = highPatchWrapLift j b := by funext r; exact hb r
    apply Set.mem_iUnion.mpr
    refine ⟨b, ?_⟩
    change highAffineChart k (highPatchWrapLift j b) x ∈ S ∩ spatialPatchBox d
    rw [← hzb, ← highLocalCoordinates_eq_affine_on_patch hk hx.1.2 hz hc]
    exact ⟨hx.1.1, by
      obtain ⟨z, hz, hc⟩ := hx.1.2
      rw [highLocalCoordinates_eq_affine_on_patch hk ⟨z,hz,hc⟩ hz hc]
      change (∀ r, -1 ≤ highAffineChart k z x r) ∧ (∀ r, highAffineChart k z x r ≤ 1)
      constructor <;> intro r
      · exact (abs_lt.mp (hc r)).1.le
      · exact (abs_lt.mp (hc r)).2.le⟩
  rw [Measure.map_apply (highLocalCoordinates_measurable j) hS,
    Measure.restrict_apply ((highLocalCoordinates_measurable j) hS),
    cubeVolume, Measure.restrict_apply (((highLocalCoordinates_measurable j) hS).inter
      (highTorusPatch_measurableSet j)), Measure.smul_apply,
    Measure.restrict_apply hS, smul_eq_mul]
  calc
    _ ≤ _ := measure_mono hcover
    _ ≤ _ :=
      measure_iUnion_le _
    _ = ∑ b : Fin d → Bool,
        ENNReal.ofReal (((k : ℝ)^d)⁻¹) * volume (S ∩ spatialPatchBox d) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Measure.map_apply (by unfold highAffineChart; fun_prop) (hS.inter hbox),
        highAffineChart_map_volume k (by omega) _, Measure.smul_apply, smul_eq_mul]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc]
      congr 1
      have ht : (2 : ℝ≥0∞)^d = ENNReal.ofReal ((2 : ℝ)^d) := by
        rw [ENNReal.ofReal_pow] <;> norm_num
      rw [ht, ← ENNReal.ofReal_mul (by positivity)]
      ring
end

/-! Finite independent torus-patch chart domination and genuine integral
transfer. The measure monotonicity proof works for arbitrary finite products. -/

/-- Finite products preserve coordinatewise domination of actual measures. -/
theorem finite_pi_measure_mono {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] {μ ν : (i : I) → Measure (E i)}
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  have ho : (OuterMeasure.pi (fun i => (μ i).toOuterMeasure)) ≤
      OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro S hS
    exact (OuterMeasure.pi_pi_le _ S).trans (Finset.prod_le_prod (fun i _ => h i (S i)))
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.pi_def, toMeasure_apply _ _ hS, Measure.pi_def, toMeasure_apply _ _ hS]
  exact ho S

section
variable {I : Type*} {d k : ℕ} (j : HighWindowLabels d k)

def highPatchProductChart
    (x : I → Covariate d) : I → Covariate d := fun i => highLocalCoordinates j (x i)

theorem highPatchProductChart_measurable :
    Measurable (highPatchProductChart (I := I) j) :=
  measurable_pi_iff.mpr (fun i => (highLocalCoordinates_measurable j).comp (measurable_pi_apply i))

end

section
variable {I : Type*} [Fintype I] {d k : ℕ} [NeZero k] (hk : 4 ≤ k)
  {j : HighWindowLabels d k} (H : (I → Covariate d) → ℝ)
  (hH : Integrable H (Measure.pi (fun _ : I => volume.restrict (spatialPatchBox d))))
include hk

/-- The true iid product-chart law is dominated by the cardinal power of
its one-point Jacobian bound. -/
theorem highPatchProductChart_map_le :
    Measure.map (highPatchProductChart (I := I) j)
      (Measure.pi (fun _ : I => (cubeVolume d).restrict (highTorusPatch d k j))) ≤
    ENNReal.ofReal (((2/(k : ℝ))^d)^(Fintype.card I)) •
      Measure.pi (fun _ : I => volume.restrict (spatialPatchBox d)) := by
  letI := cubeVolume_isProbability d
  letI := (volume.restrict (spatialPatchBox d)).smul_finite
    (c := ENNReal.ofReal ((2/(k : ℝ))^d)) ENNReal.ofReal_ne_top
  change Measure.map (fun x : I → Covariate d => fun i => highLocalCoordinates j (x i)) _ ≤ _
  rw [Measure.pi_map_pi (fun _ => (highLocalCoordinates_measurable j).aemeasurable)]
  apply LE.le.trans_eq (finite_pi_measure_mono (fun _ => highLocalCoordinates_patch_map_le hk))
  rw [spatialPi_const_smul, ← ENNReal.ofReal_pow (by positivity)]

include hH

end

section
/-! Bounds for the actual signed separated density/response row.  The local
budget is the total variation of its constructed signed packet, rather than
an assumed bound for a score action. -/

attribute [local instance] Classical.propDecidable

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Z]

section
variable (a ρ : ℝ)

def highSeparatedDerivativeBudget : ℝ :=
  4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2)

end

theorem high_response_variance_correction_abs_bound {n : ℕ} (hn : 1 ≤ n)
    {a V η pPlus : ℝ} (ha : 0 < a) (hpPlus : 0 ≤ pPlus)
    {p g w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c : ι → ℝ}
    (hw : ∀ i, |w i| ≤ 1) (hIncoming : ∀ i, |p i| ≤ pPlus)
    (hp : ∀ i u, 0 ≤ ternaryMass a (coefficientRegression η g w φ c i) V u)
    (y : Fin n → Fin 3) :
    |η ^ 2 * (∏ i, p i) * ∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y i| ≤
      pPlus ^ n * (1 / a ^ 2) * (n : ℝ) ^ 2 * η ^ 2 := by
  have hvar : |∑ i, (w i) ^ 2 * highResponseVarianceTerm a V η g w φ c y i| ≤
      (n : ℝ) / a ^ 2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, 1 / a ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine (mul_le_mul ?_
          (high_response_variance_term_abs_bound ha hp)
          (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
        simp [*]
      _ = _ := by simp [div_eq_mul_inv]
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by bound
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (finite_density_product_abs_bound hpPlus hIncoming) (sq_nonneg η))
    hvar (abs_nonneg _) (by positivity))
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnsq (sq_nonneg a))
    (by positivity))
  ring

variable {n : ℕ} (hn : 1 ≤ n) (a ρ pPlus pMinus cMass : ℝ)

def highSeparatedScoreExponentialConstant : ℝ :=
  4 * max 1 (pPlus / (pMinus * cMass)) *
    max 1 (highSeparatedDerivativeBudget a ρ + 1 / a ^ 2)

include hn

theorem highSeparated_score_budget_absorb {η B : ℝ} (hpPlus : 0 ≤ pPlus)
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass) (hB : 0 ≤ B) :
    (pPlus / (pMinus * cMass)) ^ n *
      (highSeparatedDerivativeBudget a ρ * B + 1 / a ^ 2) * (n : ℝ) ^ 2 * η ^ 2 ≤
      (highSeparatedScoreExponentialConstant a ρ pPlus pMinus cMass) ^ n *
        η ^ 2 * (B + 1) := by
  let R := max 1 (pPlus / (pMinus * cMass))
  let K := max 1 (highSeparatedDerivativeBudget a ρ + 1 / a ^ 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hder : 0 ≤ highSeparatedDerivativeBudget a ρ := by
    unfold highSeparatedDerivativeBudget
    positivity
  have hK : highSeparatedDerivativeBudget a ρ * B + 1 / a ^ 2 ≤ K * (B + 1) := by
    have hk : highSeparatedDerivativeBudget a ρ + 1 / a ^ 2 ≤ K := le_max_right _ _
    have hz : 0 ≤ 1 / a ^ 2 := by positivity
    nlinarith
  have hnReal : (2 : ℝ) * (n : ℝ) ^ 2 + 1 ≤ 2 ^ (2 * n) := by exact_mod_cast Nat.two_mul_sq_add_one_le_two_pow_two_mul n
  have hnsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
    have he : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    nlinarith
  have hRpow : (pPlus / (pMinus * cMass)) ^ n ≤ R ^ n :=
    pow_le_pow_left₀ (div_nonneg hpPlus (mul_pos hpMinus hcMass).le) (le_max_right _ _) _
  have hKpow : K ≤ K ^ n := le_self_pow₀ (le_max_left _ _) (by omega)
  calc
    _ ≤ (R ^ n * (K * (B + 1))) * (4 : ℝ) ^ n * η ^ 2 := by
      gcongr
    _ ≤ (R ^ n * (K ^ n * (B + 1))) * (4 : ℝ) ^ n * η ^ 2 := by
      gcongr
    _ = _ := by
      dsimp [highSeparatedScoreExponentialConstant, R, K]
      ring
end

section
/-! The singleton ordinary row, instantiated with the genuine positive
separated representation of the spatial cardinal covariance. -/

attribute [local instance] Classical.propDecidable

variable {d n F : ℕ} (ad bd lam : ℝ) (ha : 0 < ad) (hab : ad < bd) (hlam : 0 ≤ lam)
  {T : ℝ} (hT : 1 ≤ T) (U : Fin n → Covariate d)

def highCardinalDensityReset
    (p : Fin n → ℝ)
    (ζ : CardinalSeparatedMark d n) (z : ℝ) (ε : Fin n → ℝ) (i : Fin n) : ℝ :=
  localDensityReset ad bd z ε p (fun i l => cardinalSeparatedFactor lam ζ l (U i)) i

include hlam hT

theorem cardinalSeparatedSubsetMatrix_univ
    (hU : ∀ i l, |U i l| ≤ 2) :
    separatedSubsetMatrix (cardinalSeparatedMeasure d n T)
      (fun ζ i l => cardinalSeparatedFactor lam ζ l (U i))
      (cardinalSeparatedAmplitude (D := F) lam) Finset.univ =
        integratedCardinalMatrix lam T U := by
  funext β β'
  unfold separatedSubsetMatrix
  simp_rw [cardinal_density_separated_sym_eq]
  exact (integrated_cardinal_symmetric_separated_exact lam hlam hT hU β β').symm

include ha hab

end

end NearlyMinimax
