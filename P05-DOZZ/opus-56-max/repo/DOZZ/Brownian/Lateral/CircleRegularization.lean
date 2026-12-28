module

public import DOZZ.Brownian.Lateral.CircleProjection
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.GMC.Assembly.AdmissibleGMC
import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

/-- Local punctured-plane chart on which every circle of radius at most `ρ` avoids the
clamping disk of radius `ρ`. These charts exhaust the punctured plane as `ρ` decreases. -/
def originLateralChart (ρ : ℝ) : Set ℂ := {x | 2 * ρ < ‖x‖}

/-- The actual orthogonal circle regularizer, parameterized by Euclidean cutoff radius. -/
def originLateralCircleRegularization
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) : Ω → ℝ → ℂ → ℝ :=
  fun ω ε x => clampedCircleLateralSample Xc ρ ω x (Real.log (1 / ε))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  (hX : IsEquatorGFF P X) {ε : ℝ} (ρ : ℝ) (hc : IsCircleAverage P X Xc) {x : ℂ}
  (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
  (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (hρ : 0 < ρ) {K : Set ℂ}
  (hK : IsCompact K) {y : ℂ} {η : ℝ} (hη : 0 < η) (hx : x ∈ originLateralChart ρ)

/-- The local chart is open. -/
theorem isOpen_originLateralChart : IsOpen (originLateralChart ρ) :=
  isOpen_lt continuous_const continuous_norm

include hρ hx

/-- The chart contains no origin when the clamp is positive. -/
theorem originLateralChart_ne_zero : x ≠ 0 := by
  grind [originLateralChart, norm_zero]

omit hρ

/-- Every allowed local cutoff stays outside the clamping disk. -/
theorem originLateralChart_cutoff_lower (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ρ ≤ ‖x‖ - Real.exp (-Real.log (1 / ε)) := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  change 2 * ρ < _ at hx
  linarith

omit hx

/-- The global regularizer is jointly measurable at every cutoff radius, including
radii outside the range used by the local admissibility statement. -/
theorem originLateralCircleRegularization_measurableAtScale
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 )
    (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    Measurable  fun p : Ω × ℂ => originLateralCircleRegularization Xc ρ p.1 ε p.2  :=
  (measurable_clampedCircleLateralSample hρ hm).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

include hρ hX

include hc hm in
/-- The exact finite Gaussian requirement holds for all centers and all cutoff radii;
it does not require restricting the Gaussian family to the local chart. -/
theorem originLateralCircleRegularization_gaussian (n : ℕ) (q : Fin n → ℝ × ℂ) :
    IsCenteredJointlyGaussian P
       fun ω i => originLateralCircleRegularization Xc ρ ω (q i).1 (q i).2  :=
  clampedCircleLateralSample_centeredJointlyGaussian (P := P) (X := X) (Xc := Xc) (ρ := ρ) (p := fun i => ((q i).2, Real.log _)) hX hc hρ n hm

include hK in
/-- On each compact set, all clamped radial circle averages with radius at most `ρ`
have one deterministic Hilbert norm bound. -/
theorem originCircleRadialL2_uniform_bound :
    ∃ L , 0 ≤ L ∧ ∀ ε, 0 < ε → ε ≤ ρ → ∀ x ∈ K,
      ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε))‖ ≤ L := by
  obtain ⟨S, hS⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max S 0 + ρ
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image (continuous_clampedRadialCircleL2 hX hc hρ).norm.continuousOn
  refine ⟨max L 0, by positivity, fun ε hε hερ x hx => ?_⟩
  apply  show ∀ (hR : ‖x‖ + Real.exp (- Real.log (1 / ε) ) ≤ R) (hL : ∀ z : ℂ, ‖z‖ ≤ R → ‖circleAverageL2 hc (0, clampedLogRadius ρ z)‖ ≤  max L 0 ), ‖originCircleRadialL2 hc ..‖ ≤  max ..  by
      intro hR hL
      let _ := circleMeasure_isProbability x (Real.log (1 / ε))
      have h := norm_integral_le_of_norm_le_const (by
          filter_upwards [ae_norm_sub_center_circleMeasure x (Real.log (1 / ε))] with z hz
          apply hL z
          calc ‖z‖ ≤ ‖z - x‖ + ‖x‖ := Eq.trans_le (by simp) (norm_add_le _ _)
               _ ≤ R := Eq.trans_le (by grind) hR)
      rw [probReal_univ, mul_one] at h
      assumption 
  · rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
    have hxS := hS (mem_image_of_mem _ hx)
    grind
  · intro z hz
    apply (hL (mem_image_of_mem _ ?_)).trans (by simp)
    simp_all

include hm

/-- The second moment of the scalar regularizer is the covariance of its actual
centered L² representatives. -/
theorem originLateralCircleRegularization_gaussianCovariance (δ : ℝ) :
    gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
      (fun ω => originLateralCircleRegularization Xc ρ ω δ y) =
      covariance (originCircleLateralL2 hc ρ x (Real.log (1 / ε)))
        (originCircleLateralL2 hc ρ y (Real.log (1 / δ))) P := by
  unfold gaussianCovariance
  rw [show  ∫ ω, originLateralCircleRegularization .. *
      originLateralCircleRegularization .. ∂P  =
      ∫ ω, originCircleLateralL2 hc ρ x (Real.log (1 / ε)) ω *
        originCircleLateralL2 hc ρ y (Real.log (1 / δ)) ω ∂P by
      apply integral_congr_ae
      filter_upwards [clampedCircleLateralSample_ae_eq hX hc x hρ (Real.log (1 / ε)) hm,
        clampedCircleLateralSample_ae_eq hX hc y hρ (Real.log (1 / δ)) hm]
        with ω hx hy
      change clampedCircleLateralSample .. *
        clampedCircleLateralSample .. = _
      grind]
  simp only [ProbabilityTheory.covariance,
     fun x => originCircleLateralL2_integral_eq_zero hX hc x hρ , sub_zero]

omit hρ hm

/-- The full circle second moment likewise agrees with its centered Hilbert covariance. -/
theorem gaussianCovariance_circleL2_eq (r t : ℝ) :
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y t) =
      covariance (circleAverageL2 hc (x, r)) (circleAverageL2 hc (y, t)) P := by
  unfold gaussianCovariance
  rw [show  ∫ ω, Xc ω x r * Xc ω y t ∂P  =
      ∫ ω, circleAverageL2 hc (x, r) ω * circleAverageL2 hc (y, t) ω ∂P by
      apply integral_congr_ae
      filter_upwards [circleAverageL2_ae_eq (x, r) hc, circleAverageL2_ae_eq (y, t) hc]
        with ω hx hy
      grind]
  simp only [ProbabilityTheory.covariance,  fun p => circleAverageL2_integral_eq_zero p hX hc ,
    sub_zero]

omit hX

/-- The actual orthogonal regularizer satisfies the literal mixed logarithmic covariance
bound uniformly on every compact subset of its chart. -/
theorem originLateralCircleRegularization_covarianceBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 )
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) :
    ∃ C , 0 ≤ C ∧ ∀ ε δ, 0 < ε → ε ≤ min ρ 1 → 0 < δ → δ ≤ min ρ 1 →
      ∀ x ∈ K, ∀ y ∈ K,
        |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
          (fun ω => originLateralCircleRegularization Xc ρ ω δ y) -
            Real.log (1 / max ‖x - y‖ (max ε δ))| ≤ C := by
  obtain ⟨C, hC, hcov⟩ := (isCircleAverage_admissible hX hc (isOpen_originLateralChart ρ)).covarianceBound K hK hKU
  obtain ⟨L, hL, hbound⟩ := originCircleRadialL2_uniform_bound hX ρ hc hρ hK
  refine ⟨C + L ^ 2, by positivity, ?_⟩
  intro ε δ hε hερ hδ hδρ x hx y hy
  rw [originLateralCircleRegularization_gaussianCovariance hX ρ hc hm hρ,
    originCircleLateralL2_covariance_expansion hX hc hρ x hρ y _ _ (originLateralChart_cutoff_lower ρ (hKU hx) hε (hερ.trans (by simp))) (originLateralChart_cutoff_lower ρ (hKU hy) hδ (hδρ.trans (by simp))),
    ← gaussianCovariance_circleL2_eq hX hc, show ∀ a b c : ℝ, a - b - c =  a - c  - b by grind]
  exact (abs_sub _ _).trans (add_le_add (hcov ε δ hε (hερ.trans (by simp)) hδ
                             (hδρ.trans (by simp)) x hx y hy) (by
      let _ := hX.1
      rw [covariance_L2_eq, originCircleRadialL2_integral_eq_zero hX hc x hρ _,
        zero_mul, sub_zero, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm ..).trans
        ((mul_le_mul (hbound ε hε (LE.le.trans hερ (by simp)) x hx) (hbound δ hδ (LE.le.trans hδρ (by simp)) y hy) (norm_nonneg _) hL).trans_eq (by ring))))

/-- The same-center coarse mixed estimate is a direct specialization of the mixed logarithmic
covariance bound `originLateralCircleRegularization_covarianceBound`, keeping the coarse barrier
scale exactly `exp(-k)`. -/
theorem originLateralCircleRegularization_coarseMixedBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 )
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) :
    ∃ C , 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-k) ≤ min ρ 1 →
      ∀ ε, 0 < ε → ε ≤ Real.exp (-k) → ∀ x ∈ K,
        |gaussianCovariance P
            (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-k)) x)
            (fun ω => originLateralCircleRegularization Xc ρ ω ε x) - k| ≤ C := by
  obtain ⟨C, hC, hcov⟩ := originLateralCircleRegularization_covarianceBound
    P X Xc hX hc hm ρ hρ K hK hKU
  refine ⟨C, hC, ?_⟩
  intro k hk ε hε hεk x hx
  simpa only [sub_self, norm_zero, max_eq_left hεk,
    max_eq_right (Real.exp_pos _).le, one_div, Real.log_inv, Real.log_exp, neg_neg] using  hcov _ ε (Real.exp_pos _) hk hε (hεk.trans hk) x hx x hx 

/-- Reference density of the plane lateral chaos before logarithmic-radius pushforward. -/
def originLateralPlaneDensity (x : ℂ) : ℝ := ‖x‖ ^ (-2 : ℝ)

/-- Index every allowed cutoff on one local chart. -/
abbrev OriginLateralChartCutoff (ρ : ℝ) := {p : ℝ × ℂ //
  0 < p.1 ∧ p.1 ≤ min ρ 1 ∧ p.2 ∈ originLateralChart ρ}

/-- A local chart cutoff is an actual circle outside the clamping disk. -/
def originCircleCutoffOfChart (ρ : ℝ) (hρ : 0 < ρ)
    (p : OriginLateralChartCutoff ρ) : OriginCircleCutoff :=
  ⟨(ρ, (p.val.2, Real.log (1 / p.val.1))), hρ,
    originLateralChart_cutoff_lower ρ p.property.2.2 p.property.1 (p.property.2.1.trans (min_le_left _ _))⟩

/-- Enlarging the excluded disk shrinks the corresponding chart. -/
theorem originLateralChart_antitone {σ : ℝ} (h : ρ ≤ σ) :
    originLateralChart σ ⊆ originLateralChart ρ := fun x => (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt

/-- The covariance kernel of the clamped radial point variables. -/
def clampedRadialPointCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x y : ℂ) : ℝ :=
  covariance (circleAverageL2 hc (0, clampedLogRadius ρ x))
    (circleAverageL2 hc (0, clampedLogRadius ρ y)) P

include hρ hX hK

/-- Point radial variables and radial circle averages share one positive bound on a
compact set, uniformly in all circle radii at most `ρ`. -/
theorem originCircleRadialL2_point_uniform_bound :
    ∃ L , 0 < L ∧
      (∀ x ∈ K, ‖circleAverageL2 hc (0, clampedLogRadius ρ x)‖ ≤ L) ∧
      ∀ ε, 0 < ε → ε ≤ ρ → ∀ x ∈ K,
        ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε))‖ ≤ L := by
  obtain ⟨R, hR, hb⟩ := originCircleRadialL2_uniform_bound hX ρ hc hρ hK
  obtain ⟨S, hS⟩ := hK.bddAbove_image
    (continuous_clampedRadialCircleL2 hX hc hρ).norm.continuousOn
  refine ⟨max R S + 1, ?_, ?_, ?_⟩
  · positivity
  · intro x hx
    exact (hS (mem_image_of_mem _ hx)).trans
      ((le_max_right ..).trans (le_add_of_nonneg_right zero_le_one))
  grind

include hη

/-- The radial covariance converges uniformly when one cutoff goes to zero, against
every variable in a fixed bounded L² ball. This includes every fixed coarse circle. -/
theorem originCircleRadialL2_uniform_covariance_approx {L : ℝ} (hL : 0 < L) :
    ∃ δ , 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x ∈ K,
      ∀ V : Lp ℝ 2 P, ‖V‖ ≤ L →
        |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) V P -
          covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) V P| < η := by
  obtain ⟨δ, hδ, happrox⟩ :=  show ∃ δ , 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x ∈ K, ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε)) - circleAverageL2 hc _‖ <  η / L  by
      obtain ⟨δ, hδ, happrox⟩ := integral_circleMeasure_uniform_approx (continuous_clampedRadialCircleL2 hX hc hρ) hK (div_pos hη hL)
      refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
      apply happrox _ _ x hx
      grind [Real.log_inv, Real.exp_log] 
  refine ⟨δ, hδ, fun ε hε hεδ x hx V hV => ?_⟩
  have hmul := mul_lt_mul_of_pos_right (happrox ε hε hεδ x hx) hL
  rw [div_mul_cancel₀ _ hL.ne'] at hmul
  exact ((show |covariance .. - covariance ..| ≤ ‖originCircleRadialL2 hc .. - circleAverageL2 hc _‖ * ‖V‖ by
      let _ := hX.1
      rw [covariance_L2_eq, covariance_L2_eq,
        originCircleRadialL2_integral_eq_zero hX hc x hρ _,
         fun p => circleAverageL2_integral_eq_zero p hX hc , zero_mul, sub_zero, sub_zero,
        ← inner_sub_left, ← Real.norm_eq_abs]
      exact norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))).trans_lt hmul

/-- Both radial cutoff covariances converge to the continuous point kernel uniformly on
compact sets, without requiring the two cutoff radii to be equal. -/
theorem originCircleRadialL2_uniform_mixed_covariance_approx :
    ∃ δ , 0 < δ ∧ ∀ ε ε', 0 < ε → ε ≤ min δ ρ → 0 < ε' → ε' ≤ min δ ρ →
      ∀ x ∈ K, ∀ y ∈ K,
        |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε)))
            (originCircleRadialL2 hc ρ y (Real.log (1 / ε'))) P -
          clampedRadialPointCovariance hc ρ x y| < η := by
  obtain ⟨L, hL, hpoint, hcircle⟩ := originCircleRadialL2_point_uniform_bound hX ρ hc hρ hK
  obtain ⟨δ, hδ, happrox⟩ := originCircleRadialL2_uniform_covariance_approx hX ρ hc hρ hK (half_pos hη) hL
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεδ hε' hε'δ x hx y hy
  have h2 := happrox ε' hε' (hε'δ.trans (by simp)) y hy
    _ (hpoint x hx)
  rw [covariance_comm _,
    covariance_comm (circleAverageL2 hc (0, clampedLogRadius ρ y))] at h2
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (happrox ε hε (hεδ.trans (by simp)) x hx
                                         _
                                         (hcircle ε' hε' (hε'δ.trans (by simp)) y hy)) h2).trans_eq (add_halves η))

omit hK hη in
include hc hm in
/-- The actual clamped orthogonal circle regularizer is admissible on each local chart,
with the flat cylinder reference density in plane coordinates. -/
theorem originLateralCircleRegularization_admissible :
    IsAdmissibleLogRegularization P (originLateralChart ρ) originLateralPlaneDensity
      (min ρ 1) (originLateralCircleRegularization Xc ρ) := {
                                                        measurableAtScale := originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ
                                                        openChart := isOpen_originLateralChart ρ
                                                        densityContinuous :=  continuous_norm.continuousOn.rpow_const
                                                                               fun x hx => Or.inl (norm_ne_zero_iff.mpr (originLateralChart_ne_zero ρ hρ hx)) 
                                                        densityPositive :=  fun x hx => Real.rpow_pos_of_pos (norm_pos_iff.mpr (originLateralChart_ne_zero ρ hρ hx)) _ 
                                                        cutoffPositive :=  lt_min hρ zero_lt_one 
                                                        gaussian := fun n q _ => originLateralCircleRegularization_gaussian hX ρ hc hm hρ n q
                                                        covarianceBound := originLateralCircleRegularization_covarianceBound P X Xc hX hc hm ρ hρ
                                                        coarseVarianceBound := (by
      intro K hK hKU
      obtain ⟨C, hC, hcov⟩ := originLateralCircleRegularization_coarseMixedBound
        P X Xc hX hc hm ρ hρ K hK hKU
      exact ⟨C, hC, fun k hk x => hcov k hk _ (Real.exp_pos _) le_rfl x⟩)
                                                        coarseMixedBound := originLateralCircleRegularization_coarseMixedBound P X Xc hX hc hm ρ hρ
                                                        offDiagonalLimit := (by
      obtain ⟨H, hH, hlim⟩ := (isCircleAverage_admissible hX hc (isOpen_originLateralChart ρ)).offDiagonalLimit
      refine ⟨fun x y => H x y - clampedRadialPointCovariance hc ρ x y,
        hH.sub (show Continuous (Function.uncurry (clampedRadialPointCovariance hc ρ)) by
          let _ := hX.1
          rw [show Function.uncurry _ =
              fun p  => ⟪circleAverageL2 hc (0, clampedLogRadius ρ p.1),
                circleAverageL2 hc (0, clampedLogRadius ρ p.2)⟫_ℝ by
              grind [clampedRadialPointCovariance, covariance_L2_eq, circleAverageL2_integral_eq_zero]]
          have hF := continuous_clampedRadialCircleL2 hX hc hρ
          exact (hF.comp continuous_fst).inner (hF.comp continuous_snd)).continuousOn, ?_⟩
      intro K hK hKU s hs η hη
      obtain ⟨δC, hδC, hC⟩ := hlim K hK hKU s hs (η / 2) (half_pos hη)
      obtain ⟨δR, hδR, hR⟩ := originCircleRadialL2_uniform_mixed_covariance_approx hX ρ hc hρ hK (half_pos hη)
      refine ⟨min δC δR, by positivity, ?_⟩
      intro ε ε' hε hεδ hε' hε'δ x hx y hy hxy
      have hεR  := le_min
        (hεδ.trans ((min_le_left ..).trans (min_le_right ..)))
        (hεδ.trans ((min_le_right ..).trans (min_le_left ..)))
      have hε'R  := le_min
        (hε'δ.trans ((min_le_left ..).trans (min_le_right ..)))
        (hε'δ.trans ((min_le_right ..).trans (min_le_left ..)))
      rw [originLateralCircleRegularization_gaussianCovariance hX ρ hc hm hρ,
        originCircleLateralL2_covariance_expansion hX hc hρ x hρ y _ _ (originLateralChart_cutoff_lower ρ (hKU hx) hε (hεR.trans (by simp))) (originLateralChart_cutoff_lower ρ (hKU hy) hε' (hε'R.trans (by simp))),
        ← gaussianCovariance_circleL2_eq hX hc, show ∀ a b c d e : ℝ,  a - b  - (c + (d - e)) =  a - (c + d)  - (b - e) by grind]
      exact (abs_sub _ _).trans_lt ((add_lt_add (hC ε ε' hε (le_min
                                                  (hεδ.trans (by simp))
                                                  (hεδ.trans (by simp))) hε' (le_min
                                                         (hε'δ.trans (by simp))
                                                         (hε'δ.trans (by simp))) x hx y hy hxy) (hR ε ε' hε hεR hε' hε'R x hx y hy)).trans_eq (add_halves η)))
                                                        fixedCoarseLimit := (by
      obtain ⟨C, hlim⟩ := (isCircleAverage_admissible hX hc (isOpen_originLateralChart ρ)).fixedCoarseLimit
      refine ⟨fun k x y => C k x y -
        covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) (originCircleRadialL2 hc ρ y k) P, ?_⟩
      intro K hK hKU k hk η hη
      obtain ⟨δC, hδC, hC⟩ := hlim K hK hKU k (by simp)
        (η / 2) (half_pos hη)
      obtain ⟨L, hL, _, hcircle⟩ := originCircleRadialL2_point_uniform_bound hX ρ hc hρ hK
      obtain ⟨δR, hδR, hR⟩ := originCircleRadialL2_uniform_covariance_approx hX ρ hc hρ hK (half_pos hη) hL
      refine ⟨min δC δR, by positivity, ?_⟩
      intro ε hε hεδ x hx y hy
      have h1 := hC ε hε (le_min
               (hεδ.trans (by simp))
               (hεδ.trans (by simp))) x hx y hy
      have h2 := hR ε hε (hεδ.trans (by simp)) x hx (originCircleRadialL2 hc ρ y k) (by
          have h := hcircle _ (Real.exp_pos _)
            (hk.trans (by simp)) y hy
          simp_all)
      rw [originLateralCircleRegularization_gaussianCovariance hX ρ hc hm hρ,
        originCircleLateralL2_covariance_expansion hX hc hρ x hρ y _ _ (originLateralChart_cutoff_lower ρ (hKU hx) hε (hεδ.trans (by simp))) (originLateralChart_cutoff_lower ρ (hKU hy) (Real.exp_pos _) (hk.trans (by simp))),
        ← gaussianCovariance_circleL2_eq hX hc]
      simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at h1 h2 ⊢
      rw [show ∀ a b c d : ℝ,  a - b  - (c - d) =  a - c  - (b - d) by grind]
      exact (abs_sub ..).trans_lt (by linarith)) }

/-- The radial cutoff variance converges uniformly on the local chart to the literal
Brownian variance. This is the deterministic correction in the polar Wick limit. -/
theorem originCircleRadialL2_uniform_variance_approx (hKU : K ⊆ originLateralChart ρ) :
    ∃ δ , 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ min δ ρ → ∀ x ∈ K,
      |gaussianVariance P (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) -
        (|Real.log ‖x‖|)| < η := by
  obtain ⟨δ, hδ, happrox⟩ := originCircleRadialL2_uniform_mixed_covariance_approx hX ρ hc hρ hK hη
  refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
  have h := happrox ε ε hε hεδ hε hεδ x hx x hx
  rw [show clampedRadialPointCovariance hc ρ x x = |Real.log ‖x‖| by
      rw [clampedRadialPointCovariance, clampedLogRadius_eq  x (by
    have hxU : 2 * ρ < _ := hKU hx
    linarith),
        covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc),
        origin_circle_radial_covariance X Xc hX hc, originRadialCovariance, min_self, neg_neg]
      grind] at h
  simpa only [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance,
     fun x => originCircleRadialL2_integral_eq_zero hX hc x hρ , sub_zero] using h

omit hρ hX hK hη

/-- Start the local path at a scale whose Euclidean circle radius is below both the
clamping radius and one. -/
def originLateralCutoffBaseTime (ρ : ℝ) : ℝ := |Real.log ρ| + 1

include hρ in
/-- The base cutoff and every subsequent cutoff are in the allowed chart range. -/
theorem originLateralCutoffBaseTime_radius_le (t : ℝ≥0) :
    Real.exp (-(originLateralCutoffBaseTime ρ + t)) ≤ min ρ 1 := by
  apply le_min
  · grind [originLateralCutoffBaseTime, Real.exp_le_exp.mpr, t.coe_nonneg, Real.exp_log]
  grind [originLateralCutoffBaseTime, Real.exp_le_one_iff.mpr, t.coe_nonneg]

/-- The local cutoff path uses every chart center and all subsequent nonnegative times. -/
abbrev OriginLateralCutoffDomain (ρ : ℝ) := originLateralChart ρ × ℝ≥0

instance originLateralChart_locallyCompactSpace (ρ : ℝ) :
    LocallyCompactSpace (originLateralChart ρ) :=
  (isOpen_originLateralChart ρ).locallyCompactSpace

/-- Pack the whole local cutoff field as a continuous function on its locally compact
domain. On the common continuity event this agrees at every coordinate. -/
def originLateralCutoffPath
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) :
    C(OriginLateralCutoffDomain ρ, ℝ) :=
  ContinuousMap.mkD (fun p => clampedCircleLateralSample Xc ρ ω p.1.val
    (originLateralCutoffBaseTime ρ + (p.2 : ℝ))) 0

include hρ hcont

/-- One probability-one event identifies every coordinate of the packed cutoff path. -/
theorem originLateralCutoffPath_eval_ae :
    ∀ᵐ ω ∂P, ∀ p ,
      originLateralCutoffPath Xc ρ ω p = clampedCircleLateralSample Xc ρ ω p.1.val
        (originLateralCutoffBaseTime ρ + p.2) := by
  filter_upwards [hcont] with ω hω p
  apply ContinuousMap.mkD_apply_of_continuous
  exact (hω.sub (continuous_circleIntegral_of_continuous (hω.comp (continuous_const.prodMk (continuous_clampedLogRadius hρ))))).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.add (NNReal.continuous_coe.comp continuous_snd)))

include hm

/-- Dense coordinate evaluations give almost-everywhere measurability of the full local
cutoff path as a continuous-function-valued random variable. -/
theorem originLateralCutoffPath_aemeasurable : AEMeasurable (originLateralCutoffPath Xc ρ) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OriginLateralCutoffDomain ρ)
  let _ := hDc.to_subtype
  let E : C(OriginLateralCutoffDomain ρ, ℝ) →  D → ℝ  := fun f p => f p.val
  have hmE : Measurable E := Measurable.of_eval  fun p => ContinuousMap.measurable_eval p.val 
  apply (hmE.measurableEmbedding (by
      intro f g hfg
      apply ContinuousMap.ext
      exact congrFun (hDd.denseRange_val.equalizer f.continuous g.continuous hfg))).aemeasurable_comp_iff.mp
  apply AEMeasurable.of_eval
  intro p
  exact (show Measurable _ by
      change Measurable ((fun q : Ω ×  ℂ × ℝ  => clampedCircleLateralSample Xc ρ q.1 q.2.1 q.2.2) ∘
        fun ω : Ω => (ω, (p.val.1.val, originLateralCutoffBaseTime ρ + (p.val.2 : ℝ))))
      exact (measurable_clampedCircleLateralSample hρ hm).comp
        (measurable_id.prodMk measurable_const)).aemeasurable.congr ((originLateralCutoffPath_eval_ae ρ hcont hρ).mono
    fun ω hω => (hω p.val).symm)

omit hρ hm hcont in
/-- Every path coordinate is a valid local chart cutoff. -/
def originLateralChartCutoffOfDomain (ρ : ℝ) (hρ : 0 < ρ)
    (p : OriginLateralCutoffDomain ρ) : OriginLateralChartCutoff ρ :=
  ⟨(Real.exp (-(originLateralCutoffBaseTime ρ + (p.2 : ℝ))), p.1.val),
    Real.exp_pos _, originLateralCutoffBaseTime_radius_le ρ hρ p.2, p.1.property⟩

include hX hc

/-- The entire continuous cutoff path is independent of the full radial Brownian path.
This makes continuous spatial integrals measurable functionals of independent carriers. -/
theorem originRadialPath_lateralCutoffPath_indepFun :
    IndepFun (originRadialPath Xc) (originLateralCutoffPath Xc ρ) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OriginLateralCutoffDomain ρ)
  let _ := hDc.to_subtype
  let E : C(OriginLateralCutoffDomain ρ, ℝ) → (D → ℝ) := fun f p => f p.val
  have hmE : Measurable E := Measurable.of_eval (fun p => ContinuousMap.measurable_eval p.val)
  have hinj : Function.Injective E := by
    intro f g hfg
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer f.continuous g.continuous hfg)
  have hEmb := hmE.measurableEmbedding hinj
  have hi' := ((show IndepFun (originRadialPath Xc) _ P by
      apply ((show IndepFun (originRadialPath Xc) (fun ω => fun p : OriginCircleCutoff => originCircleLateralCutoff Xc p ω) P by
          have hcoords : IndepFun (fun ω => fun s  => originRadialPath Xc ω s)
              (fun ω => fun p  => originCircleLateralCutoff Xc p ω) P := by
            apply (show IndepFun (fun ω => fun s : ℝ => Xc ω 0 s) (fun ω => fun p : OriginCircleCutoff => originCircleLateralCutoff Xc p ω) P by
                apply (show IsGaussianProcess (Sum.elim (fun s ω => Xc ω 0 s) (originCircleLateralCutoff Xc)) P by
                    apply (originRadialLateralCircleL2Family_isGaussianProcess hX hc).congr
                    intro j
                    cases j with
                    | inl s => apply circleAverageL2_ae_eq <;> assumption
                    | inr p => exact originCircleLateralCutoff_ae_eq hX hc hm).indepFun_of_covariance_eq_zero
                · fun_prop
                · intro p
                  exact (Lp.memLp _).aemeasurable.congr
                    (originCircleLateralCutoff_ae_eq hX hc hm)
                · intro s p
                  rw [← covariance_congr_ae (circleAverageL2_ae_eq (0, s) hc)
                    (originCircleLateralCutoff_ae_eq hX hc hm), covariance_comm]
                  apply originCircleLateralL2_origin_covariance_zero <;> grind).congr
              _ EventuallyEq.rfl
            filter_upwards [originRadialPath_eval_ae hcont] with ω hω
            grind
          obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
          let _ := hDc.to_subtype
          let E : TwoSidedPath → (D → ℝ) := fun p t => p t.1
          have hmE : Measurable E := Measurable.of_eval (fun t => ContinuousMap.measurable_eval t.1)
          have hinj : Function.Injective E := by
            intro p q hpq
            apply ContinuousMap.ext
            exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq)
          have hEmb := hmE.measurableEmbedding hinj
          let restrict : (ℝ → ℝ) → (D → ℝ) := fun p t => p t.1
          have hrestrict : Measurable restrict := Measurable.of_eval (fun t => measurable_pi_apply t.1)
          have hi := hcoords.comp hrestrict measurable_id
          change IndepFun (E ∘ originRadialPath Xc)
            (fun ω => fun p : OriginCircleCutoff => originCircleLateralCutoff ..) P at hi
          grind [IndepFun_iff_Indep, MeasurableSpace.comap_comp, hEmb.comap_eq]).comp
    measurable_id (Measurable.of_eval (fun p => measurable_pi_apply _))).congr EventuallyEq.rfl
      exact ae_of_all P fun ω => funext fun p =>
        (show originLateralCircleRegularization Xc ρ ω p.val.1 p.val.2 = originCircleLateralCutoff Xc (originCircleCutoffOfChart ρ hρ p) ω by
          unfold originLateralCircleRegularization clampedCircleLateralSample
            clampedCircleRadialSample originCircleLateralCutoff originCircleCutoffOfChart
          congr 1
          apply integral_congr_ae
          filter_upwards [circle_norm_lower_ae p.val.2 _ (originLateralChart_cutoff_lower ρ p.property.2.2 p.property.1 (p.property.2.1.trans (min_le_left ..)))] with z hz
          rw [clampedLogRadius_eq z hz]).symm).comp
      measurable_id (Measurable.of_eval (fun p => measurable_pi_apply _) : Measurable (fun f p => f (originLateralChartCutoffOfDomain ρ hρ p.val) : (OriginLateralChartCutoff ρ → ℝ) → (D → ℝ)))).congr EventuallyEq.rfl (by
      filter_upwards [originLateralCutoffPath_eval_ae ρ hcont hρ] with ω hω
      funext p
      change originLateralCircleRegularization Xc ρ ω
        (Real.exp (-(originLateralCutoffBaseTime ρ + (p.val.2 : ℝ)))) p.val.1.val =
          originLateralCutoffPath Xc ρ ω p.val
      simp [hω p.val, originLateralCircleRegularization])
  change IndepFun (originRadialPath Xc) (E ∘ _) P at hi'
  grind [IndepFun_iff_Indep, MeasurableSpace.comap_comp, hEmb.comap_eq]

end DOZZ.Proofs
