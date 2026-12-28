module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.FiniteGaussianTilt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability

public section

open MeasureTheory ProbabilityTheory ENNReal Filter
open scoped Distributions NNReal Topology

namespace DOZZ.Proofs

theorem ennreal_ofReal_max_zero {x : ℝ} :
    ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {P : Measure Ω} {Z : Ω → ι → ℝ}
  (hZ : IsCenteredJointlyGaussian P Z) (i : ι) (D : (ι → ℝ) → ι → ℝ) {F : (ι → ℝ) → ℝ}
  (hF : Measurable F)

include hF

/-- Signed finite-dimensional Cameron--Martin tilt, derived by applying the nonnegative identity
to the positive and negative parts. -/
theorem finite_gaussian_tilt_signed (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (a : ι → ℝ) (hI : Integrable (fun ω => F (fun i => Z ω i +
      ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j)) P) :
    ∫ ω, Real.exp ((∑ i, a i * Z ω i) -
        (∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i)
          (fun ω => Z ω j) * a j) / 2) * F (Z ω) ∂P =
      ∫ ω, F (fun i => Z ω i +
        ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j) ∂P := by
  classical
  let shift : (ι → ℝ) → (ι → ℝ) := fun y i => y i +
    ∑ j, DOZZ.gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * a j
  let tiltExp (ω : Ω) := Real.exp ((∑ i, a i * Z ω i) -
(∑ i, ∑ j, a i * DOZZ.gaussianCovariance P (fun ω => Z ω i)
(fun ω => Z ω j) * a j) / 2)
  let G (ω : Ω) := tiltExp ω * F (Z ω)
  let pos (y : ι → ℝ) := ENNReal.ofReal (max (F y) 0)
  let neg (y : ι → ℝ) := ENNReal.ofReal (max (-F y) 0)
  let absF (y : ι → ℝ) := ENNReal.ofReal (|F y|)
  have hZae : AEMeasurable Z P := by
    apply AEMeasurable.of_eval
    intro i
    exact hZ.2.1 i
  have hGmeas : AEStronglyMeasurable G P := by
    fun_prop
  have hAbsTilt := finite_gaussian_tilt hZ a absF (by fun_prop)
  have hIShift : Integrable (fun ω => F (shift (Z ω))) P := by
    assumption
  have hAbsShiftFinite :
      ∫⁻ ω, ENNReal.ofReal (|_|) ∂P ≠ ∞ := (lintegral_ofReal_ne_top_iff_integrable
                                                     hIShift.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => abs_nonneg _)).2
                                                     hIShift.norm
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by
      rw [← integrable_norm_iff hGmeas]
      exact (lintegral_ofReal_ne_top_iff_integrable hGmeas.norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)).mp (by
          have hAbsG ω : |G ω| = tiltExp ω * |F (Z ω)| := by
            grind [Real.exp_pos]
          have hpoint ω : ENNReal.ofReal (‖G ω‖) =
              ENNReal.ofReal _ * absF _ := (Eq.trans (by simp) (congrArg ENNReal.ofReal (hAbsG ω))).trans ((ENNReal.ofReal_mul (by positivity)).trans rfl)
          grind)),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIShift,
    show ∫⁻ ω, ENNReal.ofReal _ ∂P =
        ∫⁻ ω, ENNReal.ofReal _ * pos _ ∂P by
      apply lintegral_congr_ae
      exact ae_of_all _ fun ω => by
       change ENNReal.ofReal (G ω) = _
       rw [show G ω = tiltExp ω * F _ by rfl,
         ENNReal.ofReal_mul (by positivity)]
       change ENNReal.ofReal _ * ENNReal.ofReal _ =
         ENNReal.ofReal (tiltExp ω) * ENNReal.ofReal (max (F (Z ω)) 0)
       simp, show ∫⁻ ω, ENNReal.ofReal _ ∂P =
        ∫⁻ ω, ENNReal.ofReal _ * neg _ ∂P by
      apply lintegral_congr_ae
      exact ae_of_all _ fun ω => by
       change ENNReal.ofReal (-G ω) = _
       rw [show -G ω = tiltExp ω * (-F (Z ω)) by simp [G],
         ENNReal.ofReal_mul (by positivity)]
       change ENNReal.ofReal _ * ENNReal.ofReal _ =
         ENNReal.ofReal (tiltExp ω) * ENNReal.ofReal (max (-F (Z ω)) 0)
       rw [ennreal_ofReal_max_zero], finite_gaussian_tilt hZ a pos (by fun_prop), finite_gaussian_tilt hZ a neg (by fun_prop), show ∫⁻ ω, pos _ ∂P =
        ∫⁻ ω, ENNReal.ofReal _ ∂P by
      apply lintegral_congr_ae
      exact ae_of_all _ fun ω => ennreal_ofReal_max_zero, show ∫⁻ ω, neg _ ∂P =
        ∫⁻ ω, ENNReal.ofReal _ ∂P by
      apply lintegral_congr_ae
      exact ae_of_all _ fun ω => ennreal_ofReal_max_zero]

include hZ

/-- Gaussian integration by parts for a smooth function of a finite centered Gaussian vector.
The local domination assumptions are those needed to differentiate both sides of the signed
finite Gaussian tilt identity under the integral. No nondegeneracy assumption on the covariance is
used. -/
theorem finite_gaussian_integration_by_parts (hDint : ∀ j, Integrable (fun ω => D (Z ω) j) P) (hShiftInt : ∀ t, Integrable
      (fun ω => F (fun j => Z ω j + t *
        gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i))) P) {ε : ℝ} (hε : 0 < ε) (hLmeas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable
      (fun ω => Real.exp (t * Z ω i - t ^ 2 / 2 *
        gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) P) (hLint : Integrable
      (fun ω => Real.exp (0 * Z ω i - 0 ^ 2 / 2 *
        gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) P) (hLDmeas : AEStronglyMeasurable
      (fun ω => (Z ω i - 0 * gaussianCovariance P (fun ω => Z ω i)
        (fun ω => Z ω i)) * Real.exp (0 * Z ω i - 0 ^ 2 / 2 *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) P) {bL : Ω → ℝ} (hLb : Integrable bL P) (hLbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      ‖(Z ω i - t * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) *
        Real.exp (t * Z ω i - t ^ 2 / 2 *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)‖ ≤ bL ω) (hLdiff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt
        (fun s => Real.exp (s * Z ω i - s ^ 2 / 2 *
          gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω))
        ((Z ω i - t * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) *
          Real.exp (t * Z ω i - t ^ 2 / 2 *
            gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω i)) * F (Z ω)) t) (hRmeas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable
      (fun ω => F (fun j => Z ω j + t *
        gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω i))) P) (hRderivMeas : AEStronglyMeasurable
      (fun ω => ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        D (Z ω) j) P) {bR : Ω → ℝ} (hRb : Integrable bR P) (hRbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      ‖∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
        D (fun j => Z ω j + t *
          gaussianCovariance P (fun ω' => Z ω' j) (fun ω' => Z ω' i)) j‖ ≤ bR ω) (hRdiff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt
        (fun s => F (fun j => Z ω j + s *
          gaussianCovariance P (fun ω' => Z ω' j) (fun ω' => Z ω' i)))
        (∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
          D (fun j => Z ω j + t *
            gaussianCovariance P (fun ω' => Z ω' j) (fun ω' => Z ω' i)) j) t) :
    ∫ ω, Z ω i * F (Z ω) ∂P =
      ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        ∫ ω, D (Z ω) j ∂P := by
  classical
  let c  := gaussianCovariance P (fun ω => Z ω i) fun ω => Z ω i
  let L : ℝ → Ω → ℝ := fun t ω =>
    Real.exp (t * Z ω i - t ^ 2 / 2 * c) * F (Z ω)
  let L' : ℝ → Ω → ℝ := fun t ω =>
    (Z ω i - t * c) * Real.exp (t * Z ω i - t ^ 2 / 2 * c) * F (Z ω)
  let R : ℝ → Ω → ℝ := fun t ω =>
    F fun j => Z ω j + t * gaussianCovariance P (fun ω => Z ω j) fun ω => Z ω i
  let R' : ℝ → Ω → ℝ := fun t ω =>
    ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
      D (fun j => Z ω j + t * gaussianCovariance P (fun ω => Z ω j) fun ω => Z ω i) j
  have hLmeas' : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (L t) P := by
    assumption
  have hLint' : Integrable (L 0) P := by assumption
  have hLDmeas' : AEStronglyMeasurable (L' 0) P := by assumption
  have hLbound' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε, ‖L' t ω‖ ≤ bL ω := by
    assumption
  have hLdiff' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt (L · ω) (L' t ω) t := by assumption
  have hRmeas' : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (R t) P := by
    assumption
  have hRint'  := hShiftInt 0
  have hRderivMeas' : AEStronglyMeasurable (R' 0) P := by
    simpa [R'] using hRderivMeas
  have hRbound' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε, ‖R' t ω‖ ≤ bR ω := by
    assumption
  have hRdiff' : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 ε,
      HasDerivAt (R · ω) (R' t ω) t := by assumption
  have hTilt t : ∫ ω, L t ω ∂P = ∫ ω, R t ω ∂P := by
    let a (j : ι) := if j = i then t else 0
    have hlin ω : (∑ j, a j * Z ω j) = t * Z ω i := by
      simp [a]
    have hvar : (∑ k, ∑ j, a k * gaussianCovariance P
        (fun ω => Z ω k) (fun ω => Z ω j) * a j) = t ^ 2 * c := by
      simp [a, c]
      ring
    have hshift k : (∑ j, gaussianCovariance P
        (fun ω => Z ω k) (fun ω => Z ω j) * a j) =
          t * gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω i) := by
      simp [a]
      ring
    exact (Eq.trans (by grind) (finite_gaussian_tilt_signed hF hZ a (by measurability))).trans (by
            apply integral_congr_ae
            filter_upwards [] with ω
            congr 2
            simp_all)
  have hderivEq : (∫ ω, L' 0 ω ∂P) = _ := HasDerivAt.unique ((by
      funext t
      exact hTilt t) ▸ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (Metric.ball_mem_nhds 0 hε) hLmeas' hLint' hLDmeas' hLbound' hLb hLdiff').2) (hasDerivAt_integral_of_dominated_loc_of_deriv_le
                     (Metric.ball_mem_nhds 0 hε) hRmeas' hRint' hRderivMeas' hRbound' hRb hRdiff').2
  have hLvalue : (∫ ω, L' 0 ω ∂P) = ∫ ω, Z ω i * F (Z ω) ∂P := by
    simp [L']
  have hRvalue : (∫ ω, R' 0 ω ∂P) =
      ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        ∫ ω, D (Z ω) j ∂P := by
    rw [show R' 0 = fun ω =>
        ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * D (Z ω) j by
        funext ω
        simp [R'], integral_finsetSum]
    · simp [integral_const_mul]
    · intro j hj
      exact (hDint j).const_mul _
  grind

omit hF

/-- A finite Gaussian integration-by-parts formula for a measurable test and its gradient with
exponential-linear growth. The envelope is integrable for every centered jointly Gaussian vector,
including singular ones. -/
theorem finite_gaussian_integration_by_parts_of_absExp_bound [DecidableEq ι] (G : (ι → ℝ) → ℝ) (hGmeas : Measurable G) (hDmeas : ∀ j, Measurable (fun z => D z j)) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) {M : ℝ} (hM : 0 ≤ M) (hGbound : ∀ z, ‖G z‖ ≤ M * Real.exp (∑ j, c j * |z j|)) (hDbound : ∀ z j, ‖D z j‖ ≤ M * Real.exp (∑ j, c j * |z j|)) (hGdir : ∀ (x d : ι → ℝ) t,
      HasDerivAt (fun s => G (fun j => x j + s * d j))
        (∑ j, d j * D (fun j => x j + t * d j) j) t) :
    ∫ ω, Z ω i * G (Z ω) ∂P =
      ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        ∫ ω, D (Z ω) j ∂P := by
  classical
  let var  := gaussianCovariance P (fun ω => Z ω i) fun ω => Z ω i
  let shift (j : ι) := gaussianCovariance P (fun ω => Z ω j) fun ω => Z ω i
  let baseExp (ω : Ω) := Real.exp (∑ j, c j * |Z ω j|)
  let c' (j : ι) := c j + if j = i then 1 else 0
  let enlargedExp (ω : Ω) := Real.exp (∑ j, c' j * |Z ω j|)
  have hbaseExp : Integrable baseExp P := by
    simpa [baseExp] using centeredJointlyGaussian_abs_linear_exp_integrable hZ c
  have hcov_symm j :
      gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) = shift j := by
    grind [gaussianCovariance]
  have hshiftExpBound ω t :
      Real.exp _ ≤
        _ := (Real.exp_le_exp.mpr ((show ∀ ω t,
      ∑ j, c j * |Z ω j + t * shift j| ≤
        ∑ j, c j * |Z ω j| + |t| * ∑ j, c j * |shift j| by
      intro ω t
      calc
        _ ≤ ∑ j, c j * (|Z ω j| + |t| * |shift j|) := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by simp)) (hc j)
        _ = (∑ j, c j * |Z ω j|) + |t| * ∑ j, c j * |shift j| := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          grind [Finset.mul_sum]) ω t)).trans_eq (by rw [Real.exp_add])
  have hGint : Integrable (fun ω => G (Z ω)) P := by
    apply (hbaseExp.const_mul M).mono'
    · exact hGmeas.aestronglyMeasurable.comp_aemeasurable
        (by
          apply AEMeasurable.of_eval
          intro j
          exact hZ.2.1 j)
    · filter_upwards [] with ω
      grind
  have hDint j : Integrable (fun ω => D (Z ω) j) P := by
    apply (hbaseExp.const_mul M).mono'
    · exact (hDmeas j).aestronglyMeasurable.comp_aemeasurable (by
        apply AEMeasurable.of_eval
        intro k
        exact hZ.2.1 k)
    · filter_upwards [] with ω
      grind
  have hLenv  := by
      simpa [enlargedExp, c'] using
        centeredJointlyGaussian_abs_linear_exp_integrable hZ c'
  have hLcoordenv  := by
      simpa [enlargedExp, c'] using
        centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable i hZ c'
  let tiltConst  := Real.exp (|var| / 2)
  let bL (ω : Ω) := M * tiltConst *
(|Z ω i| + |var|) * enlargedExp ω
  have hLbound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 (1 : ℝ),
      ‖(Z ω i - t * var) * Real.exp (t * Z ω i - t ^ 2 / 2 * var) * G (Z ω)‖ ≤ bL ω := by
    filter_upwards [] with ω t ht
    have ht' : |t| ≤ 1 := by
      have : |t - 0| < 1 := by assumption
      grind
    have hweight : Real.exp (t * Z ω i - t ^ 2 / 2 * var) ≤
        tiltConst * Real.exp (|Z ω i|) := (Real.exp_le_exp.mpr (by
        have htSq : t ^ 2 ≤ 1 := by
          simp_all
        calc
          _ ≤ |t| * |Z ω i| + t ^ 2 / 2 * |var| := by
            have hfirst : t * Z ω i ≤ |t| * |Z ω i| := (le_abs_self _).trans_eq (by simp)
            have hsecond : -(t ^ 2 / 2 * var) ≤ t ^ 2 / 2 * |var| := by
              have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
              calc
                _ = (t ^ 2 / 2) * (-var) := by ring
                _ ≤ (t ^ 2 / 2) * |var| :=
                  mul_le_mul_of_nonneg_left (by grind) ht2
            nlinarith
          _ ≤ |Z ω i| + |var| / 2 := by nlinarith [abs_nonneg (Z ω i), abs_nonneg var])).trans_eq (by simp [Real.exp_add, tiltConst, mul_comm])
    have hsum : ∑ j, c' j * |Z ω j| =
        (∑ j, c j * |Z ω j|) + |Z ω i| := by
      simp [c', add_mul, Finset.sum_add_distrib]
    have hlin : |Z ω i - t * var| ≤ _ + |var| := ((abs_sub _ _).trans_eq (by rw [abs_mul])).trans (by nlinarith [abs_nonneg var])
    have hGbase : ‖G (Z ω)‖ ≤ M * baseExp ω := by
      simpa [baseExp] using hGbound _
    calc
      _ = |Z ω i - t * var| *
          Real.exp (t * Z ω i - t ^ 2 / 2 * var) * ‖G (Z ω)‖ := by
            simp
      _ ≤ (|Z ω i| + |var|) *
          (tiltConst * Real.exp (|Z ω i|)) * (M * baseExp ω) := by
            gcongr
      _ = bL ω := by
            grind [Real.exp_add]
  have hLdiff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 (1 : ℝ),
      HasDerivAt
        (fun s => Real.exp (s * Z ω i - s ^ 2 / 2 * var) * G (Z ω))
        ((Z ω i - t * var) * Real.exp (t * Z ω i - t ^ 2 / 2 * var) * G (Z ω)) t := by
    filter_upwards [] with ω t ht
    have hlin : HasDerivAt (fun s : ℝ => s * Z ω i - s ^ 2 / 2 * var)
        (Z ω i - t * var) t := by
      convert ((hasDerivAt_id t).const_mul (Z ω i)).sub
        (((hasDerivAt_id t).pow 2).const_mul (var / 2)) using 1
      · ext s
        simp [id_eq]
        ring_nf
      · simp [id_eq]
        ring_nf
    convert ((Real.hasDerivAt_exp _).comp t hlin).const_mul (G (Z ω)) using 1
    · ext s
      simp
      ring
    · ring_nf
  let shiftMass  := ∑ j, c j * |shift j|
  let bR (ω : Ω) := (∑ j, |gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j)|) *
                      M * Real.exp shiftMass * baseExp ω
  exact finite_gaussian_integration_by_parts hZ i D hGmeas (hDint) (by
      intro t
      let sf  := Real.exp (|t| * ∑ j, c j * |shift j|)
      apply (hbaseExp.const_mul (M * sf)).mono' (hGmeas.aestronglyMeasurable.comp_aemeasurable (by
                      apply AEMeasurable.of_eval
                      intro j
                      exact (hZ.2.1 j).add (aemeasurable_const.mul (aemeasurable_const)) ))
      filter_upwards [] with ω
      calc
        _ ≤ M * (baseExp ω * sf) := (hGbound _).trans (by bound)
        _ = M * sf * baseExp ω := by ring) (by norm_num) (by
      filter_upwards [] with t
      exact (Real.continuous_exp.comp_aestronglyMeasurable ((hZ.2.1 i).aestronglyMeasurable.const_mul t |>.sub
                                                        (aestronglyMeasurable_const.mul_const _))).mul
        hGint.aestronglyMeasurable) (by simpa using hGint.const_mul 1) (((hZ.2.1 i).aestronglyMeasurable.mul hGint.aestronglyMeasurable).congr (ae_of_all P fun ω => by simp)) (by
      convert (((show Integrable (fun ω => |Z ω i| * enlargedExp ω) P by
          simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), enlargedExp] using
            hLcoordenv.norm).const_mul (M * tiltConst)).add
    (hLenv.const_mul (M * tiltConst * |var|))) using 1; ext ω; simp [bL]; ring) hLbound hLdiff (by
      filter_upwards [] with t
      exact hGmeas.aestronglyMeasurable.comp_aemeasurable (by
          apply AEMeasurable.of_eval
          intro j
          exact (hZ.2.1 j).add aemeasurable_const)) (by
      apply Finset.univ.aestronglyMeasurable_fun_sum
      intro j hj
      exact aestronglyMeasurable_const.mul
        ((hDmeas j).aestronglyMeasurable.comp_aemeasurable (by
          apply AEMeasurable.of_eval
          intro k
          exact hZ.2.1 k))) (hbaseExp.const_mul _) (by
      filter_upwards [] with ω t ht
      calc
        ‖∑ j, gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j) *
            D (fun j => Z ω j + t * shift j) j‖ ≤ ∑ j, |gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j)| *
            (M * (baseExp ω * Real.exp shiftMass)) := (norm_sum_le _ _).trans (by
              apply Finset.sum_le_sum
              intro j hj
              have hfactor : Real.exp (|t| * shiftMass) ≤ Real.exp shiftMass := by
                apply Real.exp_le_exp.mpr
                exact (mul_le_mul_of_nonneg_right (by simpa using (le_of_lt (by simpa [Real.dist_eq] using ht))) (Finset.sum_nonneg fun k hk => mul_nonneg (hc k) (abs_nonneg _))).trans_eq (by ring)
              calc
                _ ≤ |gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j)| *
                      (M * (baseExp ω * Real.exp shiftMass)) := Eq.trans_le (by rw [norm_mul, Real.norm_eq_abs]) (mul_le_mul_of_nonneg_left (by
                  calc
                    _ ≤ M * (baseExp ω * Real.exp (|t| * shiftMass)) := (hDbound (fun k => Z ω k + t * shift k) j).trans (mul_le_mul_of_nonneg_left (hshiftExpBound ω t) hM)
                    _ ≤ M * (baseExp ω * Real.exp shiftMass) := by gcongr) (abs_nonneg _))
                _ = |gaussianCovariance P (fun ω' => Z ω' i) (fun ω' => Z ω' j)| *
                      (M * (baseExp ω * Real.exp shiftMass)) := by ring)
        _ = (∑ j, |gaussianCovariance P (fun ω' => Z ω' i)
              (fun ω' => Z ω' j)|) * (M * (baseExp ω * Real.exp shiftMass)) := by
          rw [← Finset.sum_mul]
        _ = bR ω := by
          ring) (by
      simp_all [shift])

end DOZZ.Proofs
