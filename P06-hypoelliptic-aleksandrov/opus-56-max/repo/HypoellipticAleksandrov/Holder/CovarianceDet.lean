module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal MatrixOrder BigOperators

namespace KineticAleksandrovChallenge

/-- Outside the covariance strip the source cutoff kills the entire formula. -/
theorem gaussianBarrier_eq_formula {d : ℕ} (lam Lam H h L ell tminus sblock : ℝ)
    (x v : ℝ → Vec d) (P : KineticPoint d) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v P =
      gaussianFormula gaussianCutoff lam Lam H h L ell tminus sblock x v P := by
  unfold gaussianBarrier
  split_ifs with hs
  · rfl
  · unfold gaussianFormula
    dsimp only
    -- The barrier cutoff vanishes throughout the left cutoff region.
    have barrierCutoff_zero : gaussianCutoff ((P.time - tminus - sblock) / h) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [barrierCutoff_zero, mul_zero, zero_mul]

/-- In the terminal half-height ellipsoid the Gaussian dominates the source block height. -/
theorem gaussianBarrier_terminal_lower {d : ℕ} {lam h : ℝ}
    (hh : 0 < h) (Lam H L ell tminus sblock : ℝ) (hell : 0 ≤ ell)
    (hXi : 0 ≤ Xi d lam Lam H h) (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hs : 0 ≤ P.time - tminus - sblock) (ht : P.time - tminus - sblock ≤ h)
    (hq : qform lam h (P.time - tminus - sblock)
      (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2) :
    ell * barrierCb L ≤ gaussianBarrier lam Lam H h L ell tminus sblock x v P := by
  rw [gaussianBarrier_eq_formula]
  dsimp only [gaussianFormula]
  rw [barrierCutoff_one (div_nonneg hs hh.le), mul_one]
  apply mul_le_mul_of_nonneg_left _ hell
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  nlinarith

open Matrix in
/-- The two-dimensional Sylvester test, stated in literal scalar block coordinates. -/
theorem posDef_two_of_det {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) :
    (!![a, c; c, b]).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    simp [dotProduct, mulVec]
    rcases hn with h0 | h1
    · by_cases h1 : x 1 = 0
      · simp [h1, zero_mul]
        nlinarith [sq_pos_of_ne_zero h0]
      · have hp := mul_pos hdet (sq_pos_of_ne_zero h1)
        nlinarith [sq_nonneg (a * x 0 + c * x 1)]
    · have hp := mul_pos hdet (sq_pos_of_ne_zero h1)
      nlinarith [sq_nonneg (a * x 0 + c * x 1)]

open Matrix in
/-- The dimensionless covariance is positive definite on the entire closed cutoff strip. -/
theorem posDef_ghat {lam theta : ℝ} (hlam : 0 < lam)
    (ht : -(1 / 128) ≤ theta) : (ghat lam theta).PosDef := by
  have hbase : 0 < (1 + theta ^ 2) / 64 + theta ^ 3 / 3 := by
    nlinarith
  have hdet : 0 < 1 / 4096 + theta / 64 + theta ^ 3 / 192 + theta ^ 4 / 12 := by
    nlinarith
  apply posDef_two_of_det
  · nlinarith
  · have hp := mul_pos (sq_pos_of_pos hlam) hdet
    grind

open Matrix in
/-- Evaluation of a symmetric scalar block matrix on native Euclidean position and velocity. -/
def blockQuadratic {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (y V : Vec d) : ℝ :=
  M 0 0 * vecDot y y + 2 * M 0 1 * vecDot y V + M 1 1 * vecDot V V

/-- Bilinearity of the explicit native Euclidean dot product under scalar multiplication. -/
theorem vecDot_smul_smul {d : ℕ} (a b : ℝ) (y V : Vec d) :
    vecDot (a • y) (b • V) = a * b * vecDot y V := by
  unfold vecDot
  simp
  rw [Finset.mul_sum]
  grind

open Matrix in
/-- The source quadratic is exactly the dimensionless inverse quadratic at scaled coordinates. -/
theorem qform_eq_dimensionless {d : ℕ} (lam : ℝ) {h : ℝ} (hh : 0 < h)
    (sigma : ℝ) (y V : Vec d) :
    qform lam h sigma y V = blockQuadratic (ghat lam (sigma / h))⁻¹
      ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V) := by
  unfold qform gramian
  have covarianceDilation_inv : (covarianceDilation h)⁻¹ =
        !![(h ^ (3 / 2 : ℝ))⁻¹, 0; 0, (h ^ (1 / 2 : ℝ))⁻¹] := by
    have h1 := (Real.rpow_pos_of_pos hh (2⁻¹)).ne'
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covarianceDilation, Matrix.smul_apply, (Real.rpow_pos_of_pos hh (3 / 2)).ne']
    grind
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, covarianceDilation_inv]
  unfold blockQuadratic
  rw [vecDot_smul_smul, vecDot_smul_smul, vecDot_smul_smul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
  ring

open Matrix in
/-- Ellipticity is a scalar factor in the dimensionless covariance. -/
theorem ghat_smul (lam theta : ℝ) : ghat lam theta = lam • ghat 1 theta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ghat] <;> ring

open Matrix in
/-- Nonnegative scalar multiplication preserves Loewner order. -/
theorem covariance_smul_le {A B : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h : A ≤ B) (hc : 0 ≤ c) : c • A ≤ c • B := by
  apply Matrix.le_iff.mpr
  rw [← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

open Matrix in
/-- Block evaluation is the sum of its literal two-dimensional coordinate evaluations. -/
theorem blockQuadratic_eq_sum {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.IsSymm) (y V : Vec d) :
    blockQuadratic M y V = ∑ i, dotProduct ![y i, V i] (M.mulVec ![y i, V i]) := by
  unfold blockQuadratic vecDot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [dotProduct, Matrix.mulVec, Matrix.cons_val_fin_one, (hM.apply 0 1)]
  ring

open Matrix in
/-- Scalar block Loewner order gives the actual native Euclidean quadratic order. -/
theorem blockQuadratic_mono {d : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A ≤ B) (y V : Vec d) :
    blockQuadratic A y V ≤ blockQuadratic B y V := by
  rw [blockQuadratic_eq_sum A hA, blockQuadratic_eq_sum B hB]
  apply Finset.sum_le_sum
  intro i _
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg ![y i, V i]
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hp
  exact sub_nonneg.mp hp

open Matrix in
/-- Inversion reverses the exact scalar block Loewner order on the definite cone. -/
theorem covariance_inv_antitone {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let X := B⁻¹ - A⁻¹
  have hX : Xᴴ = X := by
    rw [Matrix.conjTranspose_sub, hB.inv.isHermitian, hA.inv.isHermitian]
  have hp := (hA.posSemidef.conjTranspose_mul_mul_same X).add
    ((Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same B⁻¹)
  rw [hX, hB.inv.isHermitian] at hp
  have ha := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have he : X * A * X + B⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    simp [X, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.mul_nonsing_inv A ha,
      Matrix.nonsing_inv_mul_cancel_left A _ ha, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
      Matrix.mul_one]
    abel_nf
  exact Matrix.le_iff.mpr (he ▸ hp)

open Matrix in
/-- Native block evaluation commutes with scalar multiplication. -/
theorem blockQuadratic_smul {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : ℝ) (y V : Vec d) : blockQuadratic (c • M) y V = c * blockQuadratic M y V := by
  unfold blockQuadratic
  simp
  ring

open Matrix in
/-- Evaluation of the identity is the sum of the two native squared Euclidean norms. -/
theorem blockQuadratic_one {d : ℕ} (y V : Vec d) :
    blockQuadratic 1 y V =
      vecNormSq y + vecNormSq V := by
  simp [blockQuadratic, vecNormSq]

open Matrix in
/-- Scalar multiplication of a definite block inverse has the expected reciprocal factor. -/
theorem covariance_inv_smul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let u := Units.mk0 c hc.ne'
  have hu : (u : ℝ) = c := rfl
  simpa [Units.smul_def, hu] using Matrix.inv_smul' M u (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

open Matrix in
/-- Multiplying the inverse of a positive scalar identity cancels that scalar. -/
theorem covariance_scalar_one_inv {c : ℝ} (hc : 0 < c) :
    (c • 1)⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa using covariance_inv_smul Matrix.PosDef.one hc

/-- Cancelling a positive spatial scale preserves the Euclidean endpoint allowance. -/
theorem endpoint_scaled_norm_le {d : ℕ} {a C : ℝ} (ha : 0 < a)
    (y : Vec d) (hy : vecEuclideanNorm y ≤ C * a) :
    vecEuclideanNorm (a⁻¹ • y) ≤ C := by
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha)]
  exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)).trans_eq (by field_simp)

/-- The source one-eighth endpoint allowance gives q_h at most L squared over two. -/
theorem qform_endpoint_half {d : ℕ} {lam h L : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hL : 0 ≤ L) (y V : Vec d)
    (hy : vecEuclideanNorm y ≤ (L * Real.sqrt lam / 8) * h ^ (3 / 2 : ℝ))
    (hV : vecEuclideanNorm V ≤ (L * Real.sqrt lam / 8) * Real.sqrt h) :
    qform lam h h y V ≤ L ^ 2 / 2 := by
  let C := L * Real.sqrt lam / 8
  have hC : 0 ≤ C := by positivity
  have hV' := endpoint_scaled_norm_le (Real.sqrt_pos.mpr hh) V hV
  rw [Real.sqrt_eq_rpow] at hV'
  have hysq := (sq_le_sq₀ (vecEuclideanNorm_nonneg _) hC).mpr (endpoint_scaled_norm_le (Real.rpow_pos_of_pos hh (3 / 2)) y hy)
  have hVsq := (sq_le_sq₀ (vecEuclideanNorm_nonneg _) hC).mpr hV'
  rw [vecEuclideanNorm_sq] at hysq hVsq
  have hn : vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
      vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V) ≤ 2 * C ^ 2 := by
    linarith
  have qform_endpoint_upper : qform lam h h y V ≤ (16 / lam) *
        (vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
          vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V)) := by
    rw [qform_eq_dimensionless lam hh, div_self hh.ne']
    have he := by
      have hscalar : ((lam / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
      -- At one full block, covariance dominates the source constant lambda/16.
      have ghat_one_lower : (lam / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ ghat lam 1 := by
        have hunit : (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ ghat 1 1 := by
          apply Matrix.le_iff.mpr
          have hp := posDef_two_of_det
            (a := (29 / 96 : ℝ)) (b := (61 / 64 : ℝ)) (c := (33 / 64 : ℝ))
            (by norm_num) (by norm_num)
          convert hp.posSemidef using 1
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num [ghat, Matrix.sub_apply, Matrix.smul_apply]
        have h := covariance_smul_le hunit hlam.le
        rw [ghat_smul lam 1]
        simpa only [smul_smul, div_eq_mul_inv, one_mul] using h
      have hi := covariance_inv_antitone hscalar (posDef_ghat hlam (by norm_num)) (ghat_one_lower)
      have he := blockQuadratic_mono (posDef_ghat hlam (by norm_num)).inv.isHermitian.isSymm hscalar.inv.isHermitian.isSymm hi ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V)
      rwa [covariance_scalar_one_inv (by positivity), blockQuadratic_smul, blockQuadratic_one] at he
    simp_all
  apply (qform_endpoint_upper).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
  rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
  field_simp
  linarith

/-- The closure has precisely the weak time and Euclidean radius bounds needed for blocks. -/
theorem closure_backwardCylinder_bounds {d : ℕ} (P₀ : KineticPoint d) {R : ℝ}
    (hR : 0 < R) :
    closure (backwardCylinder P₀ R) ⊆
      {P | P₀.time - R ^ 2 ≤ P.time ∧ P.time ≤ P₀.time ∧
        vecEuclideanNorm (P.velocity - P₀.velocity) ≤ R ∧
        vecEuclideanNorm (relativePosition P₀ P) ≤ R ^ 3} := by
  have hx : Continuous (relativePosition P₀) := by
    unfold relativePosition
    exact (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have hv : Continuous (fun P : KineticPoint d => P.velocity - P₀.velocity) :=
    continuous_velocity.sub continuous_const
  apply closure_minimal
  · intro P hP
    refine ⟨hP.1.le, hP.2.1.le, ?_, ?_⟩
    · exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hP.2.2.1).le
    · have he := (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mp hP.2.2.2
      simpa only [sub_zero] using he.le
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (continuous_vecEuclideanNorm.comp hv) continuous_const).inter
          (isClosed_le (continuous_vecEuclideanNorm.comp hx) continuous_const)))

/-- The block radius has its literal source time scale. -/
theorem propagation_block_radius_sq {h W : ℝ} (hh : 0 ≤ h) :
    (W * Real.sqrt h) ^ 2 = W ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh]

/-- The tangent-line position error has exactly the source coefficient one half. -/
theorem skeleton_position_remainder_le {d : ℕ} {x v : ℝ → Vec d} {H : ℝ}
    (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (s b : ℝ) (hsb : s ≤ b) :
    vecEuclideanNorm (x s - x b - (s - b) • v b) ≤ H * (b - s) ^ 2 / 2 := by
  have hsk : IsSkeleton x v H s b :=
    ⟨hv.continuousOn, fun t _ => (hkin t).hasDerivWithinAt, fun t _ r _ => hLip t r⟩
  have hpos := hsk.position_eq_integral (⟨hsb, le_rfl⟩)
  have hint : IntervalIntegrable (fun t => v t - v b) volume s b :=
    (hv.intervalIntegrable s b).sub intervalIntegrable_const
  have hI : (∫ t in s..b, v t - v b) = x b - x s - (b - s) • v b := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable s b) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp_all
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he := e.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change (∫ t in s..b, e (v t - v b)) = e (∫ t in s..b, v t - v b) at he
  have hc2 : Continuous (fun t => H * (b - t)) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) hsb ((e.continuous.comp (hv.sub continuous_const)).norm.intervalIntegrable s b)
    (hc2.intervalIntegrable s b) (fun t ht => by
      change ‖(v t - v b).toHilbertVec‖ ≤ H * (b - t)
      rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
      have h := hLip t b
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
      simpa using h)
  have hid : IntervalIntegrable (fun t : ℝ => t) volume s b :=
    continuous_id.intervalIntegrable s b
  have hi : (∫ t in s..b, H * (b - t)) = H * (b - s) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      integral_id]
    simp
    ring
  have hb := (intervalIntegral.norm_integral_le_integral_norm
    (f := fun t => e (v t - v b)) hsb).trans (hm.trans_eq hi)
  rw [he] at hb
  have hneg : x s - x b - (s - b) • v b = -(x b - x s - (b - s) • v b) := by
    ext i
    simp
    ring
  rw [hneg, vecEuclideanNorm_neg, ← hI, Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  exact hb

/-- The source block closure lies in the path tube with halved position and velocity radii. -/
theorem propagation_block_containment {d : ℕ} {lam Lam H T0 T1 kx kv h : ℝ} (hH : 0 ≤ H) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (tminus sblock TP : ℝ) (hsblock : 0 ≤ sblock) (hblock : sblock + h ≤ TP) {x v : ℝ → Vec d} (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t) (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|):
    closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)) ⊆
      corridor tminus (-T0) TP (kx / 2) (kv / 2) x v := by
  let W := barrierW d lam Lam H T1
  let b := sblock + h
  let R := W * Real.sqrt h
  let P₀ : KineticPoint d := ⟨tminus + sblock + h, x b, v b⟩
  have hW : 0 < W := lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)
  have hR := mul_pos hW (Real.sqrt_pos.mpr hh)
  have htime := propagation_step_time hH hh hhstar
  have hhT1 : h ≤ T1 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hhT1
  have hhalf : h ≤ Real.sqrt T1 * Real.sqrt h := by
    calc
      h = Real.sqrt h * Real.sqrt h := by grind
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg h)
  have hpower : h ^ 2 = h ^ (3 / 2 : ℝ) * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
    norm_num
  have hthree : h ^ 2 ≤ Real.sqrt T1 * h ^ (3 / 2 : ℝ) := by
    rw [hpower]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hh.le _)
  intro P hP
  let s := P.time - tminus
  obtain ⟨htlo, htup, hvel, hpos⟩ := closure_backwardCylinder_bounds P₀ hR hP
  have hdelta : 0 ≤ b - s ∧ b - s ≤ W ^ 2 * h := by
    rw [propagation_block_radius_sq hh.le] at htlo
    constructor <;> linarith only [htlo, htup]
  have hs : s ∈ Icc (-T0) TP := by
    grind
  have hvelEq : P.velocity - v s = (P.velocity - v b) + (v b - v s) := by abel
  have hvelPath := hLip b s
  rw [abs_of_nonneg hdelta.1] at hvelPath
  have hvelTotal : vecEuclideanNorm (P.velocity - v s) ≤ R + H * (b - s) := by
    rw [hvelEq]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add hvel hvelPath)
  have hvelTube : vecEuclideanNorm (P.velocity - v s) ≤
      velocityTubeConstant d lam Lam H T1 * Real.sqrt h := by
    calc
      _ ≤ R + H * (W ^ 2 * h) := hvelTotal.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta.2 hH))
      _ ≤ R + (H * W ^ 2) * (Real.sqrt T1 * Real.sqrt h) := by
        apply add_le_add le_rfl
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hhalf
          (mul_nonneg hH (sq_nonneg W))
      _ = _ := by dsimp only [velocityTubeConstant]; ring
  have hposEq : P.position - x s = relativePosition P₀ P +
      (-(x s - x b - (s - b) • v b)) := by
    ext i
    simp [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hposTotal : vecEuclideanNorm (P.position - x s) ≤ R ^ 3 + H * (b - s) ^ 2 / 2 := by
    rw [hposEq]
    exact (vecEuclideanNorm_add_le _ _).trans
      (add_le_add hpos (by simpa only [vecEuclideanNorm_neg] using skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1)))
  have hposTube : vecEuclideanNorm (P.position - x s) ≤
      positionTubeConstant d lam Lam H T1 * h ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ R ^ 3 + H * (W ^ 2 * h) ^ 2 / 2 := hposTotal.trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hdelta.1 (mul_nonneg (sq_nonneg W) hh.le)).mpr hdelta.2) hH) (by norm_num)))
      _ = W ^ 3 * h ^ (3 / 2 : ℝ) + (H * W ^ 4 / 2) * h ^ 2 := by
        rw [propagation_block_radius_cube hh.le]
        ring
      _ ≤ _ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hthree (by positivity))
      _ = _ := by dsimp only [W, positionTubeConstant]; ring
  -- The source velocity step restriction gives the half-radius containment bound.
  -- The source position step restriction gives the half-radius containment bound.
  exact ⟨hs, hposTube.trans (by
      have hc := (tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH).2
      have hratio : 0 < kx / (2 * positionTubeConstant d lam Lam H T1) := by positivity
      -- The source step is at most its position restriction.
      have hb := Real.rpow_le_rpow hh.le
        (hhstar.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      rw [← Real.rpow_mul hratio.le] at hb
      norm_num only [Real.rpow_one] at hb
      calc
        _ ≤ positionTubeConstant d lam Lam H T1 *
            (kx / (2 * positionTubeConstant d lam Lam H T1)) :=
          mul_le_mul_of_nonneg_left hb hc.le
        _ = _ := by field_simp),
    hvelTube.trans (by
        have hc := (tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH).1
        -- The source step is at most its velocity restriction.
        have hb := Real.sqrt_le_sqrt
          (hhstar.trans ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)] at hb
        calc
          _ ≤ velocityTubeConstant d lam Lam H T1 *
              (kv / (2 * velocityTubeConstant d lam Lam H T1)) :=
            mul_le_mul_of_nonneg_left hb hc.le
          _ = _ := by field_simp)⟩

/-- The barrier cutoff has values in the closed unit interval. -/
theorem gaussianCutoff_bounds (theta : ℝ) : 0 ≤ gaussianCutoff theta ∧ gaussianCutoff theta ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Positivity of the whole-carrier barrier forces the definite strip and the source q bound. -/
theorem gaussianBarrier_pos_quadratic {d : ℕ} {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hell : 0 ≤ ell)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hpos : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P) :
    -(h / 128) < P.time - tminus - sblock ∧
      qform lam h (P.time - tminus - sblock)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) <
        (513 / 512) * L ^ 2 := by
  let sigma := P.time - tminus - sblock
  have hs : -(1 / 128) < sigma / h := by
    by_contra hn
    unfold gaussianBarrier at hpos
    grind
  have hs' : -(h / 128) < sigma := by
    have he := (lt_div_iff₀ hh).mp hs
    linarith
  have hXi : 0 ≤ Xi d lam Lam H h := Xi_nonneg d hlam hLam hh
  rw [gaussianBarrier_eq_formula] at hpos
  have hexp := Real.exp_lt_exp.mp (sub_pos.mp (pos_of_mul_pos_right hpos (mul_nonneg hell (gaussianCutoff_bounds (sigma / h)).1)))
  have hm := mul_le_mul_of_nonneg_left hs'.le hXi
  constructor
  · linarith
  linarith

open Matrix in
/-- Positive definiteness of the physical covariance on its actual cutoff domain. -/
theorem posDef_gramian {lam h s : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ s) : (gramian lam h s).PosDef := by
  have hstrip : -(1 / 128) ≤ s / h := by
    apply (le_div_iff₀ hh).mpr
    linarith
  have hD : (covarianceDilation h)ᴴ = covarianceDilation h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covarianceDilation, Matrix.conjTranspose]
  have hdet : (covarianceDilation h).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [covarianceDilation, ne_of_gt (Real.rpow_pos_of_pos hh _)]
  have hpos := (posDef_ghat hlam hstrip).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_det_ne_zero hdet)
  aesop

open Matrix in
/-- The actual physical covariance quadratic is nonnegative on the source cutoff strip. -/
theorem qform_nonneg {d : ℕ} {lam h sigma : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (hs : -(h / 128) ≤ sigma) (y V : Vec d) : 0 ≤ qform lam h sigma y V := by
  show 0 ≤ blockQuadratic ((gramian lam h sigma)⁻¹) y V
  rw [blockQuadratic_eq_sum ((gramian lam h sigma)⁻¹) (posDef_gramian hlam hh hs).inv.posSemidef.isHermitian.isSymm]
  exact Finset.sum_nonneg fun i _ => by
    simpa using (posDef_gramian hlam hh hs).inv.posSemidef.dotProduct_mulVec_nonneg ![y i, V i]

/-- Before the block starts its positive Gaussian height is at most the source loss factor. -/
theorem gaussianBarrier_initial_upper {d : ℕ} {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hell : 0 ≤ ell) (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4) (x v : ℝ → Vec d) (P : KineticPoint d):
    gaussianBarrier lam Lam H h L ell tminus sblock x v P ≤
      ell * Real.exp (L ^ 2 / 512) := by
  by_cases hp : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P
  · have hs := (gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
      hLam hell hbudget x v P hp).1
    have hq := qform_nonneg hlam hh hs.le
      (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))
    have htime := mul_le_mul_of_nonneg_left hs.le (Xi_nonneg d (H := H) hlam hLam hh)
    have hexp : Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
        qform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ≤
        Real.exp (L ^ 2 / 512) := by
      apply Real.exp_le_exp.mpr
      linarith
    rw [gaussianBarrier_eq_formula]
    dsimp only [gaussianFormula]
    have hc := gaussianCutoff_bounds ((P.time - tminus - sblock) / h)
    have hg : 0 ≤ Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
        qform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) -
        Real.exp (-L ^ 2) := by
      rw [gaussianBarrier_eq_formula] at hp
      exact (pos_of_mul_pos_right hp (mul_nonneg hell hc.1)).le
    calc
      _ ≤ ell * (Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
          qform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) -
          Real.exp (-L ^ 2)) := by
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 hell) hg]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          ((sub_le_self _ (Real.exp_pos _).le).trans hexp) hell
  · exact (le_of_not_gt hp).trans (mul_nonneg hell (Real.exp_pos _).le)

open Matrix in
/-- Symmetric diagonal dominance implies positive semidefiniteness in scalar block coordinates. -/
theorem posSemidef_two_of_diagonal {a b c : ℝ} (ha : |c| ≤ a) (hb : |c| ≤ b) :
    (!![a, c; c, b]).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x
    simp [dotProduct]
    have h0 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x 0))
    have h1 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (x 1))
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc] at h0 h1
      have h2 := mul_nonneg hc (sq_nonneg (x 0 + x 1))
      nlinarith
    · rw [abs_of_nonpos hc] at h0 h1
      have h2 := mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (x 0 - x 1))
      nlinarith

open Matrix in
/-- Upper covariance bound uniform in the ellipticity parameter. -/
theorem ghat_upper {lam theta : ℝ} (hlam : 0 < lam) (ht : |theta| ≤ 1) :
    ghat lam theta ≤ (2 * lam) • 1 := by
  have ghat_unit_upper : ghat 1 theta ≤ (2 : ℝ) • 1 := by
    have ht0 := (abs_le.mp ht).1
    have ht1 := (abs_le.mp ht).2
    have hsq : theta ^ 2 ≤ 1 := by nlinarith
    have hcube : theta ^ 3 ≤ 1 := by
      nlinarith
    have hc : |theta / 64 + theta ^ 2 / 2| ≤ 33 / 64 := by
      rw [abs_le]
      constructor <;> nlinarith
    have ha : |-(theta / 64 + theta ^ 2 / 2)| ≤
        2 - ((1 + theta ^ 2) / 64 + theta ^ 3 / 3) := by
      grind
    have hb : |-(theta / 64 + theta ^ 2 / 2)| ≤ 2 - (1 / 64 + theta) := by
      grind
    apply Matrix.le_iff.mpr
    convert posSemidef_two_of_diagonal ha hb using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ghat, Matrix.sub_apply]
    all_goals ring
  simpa [← ghat_smul, smul_smul, mul_comm lam 2] using covariance_smul_le (ghat_unit_upper) hlam.le

open Matrix in
/-- A positive scalar covariance upper bound gives the exact inverse quadratic lower bound. -/
theorem blockQuadratic_inv_lower {d : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c)
    (hu : M ≤ c • 1) (y V : Vec d) :
    vecNormSq y + vecNormSq V ≤ c * blockQuadratic M⁻¹ y V := by
  have hscalar : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have he := blockQuadratic_mono (hscalar.inv.isHermitian.isSymm)
    (hM.inv.isHermitian.isSymm) (covariance_inv_antitone hM hscalar hu) y V
  rw [covariance_scalar_one_inv hc, blockQuadratic_smul, blockQuadratic_one] at he
  simpa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using mul_le_mul_of_nonneg_left he hc.le

/-- Undoing a positive scalar scaling preserves the native Euclidean radius bound exactly. -/
theorem vecEuclideanNorm_le_of_scaled {d : ℕ} {a C : ℝ} (ha : 0 < a)
    (y : Vec d) (h : vecEuclideanNorm (a⁻¹ • y) ≤ C) :
    vecEuclideanNorm y ≤ C * a := by
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha)] at h
  simpa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_comm a C] using mul_le_mul_of_nonneg_left h ha.le

/-- Both native Euclidean coordinates obey the exact source positivity-set radii. -/
theorem gaussianBarrier_positive_set {d : ℕ} {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hell : 0 ≤ ell) (hL : 0 ≤ L)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hs1 : P.time - tminus - sblock ≤ h)
    (hpos : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P) :
    vecEuclideanNorm (P.position - x (P.time - tminus)) ≤
      (3 / 2) * L * Real.sqrt lam * h ^ (3 / 2 : ℝ) ∧
    vecEuclideanNorm (P.velocity - v (P.time - tminus)) ≤
      (3 / 2) * L * Real.sqrt lam * Real.sqrt h := by
  obtain ⟨hs0, hq⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
    hLam hell hbudget x v P hpos
  have ht0 : -(1 / 128) < (P.time - tminus - sblock) / h := by
    apply (lt_div_iff₀ hh).mpr
    linarith
  -- The covariance upper bound turns the source q bound into both scaled Euclidean bounds.
  obtain ⟨hy, hV⟩ : vecEuclideanNorm ((h ^ (3 / 2 : ℝ))⁻¹ • (P.position - x (P.time - tminus))) ≤ (3 / 2) * L * Real.sqrt lam ∧
        vecEuclideanNorm ((h ^ (1 / 2 : ℝ))⁻¹ • (P.velocity - v (P.time - tminus))) ≤ (3 / 2) * L * Real.sqrt lam := by
    let Y := (h ^ (3 / 2 : ℝ))⁻¹ • (P.position - x (P.time - tminus))
    let U := (h ^ (1 / 2 : ℝ))⁻¹ • (P.velocity - v (P.time - tminus))
    let C := (3 / 2) * L * Real.sqrt lam
    have hC : 0 ≤ C := by positivity
    have hupper : vecNormSq Y + vecNormSq U ≤ C ^ 2 := by
      have qform_scaled_normSq_le : vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • (P.position - x (P.time - tminus))) +
            vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • (P.velocity - v (P.time - tminus))) ≤ 2 * lam * qform lam h (P.time - tminus - sblock) (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) := by
        have hstrip : -(1 / 128) ≤ (P.time - tminus - sblock) / h := by
          apply (le_div_iff₀ hh).mpr
          linarith
        rw [qform_eq_dimensionless lam hh]
        exact blockQuadratic_inv_lower (posDef_ghat hlam hstrip) (mul_pos (by norm_num) hlam)
          (ghat_upper hlam (abs_le.mpr ⟨by linarith, (div_le_one hh).mpr hs1⟩)) _ _
      apply (qform_scaled_normSq_le).trans ((mul_le_mul_of_nonneg_left hq.le (by positivity)).trans ?_)
      rw [mul_pow, Real.sq_sqrt hlam.le]
      nlinarith only [mul_nonneg hlam.le (sq_nonneg L)]
    constructor
    · apply (sq_le_sq₀ (vecEuclideanNorm_nonneg Y) hC).mp
      rw [vecEuclideanNorm_sq]
      linarith only [hupper, vecNormSq_nonneg U]
    · apply (sq_le_sq₀ (vecEuclideanNorm_nonneg U) hC).mp
      rw [vecEuclideanNorm_sq]
      linarith only [hupper, vecNormSq_nonneg Y]
  constructor
  · exact vecEuclideanNorm_le_of_scaled (Real.rpow_pos_of_pos hh _)
      (P.position - x (P.time - tminus)) hy
  · have he := vecEuclideanNorm_le_of_scaled (Real.rpow_pos_of_pos hh _)
      (P.velocity - v (P.time - tminus)) hV
    rwa [← Real.sqrt_eq_rpow] at he

/-- The positive set of the Gaussian barrier stays in the kinetic ball around the nearby skeleton
point at time `b`. -/
theorem gaussianBarrier_pos_mem_ball {d : ℕ} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h)
    (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    {tminus sblock b t₀ : ℝ} {x v : ℝ → Vec d} (hv : Continuous v)
    (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    {P : KineticPoint d} (hs1 : P.time - tminus - sblock ≤ h)
    (hdelta : 0 ≤ b - (P.time - tminus) ∧ b - (P.time - tminus) ≤ 2 * h) (ht₀ : t₀ = tminus + b)
    (hp : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1) ell tminus sblock x v P) :
    P.velocity ∈ euclideanBall (v b) (barrierW d lam Lam H T1 * Real.sqrt h) ∧
      relativePosition ⟨t₀, x b, v b⟩ P ∈
        euclideanBall 0 ((barrierW d lam Lam H T1 * Real.sqrt h) ^ 3) := by
  let W := barrierW d lam Lam H T1
  let C := (3 / 2) * barrierL d lam Lam H T1 * Real.sqrt lam
  let s := P.time - tminus
  have hW2 : 2 ≤ W := two_le_barrierW hH
  have hW : 0 < W := by linarith only [hW2]
  have hR := mul_pos hW (Real.sqrt_pos.mpr hh)
  obtain ⟨hy, hV⟩ := gaussianBarrier_positive_set hlam hh Lam H _ ell tminus sblock
    hLam hell (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P hs1 hp
  replace hV : vecEuclideanNorm (P.velocity - v s) ≤ C * Real.sqrt h := hV
  replace hy : vecEuclideanNorm (P.position - x s) ≤ C * h ^ (3 / 2 : ℝ) := hy
  replace hdelta : 0 ≤ b - s ∧ b - s ≤ 2 * h := hdelta
  have hhT1 : h ≤ T1 := by linarith only [(propagation_step_time hH hh hhstar).2, hT1, hh]
  have hhalf : h ≤ Real.sqrt T1 * Real.sqrt h := by
    nlinarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhT1) (Real.sqrt_nonneg h),
      Real.sq_sqrt hh.le]
  have hthree : h ^ 2 ≤ Real.sqrt T1 * h ^ (3 / 2 : ℝ) := by
    have he : h ^ 2 = h ^ (3 / 2 : ℝ) * Real.sqrt h := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
      norm_num
    rw [he]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hhT1) (Real.rpow_nonneg hh.le _)
  have hpathv := hLip s b
  rw [abs_sub_comm, abs_of_nonneg hdelta.1] at hpathv
  have hvbound : vecEuclideanNorm (P.velocity - v b) ≤
      (C + 2 * H * Real.sqrt T1) * Real.sqrt h := by
    rw [← sub_add_sub_cancel _ (v s)]
    apply (vecEuclideanNorm_add_le _ _).trans
    nlinarith only [hV, hpathv, mul_le_mul_of_nonneg_left hdelta.2 hH, mul_le_mul_of_nonneg_left hhalf hH]
  have hrel : relativePosition ⟨t₀, x b, v b⟩ P = (P.position - x s) +
      (x s - x b - (s - b) • v b) := by
    ext i
    simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht₀, s]
    ring
  have hxb : vecEuclideanNorm (relativePosition ⟨t₀, x b, v b⟩ P) ≤
      (C + 2 * H * Real.sqrt T1) * h ^ (3 / 2 : ℝ) := by
    rw [hrel]
    apply (vecEuclideanNorm_add_le _ _).trans
    nlinarith only [hy, skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdelta.1 hdelta.2 2) hH,
      mul_le_mul_of_nonneg_left hthree hH]
  have hCW : C + 2 * H * Real.sqrt T1 < W := by dsimp only [C, W, barrierW]; linarith
  have hcube : W ≤ W ^ 3 := le_self_pow₀ (by linarith only [hW2]) (by norm_num)
  constructor
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    exact hvbound.trans_lt (mul_lt_mul_of_pos_right hCW (Real.sqrt_pos.mpr hh))
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
    rw [sub_zero, propagation_block_radius_cube hh.le]
    exact hxb.trans_lt (mul_lt_mul_of_pos_right (hCW.trans_le hcube)
      (Real.rpow_pos_of_pos hh _))

/-- The Gaussian is nonpositive on the entire kinetic boundary of a source block. -/
theorem gaussianBarrier_nonpos_boundary {d : ℕ} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h)
    (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (tminus sblock : ℝ) {x v : ℝ → Vec d} (hv : Continuous v)
    (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (P : KineticPoint d)
    (hP : P ∈ kineticBoundary
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)) :
    gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      ell tminus sblock x v P ≤ 0 := by
  by_contra hn
  have hp := lt_of_not_ge hn
  obtain ⟨hc, hb⟩ := mem_kineticBoundary_iff.mp hP
  -- Positivity puts the Gaussian strictly inside the velocity and position block faces.
  have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  have ht := (closure_backwardCylinder_bounds _ (mul_pos (by linarith only [hW])
    (Real.sqrt_pos.mpr hh)) hc).2.1
  have hs0 := (gaussianBarrier_pos_quadratic hlam hh Lam H (barrierL d lam Lam H T1) ell tminus sblock
    hLam hell (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P hp).1
  obtain ⟨hvball, hxball⟩ := gaussianBarrier_pos_mem_ball hd hlam hLam hH hT0 hT1 hh hhstar hell
    (b := sblock + h) hv hkin hLip (by linarith only [ht]) (by constructor <;> linarith only [ht, hs0, hh])
    (add_assoc tminus sblock h) hp
  rcases hb with ht | hvface | ⟨hxface, _⟩
  · rw [propagation_block_radius_sq hh.le] at ht
    nlinarith only [ht, hs0, hh, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hW 2) hh.le]
  · exact (ne_of_lt hvball) hvface
  · exact (ne_of_lt hxball) hxface

open Matrix in
/-- The ambient raw-coordinate form `(σ, (y, z)) ↦ u ⟨σ, y, z⟩` of a function on
kinetic points. -/
def rawLift {n : ℕ} (u : KineticPoint n → ℝ) :
    ℝ × (Vec n × Vec n) → ℝ :=
  fun q => u ⟨q.1, q.2.1, q.2.2⟩

/-- The internally chosen barrier cutoff is infinitely differentiable. -/
theorem contDiff_barrierCutoff : ContDiff ℝ (⊤ : ℕ∞) gaussianCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)

open Matrix in
/-- Position block of the physical polynomial covariance. -/
def covarianceXX (lam h s : ℝ) : ℝ :=
  lam * h ^ 3 / 64 + lam * h * s ^ 2 / 64 + lam * s ^ 3 / 3

open Matrix in
/-- Mixed block of the physical polynomial covariance. -/
def covarianceXV (lam h s : ℝ) : ℝ := lam * h * s / 64 + lam * s ^ 2 / 2

open Matrix in
/-- Velocity block of the physical polynomial covariance. -/
def covarianceVV (lam h s : ℝ) : ℝ := lam * h / 64 + lam * s

open Matrix in
/-- Scalar determinant of the physical polynomial covariance. -/
def covarianceDet (lam h s : ℝ) : ℝ :=
  covarianceXX lam h s * covarianceVV lam h s - covarianceXV lam h s ^ 2

end KineticAleksandrovChallenge
