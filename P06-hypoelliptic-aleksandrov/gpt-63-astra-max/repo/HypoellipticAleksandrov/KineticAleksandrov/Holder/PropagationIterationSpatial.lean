module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Hermite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Literal source parameters for propagation blocks -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

/-- Uniform damping budget on blocks no longer than `T1`. -/
def XiStar (d : ℕ) (lam Lam H T1 : ℝ) : ℝ :=
  2 * Lam * (128 * (d : ℝ) / lam) + 2 * H ^ 2 * T1 / (3 * lam)

/-- Source Gaussian level, fixed before coefficients, paths, and solutions. -/
def barrierL (d : ℕ) (lam Lam H T1 : ℝ) : ℝ :=
  2 * Real.sqrt (XiStar d lam Lam H T1)

/-- Source block radius multiplier. -/
def barrierW (d : ℕ) (lam Lam H T1 : ℝ) : ℝ :=
  2 + 3 / 2 * barrierL d lam Lam H T1 * Real.sqrt lam + 2 * H * Real.sqrt T1

/-- Velocity tube containment coefficient. -/
def velocityTubeConstant (d : ℕ) (lam Lam H T1 : ℝ) : ℝ :=
  let W := barrierW d lam Lam H T1
  W + H * W ^ 2 * Real.sqrt T1

/-- Position tube containment coefficient. -/
def positionTubeConstant (d : ℕ) (lam Lam H T1 : ℝ) : ℝ :=
  let W := barrierW d lam Lam H T1
  W ^ 3 + H * W ^ 4 * Real.sqrt T1 / 2

/-- The source minimum of time, velocity, and position step restrictions. -/
def stepSize (d : ℕ) (lam Lam H T0 T1 kx kv : ℝ) : ℝ :=
  min (T0 / (barrierW d lam Lam H T1) ^ 2)
    (min ((kv / (2 * velocityTubeConstant d lam Lam H T1)) ^ 2)
      ((kx / (2 * positionTubeConstant d lam Lam H T1)) ^ (2 / 3 : ℝ)))

/-- Source positive Gaussian gap at the block endpoint. -/
def barrierCb (L : ℝ) : ℝ := Real.exp (-3 / 4 * L ^ 2) - Real.exp (-L ^ 2)

/-- Source amplitude loss at one overlap step. -/
def barrierGamma (L : ℝ) : ℝ := barrierCb L * Real.exp (-L ^ 2 / 512)

/-! # Positivity and damping budget of the jointly fixed propagation parameters -/

section
variable {d : ℕ}

section
variable (hd : 1 ≤ d) {lam Lam H T1 : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hT1 : 0 ≤ T1)
include hd hlam hLam hT1

/-- The source damping budget is positive in positive dimension. -/
theorem XiStar_pos : 0 < XiStar d lam Lam H T1 := by
  have hLam0 := hlam.trans_le hLam
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- The source Gaussian level is positive. -/
theorem barrierL_pos :
    0 < barrierL d lam Lam H T1 :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (XiStar_pos hd hlam hLam hT1))

end

section
variable {lam Lam H T1 : ℝ}

variable (hH : 0 ≤ H)
include hH

/-- The radius multiplier is at least two. -/
theorem two_le_barrierW :
    2 ≤ barrierW d lam Lam H T1 := by
  have hL : 0 ≤ barrierL d lam Lam H T1 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  unfold barrierW
  have h1 : 0 ≤ 3 / 2 * barrierL d lam Lam H T1 * Real.sqrt lam := by positivity
  have h2 : 0 ≤ 2 * H * Real.sqrt T1 := by positivity
  linarith

/-- The two tube constants are positive with their literal source formulas. -/
theorem tubeConstants_pos :
    0 < velocityTubeConstant d lam Lam H T1 ∧ 0 < positionTubeConstant d lam Lam H T1 := by
  have hW : 0 < barrierW d lam Lam H T1 := lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)
  unfold velocityTubeConstant positionTubeConstant
  constructor <;> positivity

end

end

section
variable {L : ℝ} (hL : 0 < L)
include hL

/-- The source loss factor is strictly between zero and one. -/
theorem barrierGamma_bounds :
    0 < barrierGamma L ∧ barrierGamma L < 1 := by
  obtain ⟨hc0, hc1⟩ : 0 < barrierCb L ∧ barrierCb L < 1 := by
    have hsq := sq_pos_of_pos hL
    have hu : Real.exp (-3 / 4 * L ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hsq])
    unfold barrierCb
    constructor
    · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hsq]))
    · linarith only [hu, Real.exp_pos (-L ^ 2)]
  constructor
  · exact mul_pos hc0 (Real.exp_pos _)
  · exact (mul_le_of_le_one_right hc0.le (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg L]))).trans_lt hc1

end

/-- Every admissible block remains within one quarter of the initial time budget. -/
theorem propagation_step_time {d} {lam Lam H T0 T1 kx kv h}
    (hH : 0 ≤ H) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) :
    (barrierW d lam Lam H T1) ^ 2 * h ≤ T0 ∧ 4 * h ≤ T0 := by
  have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  have ht := (le_div_iff₀ (sq_pos_of_pos (by positivity))).mp
    (hhstar.trans (min_le_left _ _))
  constructor
  · simpa [mul_comm] using ht
  · nlinarith only [ht, hW, hh, sq_nonneg (barrierW d lam Lam H T1 - 2)]

/-- Every admissible block satisfies the exact uniform Gaussian damping budget. -/
theorem propagation_step_damping {d} (hd : 1 ≤ d) {lam Lam H T0 T1 kx kv h}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) :
    Xi d lam Lam H h * h ≤ (barrierL d lam Lam H T1) ^ 2 / 4 := by
  have hhT1 : h ≤ T1 := by linarith only [(propagation_step_time hH hh hhstar).2, hT1, hh]
  rw [show barrierL d lam Lam H T1 ^ 2 = 4 * XiStar d lam Lam H T1 from by
      unfold barrierL
      rw [mul_pow, Real.sq_sqrt (XiStar_pos (H := H) hd hlam hLam (hT0.trans_le hT1).le).le]
      norm_num]
  have he : Xi d lam Lam H h * h =
      2 * Lam * (128 * (d : ℝ) / lam) + 2 * H ^ 2 / (3 * lam) * h := by
    unfold Xi
    field_simp
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hhT1
    (show 0 ≤ 2 * H ^ 2 / (3 * lam) by positivity)
  calc
    _ ≤ 2 * Lam * (128 * (d : ℝ) / lam) + 2 * H ^ 2 / (3 * lam) * T1 :=
      add_le_add le_rfl hm
    _ = _ := by unfold XiStar; ring

/-! # Radius containment and joint source propagation parameter bounds -/

open Set

/-! # Weak coordinate bounds on source backward-cylinder closures -/

/-- The closure has precisely the weak time and Euclidean radius bounds needed for blocks. -/
theorem closure_backwardCylinder_bounds {d} (P₀ : KineticPoint d) {R}
    (hR : 0 < R) :
    closure (backwardCylinder P₀ R) ⊆
      {P | P₀.time - R ^ 2 ≤ P.time ∧ P.time ≤ P₀.time ∧
        PDE.vecEuclideanNorm (P.velocity - P₀.velocity) ≤ R ∧
        PDE.vecEuclideanNorm (relativePosition P₀ P) ≤ R ^ 3} := by
  apply closure_minimal
  · intro P hP
    refine ⟨hP.1.le, hP.2.1.le, ?_, ?_⟩
    · exact ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hP.2.2.1).le
    · simpa using
        ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mp hP.2.2.2).le
  · refine (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (PDE.continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const)) continuous_const).inter
          (isClosed_le (PDE.continuous_vecEuclideanNorm.comp ?_) continuous_const)))
    exact (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)

section
variable {h W : ℝ} (hh : 0 ≤ h)
include hh

/-- The block radius has its literal source time scale. -/
theorem propagation_block_radius_sq :
    (W * Real.sqrt h) ^ 2 = W ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh]

/-- The block radius has its literal source position scale. -/
theorem propagation_block_radius_cube :
    (W * Real.sqrt h) ^ 3 = W ^ 3 * h ^ (3 / 2 : ℝ) := by
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul hh]
  norm_num

end

open MeasureTheory

/-! # Vanishing localized source for the one-block Gaussian comparison -/

/-! # The exact half-acceleration remainder along a compatible smooth skeleton -/

/-- The tangent-line position error has exactly the source coefficient one half. -/
theorem skeleton_position_remainder_le {d} {x v : ℝ → PDE.Vec d} {H}
    (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    s b (hsb : s ≤ b) :
    PDE.vecEuclideanNorm (x s - x b - (s - b) • v b) ≤ H * (b - s) ^ 2 / 2 := by
  have hsk : IsSkeleton x v H s b :=
    ⟨hv.continuousOn, fun t _ => (hkin t).hasDerivWithinAt, fun t _ r _ => hLip t r⟩
  have hint : IntervalIntegrable (v · - v b) volume s b :=
    (hv.intervalIntegrable s b).sub intervalIntegrable_const
  have hI : (∫ t in s..b, v t - v b) = x b - x s - (b - s) • v b := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable s b) intervalIntegrable_const,
      intervalIntegral.integral_const]
    rw [(hsk.position_eq_integral (show b ∈ Icc s b from ⟨hsb, le_rfl⟩))]
    abel_nf
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he := e.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change (∫ t in s..b, e (v t - v b)) = e (∫ t in s..b, v t - v b) at he
  have hc2 : Continuous (fun t => H * (b - t)) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) hsb (((e.continuous.comp (hv.sub continuous_const)).norm).intervalIntegrable s b)
    (hc2.intervalIntegrable s b) (fun t ht => show ‖e (v t - v b)‖ ≤ H * (b - t) from by
      change ‖(v t - v b).toHilbertVec‖ ≤ _
      rw [← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
      have h := hLip t b
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
      simpa using h)
  have hid : IntervalIntegrable (fun t => t) volume s b :=
    continuous_id.intervalIntegrable s b
  have hi : (∫ t in s..b, H * (b - t)) = H * (b - s) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    ring
  have hb := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => e (v t - v b)) hsb).trans (hm.trans_eq hi)
  rw [he] at hb
  have hneg : x s - x b - (s - b) • v b = -(x b - x s - (b - s) • v b) := by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hneg, PDE.vecEuclideanNorm_neg, ← hI, PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  exact hb

/-! # Source block cylinders lie in the smooth path corridor with halved radii -/

/-- The source block closure lies in the path tube with halved position and velocity radii. -/
theorem propagation_block_containment {d} {lam Lam H T0 T1 kx kv h}
    (hH : 0 ≤ H) (_hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv)
    tminus sblock TP (hsblock : 0 ≤ sblock) (hblock : sblock + h ≤ TP)
    {x v : ℝ → PDE.Vec d} (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)) ⊆
      corridor tminus (-T0) TP (kx / 2) (kv / 2) x v := by
  let W := barrierW d lam Lam H T1
  let b := sblock + h
  let R := W * Real.sqrt h
  let P₀ : KineticPoint d := ⟨tminus + sblock + h, x b, v b⟩
  have htime := propagation_step_time hH hh hhstar
  have hhT1 : h ≤ T1 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hhT1
  have hhalf : h ≤ Real.sqrt T1 * Real.sqrt h := by
    calc
      h = Real.sqrt h * Real.sqrt h := by nlinarith only [Real.sq_sqrt hh.le]
      _ ≤ Real.sqrt T1 * Real.sqrt h :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg h)
  have hpower : h ^ 2 = h ^ (3 / 2 : ℝ) * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
    norm_num
  have hthree : h ^ 2 ≤ Real.sqrt T1 * h ^ (3 / 2 : ℝ) := by
    rw [hpower]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hh.le _)
  intro P hP
  let s := P.time - tminus
  obtain ⟨htlo, htup, hvel, hpos⟩ := closure_backwardCylinder_bounds P₀
    (mul_pos (lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)) (Real.sqrt_pos.mpr hh)) hP
  have hdelta : 0 ≤ b - s ∧ b - s ≤ W ^ 2 * h := by
    rw [propagation_block_radius_sq hh.le] at htlo
    constructor <;> linarith only [htlo, htup]
  have hvelEq : P.velocity - v s = P.velocity - v b + (v b - v s) := by abel
  have hvelPath := hLip b s
  rw [abs_of_nonneg hdelta.1] at hvelPath
  have hvelTotal := (PDE.vecEuclideanNorm_add_le _ _).trans (add_le_add hvel hvelPath)
  rw [← hvelEq] at hvelTotal
  have hvelTube : PDE.vecEuclideanNorm (P.velocity - v s) ≤
      velocityTubeConstant d lam Lam H T1 * Real.sqrt h := by
    calc
      _ ≤ R + H * (W ^ 2 * h) := hvelTotal.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta.2 hH))
      _ ≤ R + H * W ^ 2 * (Real.sqrt T1 * Real.sqrt h) := by
        apply add_le_add le_rfl
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hhalf
          (mul_nonneg hH (sq_nonneg W))
      _ = _ := by dsimp [R, W, velocityTubeConstant]; ring
  have hposEq : P.position - x s = relativePosition P₀ P +
      (-(x s - x b - (s - b) • v b)) := by
    ext i
    simp only [relativePosition, P₀, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hposTotal : PDE.vecEuclideanNorm (P.position - x s) ≤ R ^ 3 + H * (b - s) ^ 2 / 2 := by
    rw [hposEq]
    exact (PDE.vecEuclideanNorm_add_le _ _).trans
      (add_le_add hpos (by simpa only [PDE.vecEuclideanNorm_neg] using
        skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1)))
  have hdeltaSq :=
    (sq_le_sq₀ hdelta.1 (mul_nonneg (sq_nonneg W) hh.le)).mpr hdelta.2
  have hposTube : PDE.vecEuclideanNorm (P.position - x s) ≤
      positionTubeConstant d lam Lam H T1 * h ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ R ^ 3 + H * (W ^ 2 * h) ^ 2 / 2 := hposTotal.trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdeltaSq hH) (by norm_num)))
      _ = W ^ 3 * h ^ (3 / 2 : ℝ) + H * W ^ 4 / 2 * h ^ 2 := by
        rw [propagation_block_radius_cube hh.le]
        ring
      _ ≤ W ^ 3 * h ^ (3 / 2 : ℝ) +
          H * W ^ 4 / 2 * (Real.sqrt T1 * h ^ (3 / 2 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hthree (by positivity))
      _ = _ := by dsimp [W, positionTubeConstant]; ring
  refine ⟨?_, hposTube.trans (by
      have hc := (tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH).2
      have hratio : 0 < kx / (2 * positionTubeConstant d lam Lam H T1) := by positivity
      have hb := Real.rpow_le_rpow hh.le
        (hhstar.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      rw [← Real.rpow_mul hratio.le] at hb
      norm_num only [show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hb
      calc
        _ ≤ positionTubeConstant d lam Lam H T1 *
            (kx / (2 * positionTubeConstant d lam Lam H T1)) :=
          mul_le_mul_of_nonneg_left hb hc.le
        _ = _ := by field_simp),
    hvelTube.trans (by
        have hc := (tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH).1
        have hratio : 0 < kv / (2 * velocityTubeConstant d lam Lam H T1) := by positivity
        have hb := Real.sqrt_le_sqrt
          (hhstar.trans ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.sqrt_sq_eq_abs, abs_of_pos hratio] at hb
        calc
          _ ≤ velocityTubeConstant d lam Lam H T1 *
              (kv / (2 * velocityTubeConstant d lam Lam H T1)) :=
            mul_le_mul_of_nonneg_left hb hc.le
          _ = _ := by field_simp)⟩
  have hb := hblock
  have ht := htime.1
  constructor <;> dsimp only [b] at * <;> linarith only [hdelta.1, hdelta.2, hb, ht, hsblock, hh]

open scoped MatrixOrder

/-! # Sharp source covariance lower bound at one full block -/

/-- At one full block, covariance dominates the source constant lambda/16. -/
theorem ghat_one_lower {lam} (hlam : 0 < lam) :
    (lam / 16) • 1 ≤ ghat lam 1 := by
  have hunit : (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ ghat 1 1 := by
    apply Matrix.le_iff.mpr
    have hp := posDef_two_of_det
      (a := (29 / 96 : ℝ)) (b := (61 / 64 : ℝ)) (c := (33 / 64 : ℝ))
      (by norm_num) (by norm_num)
    convert hp.posSemidef using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ghat, Matrix.sub_apply, Matrix.smul_apply]
  rw [ghat_smul]
  simpa [smul_smul, div_eq_mul_inv, one_mul] using covariance_smul_le hunit hlam.le

open Matrix
open scoped BigOperators

/-! # Scalar covariance order lifted to the native position and velocity dot products -/

section
variable {d : ℕ}

/-- Evaluation of a symmetric scalar block matrix on native Euclidean position and velocity. -/
def blockQuadratic (M : Matrix (Fin 2) (Fin 2) ℝ) (y V : PDE.Vec d) : ℝ :=
  M 0 0 * PDE.vecDot y y + 2 * M 0 1 * PDE.vecDot y V + M 1 1 * PDE.vecDot V V

/-- Block evaluation is the sum of its literal two-dimensional coordinate evaluations. -/
theorem blockQuadratic_eq_sum M
    (hM : M.IsSymm) (y V : PDE.Vec d) :
    blockQuadratic M y V = ∑ i, dotProduct ![y i, V i] (M.mulVec ![y i, V i]) := by
  unfold blockQuadratic PDE.vecDot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hM.apply 0 1]
  ring

/-- Scalar block Loewner order gives the actual native Euclidean quadratic order. -/
theorem blockQuadratic_mono {A B}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A ≤ B) (y V : PDE.Vec d) :
    blockQuadratic A y V ≤ blockQuadratic B y V := by
  rw [blockQuadratic_eq_sum A hA, blockQuadratic_eq_sum B hB]
  apply Finset.sum_le_sum
  intro i _
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg ![y i, V i]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hp
  exact sub_nonneg.mp hp

/-- Positive definite block matrices have nonnegative native quadratic evaluations. -/
theorem blockQuadratic_nonneg {M}
    (hM : M.PosSemidef) (y V : PDE.Vec d) : 0 ≤ blockQuadratic M y V := by
  rw [blockQuadratic_eq_sum M hM.isHermitian.isSymm]
  exact Finset.sum_nonneg fun i _ => hM.dotProduct_mulVec_nonneg ![y i, V i]

end

/-- Inversion reverses the exact scalar block Loewner order on the definite cone. -/
theorem covariance_inv_antitone {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let X := B⁻¹ - A⁻¹
  have hX : Xᴴ = X := by rw [Matrix.conjTranspose_sub, hB.inv.isHermitian, hA.inv.isHermitian]
  have hp := (hA.posSemidef.conjTranspose_mul_mul_same X).add
    ((Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same B⁻¹)
  rw [hX, hB.inv.isHermitian] at hp
  have ha := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have he : X * A * X + B⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    simp [X, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.mul_nonsing_inv A ha,
      Matrix.nonsing_inv_mul_cancel_left A _ ha,
      Matrix.mul_nonsing_inv B
        (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
      Matrix.mul_one]
    abel_nf
  exact Matrix.le_iff.mpr (he ▸ hp)

section
variable {d : ℕ}

/-- Native block evaluation commutes with scalar multiplication. -/
theorem blockQuadratic_smul M
    c (y V : PDE.Vec d) : blockQuadratic (c • M) y V = c * blockQuadratic M y V := by
  unfold blockQuadratic
  simp
  ring

/-- Evaluation of the identity is the sum of the two native squared Euclidean norms. -/
theorem blockQuadratic_one (y V : PDE.Vec d) :
    blockQuadratic 1 y V =
      PDE.vecNormSq y + PDE.vecNormSq V := by
  simp [blockQuadratic, PDE.vecNormSq]

end

/-! # Exact dimensionless rescaling of the native kinetic covariance quadratic -/

/-- The source quadratic is exactly the dimensionless inverse quadratic at scaled coordinates. -/
theorem qform_eq_dimensionless {d} lam {h} (hh : 0 < h)
    sigma (y V : PDE.Vec d) :
    qform lam h sigma y V = blockQuadratic (ghat lam (sigma / h))⁻¹
      ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V) := by
  unfold qform gramian
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, show (covarianceDilation h)⁻¹ = !![(h ^ (3 / 2 : ℝ))⁻¹, 0; 0, (h ^ (1 / 2 : ℝ))⁻¹] from by
      have h3 := (Real.rpow_pos_of_pos hh (3 / 2)).ne'
      have h1 := (Real.rpow_pos_of_pos hh (2⁻¹)).ne'
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [covarianceDilation, Matrix.smul_apply, h3]
      field_simp [h1]]
  unfold blockQuadratic
  rw [vecDot_smul_smul, vecDot_smul_smul, vecDot_smul_smul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Scalar multiplication of a definite block inverse has the expected reciprocal factor. -/
theorem covariance_inv_smul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let u := Units.mk0 c hc.ne'
  have h := Matrix.inv_smul' M u (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  exact h

/-- Multiplying the inverse of a positive scalar identity cancels that scalar. -/
theorem covariance_scalar_one_inv {c : ℝ} (hc : 0 < c) :
    (c • 1)⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa using covariance_inv_smul Matrix.PosDef.one hc

/-! # Native inverse quadratic bounds used by positivity sets and overlap -/

section
variable {d : ℕ}

/-- A positive scalar covariance upper bound gives the exact inverse quadratic lower bound. -/
theorem blockQuadratic_inv_lower {M}
    (hM : M.PosDef) {c} (hc : 0 < c)
    (hu : M ≤ c • 1) (y V : PDE.Vec d) :
    PDE.vecNormSq y + PDE.vecNormSq V ≤ c * blockQuadratic M⁻¹ y V := by
  have hscalar : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have he := blockQuadratic_mono hscalar.inv.isHermitian.isSymm
    hM.inv.isHermitian.isSymm (covariance_inv_antitone hM hscalar hu) y V
  rw [covariance_scalar_one_inv hc, blockQuadratic_smul, blockQuadratic_one] at he
  simpa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using mul_le_mul_of_nonneg_left he hc.le

/-- The source covariance overlap gives the same quadratic contraction in physical coordinates. -/
theorem qform_overlap {lam h sigma} (hlam : 0 < lam) (hh : 0 < h)
    (hs0 : -(h / 128) ≤ sigma) (hs1 : sigma ≤ 0) (y V : PDE.Vec d) :
    qform lam h (sigma + h) y V ≤ (13 / 50) * qform lam h sigma y V := by
  have ht0 : -(1 / 128 : ℝ) ≤ sigma / h := by
    apply (le_div_iff₀ hh).mpr
    linarith only [hs0]
  have hn : -(1 / 128 : ℝ) ≤ sigma / h + 1 := by linarith only [ht0]
  have hM := posDef_ghat hlam ht0
  have hN := posDef_ghat hlam hn
  have hc : (0 : ℝ) < 13 / 50 := by norm_num
  have hscaled := hN.smul hc
  have he := blockQuadratic_mono hscaled.inv.isHermitian.isSymm hM.inv.isHermitian.isSymm
    (covariance_inv_antitone hM hscaled (ghat_overlap hlam ht0
      (div_nonpos_of_nonpos_of_nonneg hs1 hh.le)))
    ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V)
  rw [covariance_inv_smul hN hc, blockQuadratic_smul] at he
  have hm := mul_le_mul_of_nonneg_left he hc.le
  simp only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hm
  rw [qform_eq_dimensionless lam hh, qform_eq_dimensionless lam hh]
  have ht : (sigma + h) / h = sigma / h + 1 := by field_simp
  rw [ht]
  exact hm

end

/-! # Exact source positivity-set bounds for the Gaussian block barrier -/

/-- The source damping coefficient is nonnegative under positive ellipticity. -/
theorem Xi_nonneg d {lam Lam H h} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hh : 0 < h) : 0 ≤ Xi d lam Lam H h := by
  have hLam0 := (hlam.trans_le hLam).le
  unfold Xi
  positivity

section
variable {d : ℕ}

/-- Positivity of the whole-carrier barrier forces the definite strip and the source q bound. -/
theorem gaussianBarrier_pos_quadratic {lam h} (hlam : 0 < lam) (hh : 0 < h)
    Lam H L ell tminus sblock (hLam : lam ≤ Lam) (hell : 0 ≤ ell)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    x v (P : KineticPoint d)
    (hpos : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P) :
    -(h / 128) < P.time - tminus - sblock ∧
      qform lam h (P.time - tminus - sblock)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) <
        (513 / 512) * L ^ 2 := by
  let sigma := P.time - tminus - sblock
  have hs : -(1 / 128 : ℝ) < sigma / h := by
    by_contra hn
    unfold gaussianBarrier at hpos
    rw [ite_eq_right hn] at hpos
    exact lt_irrefl 0 hpos
  have hs' : -(h / 128) < sigma := by
    linarith only [(lt_div_iff₀ hh).mp hs]
  have hXi : 0 ≤ Xi d lam Lam H h := Xi_nonneg d hlam hLam hh
  rw [gaussianBarrier_eq_formula] at hpos
  have hG := pos_of_mul_pos_right hpos (mul_nonneg hell (barrierCutoff_bounds (sigma / h)).1)
  have hexp := Real.exp_lt_exp.mp (sub_pos.mp hG)
  have hm := mul_le_mul_of_nonneg_left hs'.le hXi
  constructor
  · exact hs'
  linarith

/-- Undoing a positive scalar scaling preserves the native Euclidean radius bound exactly. -/
theorem vecEuclideanNorm_le_of_scaled {a C} (ha : 0 < a)
    (y : PDE.Vec d) (h : PDE.vecEuclideanNorm (a⁻¹ • y) ≤ C) :
    PDE.vecEuclideanNorm y ≤ C * a := by
  rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha)] at h
  simpa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_comm] using
    mul_le_mul_of_nonneg_left h ha.le

/-- Both native Euclidean coordinates obey the exact source positivity-set radii. -/
theorem gaussianBarrier_positive_set {lam h} (hlam : 0 < lam) (hh : 0 < h)
    Lam H L ell tminus sblock (hLam : lam ≤ Lam) (hell : 0 ≤ ell) (hL : 0 ≤ L)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    x v (P : KineticPoint d)
    (hs1 : P.time - tminus - sblock ≤ h)
    (hpos : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P) :
    PDE.vecEuclideanNorm (P.position - x (P.time - tminus)) ≤
      (3 / 2) * L * Real.sqrt lam * h ^ (3 / 2 : ℝ) ∧
    PDE.vecEuclideanNorm (P.velocity - v (P.time - tminus)) ≤
      (3 / 2) * L * Real.sqrt lam * Real.sqrt h := by
  obtain ⟨hs0, hq⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
    hLam hell hbudget x v P hpos
  have ht0 : -(1 / 128 : ℝ) < (P.time - tminus - sblock) / h := by
    apply (lt_div_iff₀ hh).mpr
    linarith only [hs0]
  obtain ⟨hy, hV⟩ :
    PDE.vecEuclideanNorm ((h ^ (3 / 2 : ℝ))⁻¹ • (P.position - x (P.time - tminus))) ≤ 3 / 2 * L * Real.sqrt lam ∧
    PDE.vecEuclideanNorm ((h ^ (1 / 2 : ℝ))⁻¹ • (P.velocity - v (P.time - tminus))) ≤ 3 / 2 * L * Real.sqrt lam := by
    let y := P.position - x (P.time - tminus)
    let V := P.velocity - v (P.time - tminus)
    let Y := (h ^ (3 / 2 : ℝ))⁻¹ • y
    let U := (h ^ (1 / 2 : ℝ))⁻¹ • V
    let C := (3 / 2) * L * Real.sqrt lam
    have hC : 0 ≤ C := by positivity
    have hupper : PDE.vecNormSq Y + PDE.vecNormSq U ≤ C ^ 2 := by
      apply (show PDE.vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) + PDE.vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V) ≤ 2 * lam * qform lam h (P.time - tminus - sblock) y V from by
          rw [qform_eq_dimensionless lam hh]
          refine blockQuadratic_inv_lower (posDef_ghat hlam ?_) (mul_pos (by norm_num) hlam)
            (by
              simpa [← ghat_smul, smul_smul, mul_comm] using
                covariance_smul_le (ghat_unit_upper
                  (abs_le.mpr ⟨by linarith only [ht0], (div_le_one hh).mpr hs1⟩)) hlam.le) _ _
          bound).trans ((mul_le_mul_of_nonneg_left hq.le (show 0 ≤ 2 * lam by positivity)).trans ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]
      nlinarith only [mul_nonneg hlam.le (sq_nonneg L)]
    constructor
    · apply (sq_le_sq₀ (PDE.vecEuclideanNorm_nonneg Y) hC).mp
      rw [PDE.vecEuclideanNorm_sq]
      linarith only [hupper, PDE.vecNormSq_nonneg U]
    · apply (sq_le_sq₀ (PDE.vecEuclideanNorm_nonneg U) hC).mp
      rw [PDE.vecEuclideanNorm_sq]
      linarith only [hupper, PDE.vecNormSq_nonneg Y]
  constructor
  · exact vecEuclideanNorm_le_of_scaled (Real.rpow_pos_of_pos hh _)
      (P.position - x (P.time - tminus)) hy
  · have he := vecEuclideanNorm_le_of_scaled (Real.rpow_pos_of_pos hh _)
      (P.velocity - v (P.time - tminus)) hV
    rwa [← Real.sqrt_eq_rpow] at he

end

/-! # A positive Gaussian lies strictly inside every source block lateral face -/

/-- Positivity puts the Gaussian strictly inside the velocity and position block faces. -/
theorem gaussianBarrier_positive_lateral
    {d : ℕ} (hd : 1 ≤ d) {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell) (tminus sblock : ℝ) {x v : ℝ → PDE.Vec d} (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t) (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|) (P : KineticPoint d)
    (hP : P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)))
    (hpos : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      ell tminus sblock x v P) :
    P.velocity ∈ PDE.euclideanBall (v (sblock + h))
        (barrierW d lam Lam H T1 * Real.sqrt h) ∧
      relativePosition ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ P ∈
        PDE.euclideanBall (0 : PDE.Vec d) ((barrierW d lam Lam H T1 * Real.sqrt h) ^ 3) := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let C := (3 / 2) * L * Real.sqrt lam
  let b := sblock + h
  let s := P.time - tminus
  let R := W * Real.sqrt h
  let P₀ : KineticPoint d := ⟨tminus + sblock + h, x b, v b⟩
  have hW2 : 2 ≤ W := two_le_barrierW hH
  have hW : 0 < W := by positivity
  have hR := mul_pos hW (Real.sqrt_pos.mpr hh)
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  have hs1 : P.time - tminus - sblock ≤ h := by linarith only [((closure_backwardCylinder_bounds P₀ hR hP).2.1)]
  obtain ⟨hs0, _⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
    hLam hell hbudget x v P hpos
  obtain ⟨hy, hV⟩ := gaussianBarrier_positive_set hlam hh Lam H L ell tminus sblock
    hLam hell (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hbudget x v P hs1 hpos
  have hdelta : 0 ≤ b - s ∧ b - s ≤ 2 * h := by
    constructor <;> linarith only [hs0, hs1, hh]
  have hhT1 : h ≤ T1 := by
    linarith only [(propagation_step_time hH hh hhstar).2, hT1, hh]
  have hhalf : h ≤ Real.sqrt T1 * Real.sqrt h := by
    nlinarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhT1) (Real.sqrt_nonneg h), Real.sq_sqrt hh.le]
  have hthree : h ^ 2 ≤ Real.sqrt T1 * h ^ (3 / 2 : ℝ) := by
    have he : h ^ 2 = h ^ (3 / 2 : ℝ) * Real.sqrt h := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
      norm_num
    rw [he]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hhT1) (Real.rpow_nonneg hh.le _)
  have hpathv := hLip s b
  rw [abs_sub_comm, abs_of_nonneg hdelta.1] at hpathv
  have hveq : P.velocity - v b = P.velocity - v s + (v s - v b) := by abel
  have hvbound : PDE.vecEuclideanNorm (P.velocity - v b) ≤
      (C + 2 * H * Real.sqrt T1) * Real.sqrt h := by
    rw [hveq]
    apply (PDE.vecEuclideanNorm_add_le _ _).trans
    calc
      _ ≤ C * Real.sqrt h + H * (b - s) := add_le_add hV hpathv
      _ ≤ C * Real.sqrt h + H * (2 * h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta.2 hH)
      _ ≤ C * Real.sqrt h + 2 * H * (Real.sqrt T1 * Real.sqrt h) := by
        nlinarith only [mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)]
      _ = _ := by ring
  have hrel : relativePosition P₀ P = P.position - x s +
      (x s - x b - (s - b) • v b) := by
    ext i
    simp only [relativePosition, P₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrem := skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1)
  have hdeltaSq :=
    (sq_le_sq₀ hdelta.1 (by positivity)).mpr hdelta.2
  have hxb : PDE.vecEuclideanNorm (relativePosition P₀ P) ≤
      (C + 2 * H * Real.sqrt T1) * h ^ (3 / 2 : ℝ) := by
    rw [hrel]
    apply (PDE.vecEuclideanNorm_add_le _ _).trans
    calc
      _ ≤ C * h ^ (3 / 2 : ℝ) + H * (b - s) ^ 2 / 2 := add_le_add hy hrem
      _ ≤ C * h ^ (3 / 2 : ℝ) + H * (2 * h) ^ 2 / 2 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdeltaSq hH) (by norm_num))
      _ = C * h ^ (3 / 2 : ℝ) + 2 * H * h ^ 2 := by ring
      _ ≤ C * h ^ (3 / 2 : ℝ) + 2 * H * (Real.sqrt T1 * h ^ (3 / 2 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hthree (by positivity))
      _ = _ := by ring
  have hCW : C + 2 * H * Real.sqrt T1 < W := by dsimp [C, L, W, barrierW]; linarith
  constructor
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    exact hvbound.trans_lt (mul_lt_mul_of_pos_right hCW (Real.sqrt_pos.mpr hh))
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
    rw [sub_zero, propagation_block_radius_cube hh.le]
    refine hxb.trans_lt (mul_lt_mul_of_pos_right (hCW.trans_le ?_)
      (Real.rpow_pos_of_pos hh _))
    have hsq : 1 ≤ W ^ 2 := by nlinarith only [hW2]
    nlinarith only [mul_nonneg hW.le (sub_nonneg.mpr hsq)]

/-! # Spatial inclusion of positive initial-strip points in the preceding block -/

end HypoellipticAleksandrov.KineticAleksandrov.Holder
