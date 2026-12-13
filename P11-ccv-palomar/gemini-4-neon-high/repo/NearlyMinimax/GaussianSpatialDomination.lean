module

public import NearlyMinimax.CardinalScaleWeights

@[expose] public section

noncomputable section
open MeasureTheory Set MvPolynomial
open scoped BigOperators
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def spatialPatchBox (d : ℕ) : Set (Covariate d) := Icc (fun _ => -1) (fun _ => 1)
def spatialInterpolationLambda (d : ℕ) : ℝ := 1 / (8 * (d : ℝ))
def spatialUnaryIntegralConstant (d : ℕ) : ℝ :=
  8 * Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi / spatialInterpolationLambda d)) ^ d

private theorem radial_gaussian_integrable_and_integral {d : ℕ} {b : ℝ} (hb : 0 < b) (x : Covariate d) :
    Integrable (fun y => Real.exp (-b * spatialSquaredDistance x y)) volume ∧
    (∫ y, Real.exp (-b * spatialSquaredDistance x y)) = (Real.sqrt (Real.pi / b)) ^ d := by
  have hf (y : Covariate d) : Real.exp (-b * spatialSquaredDistance x y) = ∏ r, Real.exp (-b * (y r - x r) ^ 2) := by
    unfold spatialSquaredDistance; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hf]
  refine ⟨Integrable.fintype_prod (𝕜 := ℝ) (μ := fun _ : Fin d => (volume : Measure ℝ)) fun r =>
    (integrable_exp_neg_mul_sq hb).comp_sub_right (x r), ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (fun (r : Fin d) (y : ℝ) => Real.exp (-b * (y - x r) ^ 2))]
  simp_rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-b * y ^ 2)), integral_gaussian]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem spatial_patch_alpha_bounds {d : ℕ} (hd : 0 < d) {x y : Covariate d}
    (hx : x ∈ spatialPatchBox d) (hy : y ∈ spatialPatchBox d) :
    0 ≤ spatialInterpolationLambda d * spatialSquaredDistance x y ∧
      spatialInterpolationLambda d * spatialSquaredDistance x y ≤ 1 / 2 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdist : spatialSquaredDistance x y ≤ 4 * d :=
    (Finset.sum_le_sum fun r _ => by
      have h1 : |y r - x r| ≤ 2 := (abs_sub _ _).trans (by linarith [(abs_le.mpr ⟨hx.1 r, hx.2 r⟩), (abs_le.mpr ⟨hy.1 r, hy.2 r⟩)])
      simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by simp [mul_comm])
  unfold spatialInterpolationLambda spatialSquaredDistance at hdist ⊢
  refine ⟨by positivity, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 8 * (d : ℝ))]; linarith

private theorem radial_gaussian_scale_norm (d : ℕ) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (Real.sqrt (Real.pi / (lam * (1 + t) / 2))) ^ d = (Real.sqrt (2 * Real.pi / lam)) ^ d * (1 + t) ^ (-(d : ℝ) / 2) := by
  have hs : 0 < 1 + t := by linarith
  rw [show Real.pi / (lam * (1 + t) / 2) = (2 * Real.pi / lam) / (1 + t) by field_simp, Real.sqrt_div (by positivity), div_pow]
  have hden : (Real.sqrt (1 + t)) ^ d = (1 + t) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul hs.le]; congr 1; ring
  rw [hden, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hs.le, div_eq_mul_inv]

theorem spatial_unary_patch_integral_decay {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t)
    (x : Covariate d) (hx : x ∈ spatialPatchBox d) :
    (∫ y in spatialPatchBox d, spatialUnaryWeight (spatialInterpolationLambda d) t x y) ≤
      spatialUnaryIntegralConstant d * (1 + t) ^ (-(d : ℝ) / 2 - 1) := by
  let lam := spatialInterpolationLambda d; let b := lam * (1 + t) / 2; let A := 8 * Real.exp (1 / 2) / (1 + t)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp [lam, spatialInterpolationLambda]; positivity
  have hs : 0 < 1 + t := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨hInt, hVal⟩ := radial_gaussian_integrable_and_integral hb x
  have hmono : (∫ y in spatialPatchBox d, spatialUnaryWeight lam t x y) ≤ A * (Real.sqrt (Real.pi / b)) ^ d :=
    (setIntegral_mono_on (ContinuousOn.integrableOn_compact isCompact_Icc (by unfold spatialUnaryWeight spatialSquaredDistance; fun_prop))
      (hInt.const_mul A).integrableOn measurableSet_Icc fun y hy => by
        obtain ⟨ha, haH⟩ := spatial_patch_alpha_bounds hd hx hy
        set α := lam * spatialSquaredDistance x y; set z := (1 + t) * α / 2
        have hq : z ^ 2 * Real.exp (-2 * z) ≤ 2 * Real.exp (-z) := by
          have h := Real.pow_div_factorial_le_exp z (by positivity) 2
          norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, mul_one] at h
          have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-2 * z))
          rw [← Real.exp_add, show z + -2 * z = -z by ring] at hm; linarith
        have hmain : α ^ 2 * Real.exp (-((1 + t) * α)) ≤ 8 / (1 + t) ^ 2 * Real.exp (-z) := by
          have h1 := mul_le_mul_of_nonneg_left (show z ^ 2 * Real.exp (-((1 + t) * α)) ≤ 2 * Real.exp (-z) by
            rwa [show -2 * z = -((1 + t) * α) by dsimp [z]; ring] at hq) (by positivity : 0 ≤ 4 / (1 + t) ^ 2)
          rw [show 4 / (1 + t) ^ 2 * (z ^ 2 * Real.exp (-((1 + t) * α))) = α ^ 2 * Real.exp (-((1 + t) * α)) by dsimp [z]; field_simp; ring] at h1
          exact h1.trans_eq (by ring)
        have hr : t / (1 + t) ^ 2 ≤ 1 / (1 + t) := (div_le_div_iff₀ (sq_pos_of_pos hs) hs).mpr (by nlinarith)
        calc spatialUnaryWeight lam t x y = t * Real.exp α * (α ^ 2 * Real.exp (-((1 + t) * α))) := by
              unfold spatialUnaryWeight; rw [show -(t * lam * spatialSquaredDistance x y) = α + -((1 + t) * α) by dsimp [α]; ring, Real.exp_add]; ring
          _ ≤ t * Real.exp (1 / 2) * (8 / (1 + t) ^ 2 * Real.exp (-z)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr haH) ht) hmain (by positivity) (by positivity)
          _ ≤ A * Real.exp (-b * spatialSquaredDistance x y) := by
              rw [show -b * spatialSquaredDistance x y = -z by dsimp [b, z, α]; ring]
              convert mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 8 * Real.exp (1 / 2) * Real.exp (-z)) using 1 <;> (try dsimp [A]) <;> ring).trans
      ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => by dsimp [A]; positivity) (hInt.const_mul A)).trans_eq
        (by rw [integral_const_mul, hVal]))
  exact hmono.trans_eq (by rw [radial_gaussian_scale_norm d hlam ht, Real.rpow_sub hs, Real.rpow_one]; unfold spatialUnaryIntegralConstant; dsimp [A, lam]; ring)

theorem spatial_scale_exponential_patch_integral_decay {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t)
    (x : Covariate d) (hx : x ∈ spatialPatchBox d) :
    (∫ y in spatialPatchBox d, t * Real.exp (-(t * spatialInterpolationLambda d * spatialSquaredDistance x y))) ≤
      (Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi / spatialInterpolationLambda d)) ^ d) * (1 + t) ^ (1 - (d : ℝ) / 2) := by
  let lam := spatialInterpolationLambda d; let b := lam * (1 + t) / 2; let A := t * Real.exp (1 / 2)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp [lam, spatialInterpolationLambda]; positivity
  have hs : 0 < 1 + t := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨hInt, hVal⟩ := radial_gaussian_integrable_and_integral hb x
  have h1 : (∫ y in spatialPatchBox d, t * Real.exp (-(t * lam * spatialSquaredDistance x y))) ≤
      A * ((Real.sqrt (2 * Real.pi / lam)) ^ d * (1 + t) ^ (-(d : ℝ) / 2)) :=
    (setIntegral_mono_on (ContinuousOn.integrableOn_compact isCompact_Icc (by unfold spatialSquaredDistance; fun_prop))
      (hInt.const_mul A).integrableOn measurableSet_Icc fun y hy => by
        obtain ⟨_, haH⟩ := spatial_patch_alpha_bounds hd hx hy
        have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -(t * lam * spatialSquaredDistance x y) ≤ 1 / 2 + -b * spatialSquaredDistance x y by dsimp [b]; nlinarith)) ht
        rw [Real.exp_add] at h; exact h.trans_eq (by dsimp [A]; ring)).trans
      ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => by dsimp [A]; positivity) (hInt.const_mul A)).trans_eq
        (by rw [integral_const_mul, hVal, radial_gaussian_scale_norm d hlam ht]))
  refine h1.trans ?_
  rw [Real.rpow_sub hs, Real.rpow_one, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hs.le]
  convert mul_le_mul_of_nonneg_right (show t ≤ 1 + t by linarith)
    (by positivity : 0 ≤ Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi / lam)) ^ d / (1 + t) ^ ((d : ℝ) / 2)) using 1 <;> (try dsimp [A]) <;> ring

end NearlyMinimax
