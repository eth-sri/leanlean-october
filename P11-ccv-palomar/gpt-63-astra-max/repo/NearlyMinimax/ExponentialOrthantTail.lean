module

public import NearlyMinimax.IntegratedCardinalCovariance

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual Gaussian spatial domination for the cardinal scale kernels. -/

open MvPolynomial

section
variable {d : ℕ} (b : ℝ) (hb : 0 < b) (x : Covariate d)

theorem radial_gaussian_factorization (y : Covariate d) :
    Real.exp (-b * spatialSquaredDistance x y) =
      ∏ r, Real.exp (-b * (y r - x r) ^ 2) := by
  unfold spatialSquaredDistance
  rw [Finset.mul_sum, Real.exp_sum]

include hb in
theorem radial_gaussian_integrable :
    Integrable (fun y => Real.exp (-b * spatialSquaredDistance x y)) volume := by
  simp_rw [radial_gaussian_factorization]
  exact Integrable.fintype_prod (𝕜 := ℝ)
    (f := fun (r : Fin d) (y : ℝ) => Real.exp (-b * (y - x r) ^ 2))
    (μ := fun _ : Fin d => (volume : Measure ℝ))
    (fun r => (integrable_exp_neg_mul_sq hb).comp_sub_right (x r))

/-- Exact finite-dimensional Gaussian normalization, including arbitrary
spatial center. -/
theorem radial_gaussian_integral :
    (∫ y, Real.exp (-b * spatialSquaredDistance x y)) = (Real.sqrt (Real.pi / b)) ^ d := by
  simp_rw [radial_gaussian_factorization]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (r : Fin d) (y : ℝ) => Real.exp (-b * (y - x r) ^ 2))]
  simp_rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-b * y ^ 2)), integral_gaussian]
  simp

end

/-- A second-order exponential-series term absorbs the squared radial
factor at every nonnegative argument. -/
theorem quadratic_exp_absorption (z : ℝ) (hz : 0 ≤ z) :
    z ^ 2 * Real.exp (-2 * z) ≤ 2 * Real.exp (-z) := by
  have h := Real.pow_div_factorial_le_exp z hz 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, mul_one] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-2 * z))
  rw [← Real.exp_add, show z + -2 * z = -z by ring] at hmul
  linarith

section
variable (d : ℕ)

def spatialPatchBox : Set (Covariate d) := Icc (fun _ => -1) (fun _ => 1)

def spatialInterpolationLambda : ℝ := 1 / (8 * (d : ℝ))

end

theorem spatial_patch_alpha_bounds {d : ℕ} (hd : 0 < d) {x y : Covariate d}
    (hx : x ∈ spatialPatchBox d) (hy : y ∈ spatialPatchBox d) :
    0 ≤ spatialInterpolationLambda d * spatialSquaredDistance x y ∧
      spatialInterpolationLambda d * spatialSquaredDistance x y ≤ 1 / 2 := by
  have hdR : 0 < (d : ℝ) := by positivity
  have hdist : 0 ≤ spatialSquaredDistance x y := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hdistUpper : spatialSquaredDistance x y ≤ 4 * d := by
    unfold spatialSquaredDistance
    trans ∑ _r : Fin d, (4 : ℝ)
    · apply Finset.sum_le_sum
      intro r _
      have hxr := abs_le.mpr ⟨hx.1 r, hx.2 r⟩
      have hyr := abs_le.mpr ⟨hy.1 r, hy.2 r⟩
      have hsub : |y r - x r| ≤ 2 := (abs_sub _ _).trans (by linarith)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
      simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    simp [mul_comm]
  constructor
  · unfold spatialInterpolationLambda
    positivity
  · unfold spatialInterpolationLambda
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 8 * (d : ℝ))]
    linarith

section
variable {d : ℕ} (hd : 0 < d) {lam t : ℝ} (ht : 0 ≤ t) {x : Covariate d}

include hd ht

/-- The paper's unary spatial integral bound, before rewriting the
Gaussian normalization as its (1+t)^(-d/2) power. -/
theorem spatial_unary_patch_integral_bound
    (hx : x ∈ spatialPatchBox d) :
    (∫ y in spatialPatchBox d, spatialUnaryWeight (spatialInterpolationLambda d) t x y) ≤
      (8 * Real.exp (1 / 2) / (1 + t)) *
        (Real.sqrt (Real.pi / (spatialInterpolationLambda d * (1 + t) / 2))) ^ d := by
  let lam := spatialInterpolationLambda d
  let b := lam * (1 + t) / 2
  let A := 8 * Real.exp (1 / 2) / (1 + t)
  have hdR : 0 < (d : ℝ) := by positivity
  have hlam : 0 < lam := by dsimp [lam, spatialInterpolationLambda]; positivity
  have hA : 0 ≤ A := by positivity
  have hInt := (radial_gaussian_integrable b (by positivity) x).const_mul A
  have hbound (y : Covariate d) (hy : y ∈ spatialPatchBox d) :
      spatialUnaryWeight lam t x y ≤ A * Real.exp (-b * spatialSquaredDistance x y) := by
    obtain ⟨ha, haHalf⟩ := spatial_patch_alpha_bounds hd hx hy
    let alpha := lam * spatialSquaredDistance x y
    have h :
        unaryScaleDensity alpha t ≤
          (8 * Real.exp (1 / 2) / (1 + t)) * Real.exp (-((1 + t) * alpha / 2)) := by
      have hs : 0 < 1 + t := by linarith
      let z := (1 + t) * alpha / 2
      have hAbs := quadratic_exp_absorption z (by positivity)
      have he : Real.exp (-(alpha * t)) = Real.exp alpha * Real.exp (-((1 + t) * alpha)) := by
        rw [← Real.exp_add]
        ring
      have hez : -2 * z = -((1 + t) * alpha) := by grind
      rw [hez] at hAbs
      have hαexp := Real.exp_le_exp.mpr haHalf
      have hscaled := mul_le_mul_of_nonneg_left hAbs (by positivity : 0 ≤ 4 / (1 + t) ^ 2)
      have hmain : alpha ^ 2 * Real.exp (-((1 + t) * alpha)) ≤
          8 / (1 + t) ^ 2 * Real.exp (-z) := by
        have hleft : 4 / (1 + t) ^ 2 * (z ^ 2 * Real.exp (-((1 + t) * alpha))) =
            alpha ^ 2 * Real.exp (-((1 + t) * alpha)) := by
          dsimp [z]
          field_simp
          ring
        grind
      unfold unaryScaleDensity
      rw [he]
      have hp : 0 ≤ t * alpha ^ 2 := by positivity
      refine Eq.trans_le ?_ <| le_trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hαexp ht) hmain (by positivity) (by positivity))
        <| LE.le.trans_eq ?_ rfl
      · ring
      · have hratio : t / (1 + t) ^ 2 ≤ 1 / (1 + t) := by
          apply (div_le_div_iff₀ (sq_pos_of_pos hs) hs).mpr
          nlinarith
        have h := mul_le_mul_of_nonneg_right hratio
          (by positivity : 0 ≤ 8 * Real.exp (1 / 2) * Real.exp (-z))
        grind
    have he : spatialUnaryWeight lam t x y = unaryScaleDensity (lam * spatialSquaredDistance x y) t := by
      unfold spatialUnaryWeight unaryScaleDensity
      rw [show -(t * lam * spatialSquaredDistance x y) = -(lam * spatialSquaredDistance x y * t) by ring]
    grind
  apply le_trans (setIntegral_mono_on (by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      unfold spatialUnaryWeight spatialSquaredDistance
      fun_prop) hInt.integrableOn
    measurableSet_Icc hbound)
  apply LE.le.trans_eq (integral_mono_measure Measure.restrict_le_self (ae_of_all _
    (fun y => by positivity)) hInt)
  rw [integral_const_mul, radial_gaussian_integral]

end

section
variable (d : ℕ)

theorem radial_gaussian_scale_normalization {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    (Real.sqrt (Real.pi / (lam * (1 + t) / 2))) ^ d =
      (Real.sqrt (2 * Real.pi / lam)) ^ d * (1 + t) ^ (-(d : ℝ) / 2) := by
  have hs : 0 < 1 + t := by linarith
  have harg : Real.pi / (lam * (1 + t) / 2) = (2 * Real.pi / lam) / (1 + t) := by
    field_simp
  rw [harg, Real.sqrt_div (by positivity), div_pow]
  have hden : (Real.sqrt (1 + t)) ^ d = (1 + t) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le]
    ring
  rw [hden, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hs.le, div_eq_mul_inv]

def spatialUnaryIntegralConstant : ℝ :=
  8 * Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi / spatialInterpolationLambda d)) ^ d

end

variable {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) {x : Covariate d}
  (hx : x ∈ spatialPatchBox d)
include hd ht hx

/-- Exact power-form unary spatial decay in Appendix A, proved from
actual Gaussian normalization and exponential-series domination. -/
theorem spatial_unary_patch_integral_decay :
    (∫ y in spatialPatchBox d, spatialUnaryWeight (spatialInterpolationLambda d) t x y) ≤
      spatialUnaryIntegralConstant d * (1 + t) ^ (-(d : ℝ) / 2 - 1) := by
  apply (spatial_unary_patch_integral_bound hd ht hx).trans_eq
  rw [radial_gaussian_scale_normalization d (by unfold spatialInterpolationLambda; positivity) ht]
  unfold spatialUnaryIntegralConstant
  rw [Real.rpow_sub (by linarith), Real.rpow_one]
  ring

/-- The other unary spatial estimate used in the L² covariance bound. -/
theorem spatial_scale_exponential_patch_integral_decay :
    (∫ y in spatialPatchBox d,
      t * Real.exp (-(t * spatialInterpolationLambda d * spatialSquaredDistance x y))) ≤
      (Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi / spatialInterpolationLambda d)) ^ d) *
        (1 + t) ^ (1 - (d : ℝ) / 2) := by
  let lam := spatialInterpolationLambda d
  let b := lam * (1 + t) / 2
  let A := t * Real.exp (1 / 2)
  have hlam : 0 < lam := by dsimp [lam, spatialInterpolationLambda]; positivity
  have hs : 0 < 1 + t := by linarith
  have hInt := (radial_gaussian_integrable b (by positivity) x).const_mul A
  have hActual : IntegrableOn (fun y => t * Real.exp (-(t * lam * spatialSquaredDistance x y)))
      (spatialPatchBox d) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold spatialSquaredDistance
    fun_prop
  have hBound (y : Covariate d) (hy : y ∈ spatialPatchBox d) :
      t * Real.exp (-(t * lam * spatialSquaredDistance x y)) ≤
      A * Real.exp (-b * spatialSquaredDistance x y) := by
    obtain ⟨ha, haHalf⟩ := spatial_patch_alpha_bounds hd hx hy
    have he : -(t * lam * spatialSquaredDistance x y) ≤
        1 / 2 + -b * spatialSquaredDistance x y := by
      dsimp [b]
      nlinarith
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) ht
    rw [Real.exp_add] at h
    linarith
  apply le_trans (setIntegral_mono_on hActual hInt.integrableOn measurableSet_Icc hBound)
  apply le_trans (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun y => by positivity)) hInt)
  rw [integral_const_mul, radial_gaussian_integral]
  rw [radial_gaussian_scale_normalization d hlam ht]
  rw [Real.rpow_sub hs, Real.rpow_one]
  have h := mul_le_mul_of_nonneg_right (show t ≤ 1 + t by linarith)
    (by positivity : 0 ≤ Real.exp (1 / 2) * (Real.sqrt (2 * Real.pi / lam)) ^ d /
      (1 + t) ^ ((d : ℝ) / 2))
  dsimp [A]
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hs.le]
  grind
end

/-! Genuine Gamma moments and polynomial-exponential tail integrals. These
are the analytic ingredients for the log-scale simplex tail in the spatial
interpolation construction. -/

section
variable {b : ℝ} (hb : 0 < b) (r : ℕ)
include hb

/-- The actual Gamma moment, with respect to Lebesgue measure on the positive
half-line. -/
theorem gamma_monomial_integrable :
    IntegrableOn (fun v : ℝ => v ^ r * Real.exp (-(b * v))) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := (r : ℝ)) (p := 1)
      (b := b) (by linarith) (by norm_num) hb

theorem gamma_monomial_integral :
    (∫ v : ℝ in Ici 0, v ^ r * Real.exp (-(b * v))) =
      (r.factorial : ℝ) / b ^ (r + 1) := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (r : ℝ) + 1)
    (r := b) (by positivity) hb
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [h]
  have he : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by norm_num
  rw [he, Real.rpow_natCast]
  ring

end

section
variable {b : ℝ} (hb : 0 < b) {A : ℝ} (m : ℕ)

/-- Translation of a genuine set integral; no integrability premise is
needed to identify the two Bochner integrals. -/
theorem integral_Ici_translate (f : ℝ → ℝ) :
    (∫ v : ℝ in Ici 0, f (A + v)) = ∫ u : ℝ in Ici A, f u := by
  have hp := (measurePreserving_add_left (volume : Measure ℝ) A).restrict_preimage
    (s := Ici A) measurableSet_Ici
  have hs : (fun v : ℝ => A + v) ⁻¹' Ici A = Ici 0 := by
    simp
  rw [hs] at hp
  exact hp.integral_comp (MeasurableEquiv.addLeft A).measurableEmbedding f

include hb

/-- Exact exponential tail of an integer-shape Gamma density. The right-hand
side is a finite polynomial, derived by translation and the binomial theorem. -/
theorem gamma_polynomial_tail_integral :
    (∫ u : ℝ in Ici A, u ^ m * Real.exp (-(b * u)) / (m.factorial : ℝ)) =
      Real.exp (-(b * A)) *
        ∑ l ∈ Finset.range (m + 1), A ^ l / ((l.factorial : ℝ) * b ^ (m + 1 - l)) := by
  rw [← integral_Ici_translate]
  have he : (fun v : ℝ => (A + v) ^ m * Real.exp (-(b * (A + v))) / (m.factorial : ℝ)) =
      fun v => (Real.exp (-(b * A)) / (m.factorial : ℝ)) *
        ∑ l ∈ Finset.range (m + 1),
          (A ^ l * (m.choose l : ℝ)) * (v ^ (m - l) * Real.exp (-(b * v))) := by
    funext v
    rw [show -(b * (A + v)) = -(b * A) + -(b * v) by ring, Real.exp_add,
      add_pow, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he, integral_const_mul, integral_finsetSum _ (fun l _ =>
    (gamma_monomial_integrable hb (m - l)).const_mul _)]
  simp_rw [integral_const_mul, gamma_monomial_integral hb]
  rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hfl : (l.factorial : ℝ) ≠ 0 := by positivity
  have hfr : ((m - l).factorial : ℝ) ≠ 0 := by positivity
  have hp := ne_of_gt hb
  have hchoose := Nat.cast_choose ℝ (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  grind

/-- The original tail integrand is genuinely integrable, including at an
arbitrary translated boundary. -/
theorem gamma_polynomial_tail_integrable :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-(b * u)) / (m.factorial : ℝ))
      (Ici A) := by
  have hp := (measurePreserving_add_left (volume : Measure ℝ) A).restrict_preimage
    (s := Ici A) measurableSet_Ici
  have hs : (fun v : ℝ => A + v) ⁻¹' Ici A = Ici 0 := by
    simp
  rw [hs] at hp
  apply (hp.integrable_comp_emb (MeasurableEquiv.addLeft A).measurableEmbedding).mp
  have gamma_translated_monomial_integrable :
      IntegrableOn (fun v : ℝ => (A + v) ^ m * Real.exp (-(b * v))) (Ici 0) := by
    have he : (fun v : ℝ => (A + v) ^ m * Real.exp (-(b * v))) =
        fun v => ∑ l ∈ Finset.range (m + 1),
          (A ^ l * (m.choose l : ℝ)) * (v ^ (m - l) * Real.exp (-(b * v))) := by
      funext v
      rw [add_pow, Finset.sum_mul]
      grind
    rw [he]
    exact integrable_finsetSum _ fun l _ => (gamma_monomial_integrable hb (m - l)).const_mul _
  convert gamma_translated_monomial_integrable.const_mul
      (Real.exp (-(b * A)) / (m.factorial : ℝ)) using 1
  funext v
  simp only [Function.comp_apply]
  rw [show -(b * (A + v)) = -(b * A) + -(b * v) by ring, Real.exp_add]
  ring

end

section
/-! Genuine product-Lebesgue exponential tails on a finite orthant. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exponentialOrthantMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Ici (0 : ℝ)))

instance exponentialOrthantMeasure_sigmaFinite : SigmaFinite (exponentialOrthantMeasure ι) := by
  unfold exponentialOrthantMeasure
  infer_instance

section
variable (b A : ℝ) (s : ι → ℝ)

def orthantExponential : ℝ := Real.exp (-(b * ∑ j, s j))

def orthantHeadTail : ℝ :=
  Real.exp (-(b * max A (∑ j, s j))) / b

def orthantCoordinateTail (j : ι) (s : ι → ℝ) : ℝ :=
  ∏ l, if l = j then (Ioi A).indicator (fun v : ℝ => Real.exp (-(b * v))) (s l)
    else Real.exp (-(b * s l))

end

theorem exponential_orthant_measure_eq_restrict :
    exponentialOrthantMeasure ι = volume.restrict (Ici (0 : ι → ℝ)) := by
  have hs : Ici (0 : ι → ℝ) = Set.univ.pi (fun _ : ι => Ici (0 : ℝ)) := by
    ext s
    simp only [mem_Ici, mem_pi, mem_univ, forall_true_left]
    rfl
  rw [hs]
  exact (Measure.restrict_pi_pi (μ := fun _ : ι => (volume : Measure ℝ)) _).symm

theorem orthant_exponential_product (b : ℝ) (s : ι → ℝ) :
    orthantExponential b s = ∏ j, Real.exp (-(b * s j)) := by
  unfold orthantExponential
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_neg_distrib]

section
variable {b : ℝ} (hb : 0 < b)
include hb

theorem scalar_exponential_integrable :
    IntegrableOn (fun v : ℝ => Real.exp (-(b * v))) (Ici 0) := by
  simpa only [pow_zero, one_mul] using gamma_monomial_integrable hb 0

theorem scalar_exponential_tail_integral (A : ℝ) :
    (∫ v : ℝ in Ici A, Real.exp (-(b * v))) = Real.exp (-(b * A)) / b := by
  simpa [div_eq_mul_inv] using gamma_polynomial_tail_integral hb 0

end

section
variable {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
include hb

theorem orthant_exponential_integrable :
    Integrable (orthantExponential b : (ι → ℝ) → ℝ) (exponentialOrthantMeasure ι) := by
  change Integrable (fun s : ι → ℝ => orthantExponential b s) (exponentialOrthantMeasure ι)
  simp_rw [orthant_exponential_product]
  exact Integrable.fintype_prod (𝕜 := ℝ)
    (f := fun (_ : ι) (v : ℝ) => Real.exp (-(b * v)))
    (μ := fun _ : ι => volume.restrict (Ici (0 : ℝ)))
    (fun _ => scalar_exponential_integrable hb)

theorem orthant_coordinate_tail_integrable {j : ι} :
    Integrable (orthantCoordinateTail b A j) (exponentialOrthantMeasure ι) := by
  unfold orthantCoordinateTail exponentialOrthantMeasure
  exact Integrable.fintype_prod (𝕜 := ℝ)
    (f := fun (l : ι) (v : ℝ) => if l = j then
      (Ioi A).indicator (fun v : ℝ => Real.exp (-(b * v))) v else Real.exp (-(b * v)))
    (μ := fun _ : ι => volume.restrict (Ici (0 : ℝ))) (fun l => by
      split_ifs
      · exact (scalar_exponential_integrable hb).indicator measurableSet_Ioi
      · exact scalar_exponential_integrable hb)

include hA in
theorem orthant_coordinate_tail_integral (j : ι) :
    (∫ s : ι → ℝ, orthantCoordinateTail b A j s ∂exponentialOrthantMeasure ι) =
      Real.exp (-(b * A)) / b ^ Fintype.card ι := by
  unfold orthantCoordinateTail exponentialOrthantMeasure
  rw [integral_fintype_prod_eq_prod (fun (l : ι) (v : ℝ) => if l = j then
    (Ioi A).indicator (fun v : ℝ => Real.exp (-(b * v))) v else Real.exp (-(b * v)))]
  have he : (fun l : ι => ∫ v : ℝ in Ici 0,
      if l = j then (Ioi A).indicator (fun v : ℝ => Real.exp (-(b * v))) v
      else Real.exp (-(b * v))) =
      fun l => if l = j then Real.exp (-(b * A)) / b else 1 / b := by
    funext l
    split_ifs
    · rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hs : Ioi A ∩ Ici (0 : ℝ) = Ioi A := by
        simp [*]
      rw [hs, ← integral_Ici_eq_integral_Ioi, scalar_exponential_tail_integral hb]
    · simpa using scalar_exponential_tail_integral hb (0 : ℝ)
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true]
  have hp : (∏ l ∈ (Finset.univ : Finset ι).erase j,
      if l = j then Real.exp (-(b * A)) / b else 1 / b) =
      (1 / b) ^ (Fintype.card ι - 1) := by
    trans ∏ _l ∈ (Finset.univ : Finset ι).erase j, (1 / b : ℝ)
    · apply Finset.prod_congr rfl
      grind
    simp [*]
  rw [hp]
  have hc := Fintype.card_pos_iff.mpr ⟨j⟩
  have hn : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hpow : b ^ Fintype.card ι = b ^ (Fintype.card ι - 1) * b := by
    grind
  rw [hpow, div_pow, one_pow]
  field_simp

theorem orthant_head_tail_le_exponential (A : ℝ) (s : ι → ℝ) :
    orthantHeadTail b A s ≤ orthantExponential b s / b := by
  unfold orthantHeadTail orthantExponential
  bound

omit hb

theorem orthant_coordinate_tail_nonnegative (b A : ℝ) (j : ι) (s : ι → ℝ) :
    0 ≤ orthantCoordinateTail b A j s := by
  apply Finset.prod_nonneg
  intro l _
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  positivity

/-- The cube part of the orthant has its actual product Lebesgue volume. -/
theorem orthant_cube_indicator_integrable (A C : ℝ) :
    Integrable ((Icc (0 : ι → ℝ) (fun _ => A)).indicator (fun _ => C))
      (exponentialOrthantMeasure ι) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  rw [IntegrableOn, exponential_orthant_measure_eq_restrict,
    Measure.restrict_restrict_of_subset (fun _ hs => hs.1)]
  exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)

include hA

theorem orthant_cube_indicator_integral (C : ℝ) :
    (∫ s : ι → ℝ, (Icc (0 : ι → ℝ) (fun _ => A)).indicator (fun _ => C) s
      ∂exponentialOrthantMeasure ι) = A ^ Fintype.card ι * C := by
  rw [integral_indicator measurableSet_Icc, exponential_orthant_measure_eq_restrict,
    Measure.restrict_restrict_of_subset (fun _ hs => hs.1), integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  have hvol := Real.volume_Icc_pi_toReal (a := (0 : ι → ℝ)) (b := fun _ => A)
    (fun _ => hA)
  simp [*]

include hb

/-- Actual product-measure tail bound. One coordinate is integrated exactly;
inside the remaining cube the conditional integral is constant-bounded, and
outside it a finite union of scalar exponential tails suffices. -/
theorem orthant_head_tail_integral_le :
    (∫ s : ι → ℝ, orthantHeadTail b A s ∂exponentialOrthantMeasure ι) ≤
      Real.exp (-(b * A)) *
        (A ^ Fintype.card ι / b + (Fintype.card ι : ℝ) / b ^ (Fintype.card ι + 1)) := by
  let cube := Icc (0 : ι → ℝ) (fun _ => A)
  let G := fun s : ι → ℝ => cube.indicator (fun _ => Real.exp (-(b * A)) / b) s +
    (1 / b) * ∑ j, orthantCoordinateTail b A j s
  have hdom : (orthantHeadTail b A : (ι → ℝ) → ℝ) ≤ᵐ[exponentialOrthantMeasure ι] G := by
    filter_upwards [by
        rw [exponential_orthant_measure_eq_restrict]
        exact ae_restrict_mem measurableSet_Ici] with s hs
    have hsum : 0 ≤ ∑ j, orthantCoordinateTail b A j s :=
      Finset.sum_nonneg fun j _ => orthant_coordinate_tail_nonnegative b A j s
    by_cases hcube : s ∈ cube
    · simp only [G, Set.indicator_of_mem hcube]
      have h : orthantHeadTail b A s ≤ Real.exp (-(b * A)) / b := by
        apply div_le_div_of_nonneg_right _ hb.le
        bound
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / b) hsum]
    · have hex : ∃ j, A < s j := by
        by_contra h
        apply hcube
        refine ⟨hs, ?_⟩
        intro j
        exact le_of_not_gt (fun hj => h ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := hex
      have hterm :=
        Finset.single_le_sum (fun l _ => orthant_coordinate_tail_nonnegative b A l s)
          (Finset.mem_univ j)
      have orthant_coordinate_tail_eq_exponential :
          orthantCoordinateTail b A j s = orthantExponential b s := by
        rw [orthant_exponential_product]
        apply Finset.prod_congr rfl
        simp [*]
      rw [orthant_coordinate_tail_eq_exponential] at hterm
      simp only [G, Set.indicator_of_notMem hcube, zero_add]
      have h := orthant_head_tail_le_exponential hb A s
      have hm := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ 1 / b)
      grind
  have h := integral_mono_ae (by
      exact ((orthant_exponential_integrable hb).div_const b).mono'
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.max (continuous_finsetSum _ fun j _ => continuous_apply j))).neg).div_const
            b).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by unfold orthantHeadTail; positivity)]
          exact orthant_head_tail_le_exponential hb A s))
            ((orthant_cube_indicator_integrable A _).add
              ((integrable_finsetSum _ fun j _ => orthant_coordinate_tail_integrable hb).const_mul _)) hdom
  dsimp [G] at h
  rw [integral_add (orthant_cube_indicator_integrable A _)
    ((integrable_finsetSum _ fun j _ => orthant_coordinate_tail_integrable hb).const_mul _),
    orthant_cube_indicator_integral hA, integral_const_mul,
    integral_finsetSum _ (fun j _ => orthant_coordinate_tail_integrable hb)] at h
  simp_rw [orthant_coordinate_tail_integral hb hA] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  convert h using 1 <;> rw [pow_succ] <;> ring

/-- The actual tail integrand on a distinguished coordinate and a finite
vector of further coordinates. -/
def orthantSumTail (b A : ℝ) (z : ℝ × (ι → ℝ)) : ℝ :=
  if A ≤ z.1 + ∑ j, z.2 j then Real.exp (-(b * (z.1 + ∑ j, z.2 j))) else 0

omit hA

theorem orthant_sum_tail_integrable (A : ℝ) :
    Integrable (orthantSumTail b A : (ℝ × (ι → ℝ)) → ℝ)
      ((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure ι)) := by
  have hbase := (scalar_exponential_integrable hb).mul_prod (orthant_exponential_integrable (ι := ι) hb)
  have he : (fun z : ℝ × (ι → ℝ) => Real.exp (-(b * z.1)) * orthantExponential b z.2) =
      fun z => Real.exp (-(b * (z.1 + ∑ j, z.2 j))) := by
    funext z
    unfold orthantExponential
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hbase
  convert hbase.indicator
    (measurableSet_le measurable_const
      (measurable_fst.add (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))) using 1
  rfl

theorem orthant_sum_tail_integral_eq (A : ℝ) :
    (∫ z : ℝ × (ι → ℝ), orthantSumTail b A z
      ∂((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure ι))) =
      ∫ s : ι → ℝ, orthantHeadTail b A s ∂exponentialOrthantMeasure ι := by
  rw [integral_prod_symm _ (orthant_sum_tail_integrable hb A)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    have he : (fun v : ℝ => orthantSumTail b A (v, s)) =
        fun v => (Ici (A - ∑ j, s j)).indicator
          (fun v : ℝ => Real.exp (-(b * (v + ∑ j, s j)))) v := by
      funext v
      have hh : A ≤ v + ∑ j, s j ↔ A - ∑ j, s j ≤ v := by simp
      simp only [orthantSumTail, Set.indicator, mem_Ici, hh]
    dsimp only
    have orthant_head_tail_scalar_integral (A S : ℝ) :
        (∫ v : ℝ in Ici 0,
          (Ici (A - S)).indicator (fun v : ℝ => Real.exp (-(b * (v + S)))) v) =
          Real.exp (-(b * max A S)) / b := by
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.Ici_inter_Ici]
      have he : (fun v : ℝ => Real.exp (-(b * (v + S)))) =
          fun v => Real.exp (-(b * S)) * Real.exp (-(b * v)) := by
        funext v
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, integral_const_mul, scalar_exponential_tail_integral hb,
          div_eq_mul_inv, ← mul_assoc, ← Real.exp_add]
      grind
    rw [he, orthant_head_tail_scalar_integral]
    rfl

include hA

end

variable {m : ℕ} {b A : ℝ} (hb : (1 / 2 : ℝ) ≤ b) (hA : 0 ≤ A)
include hb hA in
/-- Uniform scale-simplex tail bound with the correct polynomial degree:
there is one fewer polynomial power than there are coordinates. -/
theorem orthant_sum_tail_integral_uniform :
    (∫ z : ℝ × (ι → ℝ), orthantSumTail b A z
      ∂((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure ι))) ≤
      8 ^ (Fintype.card ι + 1) * Real.exp (-(b * A)) * (1 + A) ^ Fintype.card ι := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hinv : 1 / b ≤ (2 : ℝ) := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb
  have hpow : (1 / b) ^ (Fintype.card ι + 1) ≤ (2 : ℝ) ^ (Fintype.card ι + 1) :=
    pow_le_pow_left₀ (by positivity) hinv _
  have htwo : (2 : ℝ) ≤ 2 ^ (Fintype.card ι + 1) := by
    bound
  have hAone : 1 ≤ (1 + A) ^ Fintype.card ι := one_le_pow₀ (by linarith)
  have hfirst : A ^ Fintype.card ι / b ≤
      2 ^ (Fintype.card ι + 1) * (1 + A) ^ Fintype.card ι := by
    have h := mul_le_mul (pow_le_pow_left₀ hA (by linarith) _) (hinv.trans htwo) (by positivity : 0 ≤ 1 / b)
      (by positivity : 0 ≤ (1 + A) ^ Fintype.card ι)
    grind
  have hsecond : (Fintype.card ι : ℝ) / b ^ (Fintype.card ι + 1) ≤
      (Fintype.card ι : ℝ) * 2 ^ (Fintype.card ι + 1) * (1 + A) ^ Fintype.card ι := by
    have h := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
    have hh := mul_le_mul_of_nonneg_left hAone
      (by positivity : 0 ≤ (Fintype.card ι : ℝ) * 2 ^ (Fintype.card ι + 1))
    rw [div_pow, one_pow] at h
    grind
  have hconst : ((Fintype.card ι : ℝ) + 1) * 2 ^ (Fintype.card ι + 1) ≤
      (8 : ℝ) ^ (Fintype.card ι + 1) := by
    let m' := Fintype.card ι
    have nat_add_two_le_four_pow : (m' : ℝ) + 2 ≤ (4 : ℝ) ^ (m' + 1) := by
      induction m' with
      | zero => norm_num
      | succ m' ih =>
        rw [Nat.cast_succ, show m' + 1 + 1 = (m' + 1) + 1 by omega, pow_succ]
        linarith
    have h := mul_le_mul_of_nonneg_right nat_add_two_le_four_pow
      (by positivity : 0 ≤ (2 : ℝ) ^ (Fintype.card ι + 1))
    rw [← mul_pow] at h
    norm_num only at h
    nlinarith
  have hsum : A ^ Fintype.card ι / b + (Fintype.card ι : ℝ) / b ^ (Fintype.card ι + 1) ≤
      8 ^ (Fintype.card ι + 1) * (1 + A) ^ Fintype.card ι := by
    have h := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (1 + A) ^ Fintype.card ι)
    nlinarith
  have h := mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg (-(b * A)))
  apply le_trans (show (∫ z : ℝ × (ι → ℝ), orthantSumTail b A z
    ∂((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure ι))) ≤
    Real.exp (-(b * A)) *
      (A ^ Fintype.card ι / b + (Fintype.card ι : ℝ) / b ^ (Fintype.card ι + 1)) by
    rw [orthant_sum_tail_integral_eq hbpos]
    exact orthant_head_tail_integral_le hbpos hA)
  linarith

/-- The simplex tail written directly in the original finite vector space. -/
def finiteOrthantTail {q : ℕ} (b A : ℝ) (s : Fin q → ℝ) : ℝ :=
  if A ≤ ∑ j, s j then Real.exp (-(b * ∑ j, s j)) else 0

theorem finite_orthant_tail_split_integral (b A : ℝ) :
    (∫ s : Fin (m + 1) → ℝ, finiteOrthantTail b A s
      ∂exponentialOrthantMeasure (Fin (m + 1))) =
      ∫ z : ℝ × (Fin m → ℝ), orthantSumTail b A z
      ∂((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure (Fin m))) := by
  unfold exponentialOrthantMeasure
  rw [← ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm).integral_comp']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      finiteOrthantTail, orthantSumTail, Fin.sum_univ_succ, Fin.insertNth_zero,
      Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]

theorem finite_orthant_tail_integrable (hb : 0 < b) (A : ℝ) :
    Integrable (finiteOrthantTail b A : (Fin (m + 1) → ℝ) → ℝ)
      (exponentialOrthantMeasure (Fin (m + 1))) := by
  apply ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurableEmbedding).mp
  convert orthant_sum_tail_integrable (ι := Fin m) hb A using 1
  · funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      finiteOrthantTail, orthantSumTail, Fin.sum_univ_succ, Fin.insertNth_zero,
      Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
  rfl

include hb hA

end

/-! Genuine Euclidean exponential spatial-kernel integrals. -/

section
variable {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) (x y : Covariate d)

/-- The exact Euclidean distance in the source's actual coordinate space. -/
def exactEuclideanDistance : ℝ :=
  Real.sqrt (spatialSquaredDistance x y)

theorem exactEuclideanDistance_nonneg :
    0 ≤ exactEuclideanDistance x y := Real.sqrt_nonneg _

theorem exactEuclideanDistance_eq_norm :
    exactEuclideanDistance x y = ‖WithLp.toLp 2 (y-x)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold exactEuclideanDistance spatialSquaredDistance
  simp

theorem exactEuclideanDistance_continuous :
    Continuous (fun xy : Covariate d × Covariate d => exactEuclideanDistance xy.1 xy.2) := by
  unfold exactEuclideanDistance spatialSquaredDistance
  fun_prop

/-- A fixed genuine Haar/Gamma constant depending only on dimension. -/
def spatialExponentialConstant (d : ℕ) : ℝ :=
  (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.Gamma d

include hd hN

/-- The source coordinate exponential kernel is genuinely integrable at every center. -/
theorem exactEuclideanDistance_exponential_integrable :
    Integrable (fun y => Real.exp (-(N * exactEuclideanDistance x y))) volume := by
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-(N * ‖x‖))) volume := by
    let := Fin.pos_iff_nonempty.mp hd
    apply (integrable_fun_norm_addHaar volume (f := fun r : ℝ => Real.exp (-(N*r)))).2
    simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
      Real.rpow_natCast, Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
          (s := ((d-1 : ℕ) : ℝ)) (p := 1) (b := N) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0)
            (Nat.cast_nonneg _))
            (by norm_num) hN
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at hi
  have hi0 : Integrable (fun z : Covariate d => Real.exp (-(N * ‖WithLp.toLp 2 z‖))) volume := by
    solve_by_elim
  simpa only [exactEuclideanDistance_eq_norm] using hi0.comp_sub_right x

/-- Exact translated source-coordinate integral, using the true Euclidean measure equivalence. -/
theorem exactEuclideanDistance_exponential_integral :
    (∫ y, Real.exp (-(N * exactEuclideanDistance x y))) = spatialExponentialConstant d / N^d := by
  simp_rw [exactEuclideanDistance_eq_norm]
  rw [integral_sub_right_eq_self (μ := volume) (fun z : Covariate d => Real.exp (-(N * ‖WithLp.toLp 2 z‖)))]
  apply ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(N * ‖z‖)))).trans
  let := Fin.pos_iff_nonempty.mp hd
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => Real.exp (-(N*r)))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he (r : ℝ) : r^(d-1) = r^((d : ℝ)-1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  simp_rw [he]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hdR hN, Real.rpow_natCast]
  unfold spatialExponentialConstant
  ring

end

/-- A true exponential-series estimate absorbs the quadratic pair defect. -/
theorem pair_defect_exponential_absorption {t : ℝ} (ht : 0 ≤ t) :
    (1+t)^2 * Real.exp (-(2*t)) ≤ 6 * Real.exp (-t) := by
  have hp := Real.pow_div_factorial_le_exp t ht 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, mul_one] at hp
  have h1 := Real.one_le_exp_iff.mpr ht
  have hpoly : (1+t)^2 ≤ 6 * Real.exp t := by nlinarith [sq_nonneg (t-1)]
  have hh := mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg (-(2*t)))
  rw [mul_assoc, ← Real.exp_add, show t + -(2*t) = -t by ring] at hh
  order

section
variable (d : ℕ)

theorem spatialExponentialConstant_nonneg : 0 ≤ spatialExponentialConstant d := by
  unfold spatialExponentialConstant
  positivity

theorem spatialPatchBox_volume : volume (spatialPatchBox d) = (2 : ℝ≥0∞)^d := by
  simp only [spatialPatchBox, Real.volume_Icc_pi, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem spatialPatchBox_real_volume : volume.real (spatialPatchBox d) = (2 : ℝ)^d := by
  rw [measureReal_def, spatialPatchBox_volume, ENNReal.toReal_pow]
  norm_num

end

instance spatialPatchBox_isFinite (d : ℕ) :
    IsFiniteMeasure (volume.restrict (spatialPatchBox d)) := by
  constructor
  rw [Measure.restrict_apply_univ, spatialPatchBox_volume]
  finiteness

section
variable (T0 N r : ℝ) {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T)
include hd hT

/-- Actual bounded-domain pair integration loses only the first point's volume. -/
theorem exactEuclideanDistance_pair_exponential_integral_le
    (S : Set (Covariate d)) (hfinite : volume S < ∞) :
    (∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))
      ∂(volume.restrict S).prod (volume.restrict S)) ≤ volume.real S * spatialExponentialConstant d / T^d := by
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hfinite⟩
  have hi : Integrable (fun xy : Covariate d × Covariate d =>
      Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))) (μ.prod μ) :=
    Integrable.of_bound
      (exactEuclideanDistance_continuous (d := d) |>.const_mul
        T |>.neg |>.rexp).measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun xy => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le (exactEuclideanDistance_nonneg _ _))))
  rw [integral_prod _ hi]
  have hb (x : Covariate d) :
      (∫ y, Real.exp (-(T*exactEuclideanDistance x y)) ∂μ) ≤ spatialExponentialConstant d / T^d :=
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (exactEuclideanDistance_exponential_integrable hd hT x)).trans_eq
        (exactEuclideanDistance_exponential_integral hd hT x)
  apply LE.le.trans_eq (integral_mono hi.integral_prod_left (integrable_const _) hb)
  simp only [integral_const, smul_eq_mul, μ, measureReal_def, Measure.restrict_apply_univ]; ring

/-! Genuine scalar pair Laplace kernels and fine-tail spatial integrability. -/

/-- The true scalar pair kernel from the source integral. -/
def pairLaplaceKernel : ℝ := ∫ T in (0 : ℝ)..N, T * Real.exp (-(T*r))

/-- The true fine alias Laplace kernel. -/
def fineAliasLaplaceKernel : ℝ := ∫ T in T0..N, T * Real.exp (-(T*r))

end

section
variable {r : ℝ} (hr : 0 < r) {T0 N A : ℝ} {d : ℕ}

theorem exactEuclideanDistance_eq_euclideanNorm (x y : Covariate d) :
    exactEuclideanDistance x y = euclideanNorm (fun i => x i - y i) := by
  unfold exactEuclideanDistance spatialSquaredDistance euclideanNorm
  grind

include hr

/-- The actual complete positive-tail Laplace integral. -/
theorem laplace_linear_tail_integral :
    (∫ T : ℝ in Ici A, T * Real.exp (-(T*r))) =
      (1 + A*r) * Real.exp (-(A*r)) / r^2 := by
  have he : (∫ T : ℝ in Ici A, T * Real.exp (-(T*r))) =
      Real.exp (-(r*A)) * (1/r^2 + A/r) := by
    simpa [Finset.sum_range_succ, mul_comm] using gamma_polynomial_tail_integral hr 1
  grind

theorem laplace_linear_tail_integrable :
    IntegrableOn (fun T : ℝ => T * Real.exp (-(T*r))) (Ici A) := by
  simpa [mul_comm] using gamma_polynomial_tail_integrable hr 1

/-- Actual finite Laplace integration, derived by subtracting two genuine complete tails. -/
theorem pairLaplaceKernel_formula :
    pairLaplaceKernel N r = (1 - (1+N*r)*Real.exp (-(N*r))) / r^2 := by
  unfold pairLaplaceKernel
  rw [← intervalIntegral.integral_Ici_sub_Ici'
    (laplace_linear_tail_integrable hr) (laplace_linear_tail_integrable hr),
    laplace_linear_tail_integral hr, laplace_linear_tail_integral hr]
  simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one]
  ring

omit hr in
/-- The exact count-two cancellation identity, including zero distance. -/
theorem pairLaplaceKernel_defect {r : ℝ} (hr : 0 ≤ r) :
    1 - r^2 * pairLaplaceKernel N r = (1+N*r) * Real.exp (-(N*r)) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · rw [pairLaplaceKernel_formula (lt_of_le_of_ne hr (Ne.symm hr0))]
    field_simp
    ring

omit hr

/-- Fine Laplace integration is nonnegative and bounded by its complete tail. -/
theorem fineAliasLaplaceKernel_nonneg_le {T0 N : ℝ} (hr : 0 < r) (hT0 : 0 ≤ T0) (hN : T0 ≤ N) :
    0 ≤ fineAliasLaplaceKernel T0 N r ∧
      fineAliasLaplaceKernel T0 N r ≤ (1+T0*r)*Real.exp (-(T0*r))/r^2 := by
  constructor
  · unfold fineAliasLaplaceKernel
    apply intervalIntegral.integral_nonneg hN
    intro T hT
    exact mul_nonneg (hT0.trans hT.1) (Real.exp_pos _).le
  · have fineAliasLaplaceKernel_formula :
        fineAliasLaplaceKernel T0 N r =
          ((1+T0*r)*Real.exp (-(T0*r)) - (1+N*r)*Real.exp (-(N*r))) / r^2 := by
      unfold fineAliasLaplaceKernel
      rw [← intervalIntegral.integral_Ici_sub_Ici'
        (laplace_linear_tail_integrable hr) (laplace_linear_tail_integrable hr),
        laplace_linear_tail_integral hr, laplace_linear_tail_integral hr]
      ring
    rw [fineAliasLaplaceKernel_formula]
    have hpos : 0 ≤ (1+N*r)*Real.exp (-(N*r)) := by
      have hn0 := hT0.trans hN
      positivity
    bound

theorem fineAliasLaplaceKernel_measurable (hN : T0 ≤ N) :
    Measurable (fineAliasLaplaceKernel T0 N) := by
  unfold fineAliasLaplaceKernel
  simp_rw [intervalIntegral.integral_of_le hN]
  have hm : Measurable (fun rt : ℝ × ℝ => rt.2 * Real.exp (-(rt.2*rt.1))) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- A true complete-space radial constant for the fine alias tail. -/
def spatialInverseFourConstant (d : ℕ) : ℝ :=
  (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ((d-5).factorial : ℝ)

private theorem radial_inverse_four_monomial (hd : 4 < d) {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    r^(d-1) * (Real.exp (-(T*r))/r^4) = r^(d-5) * Real.exp (-(T*r)) := by
  trans (r^(d-1)/r^4) * Real.exp (-(T*r))
  · ring
  rw [show d-1 = d-5+4 by omega, pow_add]
  field_simp

end

section
variable {d : ℕ} (hd : 4 < d) {T0 N : ℝ} (hT0 : 0 < T0) (hN : T0 ≤ N) {T : ℝ} (hT : 0 < T)
include hd hT

omit hT
include hT0 hN

/-- The actual finite fine alias kernel has the source complete-space squared L² bound. -/
theorem euclidean_fineAlias_squared_integrable_and_integral_le :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) => (fineAliasLaplaceKernel T0 N ‖z‖)^2) volume ∧
      (∫ z : EuclideanSpace ℝ (Fin d), (fineAliasLaplaceKernel T0 N ‖z‖)^2) ≤
        6 * spatialInverseFourConstant d / T0^(d-4) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have henv : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(T0*‖z‖))/‖z‖^4) volume := by
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    apply (integrable_fun_norm_addHaar volume (f := fun r : ℝ => Real.exp (-(T0*r))/r^4)).2
    apply ((gamma_monomial_integrable hT0 (d-5)).mono_set Ioi_subset_Ici_self).congr_fun _ measurableSet_Ioi
    intro r hr
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    exact (radial_inverse_four_monomial hd hr.ne' T0).symm
  have hb : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
      (fineAliasLaplaceKernel T0 N ‖z‖)^2 ≤ 6 * (Real.exp (-(T0*‖z‖))/‖z‖^4) := by
    filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ (Fin d))] with z hz
    have hr := norm_pos_iff.mpr hz
    have hw := fineAliasLaplaceKernel_nonneg_le hr hT0.le hN
    have hp := pair_defect_exponential_absorption (mul_nonneg hT0.le hr.le)
    apply le_trans (pow_le_pow_left₀ hw.1 hw.2 2)
    calc
      _ = (1+T0*‖z‖)^2 * Real.exp (-(2*T0*‖z‖)) / ‖z‖^4 := by
        rw [div_pow, mul_pow, ← Real.exp_nat_mul,
          show (‖z‖^2)^2 = ‖z‖^4 by ring,
          show ((2 : ℕ) : ℝ) * -(T0*‖z‖) = -(2*T0*‖z‖) by ring]
      _ ≤ 6 * Real.exp (-(T0*‖z‖)) / ‖z‖^4 :=
        div_le_div_of_nonneg_right (by grind) (by positivity)
      _ = _ := by ring
  have hi :=
    (henv.const_mul 6).mono'
      (((fineAliasLaplaceKernel_measurable hN).comp continuous_norm.measurable).pow_const
        2).aestronglyMeasurable (hb.mono fun z hz => by
      simp [*])
  refine ⟨hi, ?_⟩
  calc
    _ ≤ _ :=
      integral_mono_ae hi (henv.const_mul 6) hb
    _ = _ := by
      have euclidean_inverse_four_exponential_integral :
          (∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(T0*‖z‖))/‖z‖^4) =
            spatialInverseFourConstant d / T0^(d-4) := by
        let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
        rw [integral_fun_norm_addHaar volume (fun r : ℝ => Real.exp (-(T0*r))/r^4)]
        simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
        rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => radial_inverse_four_monomial hd hr.ne' T0), ← integral_Ici_eq_integral_Ioi, gamma_monomial_integral hT0, show d-5+1 = d-4 by omega]
        unfold spatialInverseFourConstant
        ring
      rw [integral_const_mul, euclidean_inverse_four_exponential_integral]; ring

/-- The same genuine fine-alias squared bound in actual source coordinates and at every center. -/
theorem fineAlias_spatial_squared_integrable_and_integral_le
    (x : Covariate d) :
    Integrable (fun y => (fineAliasLaplaceKernel T0 N (exactEuclideanDistance x y))^2) volume ∧
      (∫ y, (fineAliasLaplaceKernel T0 N (exactEuclideanDistance x y))^2) ≤
        6 * spatialInverseFourConstant d / T0^(d-4) := by
  have he := euclidean_fineAlias_squared_integrable_and_integral_le hd hT0 hN
  have hi := he.1
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at hi
  have hi0 : Integrable (fun z : Covariate d => (fineAliasLaplaceKernel T0 N ‖WithLp.toLp 2 z‖)^2) volume := by
    solve_by_elim
  refine ⟨by simpa only [exactEuclideanDistance_eq_norm] using hi0.comp_sub_right x, ?_⟩
  simp_rw [exactEuclideanDistance_eq_norm]
  rw [integral_sub_right_eq_self (μ := volume) (fun z : Covariate d => (fineAliasLaplaceKernel T0 N ‖WithLp.toLp 2 z‖)^2)]
  exact ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin d) => (fineAliasLaplaceKernel T0 N ‖z‖)^2)).trans_le he.2

end

/-! Actual independent spatial-coordinate projections and pair integrations. -/

section
variable {I J E : Type*} [Fintype I] [Fintype J] [MeasurableSpace E]

/-- Scaling each genuine finite coordinate measure scales its product by the cardinal power. -/
theorem spatialPi_const_smul
    {π : Measure E} [SigmaFinite π] {c : ℝ≥0∞} [SigmaFinite (c • π)] :
    Measure.pi (fun _ : J => c • π) = c^(Fintype.card J) • Measure.pi (fun _ : J => π) := by
  classical
  apply Measure.pi_eq (μ := fun _ : J => c • π)
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end

/-- The actual uniform probability law on the source local cube. -/
def spatialPatchProbability (d : ℕ) : Measure (Covariate d) :=
  ((2 : ℝ≥0∞)^d)⁻¹ • volume.restrict (spatialPatchBox d)

instance spatialPatchProbability_isProbability (d : ℕ) : IsProbabilityMeasure (spatialPatchProbability d) := by
  constructor
  rw [spatialPatchProbability, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, spatialPatchBox_volume]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem spatialPatchProbability_le_volume {d : ℕ} : spatialPatchProbability d ≤ volume := by
  intro S
  rw [spatialPatchProbability, Measure.smul_apply, smul_eq_mul]
  exact (mul_le_of_le_one_left (show 0 ≤ (volume.restrict (spatialPatchBox d)) S from zero_le)
    (ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))).trans (Measure.restrict_le_self S)

section
variable {J E : Type*} [Fintype J] [MeasurableSpace E] (π : Measure E)
  [IsProbabilityMeasure π] (q : Fin 4 ↪ J) {i j : J} (hij : i ≠ j) {F : E × E → ℝ}
  (hF : Measurable F)
include hij

/-- Actual distinct-coordinate pair evaluation preserves the true independent product law. -/
theorem spatialPi_pair_preserving :
    MeasurePreserving (fun U : J → E => (U i, U j))
      (Measure.pi (fun _ : J => π)) (π.prod π) := by
  classical
  let e : Fin 2 ↪ J := ⟨![i,j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have spatialPi_projection_preserving :
      MeasurePreserving (fun U : J → E => fun i => U (e i))
        (Measure.pi (fun _ : J => π)) (Measure.pi (fun _ : (Fin 2) => π)) := by
    have hc : iIndepFun (fun j (U : J → E) => U j) (Measure.pi (fun _ : J => π)) :=
      iIndepFun_pi (X := fun _ : J => (id : E → E)) (fun _ => aemeasurable_id)
    have hs := iIndepFun.precomp e.injective hc
    refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i)), ?_⟩
    simpa only [(measurePreserving_eval (fun _ : J => π) _).map_eq] using (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)).mp hs
  convert (measurePreserving_finTwoArrow π).comp spatialPi_projection_preserving using 1
  rfl

include hF

/-- Genuine integration through an actual pair projection. -/
theorem spatialPi_pair_integral :
    (∫ U : J → E, F (U i, U j) ∂Measure.pi (fun _ : J => π)) = ∫ z, F z ∂π.prod π := by
  have hp := spatialPi_pair_preserving π hij
  exact (integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
    (congrArg (fun μ : Measure (E × E) => ∫ z, F z ∂μ) hp.map_eq)

omit hij hF

include hF in
/-- Genuine factorization of functions of two disjoint iid coordinate pairs. -/
theorem spatialPi_two_pair_functions_factor :
    (∫ U : J → E, F (U (q 0), U (q 1)) * F (U (q 2), U (q 3))
      ∂Measure.pi (fun _ : J => π)) = (∫ xy, F xy ∂π.prod π)^2 := by
  have hc : iIndepFun (fun j (U : J → E) => U j) (Measure.pi (fun _ : J => π)) :=
    iIndepFun_pi (X := fun _ : J => (id : E → E)) (fun _ => aemeasurable_id)
  have hne (i j : Fin 4) (h : i ≠ j) := fun he => h (q.injective he)
  have hind0 := hc.indepFun_prodMk_prodMk (fun j => measurable_pi_apply j)
    (q 0) (q 1) (q 2) (q 3)
    (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide))
  have he := (hind0.comp hF hF).integral_mul_eq_mul_integral
    (hF.comp ((measurable_pi_apply (q 0)).prodMk (measurable_pi_apply (q 1)))).aestronglyMeasurable
    (hF.comp ((measurable_pi_apply (q 2)).prodMk (measurable_pi_apply (q 3)))).aestronglyMeasurable
  change (∫ U : J → E, F (U (q 0), U (q 1)) * F (U (q 2), U (q 3))
    ∂Measure.pi (fun _ : J => π)) = _ at he
  simp only [Function.comp_def] at he
  rw [spatialPi_pair_integral π (hne 0 1 (by decide)) hF,
    spatialPi_pair_integral π (hne 2 3 (by decide)) hF] at he
  linarith

end

section
/-! Actual multivariable logarithmic change of variables for the cardinal
scale integrals. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (s : ι → ℝ)

def exponentialScaleMap : ι → ℝ := fun j => Real.exp (s j) - 1

def exponentialScaleDerivative : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun j => Real.exp (s j) • ContinuousLinearMap.proj j)

theorem exponential_scale_hasFDerivAt :
    HasFDerivAt exponentialScaleMap (exponentialScaleDerivative s) s := by
  apply hasFDerivAt_pi.mpr
  intro j
  have h : HasFDerivAt (fun x : ι → ℝ => Real.exp (x j))
      (Real.exp (s j) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)) s := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (s j)).comp_hasFDerivAt s (hasFDerivAt_apply j s)
  exact h.sub_const 1

theorem exponential_scale_derivative_det :
    (exponentialScaleDerivative s).det = ∏ j, Real.exp (s j) := by
  have he : (exponentialScaleDerivative s).toLinearMap =
      LinearMap.pi (fun j => ((Real.exp (s j)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj j)) := by
    ext v j
    rfl
  change (exponentialScaleDerivative s).toLinearMap.det = _
  rw [he, LinearMap.det_pi]
  simp

end

theorem exponential_scale_injective : Function.Injective (exponentialScaleMap : (ι → ℝ) → (ι → ℝ)) := by
  intro s t h
  funext j
  apply Real.exp_injective
  have hj := congrFun h j
  change Real.exp (s j) - 1 = Real.exp (t j) - 1 at hj
  linarith

theorem exponential_scale_image_orthant :
    exponentialScaleMap '' Ici (0 : ι → ℝ) = Ici (0 : ι → ℝ) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    intro j
    change 0 ≤ Real.exp (s j) - 1
    linarith [Real.one_le_exp_iff.mpr (hs j)]
  · intro ht
    refine ⟨fun j => Real.log (1 + t j), ?_, ?_⟩
    · intro j
      have htj : (0 : ℝ) ≤ t j := ht j
      exact Real.log_nonneg (by linarith)
    · funext j
      have htj : (0 : ℝ) ≤ t j := ht j
      change Real.exp (Real.log (1 + t j)) - 1 = t j
      rw [Real.exp_log (by linarith)]
      ring

variable {m q : ℕ} (b A : ℝ) {f : (ι → ℝ) → ℝ}

/-- Change of variables for every actual Bochner integrand, over the entire
positive orthant. -/
theorem integral_exponential_scale_change :
    (∫ t : ι → ℝ in Ici 0, f t) =
      ∫ s : ι → ℝ in Ici 0, (∏ j, Real.exp (s j)) * f (exponentialScaleMap s) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ι → ℝ))
    (s := Ici 0) measurableSet_Ici
    (fun s _ => (exponential_scale_hasFDerivAt s).hasFDerivWithinAt)
    exponential_scale_injective.injOn f
  rw [exponential_scale_image_orthant] at h
  have hdet : ∀ s : ι → ℝ, |(exponentialScaleDerivative s).det| = ∏ j, Real.exp (s j) := by
    intro s
    rw [exponential_scale_derivative_det, abs_of_nonneg (Finset.prod_nonneg (fun j _ => Real.exp_nonneg _))]
  simp [*]

theorem integrableOn_exponential_scale_change_iff :
    IntegrableOn f (Ici 0) ↔
      IntegrableOn (fun s : ι → ℝ => (∏ j, Real.exp (s j)) * f (exponentialScaleMap s)) (Ici 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (ι → ℝ))
    (s := Ici 0) measurableSet_Ici
    (fun s _ => (exponential_scale_hasFDerivAt s).hasFDerivWithinAt)
    exponential_scale_injective.injOn f
  rw [exponential_scale_image_orthant] at h
  have hdet : ∀ s : ι → ℝ, |(exponentialScaleDerivative s).det| = ∏ j, Real.exp (s j) := by
    intro s
    rw [exponential_scale_derivative_det, abs_of_nonneg (Finset.prod_nonneg (fun j _ => Real.exp_nonneg _))]
  simp [*]

/-- The closed logarithmic scale tail with its actual power-law integrand. -/
def logScaleTail (t : ι → ℝ) : ℝ :=
  if A ≤ ∑ j, Real.log (1 + t j) then ∏ j, (1 + t j) ^ (-b - 1 : ℝ) else 0

theorem log_scale_tail_change_pointwise {s : ι → ℝ} :
    (∏ j, Real.exp (s j)) * logScaleTail b A (exponentialScaleMap s) =
      if A ≤ ∑ j, s j then Real.exp (-(b * ∑ j, s j)) else 0 := by
  have he : ∀ j : ι, 1 + exponentialScaleMap s j = Real.exp (s j) := by
    intro j
    unfold exponentialScaleMap
    ring
  unfold logScaleTail
  simp_rw [he, Real.log_exp]
  split_ifs
  · rw [← Finset.prod_mul_distrib]
    have hp : ∀ j : ι, Real.exp (s j) * Real.exp (s j) ^ (-b - 1 : ℝ) =
        Real.exp (-(b * s j)) := by
      intro j
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hp]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  ring

theorem finite_log_scale_tail_integral :
    (∫ t : Fin q → ℝ in Ici 0, logScaleTail b A t) =
      ∫ s : Fin q → ℝ, finiteOrthantTail b A s ∂exponentialOrthantMeasure (Fin q) := by
  rw [integral_exponential_scale_change, exponential_orthant_measure_eq_restrict]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => log_scale_tail_change_pointwise b A

/-- Quantitative logarithmic-simplex tail with the actual scale Jacobian. -/
theorem finite_log_scale_tail_integral_uniform {b A : ℝ}
    (hb : (1 / 2 : ℝ) ≤ b) (hA : 0 ≤ A) :
    (∫ t : Fin (m + 1) → ℝ in Ici 0, logScaleTail b A t) ≤
      8 ^ (m + 1) * Real.exp (-(b * A)) * (1 + A) ^ m := by
  rw [finite_log_scale_tail_integral, finite_orthant_tail_split_integral]
  simpa using orthant_sum_tail_integral_uniform (ι := Fin m) hb hA
end

end NearlyMinimax
