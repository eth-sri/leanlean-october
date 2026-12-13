module

public import NearlyMinimax.HighReferenceBalancing

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace NearlyMinimax

section
/-! Genuine Gaussian characteristic and weighted characteristic identities
for the separated spatial representation in Appendix A. -/

set_option backward.isDefEq.respectTransparency false

abbrev standardGaussianLine : Measure ℝ := gaussianReal 0 1

abbrev standardGaussianPi (d : ℕ) : Measure (Covariate d) :=
  Measure.pi (fun _ => standardGaussianLine)

section
variable (p : ℕ) (hp : p ≤ 2) (t : ℝ) {d : ℕ} (w : Covariate d) {z : ℂ}

theorem standardGaussian_complex_exp :
    (∫ x : ℝ, Complex.exp (z * x) ∂standardGaussianLine) = Complex.exp (z ^ 2 / 2) := by
  simpa only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, NNReal.coe_one,
    Complex.ofReal_one, one_mul, zero_add] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z

theorem standardGaussian_complex_exp_hasDerivAt :
    HasDerivAt (fun z : ℂ => Complex.exp (z ^ 2 / 2))
      (z * Complex.exp (z ^ 2 / 2)) z := by
  have hp : HasDerivAt (fun z : ℂ => z ^ 2 / 2) z z := by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;>
      simp only [Pi.pow_apply, id_eq] <;> ring
  simpa only [mul_comm] using hp.cexp

theorem standardGaussian_complex_first_moment :
    (∫ x : ℝ, (x : ℂ) * Complex.exp (z * x) ∂standardGaussianLine) =
      z * Complex.exp (z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id standardGaussianLine) := by
    simp
  have h := hasDerivAt_complexMGF hz
  have he : complexMGF id standardGaussianLine = fun z => Complex.exp (z ^ 2 / 2) := by
    funext z
    exact standardGaussian_complex_exp
  rw [he] at h
  exact h.unique (standardGaussian_complex_exp_hasDerivAt)

theorem standardGaussian_complex_second_moment :
    (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (z * x) ∂standardGaussianLine) =
      (1 + z ^ 2) * Complex.exp (z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id standardGaussianLine) := by
    simp only [integrableExpSet_id_gaussianReal, interior_univ, mem_univ]
  have h := hasDerivAt_integral_pow_mul_exp hz 1
  simp only [id_eq, pow_one, Nat.reduceAdd] at h
  have he : (fun z : ℂ => ∫ x : ℝ, (x : ℂ) * Complex.exp (z * x) ∂standardGaussianLine) =
      (fun z => z * Complex.exp (z ^ 2 / 2)) := by
    funext z
    exact standardGaussian_complex_first_moment
  rw [he] at h
  have hu := h.unique ((hasDerivAt_id z).mul (standardGaussian_complex_exp_hasDerivAt))
  grind

def gaussianPhase (Z : Covariate d) : ℝ := ∑ l, w l * Z l

theorem standardGaussian_complex_characteristic :
    (∫ Z, Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) ∂standardGaussianPi d) =
      Complex.exp ((-(∑ l, (w l) ^ 2) / 2 : ℝ) : ℂ) := by
  have he : (fun Z : Covariate d => Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)) =
      (fun Z => ∏ l, Complex.exp ((w l : ℂ) * Z l * Complex.I)) := by
    funext Z
    simp only [gaussianPhase, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      Complex.exp_sum]
  rw [he, integral_fintype_prod_eq_prod (fun (l : Fin d) (x : ℝ) =>
    Complex.exp ((w l : ℂ) * x * Complex.I))]
  have hc (l : Fin d) : (∫ x : ℝ, Complex.exp ((w l : ℂ) * x * Complex.I)
      ∂standardGaussianLine) = Complex.exp ((-(w l) ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring
  simp_rw [hc]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_sum, neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

def gaussianFourierMomentFactor : ℂ :=
  if p = 0 then 1 else if p = 1 then (t : ℂ) * Complex.I else 1 - (t : ℂ) ^ 2

include hp

theorem standardGaussian_line_fourier_moment :
    (∫ x : ℝ, (x : ℂ) ^ p * Complex.exp ((t : ℂ) * Complex.I * x)
      ∂standardGaussianLine) =
      gaussianFourierMomentFactor p t * Complex.exp ((-t ^ 2 / 2 : ℝ) : ℂ) := by
  have he : ((t : ℂ) * Complex.I) ^ 2 / 2 = ((-t ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · simp only [pow_zero, one_mul, gaussianFourierMomentFactor, ite_true]
    rw [standardGaussian_complex_exp, he]
  · simp only [pow_one, gaussianFourierMomentFactor, if_neg (by omega : 1 ≠ 0), ite_true]
    rw [standardGaussian_complex_first_moment, he]
  · simp only [gaussianFourierMomentFactor, if_neg (by omega : 2 ≠ 0), if_neg (by omega : 2 ≠ 1)]
    rw [standardGaussian_complex_second_moment, he]
    congr 1
    rw [mul_pow, Complex.I_sq]
    ring

end

section
variable {d : ℕ} (a b : Fin d) (p : Fin d → ℕ) (hp : ∀ l, p l ≤ 2) (w Z : Covariate d)

theorem gaussian_monomial_characteristic_product :
    (∏ l, (Z l : ℂ) ^ p l) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) =
      ∏ l, (Z l : ℂ) ^ p l * Complex.exp ((w l : ℂ) * Complex.I * Z l) := by
  simp only [gaussianPhase, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Complex.exp_sum, Finset.prod_mul_distrib]
  apply congrArg ((∏ l, (Z l : ℂ) ^ p l) * ·)
  apply Finset.prod_congr rfl
  intro l hl
  congr 1
  ring

theorem gaussian_monomial_characteristic_integrable :
    Integrable (fun Z => (∏ l, (Z l : ℂ) ^ p l) *
      Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)) (standardGaussianPi d) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => standardGaussianLine) (by
    intro l
    have hz : (((w l : ℂ) * Complex.I).re) ∈ interior (integrableExpSet id standardGaussianLine) := by
      simp
    exact integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz (p l))
  convert h using 1
  funext Z
  exact gaussian_monomial_characteristic_product p w Z

include hp in
theorem standardGaussian_monomial_characteristic :
    (∫ Z, (∏ l, (Z l : ℂ) ^ p l) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)
      ∂standardGaussianPi d) =
      (∏ l, gaussianFourierMomentFactor (p l) (w l)) *
        Complex.exp ((-(∑ l, (w l) ^ 2) / 2 : ℝ) : ℂ) := by
  simp_rw [gaussian_monomial_characteristic_product]
  rw [integral_fintype_prod_eq_prod (fun (l : Fin d) (x : ℝ) =>
    (x : ℂ) ^ p l * Complex.exp ((w l : ℂ) * Complex.I * x))]
  simp_rw [standardGaussian_line_fourier_moment _ (hp _) _, Finset.prod_mul_distrib]
  apply congrArg ((∏ l, gaussianFourierMomentFactor (p l) (w l)) * ·)
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_sum, neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

def gaussianCrossExponent (l : Fin d) : ℕ :=
  (if l = a then 1 else 0) + (if l = b then 1 else 0)

theorem gaussianCrossExponent_le_two (l : Fin d) :
    gaussianCrossExponent a b l ≤ 2 := by unfold gaussianCrossExponent; split_ifs <;> omega

theorem gaussianCrossExponent_prod :
    (∏ l, (Z l : ℂ) ^ gaussianCrossExponent a b l) = (Z a : ℂ) * Z b := by
  classical
  have he (a : Fin d) : (∏ l, (Z l : ℂ) ^ (if l = a then 1 else 0)) = Z a := by
    simp
  simp only [gaussianCrossExponent, pow_add, Finset.prod_mul_distrib, he]

theorem gaussianCrossExponent_factor_prod :
    (∏ l, gaussianFourierMomentFactor (gaussianCrossExponent a b l) (w l)) =
      (if a = b then (1 : ℂ) else 0) - (w a : ℂ) * w b := by
  classical
  by_cases hab : a = b
  · subst b
    have he (l : Fin d) : gaussianFourierMomentFactor (gaussianCrossExponent a a l) (w l) =
        if l = a then 1 - (w a : ℂ) ^ 2 else 1 := by
      by_cases hl : l = a <;> simp [gaussianCrossExponent, gaussianFourierMomentFactor, hl]
    simp_rw [he]
    rw [Fintype.prod_ite_eq']
    grind
  · have he (l : Fin d) : gaussianFourierMomentFactor (gaussianCrossExponent a b l) (w l) =
        (if l = a then (w a : ℂ) * Complex.I else 1) *
          (if l = b then (w b : ℂ) * Complex.I else 1) := by
      by_cases hla : l = a
      · subst l
        simp [gaussianCrossExponent, gaussianFourierMomentFactor, hab]
      · by_cases hlb : l = b
        · subst l
          simp [gaussianCrossExponent, gaussianFourierMomentFactor, hab, Ne.symm hab]
        · simp [gaussianCrossExponent, gaussianFourierMomentFactor, hla, hlb]
    simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    rw [if_neg hab]
    trans (w a : ℂ) * w b * Complex.I ^ 2
    · ring
    simp [*]

end

variable {d : ℕ} (w : Covariate d) (a b : Fin d)

theorem standardGaussian_cross_complex_characteristic :
    (∫ Z, ((Z a : ℂ) * Z b) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)
      ∂standardGaussianPi d) =
      ((if a = b then (1 : ℂ) else 0) - (w a : ℂ) * w b) *
        Complex.exp ((-(∑ l, (w l) ^ 2) / 2 : ℝ) : ℂ) := by
  simpa only [gaussianCrossExponent_prod, gaussianCrossExponent_factor_prod] using standardGaussian_monomial_characteristic (gaussianCrossExponent a b)
      (gaussianCrossExponent_le_two a b) w

theorem gaussian_cross_complex_characteristic_integrable :
    Integrable (fun Z => ((Z a : ℂ) * Z b) *
      Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)) (standardGaussianPi d) := by
  simpa only [gaussianCrossExponent_prod] using
    gaussian_monomial_characteristic_integrable (gaussianCrossExponent a b) w

/-- The genuine Gaussian second characteristic moment needed in the paper's
bounded separated affine-kernel representation. -/
theorem standardGaussian_hermite_cos_characteristic :
    (∫ Z, ((if a = b then (1 : ℝ) else 0) - Z a * Z b) *
      Real.cos (gaussianPhase w Z) ∂standardGaussianPi d) =
      (w a * w b) * Real.exp (-(∑ l, (w l) ^ 2) / 2) := by
  have hi :
      Integrable (fun Z => ((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) *
        Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)) (standardGaussianPi d) := by
    have hi := gaussian_monomial_characteristic_integrable (fun _ : Fin d => 0) w
    simp only [pow_zero, Finset.prod_const_one, one_mul] at hi
    convert (hi.const_mul (if a = b then (1 : ℂ) else 0)).sub
        (gaussian_cross_complex_characteristic_integrable w a b) using 1
    funext Z
    exact sub_mul _ _ _
  have h := congrArg Complex.re (show (∫ Z, ((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) *
      Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) ∂standardGaussianPi d) =
      ((w a : ℂ) * w b) * Complex.exp ((-(∑ l, (w l) ^ 2) / 2 : ℝ) : ℂ) by
      have hi := gaussian_monomial_characteristic_integrable (fun _ : Fin d => 0) w
      simp only [pow_zero, Finset.prod_const_one, one_mul] at hi
      simp_rw [sub_mul]
      rw [integral_sub (hi.const_mul _) (gaussian_cross_complex_characteristic_integrable w a b),
        integral_const_mul, standardGaussian_complex_characteristic,
        standardGaussian_cross_complex_characteristic]
      ring)
  have hre := integral_re hi
  change (∫ Z, (((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) *
    Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)).re ∂standardGaussianPi d) =
      (∫ Z, ((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) *
        Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) ∂standardGaussianPi d).re at hre
  rw [← hre] at h
  simpa only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re,
    apply_ite Complex.re, Complex.one_re, Complex.zero_re, apply_ite Complex.im,
    Complex.one_im, Complex.zero_im, ite_self] using h
end

section
/-! The actual Gaussian affine building block of the cardinal covariance,
including its genuine Gaussian coefficient cost. -/

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (w : Covariate d) (lam t : ℝ) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
  (x y : Covariate d) (a b : Fin d)

def gaussianHermite (Z : Covariate d) : ℝ :=
  (if a = b then 1 else 0) - Z a * Z b

theorem standardGaussian_cross_integrable :
    Integrable (fun Z : Covariate d => Z a * Z b) (standardGaussianPi d) := by
  simpa [gaussianPhase, Complex.mul_re] using (gaussian_cross_complex_characteristic_integrable (fun _ => 0) a b).re

theorem standardGaussian_coordinate_square_integral :
    (∫ Z : Covariate d, (Z a) ^ 2 ∂standardGaussianPi d) = 1 := by
  have h := standardGaussian_cross_complex_characteristic (fun _ => 0) a a
  simp [gaussianPhase] at h
  have he : (fun Z : Covariate d => (Z a : ℂ) * Z a) =
      (fun Z : Covariate d => (((Z a) ^ 2 : ℝ) : ℂ)) := by
    funext Z
    simp [pow_two]
  rw [he, integral_complex_ofReal] at h
  exact_mod_cast h

theorem gaussianHermite_integrable :
    Integrable (gaussianHermite a b) (standardGaussianPi d) :=
  (integrable_const _).sub (standardGaussian_cross_integrable a b)

/-- Genuine uniform Gaussian coefficient cost: the Hermite amplitude has
L1 norm at most two, independently of the spatial scale and observations. -/
theorem standardGaussian_hermite_abs_integral_le_two :
    (∫ Z, |gaussianHermite a b Z| ∂standardGaussianPi d) ≤ 2 := by
  have ha : Integrable (fun Z : Covariate d => (Z a) ^ 2) (standardGaussianPi d) := by
    simpa only [pow_two] using standardGaussian_cross_integrable a a
  have hb : Integrable (fun Z : Covariate d => (Z b) ^ 2) (standardGaussianPi d) := by
    simpa only [pow_two] using standardGaussian_cross_integrable b b
  have hi : Integrable (fun Z : Covariate d => 1 + ((Z a) ^ 2 + (Z b) ^ 2) / 2)
      (standardGaussianPi d) := (integrable_const 1).add ((ha.add hb).div_const 2)
  have hab : Integrable (fun Z : Covariate d => (Z a) ^ 2 + (Z b) ^ 2)
      (standardGaussianPi d) := ha.add hb
  have hm := integral_mono (gaussianHermite_integrable a b).abs hi (fun Z => by
    have hδ : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    refine (abs_sub _ _).trans (add_le_add hδ ?_)
    rw [abs_mul]
    nlinarith [sq_nonneg (|Z a| - |Z b|), sq_abs (Z a), sq_abs (Z b)])
  rw [integral_add (integrable_const 1) (hab.div_const 2), integral_div,
    integral_add ha hb, standardGaussian_coordinate_square_integral,
    standardGaussian_coordinate_square_integral] at hm
  norm_num at hm
  order

def gaussianSpatialFrequency : Covariate d :=
  fun l => Real.sqrt (2 * lam * t) * (y l - x l)

include hlam ht in
theorem gaussianSpatialFrequency_squared :
    (∑ l, (gaussianSpatialFrequency lam t x y l) ^ 2) =
      2 * lam * t * spatialSquaredDistance x y := by
  unfold gaussianSpatialFrequency spatialSquaredDistance
  simp_rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * t)]
  rw [Finset.mul_sum]

theorem standardGaussian_hermite_cos_integral_const (α β : ℝ) :
    (∫ Z, gaussianHermite a b Z * α * β * Real.cos (gaussianPhase w Z)
      ∂standardGaussianPi d) =
      α * β * (w a * w b) * Real.exp (-(∑ l, (w l) ^ 2) / 2) := by
  have he : (fun Z => gaussianHermite a b Z * α * β * Real.cos (gaussianPhase w Z)) =
      (fun Z => α * β * (gaussianHermite a b Z * Real.cos (gaussianPhase w Z))) := by
    funext Z
    ring
  rw [he, integral_const_mul]
  unfold gaussianHermite
  rw [standardGaussian_hermite_cos_characteristic]
  ring
end

section
/-! Independent fair signs attached to the cells of a finite random partition.
The sign law and all of its moments are constructed here, rather than assumed. -/

set_option backward.isDefEq.respectTransparency false

def fairSignValue (b : Fin 2) : ℝ := if b = 0 then 1 else -1

def fairSignLaw : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1

instance fairSignLaw_probability : IsProbabilityMeasure fairSignLaw := by
  constructor
  change (fairSignLaw Set.univ) = 1
  simp only [fairSignLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem fairSign_integral (f : Fin 2 → ℝ) :
    (∫ b, f b ∂fairSignLaw) = (f 0 + f 1) / 2 := by
  unfold fairSignLaw
  rw [integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    norm_num
    ring
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

section
variable {b : Fin 2}

theorem fairSignValue_abs : |fairSignValue b| = 1 := by
  fin_cases b <;> norm_num [fairSignValue]

theorem fairSignValue_sq : fairSignValue b ^ 2 = 1 := by
  fin_cases b <;> norm_num [fairSignValue]

end

theorem fairSign_power_moment (k : ℕ) :
    (∫ b, fairSignValue b ^ k ∂fairSignLaw) = if Even k then 1 else 0 := by
  rw [fairSign_integral]
  simp only [fairSignValue]
  norm_num
  by_cases h : Even k
  · simp [*]
  · have ho := Nat.not_even_iff_odd.mp h
    simp [*]

def cellSignLaw (I : Type*) [Fintype I] : Measure (I → Fin 2) :=
  Measure.pi (fun _ => fairSignLaw)

instance cellSignLaw_probability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (cellSignLaw I) := by
  unfold cellSignLaw
  infer_instance

section
variable {I : Type*} [Fintype I]

theorem cellSign_mean (i : I) :
    (∫ b, fairSignValue (b i) ∂cellSignLaw I) = 0 := by
  change (∫ b, fairSignValue (b i) ∂Measure.pi (fun _ : I => fairSignLaw)) = 0
  rw [integral_comp_eval (μ := fun _ : I => fairSignLaw)
    (f := fairSignValue) (i := i) (by fun_prop), fairSign_integral]
  norm_num [fairSignValue]

theorem cellSign_covariance [DecidableEq I] (i j : I) :
    (∫ b, fairSignValue (b i) * fairSignValue (b j) ∂cellSignLaw I) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl, ← pow_two, fairSignValue_sq]
    simp
  · have hi : IndepFun (fun b : I → Fin 2 => b i) (fun b : I → Fin 2 => b j)
        (cellSignLaw I) := (iIndepFun_pi (fun _ => measurable_id.aemeasurable)).indepFun hij
    rw [hi.integral_fun_comp_mul_comp (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable (Measurable.of_discrete.aestronglyMeasurable)
      (Measurable.of_discrete.aestronglyMeasurable)]
    simp [cellSign_mean, hij]

theorem cellSign_product_power_moment (k : I → ℕ) :
    (∫ b, ∏ i, fairSignValue (b i) ^ k i ∂cellSignLaw I) =
      ∏ i, if Even (k i) then (1 : ℝ) else 0 := by
  change (∫ b, ∏ i, fairSignValue (b i) ^ k i
    ∂Measure.pi (fun _ : I => fairSignLaw)) = _
  rw [integral_fintype_prod_eq_prod (fun i b => fairSignValue b ^ k i)]
  simp_rw [fairSign_power_moment]

end

theorem cellSign_product_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (p : J → I) :
    (∫ b, ∏ j, fairSignValue (b (p j)) ∂cellSignLaw I) =
      if ∀ i, Even ((Finset.univ.filter (fun j => p j = i)).card) then (1 : ℝ) else 0 := by
  classical
  have he (b : I → Fin 2) : (∏ j, fairSignValue (b (p j))) =
      ∏ i, fairSignValue (b i) ^ (Finset.univ.filter (fun j => p j = i)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
      (g := p) (fun _ _ => Finset.mem_univ _) (fun i => fairSignValue (b i))]
    simp
  simp_rw [he]
  rw [cellSign_product_power_moment, Fintype.prod_boole]
end

section
/-! Measurability and standard Borel structure of the finite disjoint mark
families used in the actual separated cardinal kernel. -/

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

theorem measurable_sigma_mk_actual
    (i : ι) : Measurable (Sigma.mk i : E i → Sigma E) := by
  apply Measurable.of_le_map
  exact iInf_le _ i

theorem measurable_sigma_of_fibers
    {X : Type*} [MeasurableSpace X]
    {f : Sigma E → X} (hf : ∀ i, Measurable (fun e : E i => f ⟨i, e⟩)) : Measurable f := by
  apply Measurable.of_le_map
  change _ ≤ (⨅ i, (inferInstance : MeasurableSpace (E i)).map (Sigma.mk i)).map f
  rw [MeasurableSpace.map_iInf]
  apply le_iInf
  solve_by_elim

/-- A countable disjoint union of Borel spaces has precisely the Borel
sigma-algebra of its disjoint-union topology. -/
theorem sigma_borelSpace_actual [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] :
    BorelSpace (Sigma E) := by
  constructor
  apply le_antisymm
  · intro s hs
    have himage (i : ι) : MeasurableSet[borel (Sigma E)] (Sigma.mk i '' (Sigma.mk i ⁻¹' s)) := by
      letI : MeasurableSpace (Sigma E) := borel (Sigma E)
      letI : BorelSpace (Sigma E) := ⟨rfl⟩
      exact (Topology.IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image).mpr
        (hs.preimage (measurable_sigma_mk_actual i))
    have he : s = ⋃ i : ι, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨z.1, ⟨z.2, hz, Sigma.eta z⟩⟩
      · intro hz
        rcases mem_iUnion.mp hz with ⟨i, hi⟩
        rcases hi with ⟨e, he, rfl⟩
        exact he
    rw [he]
    exact MeasurableSet.iUnion himage
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    change MeasurableSet[(⨅ i, (inferInstance : MeasurableSpace (E i)).map (Sigma.mk i))] s
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    change MeasurableSet (Sigma.mk i ⁻¹' s)
    exact (hs.preimage continuous_sigmaMk).measurableSet

/-- Standard Borel structure is inherited by the actual disjoint mark
family; the proof supplies a compatible Polish topology. -/
theorem sigma_standardBorel_actual [Countable ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] : StandardBorelSpace (Sigma E) := by
  letI : ∀ i, TopologicalSpace (E i) := fun i => (upgradeStandardBorel (E i)).toTopologicalSpace
  letI : ∀ i, BorelSpace (E i) := fun i => (upgradeStandardBorel (E i)).toBorelSpace
  letI : ∀ i, PolishSpace (E i) := fun i => (upgradeStandardBorel (E i)).toPolishSpace
  letI : BorelSpace (Sigma E) := sigma_borelSpace_actual
  infer_instance
end

section
/-! A genuine probability law for the fair-cell Poisson partition field. -/

set_option backward.isDefEq.respectTransparency false

section
variable (H : Type*)

abbrev partitionFieldFiber (n : ℕ) :=
  (Fin n → H) × ((Fin n → Fin 2) → Fin 2)

abbrev partitionFieldMark := Σ n : ℕ, partitionFieldFiber H n

end

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem measurable_variable_finite_eval {E I B : Type*} [MeasurableSpace E]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace B]
    {g : E → I → B} {p : E → I} (hg : Measurable g) (hp : Measurable p) :
    Measurable (fun z => g z (p z)) := by
  intro s hs
  have he : (fun z => g z (p z)) ⁻¹' s =
      ⋃ i, (p ⁻¹' {i}) ∩ ((fun z => g z i) ⁻¹' s) := by
    ext z
    simp
  measurability

def partitionFieldFiberLaw (μ : Measure H) (n : ℕ) : Measure (partitionFieldFiber H n) :=
  (Measure.pi (fun _ : Fin n => μ)).prod (cellSignLaw (Fin n → Fin 2))

instance partitionFieldFiberLaw_probability (μ : Measure H) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (partitionFieldFiberLaw μ n) := by
  unfold partitionFieldFiberLaw
  infer_instance

def poissonCellFieldLaw (μ : Measure H) (r : ℝ≥0) : Measure (partitionFieldMark H) :=
  Measure.sum fun n => ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) •
    (partitionFieldFiberLaw μ n).map (Sigma.mk n)

instance poissonCellFieldLaw_probability (μ : Measure H) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    IsProbabilityMeasure (poissonCellFieldLaw μ r) := by
  constructor
  simp only [poissonCellFieldLaw, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, smul_eq_mul]
  have hm (n : ℕ) : (partitionFieldFiberLaw μ n).map (Sigma.mk n) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_sigma_mk_actual n) MeasurableSet.univ]
    simp
  simp_rw [hm, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (hasSum_one_poissonMeasure r).summable, (hasSum_one_poissonMeasure r).tsum_eq]
  simp

theorem poissonCellFieldLaw_measurable (μ : Measure H) :
    Measurable (poissonCellFieldLaw μ) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [poissonCellFieldLaw, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
  fun_prop

instance partitionFieldMark_standardBorel [StandardBorelSpace H] :
    StandardBorelSpace (partitionFieldMark H) := sigma_standardBorel_actual

section
variable (ρ : H → X → Fin 2) {n : ℕ} (z : partitionFieldFiber H n) (h : Fin n → H) (x : X)

def partitionFieldPattern : Fin n → Fin 2 := fun i => ρ (h i) x

def partitionFieldFiberValue : ℝ :=
  fairSignValue (z.2 (partitionFieldPattern ρ z.1 x))

def poissonCellFieldValue (z : partitionFieldMark H) (x : X) : ℝ := partitionFieldFiberValue ρ z.2 x

theorem partitionFieldFiberValue_abs : |partitionFieldFiberValue ρ z x| = 1 :=
  fairSignValue_abs

end

variable {μ : Measure H} [IsProbabilityMeasure μ] (r : ℝ≥0) {ρ : H → X → Fin 2}
  (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) {z : partitionFieldMark H} {x y : X}

theorem poissonCellFieldValue_abs : |poissonCellFieldValue ρ z x| = 1 :=
  partitionFieldFiberValue_abs _ _ _

include hρ

theorem partitionFieldPattern_measurable :
    Measurable (fun z : (Fin n → H) × X => partitionFieldPattern ρ z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun z : (Fin n → H) × X => ρ (z.1 i) z.2)
  fun_prop

theorem partitionFieldFiberValue_measurable :
    Measurable (fun z : partitionFieldFiber H n × X =>
      partitionFieldFiberValue ρ z.1 z.2) := by
  unfold partitionFieldFiberValue
  exact (Measurable.of_discrete : Measurable fairSignValue).comp
    (measurable_variable_finite_eval measurable_fst.snd
      ((partitionFieldPattern_measurable hρ n).comp
        (measurable_fst.fst.prodMk measurable_snd)))

theorem partitionFieldFiberValue_measurable_fixed :
    Measurable (fun z : partitionFieldFiber H n => partitionFieldFiberValue ρ z x) :=
  (partitionFieldFiberValue_measurable hρ n).comp (measurable_id.prodMk measurable_const)

theorem poissonCellFieldValue_measurable_fixed :
    Measurable (fun z : partitionFieldMark H => poissonCellFieldValue ρ z x) := measurable_sigma_of_fibers (fun n => partitionFieldFiberValue_measurable_fixed hρ n)

omit hρ

theorem poissonCellField_integral_series
    {f : partitionFieldMark H → ℝ} (hf : Measurable f)
    (hfbound : ∀ z, |f z| ≤ 1) :
    (∫ z, f z ∂poissonCellFieldLaw μ r) =
      ∑' n, (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) *
        ∫ z, f ⟨n, z⟩ ∂partitionFieldFiberLaw μ n := by
  have hi : Integrable f (poissonCellFieldLaw μ r) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hfbound z))
  rw [poissonCellFieldLaw, integral_sum_measure hi]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, integral_map (measurable_sigma_mk_actual n).aemeasurable
    hf.aestronglyMeasurable]
  have hw : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial := by positivity
  simp [*]

def partitionSameProbability (μ : Measure H) (ρ : H → X → Fin 2) (x y : X) : ℝ :=
  ∫ h, if ρ h x = ρ h y then (1 : ℝ) else 0 ∂μ

include hρ in
theorem partitionFieldFiber_covariance :
    (∫ z, partitionFieldFiberValue ρ z x * partitionFieldFiberValue ρ z y
      ∂partitionFieldFiberLaw μ n) = partitionSameProbability μ ρ x y ^ n := by
  have hi : Integrable (fun z : partitionFieldFiber H n =>
      partitionFieldFiberValue ρ z x * partitionFieldFiberValue ρ z y)
      (partitionFieldFiberLaw μ n) := Integrable.of_bound
        ((partitionFieldFiberValue_measurable_fixed hρ n).mul
          (partitionFieldFiberValue_measurable_fixed hρ n)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun z => by
          simp only [Real.norm_eq_abs, abs_mul, partitionFieldFiberValue_abs, mul_one, le_refl]))
  rw [partitionFieldFiberLaw, integral_prod _ hi]
  simp only [partitionFieldFiberValue, cellSign_covariance]
  have he (h : Fin n → H) :
      (if partitionFieldPattern ρ h x = partitionFieldPattern ρ h y then (1 : ℝ) else 0) =
        ∏ i : Fin n, if ρ (h i) x = ρ (h i) y then (1 : ℝ) else 0 := by
    rw [Fintype.prod_boole]
    simp only [partitionFieldPattern, funext_iff]
    ring
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow (fun h => if ρ h x = ρ h y then (1 : ℝ) else 0)]
  simp only [Fintype.card_fin, partitionSameProbability]

theorem poisson_weighted_power_hasSum (p : ℝ) :
    HasSum (fun n : ℕ => (Real.exp (-r) * (r : ℝ) ^ n / n.factorial) * p ^ n)
      (Real.exp (-(r : ℝ) * (1 - p))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * p)).mul_left
      (Real.exp (-(r : ℝ))) using 1
  · ext n
    rw [mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring

include hρ

theorem poissonCellField_covariance :
    (∫ z, poissonCellFieldValue ρ z x * poissonCellFieldValue ρ z y
      ∂poissonCellFieldLaw μ r) =
        Real.exp (-(r : ℝ) * (1 - partitionSameProbability μ ρ x y)) := by
  rw [poissonCellField_integral_series r (f := fun z =>
    poissonCellFieldValue ρ z x * poissonCellFieldValue ρ z y)
    ((poissonCellFieldValue_measurable_fixed hρ).mul
      (poissonCellFieldValue_measurable_fixed hρ))
    (fun z => by simp only [abs_mul, poissonCellFieldValue_abs, mul_one, le_refl])]
  simp only [poissonCellFieldValue, partitionFieldFiber_covariance hρ]
  exact (poisson_weighted_power_hasSum r (partitionSameProbability μ ρ x y)).tsum_eq
end

section
/-! Borel halfspaces and their actual Gaussian--Lebesgue separating measure.
The finite slab contains every hyperplane meeting the local unit cube. -/

set_option backward.isDefEq.respectTransparency false

def hyperplaneRadius {d : ℕ} (Z : Covariate d) : ℝ := ∑ r, |Z r|

section
variable (d : ℕ)

def hyperplaneCube : Set (Covariate d) := {u | ∀ r, |u r| ≤ 1}

def hyperplaneSlab : Set (Covariate d × ℝ) :=
  {h | |h.2| ≤ hyperplaneRadius h.1}

def gaussianHyperplaneIntensity : Measure (Covariate d × ℝ) :=
  ((standardGaussianPi d).prod volume).restrict (hyperplaneSlab d)

end

section
variable {d : ℕ} (Z : Covariate d) (h : Covariate d × ℝ) (u v : Covariate d)
  (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d)

def hyperplaneHalfspace : Fin 2 :=
  if gaussianPhase u h.1 ≤ h.2 then 0 else 1

theorem hyperplaneRadius_continuous : Continuous (hyperplaneRadius (d := d)) := by
  unfold hyperplaneRadius
  fun_prop

theorem hyperplaneHalfspace_measurable :
    Measurable (Function.uncurry (hyperplaneHalfspace (d := d))) := by
  refine Measurable.ite (measurableSet_le ?_ measurable_fst.snd) measurable_const measurable_const
  unfold gaussianPhase
  fun_prop

include hu in
theorem hyperplane_phase_bound :
    |gaussianPhase u Z| ≤ hyperplaneRadius Z := by
  unfold gaussianPhase hyperplaneRadius
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hu r) (abs_nonneg (Z r))

def hyperplaneSeparationSet : Set (Covariate d × ℝ) :=
  {h | hyperplaneHalfspace h u ≠ hyperplaneHalfspace h v}

theorem hyperplaneSeparationSet_measurable :
    MeasurableSet (hyperplaneSeparationSet u v) := (measurableSet_eq_fun
    (hyperplaneHalfspace_measurable.comp (measurable_id.prodMk measurable_const))
    (hyperplaneHalfspace_measurable.comp (measurable_id.prodMk measurable_const))).compl

theorem hyperplane_separation_slice :
    (fun b : ℝ => (Z, b)) ⁻¹' hyperplaneSeparationSet u v =
      Ico (min (gaussianPhase u Z) (gaussianPhase v Z))
        (max (gaussianPhase u Z) (gaussianPhase v Z)) := by
  ext b
  unfold hyperplaneSeparationSet hyperplaneHalfspace
  grind

theorem hyperplane_separation_slice_volume :
    volume ((fun b : ℝ => (Z, b)) ⁻¹' hyperplaneSeparationSet u v) =
      ENNReal.ofReal |gaussianPhase u Z - gaussianPhase v Z| := by
  rw [hyperplane_separation_slice, Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]

include hu hv

theorem gaussianHyperplaneIntensity_separation :
    gaussianHyperplaneIntensity d (hyperplaneSeparationSet u v) =
      ∫⁻ Z, ENNReal.ofReal |gaussianPhase u Z - gaussianPhase v Z| ∂standardGaussianPi d := by
  have hyperplane_separation_subset_slab :
      hyperplaneSeparationSet u v ⊆ hyperplaneSlab d := by
    intro h hh
    have hs : h.2 ∈ Ico (min (gaussianPhase u h.1) (gaussianPhase v h.1))
        (max (gaussianPhase u h.1) (gaussianPhase v h.1)) := (Set.ext_iff.mp (hyperplane_separation_slice h.1 u v)
          h.2).mp hh
    have hu' := abs_le.mp (hyperplane_phase_bound h.1 u hu)
    have hv' := abs_le.mp (hyperplane_phase_bound h.1 v hv)
    exact abs_le.mpr ⟨(le_min hu'.1 hv'.1).trans hs.1,
      hs.2.le.trans (max_le hu'.2 hv'.2)⟩
  rw [gaussianHyperplaneIntensity, Measure.restrict_apply
    (hyperplaneSeparationSet_measurable u v),
    inter_eq_left.mpr hyperplane_separation_subset_slab,
    Measure.prod_apply (hyperplaneSeparationSet_measurable u v)]
  simp_rw [hyperplane_separation_slice_volume]

omit hu hv

theorem hyperplane_slab_slice :
    (fun b : ℝ => (Z, b)) ⁻¹' hyperplaneSlab d =
      Icc (-hyperplaneRadius Z) (hyperplaneRadius Z) := by
  ext b
  simp only [hyperplaneSlab, mem_preimage, mem_setOf_eq, mem_Icc, abs_le]

end

section
variable (d : ℕ)

theorem gaussianHyperplaneIntensity_univ :
    gaussianHyperplaneIntensity d univ =
      ∫⁻ Z, ENNReal.ofReal (2 * hyperplaneRadius Z) ∂standardGaussianPi d := by
  rw [gaussianHyperplaneIntensity, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Measure.prod_apply (show MeasurableSet (hyperplaneSlab d) from measurableSet_le (measurable_snd.abs)
  (hyperplaneRadius_continuous.measurable.comp measurable_fst))]
  simp_rw [hyperplane_slab_slice, Real.volume_Icc]
  ring

theorem hyperplane_coordinate_integrable {d : ℕ} (r : Fin d) :
    Integrable (fun Z : Covariate d => Z r) (standardGaussianPi d) := integrable_comp_eval (μ := fun _ : Fin d => standardGaussianLine) (i := r) (f := id)
    ((memLp_id_gaussianReal (μ := 0) (v := 1) (1 : ℝ≥0)).integrable (by norm_num))

def hyperplaneNormalizingConstant : ℝ :=
  ∫ Z, 2 * hyperplaneRadius Z ∂standardGaussianPi d

theorem gaussianHyperplaneIntensity_univ_ofReal :
    gaussianHyperplaneIntensity d univ = ENNReal.ofReal (hyperplaneNormalizingConstant d) := by
  rw [gaussianHyperplaneIntensity_univ]
  exact (ofReal_integral_eq_lintegral_ofReal ((show Integrable (hyperplaneRadius (d := d)) (standardGaussianPi d) from integrable_finsetSum _ (fun r _ =>
  (hyperplane_coordinate_integrable r).abs)).const_mul 2)
    (Filter.Eventually.of_forall (fun Z => mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))).symm

end

variable {d : ℕ} (u : Covariate d)

theorem hyperplanePhase_integrable :
    Integrable (gaussianPhase u) (standardGaussianPi d) := integrable_finsetSum _ (fun r _ => (hyperplane_coordinate_integrable r).const_mul (u r))

end

section
/-! Exact absolute first moments of actual standard Gaussian projections. -/

set_option backward.isDefEq.respectTransparency false

def gaussianAbsoluteMean : ℝ := ∫ z : ℝ, |z| ∂standardGaussianLine

theorem gaussianAbsoluteMean_pos : 0 < gaussianAbsoluteMean := by
  by_contra h
  have hz := le_antisymm (not_lt.mp h) (integral_nonneg (fun _ => abs_nonneg _))
  have hid : id =ᵐ[standardGaussianLine] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg z) (by
          simpa only [Real.norm_eq_abs, id_eq] using
            (IsGaussian.integrable_id (μ := standardGaussianLine)).norm)).mp hz] with z hz
    exact abs_eq_zero.mp hz
  have hv := variance_congr hid
  rw [variance_id_gaussianReal] at hv
  change (1 : ℝ) = Var[(0 : ℝ → ℝ); standardGaussianLine] at hv
  rw [variance_zero] at hv
  exact one_ne_zero hv

variable {d : ℕ} (v : Covariate d)

theorem euclideanNorm_eq_toLp_norm :
    euclideanNorm v = ‖WithLp.toLp 2 v‖ := by
  simp only [euclideanNorm, EuclideanSpace.norm_eq, PiLp.toLp_apply,
    Real.norm_eq_abs, sq_abs]

theorem gaussianPhase_map_eq_scaled_gaussian :
    (standardGaussianPi d).map (gaussianPhase v) =
      standardGaussianLine.map (fun z : ℝ => euclideanNorm v * z) := by
  let L := innerSL ℝ (WithLp.toLp 2 v)
  have hfun : gaussianPhase v = L ∘ (WithLp.toLp 2) := by
    funext Z
    change gaussianPhase v Z = inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 Z)
    simp only [gaussianPhase, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
      conj_trivial, mul_comm]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  simp only [L, innerSL_apply_norm, ← euclideanNorm_eq_toLp_norm]
  rfl

theorem gaussianPhase_abs_integral :
    (∫ Z, |gaussianPhase v Z| ∂standardGaussianPi d) =
      gaussianAbsoluteMean * euclideanNorm v := by
  have hphase : Measurable (gaussianPhase v) := by unfold gaussianPhase; fun_prop
  rw [← integral_map hphase.aemeasurable
    (by fun_prop : Measurable (fun z : ℝ => |z|)).aestronglyMeasurable, gaussianPhase_map_eq_scaled_gaussian,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (show 0 ≤ euclideanNorm v by unfold euclideanNorm; positivity)]
  rw [integral_const_mul]
  exact mul_comm _ _
end

/-! The finite occupancy argument behind the hyperplane field moment bound. -/

section
variable {I J : Type*} [DecidableEq I] [DecidableEq J] {s : Finset J} {p : J → I}
  (hs : 4 ≤ s.card) (h : ∀ i, Even ((s.filter (fun j => p j = i)).card)) {a : J}
include h

theorem even_cell_has_partner
    (ha : a ∈ s) : ∃ b ∈ s, b ≠ a ∧ p b = p a := by
  let f := s.filter (fun j => p j = p a)
  have haf : a ∈ f := by simp [f, ha]
  have hpos := Finset.card_pos.mpr ⟨a, haf⟩
  have he : Even f.card := h (p a)
  obtain ⟨k, hk⟩ := he
  have htwo : 2 ≤ f.card := by omega
  have hne : 0 < (f.erase a).card := by
    rw [Finset.card_erase_of_mem haf]
    omega
  grind

include hs

theorem even_cells_two_disjoint_pairs :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ e ∈ s,
      b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧
        p b = p a ∧ p e = p c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, hb, hab, hpab⟩ := even_cell_has_partner h ha
  let t := (s.erase a).erase b
  have hbe : b ∈ s.erase a := by simp [hab, hb]
  have ht : 2 ≤ t.card := by
    simp only [t, Finset.card_erase_of_mem hbe, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have heven : ∀ i, Even (((s.erase a).erase b).filter (fun j => p j = i)).card := by
    intro i
    rw [Finset.filter_erase, Finset.filter_erase]
    by_cases hpa : p a = i
    · have hbi : b ∈ s.filter (fun j => p j = i) := by simp [hb, hpab, hpa]
      rw [Finset.card_erase_of_mem (by simp [hab, hbi]), Finset.card_erase_of_mem (by simp [ha, hpa])]
      obtain ⟨k, hk⟩ := h i
      exact ⟨k - 1, by omega⟩
    simp [*]
  obtain ⟨e, he, hec, hpec⟩ := even_cell_has_partner heven hc
  grind

end

section
/-! Exact occupancy moments of the constructed Poisson cell field. -/

set_option backward.isDefEq.respectTransparency false

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

variable {μ : Measure H} [IsProbabilityMeasure μ] (r : ℝ≥0) {ρ : H → X → Fin 2}
  (hρ : Measurable (Function.uncurry ρ)) {n j : ℕ} {U : Fin j → X}
include hρ

theorem partitionFieldFiber_product_moment :
    (∫ z, ∏ l, partitionFieldFiberValue ρ z (U l) ∂partitionFieldFiberLaw μ n) =
      ∫ h, if ∀ p : Fin n → Fin 2,
        Even ((Finset.univ.filter (fun l => partitionFieldPattern ρ h (U l) = p)).card)
        then (1 : ℝ) else 0 ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [partitionFieldFiberLaw, integral_prod _
    (by
      apply Integrable.of_bound
        (Finset.measurable_prod _ (fun l _ =>
          partitionFieldFiberValue_measurable_fixed hρ n)).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall (fun z => by
        simp only [Real.norm_eq_abs, Finset.abs_prod, partitionFieldFiberValue_abs,
          Finset.prod_const_one, le_refl]))]
  simp only [partitionFieldFiberValue, cellSign_product_moment]

end

section
/-! Joint same-cell probabilities under the constructed field law. -/

set_option backward.isDefEq.respectTransparency false

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

section
variable (μ : Measure H) [IsFiniteMeasure μ] (ρ : H → X → Fin 2)
  (hρ : Measurable (Function.uncurry ρ)) (x y : X)

def pairSameIndicator (h : H) : ℝ :=
  if ρ h x = ρ h y then 1 else 0

include hρ

variable {ρ}

theorem pairSameIndicator_measurable :
    Measurable (pairSameIndicator ρ x y) := by
  apply Measurable.ite
  · exact measurableSet_eq_fun
      (hρ.comp (measurable_id.prodMk measurable_const))
      (hρ.comp (measurable_id.prodMk measurable_const))
  · exact measurable_const
  fun_prop

theorem pairSameIndicator_integrable :
    Integrable (pairSameIndicator ρ x y) μ :=
  Integrable.of_bound (pairSameIndicator_measurable hρ x y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun h => by
      unfold pairSameIndicator
      split_ifs <;> norm_num))

end

def partitionBothProbability (μ : Measure H) (ρ : H → X → Fin 2) (a b c e : X) : ℝ :=
  ∫ h, pairSameIndicator ρ a b h * pairSameIndicator ρ c e h ∂μ

variable {μ : Measure H} [IsProbabilityMeasure μ] {r : ℝ≥0} (ρ : H → X → Fin 2)
  (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) (a b c e : X)

def partitionFiberBothIndicator
    (h : Fin n → H) : ℝ :=
  if partitionFieldPattern ρ h a = partitionFieldPattern ρ h b ∧
    partitionFieldPattern ρ h c = partitionFieldPattern ρ h e then 1 else 0

include hρ in
theorem partitionFiberBothIndicator_measurable :
    Measurable (partitionFiberBothIndicator ρ n a b c e) := by
  apply Measurable.ite
  · apply MeasurableSet.inter
    · exact measurableSet_eq_fun
        ((partitionFieldPattern_measurable hρ n).comp
          (measurable_id.prodMk measurable_const))
        ((partitionFieldPattern_measurable hρ n).comp
          (measurable_id.prodMk measurable_const))
    · exact measurableSet_eq_fun
        ((partitionFieldPattern_measurable hρ n).comp
          (measurable_id.prodMk measurable_const))
        ((partitionFieldPattern_measurable hρ n).comp
          (measurable_id.prodMk measurable_const))
  · exact measurable_const
  fun_prop

def poissonCellBothIndicator
    (z : partitionFieldMark H) : ℝ := partitionFiberBothIndicator ρ z.1 a b c e z.2.1

include hρ

theorem poissonCellBothIndicator_measurable :
    Measurable (poissonCellBothIndicator ρ a b c e) :=
  measurable_sigma_of_fibers (fun n =>
    (partitionFiberBothIndicator_measurable ρ hρ n a b c e).comp measurable_fst)

theorem poissonCellBothIndicator_integral :
    (∫ z, poissonCellBothIndicator ρ a b c e z ∂poissonCellFieldLaw μ r) =
      Real.exp (-(r : ℝ) * (1 - partitionBothProbability μ ρ a b c e)) := by
  rw [poissonCellField_integral_series r
    (poissonCellBothIndicator_measurable ρ hρ a b c e)
    (fun z => by unfold poissonCellBothIndicator partitionFiberBothIndicator
                 split_ifs <;> norm_num)]
  have hf (n : ℕ) : (∫ z : partitionFieldFiber H n,
      poissonCellBothIndicator ρ a b c e ⟨n, z⟩ ∂partitionFieldFiberLaw μ n) =
      partitionBothProbability μ ρ a b c e ^ n := by
    change (∫ z : (Fin n → H) × ((Fin n → Fin 2) → Fin 2),
      partitionFiberBothIndicator ρ n a b c e z.1
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (cellSignLaw (Fin n → Fin 2))) = _
    rw [integral_fun_fst]
    have partitionFiberBothIndicator_integral :
        (∫ h, partitionFiberBothIndicator ρ n a b c e h
          ∂Measure.pi (fun _ : Fin n => μ)) = partitionBothProbability μ ρ a b c e ^ n := by
      have he (h : Fin n → H) : partitionFiberBothIndicator ρ n a b c e h =
          ∏ i : Fin n, pairSameIndicator ρ a b (h i) * pairSameIndicator ρ c e (h i) := by
        have hh (z : H) : pairSameIndicator ρ a b z * pairSameIndicator ρ c e z =
            if ρ z a = ρ z b ∧ ρ z c = ρ z e then (1 : ℝ) else 0 := by
          unfold pairSameIndicator
          split_ifs <;> norm_num <;> aesop
        simp_rw [hh]
        unfold partitionFiberBothIndicator
        rw [Fintype.prod_boole]
        simp only [partitionFieldPattern, funext_iff, forall_and]
      simp_rw [he]
      rw [integral_fintype_prod_eq_pow
        (fun h => pairSameIndicator ρ a b h * pairSameIndicator ρ c e h)]
      simp only [partitionBothProbability, Fintype.card_fin]
    simpa using partitionFiberBothIndicator_integral
  simp_rw [hf]
  exact (poisson_weighted_power_hasSum r _).tsum_eq
end

section
/-! Higher moment bounds for the genuine Poisson cell field, derived from
the fair-sign occupancy formula and two actual disjoint same-cell pairs. -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

section
variable (j : ℕ)

/-- Ordered four distinct observation indices, giving two disjoint pairs. -/
abbrev CellMomentQuadruple := {q : Fin 4 → Fin j // Function.Injective q}

end

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

variable (μ : Measure H) [IsProbabilityMeasure μ] (r : ℝ≥0) (ρ : H → X → Fin 2)
  (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) {j : ℕ} (hj : 4 ≤ j) (U : Fin j → X)
  (h : Fin n → H)

def partitionFiberEvenIndicator : ℝ :=
  if ∀ p : Fin n → Fin 2,
    Even ((Finset.univ.filter (fun l => partitionFieldPattern ρ h (U l) = p)).card)
    then 1 else 0

include hρ

theorem partitionFiberEvenIndicator_measurable :
    Measurable (partitionFiberEvenIndicator ρ n U) := by
  let F : (Fin j → (Fin n → Fin 2)) → ℝ := fun p =>
    if ∀ c : Fin n → Fin 2, Even ((Finset.univ.filter (fun l => p l = c)).card)
      then 1 else 0
  have hF : Measurable F := measurable_of_finite _
  apply hF.comp
  apply Measurable.of_eval
  intro l
  exact (partitionFieldPattern_measurable hρ n).comp
    (measurable_id.prodMk measurable_const)

omit hρ
include hj

theorem partitionFiberEvenIndicator_le_pairs :
    partitionFiberEvenIndicator ρ n U h ≤
      ∑ q : CellMomentQuadruple j, partitionFiberBothIndicator ρ n
        (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3)) h := by
  unfold partitionFiberEvenIndicator
  split_ifs with heven
  · obtain ⟨a, _, b, _, c, _, e, _, hba, hca, hcb, hea, heb, hec, hab, hce⟩ :=
      even_cells_two_disjoint_pairs (by simpa using hj) heven
    let q : CellMomentQuadruple j := ⟨![a,b,c,e], by
        intro i l hil
        fin_cases i <;> fin_cases l <;> simp_all⟩
    have hq : partitionFiberBothIndicator ρ n
        (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3)) h = 1 := by
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, partitionFiberBothIndicator]
      simp [*]
    rw [← hq]
    exact Finset.single_le_sum (f := fun q : CellMomentQuadruple j =>
      partitionFiberBothIndicator ρ n (U (q.val 0)) (U (q.val 1))
        (U (q.val 2)) (U (q.val 3)) h) (fun q _ => by
      unfold partitionFiberBothIndicator
      positivity) (Finset.mem_univ q)
  · apply Finset.sum_nonneg
    intro q _
    unfold partitionFiberBothIndicator
    positivity

def poissonCellEvenIndicator
    (z : partitionFieldMark H) : ℝ := partitionFiberEvenIndicator ρ z.1 U z.2.1

omit hj
include hρ

theorem poissonCellEvenIndicator_measurable :
    Measurable (poissonCellEvenIndicator ρ U) :=
  measurable_sigma_of_fibers (fun n =>
    (partitionFiberEvenIndicator_measurable ρ hρ n U).comp measurable_fst)

/-- The actual field moment is the probability of even occupancy, from the
constructed independent fair signs and the true Poisson mark law. -/
theorem poissonCellField_product_moment_eq_even :
    (∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r) =
      ∫ z, poissonCellEvenIndicator ρ U z ∂poissonCellFieldLaw μ r := by
  rw [poissonCellField_integral_series r
    (Finset.measurable_prod _ (fun l _ => poissonCellFieldValue_measurable_fixed hρ))
    (fun z => by simp only [Finset.abs_prod, poissonCellFieldValue_abs,
      Finset.prod_const_one, le_refl]),
    poissonCellField_integral_series r (poissonCellEvenIndicator_measurable ρ hρ U)
      (fun z => by unfold poissonCellEvenIndicator partitionFiberEvenIndicator
                   split_ifs <;> norm_num)]
  apply tsum_congr
  intro n
  congr 1
  change (∫ z, ∏ l, partitionFieldFiberValue ρ z (U l) ∂partitionFieldFiberLaw μ n) = _
  rw [partitionFieldFiber_product_moment hρ]
  change (∫ h, partitionFiberEvenIndicator ρ n U h ∂Measure.pi (fun _ : Fin n => μ)) =
    ∫ z, partitionFiberEvenIndicator ρ n U z.1
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (cellSignLaw (Fin n → Fin 2))
  rw [integral_fun_fst]
  simp

include hj

/-- The source two-pair exponential higher-moment envelope for the actual
constructed Poisson cell field, for all orders at least four. -/
theorem poissonCellField_product_moment_abs_le_two_pairs :
    |∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r| ≤
      ∑ q : CellMomentQuadruple j, Real.exp (-(r : ℝ) / 2 *
        ((1 - partitionSameProbability μ ρ (U (q.val 0)) (U (q.val 1))) +
          (1 - partitionSameProbability μ ρ (U (q.val 2)) (U (q.val 3))))) := by
  rw [abs_of_nonneg (by
      rw [poissonCellField_integral_series r
        (Finset.measurable_prod _ (fun l _ => poissonCellFieldValue_measurable_fixed hρ))
        (fun z => by simp only [Finset.abs_prod, poissonCellFieldValue_abs,
          Finset.prod_const_one, le_refl])]
      apply tsum_nonneg
      intro n
      simp only [poissonCellFieldValue, partitionFieldFiber_product_moment hρ]
      positivity)]
  have poissonCellField_product_moment_le_two_pair_probabilities :
      (∫ z, ∏ l, poissonCellFieldValue ρ z (U l) ∂poissonCellFieldLaw μ r) ≤
        ∑ q : CellMomentQuadruple j, Real.exp (-(r : ℝ) *
          (1 - partitionBothProbability μ ρ (U (q.val 0)) (U (q.val 1))
            (U (q.val 2)) (U (q.val 3)))) := by
    rw [poissonCellField_product_moment_eq_even μ r ρ hρ U]
    have hi : Integrable (poissonCellEvenIndicator ρ U) (poissonCellFieldLaw μ r) :=
      Integrable.of_bound (poissonCellEvenIndicator_measurable ρ hρ U).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun z => by
          unfold poissonCellEvenIndicator partitionFiberEvenIndicator
          split_ifs <;> norm_num))
    have hq (q : CellMomentQuadruple j) : Integrable (poissonCellBothIndicator ρ
        (U (q.val 0)) (U (q.val 1)) (U (q.val 2)) (U (q.val 3))) (poissonCellFieldLaw μ r) :=
      Integrable.of_bound (poissonCellBothIndicator_measurable ρ hρ _ _ _ _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun z => by
          unfold poissonCellBothIndicator partitionFiberBothIndicator
          split_ifs <;> norm_num))
    apply LE.le.trans_eq (integral_mono hi (integrable_finsetSum Finset.univ (fun q _ => hq q))
      (fun z => partitionFiberEvenIndicator_le_pairs ρ z.1 hj U z.2.1))
    rw [integral_finsetSum Finset.univ (fun q _ => hq q)]
    apply Finset.sum_congr rfl
    intro q _
    exact poissonCellBothIndicator_integral ρ hρ _ _ _ _
  apply poissonCellField_product_moment_le_two_pair_probabilities.trans
  apply Finset.sum_le_sum
  intro q _
  apply Real.exp_le_exp.mpr
  let a := U (q.val 0)
  let b := U (q.val 1)
  let c := U (q.val 2)
  let e := U (q.val 3)
  have h :
      ((1 - partitionSameProbability μ ρ a b) +
        (1 - partitionSameProbability μ ρ c e)) / 2 ≤
          1 - partitionBothProbability μ ρ a b c e := by
    have hp : Integrable (fun h => pairSameIndicator ρ a b h * pairSameIndicator ρ c e h) μ :=
      Integrable.of_bound
        ((pairSameIndicator_measurable hρ a b).mul
          (pairSameIndicator_measurable hρ c e)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun h => by
          unfold pairSameIndicator
          split_ifs <;> norm_num))
    have h := integral_mono hp
      (((pairSameIndicator_integrable μ hρ a b).add
        (pairSameIndicator_integrable μ hρ c e)).div_const 2) (fun h => show
        pairSameIndicator ρ a b h * pairSameIndicator ρ c e h ≤
          (pairSameIndicator ρ a b h + pairSameIndicator ρ c e h) / 2 by
        unfold pairSameIndicator
        split_ifs <;> norm_num)
    rw [integral_div] at h
    change (∫ h, pairSameIndicator ρ a b h * pairSameIndicator ρ c e h ∂μ) ≤
      (∫ h, pairSameIndicator ρ a b h + pairSameIndicator ρ c e h ∂μ) / 2 at h
    rw [integral_add (pairSameIndicator_integrable μ hρ a b)
      (pairSameIndicator_integrable μ hρ c e)] at h
    change partitionBothProbability μ ρ a b c e ≤
      (partitionSameProbability μ ρ a b + partitionSameProbability μ ρ c e) / 2 at h
    linarith
  nlinarith
end

section
/-! The actual bounded Gaussian-hyperplane cell field: a Borel probability
law with exact exponential Euclidean covariance and vanishing odd moments. -/

set_option backward.isDefEq.respectTransparency false

section
variable (d : ℕ)

theorem hyperplaneNormalizingConstant_actual :
    hyperplaneNormalizingConstant d = 2 * d * gaussianAbsoluteMean :=
  show hyperplaneNormalizingConstant d =
    2 * d * (∫ z : ℝ, |z| ∂standardGaussianLine) by
    rw [hyperplaneNormalizingConstant, integral_const_mul]
    unfold hyperplaneRadius
    rw [integral_finsetSum _ (fun r _ => (hyperplane_coordinate_integrable r).abs)]
    have hi (r : Fin d) : (∫ Z : Covariate d, |Z r| ∂standardGaussianPi d) =
        ∫ z : ℝ, |z| ∂standardGaussianLine := integral_comp_eval (μ := fun _ : Fin d => standardGaussianLine)
        (f := fun z : ℝ => |z|) (i := r) (by fun_prop)
    simp_rw [hi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem hyperplaneNormalizingConstant_pos [NeZero d] :
    0 < hyperplaneNormalizingConstant d := by
  rw [hyperplaneNormalizingConstant_actual]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d))) gaussianAbsoluteMean_pos

def gaussianHyperplaneLaw : Measure (Covariate d × ℝ) :=
  (ENNReal.ofReal (hyperplaneNormalizingConstant d))⁻¹ • gaussianHyperplaneIntensity d

end

instance gaussianHyperplaneLaw_probability (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (gaussianHyperplaneLaw d) := by
  constructor
  rw [gaussianHyperplaneLaw, Measure.smul_apply, smul_eq_mul,
    gaussianHyperplaneIntensity_univ_ofReal]
  exact ENNReal.inv_mul_cancel (by simp [hyperplaneNormalizingConstant_pos d])
    ENNReal.ofReal_ne_top

section
variable {d : ℕ} [NeZero d] {u v : Covariate d}

theorem gaussianHyperplaneLaw_separation_real
    (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    (gaussianHyperplaneLaw d).real (hyperplaneSeparationSet u v) =
      euclideanNorm (fun r => u r - v r) / (2 * d) := by
  rw [gaussianHyperplaneLaw, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hyperplaneNormalizingConstant_pos d).le]
  have gaussianHyperplaneIntensity_separation_ofReal :
      gaussianHyperplaneIntensity d (hyperplaneSeparationSet u v) =
        ENNReal.ofReal (∫ Z, |gaussianPhase u Z - gaussianPhase v Z| ∂standardGaussianPi d) := by
    rw [gaussianHyperplaneIntensity_separation u v hu hv]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((hyperplanePhase_integrable u).sub (hyperplanePhase_integrable v)).abs
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).symm
  rw [measureReal_def, gaussianHyperplaneIntensity_separation_ofReal]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => abs_nonneg _))]
  have gaussianPhase_sub (u v Z : Covariate d) :
      gaussianPhase u Z - gaussianPhase v Z = gaussianPhase (fun r => u r - v r) Z := by
    simp only [gaussianPhase, sub_mul, Finset.sum_sub_distrib]
  simp_rw [gaussianPhase_sub]
  rw [gaussianPhase_abs_integral, hyperplaneNormalizingConstant_actual]
  have hg := gaussianAbsoluteMean_pos.ne'
  field_simp

theorem gaussianHyperplaneLaw_same_complement :
    1 - partitionSameProbability (gaussianHyperplaneLaw d) hyperplaneHalfspace u v =
      (gaussianHyperplaneLaw d).real (hyperplaneSeparationSet u v) := by
  let s := {h | hyperplaneHalfspace h u = hyperplaneHalfspace h v}
  have hs : MeasurableSet s := (hyperplaneSeparationSet_measurable u v).of_compl
  have he : partitionSameProbability (gaussianHyperplaneLaw d) hyperplaneHalfspace u v =
      (gaussianHyperplaneLaw d).real s := by
    simpa only [partitionSameProbability, s, Set.indicator, Pi.one_apply, Set.mem_setOf_eq] using
      (integral_indicator_one (μ := gaussianHyperplaneLaw d) hs)
  rw [he]
  change 1 - (gaussianHyperplaneLaw d).real s = (gaussianHyperplaneLaw d).real sᶜ
  rw [measureReal_compl hs]
  simp

end

def boundedHyperplaneFieldLaw (d : ℕ) (T : ℝ) : Measure (partitionFieldMark (Covariate d × ℝ)) :=
  poissonCellFieldLaw (gaussianHyperplaneLaw d) (Real.toNNReal (2 * d * T))

def boundedHyperplaneFieldValue {d : ℕ} (z : partitionFieldMark (Covariate d × ℝ))
    (u : Covariate d) : ℝ := poissonCellFieldValue hyperplaneHalfspace z u

instance boundedHyperplaneFieldLaw_probability (d : ℕ) [NeZero d] (T : ℝ) :
    IsProbabilityMeasure (boundedHyperplaneFieldLaw d T) := by
  unfold boundedHyperplaneFieldLaw
  infer_instance

section
variable (d : ℕ)

theorem boundedHyperplaneFieldLaw_measurable :
    Measurable (boundedHyperplaneFieldLaw d) := (poissonCellFieldLaw_measurable (gaussianHyperplaneLaw d)).comp
    (measurable_real_toNNReal.comp (measurable_const.mul measurable_id))

theorem boundedHyperplaneFieldValue_measurable :
    Measurable (fun z : partitionFieldMark (Covariate d × ℝ) × Covariate d =>
      boundedHyperplaneFieldValue z.1 z.2) :=
  by
    let H := (Covariate d) × ℝ
    let X := Covariate d
    letI : TopologicalSpace H := (upgradeStandardBorel H).toTopologicalSpace
    letI : BorelSpace H := (upgradeStandardBorel H).toBorelSpace
    letI : TopologicalSpace X := (upgradeStandardBorel X).toTopologicalSpace
    letI : BorelSpace X := (upgradeStandardBorel X).toBorelSpace
    letI : BorelSpace (partitionFieldMark H) := sigma_borelSpace_actual
    letI : BorelSpace (Σ n : ℕ, partitionFieldFiber H n × X) := sigma_borelSpace_actual
    have hf : Measurable (fun z : Σ n : ℕ, partitionFieldFiber H n × X =>
        partitionFieldFiberValue hyperplaneHalfspace z.2.1 z.2.2) :=
      measurable_sigma_of_fibers (partitionFieldFiberValue_measurable
        hyperplaneHalfspace_measurable)
    exact hf.comp (Homeomorph.sigmaProdDistrib.measurable)

end

theorem boundedHyperplaneFieldValue_abs {d : ℕ}
    {z : partitionFieldMark (Covariate d × ℝ)} {u : Covariate d} :
    |boundedHyperplaneFieldValue z u| = 1 := poissonCellFieldValue_abs

variable (d : ℕ) [NeZero d] (T : ℝ) (hT : 0 ≤ T)
include hT

end

end NearlyMinimax
