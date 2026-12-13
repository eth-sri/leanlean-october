module

public import NearlyMinimax.SpatialCardinalCovariance
public import NearlyMinimax.HighSeparatedRows
public import NearlyMinimax.ActualSeparatedPacket
public import NearlyMinimax.PoissonCellMomentBounds
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set MvPolynomial
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev standardGaussianLine : Measure ℝ := gaussianReal 0 1
abbrev standardGaussianPi (d : ℕ) : Measure (Covariate d) := Measure.pi (fun _ => standardGaussianLine)
def gaussianPhase {d : ℕ} (w Z : Covariate d) : ℝ := ∑ l, w l * Z l
def gaussianAbsoluteMean : ℝ := ∫ z : ℝ, |z| ∂standardGaussianLine

theorem gaussianAbsoluteMean_pos : 0 < gaussianAbsoluteMean := by
  by_contra h
  have habs : (fun z : ℝ => |z|) =ᵐ[standardGaussianLine] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
      (by simpa only [Real.norm_eq_abs, id_eq] using (IsGaussian.integrable_id (μ := standardGaussianLine)).norm)).mp
      (le_antisymm (not_lt.mp h) (integral_nonneg fun _ => abs_nonneg _))
  have hv := variance_congr (habs.mono fun z hz => abs_eq_zero.mp hz : id =ᵐ[standardGaussianLine] fun _ => (0 : ℝ))
  rw [variance_id_gaussianReal] at hv
  change (1 : ℝ) = Var[(0 : ℝ → ℝ); standardGaussianLine] at hv
  rw [variance_zero] at hv; exact one_ne_zero hv

theorem gaussianPhase_abs_integral {d : ℕ} (v : Covariate d) :
    (∫ Z, |gaussianPhase v Z| ∂standardGaussianPi d) = gaussianAbsoluteMean * euclideanNorm v := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (WithLp.toLp 2 v)
  have hmap : (standardGaussianPi d).map (gaussianPhase v) = standardGaussianLine.map (fun z : ℝ => euclideanNorm v * z) := by
    have hf : gaussianPhase v = L ∘ WithLp.toLp 2 := funext fun Z => by
      simp only [Function.comp_apply, L, innerSL_apply_apply, gaussianPhase, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal L,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]; congr 1; apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; simp only [L, innerSL_apply_norm]
    simp only [euclideanNorm, EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]; rfl
  have hp : Measurable (gaussianPhase v) := by unfold gaussianPhase; fun_prop
  rw [← integral_map hp.aemeasurable (by fun_prop), hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (show 0 ≤ euclideanNorm v by unfold euclideanNorm; positivity)]
  rw [integral_const_mul, mul_comm]; rfl

private theorem stdGauss_cexp (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z * x) ∂standardGaussianLine) = Complex.exp (z ^ 2 / 2) := by
  simpa only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul, zero_add] using
    complexMGF_id_gaussianReal (μ := 0) (v := 1) z

private theorem stdGauss_cexp_deriv (z : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (z ^ 2 / 2)) (z * Complex.exp (z ^ 2 / 2)) z := by
  have hp : HasDerivAt (fun z : ℂ => z ^ 2 / 2) z z := by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;> simp only [Pi.pow_apply, id_eq] <;> ring
  simpa only [mul_comm] using hp.cexp

private theorem stdGauss_cmom1 (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) * Complex.exp (z * x) ∂standardGaussianLine) = z * Complex.exp (z ^ 2 / 2) := by
  have h := hasDerivAt_complexMGF (by simp [integrableExpSet_id_gaussianReal] : z.re ∈ interior (integrableExpSet id standardGaussianLine))
  rw [show complexMGF id standardGaussianLine = fun z => Complex.exp (z ^ 2 / 2) from funext stdGauss_cexp] at h
  exact h.unique (stdGauss_cexp_deriv z)

private theorem stdGauss_cmom2 (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (z * x) ∂standardGaussianLine) = (1 + z ^ 2) * Complex.exp (z ^ 2 / 2) := by
  have h := hasDerivAt_integral_pow_mul_exp (by simp [integrableExpSet_id_gaussianReal] : z.re ∈ interior (integrableExpSet id standardGaussianLine)) 1
  simp only [id_eq, pow_one, Nat.reduceAdd] at h
  rw [show (fun z : ℂ => ∫ x : ℝ, (x : ℂ) * Complex.exp (z * x) ∂standardGaussianLine) = fun z => z * Complex.exp (z ^ 2 / 2) from funext stdGauss_cmom1] at h
  exact (h.unique ((hasDerivAt_id z).mul (stdGauss_cexp_deriv z))).trans (by simp only [id_eq]; ring)

private def gFMF (p : ℕ) (t : ℝ) : ℂ := if p = 0 then 1 else if p = 1 then (t : ℂ) * Complex.I else 1 - (t : ℂ) ^ 2

private theorem stdGauss_monom_int {d : ℕ} (p : Fin d → ℕ) (w : Covariate d) :
    Integrable (fun Z => (∏ l, (Z l : ℂ) ^ p l) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)) (standardGaussianPi d) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => standardGaussianLine) fun l =>
    integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
      (by simp [integrableExpSet_id_gaussianReal] : (((w l : ℂ) * Complex.I).re) ∈ interior (integrableExpSet id standardGaussianLine)) (p l)
  convert h using 1; funext Z
  simp only [gaussianPhase, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum, Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun l _ => by congr 1; simp only [id_eq]; ring)

private theorem stdGauss_monom_char {d : ℕ} (p : Fin d → ℕ) (hp : ∀ l, p l ≤ 2) (w : Covariate d) :
    (∫ Z, (∏ l, (Z l : ℂ) ^ p l) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) ∂standardGaussianPi d) =
      (∏ l, gFMF (p l) (w l)) * Complex.exp ((-(∑ l, (w l) ^ 2) / 2 : ℝ) : ℂ) := by
  have hprod (Z : Covariate d) : (∏ l, (Z l : ℂ) ^ p l) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) =
      ∏ l, (Z l : ℂ) ^ p l * Complex.exp ((w l : ℂ) * Complex.I * Z l) := by
    simp only [gaussianPhase, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum, Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => by congr 1; ring)
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (fun (l : Fin d) (x : ℝ) => (x : ℂ) ^ p l * Complex.exp ((w l : ℂ) * Complex.I * x))]
  have h1d (l : Fin d) : (∫ x : ℝ, (x : ℂ) ^ p l * Complex.exp ((w l : ℂ) * Complex.I * x) ∂standardGaussianLine) =
      gFMF (p l) (w l) * Complex.exp ((-(w l) ^ 2 / 2 : ℝ) : ℂ) := by
    have he : ((w l : ℂ) * Complex.I) ^ 2 / 2 = ((-(w l) ^ 2 / 2 : ℝ) : ℂ) := by push_cast; rw [mul_pow, Complex.I_sq]; ring
    have hpl := hp l; rcases (by omega : p l = 0 ∨ p l = 1 ∨ p l = 2) with h | h | h <;> rw [h]
    · simp only [pow_zero, one_mul, gFMF, ite_true]; rw [stdGauss_cexp, he]
    · simp only [pow_one, gFMF, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]; rw [stdGauss_cmom1, he]
    · simp only [gFMF, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]; rw [stdGauss_cmom2, he]
      congr 1; rw [mul_pow, Complex.I_sq]; ring
  simp_rw [h1d, Finset.prod_mul_distrib]; congr 1; rw [← Complex.exp_sum]; congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum, neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

def gaussianHermite {d : ℕ} (a b : Fin d) (Z : Covariate d) : ℝ := (if a = b then 1 else 0) - Z a * Z b

private theorem gaussianCross_int {d : ℕ} (a b : Fin d) :
    Integrable (fun Z : Covariate d => Z a * Z b) (standardGaussianPi d) := by
  classical
  have hi := (stdGauss_monom_int (fun l => (if l = a then 1 else 0) + (if l = b then 1 else 0)) (fun _ => 0)).re
  have hp (Z : Covariate d) : (∏ l, (Z l : ℂ) ^ ((if l = a then 1 else 0) + (if l = b then 1 else 0))) = (Z a : ℂ) * Z b := by
    simp only [pow_add, Finset.prod_mul_distrib]
    have h1 (c : Fin d) : (∏ l, (Z l : ℂ) ^ (if l = c then 1 else 0)) = Z c := by
      simp_rw [show ∀ l, (Z l : ℂ) ^ (if l = c then 1 else 0) = if l = c then (Z c : ℂ) else 1 from
        fun l => by split_ifs with hl <;> simp [hl], Fintype.prod_ite_eq']
    rw [h1 a, h1 b]
  simpa [hp, gaussianPhase, Complex.mul_re] using hi

private theorem stdGauss_hermite_cos {d : ℕ} (w : Covariate d) (a b : Fin d) :
    (∫ Z, gaussianHermite a b Z * Real.cos (gaussianPhase w Z) ∂standardGaussianPi d) =
      (w a * w b) * Real.exp (-(∑ l, (w l) ^ 2) / 2) := by
  classical
  let e (l : Fin d) := (if l = a then 1 else 0) + (if l = b then 1 else 0)
  have he (l : Fin d) : e l ≤ 2 := by dsimp [e]; split_ifs <;> omega
  have hp (Z : Covariate d) : (∏ l, (Z l : ℂ) ^ e l) = (Z a : ℂ) * Z b := by
    simp only [e, pow_add, Finset.prod_mul_distrib]
    have h1 (c : Fin d) : (∏ l, (Z l : ℂ) ^ (if l = c then 1 else 0)) = Z c := by
      simp_rw [show ∀ l, (Z l : ℂ) ^ (if l = c then 1 else 0) = if l = c then (Z c : ℂ) else 1 from
        fun l => by split_ifs with hl <;> simp [hl], Fintype.prod_ite_eq']
    rw [h1 a, h1 b]
  have hf : (∏ l, gFMF (e l) (w l)) = (if a = b then (1 : ℂ) else 0) - (w a : ℂ) * w b := by
    by_cases hab : a = b
    · subst b; simp_rw [show ∀ l, gFMF (e l) (w l) = if l = a then 1 - (w a : ℂ) ^ 2 else 1 from
        fun l => by by_cases hl : l = a <;> simp [e, gFMF, hl], Fintype.prod_ite_eq', ite_true, pow_two]
    · have hfn (l : Fin d) : gFMF (e l) (w l) = (if l = a then (w a : ℂ) * Complex.I else 1) * (if l = b then (w b : ℂ) * Complex.I else 1) := by
        by_cases hla : l = a
        · subst l; simp [e, gFMF, hab]
        · by_cases hlb : l = b
          · subst l; simp [e, gFMF, hab, Ne.symm hab]
          · simp [e, gFMF, hla, hlb]
      simp_rw [hfn, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
      rw [ite_eq_right hab]
      calc _ = (w a : ℂ) * w b * Complex.I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
  have h0 := stdGauss_monom_char (fun _ : Fin d => 0) (fun _ => by omega) w
  have h2 := stdGauss_monom_char e he w
  have hi0 := stdGauss_monom_int (fun _ : Fin d => 0) w
  have hi2 := stdGauss_monom_int e w
  simp only [pow_zero, Finset.prod_const_one, one_mul, gFMF, ite_true] at h0 hi0
  simp only [hp, hf] at h2 hi2
  have hc : (∫ Z, ((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) ∂standardGaussianPi d) =
      ((w a : ℂ) * w b) * Complex.exp ((-(∑ l, (w l) ^ 2) / 2 : ℝ) : ℂ) := by
    simp_rw [sub_mul]; rw [integral_sub (hi0.const_mul _) hi2, integral_const_mul, h0, h2]; ring
  have hre := integral_re (((hi0.const_mul (if a = b then (1 : ℂ) else 0)).sub hi2).congr
    (Filter.Eventually.of_forall fun Z => (sub_mul _ _ _).symm))
  change (∫ Z, (((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I)).re ∂standardGaussianPi d) =
    (∫ Z, ((if a = b then (1 : ℂ) else 0) - (Z a : ℂ) * Z b) * Complex.exp ((gaussianPhase w Z : ℂ) * Complex.I) ∂standardGaussianPi d).re at hre
  have h := congrArg Complex.re hc; rw [← hre] at h
  simpa only [gaussianHermite, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_add, mul_zero, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re, apply_ite Complex.re, Complex.one_re, Complex.zero_re,
    apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self] using h

private theorem stdGauss_hermite_abs_le_two {d : ℕ} (a b : Fin d) :
    (∫ Z, |gaussianHermite a b Z| ∂standardGaussianPi d) ≤ 2 := by
  have hsq (c : Fin d) : (∫ Z : Covariate d, (Z c) ^ 2 ∂standardGaussianPi d) = 1 := by
    have h := stdGauss_hermite_cos (fun _ => 0) c c
    simp only [gaussianHermite, ite_true, gaussianPhase, zero_mul, Finset.sum_const_zero, Real.cos_zero, mul_one,
      zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero] at h
    rw [integral_sub (integrable_const 1) (gaussianCross_int c c)] at h
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
    simp_rw [pow_two]; linarith
  have ha : Integrable (fun Z : Covariate d => (Z a) ^ 2) (standardGaussianPi d) := by simpa only [pow_two] using gaussianCross_int a a
  have hb : Integrable (fun Z : Covariate d => (Z b) ^ 2) (standardGaussianPi d) := by simpa only [pow_two] using gaussianCross_int b b
  have hab : Integrable (fun Z : Covariate d => (Z a) ^ 2 + (Z b) ^ 2) (standardGaussianPi d) := ha.add hb
  have hi : Integrable (fun Z : Covariate d => 1 + ((Z a) ^ 2 + (Z b) ^ 2) / 2) (standardGaussianPi d) :=
    (integrable_const 1).add (hab.div_const 2)
  have hm := integral_mono (((integrable_const (if a = b then (1 : ℝ) else 0)).sub (gaussianCross_int a b) : Integrable (gaussianHermite a b) _)).abs hi fun Z => by
    have hc : |Z a * Z b| ≤ ((Z a) ^ 2 + (Z b) ^ 2) / 2 := by rw [abs_mul]; nlinarith [sq_nonneg (|Z a| - |Z b|), sq_abs (Z a), sq_abs (Z b)]
    have h1 : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    exact (abs_sub _ _).trans (add_le_add h1 hc)
  rw [integral_add (integrable_const 1) (hab.div_const 2), integral_div, integral_add ha hb, hsq a, hsq b] at hm
  norm_num at hm; exact hm

abbrev GaussianPrimitiveIndex (d : ℕ) := (Fin d × Fin d) × (Bool × Bool) × Bool
abbrev GaussianPrimitiveMark (d : ℕ) := Covariate d × GaussianPrimitiveIndex d

def gaussianPrimitiveMeasure (d : ℕ) : Measure (GaussianPrimitiveMark d) := (standardGaussianPi d).prod Measure.count

instance gaussianPrimitiveMeasure_isFinite (d : ℕ) : IsFiniteMeasure (gaussianPrimitiveMeasure d) := by
  unfold gaussianPrimitiveMeasure; infer_instance

def gaussianTrig {d : ℕ} (lam t : ℝ) (Z x : Covariate d) (s : Bool) : ℝ :=
  if s then Real.sin (gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z)
  else Real.cos (gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z)

def gaussianAffinePolynomial {d : ℕ} (a : Fin d) (s : Bool) : MvPolynomial (Fin d) ℝ := if s then C (-8) * X a else C 2
def gaussianAffineFactor {d : ℕ} (a : Fin d) (s : Bool) (y : Covariate d) : ℝ := if s then 1 else y a / 2
def gaussianPrimitiveLeft {d : ℕ} (lam t : ℝ) (e : GaussianPrimitiveMark d) (x : Covariate d) : ℝ := gaussianTrig lam t e.1 x e.2.2.2
def gaussianPrimitiveRight {d : ℕ} (lam t : ℝ) (e : GaussianPrimitiveMark d) (y : Covariate d) : ℝ :=
  gaussianTrig lam t e.1 y e.2.2.2 * gaussianAffineFactor e.2.1.1 e.2.2.1.1 y * gaussianAffineFactor e.2.1.2 e.2.2.1.2 y
def gaussianPrimitiveAmplitude {d : ℕ} (lam : ℝ) (e : GaussianPrimitiveMark d) (β β' : Fin d →₀ ℕ) : ℝ :=
  lam / 2 * gaussianHermite e.2.1.1 e.2.1.2 e.1 *
    (gaussianAffinePolynomial e.2.1.1 e.2.2.1.1).coeff β * (gaussianAffinePolynomial e.2.1.2 e.2.2.1.2).coeff β'

private theorem gaussianTrig_abs_le_one {d : ℕ} (lam t : ℝ) (Z x : Covariate d) (s : Bool) : |gaussianTrig lam t Z x s| ≤ 1 := by
  cases s <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true]
  · exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

theorem gaussianPrimitiveLeft_bound {d : ℕ} (lam t : ℝ) (e : GaussianPrimitiveMark d) (x : Covariate d) :
    |gaussianPrimitiveLeft lam t e x| ≤ 1 := gaussianTrig_abs_le_one _ _ _ _ _

theorem gaussianPrimitiveRight_bound {d : ℕ} (lam t : ℝ) (e : GaussianPrimitiveMark d) (y : Covariate d) (hy : ∀ a, |y a| ≤ 2) :
    |gaussianPrimitiveRight lam t e y| ≤ 1 := by
  have hf (a : Fin d) (s : Bool) : |gaussianAffineFactor a s y| ≤ 1 := by
    cases s
    · simp only [gaussianAffineFactor, Bool.false_eq_true, ite_false, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hy a)
    · simp [gaussianAffineFactor]
  unfold gaussianPrimitiveRight; rw [abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul (gaussianTrig_abs_le_one _ _ _ _ _) (hf _ _) (abs_nonneg _) zero_le_one) (hf _ _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem gaussianPrimitiveLeft_scale_measurable {d : ℕ} (lam : ℝ) (x : Covariate d) :
    Measurable (fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveLeft lam z.1 z.2 x) := by
  have hm : Measurable (fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d => gaussianPrimitiveLeft lam z.1.1 (z.1.2, z.2) x) :=
    measurable_from_prod_countable_left fun h => by
      change Measurable (fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 x h.2.2)
      cases h.2.2 <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true] <;> unfold gaussianPhase <;> fun_prop
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

theorem gaussianPrimitiveRight_scale_measurable {d : ℕ} (lam : ℝ) (y : Covariate d) :
    Measurable (fun z : ℝ × GaussianPrimitiveMark d => gaussianPrimitiveRight lam z.1 z.2 y) := by
  have hm : Measurable (fun z : (ℝ × Covariate d) × GaussianPrimitiveIndex d => gaussianPrimitiveRight lam z.1.1 (z.1.2, z.2) y) :=
    measurable_from_prod_countable_left fun h => by
      change Measurable (fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 y h.2.2 *
        gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y)
      have ht : Measurable (fun z : ℝ × Covariate d => gaussianTrig lam z.1 z.2 y h.2.2) := by
        cases h.2.2 <;> simp only [gaussianTrig, Bool.false_eq_true, ite_false, ite_true] <;> unfold gaussianPhase <;> fun_prop
      exact (ht.mul_const _).mul_const _
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

theorem gaussianPrimitive_observable_integrable {d : ℕ} (lam t : ℝ) (x y : Covariate d) (β β' : Fin d →₀ ℕ) :
    Integrable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveLeft lam t e x *
      gaussianPrimitiveRight lam t e y * gaussianPrimitiveAmplitude lam e β β') (gaussianPrimitiveMeasure d) := by
  have hL : Measurable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveLeft lam t e x) :=
    (gaussianPrimitiveLeft_scale_measurable lam x).comp (measurable_const.prodMk measurable_id)
  have hR : Measurable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveRight lam t e y) :=
    (gaussianPrimitiveRight_scale_measurable lam y).comp (measurable_const.prodMk measurable_id)
  have hA : Integrable (fun e : GaussianPrimitiveMark d => gaussianPrimitiveAmplitude lam e β β') (gaussianPrimitiveMeasure d) :=
    joint_finite_integrable _ _
      (fun h => by
        change Measurable (fun Z : Covariate d => lam / 2 * gaussianHermite h.1.1 h.1.2 Z *
          (gaussianAffinePolynomial h.1.1 h.2.1.1).coeff β * (gaussianAffinePolynomial h.1.2 h.2.1.2).coeff β')
        exact (((measurable_const.sub ((measurable_pi_apply h.1.1).mul (measurable_pi_apply h.1.2))).const_mul _).mul_const _).mul_const _)
      (fun h => by
        change Integrable (fun Z : Covariate d => lam / 2 * gaussianHermite h.1.1 h.1.2 Z *
          (gaussianAffinePolynomial h.1.1 h.2.1.1).coeff β * (gaussianAffinePolynomial h.1.2 h.2.1.2).coeff β') (standardGaussianPi d)
        exact ((((integrable_const _).sub (gaussianCross_int h.1.1 h.1.2)).const_mul _).mul_const _).mul_const _)
  let L := ∑ h : GaussianPrimitiveIndex d, |gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y|
  have hi := hA.mul_bdd (hL.mul hR).aestronglyMeasurable (Filter.Eventually.of_forall fun e => by
    change |gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y| ≤ L
    unfold gaussianPrimitiveLeft gaussianPrimitiveRight; rw [abs_mul, abs_mul, abs_mul]
    have ht := mul_le_mul (gaussianTrig_abs_le_one lam t e.1 x e.2.2.2) (gaussianTrig_abs_le_one lam t e.1 y e.2.2.2) (abs_nonneg _) zero_le_one
    have hl : |gaussianAffineFactor e.2.1.1 e.2.2.1.1 y| * |gaussianAffineFactor e.2.1.2 e.2.2.1.2 y| ≤ L := by
      rw [← abs_mul]
      exact Finset.single_le_sum (f := fun h : GaussianPrimitiveIndex d => |gaussianAffineFactor h.1.1 h.2.1.1 y * gaussianAffineFactor h.1.2 h.2.1.2 y|) (fun h _ => abs_nonneg _) (Finset.mem_univ e.2)
    calc _ = (|gaussianTrig lam t e.1 x e.2.2.2| * |gaussianTrig lam t e.1 y e.2.2.2|) *
            (|gaussianAffineFactor e.2.1.1 e.2.2.1.1 y| * |gaussianAffineFactor e.2.1.2 e.2.2.1.2 y|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right ht (by positivity)).trans (by simpa using hl))
  convert hi using 1; funext e; simp only [Pi.mul_apply]; ring

theorem gaussianPrimitive_separated_exact {d : ℕ} (lam t : ℝ) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (x y : Covariate d) (β β' : Fin d →₀ ℕ) :
    t * lam ^ 2 * Real.exp (-(t * lam * spatialSquaredDistance x y)) *
      (spatialCardinalAffine x y).coeff β * (spatialCardinalAffine x y).coeff β' =
      ∫ e, gaussianPrimitiveLeft lam t e x * gaussianPrimitiveRight lam t e y *
        gaussianPrimitiveAmplitude lam e β β' ∂gaussianPrimitiveMeasure d := by
  classical
  let w : Covariate d := fun l => Real.sqrt (2 * lam * t) * (y l - x l)
  have hcos (Z : Covariate d) : Real.cos (gaussianPhase w Z) = ∑ s : Bool, gaussianTrig lam t Z x s * gaussianTrig lam t Z y s := by
    have he : gaussianPhase w Z = gaussianPhase (fun l => Real.sqrt (2 * lam * t) * y l) Z - gaussianPhase (fun l => Real.sqrt (2 * lam * t) * x l) Z := by
      simp only [gaussianPhase, w, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [he, Real.cos_sub]; simp only [Fintype.sum_bool, gaussianTrig, Bool.false_eq_true, ite_false, ite_true]; ring
  have hcoeff (γ : Fin d →₀ ℕ) : (spatialCardinalAffine x y).coeff γ =
      ∑ a : Fin d, (y a - x a) * ∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff γ := by
    have he : spatialCardinalAffine x y = ∑ a : Fin d, C (y a - x a) * ∑ s : Bool, C (gaussianAffineFactor a s y) * gaussianAffinePolynomial a s :=
      Finset.sum_congr rfl fun a _ => by
        simp only [Fintype.sum_bool, gaussianAffineFactor, gaussianAffinePolynomial, Bool.false_eq_true, ite_false, ite_true]
        rw [← C_mul, show y a / 2 * 2 = y a by ring]; simp only [C_1, one_mul, map_mul, map_neg]; ring
    rw [he]; simp only [coeff_sum, coeff_C_mul]
  let va (a : Fin d) := ∑ s : Bool, gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β
  let vb (b : Fin d) := ∑ s : Bool, gaussianAffineFactor b s y * (gaussianAffinePolynomial b s).coeff β'
  have hfin (Z : Covariate d) : (∑ h : GaussianPrimitiveIndex d,
      gaussianPrimitiveLeft lam t (Z, h) x * gaussianPrimitiveRight lam t (Z, h) y * gaussianPrimitiveAmplitude lam (Z, h) β β') =
      lam / 2 * ∑ a : Fin d, ∑ b : Fin d, gaussianHermite a b Z * va a * vb b * Real.cos (gaussianPhase w Z) := by
    simp only [Fintype.sum_prod_type]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    have hp (s s' : Bool) : (∑ p : Bool, gaussianPrimitiveLeft lam t (Z, ((a, b), ((s, s'), p))) x *
        gaussianPrimitiveRight lam t (Z, ((a, b), ((s, s'), p))) y * gaussianPrimitiveAmplitude lam (Z, ((a, b), ((s, s'), p))) β β') =
        (lam / 2 * gaussianHermite a b Z * Real.cos (gaussianPhase w Z)) *
        (gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β) *
        (gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β') := by
      rw [hcos]; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by unfold gaussianPrimitiveLeft gaussianPrimitiveRight gaussianPrimitiveAmplitude; dsimp only; ring
    simp_rw [hp]
    calc _ = (lam / 2 * gaussianHermite a b Z * Real.cos (gaussianPhase w Z)) *
            (∑ s : Bool, ∑ s' : Bool, (gaussianAffineFactor a s y * (gaussianAffinePolynomial a s).coeff β) *
              (gaussianAffineFactor b s' y * (gaussianAffinePolynomial b s').coeff β')) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
      _ = _ := by rw [← Fintype.sum_mul_sum]; dsimp only [va, vb]; ring
  rw [gaussianPrimitiveMeasure, integral_prod _ (gaussianPrimitive_observable_integrable lam t x y β β')]
  simp only [integral_count, hfin]
  have hi (a b : Fin d) : Integrable (fun Z : Covariate d => gaussianHermite a b Z * va a * vb b * Real.cos (gaussianPhase w Z)) (standardGaussianPi d) :=
    (((((integrable_const _).sub (gaussianCross_int a b)).mul_const (va a)).mul_const (vb b)).mul_bdd
      (by unfold gaussianPhase; fun_prop : Measurable fun Z => Real.cos (gaussianPhase w Z)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b]
  have hint (a b : Fin d) : (∫ Z, gaussianHermite a b Z * va a * vb b * Real.cos (gaussianPhase w Z) ∂standardGaussianPi d) =
      va a * vb b * (w a * w b) * Real.exp (-(t * lam * spatialSquaredDistance x y)) := by
    have he : (fun Z => gaussianHermite a b Z * va a * vb b * Real.cos (gaussianPhase w Z)) =
        fun Z => va a * vb b * (gaussianHermite a b Z * Real.cos (gaussianPhase w Z)) := funext fun Z => by ring
    rw [he, integral_const_mul, stdGauss_hermite_cos]
    have hw2 : (∑ l, (w l) ^ 2) = 2 * lam * t * spatialSquaredDistance x y := by
      unfold w spatialSquaredDistance; simp_rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * t)]; rw [Finset.mul_sum]
    rw [hw2, show -(2 * lam * t * spatialSquaredDistance x y) / 2 = -(t * lam * spatialSquaredDistance x y) by ring]; ring
  simp_rw [hint, hcoeff]
  change t * lam ^ 2 * Real.exp (-(t * lam * spatialSquaredDistance x y)) * (∑ a, (y a - x a) * va a) * (∑ b, (y b - x b) * vb b) =
    lam / 2 * ∑ a : Fin d, ∑ b : Fin d, va a * vb b * (w a * w b) * Real.exp (-(t * lam * spatialSquaredDistance x y))
  dsimp only [w]
  simp only [Finset.mul_sum, Finset.sum_mul]; conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * t)
  calc _ = lam / 2 * (2 * lam * t) * (y a - x a) * (y b - x b) * va a * vb b * Real.exp (-(t * lam * spatialSquaredDistance x y)) := by ring
    _ = lam / 2 * Real.sqrt (2 * lam * t) ^ 2 * (y a - x a) * (y b - x b) * va a * vb b * Real.exp (-(t * lam * spatialSquaredDistance x y)) := by rw [hs]
    _ = _ := by ring

def gaussianPolynomialProduct {κ : Type*} [Fintype κ] {d : ℕ} (a : κ → Fin d) (s : κ → Bool) : MvPolynomial (Fin d) ℝ :=
  ∏ i, gaussianAffinePolynomial (a i) (s i)

private theorem gaussianPolynomialProduct_frame_cost {κ : Type*} [Fintype κ] {d D : ℕ} (a : κ → Fin d) (s : κ → Bool) :
    (∑ β : HighFrameIndex d D, |highFrameCoefficients (gaussianPolynomialProduct a s) β|) ≤ (8 : ℝ) ^ Fintype.card κ := by
  classical
  have hm : gaussianPolynomialProduct a s = monomial (∑ i, if s i then Finsupp.single (a i) 1 else 0) (∏ i, if s i then (-8 : ℝ) else 2) := by
    unfold gaussianPolynomialProduct
    simp_rw [show ∀ i : κ, gaussianAffinePolynomial (a i) (s i) = monomial (if s i then Finsupp.single (a i) 1 else 0) (if s i then (-8 : ℝ) else 2) from
      fun i => by cases s i <;> simp only [gaussianAffinePolynomial, Bool.false_eq_true, ite_false, ite_true, C_apply, X, monomial_mul_monomial, zero_add, mul_one]]
    exact (monomial_sum_prod _ _ _).symm
  rw [hm]
  have he (β : HighFrameIndex d D) : |highFrameCoefficients (monomial (∑ i, if s i then Finsupp.single (a i) 1 else 0) (∏ i, if s i then (-8 : ℝ) else 2)) β| =
      |∏ i, if s i then (-8 : ℝ) else 2| * (if (∑ i, if s i then Finsupp.single (a i) 1 else 0) = polynomialBoxExponent β.val then 1 else 0) := by
    simp only [highFrameCoefficients, coeff_monomial]; split_ifs <;> simp
  simp_rw [he]; rw [← Finset.mul_sum]
  have hinj : Function.Injective (fun β : HighFrameIndex d D => polynomialBoxExponent β.val) := fun _ _ h => Subtype.ext (polynomial_box_exponent_injective h)
  have h1 : (∑ β : HighFrameIndex d D, if (∑ i, if s i then Finsupp.single (a i) 1 else 0) = polynomialBoxExponent β.val then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hx : ∃ β : HighFrameIndex d D, polynomialBoxExponent β.val = ∑ i, if s i then Finsupp.single (a i) 1 else 0
    · obtain ⟨β₀, hβ₀⟩ := hx
      simp_rw [show ∀ β : HighFrameIndex d D, ((∑ i, if s i then Finsupp.single (a i) 1 else 0) = polynomialBoxExponent β.val) ↔ β = β₀ from
        fun β => by rw [← hβ₀]; exact ⟨fun h => (hinj h).symm, fun h => by rw [h]⟩]; simp
    · have hne (β : HighFrameIndex d D) : (∑ i, if s i then Finsupp.single (a i) 1 else 0) ≠ polynomialBoxExponent β.val := fun h => hx ⟨β, h.symm⟩
      simp only [ite_eq_right (hne _), Finset.sum_const_zero]; norm_num
  have hprod : |∏ i, if s i then (-8 : ℝ) else 2| ≤ (8 : ℝ) ^ Fintype.card κ := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by cases s i <;> norm_num : ∀ i ∈ Finset.univ, |if s i then (-8 : ℝ) else 2| ≤ 8)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (by simpa only [mul_one] using hprod)

def gaussianPrimitiveScalar (d : ℕ) (lam : ℝ) (e : GaussianPrimitiveMark d) : ℝ := lam / 2 * gaussianHermite e.2.1.1 e.2.1.2 e.1
abbrev GaussianTensorMark (κ : Type*) (d : ℕ) := κ → GaussianPrimitiveMark d
def gaussianTensorMeasure (κ : Type*) [Fintype κ] (d : ℕ) : Measure (GaussianTensorMark κ d) := Measure.pi (fun _ => gaussianPrimitiveMeasure d)
def gaussianTensorScalar {κ : Type*} [Fintype κ] {d : ℕ} (lam : ℝ) (e : GaussianTensorMark κ d) : ℝ := ∏ i, gaussianPrimitiveScalar d lam (e i)
def gaussianTensorLeftPolynomial {κ : Type*} [Fintype κ] {d : ℕ} (e : GaussianTensorMark κ d) : MvPolynomial (Fin d) ℝ :=
  gaussianPolynomialProduct (fun i => (e i).2.1.1) (fun i => (e i).2.2.1.1)
def gaussianTensorRightPolynomial {κ : Type*} [Fintype κ] {d : ℕ} (e : GaussianTensorMark κ d) : MvPolynomial (Fin d) ℝ :=
  gaussianPolynomialProduct (fun i => (e i).2.1.2) (fun i => (e i).2.2.1.2)
def gaussianTensorFrameAmplitude {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) (e : GaussianTensorMark κ d) (β β' : HighFrameIndex d D) : ℝ :=
  gaussianTensorScalar lam e * highFrameCoefficients (gaussianTensorLeftPolynomial e) β * highFrameCoefficients (gaussianTensorRightPolynomial e) β'
def gaussianTensorAmplitude {κ : Type*} [Fintype κ] {d : ℕ} (lam : ℝ) (e : GaussianTensorMark κ d) (β β' : Fin d →₀ ℕ) : ℝ :=
  gaussianTensorScalar lam e * (gaussianTensorLeftPolynomial e).coeff β * (gaussianTensorRightPolynomial e).coeff β'
def gaussianTensorObservable {κ : Type*} [Fintype κ] {d : ℕ} (lam : ℝ) (t : κ → ℝ) (x y : κ → Covariate d) (e : GaussianTensorMark κ d) : ℝ :=
  ∏ i, gaussianPrimitiveLeft lam (t i) (e i) (x i) * gaussianPrimitiveRight lam (t i) (e i) (y i)
def realMatrixSymmetrize {I : Type*} (A : I → I → ℝ) (i j : I) : ℝ := (A i j + A j i) / 2
def gaussianTensorSymmetricAmplitude {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) (e : GaussianTensorMark κ d) :
    HighFrameIndex d D → HighFrameIndex d D → ℝ := realMatrixSymmetrize (gaussianTensorFrameAmplitude lam e)

theorem gaussianTensorMeasure_finite (κ : Type*) [Fintype κ] (d : ℕ) : IsFiniteMeasure (gaussianTensorMeasure κ d) := by
  unfold gaussianTensorMeasure; infer_instance

private theorem gaussianPrimitiveScalar_measurable (d : ℕ) (lam : ℝ) : Measurable (gaussianPrimitiveScalar d lam) :=
  measurable_from_prod_countable_left fun h => by
    change Measurable (fun Z : Covariate d => lam / 2 * gaussianHermite h.1.1 h.1.2 Z)
    exact (measurable_const.sub ((measurable_pi_apply h.1.1).mul (measurable_pi_apply h.1.2))).const_mul _

private theorem gaussianPrimitiveScalar_integrable (d : ℕ) (lam : ℝ) : Integrable (gaussianPrimitiveScalar d lam) (gaussianPrimitiveMeasure d) :=
  joint_finite_integrable _ _
    (fun h => (gaussianPrimitiveScalar_measurable d lam).comp (measurable_id.prodMk measurable_const))
    (fun h => by
      change Integrable (fun Z : Covariate d => lam / 2 * gaussianHermite h.1.1 h.1.2 Z) (standardGaussianPi d)
      exact ((integrable_const _).sub (gaussianCross_int h.1.1 h.1.2)).const_mul _)

private theorem gaussianTensorFrameAmplitude_measurable {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) (β β' : HighFrameIndex d D) :
    Measurable (fun e : GaussianTensorMark κ d => gaussianTensorFrameAmplitude lam e β β') := by
  have hg : Measurable (fun e : GaussianTensorMark κ d => fun i => (e i).2) :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hl : Measurable (fun e : GaussianTensorMark κ d => highFrameCoefficients (gaussianTensorLeftPolynomial e) β) :=
    (measurable_of_countable (fun h : κ → GaussianPrimitiveIndex d =>
      (gaussianPolynomialProduct (fun i => (h i).1.1) (fun i => (h i).2.1.1)).coeff (polynomialBoxExponent β.val))).comp hg
  have hr : Measurable (fun e : GaussianTensorMark κ d => highFrameCoefficients (gaussianTensorRightPolynomial e) β') :=
    (measurable_of_countable (fun h : κ → GaussianPrimitiveIndex d =>
      (gaussianPolynomialProduct (fun i => (h i).1.2) (fun i => (h i).2.1.2)).coeff (polynomialBoxExponent β'.val))).comp hg
  exact ((Finset.measurable_fun_prod _ fun i _ => (gaussianPrimitiveScalar_measurable d lam).comp (measurable_pi_apply i)).mul hl).mul hr

theorem gaussianTensorSymmetricAmplitude_measurable {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) (β β' : HighFrameIndex d D) :
    Measurable (fun e : GaussianTensorMark κ d => gaussianTensorSymmetricAmplitude lam e β β') :=
  ((gaussianTensorFrameAmplitude_measurable lam β β').add (gaussianTensorFrameAmplitude_measurable lam β' β)).div_const 2

private theorem gaussianTensorSymmetric_cost_le {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) (e : GaussianTensorMark κ d) :
    separatedMatrixCost (gaussianTensorSymmetricAmplitude (D := D) lam) e ≤
      |gaussianTensorScalar lam e| * (8 : ℝ) ^ (2 * Fintype.card κ) := by
  have hsym : separatedMatrixCost (gaussianTensorSymmetricAmplitude (D := D) lam) e ≤
      separatedMatrixCost (gaussianTensorFrameAmplitude (D := D) lam) e := by
    calc _ ≤ ∑ i : HighFrameIndex d D, ∑ j : HighFrameIndex d D,
            (|gaussianTensorFrameAmplitude lam e i j| + |gaussianTensorFrameAmplitude lam e j i|) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            unfold gaussianTensorSymmetricAmplitude realMatrixSymmetrize
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ = _ := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i j : HighFrameIndex d D => |gaussianTensorFrameAmplitude lam e j i|)]
          unfold separatedMatrixCost; ring
  refine hsym.trans ?_
  have he : separatedMatrixCost (gaussianTensorFrameAmplitude (D := D) lam) e =
      |gaussianTensorScalar lam e| * (∑ β : HighFrameIndex d D, |highFrameCoefficients (gaussianTensorLeftPolynomial e) β|) *
        (∑ β' : HighFrameIndex d D, |highFrameCoefficients (gaussianTensorRightPolynomial e) β'|) := by
    unfold separatedMatrixCost gaussianTensorFrameAmplitude
    simp only [abs_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [he, two_mul, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (gaussianPolynomialProduct_frame_cost _ _) (gaussianPolynomialProduct_frame_cost _ _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) (abs_nonneg _)

theorem gaussianTensorSymmetricAmplitude_cost_integrable {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) :
    Integrable (separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := κ) (d := d) (D := D) lam)) (gaussianTensorMeasure κ d) :=
  ((Integrable.fintype_prod (fun _ : κ => gaussianPrimitiveScalar_integrable d lam)).abs.mul_const ((8 : ℝ) ^ (2 * Fintype.card κ))).mono'
    (Finset.measurable_fun_sum _ fun β _ => Finset.measurable_fun_sum _ fun β' _ => (gaussianTensorSymmetricAmplitude_measurable lam β β').abs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact gaussianTensorSymmetric_cost_le lam e)

theorem gaussianTensorSymmetricAmplitude_integrated_cost {κ : Type*} [Fintype κ] {d D : ℕ} (lam : ℝ) :
    (∫ e, separatedMatrixCost (gaussianTensorSymmetricAmplitude (κ := κ) (d := d) (D := D) lam) e ∂gaussianTensorMeasure κ d) ≤
      (512 * |lam| * (d : ℝ) ^ 2) ^ Fintype.card κ := by
  have h1 : (∫ e, |gaussianPrimitiveScalar d lam e| ∂gaussianPrimitiveMeasure d) ≤ 8 * |lam| * (d : ℝ) ^ 2 := by
    rw [gaussianPrimitiveMeasure, integral_prod_symm _ (gaussianPrimitiveScalar_integrable d lam).abs, integral_count]
    have hs (h : GaussianPrimitiveIndex d) : (∫ Z, |gaussianPrimitiveScalar d lam (Z, h)| ∂standardGaussianPi d) ≤ |lam| := by
      change (∫ Z, |lam / 2 * gaussianHermite h.1.1 h.1.2 Z| ∂standardGaussianPi d) ≤ |lam|
      simp only [abs_mul, integral_const_mul]
      have h2 := mul_le_mul_of_nonneg_left (stdGauss_hermite_abs_le_two h.1.1 h.1.2) (abs_nonneg (lam / 2))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2 ⊢; exact h2.trans_eq (by ring)
    have hm := Finset.sum_le_sum (s := Finset.univ) fun h _ => hs h
    convert hm using 1 <;> simp [GaussianPrimitiveIndex, Fintype.card_prod, pow_two] <;> ring
  have ht : (∫ e, |gaussianTensorScalar (κ := κ) (d := d) lam e| ∂gaussianTensorMeasure κ d) ≤ (8 * |lam| * (d : ℝ) ^ 2) ^ Fintype.card κ := by
    unfold gaussianTensorScalar gaussianTensorMeasure; simp only [Finset.abs_prod]
    rw [integral_fintype_prod_eq_prod (fun (_ : κ) e => |gaussianPrimitiveScalar d lam e|)]
    exact (Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => abs_nonneg _) fun _ _ => h1).trans_eq (by simp)
  have hm := integral_mono (gaussianTensorSymmetricAmplitude_cost_integrable (D := D) lam)
    ((Integrable.fintype_prod (𝕜 := ℝ) (f := fun (_ : κ) e => gaussianPrimitiveScalar d lam e) (fun _ : κ => gaussianPrimitiveScalar_integrable d lam)).abs.mul_const ((8 : ℝ) ^ (2 * Fintype.card κ)))
    (gaussianTensorSymmetric_cost_le (D := D) lam)
  rw [integral_mul_const] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by rw [pow_mul, ← mul_pow]; congr 1; ring))

def hyperplaneRadius {d : ℕ} (Z : Covariate d) : ℝ := ∑ r, |Z r|
def hyperplaneCube (d : ℕ) : Set (Covariate d) := {u | ∀ r, |u r| ≤ 1}
def hyperplaneSlab (d : ℕ) : Set (Covariate d × ℝ) := {h | |h.2| ≤ hyperplaneRadius h.1}
def gaussianHyperplaneIntensity (d : ℕ) : Measure (Covariate d × ℝ) := ((standardGaussianPi d).prod volume).restrict (hyperplaneSlab d)
def hyperplaneHalfspace {d : ℕ} (h : Covariate d × ℝ) (u : Covariate d) : Fin 2 := if gaussianPhase u h.1 ≤ h.2 then 0 else 1
def hyperplaneSeparationSet {d : ℕ} (u v : Covariate d) : Set (Covariate d × ℝ) := {h | hyperplaneHalfspace h u ≠ hyperplaneHalfspace h v}
def hyperplaneNormalizingConstant (d : ℕ) : ℝ := ∫ Z, 2 * hyperplaneRadius Z ∂standardGaussianPi d

theorem hyperplaneHalfspace_measurable {d : ℕ} : Measurable (Function.uncurry (hyperplaneHalfspace (d := d))) :=
  Measurable.ite (measurableSet_le (by unfold gaussianPhase; fun_prop) measurable_fst.snd) measurable_const measurable_const

theorem hyperplaneSeparationSet_measurable {d : ℕ} (u v : Covariate d) : MeasurableSet (hyperplaneSeparationSet u v) :=
  (measurableSet_eq_fun (hyperplaneHalfspace_measurable.comp (measurable_id.prodMk measurable_const))
    (hyperplaneHalfspace_measurable.comp (measurable_id.prodMk measurable_const))).compl

private theorem hyperplane_coord_int {d : ℕ} (r : Fin d) : Integrable (fun Z : Covariate d => Z r) (standardGaussianPi d) :=
  integrable_comp_eval (μ := fun _ : Fin d => standardGaussianLine) (i := r) (f := id)
    ((memLp_id_gaussianReal (μ := 0) (v := 1) (1 : ℝ≥0)).integrable (by norm_num))

theorem hyperplaneNormalizingConstant_eq (d : ℕ) :
    hyperplaneNormalizingConstant d = 2 * d * (∫ z : ℝ, |z| ∂standardGaussianLine) := by
  rw [hyperplaneNormalizingConstant, integral_const_mul]
  unfold hyperplaneRadius; rw [integral_finsetSum _ fun r _ => (hyperplane_coord_int r).abs]
  simp_rw [show ∀ r : Fin d, (∫ Z : Covariate d, |Z r| ∂standardGaussianPi d) = ∫ z : ℝ, |z| ∂standardGaussianLine from
    fun r => integral_comp_eval (μ := fun _ : Fin d => standardGaussianLine) (f := fun z : ℝ => |z|) (i := r) (by fun_prop)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem gaussianHyperplaneIntensity_univ_ofReal (d : ℕ) :
    gaussianHyperplaneIntensity d univ = ENNReal.ofReal (hyperplaneNormalizingConstant d) := by
  have hslab : MeasurableSet (hyperplaneSlab d) :=
    measurableSet_le measurable_snd.abs ((by unfold hyperplaneRadius; fun_prop : Continuous (hyperplaneRadius (d := d))).measurable.comp measurable_fst)
  rw [gaussianHyperplaneIntensity, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.prod_apply hslab]
  have hsl (Z : Covariate d) : (fun b : ℝ => (Z, b)) ⁻¹' hyperplaneSlab d = Icc (-hyperplaneRadius Z) (hyperplaneRadius Z) := by
    ext b; simp only [hyperplaneSlab, mem_preimage, mem_setOf_eq, mem_Icc, abs_le]
  simp_rw [hsl, Real.volume_Icc, show ∀ Z : Covariate d, hyperplaneRadius Z - -hyperplaneRadius Z = 2 * hyperplaneRadius Z from fun _ => by ring]
  exact (ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ fun r _ => (hyperplane_coord_int r).abs).const_mul 2)
    (Filter.Eventually.of_forall fun Z => mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _))).symm

instance gaussianHyperplaneIntensity_finite (d : ℕ) : IsFiniteMeasure (gaussianHyperplaneIntensity d) :=
  ⟨by rw [gaussianHyperplaneIntensity_univ_ofReal]; exact ENNReal.ofReal_lt_top⟩

theorem gaussianHyperplaneIntensity_separation_ofReal {d : ℕ} (u v : Covariate d)
    (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    gaussianHyperplaneIntensity d (hyperplaneSeparationSet u v) =
      ENNReal.ofReal (∫ Z, |gaussianPhase u Z - gaussianPhase v Z| ∂standardGaussianPi d) := by
  have hsl (Z : Covariate d) : (fun b : ℝ => (Z, b)) ⁻¹' hyperplaneSeparationSet u v =
      Ico (min (gaussianPhase u Z) (gaussianPhase v Z)) (max (gaussianPhase u Z) (gaussianPhase v Z)) := by
    ext b; unfold hyperplaneSeparationSet hyperplaneHalfspace; simp only [mem_preimage, mem_setOf_eq, mem_Ico]
    rcases le_total (gaussianPhase u Z) (gaussianPhase v Z) with h | h
    · rw [min_eq_left h, max_eq_right h]; split_ifs <;> norm_num <;> grind
    · rw [min_eq_right h, max_eq_left h]; split_ifs <;> norm_num <;> grind
  have hsub : hyperplaneSeparationSet u v ⊆ hyperplaneSlab d := fun h hh => by
    have hs := (Set.ext_iff.mp (hsl h.1) h.2).mp hh
    have hpb (w : Covariate d) (hw : w ∈ hyperplaneCube d) : |gaussianPhase w h.1| ≤ hyperplaneRadius h.1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (hw r) (abs_nonneg (h.1 r)))
    have hu' := abs_le.mp (hpb u hu); have hv' := abs_le.mp (hpb v hv)
    exact abs_le.mpr ⟨(le_min hu'.1 hv'.1).trans hs.1, hs.2.le.trans (max_le hu'.2 hv'.2)⟩
  rw [gaussianHyperplaneIntensity, Measure.restrict_apply (hyperplaneSeparationSet_measurable u v),
    inter_eq_left.mpr hsub, Measure.prod_apply (hyperplaneSeparationSet_measurable u v)]
  simp_rw [hsl, Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
  exact (ofReal_integral_eq_lintegral_ofReal
    (((integrable_finsetSum _ fun r _ => (hyperplane_coord_int r).const_mul (u r)).sub
      (integrable_finsetSum _ fun r _ => (hyperplane_coord_int r).const_mul (v r))).abs)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm

end NearlyMinimax
