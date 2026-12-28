module

public import OAI.NumberTheory.DirichletL.Eisenstein.Rows

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped FourierTransform

section

open scoped MatrixGroups

section

open CubicKubota

def compactSubgroup : Subgroup (SL(2,ℂ)) where
  carrier := {k | (k : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ}
  one_mem' := (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
  mul_mem' := by
    intro a b ha hb
    exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem ha hb
  inv_mem' := by
    intro k hk
    have hinv : (k⁻¹ : SL(2,ℂ)) * k = 1 := inv_mul_cancel k
    have hmat : ((k⁻¹ : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 := congrArg
          (fun a : SL(2,ℂ) => (a : Matrix (Fin 2) (Fin 2) ℂ)) hinv
    have he := Matrix.left_inv_eq_left_inv hmat (Matrix.mem_unitaryGroup_iff'.mp hk)
    change ((k⁻¹ : SL(2,ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [he]
    exact Unitary.star_mem hk

abbrev HyperbolicSpace := SL(2,ℂ) ⧸ compactSubgroup

def hyperbolicEisenstein (s : ℂ) : HyperbolicSpace → ℂ :=
  Quotient.lift (fun g => eisenstein g s) (by
    intro g h hgh
    have hk : g⁻¹*h ∈ compactSubgroup := QuotientGroup.leftRel_apply.mp hgh
    have hh : h = g*(g⁻¹*h) := by group
    rw [hh]
    exact (eisenstein_right_unitary g (g⁻¹*h) s hk).symm)

theorem hyperbolicEisenstein_automorphy (M) (s) (hs : 2 < s.re)
    (w) :
    hyperbolicEisenstein s (complexMatrix M • w) =
      complexCharacter M * hyperbolicEisenstein s w := by
  induction w using Quotient.inductionOn with | _ g =>
    exact (summable_summand (complexMatrix M * g) s hs).hasSum.unique ((((rightEquiv M).hasSum_iff.mpr (summable_summand g s hs).hasSum).mul_left (complexCharacter M)).congr_fun (summand_automorphy M g s))

def upperPoint (z : ℂ) (v : ℝ) (hv : 0 < v) : HyperbolicSpace :=
  upperSection z v hv

lemma hyperbolicEisenstein_upperPoint (s z) (v) (hv : 0 < v) :
    hyperbolicEisenstein s (upperPoint z v hv) = upperEisenstein z v hv s := rfl

section
variable (g : SL(2,ℂ))

def complexBottomRow  := g 1

lemma complexBottomRow_mul (h : SL(2,ℂ)) :
    complexBottomRow (g*h) = rowOperator h (complexBottomRow g) := by
  funext j
  simp only [complexBottomRow, rowOperator_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma complexBottomRow_ne_zero : complexBottomRow g ≠ 0 := by
  intro hz
  have hc : g 1 0 = 0 := congrFun hz 0
  have hd : g 1 1 = 0 := congrFun hz 1
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  grind

def liftedHeight  := (rowEnergy (complexBottomRow g))⁻¹

lemma liftedHeight_pos : 0 < liftedHeight g :=
  inv_pos.mpr (rowEnergy_pos _ (complexBottomRow_ne_zero g))

end

def hyperbolicHeight : HyperbolicSpace → ℝ :=
  Quotient.lift liftedHeight (by
    intro g h hgh
    have hk : g⁻¹*h ∈ compactSubgroup := QuotientGroup.leftRel_apply.mp hgh
    have hh : h = g*(g⁻¹*h) := by group
    rw [hh]
    exact (show liftedHeight (g*(g⁻¹*h)) = liftedHeight g by simp only [liftedHeight, complexBottomRow_mul, rowEnergy_unitary (g⁻¹*h) hk]).symm)

lemma hyperbolicHeight_pos (w) : 0 < hyperbolicHeight w := by
  induction w using Quotient.inductionOn with | _ g => exact liftedHeight_pos g

theorem hyperbolicHeight_action_upperPoint (g : SL(2,ℂ)) (z) (v) (hv : 0 < v) :
    hyperbolicHeight (g • upperPoint z v hv) =
      v / (‖g 1 0*z + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * v ^ 2) := by
  change liftedHeight (g * upperSection z v hv) = _
  rw [liftedHeight, complexBottomRow_mul, rowEnergy_upperSection, inv_div]
  rfl

def cosetHeight (x : CuspCosets) : HyperbolicSpace → ℝ :=
  Quotient.lift (fun g : SL(2,ℂ) => (rowEnergy (rowOperator g (embeddedRow x)))⁻¹) (by
    intro g h hgh
    have hk : g⁻¹*h ∈ compactSubgroup := QuotientGroup.leftRel_apply.mp hgh
    have hh : h = g*(g⁻¹*h) := by group
    rw [hh, ← rowOperator_mul, rowEnergy_unitary (g⁻¹*h) hk])

lemma cosetHeight_cosetOf (M) (w) :
    cosetHeight (cosetOf M) w = hyperbolicHeight (complexMatrix M • w) := by
  induction w using Quotient.inductionOn with | _ g =>
    change (rowEnergy (rowOperator g (embeddedRow (cosetOf M))))⁻¹ =
      liftedHeight (complexMatrix M * g)
    rw [liftedHeight, complexBottomRow_mul]
    rfl

theorem hyperbolicEisenstein_eq_height_series (s) (w) :
    hyperbolicEisenstein s w = ∑' x : CuspCosets,
      (cosetCharacter x)⁻¹ * cosetHeight x w ^ s := by
  induction w using Quotient.inductionOn with | _ g =>
    apply tsum_congr
    intro x
    change (cosetCharacter x)⁻¹ *
      rowEnergy (rowOperator g (embeddedRow x)) ^ (-s) =
      (cosetCharacter x)⁻¹ * (rowEnergy (rowOperator g (embeddedRow x)))⁻¹ ^ s
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (rowEnergy_nonneg _),
      Complex.cpow_neg]

end

open CubicKubota

variable (a : O)

def upperTranslation : levelThree := by
  let M : SL(2,O) := ⟨!![1, 3*a; 0, 1], by simp⟩
  refine ⟨M, ?_⟩
  change Matrix.SpecialLinearGroup.map (n := Fin 2)
    (Ideal.Quotient.mk (Ideal.span {(3 : O)})) M = 1
  have h3 : Ideal.Quotient.mk (Ideal.span {(3 : O)}) (3 : O) = 0 :=
    by simp
  apply Subtype.ext
  funext i j
  change Ideal.Quotient.mk (Ideal.span {(3 : O)}) ((!![(1 : O), 3*a; 0, 1]) i j) =
    (1 : Matrix (Fin 2) (Fin 2) (O ⧸ Ideal.span {(3 : O)})) i j
  fin_cases i <;> fin_cases j <;> simp [h3, map_mul]

lemma complexCharacter_upperTranslation : complexCharacter (upperTranslation a) = 1 := by
  change eisEmbedding (value (upperTranslation a)) = 1
  rw [value_zero_lower_left _ (by rfl), map_one]

lemma upperTranslation_section (z) (v) (hv : 0 < v) :
    complexMatrix (upperTranslation a) * upperSection z v hv =
      upperSection (z + 3*eisEmbedding a) v hv := by
  apply Subtype.ext
  funext i j
  change ((!![1, 3*a; 0, 1]).map eisEmbedding *
    !![(Real.sqrt v : ℂ), z/ Real.sqrt v ; 0, (Real.sqrt v)⁻¹]) i j =
    (!![(Real.sqrt v : ℂ), (z+3*eisEmbedding a)/ Real.sqrt v ;
      0, (Real.sqrt v)⁻¹]) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, map_mul] ;
    norm_num only [map_ofNat] ; ring

end

section
variable (f : ℝ → ℂ)

lemma integral_radial_sq :
    ∫ z : ℂ, f (‖z‖ ^ 2) = Real.pi * ∫ t : ℝ in Set.Ioi 0, f t := by
  have hpolar := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r : ℝ => f (r^2))
  have hsub := integral_comp_rpow_Ioi (E := ℂ) f (p := 2) (by norm_num)
  norm_num [Real.rpow_two, Real.rpow_one] at hsub
  simp only [Complex.finrank_real_complex, show (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi by simp [Measure.real, Complex.volume_ball], Nat.reduceSub, pow_one,
    nsmul_eq_mul, Complex.real_smul, ] at hpolar hsub
  rw [hpolar, ← hsub, show (fun x : ℝ => (2:ℂ)*x*f (x^2)) =
      fun x : ℝ => (2:ℂ)*(x*f (x^2)) by ring, integral_const_mul]
  ring

lemma integrable_radial_sq_iff :
    Integrable (fun z : ℂ => f (‖z‖ ^ 2)) ↔ IntegrableOn f (Set.Ioi 0) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun r : ℝ => f (r^2))]
  have h := integrableOn_Ioi_comp_rpow_iff' (E := ℂ) f (p := 2) (by norm_num)
  simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two] using h

end

lemma add_one_image_Ioi : (fun x : ℝ => x+1) '' Set.Ioi 0 = Set.Ioi 1 := by
  simp

section
variable (f : ℝ → ℂ)

lemma integrable_add_one_Ioi_iff :
    IntegrableOn (fun x => f (x+1)) (Set.Ioi 0) ↔ IntegrableOn f (Set.Ioi 1) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi
    (fun x hx => (hasDerivAt_id x |>.add_const 1).hasDerivWithinAt)
    (fun x hx y hy hxy => by grind : InjOn (fun x : ℝ => x+1) (Set.Ioi 0)) f
  simp only [id_eq] at h
  rw [add_one_image_Ioi] at h
  simpa  using h.symm

lemma integral_add_one_Ioi :
    ∫ x : ℝ in Set.Ioi 0, f (x+1) = ∫ x : ℝ in Set.Ioi 1, f x := by
  have h := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi
    (fun x hx => (hasDerivAt_id x |>.add_const 1).hasDerivWithinAt)
    (fun x hx y hy hxy => by grind : InjOn (fun x : ℝ => x+1) (Set.Ioi 0)) f
  simp only [id_eq] at h
  rw [add_one_image_Ioi] at h
  simpa  using h.symm

end

def hyperbolicKernel (s z : ℂ)  := ((1+‖z‖^2 : ℝ) : ℂ) ^ (-s)

lemma hyperbolicKernel_integrable (s) (hs : 1 < s.re) :
    Integrable (hyperbolicKernel s) := by
  unfold hyperbolicKernel
  rw [integrable_radial_sq_iff (fun t => (1+t : ℝ)^(-s))]
  have h := (integrable_add_one_Ioi_iff (fun x => x^(-s))).mpr
    (integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) (by norm_num))
  grind

lemma breveE_norm (z) : ‖ShortDraftTrace.breveE z‖ = 1 := by
  change ‖Complex.exp (2 * Real.pi * Complex.I * (z + starRingEnd ℂ z))‖ = 1
  rw [Complex.norm_exp]
  simp

def sourceFourierKernel (s freq)  :=
  ∫ z : ℂ, hyperbolicKernel s z * ShortDraftTrace.breveE (-freq*z)

lemma sourceFourierKernel_zero (s) (hs : 1 < s.re) :
    sourceFourierKernel s 0 = Real.pi /(s-1) := by
  simpa only [sourceFourierKernel, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
    using by
        unfold hyperbolicKernel
        rw [integral_radial_sq (fun t => (1+t : ℝ)^(-s))]
        simp_rw [add_comm (1:ℝ)]
        rw [integral_add_one_Ioi (fun t => t^(-s)), integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) (by norm_num)]
        simp only [Complex.ofReal_one, Complex.one_cpow]
        grind

lemma sourceFrequency_inner (z freq) : inner ℝ z (2*starRingEnd ℂ freq) = 2*(freq*z).re := by
  rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply]
  change (2 * starRingEnd ℂ freq * starRingEnd ℂ z).re = _
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma traceIntegral_eq_fourier (f : ℂ → ℂ) (freq) :
    ∫ z : ℂ, f z * ShortDraftTrace.breveE (-freq*z) = 𝓕 f (2*starRingEnd ℂ freq) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    dsimp only
    rw [sourceFrequency_inner]
    change f z *
      Complex.exp (2*Real.pi*Complex.I*(-freq*z +starRingEnd ℂ (-freq*z))) = _
    rw [mul_comm (f z)]
    congr 1
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring)

section
variable (s freq : ℂ)

section
variable (t : ℝ)

def gaussianMixture (z)  :=
  t ^(s-1) * Complex.exp (-t) *
    Complex.exp (- t *‖z‖^2) * ShortDraftTrace.breveE (-freq*z)

lemma norm_gaussianMixture (ht : 0 < t) (z) :
    ‖gaussianMixture s freq t z‖ =
      t ^ (s.re-1) * Real.exp (-t) * Real.exp (-t*‖z‖^2) := by
  simp only [gaussianMixture, norm_mul, breveE_norm, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, ← Complex.ofReal_pow, Complex.neg_im, neg_zero, zero_mul, sub_zero]

lemma gaussianMixture_laplace_form (z) :
    gaussianMixture s freq t z =
      t ^(s-1) * Complex.exp (- (1+‖z‖^2 : ℝ) *t) *
        ShortDraftTrace.breveE (-freq*z) := by
  have he : Complex.exp (-t)*Complex.exp (-t*‖z‖^2) =
      Complex.exp (-(1+‖z‖^2 : ℝ)*t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (t : ℂ)^(s-1) * (Complex.exp (-(t : ℂ))*Complex.exp (-(t : ℂ)*‖z‖^2)) *
        ShortDraftTrace.breveE (-freq*z) := by unfold gaussianMixture; ring
    _ = _ := by grind

end

lemma integral_gaussianMixture_t (hs : 0 < s.re) (z) :
    ∫ t : ℝ in Set.Ioi 0, gaussianMixture s freq t z =
      hyperbolicKernel s z * Complex.Gamma s *ShortDraftTrace.breveE (-freq*z) := by
  simp_rw [gaussianMixture_laplace_form]
  rw [integral_mul_const, ← show hyperbolicKernel s z * Complex.Gamma s = ∫ t : ℝ in Set.Ioi 0, (t : ℂ)^(s-1) * Complex.exp (-((1+‖z‖^2 : ℝ) : ℂ) * t) by
      simp only [neg_mul]
      rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs
            (by positivity : 0 < 1+‖z‖^2)]
      congr 1
      rw [hyperbolicKernel, one_div, Complex.inv_cpow_ofReal_nonneg (by positivity),
        Complex.cpow_neg]]

lemma integral_gaussianMixture_z (t) (ht : 0 < t) :
    ∫ z : ℂ, gaussianMixture s freq t z =
      Real.pi * (t ^(s-2) *
        Complex.exp (- t - (4*Real.pi^2*‖freq‖^2 : ℝ)/t)) := by
  have hfac : gaussianMixture s freq t =
      fun z => (t : ℂ)^(s-1)*Complex.exp (-t) *
        (Complex.exp (-(t : ℂ)*‖z‖^2)*ShortDraftTrace.breveE (-freq*z)) := by
    funext z
    unfold gaussianMixture
    ring
  rw [hfac, integral_const_mul, traceIntegral_eq_fourier, show 𝓕 (fun z : ℂ => Complex.exp (-(t : ℂ)*‖z‖^2)) (2*starRingEnd ℂ freq) = (Real.pi : ℂ)/t * Complex.exp (-(4*Real.pi^2*‖freq‖^2 : ℝ)/t) by
      rw [fourier_gaussian_innerProductSpace (by simpa using ht)]
      norm_num only [Complex.finrank_real_complex, Nat.cast_ofNat, div_self (by norm_num : (2:ℂ)≠0),
        Complex.cpow_one, norm_mul, Complex.norm_conj, Complex.norm_ofNat]
      congr 2
      push_cast
      ring]
  calc
    _ = Real.pi*((t : ℂ)^(s-1)/t *
        (Complex.exp (-(t : ℂ))*Complex.exp (-(4*Real.pi^2*‖freq‖^2 : ℝ)/t))) := by ring
    _ = _ := by rw [show (t : ℂ)^(s-1)/t = t^(s-2) by
        calc
          _ = (t : ℂ)^(s-1)/(t : ℂ)^1 := by simp
          _ = _ := (Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht.ne')).symm
          _ = _ := by ring, ← Complex.exp_add]; ring

end

section
variable (ν : ℂ) (x : ℝ)

def schlafliIntegral  :=
  ∫ t : ℝ in Set.Ioi 0, t ^(ν-1)*
    Complex.exp (- t - x ^2/(4*t))

lemma schlafliIntegral_integrable (hν : 0 < ν.re) :
    IntegrableOn (fun t : ℝ => t ^(ν-1)*
      Complex.exp (- t - x ^2/(4*t))) (Set.Ioi 0) := by
  apply (Real.GammaIntegral_convergent hν).mono'
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hre : (-t-(x : ℂ)^2/(4*t)).re = -t-x^2/(4*t) := by
      rw [show -t-x^2/(4*t) = ((-t-x^2/(4*t) : ℝ) : ℂ) by push_cast; rfl]
      rfl
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, hre]
    simp only [Complex.sub_re, Complex.one_re]
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -t-x^2/(4*t) ≤ -t by linarith [div_nonneg (sq_nonneg x) (show 0 ≤ 4*t by positivity)])) (Real.rpow_nonneg ht.le (ν.re-1))]

def schlafliBesselK  :=
  1/2 *(x/2)^(-ν)*schlafliIntegral ν x

end

section
variable (s freq : ℂ) (hs : 1 < s.re)
include hs

lemma sourceFourierKernel_gamma_schlafli :
    sourceFourierKernel s freq * Complex.Gamma s =
      Real.pi *schlafliIntegral (s-1) (4*Real.pi*‖freq‖) := by
  rw [show sourceFourierKernel s freq * Complex.Gamma s = (Real.pi : ℂ) * ∫ t : ℝ in Set.Ioi 0, (t : ℂ)^(s-2) * Complex.exp (-(t : ℂ) - (4*Real.pi^2*‖freq‖^2 : ℝ)/t) by
      calc
        _ = ∫ z : ℂ, hyperbolicKernel s z * Complex.Gamma s *
            ShortDraftTrace.breveE (-freq*z) := by
          rw [sourceFourierKernel, ← integral_mul_const]
          grind
        _ = ∫ z : ℂ, ∫ t : ℝ in Set.Ioi 0, gaussianMixture s freq t z := by
          grind [integral_gaussianMixture_t]
        _ = _ :=
          (integral_integral_swap (show Integrable (fun p : ℝ × ℂ => gaussianMixture s freq p.1 p.2) ((volume.restrict (Set.Ioi 0)).prod volume) by
              apply (integrable_prod_iff (by
                  unfold gaussianMixture
                  change AEStronglyMeasurable (fun p : ℝ × ℂ =>
                    (p.1 : ℂ)^(s-1)*Complex.exp (-p.1)*Complex.exp (-(p.1 : ℂ)*‖p.2‖^2)*
                    Complex.exp (2*Real.pi*Complex.I*(-freq*p.2 +starRingEnd ℂ (-freq*p.2)))) _
                  fun_prop)).mpr
              constructor
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                have hg : Integrable (fun z : ℂ => Complex.exp (-(t : ℂ)*‖z‖^2)) := by
                  simpa  using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
                    (by simpa using ht) 0 0
                apply ((hg.const_mul ((t : ℂ)^(s-1)*Complex.exp (-t))).norm).mono'
                · unfold gaussianMixture
                  change AEStronglyMeasurable (fun z => t^(s-1)*Complex.exp (-t)*
                    Complex.exp (-t*‖z‖^2) *
                    Complex.exp (2*Real.pi*Complex.I*(-freq*z +starRingEnd ℂ (-freq*z))))
                  fun_prop
                · exact Eventually.of_forall fun z => by
                    simp only [gaussianMixture, norm_mul, breveE_norm, mul_one, le_refl]
              · apply ((Real.GammaIntegral_convergent (by linarith : 0 < s.re-1)).const_mul Real.pi).congr
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                rw [show ∫ z : ℂ, ‖gaussianMixture s freq t z‖ = Real.pi * (Real.exp (-t)*t^(s.re-2)) by
                    simp_rw [norm_gaussianMixture s freq t ht]
                    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
                    norm_num only [Complex.finrank_real_complex, Nat.cast_ofNat, div_self (by norm_num : (2:ℝ)≠0),
                      Real.rpow_one]
                    have hp : t^(s.re-1)/t = t^(s.re-2) := by
                      calc
                        _ = t^(s.re-1)/t^1 := by simp
                        _ = _ := (Real.rpow_sub ht _ _).symm
                        _ = _ := by ring
                    grind]
                congr 2
                ring_nf)).symm
        _ = _ := by
          rw [← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Ioi
          exact integral_gaussianMixture_z s freq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [show s-2= s-1 -1 by ring]
  apply congrArg (fun w => t^(s-1 -1)*Complex.exp w)
  push_cast
  ring

theorem sourceFourierKernel_bessel (hf : freq ≠ 0) :
    sourceFourierKernel s freq =
      2*Real.pi /Complex.Gamma s *
        (2*Real.pi*‖freq‖)^(s-1) *
        schlafliBesselK (s-1) (4*Real.pi*‖freq‖) := by
  have hp : (2*Real.pi*‖freq‖ : ℂ)^(s-1) * (2*Real.pi*‖freq‖)^(-(s-1)) = 1 := by
    rw [← Complex.cpow_add _ _ (by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf))), add_neg_cancel, Complex.cpow_zero]
  rw [show 2*Real.pi /Complex.Gamma s * (2*Real.pi*‖freq‖ : ℂ)^(s-1) * schlafliBesselK (s-1) (4*Real.pi*‖freq‖) = 2*Real.pi *(2*Real.pi*‖freq‖ : ℂ)^(s-1)* schlafliBesselK (s-1) (4*Real.pi*‖freq‖) /Complex.Gamma s by ring]
  apply (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos (by linarith))).mpr
  rw [sourceFourierKernel_gamma_schlafli s freq hs]
  unfold schlafliBesselK
  push_cast
  grind

end

theorem sourceFourierKernel_four_thirds (freq) (hf : freq ≠ 0) :
    sourceFourierKernel (4/3) freq =
      2*Real.pi /Complex.Gamma (4/3) *
        (2*Real.pi*‖freq‖)^(1/3 : ℂ) *
        schlafliBesselK (1/3) (4*Real.pi*‖freq‖) := by
  convert sourceFourierKernel_bessel (4/3) freq (by norm_num) hf using 1 ; norm_num
