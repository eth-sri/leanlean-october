module

public import OAI.NumberTheory.DirichletL.Eisenstein.BesselMellinTransform

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Asymptotics MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal RingOfIntegers Set

open scoped Topology

namespace VerticalContourShift

section
variable (ε σ t : ℝ)

lemma gaussian_regulator_norm :
    ‖Complex.exp (ε *(σ +t*Complex.I)^2)‖=Real.exp (ε*(σ^2-t^2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

lemma gaussian_regulator_norm_le (hε0 : 0≤ε) (hε1 : ε≤1) :
    ‖Complex.exp (ε *(σ +t*Complex.I)^2)‖≤Real.exp (σ^2) := by
  rw [gaussian_regulator_norm]
  apply Real.exp_le_exp.mpr
  nlinarith

end

section
variable (n : ℕ)

def gaussianRegulatorSequence  := 1/((n:ℝ)+1)

lemma gaussianRegulatorSequence_pos : 0<gaussianRegulatorSequence n := by
  unfold gaussianRegulatorSequence
  positivity

lemma gaussianRegulatorSequence_le_one : gaussianRegulatorSequence n≤1 := by
  unfold gaussianRegulatorSequence
  apply (div_le_one (by positivity)).mpr
  simp

end

lemma gaussianRegulatorSequence_tendsto : Tendsto gaussianRegulatorSequence atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem gaussian_regulator_integral_tendsto (g) (hg : Integrable g) (σ : ℝ) :
    Tendsto (fun n =>∫t : ℝ,
      Complex.exp (gaussianRegulatorSequence n *(σ +t*Complex.I)^2)*g t)
      atTop (𝓝 (∫t : ℝ,g t)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun t=>Real.exp (σ^2)*‖g t‖)
  · fun_prop
  · exact hg.norm.const_mul _
  · intro n
    exact Filter.Eventually.of_forall (fun t=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (gaussian_regulator_norm_le _ σ t (gaussianRegulatorSequence_pos n).le
          (gaussianRegulatorSequence_le_one n)) (norm_nonneg _))
  · filter_upwards with t
    simpa  using ((Complex.continuous_exp.tendsto 0).comp
          (by simpa  using (show Tendsto (fun n : ℕ=>(gaussianRegulatorSequence n:ℂ)) atTop (𝓝 0) by
              simpa only [Function.comp_def,Complex.ofReal_zero] using
             Complex.continuous_ofReal.continuousAt.tendsto.comp gaussianRegulatorSequence_tendsto).mul_const ((σ+t*Complex.I)^2))).mul_const (g t)

lemma rpow_between_endpoints (y a b σ : ℝ) (hy : 0<y) (ha : a≤σ) (hb : σ≤b) :
    y^σ≤y^a+y^b := by
  by_cases h1 : 1≤y
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hb).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hy.le a))
  · exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge h1) ha).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hy.le b))

theorem mellin_uniform_strip_bound (f : ℝ→ℂ) (a b : ℝ)
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) :
    ∃C : ℝ,0≤C ∧ ∀s : ℂ,a≤s.re→s.re≤b→‖mellin f s‖≤C := by
  let B : ℝ→ℝ := fun y=>‖(y:ℂ)^((a:ℂ)-1)*f y‖+‖(y:ℂ)^((b:ℂ)-1)*f y‖
  refine ⟨∫y in Set.Ioi 0,B y,integral_nonneg (fun y=>add_nonneg (norm_nonneg _) (norm_nonneg _)),?_⟩
  intro s hsa hsb
  unfold mellin
  apply norm_integral_le_of_norm_le (ha.norm.add hb.norm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change ‖(y:ℂ)^(s-1)*f y‖≤B y
  dsimp only [B]
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.sub_re,
    Complex.ofReal_re,Complex.one_re]
  simpa only [add_mul] using mul_le_mul_of_nonneg_right (rpow_between_endpoints y (a-1) (b-1) (s.re-1) hy (by linarith) (by linarith)) (norm_nonneg (f y))

end VerticalContourShift

namespace GaussianMoment

lemma gaussian_le_inverse_quadratic (c t) (hc:0<c) :
    Real.exp (-c*t^2)≤(1+2/c)/(1+t^2) := by
  have h0:Real.exp (-c*t^2)≤1:=by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have h1:t^2*Real.exp (-c*t^2)≤2/c:=by
    have hm:=gaussian_moment_term_bound (t^2) c (sq_nonneg t) hc
    have he:Real.exp (-(c*t^2/2))≤1:=by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    exact hm.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left he (div_nonneg (by norm_num) hc.le))
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

end GaussianMoment

namespace VerticalContourShift

theorem integral_eq_of_exponential_strip_growth
    (f : ℂ→ℂ) (a b A B : ℝ) (hab : a≤b) (hA : 0≤A) (hB : 0≤B)
    (hdiff : ∀z : ℂ,a≤z.re→z.re≤b→DifferentiableAt ℂ f z)
    (ha : Integrable (fun t : ℝ=>f (a +t*Complex.I)))
    (hb : Integrable (fun t : ℝ=>f (b +t*Complex.I)))
    (hbound : ∀σ∈Set.Icc a b,∀t : ℝ,‖f (σ +t*Complex.I)‖≤B*Real.exp (A*|t|)) :
    ∫t : ℝ,f (a +t*Complex.I) =∫t : ℝ,f (b +t*Complex.I) := by
  let F : ℕ→ℂ→ℂ := fun n z=>Complex.exp ((gaussianRegulatorSequence n:ℂ)*z^2)*f z
  have hint (n : ℕ) (σ : ℝ) (hσ : Integrable (fun t : ℝ=>f (σ+t*Complex.I))) :
      Integrable (fun t : ℝ=>F n (σ+t*Complex.I)) := by
    apply hσ.bdd_mul (c:=Real.exp (σ^2))
    · fun_prop
    · exact Filter.Eventually.of_forall (fun t=>gaussian_regulator_norm_le _ σ t
        (gaussianRegulatorSequence_pos n).le (gaussianRegulatorSequence_le_one n))
  have heq (n : ℕ) :
      ∫t : ℝ,F n (a+t*Complex.I) =∫t : ℝ,F n (b+t*Complex.I) := by
    obtain ⟨K,hK,hdec⟩ := show ∃K:ℝ,0≤K ∧ ∀σ:ℝ,σ∈Set.Icc a b→∀t:ℝ, ‖Complex.exp ((OAI.VerticalContourShift.gaussianRegulatorSequence n :ℂ)*((σ:ℂ)+(t:ℂ)*Complex.I)^2)* f ((σ:ℂ)+(t:ℂ)*Complex.I)‖≤K/(1+t^2) by
        have hε := (gaussianRegulatorSequence_pos n)
        refine ⟨B*Real.exp (OAI.VerticalContourShift.gaussianRegulatorSequence n * max |a| |b| ^2+A^2/(2* OAI.VerticalContourShift.gaussianRegulatorSequence n))*(1+4/ OAI.VerticalContourShift.gaussianRegulatorSequence n),by positivity,?_⟩
        intro σ hσ t
        let R:ℝ:=max |a| |b|
        have hs:σ^2≤R^2:=by
          calc
            _=_:=(sq_abs σ).symm
            _≤_:=pow_le_pow_left₀ (abs_nonneg σ) (abs_le_max_abs_abs hσ.1 hσ.2) 2
        have hg:=OAI.GaussianMoment.gaussian_le_inverse_quadratic (OAI.VerticalContourShift.gaussianRegulatorSequence n /2) t (by positivity)
        rw [norm_mul,Complex.norm_exp,show (OAI.VerticalContourShift.gaussianRegulatorSequence n *(σ+t*Complex.I)^2).re= OAI.VerticalContourShift.gaussianRegulatorSequence n *(σ^2-t^2) by simp [pow_two,Complex.mul_re,Complex.mul_im]]
        calc
          _≤_:=
            mul_le_mul_of_nonneg_left (hbound σ hσ t) (Real.exp_pos _).le
          _=_:=by rw [Real.exp_add];ring
          _≤_:=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show OAI.VerticalContourShift.gaussianRegulatorSequence n *(σ^2-t^2)+A*|t|≤ OAI.VerticalContourShift.gaussianRegulatorSequence n *R^2+A^2/(2* OAI.VerticalContourShift.gaussianRegulatorSequence n) - OAI.VerticalContourShift.gaussianRegulatorSequence n /2 *t^2 by
                nlinarith [show A*|t|≤ OAI.VerticalContourShift.gaussianRegulatorSequence n *t^2/2+A^2/(2* OAI.VerticalContourShift.gaussianRegulatorSequence n) by
                    have hs:0≤ OAI.VerticalContourShift.gaussianRegulatorSequence n ^2*t^2-2* OAI.VerticalContourShift.gaussianRegulatorSequence n *A*|t|+A^2:=by
                      calc
                        0≤(OAI.VerticalContourShift.gaussianRegulatorSequence n *|t|-A)^2:=sq_nonneg _
                        _= OAI.VerticalContourShift.gaussianRegulatorSequence n ^2*t^2-2* OAI.VerticalContourShift.gaussianRegulatorSequence n *A*|t|+A^2:=by grind
                    apply le_of_mul_le_mul_left (a := 2* OAI.VerticalContourShift.gaussianRegulatorSequence n) ?_
                      (mul_pos (by norm_num) hε)
                    calc
                      _≤ OAI.VerticalContourShift.gaussianRegulatorSequence n ^2*t^2+A^2:=by linarith
                      _=2* OAI.VerticalContourShift.gaussianRegulatorSequence n *(OAI.VerticalContourShift.gaussianRegulatorSequence n *t^2/2+A^2/(2* OAI.VerticalContourShift.gaussianRegulatorSequence n)):=by field_simp])) hB
          _= B*Real.exp (OAI.VerticalContourShift.gaussianRegulatorSequence n *R^2+A^2/(2* OAI.VerticalContourShift.gaussianRegulatorSequence n)) *Real.exp (-(OAI.VerticalContourShift.gaussianRegulatorSequence n /2)*t^2):=by
            rw [Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,neg_mul]
            ring
          _≤_:=
            mul_le_mul_of_nonneg_left (show Real.exp (-(OAI.VerticalContourShift.gaussianRegulatorSequence n /2)*t^2)≤(1+4/ OAI.VerticalContourShift.gaussianRegulatorSequence n)/(1+t^2) by linarith) (mul_nonneg hB (Real.exp_pos _).le)
          _=_:=by ring
    apply integral_eq_of_strip_decay (F n) a b K hab
    · fun_prop
    · exact hint n a ha
    · exact hint n b hb
    · exact hdec
  have hleft := gaussian_regulator_integral_tendsto _ ha a
  have hright := gaussian_regulator_integral_tendsto _ hb b
  change Tendsto (fun n=>∫t : ℝ,F n _) atTop
    (𝓝 (∫t : ℝ,f _)) at hleft
  change Tendsto (fun n=>∫t : ℝ,F n _) atTop
    (𝓝 (∫t : ℝ,f _)) at hright
  simp only [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end VerticalContourShift

namespace CubicGammaExponential

section
variable (z : ℂ)

lemma norm_Gamma_le_real (hz : 0<z.re) :
    ‖Complex.Gamma z‖≤Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_sin_le_exp_abs_im :
    ‖Complex.sin z‖≤Real.exp |z.im| := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    _ ≤ _ := norm_sub_le _ _
    _ = Real.exp z.im+Real.exp (-z.im) := by simp [Complex.norm_exp]
    _ ≤ _ :=
      add_le_add (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_le_exp.mpr (neg_le_abs _))
    _ = _ := by ring

lemma Gamma_ne_zero_of_im_ne_zero (hz : z.im≠0) : Complex.Gamma z≠0 := by
  apply Complex.Gamma_ne_zero
  intro n he
  apply hz
  simpa using congrArg Complex.im he

end

variable (a b : ℝ)

lemma real_Gamma_compact_bound (ha : 0<a) :
    ∃C,0<C ∧ ∀x∈Set.Icc a b,Real.Gamma x≤C := by
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun x hx=>ha.trans_le hx.1))
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (by grind)

theorem inverse_Gamma_strip_exp_bound_complex :
    ∃C,0<C ∧ ∀z,z.re∈Set.Icc a b →
      ‖(Complex.Gamma z)⁻¹‖≤C*Real.exp (Real.pi*|z.im|) := by
  obtain ⟨C,hC,hb⟩:=show ∃C : ℝ,0<C ∧ ∀σ∈Set.Icc a b,∀t : ℝ, ‖(Complex.Gamma ((σ:ℂ)+t*Complex.I))⁻¹‖≤C*Real.exp (Real.pi*|t|) by
      obtain ⟨n,hn⟩:=exists_nat_gt b
      obtain ⟨Cg,hCg,hg⟩:=real_Gamma_compact_bound ((n:ℝ)+1-b) ((n:ℝ)+1-a) (by linarith)
      obtain ⟨Cc,hCc,hc⟩:=show ∃C : ℝ,0<C ∧ ∀σ∈Set.Icc a b,∀t∈Set.Icc (-1:ℝ) 1, ‖(Complex.Gamma ((σ:ℂ)+t*Complex.I))⁻¹‖≤C by
          have hc : Continuous (fun p : ℝ×ℝ=>
              ‖(Complex.Gamma ((p.1:ℂ)+p.2*Complex.I))⁻¹‖) :=
            (Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)).norm
          obtain ⟨C,hC⟩:=(isCompact_Icc.prod
            isCompact_Icc).bddAbove_image hc.continuousOn
          refine ⟨|C|+1,by positivity,?_⟩
          intro σ hσ t ht
          exact (hC ⟨(σ,t),⟨hσ,ht⟩,rfl⟩).trans (by grind)
      refine ⟨Cc+Cg/Real.pi,by positivity,?_⟩
      intro σ hσ t
      have hexp : 1≤Real.exp (Real.pi*|t|) := Real.one_le_exp (by positivity)
      by_cases ht:|t|≤1
      · calc
          _ ≤ Cc := hc σ hσ t (abs_le.mp ht)
          _ ≤ Cc+Cg/Real.pi := le_add_of_nonneg_right (by positivity)
          _ ≤ (Cc+Cg/Real.pi)*Real.exp (Real.pi*|t|) :=
            le_mul_of_one_le_right (by positivity) hexp
      · have ht0 : t≠0 := by grind
        let z : ℂ := (σ:ℂ)+t*Complex.I
        let w : ℂ := z-n
        have hw : w.re<1 := by
          dsimp [w,z]
          simp only [Complex.ofReal_re,Complex.mul_re,
            Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
            sub_zero,add_zero]
          grind
        have hwi : w.im≠0 := by simpa [w,z] using ht0
        have he : 1-w.re=(n:ℝ)+1-σ := by simp [w,z];ring
        have hi : w.im=t := by simp [w,z]
        have hbound:=show ‖(Complex.Gamma w)⁻¹‖≤ Real.Gamma (1-w.re)/Real.pi *Real.exp (Real.pi*|w.im|) by
            rw [show (Complex.Gamma w)⁻¹=Complex.Gamma (1-w)*Complex.sin (Real.pi*w)/Real.pi by
                have hg:=Gamma_ne_zero_of_im_ne_zero w hwi
                have hh:=Gamma_ne_zero_of_im_ne_zero (1-w) (by simpa using hwi)
                apply mul_left_cancel₀ hg
                rw [mul_inv_cancel₀ hg]
                symm
                calc
                  _ = Complex.Gamma w*Complex.Gamma (1-w) *Complex.sin (Real.pi*w)/Real.pi := by ring
                  _ = 1 := by
                    rw [Complex.Gamma_mul_Gamma_one_sub,div_mul_cancel₀ _ (by
                        intro hs
                        have he:=Complex.Gamma_mul_Gamma_one_sub w
                        grind),div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)],norm_div,norm_mul,
              Complex.norm_of_nonneg Real.pi_pos.le]
            have hgamma:=norm_Gamma_le_real (1-w) (by simp;linarith)
            have hsin:=norm_sin_le_exp_abs_im (Real.pi*w)
            simp only [Complex.sub_re,Complex.one_re] at hgamma
            rw [show |(Real.pi*w).im|=Real.pi*|w.im| by simp] at hsin
            calc
              _ ≤ _ :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hgamma hsin (norm_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
                  Real.pi_pos.le
              _ = _ := by ring
        rw [he,hi] at hbound
        have hgbound:=hg ((n:ℝ)+1-σ) ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
        calc
          _ ≤ _ :=
            by
                have hi : 1≤|z.im| := (by simpa [z] using (lt_of_not_ge ht).le)
                have he:=congrArg Norm.norm (CubicReflectionKernel.inverse_Gamma_shift (z-n) n)
                simp only [sub_add_cancel,norm_mul] at he
                rw [he]
                exact le_mul_of_one_le_left (norm_nonneg _) (by
                    rw [norm_prod]
                    apply Finset.one_le_prod₀
                    intro k hk
                    calc
                      1 ≤ _ := hi
                      _ = _ := by simp
                      _ ≤ _ := Complex.abs_im_le_norm _)
          _ ≤ _ := hbound
          _ ≤ _ := by gcongr
          _ ≤ (Cc+Cg/Real.pi)*Real.exp (Real.pi*|t|) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCc.le) (Real.exp_pos _).le
  refine ⟨C,hC,?_⟩
  intro z hz
  simpa  using hb z.re hz z.im

theorem inverse_cubic_Gamma_pair_strip_bound :
    ∃C,0<C ∧ ∀s,s.re∈Set.Icc a b →
      ‖(Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3))⁻¹‖≤
        C*Real.exp (2*Real.pi*|s.im|) := by
  obtain ⟨C1,hC1,h1⟩:=inverse_Gamma_strip_exp_bound_complex (a+1/3) (b+1/3)
  obtain ⟨C2,hC2,h2⟩:=inverse_Gamma_strip_exp_bound_complex (a+2/3) (b+2/3)
  refine ⟨C1*C2,mul_pos hC1 hC2,?_⟩
  intro s hs
  have hb1:=h1 (s+1/3) (by norm_num;grind)
  have hb2:=h2 (s+2/3) (by norm_num;grind)
  norm_num at hb1 hb2
  rw [mul_inv_rev,norm_mul,norm_inv,norm_inv]
  calc
    _ ≤ _ :=
      mul_le_mul hb2 hb1 (by positivity) (by positivity)
    _ = _ := by
      rw [show 2*Real.pi*|s.im|=Real.pi*|s.im|+Real.pi*|s.im| by ring,Real.exp_add]
      ring

end CubicGammaExponential

namespace CubicEisenstein

lemma cubic_bessel_mellin_norm_scale (s : ℂ) (r) (hr : 0<r) :
    ∫v : ℝ in Set.Ioi 0,‖(v:ℂ)^(2*s)*
      schlafliBesselK (1/3) (4*Real.pi*r*v)‖ =
    r^(-(2*s.re+1))* ∫v : ℝ in Set.Ioi 0,
      ‖(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*v)‖ := by
  let g : ℝ→ℝ := fun v=>‖v^(2*s)*schlafliBesselK (1/3) (4*Real.pi*v)‖
  have hp (v : ℝ) (hv : 0<v) :
      ‖v^(2*s)*schlafliBesselK (1/3) (4*Real.pi*r*v)‖=
        r^(-(2*s.re))*g (r*v) := by
    dsimp only [g]
    rw [norm_mul,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hv,
      Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hr hv)]
    simp only [show (2*s).re=2*s.re by simp]
    rw [Real.mul_rpow hr.le hv.le, show 4*Real.pi*r*v=4*Real.pi*(r*v) by ring]
    have hc : r^(-(2*s.re))*r^(2*s.re)=1 := by
      rw [←Real.rpow_add hr]
      simp
    grind
  calc
    _=_ :=
      setIntegral_congr_fun measurableSet_Ioi hp
    _=r^(-(2*s.re))*(r⁻¹* ∫v : ℝ in Set.Ioi 0,g v) := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hr]
      simp
    _=_ := by
      rw [←mul_assoc,←Real.rpow_neg_one,←Real.rpow_add hr]
      congr 2
      ring

lemma weighted_cubic_bessel_integral_norm (s freq a : ℂ) (hf : freq≠0) :
    ∫v : ℝ in Set.Ioi 0,‖a*((v:ℂ)^(2*s)*
      schlafliBesselK (1/3) (4*Real.pi*‖freq‖*v))‖ =
    ‖a‖*‖freq‖^(-(2*s.re+1)) * ∫v : ℝ in Set.Ioi 0,
      ‖(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*v)‖ := by
  simp only [norm_mul,integral_const_mul]
  rw [←integral_const_mul]
  have h:=cubic_bessel_mellin_norm_scale s ‖freq‖ (norm_pos_iff.mpr hf)
  simp only [norm_mul] at h
  rw [integral_const_mul,h]
  ring

theorem cubic_bessel_series_mellin {α } [Countable α]
    (freq a : α→ℂ) (hf : ∀i,freq i≠0) (s) (hs : -(1/3)<s.re)
    (ha : Summable (fun i=>‖a i‖*‖freq i‖^(-(2*s.re+1)))) :
    ∫v : ℝ in Set.Ioi 0,∑'i,a i*(v ^(2*s)*
      schlafliBesselK (1/3) (4*Real.pi*‖freq i‖*v)) =
    ∑'i,a i*(2 ^(2*s-1)*Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3) /
      (4*Real.pi*‖freq i‖:ℝ) ^(2*s+1)) := by
  have hi (i : α) := (show IntegrableOn (fun v : ℝ => (v:ℂ)^(2*s)* schlafliBesselK (1/3) (4*Real.pi*‖(freq i)‖*v)) (Set.Ioi 0) volume by
      have hfreq := (hf i)
      have hc : 0<4*Real.pi*‖(freq i)‖ := by positivity
      have ht : 1/3<(2*s+1).re := by norm_num; linarith
      grind [schlafliBesselK_cubic_scaled_mellin_integrable]).const_mul (a i)
  rw [←integral_tsum_of_summable_integral_norm hi (by
      simp only [weighted_cubic_bessel_integral_norm s _ _ (hf _)]
      exact ha.mul_right _)]
  apply tsum_congr
  intro i
  rw [integral_const_mul, show ∫v : ℝ in Set.Ioi 0,(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*‖(freq i)‖*v) = (2:ℂ)^(2*s-1)*Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3) / ((4*Real.pi*‖(freq i)‖:ℝ):ℂ)^(2*s+1) by
      have hfreq := (hf i)
      have hh := schlafliBesselK_cubic_scaled_mellin _ _ (show 1/3<(2*s+1).re by
          norm_num
          linarith) (show 0<4*Real.pi*‖(freq i)‖ by positivity)
      rw [show 2*s+1 -1=2*s by ring,
        show 2*s+1 -2=2*s-1 by ring,
        show (2*s+1 -1/3)/2=s+1/3 by ring,
        show (2*s+1 +1/3)/2=s+2/3 by ring,Complex.cpow_neg] at hh
      grind]

lemma radial_bessel_coefficient_norm (r q σ : ℝ) (hr : 0<r) (hq : 0<q) (a) :
    ‖a*(r:ℂ)‖*‖((q*Real.sqrt r:ℝ):ℂ)‖^(-(2*σ+1))=
      q^(-(2*σ+1))*(‖a‖*r^(1/2-σ)) := by
  rw [norm_mul,Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg (mul_pos hq (Real.sqrt_pos.mpr hr)).le,
    Real.mul_rpow hq.le (Real.sqrt_nonneg r),Real.sqrt_eq_rpow,
    ←Real.rpow_mul hr.le]
  have hp : r*r^(1/2 * -(2*σ+1))=r^(1/2-σ) := by
    calc
      _=r^1*r^(1/2 * -(2*σ+1)) := by simp
      _=r^(1+ 1/2 * -(2*σ+1)) := (Real.rpow_add hr _ _).symm
      _=_ := by ring
  grind

lemma radial_bessel_coefficient_identity (r q) (hr : 0<r) (hq : 0<q)
    (a B s : ℂ) :
    a* r *(B/ (q*Real.sqrt r:ℝ) ^(2*s+1))=
      B/ q ^(2*s+1) *(a* r ^(1/2-s)) := by
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hq.le (Real.sqrt_nonneg r),
    show (Real.sqrt r:ℂ)^(2*s+1)=(r:ℂ)^(s+1/2) by
        have ha := Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg r)
        have h := Complex.cpow_nat_mul' (x:=(Real.sqrt r)) (n:=2)
          (by simpa only [ha,mul_zero] using neg_lt_zero.mpr Real.pi_pos)
          (by simpa only [ha,mul_zero] using Real.pi_pos.le) (s+1/2)
        have hs : Real.sqrt r ^2=(r:ℂ) := by
          rw [←Complex.ofReal_pow,Real.sq_sqrt hr.le]
        grind]
  have hp : r/(r:ℂ)^(s+1/2)=r^(1/2-s) := by
    have h := Complex.cpow_sub 1 (s+1/2) (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [Complex.cpow_one] at h
    grind
  grind

variable {α : Type*}

def radialBesselProfile (r : α→ℝ) (a : α→ℂ) (q v)  :=
  ∑'i, a i* r i * v *
    schlafliBesselK (1/3) (4*Real.pi*q*Real.sqrt (r i)*v)

theorem radialBesselProfile_mellin [Countable α]
    (r : α→ℝ) (hr : ∀i,0<r i) (a : α→ℂ) (q) (hq : 0<q)
    (s) (hs : -(1/3)<s.re)
    (ha : Summable (fun i=>‖a i‖* r i ^(1/2-s.re))) :
    mellin (radialBesselProfile r a q) (2*s)=
      2 ^(2*s-1)*Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3) /
        (4*Real.pi*q:ℝ) ^(2*s+1) * ∑'i,a i* r i ^(1/2-s) := by
  let f : α→ℂ := fun i=>(q*Real.sqrt (r i):ℝ)
  have hf (i : α) : f i≠0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hq (Real.sqrt_pos.mpr (hr i))).ne'
  calc
    _= ∫v : ℝ in Set.Ioi 0,∑'i, a i* r i *((v:ℂ)^(2*s)*
        schlafliBesselK (1/3) (4*Real.pi*‖f i‖*v)) := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      dsimp only [radialBesselProfile]
      simp only [smul_eq_mul]
      rw [←tsum_mul_left]
      apply tsum_congr
      intro i
      have hp : (v:ℂ)^(2*s-1)*v=(v:ℂ)^(2*s) := by
        calc
          _=_ := by simp
          _=(v:ℂ)^(2*s-1 +1) :=
            (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne')).symm
          _=_ := by simp
      have hn : ‖f i‖=q*Real.sqrt (r i) :=
        Complex.norm_of_nonneg (mul_pos hq (Real.sqrt_pos.mpr (hr i))).le
      grind
    _=_ := by
      rw [cubic_bessel_series_mellin f _ hf s hs (by
              simp only [f,radial_bessel_coefficient_norm _ q s.re (hr _) hq]
              exact ha.mul_left _),←tsum_mul_left]
      apply tsum_congr
      intro i
      rw [Complex.norm_of_nonneg (mul_pos hq (Real.sqrt_pos.mpr (hr i))).le,show 4*Real.pi*(q*Real.sqrt (r i))= 4*Real.pi*q *Real.sqrt (r i) by ring]
      exact radial_bessel_coefficient_identity _ _ (hr i)
        (by positivity) _ _ s
