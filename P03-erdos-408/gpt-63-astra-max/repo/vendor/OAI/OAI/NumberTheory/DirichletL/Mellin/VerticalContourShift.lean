module

public import OAI.NumberTheory.DirichletL.Eisenstein.BesselMellinTransform

@[expose] public noncomputable section

namespace OAI
open Filter MeasureTheory
open scoped Topology
open Complex
open scoped Classical LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace VerticalContourShift

section
variable (ε σ t : ℝ)

lemma gaussian_regulator_norm :
    ‖Complex.exp <| (ε:ℂ)*((σ:ℂ)+t*Complex.I)^2‖=Real.exp (ε*(σ^2-t^2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

lemma gaussian_regulator_norm_le (hε0 : 0≤ε) (hε1 : ε≤1) :
    ‖Complex.exp <| (ε:ℂ)*((σ:ℂ)+t*Complex.I)^2‖≤Real.exp (σ^2) := by
  rw [gaussian_regulator_norm]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg σ,sq_nonneg t,mul_nonneg hε0 (sq_nonneg t),
    mul_nonneg (sub_nonneg.mpr hε1) (sq_nonneg σ)]

end

section
variable (n : ℕ)

def gaussianRegulatorSequence : ℝ := 1/((n:ℝ)+1)

lemma gaussianRegulatorSequence_pos : 0<gaussianRegulatorSequence n := by
  unfold gaussianRegulatorSequence
  positivity

lemma gaussianRegulatorSequence_le_one : gaussianRegulatorSequence n≤1 := by
  unfold gaussianRegulatorSequence
  bound

end

lemma gaussianRegulatorSequence_tendsto : Tendsto gaussianRegulatorSequence atTop <| 𝓝 0 :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem gaussian_regulator_integral_tendsto (g : ℝ→ℂ) (hg : Integrable g) (σ : ℝ) :
    Tendsto (fun n : ℕ=>∫t : ℝ,
      Complex.exp ((gaussianRegulatorSequence n:ℂ)*((σ:ℂ)+t*Complex.I)^2)*g t)
      atTop <| 𝓝 (∫t : ℝ,g t) := by
  apply tendsto_integral_of_dominated_convergence
    (Real.exp (σ^2)*‖g ·‖)
  · intro n
    have hc : Continuous fun t : ℝ=>
        Complex.exp <| (gaussianRegulatorSequence n:ℂ)*((σ:ℂ)+t*Complex.I)^2 := by fun_prop
    exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact hg.norm.const_mul _
  · intro n
    exact Filter.Eventually.of_forall fun t=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (gaussian_regulator_norm_le _ σ t (gaussianRegulatorSequence_pos n).le
          <| gaussianRegulatorSequence_le_one n) <| norm_nonneg _
  · filter_upwards with t
    have hε : Tendsto (fun n : ℕ=>(gaussianRegulatorSequence n:ℂ)) atTop <| 𝓝 0 :=
      by simpa only [Function.comp_def,Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp gaussianRegulatorSequence_tendsto
    have he := Complex.continuous_exp.tendsto 0 |>.comp
      <| by simpa only [zero_mul] using hε.mul_const <| ((σ:ℂ)+t*Complex.I)^2
    simpa using he.mul_const <| g t

lemma rpow_between_endpoints (y a b σ : ℝ) (hy : 0<y) (ha : a≤σ) (hb : σ≤b) :
    y^σ≤y^a+y^b := by
  by_cases h1 : 1≤y
  · exact Real.rpow_le_rpow_of_exponent_le h1 hb |>.trans
      <| le_add_of_nonneg_left <| Real.rpow_nonneg hy.le a
  · exact Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge h1) ha |>.trans
      <| le_add_of_nonneg_right <| Real.rpow_nonneg hy.le b

theorem mellin_uniform_strip_bound (f : ℝ→ℂ) (a b : ℝ)
    (ha : MellinConvergent f (a:ℂ)) (hb : MellinConvergent f (b:ℂ)) :
    ∃C : ℝ,0≤C ∧ ∀s : ℂ,a≤s.re→s.re≤b→‖mellin f s‖≤C := by
  let B : ℝ→ℝ := fun y=>‖(y:ℂ)^((a:ℂ)-1)*f y‖+‖(y:ℂ)^((b:ℂ)-1)*f y‖
  have hB := ha.norm.add hb.norm
  refine ⟨∫y in Set.Ioi 0,B y,integral_nonneg fun y=>add_nonneg (norm_nonneg _) <| norm_nonneg _,?_⟩
  intro s hsa hsb
  unfold mellin
  apply norm_integral_le_of_norm_le hB
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0<y at hy
  have hp := rpow_between_endpoints y (a-1) (b-1) (s.re-1) hy (by linarith) <| by linarith
  change ‖(y:ℂ)^(s-1)*f y‖≤B y
  dsimp only [B]
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.sub_re,
    Complex.ofReal_re,Complex.one_re]
  simpa only [add_mul] using mul_le_mul_of_nonneg_right hp <| norm_nonneg <| f y

end VerticalContourShift

namespace GaussianMoment

lemma gaussian_le_inverse_quadratic (c t:ℝ) (hc:0<c) :
    Real.exp (-c*t^2)≤(1+2/c)/(1+t^2) := by
  have h0:Real.exp (-c*t^2)≤1:=by
    apply Real.exp_le_one_iff.mpr
    nlinarith [sq_nonneg t]
  have h1:t^2*Real.exp (-c*t^2)≤2/c:=by
    have hm:=gaussian_moment_term_bound (t^2) c (sq_nonneg t) hc
    have he:Real.exp (-(c*t^2/2))≤1:=by
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg t]
    exact hm.trans <| by simpa using mul_le_mul_of_nonneg_left he <| div_nonneg (by norm_num) hc.le
  apply le_div_iff₀ (by positivity : 0<1+t^2) |>.mpr
  nlinarith

lemma linear_height_young (A ε t:ℝ) (hε:0<ε) :
    A*|t|≤ε*t^2/2+A^2/(2*ε) := by
  have hs :=calc
      0≤(ε*|t|-A)^2:=sq_nonneg _
      _=ε^2*t^2-2*ε*A*|t|+A^2:=by rw [sub_sq,mul_pow,sq_abs];ring
  apply le_of_mul_le_mul_left (a := 2*ε) ?_
    <| mul_pos (by norm_num : (0:ℝ)<2) hε
  calc
    _≤ε^2*t^2+A^2:=by nlinarith [hs]
    _=_:=by field_simp

variable (a b A B ε:ℝ) (_hab:a≤b) (_hA:0≤A) (hB:0≤B) (hε:0<ε) (f:ℂ→ℂ)
  (hf:∀σ:ℝ,σ∈Set.Icc a b→∀t:ℝ,
    ‖f <| (σ:ℂ)+(t:ℂ)*Complex.I‖≤B*Real.exp (A*|t|))
include hB hε hf

theorem gaussian_regulator_strip_bound (σ t:ℝ) (hσ:σ∈Set.Icc a b) :
    ‖Complex.exp ((ε:ℂ)*((σ:ℂ)+(t:ℂ)*Complex.I)^2)*
        f ((σ:ℂ)+(t:ℂ)*Complex.I)‖≤
      B*Real.exp (ε*max |a| |b|^2+A^2/(2*ε))*(1+4/ε)/(1+t^2) := by
  let R :=max |a| |b|
  have hs:σ^2≤R^2:=le_of_eq_of_le (sq_abs σ).symm <| pow_le_pow_left₀ (abs_nonneg σ) (abs_le_max_abs_abs hσ.1 hσ.2) 2
  have hre:((ε:ℂ)*((σ:ℂ)+(t:ℂ)*Complex.I)^2).re=ε*(σ^2-t^2):=by
    simp [pow_two,Complex.mul_re,Complex.mul_im]

  have hE:ε*(σ^2-t^2)+A*|t|≤
      ε*R^2+A^2/(2*ε)-ε/2*t^2:=by
    have hy:=linear_height_young A ε t hε
    nlinarith
  have hg':Real.exp (-(ε/2)*t^2)≤(1+4/ε)/(1+t^2):=by
    convert (gaussian_le_inverse_quadratic (ε/2) t <| by positivity) using 1 ;field_simp ;ring
  rw [norm_mul,Complex.norm_exp,hre]
  calc
    _ ≤ B*Real.exp (ε*(σ^2-t^2)+A*|t|) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (hf σ hσ t) (Real.exp_pos _).le) <| by rw [Real.exp_add];ring
    _ ≤ B*Real.exp (ε*R^2+A^2/(2*ε))*Real.exp (-(ε/2)*t^2) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hB) <| by
      rw [Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,neg_mul]
      ring
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left hg' <| mul_nonneg hB (Real.exp_pos _).le) <| by dsimp only [R];ring

include _hab _hA in
theorem gaussian_regulator_strip_decay :
    ∃K:ℝ,0≤K ∧ ∀σ:ℝ,σ∈Set.Icc a b→∀t:ℝ,
      ‖Complex.exp ((ε:ℂ)*((σ:ℂ)+(t:ℂ)*Complex.I)^2)*
        f ((σ:ℂ)+(t:ℂ)*Complex.I)‖≤K/(1+t^2) := by
  refine ⟨B*Real.exp (ε*max |a| |b|^2+A^2/(2*ε))*(1+4/ε),by positivity,?_⟩
  intro σ hσ t
  apply gaussian_regulator_strip_bound <;> assumption

end GaussianMoment

namespace VerticalContourShift

theorem integral_eq_of_exponential_strip_growth
    (f : ℂ→ℂ) (a b A B : ℝ) (hab : a≤b) (hA : 0≤A) (hB : 0≤B)
    (hdiff : ∀z : ℂ,a≤z.re→z.re≤b→DifferentiableAt ℂ f z)
    (ha : Integrable fun t : ℝ=>f <| (a:ℂ)+t*Complex.I)
    (hb : Integrable fun t : ℝ=>f <| (b:ℂ)+t*Complex.I)
    (hbound : ∀σ∈Set.Icc a b,∀t : ℝ,‖f <| (σ:ℂ)+t*Complex.I‖≤B*Real.exp (A*|t|)) :
    (∫t : ℝ,f ((a:ℂ)+t*Complex.I))=∫t : ℝ,f ((b:ℂ)+t*Complex.I) := by
  let F := fun n z=>Complex.exp ((gaussianRegulatorSequence n:ℂ)*z^2)*f z
  have hreg (n : ℕ) : Continuous fun z : ℂ=>Complex.exp <| (gaussianRegulatorSequence n:ℂ)*z^2 := by
    fun_prop
  have hint (n : ℕ) (σ : ℝ) (hσ : Integrable fun t : ℝ=>f <| (σ:ℂ)+t*Complex.I) :
      Integrable fun t : ℝ=>F n <| (σ:ℂ)+t*Complex.I := by
    apply hσ.bdd_mul (c:=Real.exp <| σ^2)
    · exact hreg n |>.comp (by fun_prop) |>.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (gaussian_regulator_norm_le _ σ ·
        (gaussianRegulatorSequence_pos n).le <| gaussianRegulatorSequence_le_one n)
  have heq (n : ℕ) :
      (∫t : ℝ,F n ((a:ℂ)+t*Complex.I))=∫t : ℝ,F n ((b:ℂ)+t*Complex.I) := by
    obtain ⟨K,hK,hdec⟩ := GaussianMoment.gaussian_regulator_strip_decay a b A B
      (gaussianRegulatorSequence n) hab hA hB (gaussianRegulatorSequence_pos n) f hbound
    apply integral_eq_of_strip_decay (F n) a b K hab
    · intro z hza hzb
      fun_prop
    · exact hint n a ha
    · exact hint n b hb
    · exact hdec
  have hleft := gaussian_regulator_integral_tendsto (fun t =>f <| (a:ℂ)+t*Complex.I) ha a
  have hright := gaussian_regulator_integral_tendsto (fun t =>f <| (b:ℂ)+t*Complex.I) hb b
  change Tendsto (∫t : ℝ,F · ((a:ℂ)+t*Complex.I)) atTop
    <| 𝓝 (∫t : ℝ,f ((a:ℂ)+t*Complex.I)) at hleft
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
  refine norm_integral_le_integral_norm _ |>.trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos <| -x).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_sin_le_exp_abs_im :
    ‖Complex.sin z‖≤Real.exp |z.im| := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num only [Complex.norm_ofNat]
  apply div_le_iff₀ (by norm_num : (0:ℝ)<2) |>.mpr
  calc
    _ ≤ Real.exp z.im+Real.exp (-z.im) := le_of_le_of_eq (norm_sub_le _ _) <| by simp [Complex.norm_exp]
    _ ≤ _ := le_of_le_of_eq (add_le_add (Real.exp_le_exp.mpr <| le_abs_self _) <| Real.exp_le_exp.mpr <| neg_le_abs _) <| by ring

lemma Gamma_ne_zero_of_im_ne_zero (hz : z.im≠0) : Complex.Gamma z≠0 := by
  apply Complex.Gamma_ne_zero
  intro n he
  apply hz
  simpa using (congrArg Complex.im he)

lemma inverse_Gamma_reflection (hz : z.im≠0) :
    (Complex.Gamma z)⁻¹=Complex.Gamma (1-z)*Complex.sin (Real.pi*z)/Real.pi := by
  have hg:=Gamma_ne_zero_of_im_ne_zero z hz
  have hh:=Gamma_ne_zero_of_im_ne_zero (1-z) <| by simpa using hz
  have hs : Complex.sin (Real.pi*z)≠0 := by
    intro hs
    have he:=Complex.Gamma_mul_Gamma_one_sub z
    rw [hs,div_zero] at he
    exact mul_ne_zero hg hh he
  apply mul_left_cancel₀ hg
  rw [mul_inv_cancel₀ hg]
  symm
  trans Complex.Gamma z*Complex.Gamma (1-z)*Complex.sin (Real.pi*z)/Real.pi
  · ring
  · rw [Complex.Gamma_mul_Gamma_one_sub,div_mul_cancel₀ _ hs,div_self <| Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

lemma inverse_Gamma_norm_of_left (hz : z.re<1) (hi : z.im≠0) :
    ‖(Complex.Gamma z)⁻¹‖≤
      Real.Gamma (1-z.re)/Real.pi*Real.exp (Real.pi*|z.im|) := by
  rw [inverse_Gamma_reflection z hi,norm_div,norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le]
  have hgamma:=norm_Gamma_le_real (1-z) <| by simp;linarith
  have hsin:=norm_sin_le_exp_abs_im <| Real.pi*z
  simp only [Complex.sub_re,Complex.one_re] at hgamma
  rw [show |((Real.pi:ℂ)*z).im|=Real.pi*|z.im| by
    simp [abs_mul]] at hsin
  exact le_of_le_of_eq (div_le_div_of_nonneg_right
        (mul_le_mul hgamma hsin (norm_nonneg _) (Real.Gamma_pos_of_pos <| by linarith).le)
        Real.pi_pos.le) <| by ring

lemma inverse_Gamma_norm_le_shift_left (n : ℕ) (hi : 1≤|z.im|) :
    ‖(Complex.Gamma z)⁻¹‖≤‖(Complex.Gamma <| z-n)⁻¹‖ := by
  have he:=congrArg norm <| CubicReflectionKernel.inverse_Gamma_shift (z-n) n
  simp only [sub_add_cancel,norm_mul] at he
  have hprod : 1≤‖∏k∈Finset.range n,(z-(n:ℂ)+k)‖ := by
    rw [norm_prod]
    apply Finset.one_le_prod₀
    intro k hk
    exact le_trans hi <| le_of_eq_of_le (by simp) <| Complex.abs_im_le_norm _
  rw [he]
  exact le_mul_of_one_le_left (norm_nonneg _) hprod

end

variable (a b : ℝ)

lemma real_Gamma_compact_bound (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∀x∈Set.Icc a b,Real.Gamma x≤C := by
  obtain ⟨C,hC⟩:=(isCompact_Icc : IsCompact (Set.Icc a b)).bddAbove_image <| Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx=>ha.trans_le hx.1
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx
  exact hC (Set.mem_image_of_mem _ hx) |>.trans <| by linarith [le_abs_self C]

lemma inverse_Gamma_compact_strip_bound :
    ∃C : ℝ,0<C ∧ ∀σ∈Set.Icc a b,∀t∈Set.Icc (-1:ℝ) 1,
      ‖(Complex.Gamma <| (σ:ℂ)+t*Complex.I)⁻¹‖≤C := by
  have hc : Continuous fun p : ℝ×ℝ=>
      ‖(Complex.Gamma <| (p.1:ℂ)+p.2*Complex.I)⁻¹‖ :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop) |>.norm
  obtain ⟨C,hC⟩:=(isCompact_Icc : IsCompact (Set.Icc a b)).prod
    (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)) |>.bddAbove_image hc.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro σ hσ t ht
  exact hC ⟨(σ,t),⟨hσ,ht⟩,rfl⟩ |>.trans <| by linarith [le_abs_self C]

theorem inverse_Gamma_strip_exp_bound :
    ∃C : ℝ,0<C ∧ ∀σ∈Set.Icc a b,∀t : ℝ,
      ‖(Complex.Gamma <| (σ:ℂ)+t*Complex.I)⁻¹‖≤C*Real.exp (Real.pi*|t|) := by
  obtain ⟨n,hn⟩:=exists_nat_gt b
  obtain ⟨Cg,hCg,hg⟩:=real_Gamma_compact_bound ((n:ℝ)+1-b) ((n:ℝ)+1-a) <| by linarith
  obtain ⟨Cc,hCc,hc⟩:=inverse_Gamma_compact_strip_bound a b
  refine ⟨Cc+Cg/Real.pi,by positivity,?_⟩
  intro σ hσ t
  by_cases ht:|t|≤1
  · exact le_trans (hc σ hσ t <| abs_le.mp ht) <| le_trans (le_add_of_nonneg_right <| by positivity) <| le_mul_of_one_le_right (by positivity) <| Real.one_le_exp <| by positivity
  · have ht1 :=lt_of_not_ge ht
    have ht0 : t≠0 := by intro ht0;subst t;norm_num at ht1
    let z := (σ:ℂ)+t*Complex.I
    let w := z-n
    have hw : w.re<1 := by
      dsimp [w,z]
      simp only [Complex.ofReal_re,Complex.mul_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
        sub_zero,add_zero]
      linarith [hσ.2]
    have hwi : w.im≠0 := by simpa [w,z] using ht0
    have he : 1-w.re=(n:ℝ)+1-σ := by simp [w,z];ring
    have hi : w.im=t := by simp [w,z]
    have hbound:=inverse_Gamma_norm_of_left w hw hwi
    rw [he,hi] at hbound
    have hgbound:=hg ((n:ℝ)+1-σ) ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
    exact le_trans
      (le_trans (inverse_Gamma_norm_le_shift_left z n <| by simpa [z] using ht1.le) hbound)
      <| le_trans (by gcongr) <| mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCc.le) (Real.exp_pos _).le

theorem inverse_Gamma_strip_exp_bound_complex :
    ∃C : ℝ,0<C ∧ ∀z : ℂ,z.re∈Set.Icc a b →
      ‖(Complex.Gamma z)⁻¹‖≤C*Real.exp (Real.pi*|z.im|) := by
  obtain ⟨C,hC,hb⟩:=inverse_Gamma_strip_exp_bound a b
  refine ⟨C,hC,?_⟩
  intro z hz
  simpa using hb z.re hz z.im

theorem inverse_cubic_Gamma_pair_strip_bound :
    ∃C : ℝ,0<C ∧ ∀s : ℂ,s.re∈Set.Icc a b →
      ‖(Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3))⁻¹‖≤
        C*Real.exp (2*Real.pi*|s.im|) := by
  obtain ⟨C1,hC1,h1⟩:=inverse_Gamma_strip_exp_bound_complex (a+1/3) <| b+1/3
  obtain ⟨C2,hC2,h2⟩:=inverse_Gamma_strip_exp_bound_complex (a+2/3) <| b+2/3
  refine ⟨C1*C2,mul_pos hC1 hC2,?_⟩
  intro s hs
  have hb1:=h1 (s+1/3) <| by norm_num;assumption
  have hb2:=h2 (s+2/3) <| by norm_num;assumption
  norm_num at hb1 hb2
  rw [mul_inv_rev,norm_mul,norm_inv,norm_inv]
  exact le_of_le_of_eq (mul_le_mul hb2 hb1 (by positivity) <| by positivity) <| by
      rw [show 2*Real.pi*|s.im|=Real.pi*|s.im|+Real.pi*|s.im| by ring,Real.exp_add]
      ring

end CubicGammaExponential

namespace CubicEisenstein

lemma cubic_bessel_mellin_norm_scale (s : ℂ) (r : ℝ) (hr : 0<r) :
    (∫v : ℝ in Set.Ioi 0,‖(v:ℂ)^(2*s)*
      schlafliBesselK (1/3) (4*Real.pi*r*v)‖)=
    r^(-(2*s.re+1))*(∫v : ℝ in Set.Ioi 0,
      ‖(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*v)‖) := by
  let g : ℝ→ℝ := fun v=>‖(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*v)‖
  have hp (v : ℝ) (hv : 0<v) :
      ‖(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*r*v)‖=
        r^(-(2*s.re))*g (r*v) := by
    dsimp only [g]
    rw [norm_mul,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hv,
      Complex.norm_cpow_eq_rpow_re_of_pos <| mul_pos hr hv]
    simp only [show (2*s).re=2*s.re by simp]
    rw [Real.mul_rpow hr.le hv.le,
      show 4*Real.pi*r*v=4*Real.pi*(r*v) by ring]
    have hc : r^(-(2*s.re))*r^(2*s.re)=1 := by
      rw [←Real.rpow_add hr]
      simp
    linear_combination -(v^(2*s.re)*‖schlafliBesselK (1/3) <| 4*Real.pi*(r*v)‖)*hc
  calc
    _ = r^(-(2*s.re))*(r⁻¹*(∫v : ℝ in Set.Ioi 0,g v)) :=
      Eq.trans (setIntegral_congr_fun measurableSet_Ioi hp) <| by
      rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hr]
      simp
    _=_ := by
      rw [←mul_assoc,←Real.rpow_neg_one,←Real.rpow_add hr]
      congr 2
      ring

lemma weighted_cubic_bessel_integral_norm (s freq a : ℂ) (hf : freq≠0) :
    (∫v : ℝ in Set.Ioi 0,‖a*((v:ℂ)^(2*s)*
      schlafliBesselK (1/3) (4*Real.pi*‖freq‖*v))‖)=
    ‖a‖*‖freq‖^(-(2*s.re+1))*(∫v : ℝ in Set.Ioi 0,
      ‖(v:ℂ)^(2*s)*schlafliBesselK (1/3) (4*Real.pi*v)‖) := by
  simp only [norm_mul,integral_const_mul]
  rw [←integral_const_mul]
  have h:=cubic_bessel_mellin_norm_scale s ‖freq‖ <| norm_pos_iff.mpr hf
  simp only [norm_mul] at h
  rw [integral_const_mul,h]
  ring

theorem cubic_bessel_series_mellin {α : Type*} [Countable α]
    (freq a : α→ℂ) (hf : ∀i,freq i≠0) (s : ℂ) (hs : -(1/3)<s.re)
    (ha : Summable fun i=>‖a i‖*‖freq i‖^(-(2*s.re+1))) :
    (∫v : ℝ in Set.Ioi 0,∑'i,a i*((v:ℂ)^(2*s)*
      schlafliBesselK (1/3) (4*Real.pi*‖freq i‖*v)))=
    ∑'i,a i*((2:ℂ)^(2*s-1)*Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3)/
      ((4*Real.pi*‖freq i‖:ℝ):ℂ)^(2*s+1)) := by
  have hi (i : α) := source_cubic_bessel_mellin_integrable s (freq i) hs (hf i) |>.const_mul <| a i
  rw [←integral_tsum_of_summable_integral_norm hi <| by
    simp only [weighted_cubic_bessel_integral_norm s _ _ <| hf _]
    exact ha.mul_right _]
  apply tsum_congr
  intro i
  rw [integral_const_mul,source_cubic_bessel_mellin s (freq i) hs <| hf i]

end CubicEisenstein

namespace CubicEisenstein

lemma positive_sqrt_cpow_twice (r : ℝ) (hr : 0<r) (s : ℂ) :
    (Real.sqrt r:ℂ)^(2*s+1)=(r:ℂ)^(s+1/2) := by
  have ha :=
    Complex.arg_ofReal_of_nonneg <| Real.sqrt_nonneg r
  have h := Complex.cpow_nat_mul' (x:=(Real.sqrt r:ℂ)) (n:=2)
    (by simpa only [ha,mul_zero] using (neg_lt_zero.mpr Real.pi_pos))
    (by simpa only [ha,mul_zero] using Real.pi_pos.le) <| s+1/2
  have hs : (Real.sqrt r:ℂ)^2=(r:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt hr.le]
  grind

lemma radial_bessel_coefficient_norm (r q σ : ℝ) (hr : 0<r) (hq : 0<q) (a : ℂ) :
    ‖a*(r:ℂ)‖*‖((q*Real.sqrt r:ℝ):ℂ)‖^(-(2*σ+1))=
      q^(-(2*σ+1))*(‖a‖*r^(1/2-σ)) := by
  rw [norm_mul,Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg (mul_pos hq <| Real.sqrt_pos.mpr hr).le,
    Real.mul_rpow hq.le <| Real.sqrt_nonneg r,Real.sqrt_eq_rpow,
    ←Real.rpow_mul hr.le]
  have hp : r*r^(1/2*(-(2*σ+1)))=r^(1/2-σ) := by
    calc
      _ = r^(1+1/2*(-(2*σ+1))) :=
        Eq.trans (by rw [Real.rpow_one]) (Real.rpow_add hr _ _).symm
      _=_ := by congr 1;ring
  grind

lemma radial_bessel_coefficient_identity (r q : ℝ) (hr : 0<r) (hq : 0<q)
    (a B s : ℂ) :
    a*(r:ℂ)*(B/((q*Real.sqrt r:ℝ):ℂ)^(2*s+1))=
      B/(q:ℂ)^(2*s+1)*(a*(r:ℂ)^(1/2-s)) := by
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hq.le <| Real.sqrt_nonneg r,
    positive_sqrt_cpow_twice r hr s]
  have hp : (r:ℂ)/(r:ℂ)^(s+1/2)=(r:ℂ)^(1/2-s) := by
    have h := Complex.cpow_sub (1:ℂ) (s+1/2) <| Complex.ofReal_ne_zero.mpr hr.ne'
    rw [Complex.cpow_one] at h
    simpa only [show (1:ℂ)-(s+1/2)=1/2-s by ring] using h.symm
  grind

def radialBesselProfile {α : Type*} (r : α→ℝ) (a : α→ℂ) (q v : ℝ) : ℂ :=
  ∑'i,a i*(r i:ℂ)*(v:ℂ)*
    schlafliBesselK (1/3) (4*Real.pi*q*Real.sqrt (r i)*v)

theorem radialBesselProfile_mellin {α : Type*} [Countable α]
    (r : α→ℝ) (hr : ∀i,0<r i) (a : α→ℂ) (q : ℝ) (hq : 0<q)
    (s : ℂ) (hs : -(1/3)<s.re)
    (ha : Summable fun i=>‖a i‖*r i^(1/2-s.re)) :
    mellin (radialBesselProfile r a q) (2*s)=
      (2:ℂ)^(2*s-1)*Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3)/
        ((4*Real.pi*q:ℝ):ℂ)^(2*s+1)*(∑'i,a i*(r i:ℂ)^(1/2-s)) := by
  let f := fun i=>((q*Real.sqrt (r i):ℝ):ℂ)
  have hf (i : α) : f i≠0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hq <| Real.sqrt_pos.mpr <| hr i).ne'
  have hid := cubic_bessel_series_mellin f (fun i=>a i*(r i:ℂ)) hf s hs <| by
    simp only [f,radial_bessel_coefficient_norm _ q s.re (hr _) hq]
    exact ha.mul_left _
  calc
    _=(∫v : ℝ in Set.Ioi 0,∑'i,a i*(r i:ℂ)*((v:ℂ)^(2*s)*
        schlafliBesselK (1/3) (4*Real.pi*‖f i‖*v))) := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      dsimp only [radialBesselProfile]
      simp only [smul_eq_mul]
      rw [←tsum_mul_left]
      apply tsum_congr
      intro i
      have hp : (v:ℂ)^(2*s-1)*(v:ℂ)=(v:ℂ)^(2*s) := by
        calc
          _ = (v:ℂ)^(2*s-1+1) :=
            Eq.trans (by rw [Complex.cpow_one]) (Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hv.ne').symm
          _=_ := by rw [sub_add_cancel]
      have hn :=
        Complex.norm_of_nonneg (mul_pos hq <| Real.sqrt_pos.mpr <| hr i).le
      rw [hn]
      grind
    _=_ := by
      rw [hid,←tsum_mul_left]
      apply tsum_congr
      intro i
      rw [Complex.norm_of_nonneg (mul_pos hq <| Real.sqrt_pos.mpr <| hr i).le,show 4*Real.pi*(q*Real.sqrt (r i))=4*Real.pi*q*Real.sqrt (r i) by ring]
      exact radial_bessel_coefficient_identity (r i) (4*Real.pi*q) (hr i)
        (by positivity) (a i) _ s

end CubicEisenstein

end OAI
