module

public import OAI.NumberTheory.DirichletL.Eisenstein.PrimePowerGaussSums

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic Ideal NumberField Set

open scoped Topology Classical

section
variable (x t : ℝ)

def cubicBesselDensityDeriv  := -(x/(2*t))*cubicBesselDensity x t

lemma cubicBesselDensity_hasDerivAt :
    HasDerivAt (fun y => cubicBesselDensity y t) (cubicBesselDensityDeriv x t) x := by
  have he := ((((hasDerivAt_id x).pow 2).div_const (4*t)).const_sub (-t)).exp.const_mul (t^(-(2:ℝ)/3))
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,mul_one] at he
  convert he using 1
  · funext y
    rfl
  · unfold cubicBesselDensityDeriv cubicBesselDensity
    ring

end

lemma cubic_exp_damping (y) : y*Real.exp (-y)≤1 := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (show y≤Real.exp y by linarith [Real.add_one_le_exp y]) (Real.exp_pos _).le
    _ = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]

lemma cubicBesselDensityDeriv_bound (delta x t)
    (hdelta : 0<delta) (hx : delta≤x) (ht : 0<t) :
    ‖cubicBesselDensityDeriv x t‖≤
      4/delta *Real.exp (-x/2)*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) := by
  have hxp : 0<x := hdelta.trans_le hx
  have hdamp : x/(2*t) *Real.exp (-(x^2/(8*t)))≤4/x := by
    rw [show x/(2*t)= 4/x *(x^2/(8*t)) by
        field_simp
        ring,mul_assoc]
    simpa  using
      mul_le_mul_of_nonneg_left (cubic_exp_damping _) (by positivity)
  have hyoung : x/2-t/2≤x^2/(8*t) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (x-2*t)])
  rw [show ‖cubicBesselDensityDeriv x t‖= x/(2*t) *t^(-(2:ℝ)/3)*Real.exp (-t-x^2/(4*t)) by
      unfold cubicBesselDensityDeriv cubicBesselDensity
      rw [norm_mul,norm_neg,Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      ring]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show Real.exp (-t-x^2/(4*t))≤ Real.exp (-x/2)*Real.exp (-t/2)*Real.exp (-(x^2/(8*t))) by
          rw [←Real.exp_add,←Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hsplit : x^2/(4*t)=2*(x^2/(8*t)) := by ring
          linarith) (by positivity)
    _ = x/(2*t) *Real.exp (-(x^2/(8*t))) *
        Real.exp (-x/2)*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) := by ring
    _ ≤ 4/x *Real.exp (-x/2)*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) := by
      gcongr
    _ ≤ _ := by
      gcongr

lemma cubicBesselDerivativeMajorant_integrable :
    IntegrableOn (fun t => t^(-(2:ℝ)/3)*Real.exp (-t/2)) (Set.Ioi 0) volume := by
  apply (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=-2/3) (p:=1) (b:=1/2)
        (by norm_num) (by norm_num) (by norm_num)).congr
  filter_upwards with t
  rw [Real.rpow_one]
  ring

section
variable (x : ℝ)

section
variable (hx : 0<x)
include hx

lemma cubicBesselDensityDeriv_integrable :
    IntegrableOn (cubicBesselDensityDeriv x) (Set.Ioi 0) volume := by
  apply (cubicBesselDerivativeMajorant_integrable.const_mul (4/x *Real.exp (-x/2))).mono'
  · unfold cubicBesselDensityDeriv cubicBesselDensity
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cubicBesselDensityDeriv_bound x x t hx le_rfl ht

lemma cubicBesselIntegral_hasDerivAt :
    HasDerivAt (fun y => ∫t in Set.Ioi 0,cubicBesselDensity y t)
      (∫t in Set.Ioi 0,cubicBesselDensityDeriv x t) x := by
  let delta := x/2
  have hdelta := half_pos hx
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        («μ» := volume.restrict (Set.Ioi 0))
        (F := cubicBesselDensity) (F' := cubicBesselDensityDeriv)
        (bound := fun t => 4/delta *(t^(-2/3)*Real.exp (-t/2))) (show Set.Ioi delta∈𝓝 x from isOpen_Ioi.mem_nhds (by
              grind))
        (Eventually.of_forall (fun y => by unfold cubicBesselDensity;fun_prop))
        (cubicBesselDensity_integrable x)
        (by unfold cubicBesselDensityDeriv cubicBesselDensity;fun_prop)
        (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have htp : 0<t := ht
            intro y hy
            have hyp : 0<y := hdelta.trans hy
            calc
              _ ≤ _ :=
                cubicBesselDensityDeriv_bound delta y t hdelta hy.le ht
              _ ≤ _ := by
                have he : Real.exp (-y/2)≤1 := Real.exp_le_one_iff.mpr (by linarith)
                calc
                  _ ≤ 4/delta *1*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) := by gcongr
                  _ = _ := by ring) (cubicBesselDerivativeMajorant_integrable.const_mul (4/delta))
        (Eventually.of_forall (fun t y _ => cubicBesselDensity_hasDerivAt y t))).2

end

def cubicBesselRealDeriv  :=
  - 1 /12 *(x/2)^(-(4:ℝ)/3)*(∫t in Set.Ioi 0,cubicBesselDensity x t)+
    1/2 *(x/2)^(-(1:ℝ)/3)* ∫t in Set.Ioi 0,cubicBesselDensityDeriv x t

def schlafliBesselK_cubic_derivative  := (cubicBesselRealDeriv x:ℂ)

end

lemma schlafliBesselK_cubic_hasDerivAt (x) (hx : 0<x) :
    HasDerivAt (fun y => schlafliBesselK (1/3) y)
      (schlafliBesselK_cubic_derivative x) x := by
  have hr := (show HasDerivAt (fun y : ℝ => (1/2:ℝ)*(y/2)^(-(1:ℝ)/3)) (-(1:ℝ)/12 *(x/2)^(-(4:ℝ)/3)) x by
      have hh := (((hasDerivAt_id x).div_const 2).rpow_const
        (p:=-(1:ℝ)/3) (Or.inl (by positivity : x/2≠0))).const_mul (1/2:ℝ)
      grind).mul (cubicBesselIntegral_hasDerivAt x hx)
  apply (show HasDerivAt (fun y : ℝ => (1/2:ℝ)*(y/2)^(-(1:ℝ)/3)* ∫t in Set.Ioi (0:ℝ),cubicBesselDensity y t) (cubicBesselRealDeriv x) x by exact hr).ofReal_comp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact schlafliBesselK_cubic_real y hy

lemma cubicBesselDerivativeMajorant_integral :
    ∫t in Set.Ioi 0,t^(-(2:ℝ)/3)*Real.exp (-t/2) =
      2 ^(1/3:ℝ)*Real.Gamma (1/3) := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (1/3)) (r := (1/2)) (by norm_num) (by norm_num)
  grind

lemma cubicBesselIntegral_norm_bound (x) :
    ‖∫t in Set.Ioi 0,cubicBesselDensity x t‖≤
      Real.exp (-x/2)*(2 ^(1/3:ℝ)*Real.Gamma (1/3)) := by
  rw [Real.norm_of_nonneg (by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact cubicBesselDensity_nonneg x t ht.le)]
  exact cubicBesselIntegral_upper x

section
variable (delta : ℝ)

lemma cubicBesselIntegralDeriv_norm_bound (x) (hdelta : 0<delta) (hx : delta≤x) :
    ‖∫t in Set.Ioi 0,cubicBesselDensityDeriv x t‖≤
      4/delta *Real.exp (-x/2)*(2 ^(1/3:ℝ)*Real.Gamma (1/3)) := by
  have hi := cubicBesselDensityDeriv_integrable x (hdelta.trans_le hx)
  have hb := integral_mono_ae hi.norm
    (cubicBesselDerivativeMajorant_integrable.const_mul (4/delta *Real.exp (-x/2)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact cubicBesselDensityDeriv_bound delta x t hdelta hx ht)
  rw [integral_const_mul,cubicBesselDerivativeMajorant_integral] at hb
  exact (norm_integral_le_integral_norm _).trans hb

def cubicBesselDerivativeUpper  :=
  (1/12 *(delta/2)^(-(4:ℝ)/3)+
    1/2 *(delta/2)^(-(1:ℝ)/3)*(4/delta))*
      (2 ^(1/3:ℝ)*Real.Gamma (1/3))

lemma cubicBesselDerivativeUpper_nonneg (hdelta : 0<delta) :
    0≤cubicBesselDerivativeUpper delta := by
  unfold cubicBesselDerivativeUpper
  positivity

lemma schlafliBesselK_cubic_derivative_bound (x) (hdelta : 0<delta) (hx : delta≤x) :
    ‖schlafliBesselK_cubic_derivative x‖≤cubicBesselDerivativeUpper delta*Real.exp (-x/2) := by
  have hxp : 0<x := hdelta.trans_le hx
  have hp1 : (x/2)^(-(1:ℝ)/3)≤(delta/2)^(-(1:ℝ)/3) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hp4 : (x/2)^(-(4:ℝ)/3)≤(delta/2)^(-(4:ℝ)/3) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  rw [schlafliBesselK_cubic_derivative,Complex.norm_real,cubicBesselRealDeriv]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = 1/12 *(x/2)^(-(4:ℝ)/3)*‖∫t in Set.Ioi 0,cubicBesselDensity x t‖+
        1/2 *(x/2)^(-(1:ℝ)/3)*‖∫t in Set.Ioi 0,cubicBesselDensityDeriv x t‖ := by
      simp only [norm_mul,show ‖(x/2)^(-(4:ℝ)/3)‖=(x/2)^(-(4:ℝ)/3) from Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),show ‖(x/2)^(-(1:ℝ)/3)‖=(x/2)^(-(1:ℝ)/3) from Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      norm_num
    _ ≤ 1/12 *(delta/2)^(-(4:ℝ)/3)*
          (Real.exp (-x/2)*(2^(1/3:ℝ)*Real.Gamma (1/3)))+
        1/2 *(delta/2)^(-(1:ℝ)/3)*
          (4/delta *Real.exp (-x/2)*(2^(1/3:ℝ)*Real.Gamma (1/3))) := by
      gcongr
      · exact cubicBesselIntegral_norm_bound x
      · exact cubicBesselIntegralDeriv_norm_bound delta x hdelta hx
    _ = _ := by unfold cubicBesselDerivativeUpper;ring

end

section
variable (p : Eis)

section
variable (hp : Prime p) (hprimary : lambda^2∣p-1)
include hp hprimary

lemma primeCubicGauss_add_three
    (e) (h:Eis):primeCubicGauss p hp hprimary (e+3) h=primeCubicGauss p hp hprimary e h :=by
  unfold primeCubicGauss
  rw [pow_add,primeCubicMulChar_cube,mul_one]

lemma cubicUnitGaussSum_prime_cube_shift_pos (n) (h:Eis):
    cubicUnitGaussSum (h*p^3) (p^(n+4))=
      Ideal.absNorm (Ideal.span {p}) ^3*cubicUnitGaussSum h (p^(n+1)) :=by
  by_cases hd:p^n∣h
  · obtain ⟨r,rfl⟩:=hd
    rw [show p^n*r*p^3=p^(n+3)*r by ring,show n+4= n+3 +1 by omega,
      cubicUnitGaussSum_prime_power_lift p hp hprimary (n+3) r,
      cubicUnitGaussSum_prime_power_lift p hp hprimary n r]
    grind [primeCubicGauss_add_three]
  · have hlow:cubicUnitGaussSum h (p^(n+1))=0:=by
      by_contra hh
      exact hd (cubicUnitGaussSum_prime_power_support p hp hprimary n h hh)
    have hhigh:cubicUnitGaussSum (h*p^3) (p^(n+4))=0:=by
      by_contra hh
      have hd':p^(n+3)∣h*p^3:=cubicUnitGaussSum_prime_power_support p hp hprimary (n+3) (h*p^3) (by omega)
      exact hd ((mul_dvd_mul_iff_left (pow_ne_zero 3 hp.ne_zero)).mp (by simpa only [pow_add,mul_comm,mul_left_comm,mul_assoc] using hd'))
    grind

lemma cubicUnitGaussSum_prime_cube_shift (k) (h:Eis):
    cubicUnitGaussSum (h*p^3) (p^(k+3))=
      Ideal.absNorm (Ideal.span {p}) ^3*cubicUnitGaussSum h (p^k)-
        if k=0 then (Ideal.absNorm (Ideal.span {p}):ℂ)^2 else 0 :=by
  cases k with
  | zero=>
    rw [Nat.zero_add,cubicUnitGaussSum_frequency_dvd _ _ (pow_ne_zero _ hp.ne_zero)
      (dvd_mul_left (p^3) h)]
    have he:=cubicUnitGaussSum_prime_power_zero p hp hprimary 2
    norm_num at he ⊢
    grind
  | succ n=>
    grind [cubicUnitGaussSum_prime_cube_shift_pos]

end

private def primeExpansionTerm (s) (h:Eis) (k) :=
  (Ideal.absNorm (Ideal.span {p}) ^(-s))^k*cubicUnitGaussSum h (p^k)*
    unramifiedPrimeDeletedSeries p s (h*p^k)

section
variable (hp : Prime p) (hprimary : lambda^2∣p-1) (s : ℂ)
include hp hprimary

private lemma primeExpansionTerm_cube_shift (h:Eis) (k):
    primeExpansionTerm p s (h*p^3) (k+3)=
      Ideal.absNorm (Ideal.span {p}) ^3*(Ideal.absNorm (Ideal.span {p}) ^(-s))^3*
        primeExpansionTerm p s h k-
      if k=0 then Ideal.absNorm (Ideal.span {p}) ^2*
        (Ideal.absNorm (Ideal.span {p}) ^(-s))^3*unramifiedPrimeDeletedSeries p s h else 0 :=by
  unfold primeExpansionTerm
  rw [cubicUnitGaussSum_prime_cube_shift p hp hprimary k h,show unramifiedPrimeDeletedSeries p s (h*p^3*p^(k+3))= unramifiedPrimeDeletedSeries p s (h*p^k) by
      rw [show h*p^3*p^(k+3)= h*p^k*p^3 *p^3 by ring,unramifiedPrimeDeletedSeries_cube_shift p hp,
        unramifiedPrimeDeletedSeries_cube_shift p hp],pow_add]
  split_ifs with hk
  · subst k
    grind
  · ring

theorem unramifiedCubicGaussSeries_cube_step (hs:2<s.re) (h:Eis) (hph:¬p∣h) (a):
    unramifiedCubicGaussSeries s (h*p^(a+3))=
      (1- Ideal.absNorm (Ideal.span {p}) ^2*(Ideal.absNorm (Ideal.span {p}) ^(-s))^3)*
        unramifiedPrimeDeletedSeries p s (h*p^a)+
      Ideal.absNorm (Ideal.span {p}) ^3*(Ideal.absNorm (Ideal.span {p}) ^(-s))^3*
        unramifiedCubicGaussSeries s (h*p^a) :=by
  have he:=unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph (a+3)
  have hold:=unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph a
  change unramifiedCubicGaussSeries s (h*p^a)=
    ∑k∈Finset.range (a+2),primeExpansionTerm p s (h*p^a) k at hold
  change unramifiedCubicGaussSeries s (h*p^(a+3))=
    ∑k∈Finset.range (a+3+2),primeExpansionTerm p s (h*p^(a+3)) k at he
  rw [show a+3+2=3+(a+2) by omega,Finset.sum_range_add,show h*p^(a+3)= h*p^a *p^3 by ring, show ∑k∈Finset.range 3,primeExpansionTerm p s (h*p^a*p^3) k= unramifiedPrimeDeletedSeries p s (h*p^a) by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,primeExpansionTerm,
        pow_zero,pow_one,cubicUnitGaussSum_one,mul_one,one_mul,zero_add,show cubicUnitGaussSum (h*p^a*p^3) p=0 by
            rw [cubicUnitGaussSum_frequency_dvd _ _ hp.ne_zero
              ((dvd_pow_self p (by decide)).trans (dvd_mul_left (p^3) (h*p^a)))]
            simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 0,show cubicUnitGaussSum (h*p^a*p^3) (p^2)=0 by
            rw [cubicUnitGaussSum_frequency_dvd _ _ (pow_ne_zero _ hp.ne_zero)
              ((pow_dvd_pow p (by omega)).trans (dvd_mul_left (p^3) (h*p^a)))]
            simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 1,
        mul_zero,zero_mul,add_zero]
      rw [unramifiedPrimeDeletedSeries_cube_shift p hp]] at he
  have htail:∑k∈Finset.range (a+2),primeExpansionTerm p s (h*p^a*p^3) (3+k)=
      Ideal.absNorm (Ideal.span {p}) ^3*(Ideal.absNorm (Ideal.span {p}) ^(-s))^3*
        unramifiedCubicGaussSeries s (h*p^a)-
      Ideal.absNorm (Ideal.span {p}) ^2*(Ideal.absNorm (Ideal.span {p}) ^(-s))^3*
        unramifiedPrimeDeletedSeries p s (h*p^a):=by
    simp_rw [show ∀k:ℕ,3+k=k+3 by omega,primeExpansionTerm_cube_shift p hp hprimary]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←hold]
    simp
  grind

end

end

theorem unramifiedGaussResidue_of_initial_relation (h0 h1 h2:Eis) (A B)
    (hA:AnalyticOnNhd ℂ A {s:ℂ|1<s.re ∧ 0<s.im})
    (hB:AnalyticOnNhd ℂ B {s:ℂ|1<s.re ∧ 0<s.im})
    (hAc:ContinuousAt A (4/3)) (hBc:ContinuousAt B (4/3))
    (hrel:∀s,4<s.re→0<s.im→unramifiedCubicGaussSeries s h0=
      A s*unramifiedCubicGaussSeries s h1+B s*unramifiedCubicGaussSeries s h2):
    unramifiedGaussResidue h0=A (4/3)*unramifiedGaussResidue h1+
      B (4/3)*unramifiedGaussResidue h2 :=by
  let T (h:Eis):ℂ→ℂ:=translatedCuspFamily (3*h) oppositeSource 2 3 (by norm_num) (by norm_num)
  let H (h:Eis):ℂ→ℂ:=fun s=>cuspWhittakerHeightFactor s (3*h)
  let D:Set ℂ:={s|1<s.re ∧ 0<s.im}
  let f:ℂ→ℂ:=fun s=>T h0 s*H h1 s*H h2 s
  let g:ℂ→ℂ:=fun s=>A s*T h1 s*H h0 s*H h2 s+B s*T h2 s*H h0 s*H h1 s
  have hT (h:Eis):AnalyticOnNhd ℂ (T h) D:=fun s hs=>
    translatedCuspFamily_analyticAt_nonreal (3*h) oppositeSource 2 3
      (by norm_num) (by norm_num) s hs.1.ne' hs.2.ne'
  have hH (h:Eis):AnalyticOnNhd ℂ (H h) D:=fun s hs=>
    cuspWhittakerHeightFactor_analyticAt (3*h) s hs.1
  have hopen:IsOpen {s:ℂ|4<s.re ∧ 0<s.im}:=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hlimH (h:Eis):Tendsto (H h) (𝓝[≠] (4/3)) (𝓝 (H h _)):=
    (cuspWhittakerHeightFactor_analyticAt (3*h) (4/3) (by norm_num)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  let R (h:Eis):ℂ:=translatedCuspFourier (3*h) oppositeSource cubicEisensteinResidue
  have hlimT (h:Eis):Tendsto (fun s=>(s-4/3)*T h s)
      (𝓝[≠] (4/3)) (𝓝 (R h)):=
    translatedCuspFamily_residue_limit (3*h) oppositeSource 2 3 (by norm_num) (by norm_num)
  have hcross:R h0*H h1 (4/3)*H h2 (4/3)=
      A (4/3)*R h1*H h0 (4/3)*H h2 (4/3)+B (4/3)*R h2*H h0 (4/3)*H h1 (4/3):=by
    apply tendsto_nhds_unique_of_eventuallyEq ((((hlimT h0).mul (hlimH h1)).mul (hlimH h2)).comp upperVertical_tendsto_cubic_punctured) (((((hAc.tendsto.mono_left nhdsWithin_le_nhds).mul (hlimT h1)).mul (hlimH h0)).mul
          (hlimH h2) |>.add ((((hBc.tendsto.mono_left nhdsWithin_le_nhds).mul (hlimT h2)).mul
            (hlimH h0)).mul (hlimH h1))).comp upperVertical_tendsto_cubic_punctured)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    have hc:=((show AnalyticOnNhd ℂ f D by fun_prop).eqOn_of_preconnected_of_eventuallyEq (by fun_prop) (((convex_Ioi 1).linear_preimage Complex.reCLM.toLinearMap).inter
              ((convex_Ioi 0).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected (by norm_num [D]) (show f=ᶠ[𝓝 (5+Complex.I)]g by
            filter_upwards [hopen.mem_nhds (by norm_num)] with s hs
            dsimp only [f,g,T,H]
            rw [translatedCuspFamily_opposite_initial h0 s hs.1 hs.2,
              translatedCuspFamily_opposite_initial h1 s hs.1 hs.2,
              translatedCuspFamily_opposite_initial h2 s hs.1 hs.2,hrel s hs.1 hs.2]
            ring)) (show (4/3:ℂ)+(t:ℂ)*Complex.I∈D by
        constructor
        · norm_num
        · simpa using ht)
    dsimp only [Function.comp_def,f,g] at *
    linear_combination (4/3 +t*Complex.I -4/3)*hc
  change R h0/H h0 _=A _*(R h1/H h1 _)+B _*(R h2/H h2 _)
  have h2ne:H h2 (4/3)≠0:=cuspWhittakerHeightFactor_center_ne_zero (3*h2)
  field_simp [show H h0 _≠0 from cuspWhittakerHeightFactor_center_ne_zero (3*h0),show H h1 (4/3)≠0 from cuspWhittakerHeightFactor_center_ne_zero (3*h1),h2ne]
  linear_combination hcross

section
variable (p : Eis) (hp : Prime p)
include hp

lemma gaussPrimeWeight_analytic (s):
    AnalyticAt ℂ (fun z:ℂ=>(Ideal.absNorm (Ideal.span {p}):ℂ)^(-z)) s :=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  exact Eventually.of_forall fun z=>(differentiableAt_id.neg).const_cpow (Or.inl
    (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))))

lemma gaussPrimeWeight_center:
    Ideal.absNorm (Ideal.span {p}) ^3*
      (Ideal.absNorm (Ideal.span {p}) ^(-(4/3:ℂ)))^3=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹ :=by
  rw [←Complex.cpow_nat_mul,←Complex.cpow_natCast _ 3,←Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr
        (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)))]
  convert Complex.cpow_neg_one (Ideal.absNorm (Ideal.span {p})) using 1 ;ring

theorem unramifiedGaussResidue_prime_recurrence
    (hprimary:lambda^2∣p-1) (h:Eis) (hph:¬p∣h):
    unramifiedGaussResidue (h*p^3)=
      (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*unramifiedGaussResidue h-
      Ideal.absNorm (Ideal.span {p}) ^(-(4/3:ℂ))*primeCubicGauss p hp hprimary 1 h*
        unramifiedGaussResidue (h*p) :=by
  let A:ℂ→ℂ:=fun s=>1+(Ideal.absNorm (Ideal.span {p}):ℂ)^3*
    (Ideal.absNorm (Ideal.span {p}) ^(-s))^3
  let B:ℂ→ℂ:=fun s=>-((Ideal.absNorm (Ideal.span {p}):ℂ)^(-s)*primeCubicGauss p hp hprimary 1 h)
  have hA (s:ℂ):AnalyticAt ℂ A s:=analyticAt_const.add
    (analyticAt_const.mul ((gaussPrimeWeight_analytic p hp s).pow 3))
  have hB (s:ℂ):AnalyticAt ℂ B s:=((gaussPrimeWeight_analytic p hp s).mul analyticAt_const).neg
  have he:=unramifiedGaussResidue_of_initial_relation (h*p^3) h (h*p) A B
    (fun s _=>hA s) (fun s _=>hB s) (hA _).continuousAt (hB _).continuousAt
    (fun s hs _=>by
      have hh:=unramifiedCubicGaussSeries_prime_recurrence p hp hprimary s (by linarith) h hph
      grind)
  dsimp only [A,B] at he
  rw [gaussPrimeWeight_center p hp] at he
  grind

end

section
variable (c d : ℂ) (v : ℝ) (direction : ℂ)

def inverseCuspPath (t)  :=
  (-d/c- t *star direction/(c^2* (v^2+t^2*‖direction‖^2:ℝ)),
    v/(‖c‖^2*(v^2+t^2*‖direction‖^2)))

lemma inverseCuspPath_zero
    (hc : c≠0) (hv : 0<v) :
    inverseCuspPath c d v direction 0=(-d/c,1/(‖c‖^2*v)) := by
  unfold inverseCuspPath
  simp only [Complex.ofReal_zero,zero_pow (by decide : 2≠0),zero_mul,add_zero,zero_div,sub_zero]
  grind

end

theorem inverseCuspPath_hasDerivAt (c d) (v) (direction)
    (hc : c≠0) (hv : 0<v) :
    HasDerivAt (inverseCuspPath c d v direction)
      (- star direction /(c^2* v ^2),0) 0 := by
  have hden : HasDerivAt (fun t=>v^2+t^2*‖direction‖^2) 0 0 := by
    convert (((hasDerivAt_id 0).pow 2).mul_const (‖direction‖^2)).const_add (v^2) using 1 <;> norm_num
  exact (show HasDerivAt (fun t=>-d/c-t*star direction/(c^2*(v^2+t^2*‖direction‖^2:ℝ))) (- star direction /(c^2*(v:ℂ)^2)) 0 by
      convert ((show HasDerivAt (fun t : ℝ=>(t:ℂ)*star direction) (star direction) 0 by simpa using (hasDerivAt_id 0).ofReal_comp.mul_const (star direction)).div (hden.ofReal_comp.const_mul (c^2)) (show c^2*(v^2+(0:ℝ)^2*‖direction‖^2:ℝ)≠0 by simpa using mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv.ne')))).const_sub (-d/c) using 1
      simp only [zero_pow (by decide : 2≠0),zero_mul,add_zero,Complex.ofReal_pow,
        Complex.ofReal_zero,mul_zero,sub_zero]
      field_simp).prodMk (by
      convert (hasDerivAt_const 0 v).div (hden.const_mul (‖c‖^2)) (by positivity) using 1
      simp)

theorem inverseCuspPath_comp_hasDerivAt (c d) (v) (direction)
    (hc : c≠0) (hv : 0<v) (F : ℂ×ℝ→ℂ) (A : ℂ×ℝ →L[ℝ]ℂ)
    (hF : HasFDerivAt F A (-d/c,1/(‖c‖^2*v))) :
    HasDerivAt (fun t=>F (inverseCuspPath c d v direction t))
      (A (- star direction /(c^2* v ^2),0)) 0 := (show HasFDerivAt F A (inverseCuspPath c d v direction 0) by rwa [inverseCuspPath_zero c d v direction hc hv]).comp_hasDerivAt 0 (inverseCuspPath_hasDerivAt c d v direction hc hv)
