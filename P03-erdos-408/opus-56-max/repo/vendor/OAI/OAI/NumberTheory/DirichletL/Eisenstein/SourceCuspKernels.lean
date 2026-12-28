module

public import OAI.NumberTheory.DirichletL.Eisenstein.RamifiedValuation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ShortDraftLatticeCount ConcreteTraceCRT Ideal Set

open scoped Classical ContDiff

namespace CubicEisenstein

section

open EisensteinCuspModThree

section
variable (j : Fin 3)

def sourceCuspCoefficients  :=
  ![sourceBesselCoefficients,ramifiedBesselCoefficients false,ramifiedBesselCoefficients true] j

def sourceCuspScale : ℝ := ![1,3,3] j

def sourceCuspBesselConstant  := ![3*Real.pi *constantArithmeticResidue,0,0] j

lemma sourceCuspScale_pos : 0<sourceCuspScale j := by
  fin_cases j <;> norm_num [sourceCuspScale]

end

lemma ramifiedSource_scaled_fullFunction (side : Bool) (v : ℝ) (hv : 0<v) (z : ℂ) :
    ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint z v hv)=
      (ramifiedBesselCoefficients side).fullFunction 0
        (upperPoint (z/3) (v/3) (by positivity)) := by
  rw [ramifiedSource_eq_series]
  simp only [SubexponentialBesselCoefficients.fullFunction,zero_mul,zero_add,
    SubexponentialBesselCoefficients.function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]

variable (j : Fin 3)

theorem sourceCusp_bessel_expansion (v) (hv : 0<v) (z) :
    cubicSourceResidualFunction (integralComplexMatrix (cuspRepresentative j) • upperPoint z v hv)=
      (sourceCuspCoefficients j).fullFunction (sourceCuspBesselConstant j)
        (upperPoint (z/ sourceCuspScale j) (v/sourceCuspScale j)
          (div_pos hv (sourceCuspScale_pos j))) := by
  fin_cases j
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      lowerCuspMatrix_zero,sourceBesselFunction] using congrFun cubicSourceResidualFunction_eq_bessel (upperPoint z v hv)
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      ramifiedSourceFunction,ramifiedCuspRoot,ramifiedOmegaUnit_val] using
      ramifiedSource_scaled_fullFunction false v hv z
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      ramifiedSourceFunction,ramifiedCuspRoot,ramifiedOmegaUnit_val] using
      ramifiedSource_scaled_fullFunction true v hv z

variable (z : ℂ) (v : ℝ)

def sourceCuspZTerm (h : Eis)  :=
  (sourceCuspCoefficients j).scaledConjugateZTerm (sourceCuspScale j) v z h

lemma sourceCuspZTerm_zero : sourceCuspZTerm j z v 0=0 :=
  (sourceCuspCoefficients j).scaledConjugateZTerm_zero _ _ _

end

def sourceCuspRadialLength (h : Eis)  := if h=0 then 1 else ‖eisEmbedding h‖^2

section
variable (j : Fin 3)

def sourceCuspRadialScale  := thetaBesselScale/sourceCuspScale j

def sourceCuspRadialBaseCoefficient (h : Eis)  :=
  -2*Real.pi*Complex.I*cuspFrequency h *star ((sourceCuspCoefficients j).value h)/
    (sourceCuspScale j ^2* sourceCuspRadialLength h)

def sourceCuspRadialCoefficient (z) (h : Eis)  :=
  sourceCuspRadialBaseCoefficient j h*
    ShortDraftTrace.breveE (-cuspFrequency h*(z/ sourceCuspScale j))

end

lemma sourceCuspRadialLength_pos (h : Eis) : 0<sourceCuspRadialLength h := by
  by_cases hh:h=0
  · simp only [sourceCuspRadialLength,ite_eq_left hh,zero_lt_one]
  · rw [sourceCuspRadialLength,ite_eq_right hh]
    exact sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hh))

variable (j : Fin 3)

lemma sourceCuspRadialScale_pos : 0<sourceCuspRadialScale j :=
  div_pos thetaBesselScale_pos (sourceCuspScale_pos j)

variable (z : ℂ)

lemma sourceCuspRadialCoefficient_norm (h : Eis) :
    ‖sourceCuspRadialCoefficient j z h‖=‖sourceCuspRadialBaseCoefficient j h‖ := by
  rw [sourceCuspRadialCoefficient,norm_mul,breveE_norm,mul_one]

lemma sourceCuspRadialCoefficient_zero :
    sourceCuspRadialCoefficient j z 0=0 := by
  simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,cuspFrequency,
    map_zero,zero_div,mul_zero,zero_mul]

theorem sourceCuspZFamily_eq_radialBesselProfile (v) (hv : 0<v) :
    sourceCuspZFamily j z v=
      radialBesselProfile sourceCuspRadialLength (sourceCuspRadialCoefficient j z) (sourceCuspRadialScale j) v := by
  rw [show sourceCuspZFamily j z v=∑'h:Eis,sourceCuspZTerm j z v h by
      rw [sourceCuspZFamily,cuspZProfile_positive _ _ _ hv, show (fun w=>cubicSourceConjugateFunction (integralComplexMatrix (OAI.EisensteinCuspModThree.cuspRepresentative j) • upperPoint w v hv))= fun w=>star ((sourceCuspCoefficients j).fullFunction (sourceCuspBesselConstant j) (upperPoint (w/ sourceCuspScale j) (v/sourceCuspScale j) (div_pos hv (sourceCuspScale_pos j)))) by
          funext w
          exact congrArg star (sourceCusp_bessel_expansion j v hv w)]
      exact (sourceCuspCoefficients j).scaledConjugate_wirtingerZ (sourceCuspBesselConstant j)
        (sourceCuspScale j) (sourceCuspScale_pos j) v hv z]
  exact tsum_congr (by
      intro h
      by_cases hh:h=0
      · subst h
        rw [sourceCuspZTerm_zero,sourceCuspRadialCoefficient_zero]
        ring
      · rw [show sourceCuspZTerm j z v h= -2*Real.pi*Complex.I*cuspFrequency h/(sourceCuspScale j:ℂ) * star ((sourceCuspCoefficients j).value h)*((v/sourceCuspScale j:ℝ):ℂ)* schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*(v/sourceCuspScale j))* ShortDraftTrace.breveE (-cuspFrequency h*(z/(sourceCuspScale j:ℂ))) from (sourceCuspCoefficients j).scaledConjugateZTerm_bessel _ (sourceCuspScale_pos j) v hv z h hh, show ‖cuspFrequency h‖=thetaBesselScale*Real.sqrt (sourceCuspRadialLength h) by
          rw [cuspFrequency_eq_thetaFrequencyScale,norm_mul,sourceCuspRadialLength,ite_eq_right hh,
            Real.sqrt_sq (norm_nonneg _)]
          rfl, show 4*Real.pi*(thetaBesselScale*Real.sqrt (sourceCuspRadialLength h))*(v/sourceCuspScale j)= 4*Real.pi*sourceCuspRadialScale j*Real.sqrt (sourceCuspRadialLength h)*v by
            unfold sourceCuspRadialScale
            ring]
        have hs0 : (sourceCuspScale j:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sourceCuspScale_pos j).ne'
        have hl0 : (sourceCuspRadialLength h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sourceCuspRadialLength_pos h).ne'
        simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,Complex.ofReal_div]
        grind)

end CubicEisenstein

namespace CompletedGauss

lemma positive_nat_pow_cpow (x:ℝ) (hx:0≤x) (n) (s:ℂ) :
    (x^n:ℝ) ^s=((x:ℂ)^s)^n := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [pow_succ,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (pow_nonneg hx n) hx,
        hn,pow_succ]

lemma positive_reflection_powers (Q u d X r:ℝ)
    (hQ:0<Q) (hu:0<u) (hd:0<d) (hX:0<X) (hr:0<r) (w:ℂ) :
    (Q:ℂ)^(1+2*w)*(u:ℂ)^(2-2*w)*(2:ℂ)^(4*w)/(d:ℂ)^(2+2*w)*
      (X:ℂ)^(-w)*(r:ℂ)^(-w)=
      ((Q*(u/d)^2:ℝ):ℂ)*((u^2*d^2*X*r/(16*Q^2):ℝ):ℂ)^(-w) := by
  have hQ0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hu0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hd0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hQp:(Q:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hQ0)
  have hup:(u:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hu0)
  have hdp:(d:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl hd0)
  have hXp:(X:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  have hrp:(r:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
  have h2p:(2:ℂ)^w≠0:=by simp
  have h16:((16:ℝ):ℂ)^w=(2^w)^4 := by
    have hh:=positive_nat_pow_cpow 2 (by norm_num) 4 w
    norm_num only [show 2^4=16 by norm_num] at hh
    exact hh
  rw [Complex.cpow_add _ _ hQ0,Complex.cpow_one,
    Complex.cpow_sub _ _ hu0,Complex.cpow_add _ _ hd0]
  simp only [Complex.cpow_ofNat_mul,Complex.cpow_ofNat]
  rw [Complex.cpow_neg,Complex.cpow_neg,Complex.cpow_neg,show ((u^2*d^2*X*r/(16*Q^2):ℝ):ℂ)^w= ((u:ℂ)^w)^2*((d:ℂ)^w)^2*(X:ℂ)^w*(r:ℂ)^w / (((2:ℂ)^w)^4*((Q:ℂ)^w)^2) by
      rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity)]
      rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hr.le,
        Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hX.le,
        Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
        Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
      grind [positive_nat_pow_cpow]]
  push_cast
  field_simp

theorem bessel_reflection_scale (q d Q X r:ℝ)
    (hq:0<q) (hd:0<d) (hQ:0<Q) (hX:0<X) (hr:0<r) (w) :
    Q ^(2-2*(1/2-w))*besselReflectionFactor q d (1/2-w)*
      X ^(-w)* r ^(-w)=
      (Q*(q/d)^2:ℝ) *
        (CubicReflectionKernel.paperScale*(27*q^2*d^2*X*r/Q^2):ℝ) ^(-w) := by
  have he:=positive_reflection_powers Q (4*Real.pi*q) (4*Real.pi*d) X r
    hQ (by positivity) (by positivity) hX hr w
  rw [show Q*(4*Real.pi*q /(4*Real.pi*d))^2=Q*(q/d)^2 by field_simp,show (4*Real.pi*q)^2*(4*Real.pi*d)^2*X*r/(16*Q^2)= CubicReflectionKernel.paperScale*(27*q^2*d^2*X*r/Q^2) by
      unfold CubicReflectionKernel.paperScale
      ring] at he
  unfold besselReflectionFactor
  grind

open CubicEisenstein CubicReflectionKernel

lemma besselSmoothingIntegrand_reflected_kernel_line {α:Type*} [Countable α]
    (F) (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (q d Q) (hq:0<q) (hd:0<d) (hQ:0<Q) (A)
    (hreflect:∀v:ℝ,0<v→F v=A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable (fun i=>‖a i‖* r i ^(-(3/2:ℝ))))
    (V) (X) (hX:0<X) (t:ℝ) :
    besselSmoothingIntegrand F q V X (-1 + -t *Complex.I)=
      A* (Q*(q/d)^2:ℝ) *
        ((∑'i,a i* r i ^(-(3/2 +t*Complex.I)))*
          ((paperScale*(27*q^2*d^2*X/Q^2):ℝ) ^(-(3/2 +t*Complex.I))*
            mellinEulerData V 0 (3/2 +t*Complex.I))) := by
  let s:ℂ:=(-1:ℂ)+ -t *Complex.I
  let w:ℂ:= 3/2 +t*Complex.I
  have hs:s.re-1/2=-(3/2):=by dsimp [s];norm_num
  have hp:=bessel_reflection_scale q d Q X 1 hq hd hQ hX (by norm_num) w
  simp only [show 1/2-w=s by ring,Complex.ofReal_one,Complex.one_cpow,mul_one] at hp
  have he:=continuedBesselDirichlet_reflection F r hr a q d Q hd hQ A hreflect s (by linarith) (by grind)
  change besselSmoothingIntegrand F q V X s=_
  rw [besselSmoothingIntegrand,he,show 1/2-s=w by ring,show s-1/2=-w by ring]
  change _= A*(Q*(q/d)^2:ℝ) *
    ((∑'i,a i* r i ^(-w))*
      ((paperScale*(27*q^2*d^2*X/Q^2):ℝ)^(-w)*mellinEulerData V 0 w))
  rw [mellinEulerData,pow_zero,one_mul,mellinData]
  grind

end CompletedGauss

namespace CompletedGauss

open CubicEisenstein CubicReflectionKernel

variable {α : Type*}

theorem besselSmoothingIntegral_reflected_kernel [Countable α]
    (F) (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (q d Q) (hq:0<q) (hd:0<d) (hQ:0<Q) (A)
    (hreflect:∀v:ℝ,0<v→F v=A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable (fun i=>‖a i‖* r i ^(-(3/2:ℝ))))
    (V) (v0 v1) (hv0:0<v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (X) (hX:0<X) :
    1/(2*Real.pi) *∫t:ℝ,besselSmoothingIntegrand F q V X (-1 +t*Complex.I)=
      A* Q * (q/d:ℝ) ^2 *
        ∑'i,a i*paperKernel V (27*q^2*d^2*X*r i/Q^2) := by
  let c:ℝ:=27*q^2*d^2*X/Q^2
  have hc:0<c:=by positivity
  let M:ℝ→ℂ:=fun t=>(∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
    (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
      mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I))
  have hk:=show ∑'i,a i*paperKernel V (c*r i) =(1/(2*Real.pi):ℂ)*∫t:ℝ, (∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))* (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))* mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I)) by
      let M:ℝ→ℂ:=fun t=>((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
        mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I)
      have hM:Integrable M:=by
        simpa only [M,inverseMellinIntegrand,Complex.ofReal_div,Complex.ofReal_ofNat] using
          inverseMellinIntegrand_vertical_integrable V v0 v1 hv0 hVs hV 2 0 (3/2)
            (by norm_num) (paperScale*c) (mul_pos paperScale_pos hc)
      have hi (i:α) : a i*paperKernel V (c*r i)=(1/(2*Real.pi):ℂ)*∫t:ℝ,
          a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I))*M t := by
        rw [show paperKernel V (c * r i)=(1/(2*Real.pi):ℂ)*∫t:ℝ, ((paperScale*(c * r i):ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))* mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I) by
            have he:=mellinInv_euler_shift V v0 v1 hv0 hVs hV 2 0 (3/2) (by norm_num)
              (paperScale*(c * r i)) (mul_pos paperScale_pos (mul_pos hc (hr i)))
            rw [show mellinInv 0 (mellinEulerData V 0) (paperScale*(c * r i))=paperKernel V (c * r i) by
                rw [show mellinEulerData V 0= fun s=>mellin V (-s)*gammaMultiplier s by
                    funext s
                    simp only [mellinEulerData,pow_zero,one_mul,mellinData]]
                rfl] at he
            simpa only [mellinInv,smul_eq_mul,Complex.real_smul,Complex.ofReal_div,
              Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] using he]
        rw [←mul_assoc,mul_comm (a i),mul_assoc,←integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        rw [show paperScale*(c*r i)= paperScale*c *r i by ring,
          Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (mul_pos paperScale_pos hc).le (hr i).le]
        ring
      simp_rw [hi]
      rw [tsum_mul_left]
      congr 1
      simpa only [M,Complex.ofReal_div,Complex.ofReal_ofNat] using
        weighted_vertical_sum_integral r hr a (3/2) has M hM
  have hpoint (t:ℝ) :
      besselSmoothingIntegrand F q V X ((-1:ℂ)+ -t *Complex.I)=
        A*((Q*(q/d)^2:ℝ):ℂ) *M t :=
    besselSmoothingIntegrand_reflected_kernel_line F
      r hr a q d Q hq hd hQ A hreflect has V X hX t
  calc
    _= 1/(2*Real.pi) *∫t:ℝ,
        besselSmoothingIntegrand F q V X ((-1:ℂ)+ -t *Complex.I):=by
      congr 1
      simpa only [Complex.ofReal_neg] using
        (integral_neg_eq_self (fun t:ℝ=>
          besselSmoothingIntegrand F q V X (-1 +t*Complex.I)) volume).symm
    _= A*((Q*(q/d)^2:ℝ):ℂ) *((1/(2*Real.pi):ℂ)*∫t:ℝ,M t):=by
      simp_rw [hpoint]
      rw [integral_const_mul]
      ring
    _= A*((Q*(q/d)^2:ℝ):ℂ) * ∑'i,a i*paperKernel V (c*r i) :=by grind
    _=_:=by
      push_cast
      congr 1
      · ring
      · apply tsum_congr
        grind

theorem paperKernel_weighted_norm_summable
    (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (has:Summable (fun i=>‖a i‖* r i ^(-(3/2:ℝ))))
    (V) (v0 v1) (hv0:0<v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (c) (hc:0<c) : Summable (fun i=>‖a i*paperKernel V (c*r i)‖) := by
  obtain ⟨C,hC,hb⟩:=show ∃C:ℝ,0<C ∧ ∀x:ℝ,0<x→‖paperKernel V x‖≤C*(paperScale*x)^(-(3/2:ℝ)) by
      obtain ⟨C,hC,hb⟩:=mellinInv_euler_line_bound V v0 v1 hv0 hVs hV 2 0
      refine ⟨C,hC,?_⟩
      intro x hx
      have he:=mellinInv_euler_shift V v0 v1 hv0 hVs hV 2 0 (3/2) (by norm_num)
        (paperScale*x) (mul_pos paperScale_pos hx)
      rw [show mellinInv 0 (mellinEulerData V 0) (paperScale*x)=paperKernel V x by
          rw [show mellinEulerData V 0= fun s=>mellin V (-s)*gammaMultiplier s by
              funext s
              simp only [mellinEulerData,pow_zero,one_mul,mellinData]]
          rfl] at he
      rw [he]
      exact hb _ (by norm_num) _ (mul_pos paperScale_pos hx)
  apply (has.mul_left (C*(paperScale*c)^(-(3/2:ℝ)))).of_nonneg_of_le (fun i=>norm_nonneg _)
  intro i
  rw [norm_mul]
  calc
    _≤_:=
      mul_le_mul_of_nonneg_left (hb _ (mul_pos hc (hr i))) (norm_nonneg _)
    _= C*(paperScale*c)^(-(3/2:ℝ)) *(‖a i‖* r i ^(-(3/2:ℝ))):=by
      rw [show paperScale*(c*r i)= paperScale*c *r i by ring,
        Real.mul_rpow (mul_pos paperScale_pos hc).le (hr i).le]
      ring
