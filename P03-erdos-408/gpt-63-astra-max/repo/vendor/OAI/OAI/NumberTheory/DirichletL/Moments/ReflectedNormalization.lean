module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate
public import OAI.NumberTheory.DirichletL.Moments.TwistedReflection
public import OAI.NumberTheory.DirichletL.Moments.ReflectedTruncation

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectedProfileMeasure
open scoped Classical SchwartzMap ContDiff
open MeasureTheory HeckeFamily FourierBridge

theorem row_density_energy {ι : Type*} [Fintype ι]
    (density φ : ι→ℝ→ℂ) (rho w : ℝ→ℝ)
    (hrho : ∀v,0<rho v) (hw : ∀v,0<w v)
    (hpoint : ∀i v,‖density i v‖≤rho v)
    (hint : ∀i,Integrable fun v=>density i v*φ i v)
    (hmeasure : Integrable fun v=>rho v*w v)
    (E : ℝ) (hE : 0≤E)
    (henergy : ∀v,(∑i,‖φ i v‖^2)≤E*w v^2) :
    (∑i,‖∫v : ℝ,density i v*φ i v‖^2)≤E*(∫v : ℝ,rho v*w v)^2 := by
  let B (v : ℝ) : ℂ := (rho v*w v:ℝ)
  let F (i : ι) (v : ℝ) : ℂ := density i v/B v*φ i v
  have hB0 (v : ℝ) : B v≠0 := Complex.ofReal_ne_zero.mpr (mul_pos (hrho v) <| hw v).ne'
  have hBn (v : ℝ) : ‖B v‖=rho v*w v := Complex.norm_of_nonneg (mul_pos (hrho v) <| hw v).le
  have he (i : ι) (v : ℝ) : B v*F i v=density i v*φ i v := by
    dsimp only [F]
    field_simp [hB0 v]
  have hFn (i : ι) (v : ℝ) : ‖F i v‖≤‖φ i v‖/w v := by
    dsimp only [F]
    rw [norm_mul,norm_div,hBn]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hpoint i v) (mul_pos (hrho v) <| hw v).le) <| norm_nonneg _) <| by grind
  have hb (v : ℝ) : (∑i,‖F i v‖^2)≤E := le_trans
      (Finset.sum_le_sum fun i _=>
        pow_le_pow_left₀ (norm_nonneg _) (hFn i v) 2)
      <| le_of_eq_of_le
        (by simp only [div_pow,Finset.sum_div])
        <| div_le_iff₀ (sq_pos_of_pos <| hw v) |>.mpr <| henergy v
  have hh := CompletedGauss.finite_integral_energy_bound B F E hE
    (by simpa only [hBn] using hmeasure) (fun i=>by simpa only [he] using hint i) hb
  simpa only [he,hBn] using hh

def logWindow (V : ℝ→ℂ) (x : ℝ) : ℂ := if 0<x then V <| Real.log x else 0

theorem finite_annular_separation (V F : ℝ→ℂ) (s X : ℝ) (hX : 0<X)
    (density : 𝒮ℂ)
    (hsep : ∀y : ℝ,V y*F (s*Real.exp y)=
      ∫v : ℝ,V y*logPhase v y*density v)
    (η : Character) (S : HeckeIdeals)
    (hS : ∀I∈S,I≠0)
    (hc : ∀I : HeckeIdeal,I≠0 → logWindow V (𝒩 I/X)≠0 → I∈S) :
    HeckeDyadic.polynomial η false (fun x=>logWindow V x*F (s*x)) X 0 0 =
      ∫v : ℝ,density v*HeckeDyadic.polynomial η false (logWindow V) X 0 (2*Real.pi*v) := by
  have hnorm (I : HeckeIdeal) (hI : I∈S) : 0<𝒩 I/X := by
    apply div_pos _ hX
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| hS I hI
  have hi (I : HeckeIdeal) : Integrable fun v : ℝ=>
      density v*(HeckeDyadic.coefficient η false I*logWindow V (𝒩 I/X)*
        logPhase v (Real.log <| 𝒩 I/X)) := by
    have ht := density.integrable (μ:=volume) |>.mul_bdd
      (logPhase_continuous_left <| Real.log <| 𝒩 I/X).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v=>le_of_eq <| logPhase_norm v _) |>.mul_const
        <| HeckeDyadic.coefficient η false I*logWindow V (𝒩 I/X)
    apply ht.congr
    filter_upwards [] with v
    ring
  have hp (v : ℝ) : HeckeDyadic.polynomial η false (logWindow V) X 0 (2*Real.pi*v)=
      (X:ℂ)^(-(1/2:ℂ))*∑I∈S,HeckeDyadic.coefficient η false I*
        logWindow V (𝒩 I/X)*logPhase v (Real.log <| 𝒩 I/X) := by
    rw [HeckeDetectorDyadicBridge.polynomial_eq_finite η false _ X 0 (2*Real.pi*v) S hc]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hm := HeckeDetectorDyadicBridge.norm_phase 𝒩 I X
      (by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| hS I hI) hX 0 v
    simp only [neg_zero,Complex.cpow_zero,one_mul,Complex.zero_re,Complex.zero_im,sub_zero] at hm
    rw [hm]
  rw [HeckeDetectorDyadicBridge.polynomial_eq_finite η false _ X 0 0 S
    fun I hI h=>hc I hI (mul_ne_zero_iff.mp h).1]
  simp only [HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,sub_self,neg_zero,
    Complex.cpow_zero,mul_one]
  simp_rw [hp]
  have he : (fun v : ℝ=>density v*((X:ℂ)^(-(1/2:ℂ))*
      ∑I∈S,HeckeDyadic.coefficient η false I*logWindow V (𝒩 I/X)*
        logPhase v (Real.log <| 𝒩 I/X))) =
      (fun v=>(X:ℂ)^(-(1/2:ℂ))*∑I∈S,density v*(HeckeDyadic.coefficient η false I*
        logWindow V (𝒩 I/X)*logPhase v (Real.log <| 𝒩 I/X))) := by
    funext v
    rw [←Finset.mul_sum]
    ring
  rw [he,integral_const_mul,integral_finsetSum S fun I _=>hi I]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  have hh := hsep <| Real.log <| 𝒩 I/X
  rw [Real.exp_log <| hnorm I hI] at hh
  simp only [logWindow,ite_eq_left <| hnorm I hI]
  rw [hh,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

lemma logWindow_support (V : ℝ→ℂ) (M : ℝ)
    (hV : ∀y,V y≠0 → |y|≤M) :
    Function.support (logWindow V)⊆Set.Icc (Real.exp <| -M) (Real.exp M) := by
  intro x hx
  change logWindow V x≠0 at hx
  by_cases hxp : 0<x
  · have hh := abs_le.mp <| hV _ <| by simpa only [logWindow,ite_eq_left hxp] using hx
    constructor
    · simpa only [Real.exp_log hxp] using Real.exp_le_exp.mpr hh.1
    · simpa only [Real.exp_log hxp] using Real.exp_le_exp.mpr hh.2
  · exact False.elim <| hx <| by simp only [logWindow,ite_eq_right hxp]

theorem plain_annular_separation (V F : ℝ→ℂ) (M s X : ℝ) (hX : 0<X)
    (hV : ∀y,V y≠0 → |y|≤M) (density : 𝒮ℂ)
    (hsep : ∀y : ℝ,V y*F (s*Real.exp y)=
      ∫v : ℝ,V y*logPhase v y*density v) (η : Character) :
    HeckeDyadic.polynomial η false (fun x=>logWindow V x*F (s*x)) X 0 0 =
      ∫v : ℝ,density v*HeckeDyadic.polynomial η false (logWindow V) X 0 (2*Real.pi*v) := by
  let S := HeckeInverseAmplification.scaleSupport (Real.log X) <| Real.exp M
  have hs : ∀I∈S,I≠0 := by
    intro I hI
    have hi := ConcretePrimeRowBridge.mem_idealsUpTo.mp hI |>.1
    intro hz
    subst I
    simp at hi
  have hc : ∀I : HeckeIdeal,I≠0 → logWindow V (𝒩 I/X)≠0 → I∈S := by
    simpa only [Real.exp_log hX] using (HeckeInverseAmplification.scaleSupport_cover (logWindow V)
      (Real.exp <| -M) (Real.exp M) (Real.log X) (Real.log X) (Real.exp_pos M).le
      (logWindow_support V M hV) le_rfl)
  apply finite_annular_separation <;> assumption

end OAI.SevenEighths.CenteredMomentReflectedProfileMeasure

namespace OAI.SevenEighths.CenteredMomentReflectedPairEnergy
open scoped Classical SchwartzMap ContDiff
open MeasureTheory HeckeFamily FourierBridge CenteredMomentReflectedProfileMeasure

variable (V : ℝ→ℂ) (M X : ℝ) (hX : 0<X) (hV : ∀y,V y≠0 → |y|≤M) (η : Character)
include hX hV

lemma plain_frequency_control :
    Continuous (fun v : ℝ=>HeckeDyadic.polynomial η false (logWindow V) X 0 <| 2*Real.pi*v) ∧
    ∃K : ℝ,∀v : ℝ,‖HeckeDyadic.polynomial η false (logWindow V) X 0 <| 2*Real.pi*v‖≤K := by
  let S := HeckeInverseAmplification.scaleSupport (Real.log X) <| Real.exp M
  have hs : ∀I∈S,I≠0 := by
    intro I hI
    have hi := ConcretePrimeRowBridge.mem_idealsUpTo.mp hI |>.1
    intro hz
    subst I
    simp at hi
  have hc : ∀I : HeckeIdeal,I≠0 → logWindow V (𝒩 I/X)≠0 → I∈S := by
    simpa only [Real.exp_log hX] using (HeckeInverseAmplification.scaleSupport_cover (logWindow V)
      (Real.exp <| -M) (Real.exp M) (Real.log X) (Real.log X) (Real.exp_pos M).le
      (logWindow_support V M hV) le_rfl)
  have he (v : ℝ) : HeckeDyadic.polynomial η false (logWindow V) X 0 (2*Real.pi*v)=
      (X:ℂ)^(-(1/2:ℂ))*∑I∈S,HeckeDyadic.coefficient η false I*
        logWindow V (𝒩 I/X)*logPhase v (Real.log <| 𝒩 I/X) := by
    rw [HeckeDetectorDyadicBridge.polynomial_eq_finite η false _ X 0 (2*Real.pi*v) S hc]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hm := HeckeDetectorDyadicBridge.norm_phase 𝒩 I X
      (by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| hs I hI) hX 0 v
    simp only [neg_zero,Complex.cpow_zero,one_mul,Complex.zero_re,Complex.zero_im,sub_zero] at hm
    rw [hm]
  constructor
  · simp_rw [he]
    exact continuous_const.mul <| continuous_finsetSum S fun I _=>
      continuous_const.mul <| logPhase_continuous_left _
  · refine ⟨‖(X:ℂ)^(-(1/2:ℂ))‖*∑I∈S,
      ‖HeckeDyadic.coefficient η false I*logWindow V (𝒩 I/X)‖,?_⟩
    intro v
    rw [he,norm_mul]
    apply mul_le_mul_of_nonneg_left _ <| norm_nonneg _
    apply norm_sum_le _ _ |>.trans
    apply Finset.sum_le_sum
    intro I hI
    rw [norm_mul,logPhase_norm,mul_one]

lemma plain_density_integrable (density : 𝒮ℂ) :
    Integrable fun v : ℝ=>density v*HeckeDyadic.polynomial η false (logWindow V) X 0 (2*Real.pi*v) := by
  obtain ⟨hc,K,hK⟩ := plain_frequency_control V M X hX hV η
  exact density.integrable (μ:=volume) |>.mul_bdd hc.aestronglyMeasurable
    <| Filter.Eventually.of_forall hK

end OAI.SevenEighths.CenteredMomentReflectedPairEnergy

namespace OAI.SevenEighths.CenteredMomentReflectedUniformPair
open scoped Classical SchwartzMap ContDiff
open MeasureTheory EisensteinSchwartzPoisson CenteredMomentReflectedProfileMeasure

def heightScale (A n : ℕ) (s t : ℝ) : ℝ := (1+s)^A/(1+‖t‖)^n

def normalizedReflected (V W : ℝ→ℂ) (A n : ℕ) (s t x : ℝ) : ℂ :=
  logWindow V x*((heightScale A n s t:ℝ):ℂ)*
    paperRadialFourier (CompletedHeight.normTwistedSource W t) (s*x)

def envelope (C : ℝ) (J : ℕ) (v : ℝ) : ℝ := C/(1+v^2)/(1+‖v‖)^J

lemma heightScale_pos (A n : ℕ) (s t : ℝ) (hs : 0<s) : 0<heightScale A n s t := by
  unfold heightScale
  positivity

section
variable (C : ℝ)

lemma envelope_pos (hC : 0<C) (J : ℕ) (v : ℝ) : 0<envelope C J v := by
  unfold envelope
  positivity

variable (J : ℕ)

lemma envelope_weight (v : ℝ) :
    envelope C J v*(1+‖v‖)^J=C/(1+v^2) := by
  unfold envelope
  field_simp

lemma envelope_integrable :
    Integrable fun v : ℝ=>envelope C J v*(1+‖v‖)^J := by
  simp_rw [envelope_weight,div_eq_mul_inv]
  exact integrable_inv_one_add_sq.const_mul C

lemma envelope_integral :
    (∫v : ℝ,envelope C J v*(1+‖v‖)^J)=C*Real.pi := by
  simp_rw [envelope_weight,div_eq_mul_inv]
  rw [integral_const_mul,integral_univ_inv_one_add_sq]

end

lemma normalized_density_bound (A n J : ℕ) (s t C : ℝ) (hs : 0<s)
    (b : 𝒮ℂ)
    (hp : ∀v : ℝ,(1+s)^A*(1+‖v‖)^(J+2)*‖b v‖≤C*(1+‖t‖)^n) :
    ∀v : ℝ,‖(((heightScale A n s t:ℝ):ℂ) • b) v‖≤envelope C J v := by
  intro v
  have ht : 0<(1+‖t‖)^n := by positivity
  have hv : 0<(1+‖v‖)^J := by positivity
  have hh : (1+‖v‖)^2*((1+‖v‖)^J*‖(((heightScale A n s t:ℝ):ℂ) • b) v‖)≤C := by
    rw [smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (heightScale_pos A n s t hs).le]
    unfold heightScale
    convert (div_le_iff₀ ht |>.mpr <| hp v) using 1 ; rw [pow_add] ; ring
  have hb := CubicReflectionKernel.weighted_two_to_cauchy (by positivity) v hh
  apply le_div_iff₀ hv |>.mpr
  linarith

end OAI.SevenEighths.CenteredMomentReflectedUniformPair

namespace OAI.SevenEighths.CenteredMomentOneReflectionEnergy
open scoped Classical ContDiff ComplexConjugate
open HeckeFamily CenteredMomentComparisonReflection

lemma polynomial_inverse_plain (χ : Character) (W : ℝ→ℂ) (X : ℝ) (hX : 0<X) :
    HeckeDyadic.polynomial χ.inverse false W X 0 0=
      conj (HeckeDyadic.polynomial χ false (fun x=>conj <| W x) X 0 0) := by
  rw [polynomial_plain _ _ _ hX,polynomial_plain _ _ _ hX,map_mul,map_inv₀,
    Complex.conj_ofReal,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro I
  rw [map_mul,idealCoeff_inverse_conj,Complex.conj_conj]

end OAI.SevenEighths.CenteredMomentOneReflectionEnergy

namespace OAI.SevenEighths.CenteredMomentReflectedNormalization
open scoped Classical ContDiff
open HeckeFamily CenteredMomentReflectedUniformPair CenteredMomentSectorLocalization
open EisensteinSchwartzPoisson

lemma actual_log_window :
    CenteredMomentReflectedProfileMeasure.logWindow CenteredMomentReflectedAnnuli.logWindow=
      (fun x : ℝ=>(annulus x:ℂ)) := by
  funext x
  unfold CenteredMomentReflectedProfileMeasure.logWindow CenteredMomentReflectedAnnuli.logWindow
  split_ifs with hx
  · rw [Real.exp_log hx]
  · rw [annulus_zero_low x <| by linarith]
    rfl

lemma polynomial_const (χ : Character) (W : ℝ→ℂ) (X : ℝ) (c : ℂ) :
    HeckeDyadic.polynomial χ false (c*W ·) X 0 0=
      c*HeckeDyadic.polynomial χ false W X 0 0 := by
  unfold HeckeDyadic.polynomial
  have he (I : HeckeDyadic.NonzeroIdeal) :
      HeckeDyadic.summand χ false (c*W ·) X 0 0 I=
        c*HeckeDyadic.summand χ false W X 0 0 I := by
    unfold HeckeDyadic.summand
    ring
  simp_rw [he,tsum_mul_left]
  ring

variable (χ : Character) (W : ℝ→ℂ) (B n : ℕ)

lemma normalized_profile_actual (s t x : ℝ) :
    normalizedReflected CenteredMomentReflectedAnnuli.logWindow W B n s t x=
      (heightScale B n s t:ℂ)*CenteredMomentReflectedAnnuli.annularProfile
        (paperRadialFourier <| CompletedHeight.normTwistedSource W t) s x := by
  unfold normalizedReflected
  rw [actual_log_window]
  unfold CenteredMomentReflectedAnnuli.annularProfile
  ring

theorem actual_annular_normalization (k : ℤ) (t Y : ℝ) :
    (Real.sqrt <| dyadicScale k:ℂ)*HeckeDyadic.polynomial χ false
      (CenteredMomentReflectedAnnuli.annularProfile
        (paperRadialFourier <| CompletedHeight.normTwistedSource W t) <| dyadicScale k)
      (dyadicScale k*Y) 0 0=
      (((1+‖t‖)^n:ℝ):ℂ)*(CenteredMomentReflectedAnnuli.annularMass B k:ℂ)*
        HeckeDyadic.polynomial χ false
          (normalizedReflected CenteredMomentReflectedAnnuli.logWindow W B n (dyadicScale k) t)
          (dyadicScale k*Y) 0 0 := by
  rw [funext <| normalized_profile_actual W B n (dyadicScale k) t,polynomial_const]
  have hh : (1+‖t‖)^n*CenteredMomentReflectedAnnuli.annularMass B k*
      heightScale B n (dyadicScale k) t=Real.sqrt (dyadicScale k) := by
    unfold CenteredMomentReflectedAnnuli.annularMass heightScale
    have ht : (1+‖t‖)^n≠0 := ne_of_gt <| by positivity
    have hs : (1+dyadicScale k)^B≠0 := ne_of_gt <| by have := dyadicScale_pos k;positivity
    field_simp
  have hc : (((1+‖t‖)^n:ℝ):ℂ)*(CenteredMomentReflectedAnnuli.annularMass B k:ℂ)*
      (heightScale B n (dyadicScale k) t:ℂ)=(Real.sqrt <| dyadicScale k:ℂ) := by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,hh]
  grind

end OAI.SevenEighths.CenteredMomentReflectedNormalization
