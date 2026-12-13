module

public import OAI.NumberTheory.DirichletL.Detector.GaussianDecomposition
public import OAI.NumberTheory.DirichletL.Detector.LowCompletion
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical ContDiff Topology

def gaussianLog (z : ℂ) : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)*(Real.pi:ℂ)^(1/2:ℂ)*Complex.exp (-Complex.log z^2/4)

lemma gaussianLog_ofReal (y : ℝ) : gaussianLog (y:ℂ)=gaussianMellinProfile y := rfl

lemma gaussianLog_analytic (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ gaussianLog z := by
  have hl := analyticAt_clog <| Complex.mem_slitPlane_iff.mpr <| Or.inl hz
  exact analyticAt_const.mul (((hl.pow 2).neg.div_const (c:=4)).cexp)

lemma gaussianLog_scaled_analytic (r : ℝ) (hr : 0<r) (z : ℂ) (hz : 0<z.re) :
    AnalyticAt ℂ (fun w : ℂ=>gaussianLog <| (r:ℂ)*w) z := by
  exact gaussianLog_analytic _ (by simpa using mul_pos hr hz) |>.comp <| analyticAt_const.mul analyticAt_id

section
variable (y : ℝ)

def gaussianFixedWindow : ℂ := gaussianAnnulus y/(Real.sqrt y:ℂ)

lemma gaussianFixedWindow_small (hy : y≤1/2) : gaussianFixedWindow y=0 := by
  simp only [gaussianFixedWindow,gaussianAnnulus_small y hy,zero_div]

lemma gaussianFixedWindow_large (hy : 2≤y) : gaussianFixedWindow y=0 := by
  simp only [gaussianFixedWindow,gaussianAnnulus_large y hy,zero_div]

end

lemma gaussianFixedWindow_compact : HasCompactSupport gaussianFixedWindow := by
  apply HasCompactSupport.of_support_subset_isCompact <| isCompact_Icc (a:=(1/2:ℝ)) (b:=2)
  intro y hy
  constructor
  · by_contra h; exact hy <| gaussianFixedWindow_small y <| le_of_lt <| lt_of_not_ge h
  · by_contra h; exact hy <| gaussianFixedWindow_large y <| le_of_lt <| lt_of_not_ge h

lemma gaussianFixedWindow_contDiff : ContDiff ℝ ∞ gaussianFixedWindow := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0<y
  · exact gaussianAnnulus_contDiff.contDiffAt.mul <| Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_sqrt hy.ne') |>.fun_inv <| Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show y<(1/2:ℝ) by linarith)] with x hx
    exact gaussianFixedWindow_small x hx.le

lemma gaussianProfile_scaled_smooth (r : ℝ) (hr : 0<r) (y : ℝ) (hy : 0<y) :
    ContDiffAt ℝ ∞ (fun x : ℝ=>gaussianMellinProfile <| r*x) y := by
  have hf : ContDiffAt ℂ ∞ (fun z : ℂ=>gaussianLog <| (r:ℂ)*z) (y:ℂ) :=
    gaussianLog_scaled_analytic r hr (y:ℂ) hy |>.contDiffAt
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,←Complex.ofReal_mul,gaussianLog_ofReal] using (hf.restrict_scalars ℝ |>.comp y Complex.ofRealCLM.contDiff.contDiffAt)

lemma gaussianDyadicProfile_factor (Z : ℝ) (j : ℕ) :
    gaussianDyadicProfile Z j=(fun y : ℝ=>gaussianFixedWindow y*
      gaussianMellinProfile ((2:ℝ)^j/Z*y)) := by
  funext y
  unfold gaussianDyadicProfile gaussianFixedWindow
  ring

section
variable (R : ℝ)

def gaussianFlow (z : ℂ) : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)*(Real.pi:ℂ)^(1/2:ℂ)*
    Complex.exp (-((Real.log R:ℂ)+z)^2/4)

lemma gaussianFlow_analytic (z : ℂ) : AnalyticAt ℂ (gaussianFlow R) z := by
  unfold gaussianFlow
  fun_prop

lemma gaussianFlow_real (hR : 0<R) (s : ℝ) :
    gaussianFlow R (s:ℂ)=gaussianMellinProfile (R*Real.exp s) := by
  unfold gaussianFlow gaussianMellinProfile
  rw [←Complex.ofReal_log (mul_pos hR <| Real.exp_pos _).le,Real.log_mul hR.ne' (Real.exp_pos _).ne',Real.log_exp,
    Complex.ofReal_add]

end

lemma iteratedDeriv_restrict_real (f : ℂ→ℂ)
    (hf : ∀x : ℝ,AnalyticAt ℂ f (x:ℂ)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ=>f (y:ℂ)) x=iteratedDeriv n f (x:ℂ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    rw [show deriv (fun y : ℝ=>f (y:ℂ))=(fun y : ℝ=>deriv f (y:ℂ)) by
      funext y
      exact hf y |>.differentiableAt.hasDerivAt.comp_ofReal.deriv]
    exact ih (deriv f) fun y=>hf y |>.deriv

lemma gaussianFlow_disk_bound (a L : ℝ) (_hL : 0≤L) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→∀y : ℝ,|y|≤L→
      ∀z∈Metric.closedBall (y:ℂ) 1,‖gaussianFlow R z‖≤C*R^(-a) := by
  let c := ‖((1/(2*Real.pi):ℝ):ℂ)*(Real.pi:ℂ)^(1/2:ℂ)‖
  let B := Real.exp <| a^2+1/4+|a| *(L+1)
  have hc : 0≤c := norm_nonneg _
  have hB : 0<B := Real.exp_pos _
  refine ⟨(c+1)*B,by positivity,?_⟩
  intro R hR y hy z hz
  have hd : ‖z-(y:ℂ)‖≤1 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have hzr := Complex.abs_re_le_norm (z-(y:ℂ)) |>.trans hd
  have hzi := Complex.abs_im_le_norm (z-(y:ℂ)) |>.trans hd
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hzr hzi
  have hre : |z.re|≤L+1 := by
    have h := abs_add_le (z.re-y) y
    rw [show z.re-y+y=z.re by ring] at h
    linarith
  have hsq : z.im^2≤1 := by nlinarith [(abs_le.mp hzi).1,(abs_le.mp hzi).2]
  have hmul : -(a*z.re)≤|a| *(L+1) := le_trans (neg_le_abs _) <| le_of_eq_of_le (abs_mul _ _) <| mul_le_mul_of_nonneg_left hre <| abs_nonneg _
  have he : (-((Real.log R:ℂ)+z)^2/4).re=(z.im^2-(Real.log R+z.re)^2)/4 := by
    simp [pow_two,Complex.mul_re]
  unfold gaussianFlow
  rw [norm_mul,Complex.norm_exp,he]
  have hb : Real.exp ((z.im^2-(Real.log R+z.re)^2)/4)≤B*R^(-a) := by
    rw [Real.rpow_def_of_pos hR,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ((Real.log R+z.re)/2-a)]
  exact le_trans (mul_le_mul_of_nonneg_left hb hc) <| by nlinarith [mul_pos hB (Real.rpow_pos_of_pos hR <| -a)]

lemma gaussianFlow_derivative_bound (a L : ℝ) (hL : 0≤L) (n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→∀y : ℝ,|y|≤L→
      ‖iteratedDeriv n (fun s : ℝ=>gaussianFlow R (s:ℂ)) y‖≤C*R^(-a) := by
  obtain ⟨B,hB,hbound⟩ := gaussianFlow_disk_bound a L hL
  refine ⟨(n.factorial:ℝ)*B,by positivity,?_⟩
  intro R hR y hy
  rw [iteratedDeriv_restrict_real _ (fun x=>gaussianFlow_analytic R (x:ℂ)) n y]
  have hf : Differentiable ℂ <| gaussianFlow R := fun z=>gaussianFlow_analytic R z |>.differentiableAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ)<1) hf.diffContOnCl
    fun z hz=>hbound R hR y hy z <| Metric.sphere_subset_closedBall hz
  simpa only [one_pow,div_one,mul_assoc] using h

open scoped FourierTransform

lemma gaussianFlow_real_smooth (R : ℝ) : ContDiff ℝ ∞ fun s : ℝ=>gaussianFlow R (s:ℂ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact gaussianFlow_analytic R _ |>.contDiffAt.restrict_scalars ℝ |>.comp s Complex.ofRealCLM.contDiff.contDiffAt

section
variable (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))

def gaussianLogWindow (R : ℝ) : 𝒮ℂ :=
  hV.mul_right (f':=fun s : ℝ=>gaussianFlow R (s:ℂ)) |>.toSchwartzMap
    <| V.smooth'.mul <| gaussianFlow_real_smooth R

@[simp] lemma gaussianLogWindow_apply
    (R s : ℝ) : gaussianLogWindow V hV R s=V s*gaussianFlow R (s:ℂ) := rfl

variable (L : ℝ)

lemma gaussianLogWindow_derivative_outside (hbox : ∀s,V s≠0→|s|≤L) (R y : ℝ) (hy : L < |y|) (n : ℕ) :
    iteratedDeriv n (gaussianLogWindow V hV R) y=0 := by
  have he : (gaussianLogWindow V hV R:ℝ→ℂ)=ᶠ[𝓝 y](fun _=>0) := by
    filter_upwards [((isOpen_lt continuous_const continuous_abs).mem_nhds hy)] with x hx
    simp only [gaussianLogWindow_apply,show V x=0 by by_contra h; exact (not_lt_of_ge <| hbox x h) hx,zero_mul]
  rw [he.iteratedDeriv_eq n]
  simp

variable (hL : 0≤L)
include hL

lemma gaussianLogWindow_derivative_bound (a : ℝ) (n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→∀y : ℝ,|y|≤L→
      ‖iteratedDeriv n (gaussianLogWindow V hV R) y‖≤C*R^(-a) := by
  choose B hB hbound using gaussianFlow_derivative_bound a L hL
  let A (i : ℕ) := SchwartzMap.seminorm ℝ 0 i V
  let C := ∑i∈Finset.range <| n+1,(n.choose i:ℝ)*A i*B (n-i)
  have hA (i : ℕ) : 0≤A i := apply_nonneg _ _
  have hC : 0≤C := Finset.sum_nonneg fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) <| hA i) (hB _).le
  refine ⟨C+1,by positivity,?_⟩
  intro R hR y hy
  change ‖iteratedDeriv n (fun s =>V s*gaussianFlow R (s:ℂ)) y‖≤_
  rw [iteratedDeriv_fun_mul (f:=(V:ℝ→ℂ)) (g:=fun s : ℝ=>gaussianFlow R (s:ℂ))
    (V.smooth'.contDiffAt.of_le <| by simp)
    <| gaussianFlow_real_smooth R |>.contDiffAt.of_le <| by simp]
  calc
    _ ≤ ∑i∈Finset.range <| n+1,(n.choose i:ℝ)*A i*(B (n-i)*R^(-a)) :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      have hv : ‖iteratedDeriv i V y‖≤A i := by
        simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm' ℝ 0 i V y
      bound
    _ = C*R^(-a) := by simp only [C,Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  nlinarith [Real.rpow_pos_of_pos hR (-a)]

variable (hbox : ∀s,V s≠0→|s|≤L) (a : ℝ)
include hbox

theorem gaussianLogWindow_seminorm (k n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→
      SchwartzMap.seminorm ℝ k n (gaussianLogWindow V hV R)≤C*R^(-a) := by
  obtain ⟨B,hB,hbound⟩ := gaussianLogWindow_derivative_bound V hV L hL a n
  refine ⟨(1+L^k)*B,by positivity,?_⟩
  intro R hR
  apply SchwartzMap.seminorm_le_bound' ℝ k n _ <| by positivity
  intro y
  by_cases hy : |y|≤L
  · exact le_trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy k)
        (hbound R hR y hy) (norm_nonneg _) <| pow_nonneg hL _) <| by nlinarith [mul_pos hB (Real.rpow_pos_of_pos hR <| -a)]
  · rw [gaussianLogWindow_derivative_outside V hV L hbox R y (lt_of_not_ge hy) n,norm_zero,mul_zero]
    positivity

theorem gaussianLogWindow_fourier_moment (J : ℕ) :
    ∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→
      (∫t : ℝ,(1+‖t‖)^J*‖(𝓕 <| gaussianLogWindow V hV R) t‖)≤C*R^(-a) := by
  let p := (MeasureTheory.volume : MeasureTheory.Measure ℝ).integrablePower
  let K := J+p
  choose B hB hb using fun q : ℕ×ℕ=>gaussianLogWindow_seminorm V hV L hL hbox a q.1 q.2
  let C := (∑i∈Finset.range <| K+1,(B (0,i)+B (p,i)))+1
  have hC : 0<C := by
    have hh : 0≤∑i∈Finset.range <| K+1,(B (0,i)+B (p,i)) :=
      Finset.sum_nonneg fun i _=>add_nonneg (hB _).le (hB _).le
    dsimp only [C]; linarith
  let D := (2:ℝ)^J*(FourierBridge.coefficientMomentBound 0 C+FourierBridge.coefficientMomentBound J C)
  have hD : 0≤D := mul_nonneg (by positivity)
    <| add_nonneg (FourierBridge.coefficientMomentBound_nonneg _ _ hC.le)
      <| FourierBridge.coefficientMomentBound_nonneg _ _ hC.le
  refine ⟨D+1,by positivity,?_⟩
  intro R hR
  have hcancel : R^a*R^(-a)=1 := by rw [←Real.rpow_add hR]; simp
  have hsource (i : ℕ) (hi : i≤J+(MeasureTheory.volume : MeasureTheory.Measure ℝ).integrablePower) :
      R^a*(SchwartzMap.seminorm ℝ 0 i (gaussianLogWindow V hV R)+
        SchwartzMap.seminorm ℝ p i (gaussianLogWindow V hV R))≤C := by
    have hbi : B (0,i)+B (p,i)≤C := by
      have hh := Finset.single_le_sum (s:=Finset.range <| K+1) (a:=i)
        (f:=fun i=>B (0,i)+B (p,i))
        (fun i _=>add_nonneg (hB _).le (hB _).le) <| Finset.mem_range.mpr <| by omega
      dsimp only [C]; linarith
    calc
      _ ≤ B (0,i)+B (p,i) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left (add_le_add (hb (0,i) R hR) <| hb (p,i) R hR) <| by positivity) <| by grind
      _ ≤ C := hbi
  have hh := FourierBridge.uniform_fourier_one_plus_moment (gaussianLogWindow V hV R) J
    (R^a) C (by positivity) hC.le hsource
  change R^a*(∫t : ℝ,(1+‖t‖)^J*‖(𝓕 <| gaussianLogWindow V hV R) t‖)≤D at hh
  have hp := mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos hR <| -a).le
  rw [←mul_assoc,show R^(-a)*R^a=1 by rw [mul_comm,hcancel],one_mul] at hp
  exact hp.trans <| by nlinarith [Real.rpow_pos_of_pos hR (-a)]

end
open MeasureTheory FourierBridge LocalLogFourier

def gaussianJointDensity (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ)) (R : ℝ) : 𝒮ℂ :=
  𝓕 <| gaussianLogWindow V hV R

lemma gaussianProfile_positive_smooth : ContDiffOn ℝ ∞ gaussianMellinProfile <| Set.Ioi 0 := by
  intro y hy
  have hh := gaussianProfile_scaled_smooth 1 (by norm_num) y hy |>.contDiffWithinAt (s:=Set.Ioi 0)
  simpa using hh

lemma gaussianLogWindow_eq_positive (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (R : ℝ) (hR : 0<R) : gaussianLogWindow V hV R=
      positiveLogProfile V gaussianMellinProfile R hV V.smooth' gaussianProfile_positive_smooth hR := by
  ext s
  simp only [gaussianLogWindow_apply,positiveLogProfile_apply,gaussianFlow_real R hR]

section
variable {ι : Type*} [Fintype ι] (W : ι→ℝ→ℂ)

theorem gaussian_coupled_separation (a y : ι→ℝ) (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (R : ℝ) (hR : 0<R)
    (hactive : (∏i,W i (y i))≠0→V (∑i,a i*y i)=1) :
    (∏i,W i (y i))*gaussianMellinProfile (R*Real.exp (∑i,a i*y i))=
      ∫t : ℝ,(∏i,W i (y i)*logPhase t (a i*y i))*gaussianJointDensity V hV R t := by
  have hh := coupled_positive_log_separation W gaussianMellinProfile V R a y hV V.smooth'
    gaussianProfile_positive_smooth hR hactive
  rw [←gaussianLogWindow_eq_positive V hV R hR] at hh
  exact hh

theorem gaussian_coupled_family (a M : ι→ℝ) (hM : ∀i,0≤M i)
    (hwindow : ∀i y,W i y≠0→|y|≤M i) :
    ∃V : 𝒮ℂ,∃hV : HasCompactSupport (V:ℝ→ℂ),
      (∀R : ℝ,0<R→∀y : ι→ℝ,
        (∏i,W i (y i))*gaussianMellinProfile (R*Real.exp (∑i,a i*y i))=
          ∫t : ℝ,(∏i,W i (y i)*logPhase t (a i*y i))*gaussianJointDensity V hV R t) ∧
      (∀A : ℝ,∀J : ℕ,∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→
        Integrable (fun t : ℝ=>(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖) ∧
        (∫t : ℝ,(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖)≤C*R^(-A)) := by
  let T := ∑i,|a i| *M i
  have hT : 0≤T := Finset.sum_nonneg fun i _=>mul_nonneg (abs_nonneg _) <| hM i
  obtain ⟨φ,hφc,hφs,hφone,hφsupp,_⟩ := FourierBridge.exists_complex_smooth_cutoff T hT
  let V := hφc.toSchwartzMap hφs
  have hV := hφc
  have hbox : ∀s,V s≠0→|s|≤T+1 := by
    intro s hs
    have hh := hφsupp <| subset_tsupport φ hs
    exact abs_le.mpr hh
  refine ⟨V,hV,?_,?_⟩
  · intro R hR y
    apply gaussian_coupled_separation W a y V hV R hR
    apply FourierBridge.coupled_cutoff_active <;> assumption
  · intro A J
    obtain ⟨C,hC,hbound⟩ := gaussianLogWindow_fourier_moment V hV (T+1) (by linarith) hbox A J
    refine ⟨C,hC,?_⟩
    intro R hR
    exact ⟨JointLogSeparation.weighted_schwartz_integrable (gaussianJointDensity V hV R) J,hbound R hR⟩

end
open CompletedGauss

section
variable {ι : Type*}

def gaussianSlotWindow (W : ι→ℝ→ℂ) : Option ι→ℝ→ℂ
  | none => fun y=>gaussianAnnulus <| Real.exp y
  | some i => fun y=>W i <| Real.exp y

def gaussianSlotSlope : Option ι→ℝ
  | none => 1
  | some _ => -1

def gaussianSlotPoint (x : ℝ) (q : ι→ℝ) : Option ι→ℝ
  | none => Real.log x
  | some i => Real.log (q i)

lemma gaussianSlot_argument [Fintype ι] (x : ℝ) (hx : 0<x) (q : ι→ℝ) (hq : ∀i,0<q i) :
    Real.exp (∑i : Option ι,gaussianSlotSlope i*gaussianSlotPoint x q i)=x/(∏i,q i) := by
  simp only [Fintype.sum_option,gaussianSlotSlope,gaussianSlotPoint,one_mul,neg_one_mul]
  rw [Real.exp_add,Real.exp_sum,Real.exp_log hx]
  simp_rw [Real.exp_neg,Real.exp_log <| hq _]
  rw [Finset.prod_inv_distrib]
  rfl

end

lemma logPhase_neg_argument (t y : ℝ) : logPhase t (-y)=logPhase (-t) y := by
  unfold logPhase
  congr 1
  push_cast
  ring

lemma gaussianFixedWindow_Vstar_twist (t x : ℝ) (hx : 0<x) :
    Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x=
      gaussianAnnulus x*logPhase t (Real.log x) := by
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  unfold Vstar CompletedHeight.normTwistedSource gaussianFixedWindow
  field_simp

lemma gaussianAnnulus_log_support (y : ℝ) (hy : gaussianAnnulus (Real.exp y)≠0) :
    |y|≤|Real.log <| 1/2|+|Real.log 2|+1 := by
  have hlo : (1/2:ℝ)<Real.exp y := by
    by_contra h; exact hy <| gaussianAnnulus_small _ <| le_of_not_gt h
  have hhi : Real.exp y<2 := by
    by_contra h; exact hy <| gaussianAnnulus_large _ <| le_of_not_gt h
  have hl : Real.log (1/2)≤y := by simpa using Real.log_le_log (by norm_num : (0:ℝ)<1/2) hlo.le
  have hh : y≤Real.log 2 := by simpa using Real.log_le_log (Real.exp_pos y) hhi.le
  grind

theorem gaussian_selected_slot_family {ι : Type*} [Fintype ι]
    (W : ι→ℝ→ℂ) (M : ι→ℝ) (hM : ∀i,0≤M i)
    (hwindow : ∀i y,W i (Real.exp y)≠0→|y|≤M i) :
    ∃V : 𝒮ℂ,∃hV : HasCompactSupport (V:ℝ→ℂ),
      (∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
        gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
          ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
            (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t) ∧
      (∀A : ℝ,∀J : ℕ,∃C : ℝ,0<C ∧ ∀R : ℝ,0<R→
        Integrable (fun t : ℝ=>(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖) ∧
        (∫t : ℝ,(1+‖t‖)^J*‖gaussianJointDensity V hV R t‖)≤C*R^(-A)) := by
  let M' := fun o=>match o with
    | none => |Real.log <| 1/2|+|Real.log 2|+1
    | some i => M i
  have hM' : ∀o,0≤M' o := by intro o; cases o with
    | none => positivity
    | some i => exact hM i
  obtain ⟨V,hV,hsep,hbound⟩ := gaussian_coupled_family (gaussianSlotWindow W) gaussianSlotSlope M' hM' <| by
    intro o y
    cases o with
    | none => exact gaussianAnnulus_log_support y
    | some i => exact hwindow i y
  refine ⟨V,hV,?_,hbound⟩
  intro R hR x hx q hq
  have hh := hsep R hR <| gaussianSlotPoint x q
  rw [gaussianSlot_argument x hx q hq] at hh
  simp only [Fintype.prod_option,gaussianSlotWindow,gaussianSlotPoint,Real.exp_log hx] at hh
  simp_rw [Real.exp_log <| hq _] at hh
  rw [show R*(x/∏i,q i)=R*x/(∏i,q i) by ring] at hh
  rw [hh]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [gaussianFixedWindow_Vstar_twist t x hx]
  simp only [gaussianSlotSlope,one_mul,neg_one_mul,logPhase_neg_argument]

end OAI.SevenEighths.ProbePhysical
