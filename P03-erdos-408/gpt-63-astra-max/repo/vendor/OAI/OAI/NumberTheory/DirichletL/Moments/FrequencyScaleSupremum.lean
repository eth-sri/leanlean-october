module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentScaleSupremum
open scoped Classical ContDiff Topology
open Set
open HeckeInverseAmplification (scaleProfile scaleProfile_continuous scaleProfile_support scale_normalization scaleSupport scaleSupport_cover)

variable (W : ℝ→ℂ)

def scaleTest (j : Fin 2) : ℝ→ℂ :=
  if j=0 then W else scaleProfile W

lemma scaleTest_continuous (hW : ContDiff ℝ ∞ W) (j : Fin 2) :
    Continuous <| scaleTest W j := by
  unfold scaleTest
  split
  · exact hW.continuous
  · exact scaleProfile_continuous W hW

lemma scaleTest_support (a b : ℝ)
    (hs : Function.support W⊆Icc a b) (j : Fin 2) :
    Function.support (scaleTest W j)⊆Icc a b := by
  unfold scaleTest
  split
  · exact hs
  · exact scaleProfile_support W a b hs

end OAI.SevenEighths.CenteredMomentScaleSupremum

namespace OAI.SevenEighths.CenteredMomentFrequencyScaleSupremum
open scoped Classical ContDiff Topology
open Set Complex HeckeFamily HeckeDyadic HeckeDetectorRowwise HeckeDetectorDyadicBridge
open FourierBridge
open CenteredMomentScaleSupremum (scaleTest scaleTest_continuous scaleTest_support)
open HeckeInverseAmplification (scaleProfile scaleProfile_continuous scaleProfile_support scale_normalization scaleSupport scaleSupport_cover)

section
variable (χ : Character) (inv : Bool) (W : ℝ→ℂ) (freq : ℝ) (S : Finset <| Ideal O)

def frequencyScaleSum (l : ℝ) : ℂ :=
  Complex.exp (-(l : ℂ)/2)*∑ J∈S,
    coefficient χ inv J*logPhase (freq/(2*Real.pi)) (Real.log 𝒩 J)*W (𝒩 J*Real.exp (-l))

theorem frequencyScaleSum_continuous
    (hW : Continuous W) : Continuous <| frequencyScaleSum χ inv W freq S := by
  unfold frequencyScaleSum
  fun_prop

theorem frequencyScaleSum_deriv (hW : Differentiable ℝ W) (l : ℝ) :
    HasDerivAt (frequencyScaleSum χ inv W freq S) (frequencyScaleSum χ inv (scaleProfile W) freq S l) l := by
  have hE : HasDerivAt (fun t : ℝ => Complex.exp <| -(t : ℂ)/2)
      (Complex.exp (-(l : ℂ)/2)*(-(1 : ℂ)/2)) l := by
    convert Complex.ofRealCLM.hasDerivAt (x:=l) |>.neg.div_const (2 : ℂ) |>.cexp using 1
    all_goals rfl
  have hd (J : Ideal O) (hJ : J∈S) :
      HasDerivAt (fun t => coefficient χ inv J*logPhase (freq/(2*Real.pi)) (Real.log 𝒩 J)*W (𝒩 J*Real.exp (-t)))
        (coefficient χ inv J*logPhase (freq/(2*Real.pi)) (Real.log 𝒩 J)*(deriv W (𝒩 J*Real.exp (-l))*
          (-(𝒩 J*Real.exp (-l)) : ℝ))) l := by
    convert hW _ |>.hasDerivAt.scomp l ((hasDerivAt_id l |>.neg.exp).const_mul 𝒩 J) |>.const_mul (coefficient χ inv J*logPhase (freq/(2*Real.pi)) (Real.log 𝒩 J)) using 1
    · rfl
    · change coefficient χ inv J*logPhase (freq/(2*Real.pi)) (Real.log 𝒩 J)*(deriv W (𝒩 J*Real.exp (-l))*
          (-(𝒩 J*Real.exp (-l)) : ℝ))=
        coefficient χ inv J*logPhase (freq/(2*Real.pi)) (Real.log 𝒩 J)*(𝒩 J*(Real.exp (-l)*(-1))) •
          deriv W (𝒩 J*Real.exp (-l))
      rw [Complex.real_smul]
      push_cast
      ring
  convert hE.mul <| HasDerivAt.sum (u:=S) hd using 1
  · ext t
    simp only [frequencyScaleSum,Pi.mul_apply,Finset.sum_apply]
  · dsimp [frequencyScaleSum,scaleProfile]
    simp only [Finset.sum_apply]
    simp_rw [Finset.mul_sum]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    push_cast
    ring

end

lemma ratio_frequency_phase (x l freq : ℝ) (hx : 0<x) :
    ((x/Real.exp l : ℝ):ℂ)^(-shift 0 freq)=
      logPhase (freq/(2*Real.pi)) (-l)*logPhase (freq/(2*Real.pi)) (Real.log x) := by
  have ht : 2*Real.pi*(freq/(2*Real.pi))=freq := by field_simp
  have hh := norm_phase x (Real.exp l) hx (Real.exp_pos l) 0 <| freq/(2*Real.pi)
  rw [ht] at hh
  simp only [neg_zero,Complex.cpow_zero,one_mul,zero_re,zero_im,sub_zero] at hh
  rw [←hh,Real.log_div hx.ne' (Real.exp_pos l).ne',Real.log_exp,
    show Real.log x-l=(-l)+Real.log x by ring,logPhase_add]

section
variable (χ : Character) (inv : Bool) (W : ℝ→ℂ) (freq : ℝ) (S : Finset <| Ideal O) (l : ℝ)
  (hc : ∀J : Ideal O,J≠0 → W (𝒩 J/Real.exp l)≠0 → J∈S)
include hc

theorem frequencyScaleSum_eq_polynomial :
    polynomial χ inv W (Real.exp l) 0 freq=
      logPhase (freq/(2*Real.pi)) (-l)*frequencyScaleSum χ inv W freq S l := by
  rw [polynomial_eq_finite χ inv W (Real.exp l) 0 freq S hc,scale_normalization]
  unfold frequencyScaleSum
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases h0 : J=0
  · subst J
    norm_num
  rw [ratio_frequency_phase _ l freq <| by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr h0,Real.exp_neg,div_eq_mul_inv]
  ring

theorem frequencyScaleSum_norm :
    ‖frequencyScaleSum χ inv W freq S l‖=‖polynomial χ inv W (Real.exp l) 0 freq‖ := by
  rw [frequencyScaleSum_eq_polynomial χ inv W freq S l hc,norm_mul,logPhase_norm,one_mul]

end

theorem paired_rowwise_scales {ι : Type*} (rows : Finset ι)
    (χ ψ : ι→Character) (freq₁ freq₂ : ι→ℝ) (P : ι→ℂ) (W V : ℝ→ℂ)
    (a b c d : ℝ) (hb : 0≤b) (hd : 0≤d)
    (hWs : Function.support W⊆Icc a b) (hVs : Function.support V⊆Icc c d)
    (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V)
    (lo hi low high E : ℝ) (hlh : lo≤hi) (hlw : low≤high) (lx ly : ι→ℝ)
    (hlx : ∀ i∈rows,lx i∈Icc lo hi) (hly : ∀ i∈rows,ly i∈Icc low high)
    (henergy : ∀ j k : Fin 2,∀ x∈Icc lo hi,∀ y∈Icc low high,
      ∑ i∈rows,‖polynomial (χ i) false (scaleTest W j) (Real.exp x) 0 (freq₁ i) *
        polynomial (ψ i) false (scaleTest V k) (Real.exp y) 0 (freq₂ i) * P i‖^2≤E) :
    ∑ i∈rows,‖polynomial (χ i) false W (Real.exp <| lx i) 0 (freq₁ i) *
      polynomial (ψ i) false V (Real.exp <| ly i) 0 (freq₂ i) * P i‖^2≤
      (1+2*(hi-lo))*((1+2*(high-low))*E) := by
  let S := scaleSupport hi b
  let T := scaleSupport high d
  let F (j k : Fin 2) (i : ι) (x y : ℝ) :=
    frequencyScaleSum (χ i) false (scaleTest W j) (freq₁ i) S x *
      frequencyScaleSum (ψ i) false (scaleTest V k) (freq₂ i) T y * P i
  have eqW (i : ι) (j : Fin 2) (x : ℝ) (hx : x∈Icc lo hi) :=
    frequencyScaleSum_norm (χ i) false (scaleTest W j) (freq₁ i) S x
      <| scaleSupport_cover _ a b hi x hb (scaleTest_support W a b hWs j) hx.2
  have eqV (i : ι) (k : Fin 2) (y : ℝ) (hy : y∈Icc low high) :=
    frequencyScaleSum_norm (ψ i) false (scaleTest V k) (freq₂ i) T y
      <| scaleSupport_cover _ c d high y hd (scaleTest_support V c d hVs k) hy.2
  have hc (j k : Fin 2) (i : ι) : Continuous <| Function.uncurry <| F j k i := frequencyScaleSum_continuous (χ i) false _ (freq₁ i) S (scaleTest_continuous W hW j) |>.comp
      continuous_fst |>.mul (frequencyScaleSum_continuous (ψ i) false _ (freq₂ i) T
      (scaleTest_continuous V hV k) |>.comp continuous_snd) |>.mul continuous_const
  have hx (k : Fin 2) (i : ι) (x y : ℝ) :
      HasDerivAt (F 0 k i · y) (F 1 k i x y) x := by
    simpa [F,scaleTest] using
      (frequencyScaleSum_deriv (χ i) false W (freq₁ i) S (hW.differentiable <| by simp) x).mul_const
        (frequencyScaleSum (ψ i) false (scaleTest V k) (freq₂ i) T y) |>.mul_const (P i)
  have hy (j : Fin 2) (i : ι) (x y : ℝ) :
      HasDerivAt (F j 0 i x) (F j 1 i x y) y := by
    simpa [F,scaleTest] using
      frequencyScaleSum_deriv (ψ i) false V (freq₂ i) T (hV.differentiable <| by simp) y |>.const_mul
        (frequencyScaleSum (χ i) false (scaleTest W j) (freq₁ i) S x) |>.mul_const <| P i
  have hh := rowwise_energy_two rows F (fun j k i _=>hc j k i)
    (fun k i _ x y=>hx k i x y) (fun j i _ x y=>hy j i x y)
    lo hi low high E hlh hlw lx ly hlx hly <| by
      intro j k x hx y hy
      simpa only [F,norm_mul,eqW _ j x hx,eqV _ k y hy] using henergy j k x hx y hy
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [F]
  simp only [norm_mul]
  rw [eqW i 0 (lx i) <| hlx i hi,eqV i 0 (ly i) <| hly i hi]
  rfl

end OAI.SevenEighths.CenteredMomentFrequencyScaleSupremum
