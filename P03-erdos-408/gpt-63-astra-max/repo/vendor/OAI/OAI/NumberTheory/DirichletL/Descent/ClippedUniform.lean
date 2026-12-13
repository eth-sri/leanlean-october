module

public import OAI.NumberTheory.DirichletL.Inversion.InitialOverlapFourier
public import OAI.NumberTheory.DirichletL.Inversion.SecondChildWindows
public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical SchwartzMap FourierTransform ContDiff
open MeasureTheory FourierBridge InverseInitialClippedColumns InverseInitialOverlapFourier
open JointLogSeparation ActualEisensteinCubic FirstPassCubeLabels CompletedGauss

section
variable (W:ℝ→ℂ)

theorem clipped_fixed_window (lo hi b:ℝ) (hlo:0<lo) (hb:1≤b)
    (hW:Function.support W⊆Set.Icc lo hi):
    ∃(wFresh:𝒮ℂ)(af bf:ℝ),0<af ∧ af≤bf ∧ HasCompactSupport (wFresh:ℝ→ℂ) ∧
      tsupport (wFresh:ℝ→ℂ)⊆Set.Icc af bf ∧
      ∀c,1≤c→c≤b→∀y,0<y→wFresh y*W (c*y)=W (c*y):=by
  have hb0 :=zero_lt_one.trans_le hb
  let a:=lo/b
  let B:=a+|hi|+1
  have ha :=div_pos hlo hb0
  obtain ⟨wFresh,hc,hone,hs⟩:=InverseSecondChildWindows.positive_cutoff a B ha <| by linarith [abs_nonneg hi]
  refine ⟨wFresh,a/2,B+1,half_pos ha,by linarith [abs_nonneg hi],hc,hs,?_⟩
  intro c hc hcb y hy
  by_cases hz:W (c*y)=0
  · simp only [hz,mul_zero]
  have hw:=hW hz
  have hay:a≤y:=by
    apply div_le_iff₀ hb0 |>.mpr
    exact le_trans hw.1 <| by nlinarith
  have hyhi :=le_trans (by nlinarith) hw.2
  grind

theorem clipped_test_fourier (lo hi:ℝ) (hlo:0<lo)
    (hs:Function.support W⊆Set.Icc lo hi) (hW:ContDiff ℝ ∞ W)
    (wFresh:ℝ→ℂ)(c θ y:ℝ)(hc:0<c)(hy:0<y)(hwFresh:wFresh y*W (c*y)=W (c*y)):
    clippedTest W c θ y =
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) (Real.log c) t *
        childLogTest wFresh (θ+t) y:=by
  let g:=CubicReflectionKernel.logSchwartz W lo hi hlo hs hW
  change clippedTest W c θ y=∫t:ℝ,density g (Real.log c) t*childLogTest wFresh (θ+t) y
  have he (t:ℝ):density g (Real.log c) t*childLogTest wFresh (θ+t) y=
      𝓕 g t*logPhase t (Real.log c+Real.log y)*(wFresh y*logPhase θ (Real.log y)):=by
    simp only [density,childLogTest,logPhase_add_frequency,logPhase_add]
    ring
  simp_rw [he]
  rw [integral_mul_const]
  have hi':(∫t:ℝ,𝓕 g t*logPhase t (Real.log c+Real.log y))=W (c*y):=by
    calc
      _=_:=by
        apply integral_congr_ae
        filter_upwards with t
        ring
      _ = _ :=
        Eq.trans (schwartz_logPhase_inversion g _).symm <| by
        simp only [g,CubicReflectionKernel.logSchwartz_apply,Real.exp_add,Real.exp_log hc,Real.exp_log hy]
  rw [hi']
  unfold clippedTest childLogTest
  grind

end
variable {ι σ:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι) (Ψ:Eis→*ℂ) (m f k:Eis)
  (slots:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ) (g:𝒮ℂ) (W:ℝ→ℂ) (lo hi:ℝ) (hlo:0<lo)
  (hs:Function.support W⊆Set.Icc lo hi) (hW:ContDiff ℝ ∞ W) (wFresh:ℝ→ℂ) (c θ X:ℝ)
include hpr

theorem canonical_clipped_mode_integrable :
    Integrable fun t:ℝ=>density g (Real.log c) t*
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a (childLogTest wFresh <| θ+t) X:=by
  simp_rw [finiteCanonicalMarkedRow_actual_columns p hp hcop hg hpr]
  simp only [Finset.mul_sum]
  apply integrable_finsetSum
  intro U hU
  convert fourier_phase_integrable g (Real.log c+Real.log (primeProductNorm p U/X))
    <| columnWeight (CanonicalRowCompletion.rowTwist Ψ m f k) ⟮∏i∈U,p i⟯*
      primeMark slots lists a U*wFresh (primeProductNorm p U/X)*logPhase θ (Real.log <| primeProductNorm p U/X) using 1
  funext t
  simp only [density,childLogTest,logPhase_add_frequency,logPhase_add]
  ring

theorem canonical_clipped_fourier (hc:0<c)(hX:0<X)(hwFresh:∀y,0<y→wFresh y*W (c*y)=W (c*y)):
    finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a (clippedTest W c θ) X=
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) (Real.log c) t *
        finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a (childLogTest wFresh <| θ+t) X:=by
  simp_rw [finiteCanonicalMarkedRow_actual_columns p hp hcop hg hpr]
  simp only [Finset.mul_sum]
  have hints (U:Finset ι):Integrable fun t:ℝ=>
      density (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) (Real.log c) t*
      (columnWeight (CanonicalRowCompletion.rowTwist Ψ m f k) ⟮∏i∈U,p i⟯*
        (primeMark slots lists a U*childLogTest wFresh (θ+t) (primeProductNorm p U/X))):=by
    convert fourier_phase_integrable (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW)
      (Real.log c+Real.log (primeProductNorm p U/X))
      <| columnWeight (CanonicalRowCompletion.rowTwist Ψ m f k) ⟮∏i∈U,p i⟯*
        primeMark slots lists a U*wFresh (primeProductNorm p U/X)*logPhase θ (Real.log <| primeProductNorm p U/X) using 1
    funext t
    simp only [density,childLogTest,logPhase_add_frequency,logPhase_add]
    ring
  rw [integral_finsetSum _ fun U _=>hints U]
  apply Finset.sum_congr rfl
  intro U hU
  rw [clipped_test_fourier W lo hi hlo hs hW wFresh c θ _ hc
    (div_pos (FirstPassCubeLabels.primeProductNorm_pos p hp U) hX) <| hwFresh _ <| div_pos (FirstPassCubeLabels.primeProductNorm_pos p hp U) hX,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

end

section
open scoped Classical FourierTransform ContDiff
open MeasureTheory InverseInitialClippedColumns InverseInitialOverlapFourier CompletedGauss
variable {ι σ:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι) (Ψ:Eis→*ℂ) (m:Eis)
  (slots:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ) (labels:EisIdeals) (rows:Finset Eis)
  (D:EisIdeal→ℝ) (hD:∀f∈labels,0≤D f) (W:ℝ→ℂ)
include hD

theorem normalized_energy_vector (X Z F:ℝ):
    (∑v:labels×rows,‖(Real.sqrt <| D v.1:ℂ)*((Z^(-F/2):ℝ):ℂ)*
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator v.1) v.2 slots lists a W X‖^2)=
    normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D W X Z F:=by
  unfold normalizedColumnEnergy
  rw [Fintype.sum_prod_type,←Finset.sum_coe_sort labels]
  apply Finset.sum_congr rfl
  intro f hf
  rw [←Finset.sum_coe_sort rows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_assoc,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg <| Real.sqrt_nonneg _,Real.sq_sqrt <| hD f f.property]

include hpr in
theorem canonical_clipped_energy (lo hi:ℝ)(hlo:0<lo)(hs:Function.support W⊆Set.Icc lo hi)(hW:ContDiff ℝ ∞ W)
    (wFresh:ℝ→ℂ)(c θ X Z F E:ℝ)(J:ℕ)(hc:0<c)(hX:0<X)(hE:0≤E)
    (hw:∀y,0<y→wFresh y*W (c*y)=W (c*y))
    (he:∀s,normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
      (childLogTest wFresh s) X Z F≤E*(1+‖s‖)^(2*J)):
    normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
      (clippedTest W c θ) X Z F≤
      E*(1+‖θ‖)^(2*J)*(∫t:ℝ,(1+‖t‖)^J*‖(𝓕 <| CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) t‖)^2:=by
  let g:=CubicReflectionKernel.logSchwartz W lo hi hlo hs hW
  let b:=density g <| Real.log c
  let phi:labels×rows→ℝ→ℂ:=fun v t=>(Real.sqrt <| D v.1:ℂ)*((Z^(-F/2):ℝ):ℂ)*
    finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator v.1) v.2 slots lists a
      (childLogTest wFresh <| θ+t) X
  have hint(v:labels×rows):Integrable fun t:ℝ=>b t*phi v t:=by
    convert (canonical_clipped_mode_integrable p hp hcop hg hpr pool Ψ m (primaryGenerator v.1) v.2
      slots lists a g wFresh c θ X).const_mul <| (Real.sqrt <| D v.1:ℂ)*((Z^(-F/2):ℝ):ℂ) using 1
    funext t
    dsimp [b,phi]
    ring
  have hbound(t:ℝ):(∑v:labels×rows,‖phi v t‖^2)≤
      (E*(1+‖θ‖)^(2*J))*((1+‖t‖)^J)^2:=by
    dsimp only [phi]
    rw [normalized_energy_vector p hp hcop hg pool Ψ m slots lists a labels rows D hD]
    apply (he (θ+t)).trans
    have hb:1+‖θ+t‖≤(1+‖θ‖)*(1+‖t‖):=by
      have hh:=norm_add_le θ t
      nlinarith [mul_nonneg (norm_nonneg θ) (norm_nonneg t)]
    calc
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hE
      _= _:=by rw [mul_pow,pow_mul];ring
  have hh:=CenteredMomentHeckeWindowEnergy.finite_weighted_integral_energy b phi
    (fun t =>(1+‖t‖)^J) (by intro t;positivity)
    (E*(1+‖θ‖)^(2*J)) (by positivity) (by
      simpa only [b,density_norm] using AnalyticBridge.schwartz_fourier_one_plus_integrable g J) hint hbound
  have heq(v:labels×rows): (∫t:ℝ,b t*phi v t)=
      (Real.sqrt <| D v.1:ℂ)*((Z^(-F/2):ℝ):ℂ)*
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator v.1) v.2 slots lists a
        (clippedTest W c θ) X:=by
    rw [canonical_clipped_fourier p hp hcop hg hpr pool Ψ m (primaryGenerator v.1) v.2
      slots lists a W lo hi hlo hs hW wFresh c θ X hc hX hw,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    dsimp [b,phi,g]
    ring
  simp_rw [heq] at hh
  rw [normalized_energy_vector p hp hcop hg pool Ψ m slots lists a labels rows D hD] at hh
  simpa only [b,density_norm,g] using hh

end
open scoped Classical SchwartzMap FourierTransform ContDiff
open InverseInitialClippedColumns

theorem canonical_clipped_uniform
    (W:ℝ→ℂ)(lo hi b:ℝ)(hlo:0<lo)(hb:1≤b)
    (hs:Function.support W⊆Set.Icc lo hi)(hW:ContDiff ℝ ∞ W):
    ∃(wFresh:𝒮ℂ)(af bf:ℝ),0<af ∧ af≤bf ∧ HasCompactSupport (wFresh:ℝ→ℂ) ∧
      tsupport (wFresh:ℝ→ℂ)⊆Set.Icc af bf ∧
      ∀J:ℕ,∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
      (labels:EisIdeals)(rows:Finset Eis)(D:EisIdeal→ℝ)(_hD:∀f∈labels,0≤D f)
      (c θ X Z F E:ℝ),1≤c→c≤b→0<X→0≤E→
      (∀s,normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
        (childLogTest wFresh s) X Z F≤E*(1+‖s‖)^(2*J))→
      normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
        (clippedTest W c θ) X Z F≤C*E*(1+‖θ‖)^(2*J):=by
  obtain ⟨wFresh,af,bf,haf,hab,hc,hsf,hagree⟩:=clipped_fixed_window W lo hi b hlo hb hs
  refine ⟨wFresh,af,bf,haf,hab,hc,hsf,?_⟩
  intro J
  let M:=(∫t:ℝ,(1+‖t‖)^J*‖(𝓕 <| CubicReflectionKernel.logSchwartz W lo hi hlo hs hW) t‖)^2
  refine ⟨M+1,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hpr pool Ψ m slots lists a labels rows D hD c θ X Z F E hc1 hcb hX hE he
  have hh:=canonical_clipped_energy p hp hcop hg hpr pool Ψ m slots lists a labels rows D hD
    W lo hi hlo hs hW wFresh c θ X Z F E J (zero_lt_one.trans_le hc1) hX hE
    (hagree c hc1 hcb) he
  apply hh.trans
  have hn:0≤E*(1+‖θ‖)^(2*J):=by positivity
  nlinarith

end OAI.SevenEighths.InverseMoment
