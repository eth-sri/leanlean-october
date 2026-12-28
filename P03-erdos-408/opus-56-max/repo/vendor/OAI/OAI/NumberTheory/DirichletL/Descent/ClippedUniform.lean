module

public import OAI.NumberTheory.DirichletL.Descent.ClippedEnergy

public section

namespace OAI

open MeasureTheory

open scoped SchwartzMap FourierTransform ContDiff

namespace SevenEighths.InverseMoment

open InverseInitialClippedColumns

local notation "O"=>ActualEisensteinCubic.O

theorem canonical_clipped_uniform
    (W)(lo hi b)(hlo:0<lo)(hb:1≤b)
    (hs:Function.support W⊆Set.Icc lo hi)(hW:ContDiff ℝ ∞ W):
    ∃(wFresh:𝓢(ℝ,ℂ))(af bf:ℝ),0<af ∧ af≤bf ∧ HasCompactSupport wFresh ∧
      tsupport wFresh ⊆Set.Icc af bf ∧
      ∀J:ℕ,∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
      (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Ψ:O→*ℂ)(m:O)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
      (labels:Finset (Ideal O))(rows:Finset O)(D:Ideal O→ℝ)(_hD:∀f∈labels,0≤D f)
      (c θ X Z F E:ℝ),1≤c→c≤b→0<X→0≤E→
      (∀s,normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
        (childLogTest wFresh s) X Z F≤E*(1+‖s‖)^(2*J))→
      normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D
        (clippedTest W c θ) X Z F≤C*E*(1+‖θ‖)^(2*J) :=by
  obtain ⟨wFresh,af,bf,haf,hab,hc,hsf,hagree⟩:=clipped_fixed_window W lo hi b hlo hb hs
  refine ⟨wFresh,af,bf,haf,hab,hc,hsf,?_⟩
  intro J
  let M:=(∫t:ℝ,(1+‖t‖)^J*‖(𝓕 (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW)) t‖)^2
  refine ⟨M+1,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hpr pool Ψ m slots lists a labels rows D hD c θ X Z F E hc1 hcb hX hE he
  apply (show normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D (clippedTest W c θ) X Z F≤ E*(1+‖θ‖)^(2*J)*(∫t:ℝ,(1+‖t‖)^J*‖(𝓕 (CubicReflectionKernel.logSchwartz W lo hi hlo hs hW)) t‖)^2 by
      let g:=CubicReflectionKernel.logSchwartz W lo hi hlo hs hW
      let b:=OAI.SevenEighths.InverseInitialOverlapFourier.density g (Real.log c)
      let phi:labels×rows→ℝ→ℂ:=fun v t=>(Real.sqrt (D v.1):ℂ)*((Z^(-F/2):ℝ):ℂ)*
        finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (OAI.CompletedGauss.primaryGenerator v.1) v.2 slots lists a
          (childLogTest wFresh (θ+t)) X
      have hint(v:labels×rows):Integrable (fun t:ℝ=>b t*phi v t):=by
        convert (canonical_clipped_mode_integrable p hp hcop hg hpr pool Ψ m (OAI.CompletedGauss.primaryGenerator v.1) v.2
          slots lists a g wFresh c θ X).const_mul ((Real.sqrt (D v.1):ℂ)*((Z^(-F/2):ℝ):ℂ)) using 1
        grind
      have hbound(t:ℝ): ∑v:labels×rows,‖phi v t‖^2 ≤
          E*(1+‖θ‖)^(2*J) *((1+‖t‖)^J)^2:=by
        rw [normalized_energy_vector p hp hcop hg pool Ψ m slots lists a labels rows D hD]
        apply (he (θ+t)).trans
        have hb:1+‖θ+t‖≤(1+‖θ‖)*(1+‖t‖):=by
          have hh:=norm_add_le θ t
          nlinarith [mul_nonneg (norm_nonneg θ) (norm_nonneg t)]
        calc
          _≤E*((1+‖θ‖)*(1+‖t‖))^(2*J):=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hE
          _= _:=by rw [mul_pow,pow_mul];ring
      have hden:Integrable (fun t:ℝ=>(1+‖t‖)^J*‖b t‖):=by
        simpa only [b,OAI.SevenEighths.InverseInitialOverlapFourier.density_norm] using AnalyticBridge.schwartz_fourier_one_plus_integrable g J
      have hh:=CenteredMomentHeckeWindowEnergy.finite_weighted_integral_energy b phi
        (fun t:ℝ=>(1+‖t‖)^J) (by intro t;positivity)
        (E*(1+‖θ‖)^(2*J)) (by positivity) hden hint hbound
      have heq(v:labels×rows): ∫t:ℝ,b t*phi v t =
          (Real.sqrt (D v.1):ℂ)*((Z^(-F/2):ℝ):ℂ)*
          finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (OAI.CompletedGauss.primaryGenerator v.1) v.2 slots lists a
            (clippedTest W c θ) X:=by
        rw [canonical_clipped_fourier p hp hcop hg hpr pool Ψ m (OAI.CompletedGauss.primaryGenerator v.1) v.2
          slots lists a W lo hi hlo hs hW wFresh c θ X (zero_lt_one.trans_le hc1) hX (hagree c hc1 hcb),←integral_const_mul]
        grind
      simp_rw [heq] at hh
      rw [normalized_energy_vector p hp hcop hg pool Ψ m slots lists a labels rows D hD] at hh
      simpa only [b,OAI.SevenEighths.InverseInitialOverlapFourier.density_norm,g] using hh).trans
  have hn:0≤E*(1+‖θ‖)^(2*J):=by positivity
  nlinarith
