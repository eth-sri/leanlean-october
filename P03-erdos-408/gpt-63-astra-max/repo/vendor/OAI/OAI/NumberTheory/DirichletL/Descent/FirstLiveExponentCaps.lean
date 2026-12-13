module

public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicLiveRadius

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseFirstGlobalCaps
open InverseSecondSourceBlocks InverseMomentFirstOriginalProfile CompletedHeight
open ConcreteTraceCRT (eisEmbedding)

lemma actual_dyadic_exponent_cap (Z eta x A:ℝ)(hZ:1<Z)(hbin:2≤Z^eta)(hx:1≤x)(hcap:x≤Z^A):
    0≤dyadicExponent Z (dyadIndex x) ∧ dyadicExponent Z (dyadIndex x)≤A:=by
  have h:=first_dyadic_bounds Z eta x hZ hbin hx
  exact ⟨h.1,Real.rpow_le_rpow_left_iff hZ |>.mp <| h.2.1.trans hcap⟩

theorem original_live_exponent_caps {ι:Type}[DecidableEq ι]
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hcop:CoprimeSpans p)
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
    (β:EisIdeal→(ι→₀ℕ)→ℂ)(cutoff:CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (Ψ:Eis→*ℂ)(m:Eis)(mark:(ι→₀ℕ)→Finset ι→ℂ)(om:ℝ→ℂ)(Φ:𝒮ℂ)
    (K Z r ell F eta tau theta b:ℝ)(hZ:1<Z)(hbin:2≤Z^eta)
    (hF:0≤F)(hr:r≤F)(hell:ell≤F)(heta:0≤eta)(htau:0≤tau)(hb:b≤Z^eta)
    (hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
    (hlabels:∀I∈labels,I≠0)(hs:∀y,om y≠0→y≤b):
    let Y:=Z^(2*F+15*eta+tau);
    let W:=fun y=>normTwistedSource om theta <| y/Z^r;
    let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y;
    ∀k∈liveJointKeys p source pool <| sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K,
      (∀i,0≤dyadicExponent Z (k.1 i) ∧ dyadicExponent Z (k.1 i)≤3*F+15*eta+tau) ∧
      (0≤dyadicExponent Z k.2.1 ∧ dyadicExponent Z k.2.1≤3*F+15*eta+tau) ∧
      0≤dyadicExponent Z k.2.2 ∧ dyadicExponent Z k.2.2≤3*F+15*eta+tau:=by
  intro Y W source k hk
  have hz :=zero_lt_one.trans hZ
  have hW:∀y,W y≠0→y≤Z^(r+eta):=by
    intro y hy
    have hh:om (y/Z^r)≠0:=fun hh => hy <| by simp [W,normTwistedSource,hh]
    exact le_trans
      (div_le_iff₀ (Real.rpow_pos_of_pos hz _) |>.mp <| hs _ hh)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_right hb <| Real.rpow_nonneg hz.le _) <| by rw [←Real.rpow_add hz];congr 1;ring
  obtain ⟨⟨x,j⟩,hmem,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hm,hnon⟩:=Finset.mem_filter.mp hmem
  obtain ⟨hx,hj⟩:=Finset.mem_product.mp hm
  obtain ⟨h₁,h₂,h₃⟩:=InverseMomentFirstLiveCaps.original_live_norm_caps p hp hcop hg pool Q labels Y β cutoff Ψ m mark W Φ K
    (Z^(r+eta)) (Z^(ell+eta)) (Real.rpow_nonneg hz.le _) hQ hlabels hW x hx j hnon
  have hlow:=original_source_norms_ge_one p hp pool Q labels Y x hx
  have hsq:(Z^(ell+eta))^2=Z^(2*ell+2*eta):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hz.le];congr 1;norm_num;ring
  have hA:Z^(r+eta)≤Z^(3*F+15*eta+tau):=Real.rpow_le_rpow_of_exponent_le hZ.le <| by linarith
  have hB:(Z^(ell+eta))^2≤Z^(3*F+15*eta+tau):=by
    rw [hsq]
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    linarith
  have hAB:Z^(r+eta)*(Z^(ell+eta))^2≤Z^(3*F+15*eta+tau):=by
    rw [hsq,←Real.rpow_add hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    linarith
  refine ⟨?_,?_,?_⟩
  · intro i
    apply actual_dyadic_exponent_cap Z eta _ _ hZ hbin <| hlow i
    apply h₁ i |>.trans
    fin_cases i <;> first | exact hA | exact hAB | exact hB | exact Real.rpow_le_rpow_of_exponent_le hZ.le <| by linarith
  · exact actual_dyadic_exponent_cap Z eta _ _ hZ hbin (primeProductNorm_ge_one p hp _) <| h₂.trans hA
  · exact actual_dyadic_exponent_cap Z eta _ _ hZ hbin
      (EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ <| primeProduct_ne_zero p hp _ _) <| h₃.trans hB

open InverseMomentFirstChildWindows

theorem first_live_cell_radius_one {ι:Type}[DecidableEq ι]
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hcop:CoprimeSpans p)
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)(Y Z M r ell V eta tau:ℝ)
    (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)(mark:(ι→₀ℕ)→Finset ι→ℂ)(W:ℝ→ℂ)(Φ:𝒮ℂ)(K:ℝ)
    (hlabels:∀I∈labels,I≠0):
    let cutoff:=fun (q:CubeCoordinates ι)(C:Finset ι)(_I:EisIdeal)(D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau;
    ∀k∈liveJointKeys p
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) pool
      <| sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K,1≤firstCellRadius Z M r ell V eta tau k.1 k.2.2:=by
  intro cutoff k hk
  obtain ⟨⟨x,j⟩,hm,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hm,hnon⟩:=Finset.mem_filter.mp hm
  have hx:=Finset.mem_product.mp hm |>.1
  have hrow:=original_weight_frequency p β cutoff x <| by
    intro hh
    exact hnon <| sourceSummand_zero_of_weight p hp hcop hg β cutoff Ψ m mark W Φ K x j hh
  obtain ⟨ho,hf⟩:=Finset.mem_sigma.mp hx
  obtain ⟨hI,hfreq⟩:=mem_firstRetainedSource p labels x.1.1 Y x.2 |>.mp hf
  have hE:=firstPhysicalMultiplier_ne_zero p hp x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
    x.1.1.leftBit x.1.1.rightBit x.2.1 <| hlabels _ hI
  have hn:= mem_childFrequencyBall _ hE _ _ |>.mp hrow
  have hone:=EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ <| mul_ne_zero hE (Finset.mem_erase.mp hfreq).1
  have href:x.1∈refinedOuter p pool Q (sourceIndex (InverseMomentFirstOriginalProfile.originalNorms p) x)
      (labelGate p <| dyadIndex <| InverseFirstGlobalCaps.jNorm p x.1):=by
    rw [refinedOuter_label]
    refine Finset.mem_filter.mpr ⟨?_,rfl⟩
    exact InverseFirstGlobalCaps.sourceCell_outer p pool Q labels Y _ _ <| Finset.mem_filter.mpr ⟨hx,rfl⟩
  change 1≤firstCellRadius Z M r ell V eta tau (sourceIndex (InverseMomentFirstOriginalProfile.originalNorms p) x)
    (dyadIndex <| InverseFirstGlobalCaps.jNorm p x.1)
  rw [←first_dyadic_radius_cell p pool Q _ _ x.1 href]
  exact hone.trans hn

end OAI.SevenEighths.InverseMoment
