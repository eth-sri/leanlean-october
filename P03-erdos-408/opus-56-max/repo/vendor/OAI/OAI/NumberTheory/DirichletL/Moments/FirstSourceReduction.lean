module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedNorm
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstRemainder

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstSourceReduction

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic CenteredMomentSourceMass CenteredMomentSourceRow CenteredMomentExceptionalAmplitudePair CenteredMomentSourceInputTailUniform CenteredMomentFirstRetainedNorm CenteredMomentFirstSectorTransform CenteredMomentFirstSectors

open CenteredMomentActiveSource (activeSource)

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

def physicalMass (s:Input ι)(R seed:Ideal O)(m A:O)(Φ)(K Z ξ) :=
  let β:=coefficient s R seed
  let T:=activeSource (finiteColumns (Fintype.piFinset s.pools)) β
  ∑p:commonLabels (supportedColumns T) (supportedColumns T),
    sectorMass s R seed m A s.t T p.val.1 p.val.2
      (commonLabels_supported T p).1 (commonLabels_supported T p).2 Φ K
      (volume s.toData) Z ξ

theorem original_first_physical_reduction (hi:ι→ℝ)(wlo whi B ε ξ saving:ℝ)
    (hhi:∀i,0≤hi i)(hwlo:0<wlo)(hwhi:0≤whi)(hB:0≤B)(hε:0<ε)(hξ:0<ξ):
    ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧ 0<Ctail ∧
      ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),
      s.W₁=W₁→s.W₂=W₂→Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→(∀i,s.hi i≤hi i)→
      ∀(m A:O),ConcretePrimeRowBridge.goodLambda∣m→(2:O)∣m→
      ∀(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K:ℝ),0<K→
      volume s.toData≤Z^B→K⁻¹≤Z^B→
      ‖finiteHeckeEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools))
          (coefficient s R seed) Φ K‖/volume s.toData≤
      physicalMass s R seed m A Φ K Z ξ/volume s.toData+
      Cdiag* plainControl s W₁ W₂ ^2*Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^ε+
      Ctail* plainControl s W₁ W₂ ^2*Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving):=by
  obtain ⟨Sdiag,Stail,Cdiag,Ctail,hCdiag,hCtail,hrem⟩:=
    show ∃Sdiag Stail:Finset (ℕ×ℕ),∃Cdiag Ctail:ℝ,0<Cdiag ∧ 0<Ctail ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)), s.W₁=W₁→s.W₂=W₂→Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→(∀i,s.hi i≤hi i)→ ∀(m A:O),ConcretePrimeRowBridge.goodLambda∣m→(2:O)∣m→ ∀(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K:ℝ),0<K→ volume s.toData≤Z^B→K⁻¹≤Z^B→ ‖finiteHeckeEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K- CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K (volume s.toData) Z ξ‖/volume s.toData≤ Cdiag* plainControl s W₁ W₂ ^2*Sdiag.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^ε+ Ctail* plainControl s W₁ W₂ ^2*Stail.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving) by
        obtain ⟨Sdiag,Cdiag,hCdiag,hdiag⟩:=show ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀Z:ℝ,1≤Z→ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),s.W₁=W₁→s.W₂=W₂→ Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→ (∀i,s.hi i≤hi i)→volume s.toData≤Z^B→ ∀(m A:O)(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K:ℝ),0≤K→ ‖OAI.SevenEighths.CenteredMomentFirstLocalization.zeroEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K‖/volume s.toData≤ C* plainControl s W₁ W₂ ^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^ε by
            let δ:=ε/(B+1)
            have hδ:0<δ:=by positivity
            obtain ⟨SΦ,C,hC,hb⟩:=show ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),s.W₁=W₁→s.W₂=W₂→ Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→ (∀i,s.hi i≤hi i)→∀(m A:O)(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K:ℝ),0≤K→ ‖OAI.SevenEighths.CenteredMomentFirstLocalization.zeroEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K‖/volume s.toData≤ C* plainControl s W₁ W₂ ^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K* volume s.toData ^δ by
                obtain ⟨C₀,hC₀,hb⟩:=show ∃C:ℝ,0<C ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),s.W₁=W₁→s.W₂=W₂→ Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→ (∀i,s.hi i≤hi i)→∀(m A:O)(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K:ℝ),0≤K→ ‖OAI.SevenEighths.CenteredMomentFirstLocalization.zeroEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K‖/volume s.toData≤ C* plainControl s W₁ W₂ ^2*K*‖OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ 0‖* volume s.toData ^δ by
                    obtain ⟨C₀,hC₀,hbound⟩:=OAI.SevenEighths.CenteredMomentSupportedZeroEnergy.active_tuple_zero_energy_bound (Fintype.card ι) δ hδ
                    let L:=1+(∏i,hi i)*whi^2
                    have hprod:0≤∏i,hi i:=Finset.prod_nonneg (fun i _=>hhi i)
                    refine ⟨4*C₀*L^(1+δ),by positivity,?_⟩
                    intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK
                    let V:=volume s.toData
                    have hV:0<V:=OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s
                    let β:=OAI.SevenEighths.CenteredMomentSourceProfileMass.profileCoefficient R s.ν s.W s.P W₁ W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
                    have hc:coefficient s R seed=finiteColumnCoefficient (Fintype.piFinset s.pools) β:=by
                      unfold coefficient;grind
                    have hcontrol:=plainControl_nonneg s W₁ W₂
                    have hβ (v:OAI.SevenEighths.CenteredMomentAddedZeroUniform.Tuple ι):‖β v‖≤2*plainControl s W₁ W₂:=by
                      have hb:=OAI.SevenEighths.CenteredMomentSourceZeroEnergy.profileCoefficient_norm_le R s.ν s.ν_bound s.W s.P s.M W₁ W₂
                        (SchwartzMap.seminorm ℝ 0 0 W₁) (SchwartzMap.seminorm ℝ 0 0 W₂)
                        (fun i=>zero_le_one.trans (s.M_ge_one i)) (apply_nonneg _ _) (apply_nonneg _ _)
                        s.W_bound (SchwartzMap.norm_le_seminorm ℝ W₁) (SchwartzMap.norm_le_seminorm ℝ W₂)
                        s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed v
                      exact hb.trans_eq (by dsimp [plainControl];ring)
                    have hz (i:ι):s.W i 0=0:=by
                      by_contra hn
                      exact (not_le_of_gt (s.lo_pos i)) (s.support i hn).1
                    have hzW (W:𝓢(ℝ,ℂ))(hs:Function.support (W:ℝ→ℂ)⊆Set.Icc wlo whi):W 0=0:=by
                      by_contra hn
                      exact (not_le_of_gt hwlo) (hs hn).1
                    have hN (v:OAI.SevenEighths.CenteredMomentAddedZeroUniform.Tuple ι)(hv:β v≠0):OAI.SevenEighths.CenteredMomentAddedZeroUniform.finiteTupleProduct v≠0 ∧
                        (Ideal.absNorm (OAI.SevenEighths.CenteredMomentAddedZeroUniform.finiteTupleProduct v):ℝ)≤L*V:=by
                      have hp:=OAI.SevenEighths.CenteredMomentSourceZeroEnergy.profileCoefficient_product_bound R s.ν s.W s.P hi W₁ W₂ whi whi
                        s.X₁ s.X₂ s.Y₁ s.Y₂ (s.X₁*s.X₂) 1 1 seed
                        s.P_pos s.X₁_pos s.X₂_pos s.Y₁_pos s.Y₂_pos one_ne_zero one_ne_zero rfl s.same_product
                        hz (hzW W₁ hs₁) (hzW W₂ hs₂) (fun i x hx=>((s.support i hx).2).trans (hshi i))
                        (fun x hx=>(hs₁ hx).2) (fun x hx=>(hs₂ hx).2) v hv
                      refine ⟨hp.1,hp.2.trans ?_⟩
                      simp only [map_one,Nat.cast_one,one_mul,div_one]
                      change (∏i,hi i)*whi*whi*(s.X₁*s.X₂)* ∏i,s.P i ≤_
                      have hh:0≤V:=hV.le
                      dsimp [L,V,volume] at *
                      nlinarith
                    rw [hc]
                    by_cases hsmall:L*V<1
                    · rw [show OAI.SevenEighths.CenteredMomentFirstLocalization.zeroEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (finiteColumnCoefficient (Fintype.piFinset s.pools) β) Φ K=0 by
                        have hb (v : OAI.SevenEighths.CenteredMomentAddedZeroUniform.Tuple ι) (hv : v∈ Fintype.piFinset s.pools) : β v=0 := by
                          by_contra hn
                          have hh := (fun v _ hv=>hN v hv) v hv hn
                          have hnorm : (1:ℝ)≤Ideal.absNorm (OAI.SevenEighths.CenteredMomentAddedZeroUniform.finiteTupleProduct v) := by
                            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hh.1)
                          linarith
                        have hc (I : Ideal O) : finiteColumnCoefficient (Fintype.piFinset s.pools) β I=0 := by
                          unfold finiteColumnCoefficient
                          exact Finset.sum_eq_zero (fun v hv => hb v (Finset.mem_filter.mp hv).1)
                        simp only [OAI.SevenEighths.CenteredMomentFirstLocalization.zeroEnergy,hc,zero_mul,star_zero,mul_zero,Finset.sum_const_zero],norm_zero,zero_div]
                      positivity
                    apply (div_le_div_of_nonneg_right (hbound (le_refl (Fintype.card ι)) s.η m A s.t (Fintype.piFinset s.pools) β Φ
                          (L*V) K (2*plainControl s W₁ W₂) (le_of_not_gt hsmall) hK (by positivity)
                          (fun v _ _=>hβ v) (fun I _ hI=>by
                            obtain ⟨v,hv,hn,he⟩:=OAI.SevenEighths.CenteredMomentSupportedZeroEnergy.finiteColumnCoefficient_witness _ _ I hI
                            rw [←he];exact (hN v hn).2)) hV.le).trans_eq
                    have hp:(L*V)^(1+δ)/V=L^(1+δ)*V^δ:=by
                      rw [Real.mul_rpow (show 0<L by positivity).le hV.le,Real.rpow_add hV,Real.rpow_one]
                      field_simp
                    grind
                obtain ⟨SΦ,D,hD,hd⟩:=OAI.EisensteinSchwartzPoisson.paperRadialFourier_euler_source_weighted_bound 0 0
                refine ⟨SΦ,C₀*D,mul_pos hC₀ hD,?_⟩
                intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK
                have hf:‖OAI.EisensteinSchwartzPoisson.paperRadialFourier Φ 0‖≤D*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ:=by
                  simpa only [LocalLogFourier.eulerDeriv,iteratedDeriv_zero,pow_zero,one_mul,zero_mul] using
                    hd Φ 0 le_rfl 0 le_rfl
                have hVp:0≤ volume s.toData ^δ:=Real.rpow_nonneg (OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s).le _
                apply (hb s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK).trans
                calc
                  _≤C₀* plainControl s W₁ W₂ ^2*K*(D*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)*
                      volume s.toData ^δ:=by gcongr
                  _=_:=by ring
            refine ⟨SΦ,C,hC,?_⟩
            intro Z hZ s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi hV m A R seed Φ K hK
            exact (hb s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK).trans
              (mul_le_mul_of_nonneg_left (by
                  calc
                    _≤_:=Real.rpow_le_rpow (OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s).le hV hδ.le
                    _=_:=(Real.rpow_mul (zero_le_one.trans hZ) B δ).symm
                    _≤_:=Real.rpow_le_rpow_of_exponent_le hZ (by
                      have hh:δ*(B+1)=ε:=by grind
                      nlinarith)) (by positivity))
        obtain ⟨Stail,Ctail,hCtail,htail⟩:=show ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),s.W₁=W₁→s.W₂=W₂→ Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→ (∀i,s.hi i≤hi i)→∀(m A:O)(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K:ℝ), 0<K→volume s.toData≤Z^B→K⁻¹≤Z^B→ ‖CenteredMomentFirstSectorLocalization.discardedEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K (volume s.toData) Z ξ‖/volume s.toData≤ C* plainControl s W₁ W₂ ^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving) by
            obtain ⟨S,C,hC,htail⟩ := show ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),s.W₁=W₁→s.W₂=W₂→ Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→ (∀i,s.hi i≤hi i)→∀(m A:O)(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K Tsec:ℝ), 0<K→volume s.toData≤Z^(3*B)→Tsec≤Z^(3*B)→ volume s.toData ^2/K≤Tsec→ ‖CenteredMomentFirstSectorLocalization.discardedEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K (volume s.toData) Z ξ‖/volume s.toData≤ C* plainControl s W₁ W₂ ^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving) by
                obtain ⟨Adec,hdecay⟩:=OAI.SevenEighths.CenteredMomentSourceInputFirstTailUniform.choose_first_tail_order (3*B) ξ saving (by positivity) hξ
                obtain ⟨SΦ,Ctail,hCtail,htail⟩:=OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail.local_discarded_energy_bound Adec 1 zero_lt_one
                let Cmass:=1+2*128^(Fintype.card ι+2)*(∏i,hi i)*whi^2
                have hprodhi:0≤∏i,hi i:=Finset.prod_nonneg (fun i _=>hhi i)
                have hCmass:0<Cmass:=by positivity
                let HN:=Real.log (max 1 ((∏i,hi i)*whi^2))
                let C:=Cmass^2*Ctail* Real.exp HN *(1+Real.exp (2*HN))^2
                refine ⟨SΦ,C,by positivity,?_⟩
                filter_upwards [eventually_tail_threshold HN ξ hξ] with Z hZ
                refine ⟨hZ.1,?_⟩
                intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K Tsec hK hVcap hTcap hnom
                let V:=volume s.toData
                have hV := OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s
                have hT := (div_pos (sq_pos_of_pos hV) hK).trans_le hnom
                have hmass:=input_mass hi whi hhi hwhi s W₁ W₂ wlo hwlo he₁ he₂ hs₁ hs₂ hshi R seed
                have hcontrol:=plainControl_nonneg s W₁ W₂
                have hn (I:Ideal O)(_hI:I∈finiteColumns (Fintype.piFinset s.pools))
                    (hI:coefficient s R seed I≠0): Ideal.absNorm I ≤Real.exp HN*V:=
                  (input_column_bound hi whi s W₁ W₂ wlo hwlo he₁ he₂ hs₁ hs₂ hshi R seed I hI).trans
                    (mul_le_mul_of_nonneg_right (by
                        rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
                        simp) hV.le)
                have ht:=htail s.η m A s.t _ _
                  Φ K V HN Tsec Z 1 ξ hK hV hZ.1 le_rfl hn
                  hnom (by simpa using hZ.2)
                simp only [Real.rpow_one] at ht
                have hp:0<min 1 (OAI.SevenEighths.CenteredMomentSectorLocalization.kernelReference Tsec HN):=lt_min zero_lt_one (OAI.SevenEighths.CenteredMomentSectorLocalization.kernelReference_pos _ _ hT)
                have hzpower:0<Z^(ξ/4):=Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _
                have hden:0< min 1 (OAI.SevenEighths.CenteredMomentSectorLocalization.kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec:=by positivity
                have hb:=hdecay HN Z V Tsec hZ.1.le hV hVcap hT hTcap
                calc
                  _≤ (Cmass*plainControl s W₁ W₂*V)^2*K*(Real.exp HN*V)*
                      (Ctail*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
                      (min 1 (OAI.SevenEighths.CenteredMomentSectorLocalization.kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec) /V:=by
                    apply div_le_div_of_nonneg_right _ hV.le
                    apply ht.trans
                    apply div_le_div_of_nonneg_right _ hden.le
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (show ∑I∈finiteColumns (Fintype.piFinset s.pools),‖coefficient s R seed I‖ ≤ Cmass*plainControl s W₁ W₂*V by
                              apply hmass.trans
                              apply mul_le_mul_of_nonneg_right _ hV.le
                              linarith) 2) (mul_nonneg (Real.exp_pos HN).le hV.le)) hK.le).trans_eq
                      (by ring)
                  _= Cmass^2*Ctail* Real.exp HN * plainControl s W₁ W₂ ^2*
                      SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K *
                      (V^2*(min 1 (OAI.SevenEighths.CenteredMomentSectorLocalization.kernelReference Tsec HN) ^2)⁻¹*((1+Z^(ξ/4))^Adec)⁻¹):=by
                    field_simp [ne_of_gt hV,ne_of_gt hp]
                  _≤_:=
                    mul_le_mul_of_nonneg_left hb (by positivity)
                  _=_:=by ring
            refine ⟨S,C,hC,?_⟩
            filter_upwards [htail] with Z hZ
            refine ⟨hZ.1,?_⟩
            intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK hV hKi
            have hz := zero_lt_one.trans hZ.1
            exact hZ.2 s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K _ hK (hV.trans
                  (Real.rpow_le_rpow_of_exponent_le hZ.1.le (by linarith))) (by
                rw [div_eq_mul_inv]
                apply (mul_le_mul (pow_le_pow_left₀ (OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s).le hV 2) hKi (inv_nonneg.mpr hK.le) (by positivity)).trans_eq
                rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_add hz]
                ring) le_rfl
        refine ⟨Sdiag,Stail,Cdiag,Ctail,hCdiag,hCtail,?_⟩
        filter_upwards [htail] with Z hZ
        refine ⟨hZ.1,?_⟩
        intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A hml hm2 R seed Φ K hK hVcap hKi
        rw [CenteredMomentFirstSectorLocalization.finiteHeckeEnergy_sector_localized
          s.η m A s.t hml hm2 (finiteColumns (Fintype.piFinset s.pools))
          (coefficient s R seed) Φ K (volume s.toData) Z ξ hK, show ∀a b c:ℂ,a+b+c-b=a+c by intros;ring]
        exact ((div_le_div_of_nonneg_right (norm_add_le _ _) (OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s).le).trans_eq
          (add_div _ _ _)).trans (add_le_add (hdiag Z hZ.1.le s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi hVcap m A R seed Φ K hK.le) (hZ.2 s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A R seed Φ K hK hVcap hKi))
  refine ⟨Sdiag,Stail,Cdiag,Ctail,hCdiag,hCtail,?_⟩
  filter_upwards [hrem] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A hml hm2 R seed Φ K hK hVcap hKi
  have hz (W:𝓢(ℝ,ℂ))(hs:Function.support W⊆Set.Icc wlo whi):W 0=0:=by
    by_contra hn
    exact (not_le_of_gt hwlo) (hs hn).1
  have hr:=original_retained_norm s R seed (he₁.symm ▸ hz W₁ hs₁) (he₂.symm ▸ hz W₂ hs₂)
    m A s.t (finiteColumns (Fintype.piFinset s.pools)) Φ K (volume s.toData) Z ξ hK
  change ‖CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A s.t
    (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K
      (volume s.toData) Z ξ‖≤physicalMass s R seed m A Φ K Z ξ at hr
  have hdiv:=div_le_div_of_nonneg_right (norm_le_norm_sub_add
        (finiteHeckeEnergy s.η m A s.t (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K)
        (CenteredMomentFirstSectorLocalization.retainedEnergy s.η m A s.t
          (finiteColumns (Fintype.piFinset s.pools)) (coefficient s R seed) Φ K (volume s.toData) Z ξ)) (volume_pos s).le
  rw [add_div] at hdiv
  linarith [hZ.2 s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi m A hml hm2 R seed Φ K hK hVcap hKi, div_le_div_of_nonneg_right hr (volume_pos s).le]
