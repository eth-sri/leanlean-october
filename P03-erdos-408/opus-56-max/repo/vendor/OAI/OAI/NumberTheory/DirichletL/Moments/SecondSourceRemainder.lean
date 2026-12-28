module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalUniformSource
public import OAI.NumberTheory.DirichletL.Moments.SecondSourceDiagonal
public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform
public import OAI.NumberTheory.DirichletL.Moments.SecondLocalization
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFixedQSource
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalSourceCaps
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFixedQChosenBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalAggregate
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalSourceFamily
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalUniform
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFamily
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic
public import OAI.NumberTheory.DirichletL.Moments.SourceLowerSupport
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalSaved
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalBudget
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalCommonSaving
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPhysicalSaving
public import OAI.NumberTheory.DirichletL.Moments.SecondDyadicRowSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel
public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondSourceRemainder

open CenteredMomentCommonRadialData CenteredMomentCommonWindowColumn CenteredMomentHeckeColumnWindow CenteredMomentSourceMass CenteredMomentExceptionalAmplitudePair RayFourExpansion CenteredMomentFiniteProfileExceptional CenteredMomentSectorLocalization ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u

variable {ι:Type u}[Fintype ι][DecidableEq ι]

open CenteredMomentSecondEnergySplit CenteredMomentOriginalCommonHarmonic CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentOriginalChildEnergy CenteredMomentSecondLocalization CenteredMomentSourceSecondZeroEnergy CenteredMomentSourceInputTailUniform CenteredMomentSupportedTailAggregate EisensteinSchwartzPoisson

theorem original_source_remainder (wlo whi)(hwlo:0<wlo)(hwhi:0≤whi)
    (lo hi:ι→ℝ)(hhi:∀i,0≤hi i)(W)
    (ε δ θ B ξ saving:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hξ:0<ξ):
    ∃J:ℕ,∃Sprofile SΦ:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧
      ∃Cexc Cdiag Ctail:ℝ,0≤Cexc ∧ 0<Cdiag ∧ 0<Ctail ∧
      ∀Q:Ideal O,Q≠0 → Q≠⊤ → Q≤Ideal.span {(72:O)} →
      ∃Kc:ℝ,0<Kc ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(R0 seed:Ideal O),R0≠0 → Squarefree seed → seed≠0 →
      0≤sourceRadius s → sourceRadius s≤Z^B →
      (s.η.modulus.absNorm:ℝ)≤Z^B → (R0.absNorm:ℝ)≤Z^B →
      let S:=finiteColumns (Fintype.piFinset s.pools)
      let β:=coefficient s R0 seed
      ∀χ₀:RayCharacter,∀m:O,m≠0 → goodLambda∣m → (2:O)∣m →
      ∀(Tsec Kphys:ℝ),0<Kphys → volume s.toData≤Z^B → Tsec≤Z^B →
      volume s.toData ^2/Kphys≤Tsec →
      let R:=frequencyRadius Tsec Z ξ
      0<R → R≤Z^B →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ‖sourceGaussEnergy S β (heightCoeff s.η s.t) W Kphys-
        partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)‖/volume s.toData≤
      Cdiag*Kphys*‖paperRadialFourier W 0‖*
        (2*SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*SchwartzMap.seminorm ℝ 0 0 (p.profile 1)* ∏i,s.M i)^2*
        (1+(∏i,hi i)*whi*whi)^(1+ε)* volume s.toData ^ε/(seed.absNorm:ℝ)+
      Cexc*profileFactor Sprofile s p J Q Kc*
        Z^(2*ε+2*δ+2*(5*B+1)*θ-2*max r 0/3)*
        volume s.toData ^(1/3:ℝ)*Kphys^(5/6:ℝ)*((∏i,s.lo i)*wlo*wlo)^(-2/3:ℝ)/(seed.absNorm:ℝ)+
      Ctail* plainControl s (p.profile 0) (p.profile 1) ^2*
        SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*Kphys*Z^(-saving) :=by
  obtain ⟨J,Sprofile,hSp,Cexc,hCexc,hexc⟩:=
    CenteredMomentSecondExceptionalUniformSource.original_exceptional_energy
      wlo whi hwlo hwhi lo hi W ε δ θ B hε hδ hθ hB
  obtain ⟨Cdiag,hCdiag,hdiag⟩:=CenteredMomentSecondSourceDiagonal.actual_second_zero (Fintype.card ι) ε hε
  obtain ⟨SΦ,Ctail,hCtail,htail⟩:=show ∃SΦ:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s:Input ι)(W₁ W₂:𝓢(ℝ,ℂ)),s.W₁=W₁→s.W₂=W₂→ Function.support (W₁:ℝ→ℂ)⊆Set.Icc wlo whi→ Function.support (W₂:ℝ→ℂ)⊆Set.Icc wlo whi→ (∀i,s.hi i≤hi i)→∀(R seed:Ideal O)(Φ:𝓢(ℝ,ℂ))(K Tsec:ℝ), 0<K→volume s.toData≤Z^B→Tsec≤Z^B→ volume s.toData ^2/K≤Tsec→ ‖secondDiscardedEnergy s.η s.t (finiteColumns (Fintype.piFinset s.pools)) (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s R seed) Φ K Tsec Z ξ‖/volume s.toData≤ C* plainControl s W₁ W₂ ^2*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K*Z^(-saving) by
      obtain ⟨Adec,hdecay⟩:=show ∃Adec:ℕ,∀(HN Z V Tsec:ℝ),1≤Z→0<V→V≤Z^B→0<Tsec→Tsec≤Z^B→ V^3*(min 1 (kernelReference Tsec HN) ^2)⁻¹*((1+Z^(ξ/4))^Adec)⁻¹≤ (1+Real.exp (2*HN))^2*Z^(-saving) by
          obtain ⟨Adec,hAdec⟩:=exists_nat_ge ((5*B+saving)/(ξ/4))
          refine ⟨Adec,?_⟩
          intro HN Z V Tsec hZ hV hVcap hT hTcap
          have hz := zero_lt_one.trans_le hZ
          have hk:=kernel_inverse_cap HN Z B Tsec hZ hB hT hTcap
          have hd:=OAI.SevenEighths.CenteredMomentNaturalRadialCutoff.reciprocal_cutoff_bound Z (ξ/4) Adec hz
          calc
            _≤(Z^B)^3*((1+Real.exp (2*HN))^2*(Z^B)^2)*Z^(-(ξ/4)*Adec):=by
              apply mul_le_mul _ hd (by positivity) (by positivity)
              apply mul_le_mul (pow_le_pow_left₀ hV.le hVcap 3) hk
                (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
            _=(1+Real.exp (2*HN))^2*Z^(5*B- ξ/4 *Adec):=by
              rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le]
              norm_num only [Nat.cast_ofNat]
              rw [show Z^(B*3)*((1+Real.exp (2*HN))^2*Z^(B*2))*Z^(-(ξ/4)*Adec)=
                (1+Real.exp (2*HN))^2*(Z^(B*3)*Z^(B*2)*Z^(-(ξ/4)*Adec)) by ring, ←Real.rpow_add hz,←Real.rpow_add hz]
              congr 2
              ring
            _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by
                linarith [(div_le_iff₀ (by linarith)).mp hAdec])) (sq_nonneg _)
      obtain ⟨SΦ,Ctail,hCtail,htail⟩:=second_discarded_energy_bound Adec
      let Cmass:=1+2*128^(Fintype.card ι+2)*(∏i,hi i)*whi^2
      have hprodhi:0≤∏i,hi i:=Finset.prod_nonneg (fun i _=>hhi i)
      have hCmass:0<Cmass:=by positivity
      let HN:=Real.log (max 1 ((∏i,hi i)*whi^2))
      let C:=Cmass^2*Ctail* Real.exp HN ^2*(1+Real.exp (2*HN))^2
      refine ⟨SΦ,C,by positivity,?_⟩
      filter_upwards [eventually_tail_threshold HN ξ hξ] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro s W₁ W₂ he₁ he₂ hs₁ hs₂ hshi R seed Φ K Tsec hK hVcap hTcap hnom
      let V:=volume s.toData
      have hV := OAI.SevenEighths.CenteredMomentSourceInputTailUniform.volume_pos s
      have hT := (div_pos (sq_pos_of_pos hV) hK).trans_le hnom
      have hcontrol:=plainControl_nonneg s W₁ W₂
      have hn (I:Ideal O)(_hI:I∈finiteColumns (Fintype.piFinset s.pools))
          (hI:OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s R seed I≠0): Ideal.absNorm I ≤Real.exp HN*V:=
        (input_column_bound hi whi s W₁ W₂ wlo hwlo he₁ he₂ hs₁ hs₂ hshi R seed I hI).trans
          (mul_le_mul_of_nonneg_right (by
              rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
              simp) hV.le)
      have hsquare:=pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (show ∑I∈finiteColumns (Fintype.piFinset s.pools),‖OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.coefficient s R seed I‖ ≤ Cmass*plainControl s W₁ W₂*V by
          apply (input_mass hi whi hhi hwhi s W₁ W₂ wlo hwlo he₁ he₂ hs₁ hs₂ hshi R seed).trans
          apply mul_le_mul_of_nonneg_right _ hV.le
          linarith) 2
      have hp:0<min 1 (kernelReference Tsec HN):=lt_min zero_lt_one (kernelReference_pos _ _ hT)
      have hzpower:0<Z^(ξ/4):=Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _
      have hden:0< min 1 (kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec:=by positivity
      have hb:=hdecay HN Z V Tsec hZ.1.le hV hVcap hT hTcap
      calc
        _≤ (Cmass*plainControl s W₁ W₂*V)^2*K*(Real.exp HN*V)^2*
            (Ctail*SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ)/
            (min 1 (kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec) /V:=by
          apply div_le_div_of_nonneg_right _ hV.le
          apply (htail s.η s.t _ _
                Φ K V HN Tsec Z 1 ξ hK hV hZ.1 le_rfl hn hnom (by simpa using hZ.2)).trans
          apply div_le_div_of_nonneg_right _ hden.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          gcongr
        _= Cmass^2*Ctail* Real.exp HN ^2* plainControl s W₁ W₂ ^2*
            SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) Φ*K *
            (V^3*(min 1 (kernelReference Tsec HN) ^2)⁻¹*((1+Z^(ξ/4))^Adec)⁻¹):=by
          field_simp [ne_of_gt hV,ne_of_gt hp]
        _≤_:=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _=_:=by ring
  refine ⟨J,Sprofile,SΦ,hSp,Cexc,Cdiag,Ctail,hCexc,hCdiag,hCtail,?_⟩
  intro Q hQ hQt hQ72
  obtain ⟨Kc,hKc,hexc⟩:=hexc Q hQ hQt hQ72
  refine ⟨Kc,hKc,?_⟩
  filter_upwards [hexc,htail] with Z hZ htZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhis hP hw1 hw2 R0 seed hR0 hseed hseed0 hH0 hH hη hR0N S β χ₀ m hm hml hm2
    Tsec Kphys hKphys hVcap hTcap hnom R hR hRcap r hX1 hX2 hY1 hY2
  have hz (i:Fin 2):p.profile i 0=0:=by
    by_contra hn
    exact (not_le_of_gt hwlo) (p.support i hn).1
  have he:=sourceGaussEnergy_localized s.η s.t S β W Kphys Tsec Z ξ hKphys
  rw [show secondRetainedEnergy s.η s.t S β W Kphys Tsec Z ξ= partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)+ partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s) by
      rw [OAI.SevenEighths.CenteredMomentSecondLiveBlock.original_live_blocks s.η s.t S β W Kphys Tsec Z ξ (sourceRadius s) hKphys (fun I _ hn=>(original_column_norm s R0 seed I (by
            rw [hw1]
            exact hz 0) (by
            rw [hw2]
            exact hz 1) hn).2)]
      unfold partEnergy
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [←mul_add,←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro U hU
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [partRows_false]
      exact physicalBlock_filter_split s.η s.t _ β p.val.1 p.val.2 _ _ U
        _ _ W Kphys _ _] at he
  have hd:=hdiag  le_rfl wlo whi hwlo hwhi s p hw1 hw2 R0 seed hseed0
    (Kphys*paperRadialFourier W 0)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hKphys] at hd
  rw [show ∏i,max 0 (s.hi i) =∏i,hi i by
      apply Finset.prod_congr rfl
      intro i _
      rw [hhis i,max_eq_right (hhi i)]] at hd
  rw [show sourceGaussEnergy S β (heightCoeff s.η s.t) W Kphys- partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)= Kphys*paperRadialFourier W 0 *sourceSecondZero S β s.η s.t+ partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)+ secondDiscardedEnergy s.η s.t S β W Kphys Tsec Z ξ by
      rw [he]
      ring]
  calc
    _≤(‖ Kphys*paperRadialFourier W 0 *sourceSecondZero S β s.η s.t‖+
      ‖partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)‖+
      ‖secondDiscardedEnergy s.η s.t S β W Kphys Tsec Z ξ‖)/volume s.toData:=by
      exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) (CenteredMomentExceptionalAmplitudePair.volume_pos s.toData).le
    _=_:=by rw [add_div,add_div]
    _≤_:=by
      apply add_le_add (add_le_add _ (hZ.2 s p hlo hhis hP hw1 hw2 R0 seed hR0 hseed hseed0 hH0 hH hη hR0N
            χ₀ m hm hml hm2 Tsec ξ Kphys hKphys hR hRcap r hX1 hX2 hY1 hY2)) (htZ.2 s (p.profile 0) (p.profile 1) hw1 hw2 (p.support 0) (p.support 1)
            (fun i=>(hhis i).le) R0 seed W Kphys Tsec hKphys hVcap hTcap hnom)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hKphys]
      convert hd using 1 ; ring
