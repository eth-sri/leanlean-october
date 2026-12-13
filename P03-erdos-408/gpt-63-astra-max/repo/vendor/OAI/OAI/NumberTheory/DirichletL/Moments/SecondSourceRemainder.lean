module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalFixedQSource
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalSourceCaps
public import OAI.NumberTheory.DirichletL.Moments.SecondSourceDiagonal
public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalUniformSource
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentSourceMass
open CenteredMomentExceptionalAmplitudePair RayFourExpansion CenteredMomentFiniteProfileExceptional
open CenteredMomentSectorLocalization ConcretePrimeRowBridge

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]
open CenteredMomentSecondEnergySplit CenteredMomentOriginalCommonHarmonic
open CenteredMomentFiniteProfileExceptionalPhysical

theorem original_exceptional_energy (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(W:𝒮ℂ)
    (ε δ θ B:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∃Ck:ℝ,0≤Ck ∧
      ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(R0 seed:HeckeIdeal),R0≠0 → Squarefree seed → seed≠0 → 0≤sourceRadius s → sourceRadius s≤Z^B →
      (s.η.modulus.absNorm:ℝ)≤Z^B → 𝒩 R0≤Z^B →
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=coefficient s R0 seed
      ∀χ₀:RayCharacter,∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      ∀(Tsec ξ Kphys:ℝ),0<Kphys →
      let R:=frequencyRadius Tsec Z ξ
      0<R → R≤Z^B →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ‖partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ <| sourceRadius s‖/volume s.toData≤
        Ck*profileFactor Sprofile s p J Q K*
          Z^(2*ε+2*δ+2*(5*B+1)*θ-2*max r 0/3)*
          (volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*((∏i,s.lo i)*wlo*wlo) ^ᵣ (-2/3)/
          𝒩 seed :=by
  obtain ⟨J,Sprofile,hSp,Ck,hCk,hsource⟩:=
    CenteredMomentSecondExceptionalFixedQSource.original_exceptional_energy
      wlo whi hwlo hwhi lo hi W ε δ θ (5*B+1) B 1 hε hδ hθ (by positivity) hB zero_lt_one
  refine ⟨J,Sprofile,hSp,Ck,hCk,?_⟩
  intro Q hQ hQt hQ72
  obtain ⟨K,hK,hsource⟩:=hsource Q hQ hQt hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hsource,CenteredMomentSecondExceptionalSourceCaps.eventually_source_caps] with Z hZ hcaps
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW1 hW2 R0 seed hR0 hseed hseed0 hH0 hH hη hR0N S β χ₀ m hm hml hm2
    Tsec ξ Kphys hKphys R hR hRN r hX1 hX2 hY1 hY2
  obtain ⟨hHlarge,hcond⟩:=hcaps.2 s.η R0 (sourceRadius s) R B hB hH0 hR.le hη hR0N hH hRN
  exact hZ.2 s p hlo hhi hP hW1 hW2 R0 seed hR0 hseed hseed0 hHlarge χ₀ m hm hml hm2
    Tsec ξ Kphys hKphys hR (by simpa using hRN) hcond r hX1 hX2 hY1 hY2

end OAI.SevenEighths.CenteredMomentSecondExceptionalUniformSource

namespace OAI.SevenEighths.CenteredMomentSecondSourceRemainder
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentHeckeColumnWindow
open CenteredMomentSourceMass CenteredMomentExceptionalAmplitudePair RayFourExpansion
open CenteredMomentFiniteProfileExceptional CenteredMomentSectorLocalization ConcretePrimeRowBridge

local instance {ι:Type*}:DecidableEq (ι⊕Fin 2):=Classical.decEq _

universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]
open CenteredMomentSecondEnergySplit CenteredMomentOriginalCommonHarmonic
open CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentOriginalChildEnergy
open CenteredMomentSecondLocalization CenteredMomentSourceSecondZeroEnergy
open CenteredMomentSourceInputTailUniform CenteredMomentSupportedTailAggregate
open EisensteinSchwartzPoisson

theorem original_source_remainder (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)
    (lo hi:ι→ℝ)(hhi:∀i,0≤hi i)(W:𝒮ℂ)
    (ε δ θ B ξ saving:ℝ)(hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hξ:0<ξ):
    ∃J:ℕ,∃Sprofile SΦ:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧
      ∃Cexc Cdiag Ctail:ℝ,0≤Cexc ∧ 0<Cdiag ∧ 0<Ctail ∧
      ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ →
      ∃Kc:ℝ,0<Kc ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(R0 seed:HeckeIdeal),R0≠0 → Squarefree seed → seed≠0 →
      0≤sourceRadius s → sourceRadius s≤Z^B →
      (s.η.modulus.absNorm:ℝ)≤Z^B → 𝒩 R0≤Z^B →
      let S:=finiteColumns <| Fintype.piFinset s.pools
      let β:=coefficient s R0 seed
      ∀χ₀:RayCharacter,∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      ∀(Tsec Kphys:ℝ),0<Kphys → volume s.toData≤Z^B → Tsec≤Z^B →
      (volume s.toData)^2/Kphys≤Tsec →
      let R:=frequencyRadius Tsec Z ξ
      0<R → R≤Z^B →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ‖sourceGaussEnergy S β (heightCoeff s.η s.t) W Kphys-
        partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)‖/volume s.toData≤
      Cdiag*Kphys*‖paperRadialFourier W 0‖*
        (2*SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*SchwartzMap.seminorm ℝ 0 0 (p.profile 1)*(∏i,s.M i))^2*
        (1+(∏i,hi i)*whi*whi)^(1+ε)*(volume s.toData)^ε/𝒩 seed+
      Cexc*profileFactor Sprofile s p J Q Kc*
        Z^(2*ε+2*δ+2*(5*B+1)*θ-2*max r 0/3)*
        (volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*((∏i,s.lo i)*wlo*wlo) ^ᵣ (-2/3)/𝒩 seed+
      Ctail*(plainControl s (p.profile 0) <| p.profile 1)^2*
        SΦ.sup (schwartzSeminormFamily ℝ ℝ ℂ) W*Kphys*Z^(-saving):=by
  obtain ⟨J,Sprofile,hSp,Cexc,hCexc,hexc⟩:=
    CenteredMomentSecondExceptionalUniformSource.original_exceptional_energy
      wlo whi hwlo hwhi lo hi W ε δ θ B hε hδ hθ hB
  obtain ⟨Cdiag,hCdiag,hdiag⟩:=CenteredMomentSecondSourceDiagonal.actual_second_zero (Fintype.card ι) ε hε
  obtain ⟨SΦ,Ctail,hCtail,htail⟩:=second_input_tail_arbitrary_saving hi wlo whi B ξ saving hhi hwlo hwhi hB hξ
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
  have hz1:s.W₁ 0=0:=by rw [hw1];exact hz 0
  have hboundI:∀I∈S,β I≠0→𝒩 I≤sourceRadius s:=
    fun I _ hn=>(original_column_norm s R0 seed I hz1 (by rw [hw2];exact hz 1) hn).2
  have he:=sourceGaussEnergy_localized s.η s.t S β W Kphys Tsec Z ξ hKphys
  rw [original_energy_split s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s) hKphys hboundI] at he
  have hrem:sourceGaussEnergy S β (heightCoeff s.η s.t) W Kphys-
      partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)=
      ((Kphys:ℂ)*paperRadialFourier W 0)*sourceSecondZero S β s.η s.t+
      partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)+
      secondDiscardedEnergy s.η s.t S β W Kphys Tsec Z ξ:=by rw [he];ring
  have hd:=hdiag (ι:=ι) le_rfl wlo whi hwlo hwhi s p hw1 hw2 R0 seed hseed0
    <| (Kphys:ℂ)*paperRadialFourier W 0
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hKphys] at hd
  rw [show (∏i,max 0 (s.hi i))=∏i,hi i by
    apply Finset.prod_congr rfl
    intro i _
    rw [hhis i,max_eq_right <| hhi i]] at hd
  have hex:=hZ.2 s p hlo hhis hP hw1 hw2 R0 seed hR0 hseed hseed0 hH0 hH hη hR0N
    χ₀ m hm hml hm2 Tsec ξ Kphys hKphys hR hRcap r hX1 hX2 hY1 hY2
  have ht:=htZ.2 s (p.profile 0) (p.profile 1) hw1 hw2 (p.support 0) (p.support 1)
    (fun i=>(hhis i).le) R0 seed W Kphys Tsec hKphys hVcap hTcap hnom
  rw [hrem]
  calc
    _≤(‖((Kphys:ℂ)*paperRadialFourier W 0)*sourceSecondZero S β s.η s.t‖+
      ‖partEnergy true s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ <| sourceRadius s‖+
      ‖secondDiscardedEnergy s.η s.t S β W Kphys Tsec Z ξ‖)/volume s.toData:=div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        <| add_le_add (norm_add_le _ _) le_rfl) (CenteredMomentExceptionalAmplitudePair.volume_pos s.toData).le
    _=_:=by rw [add_div,add_div]
    _≤_:=by
      apply add_le_add (add_le_add _ hex) ht
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hKphys]
      convert hd using 1 ; ring

end OAI.SevenEighths.CenteredMomentSecondSourceRemainder
