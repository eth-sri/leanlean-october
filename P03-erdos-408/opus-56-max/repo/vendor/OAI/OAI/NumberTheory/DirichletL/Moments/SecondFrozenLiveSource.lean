module

public import OAI.NumberTheory.DirichletL.Moments.SecondFrozenRatioCost
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptionalAggregate
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

@[expose] public noncomputable section

namespace OAI

open Filter SevenEighths.CenteredMomentSecondNonexceptionalScalar

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondFrozenLiveSource

open HeckeFamily RayFourExpansion CenteredMomentCommonRadialData CenteredMomentSourceMass CenteredMomentOriginalCommonHarmonic CenteredMomentSecondFrozenRatioCost CenteredMomentSecondNonexceptionalChosenBlock CenteredMomentSecondExceptionalFamily CenteredMomentSecondRetainedAggregate CenteredMomentSecondBlockAggregate CenteredMomentSecondBlockHarmonicMass CenteredMomentSecondLiveBlock CenteredMomentSecondEnergySplit CenteredMomentActiveSource CenteredMomentSecondPhysicalBlock CenteredMomentCanonicalFirst CenteredMomentSectorLocalization CenteredMomentSecondSectorColumns CenteredMomentCommonHeightEnvelope CenteredMomentCommonRadialPointwise CenteredMomentCommonAllocationSum ConcretePrimeRowBridge CenteredMomentExceptionalAmplitudePair CenteredMomentMobiusRegroup CenteredMomentRadialEligibleEnergy CenteredMomentSecondWindowBudget CenteredMomentSecondActivePhysicalDictionary CenteredMomentSourceLiveColumn CenteredMomentSecondRetainedRatioScalar

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

theorem original_nonexceptional_energy (lo hi:ι→ℝ)(W:𝓢(ℝ,ℂ))(J₁ J₂:ℕ)
    (B L Cr δ ε:ℝ)(hB:0≤B)(hL:0≤L)(hCr:0<Cr)(hδ:0<δ)(hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀s:Input ι,(∀i,s.lo i=lo i)→(∀i,s.hi i=hi i)→
      s.W₁ 0=0→s.W₂ 0=0→0≤sourceRadius s→sourceRadius s≤Z^B→
    ∀R0 seed:Ideal O,Squarefree seed→seed≠0→
    let S:=finiteColumns (Fintype.piFinset s.pools)
    let β:=coefficient s R0 seed
    ∃τ:(q:ActiveLabel S β)→Finset (CommonIndex q.val.1 q.val.2)→RayCharacter→Character,
    (∀q U,Family s.η q.val.1 q.val.2
      (commonLabels_supported (activeSource S β) _ _ q.property).1
      (commonLabels_supported (activeSource S β) _ _ q.property).2 U (τ q U)) ∧
    ∀(χ₀:RayCharacter)(Q:Ideal O)(m:O),Q≤Ideal.span {(72:O)}→
      m≠0→goodLambda∣m→(2:O)∣m→
    ∀Kphys Tsec ξ:ℝ,0<Kphys→frequencyRadius Tsec Z ξ≤Cr*Z^L→
    ∀E₁ E₂:ℝ,0≤E₁→0≤E₂→
    (∀q∈liveLabels s.η S β,∀U:Finset (CommonIndex q.val.1 q.val.2),
      ∀n:SourceBlocks q.val.1 q.val.2 U Kphys (frequencyRadius Tsec Z ξ) (sourceRadius s),
      physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
        (partRows false s.η χ₀ Q m q.val.1 q.val.2 U (frequencyRadius Tsec Z ξ)) W Kphys
        (fun i=>(n i:ℤ))≠0→
      ∀D0∈divisorPool Finset.univ (fun J:sectorPool q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).2.1 S=>(J:Ideal O)),
      (D0.absNorm:ℝ)≤sourceRadius s/(q.val.2.absNorm:ℝ)→Squarefree D0→
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools q.val.1,
      frozenCoefficient b.val q.val.1 R0 s.ν s.W s.P≠0 →
      ∀a∈(commonData (withHeight s (τ q U χ) v) q.val.1 R0 b).toSource.active D0,
      childEnergy (commonData (withHeight s (τ q U χ) v) q.val.1 R0 b)
        (canonicalRadial (τ q U χ) Q (fun i=>(n i:ℤ))) D0 a≤
          E₁*childEnvelope s.η q.val.1 q.val.2 U (fun i=>(n i:ℤ))*
          max 1 (1/retainedRatio (fun i=>(n i:ℤ))) ^((1:ℝ)/6)*(1+‖v‖)^(2*J₁))→
    (∀q∈liveLabels s.η S β,∀U:Finset (CommonIndex q.val.1 q.val.2),
      ∀n:SourceBlocks q.val.1 q.val.2 U Kphys (frequencyRadius Tsec Z ξ) (sourceRadius s),
      physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).1
        (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
        (partRows false s.η χ₀ Q m q.val.1 q.val.2 U (frequencyRadius Tsec Z ξ)) W Kphys
        (fun i=>(n i:ℤ))≠0→
      ∀D0∈divisorPool Finset.univ (fun J:sectorPool q.val.2
        (commonLabels_supported (activeSource S β) _ _ q.property).2.1 S=>(J:Ideal O)),
      (D0.absNorm:ℝ)≤sourceRadius s/(q.val.2.absNorm:ℝ)→Squarefree D0→
      ∀χ:RayCharacter,∀v:ℝ,∀b:actualAllocations s.pools q.val.2,
      frozenCoefficient b.val q.val.2 R0 s.ν s.W s.P≠0 →
      ∀a∈(commonData (withHeight s (τ q U χ) v) q.val.2 R0 b).toSource.active D0,
      childEnergy (commonData (withHeight s (τ q U χ) v) q.val.2 R0 b)
        (canonicalRadial (τ q U χ) Q (fun i=>(n i:ℤ))) D0 a≤
          E₂*childEnvelope s.η q.val.1 q.val.2 U (fun i=>(n i:ℤ))*
          max 1 (1/retainedRatio (fun i=>(n i:ℤ))) ^((1:ℝ)/6)*(1+‖v‖)^(2*J₂))→
    ‖partEnergy false s.η χ₀ Q m s.t S β W Kphys Tsec Z ξ (sourceRadius s)‖/volume s.toData≤
      C*Z^(2*δ+ε)*profileCost s*(s.η.modulus.absNorm:ℝ)*sourceRadius s*
        Real.sqrt (E₁*E₂)*heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂/
          (seed.absNorm:ℝ) := by
  obtain ⟨Ck,hCk,hblock⟩:=actual_canonical_child_ratio_cost lo hi W J₁ J₂ B δ hB hδ
  obtain ⟨Cm,hCm,hmass⟩:=show ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop, ∀(seed:Ideal O),Squarefree seed → seed≠0 → ∀(S:Finset (Ideal O))(β:Ideal O→ℂ), (∀I∈S,β I≠0→seed∣I) → (∀I∈S,β I≠0→(I.absNorm:ℝ)≤Z^B) → ∀(exceptional:Bool)(η:Character)(χ:RayCharacter)(Q:Ideal O)(m:O)(t:ℝ)(W:𝓢(ℝ,ℂ)) (K Tsec ξ H V E:ℝ),0<K → frequencyRadius Tsec Z ξ≤Cr*Z^L → H≤Z^B → 0<V → 0≤E → (∀p∈liveLabels η S β,∀U:Finset (CommonIndex p.val.1 p.val.2), ∀n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H, ‖physicalBlock η t (activeSource S β) β p.val.1 p.val.2 (commonLabels_supported (activeSource S β) _ _ p.property).1 (commonLabels_supported (activeSource S β) _ _ p.property).2 U (frequencyRadius Tsec Z ξ) (partRows exceptional η χ Q m p.val.1 p.val.2 U (frequencyRadius Tsec Z ξ)) W K (fun i=>(n i:ℤ))‖/V≤E*pairWeight p.val.1 p.val.2) → ‖partEnergy exceptional η χ Q m t S β W K Tsec Z ξ H‖/V≤E*(C*Z^ε/(seed.absNorm:ℝ)) by
      obtain ⟨C,hC,hmass⟩:=show ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop, ∀seed:Ideal O,Squarefree seed → seed≠0 → ∀(S:Finset (Ideal O))(β:Ideal O→ℂ), (∀I∈S,β I≠0 → seed∣I) → (∀I∈S,β I≠0 → (I.absNorm:ℝ)≤Z^B) → ∀K R H:ℝ,0<K → R≤Cr*Z^L → H≤Z^B → ∑q : ActiveBlocks S β K R H,pairWeight q.1.1.val.1 q.1.1.val.2 ≤ C*Z^ε/(seed.absNorm:ℝ) by
          obtain ⟨C₁,hC₁,hmass⟩:=show ∃C:ℝ,0<C ∧ ∀Z:ℝ,2≤Z → ∀seed:Ideal O,Squarefree seed → seed≠0 → ∀(S:Finset (Ideal O))(β:Ideal O→ℂ), (∀I∈S,β I≠0 → seed∣I) → (∀I∈S,β I≠0 → (I.absNorm:ℝ)≤Z^B) → ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2), pairWeight p.val.1 p.val.2 ≤C*Z^(ε/2)/(seed.absNorm:ℝ) by
              obtain ⟨C,hC,hb⟩:=show ∃C : ℝ,0<C ∧ ∀Z : ℝ,2≤Z → ∀s : Ideal O,Squarefree s → s≠0 → ∀S : Finset OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Label,(∀v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Valid s v) → (∀v∈S,(v.1.1.absNorm:ℝ)≤Z^B ∧ (v.1.2.absNorm:ℝ)≤Z^B) → ∑v∈S,1/Real.sqrt ((v.1.1.absNorm:ℝ)*v.1.2.absNorm) ≤C*Z^(ε/2)/(s.absNorm:ℝ) by
                  let e : ℝ := ε/2 /(6*(B+1))
                  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀Z : ℝ,1≤Z → ∀s : Ideal O,Squarefree s → s≠0 → ∀S : Finset OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Label,(∀v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Valid s v) → (∀v∈S,(v.1.1.absNorm:ℝ)≤Z^B ∧ (v.1.2.absNorm:ℝ)≤Z^B) → ∑v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.weight v ≤C*Z^(3*B*e)*(1+Real.log Z)^2/(s.absNorm:ℝ) by
                      have he : 0<e := (by positivity)
                      obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀(s : Ideal O),Squarefree s → s≠0 → ∀(S : Finset OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Label),(∀v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.Valid s v) → ∀Y T₁ T₂ : ℝ, 0<T₁ → 0<T₂ → min T₁ T₂≤Y → (∀v∈S,(v.1.1.absNorm:ℝ)≤Y ∧ (v.1.2.absNorm:ℝ)≤Y) → (∀v∈S,T₁≤(v.1.1.absNorm:ℝ) ∧ (v.1.1.absNorm:ℝ)<2*T₁ ∧ T₂≤(v.1.2.absNorm:ℝ) ∧ (v.1.2.absNorm:ℝ)<2*T₂) → ∑v∈S,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.weight v ≤C*Y^(3*e)/(s.absNorm:ℝ) by
                          obtain ⟨C,hC,hcount⟩ := OAI.SevenEighths.CenteredMomentRankinLabels.partitioned_common_pair_count e e he he
                          refine ⟨C*2^(1+e),by positivity,?_⟩
                          intro s hs hs0 S hS Y T₁ T₂ hT₁ hT₂ hTY hN hshell
                          have hY : 0<Y := (lt_min hT₁ hT₂).trans_le hTY
                          have hsn : 0<(s.absNorm:ℝ) := by
                            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs0)
                          have hsq : 0<Real.sqrt (T₁*T₂) := by positivity
                          have hc := hcount s hs hs0 S (fun v hv=>⟨(hS v hv).1,(hS v hv).2.1⟩)
                            (fun v hv=>(hS v hv).2.2.1) (fun v hv=>⟨(hS v hv).2.2.2.1,(hS v hv).2.2.2.2.1⟩)
                            (fun v hv=>(hS v hv).2.2.2.2.2) Y Y (2*min T₁ T₂) hY hY (by positivity) hN (by
                              intro v hv
                              apply (OAI.SevenEighths.CenteredMomentCommonHarmonicMass.commonRadical_norm_le _ _ (hS v hv).1 (hS v hv).2.1).trans
                              rw [mul_min_of_nonneg _ _ (by norm_num)]
                              exact min_le_min (hshell v hv).2.1.le (hshell v hv).2.2.2.le)
                          calc
                            _ ≤ _ := by
                              apply Finset.sum_le_sum
                              intro v hv
                              apply one_div_le_one_div_of_le hsq
                              apply Real.sqrt_le_sqrt
                              exact mul_le_mul (hshell v hv).1 (hshell v hv).2.2.1 hT₂.le (hT₁.le.trans (hshell v hv).1)
                            _ = _ := by simp [div_eq_mul_inv]
                            _ ≤ _ :=
                              div_le_div_of_nonneg_right hc hsq.le
                            _ = C*Y^e*Y^e/(s.absNorm:ℝ) *((2*min T₁ T₂)^(1+e)/Real.sqrt (T₁*T₂)) := by ring
                            _ ≤ _ :=
                              mul_le_mul_of_nonneg_left (show (2*min T₁ T₂)^(1+e)/Real.sqrt (T₁*T₂) ≤ 2^(1+e)*Y^e by
                                  have hm := lt_min hT₁ hT₂
                                  rw [Real.mul_rpow (by norm_num) hm.le,
                                    Real.rpow_add hm,Real.rpow_one]
                                  have hp := Real.rpow_le_rpow hm.le hTY he.le
                                  have hs := by
                                      have hT₁ := hT₁.le
                                      have hT₂ := hT₂.le
                                      apply (Real.le_sqrt (le_min hT₁ hT₂) (mul_nonneg hT₁ hT₂)).mpr
                                      rcases le_total T₁ T₂ with h|h
                                      · rw [min_eq_left h]; nlinarith
                                      · rw [min_eq_right h]; nlinarith
                                  apply (div_le_iff₀ (by positivity)).mpr
                                  calc
                                    _ ≤ 2^(1+e)*(Real.sqrt (T₁*T₂)*Y^e) := by gcongr
                                    _ = _ := by ring) (by positivity)
                            _ = C*2^(1+e) *Y^(3*e)/(s.absNorm:ℝ) := by
                              rw [show 3*e=e+e+e by ring,Real.rpow_add hY,Real.rpow_add hY]
                              ring
                      let K : ℝ := 3+B/Real.log 2
                      refine ⟨C*K^2,by positivity,?_⟩
                      intro Z hZ s hs hs0 S hS hN
                      have hsn : 0<(s.absNorm:ℝ) := by
                        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs0)
                      have hb (n : ℤ×ℤ) (hn : n∈OAI.SevenEighths.CenteredMomentCommonHarmonicMass.keys S) :
                          ∑v∈OAI.SevenEighths.CenteredMomentCommonHarmonicMass.shell S n,OAI.SevenEighths.CenteredMomentCommonHarmonicMass.weight v ≤C*(Z^B)^(3*e)/(s.absNorm:ℝ) := by
                        obtain ⟨v,hv,hkey⟩ := Finset.mem_image.mp hn
                        exact hbound s hs hs0 _ (fun w hw=>hS w (Finset.mem_filter.mp hw).1)
                          _ _ (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale n.2) (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale_pos _) (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale_pos _) (by
                              exact (min_le_left _ _).trans (congrArg Prod.fst hkey ▸ (OAI.SevenEighths.CenteredMomentCommonHarmonicMass.norm_scale_bounds v.1.1 (hS v hv).1 (Z^B) (hN v hv).1).2))
                          (fun w hw=>hN w (Finset.mem_filter.mp hw).1)
                          (fun w hw=>show OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale n.1≤(w.1.1.absNorm:ℝ) ∧ (w.1.1.absNorm:ℝ)<2*OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale n.1 ∧ OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale n.2≤(w.1.2.absNorm:ℝ) ∧ (w.1.2.absNorm:ℝ)<2*OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale n.2 by
                              have he := (Finset.mem_filter.mp hw).2
                              have h₁ := (OAI.SevenEighths.CenteredMomentWholeDivisorShell.normKey_eq_iff w.1.1 ((hS w (Finset.mem_filter.mp hw).1).1) n.1).mp (congrArg Prod.fst he)
                              have h₂ := (OAI.SevenEighths.CenteredMomentWholeDivisorShell.normKey_eq_iff w.1.2 ((hS w (Finset.mem_filter.mp hw).1).2.1) n.2).mp (congrArg Prod.snd he)
                              grind)
                      rw [OAI.SevenEighths.CenteredMomentCommonHarmonicMass.sum_shells]
                      calc
                        _ ≤ _ := Finset.sum_le_sum hb
                        _ = (OAI.SevenEighths.CenteredMomentCommonHarmonicMass.keys S).card *(C*(Z^B)^(3*e)/(s.absNorm:ℝ)) := by simp
                        _ ≤ _ :=
                          mul_le_mul_of_nonneg_right (OAI.SevenEighths.CenteredMomentCommonHarmonicMass.keys_card_log B Z hB hZ S (fun v hv=>⟨(hS v hv).1,(hS v hv).2.1⟩) hN) (by positivity)
                        _ = C*K^2 *Z^(3*B*e)*(1+Real.log Z)^2/(s.absNorm:ℝ) := by
                          rw [←Real.rpow_mul (zero_lt_one.trans_le hZ).le,show B*(3*e)=3*B*e by ring]
                          ring
                  obtain ⟨D,hD,hlog⟩ := OAI.SevenEighths.CenteredMomentCommonHarmonicMass.log_square_subpower (ε/2 /2) (by positivity)
                  refine ⟨C*D,mul_pos hC hD,?_⟩
                  intro Z hZ s hs hs0 S hS hN
                  have hz : 0<Z := by linarith
                  have hZ1 : 1≤Z := by linarith
                  have hsn : 0<(s.absNorm:ℝ) := by
                    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hs0)
                  calc
                    _ ≤ C*Z^(3*B*e)*(1+Real.log Z)^2/(s.absNorm:ℝ) := hbound Z hZ1 s hs hs0 S hS hN
                    _ ≤ C*Z^(3*B*e)*(D*Z^(ε/2 /2))/(s.absNorm:ℝ) := by gcongr; grind
                    _ = C*D *Z^(3*B*e+ ε/2 /2)/(s.absNorm:ℝ) := by rw [Real.rpow_add hz]; ring
                    _ ≤ _ := by
                      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_exponent_le hZ1 (by
                            have hh : e*(6*(B+1))= ε/2 := by grind
                            nlinarith)) (mul_pos hC hD).le) hsn.le
              refine ⟨C,hC,?_⟩
              intro Z hZ seed hs hs0 S β hm hn
              apply (show ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2), pairWeight p.val.1 p.val.2 ≤ ∑v∈OAI.SevenEighths.CenteredMomentSecondActiveCount.partitionLabels S β (Z ^ B),pairWeight v.1.1 v.1.2 by
                  have he : ∑q : ActiveSubsets S β,pairWeight q.1.val.1 q.1.val.2 =
                      ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
                        pairWeight p.val.1 p.val.2 := Fintype.sum_sigma _
                  rw [←he]
                  let f := activeSubsetLabel S β
                  calc
                    _ = ∑v∈Finset.univ.image f,pairWeight v.1.1 v.1.2 := by
                      rw [Finset.sum_image]
                      · rfl
                      · exact (activeSubsetLabel_injective S β).injOn
                    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                      (by grind [activeSubsetLabel_mem])
                      (fun v _ _=>pairWeight_nonneg _ _)).trans
              apply hb Z hZ seed hs hs0 _
              · intro v hv
                obtain ⟨hp,hU⟩:=(OAI.SevenEighths.CenteredMomentSecondActiveCount.mem_partitionLabels S β (Z^B) v).mp hv
                have hh:=OAI.SevenEighths.CenteredMomentSecondActiveCount.active_common_data S β seed hs hm (Z^B) v.1 hp
                exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,hU⟩
              · intro v hv
                exact commonLabel_norm_bounds S β (Z^B) hn _ _
                  (Finset.mem_filter.mp ((OAI.SevenEighths.CenteredMomentSecondActiveCount.mem_partitionLabels S β (Z^B) v).mp hv).1).1
          obtain ⟨C₂,hC₂,hblocks⟩:=OAI.SevenEighths.CenteredMomentSecondBlockCount.sourceBlocks_subpower B L Cr (ε/2) hB hL hCr (by positivity)
          refine ⟨C₂*C₁,mul_pos hC₂ hC₁,?_⟩
          filter_upwards [hblocks,Filter.eventually_ge_atTop 2] with Z hb hZ
          intro seed hs hs0 S β hm hn K R H hK hR hH
          rw [active_blocks_sum_eq]
          calc
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro p hp
              apply Finset.sum_le_sum
              intro U hU
              have hsupp:=commonLabels_supported (activeSource S β) _ _ p.property
              exact mul_le_mul_of_nonneg_right
                (hb _ _ hsupp.1 hsupp.2 U K R H hK hR hH) (pairWeight_nonneg _ _)
            _ = C₂*Z^(ε/2) * ∑p : ActiveLabel S β,
                ∑U : Finset (CommonIndex p.val.1 p.val.2),pairWeight p.val.1 p.val.2 := by
              simp only [Finset.mul_sum]
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (hmass Z hZ seed hs hs0 S β hm hn) (by positivity)
            _ = C₂*C₁ *Z^ε/seed.absNorm := by
              calc
                _ = C₂*C₁ *(Z^(ε/2)*Z^(ε/2))/seed.absNorm := by ring
                _ = _ := by rw [←Real.rpow_add (by linarith),add_halves]
      refine ⟨C,hC,?_⟩
      filter_upwards [hmass] with Z hZ
      intro seed hs hs0 S β hmask hnorm exceptional η χ Q m t W K Tsec ξ H V E hK hR hH hV hE hb
      exact (show ‖partEnergy exceptional η χ Q m t S β W K Tsec Z ξ H‖/V≤ E* ∑q:ActiveBlocks S β K (frequencyRadius Tsec Z ξ) H, pairWeight q.1.1.val.1 q.1.1.val.2 by
          apply (div_le_div_of_nonneg_right
            (partEnergy_norm_le exceptional η χ Q m t S β W K Tsec Z ξ H) hV.le).trans
          simp only [Finset.sum_div]
          calc
            _≤_:=by
              apply Finset.sum_le_sum
              intro p hp
              apply Finset.sum_le_sum
              intro U hU
              apply Finset.sum_le_sum
              intro n hn
              exact hb p hp U n
            _=_:=by simp only [Finset.mul_sum]
            _≤_:=mul_le_mul_of_nonneg_left (show ∑p∈liveLabels η S β,∑U:Finset (CommonIndex p.val.1 p.val.2), ∑_n:SourceBlocks p.val.1 p.val.2 U K (OAI.SevenEighths.CenteredMomentSectorLocalization.frequencyRadius Tsec Z ξ) H,pairWeight p.val.1 p.val.2 ≤ ∑q:ActiveBlocks S β K (OAI.SevenEighths.CenteredMomentSectorLocalization.frequencyRadius Tsec Z ξ) H,pairWeight q.1.1.val.1 q.1.1.val.2 by
                rw [CenteredMomentSecondBlockHarmonicMass.active_blocks_sum_eq]
                simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun p _ _=>Finset.sum_nonneg (fun U _=>mul_nonneg (Nat.cast_nonneg _) (pairWeight_nonneg _ _)))) hE).trans
        (mul_le_mul_of_nonneg_left (hZ seed hs hs0 S β hmask hnorm K
          _ H hK hR hH) hE)
  refine ⟨Ck*Cm,mul_pos hCk hCm,?_⟩
  filter_upwards [hblock,hmass] with Z hZ hmassZ
  refine ⟨hZ.1,?_⟩
  intro s hlo hhi hz1 hz2 hH0 hH R0 seed hseed hseed0 S β
  have hg (q:ActiveLabel S β):=actual_common_gates s R0 seed hseed hz1 hz2 q.val.1 q.val.2 q.property
  have hs (q:ActiveLabel S β):=commonLabels_supported (activeSource S β) _ _ q.property
  choose τ hf using fun q U=>
    exists_exceptional_family s.η q.val.1 q.val.2 (hs q).1 (hs q).2 (hg q).2.2.1 U
  refine ⟨τ,hf,?_⟩
  intro χ₀ Q m hQ hm hml hm2 Kphys Tsec ξ hKphys hR E₁ E₂ hE₁ hE₂ hleft hright
  let F:=Ck*Z^(2*δ)*profileCost s*s.η.modulus.absNorm*sourceRadius s*
    Real.sqrt (E₁*E₂)*heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂
  have hF:0≤F:=by
    have hp:=profileCost_nonneg s
    have ht:=heightEnvelope_pos s.t
    have hm1:=profileMoment_nonneg J₁
    have hm2:=profileMoment_nonneg J₂
    have hz:0<Z:=zero_lt_one.trans hZ.1
    positivity
  apply ((hmassZ seed hseed hseed0 S β
            (fun I _ hI=>original_column_mask s R0 seed I hI)
            (fun I _ hI=>(original_column_norm s R0 seed I hz1 hz2 hI).2.trans hH)
            false s.η χ₀ Q m s.t W Kphys Tsec ξ _ (volume s.toData) F
            hKphys hR hH (volume_pos s.toData) hF) (by
          intro q hq U n
          by_cases hzero:physicalBlock s.η s.t (activeSource S β) β q.val.1 q.val.2
              (commonLabels_supported (activeSource S β) _ _ q.property).1
              (commonLabels_supported (activeSource S β) _ _ q.property).2 U (frequencyRadius Tsec Z ξ)
              (partRows false s.η χ₀ Q m q.val.1 q.val.2 U (frequencyRadius Tsec Z ξ)) W Kphys
              (fun i=>(n i))=0
          · rw [hzero,norm_zero,zero_div]
            exact mul_nonneg hF (pairWeight_nonneg _ _)
          · rw [←physicalBlock_active]
            exact (hZ.2 Kphys hKphys (fun i=>(n i)) s (τ q U) hlo hhi R0 seed
                    q.val.1 q.val.2 (hs q).1 (hs q).2 (hg q).2.2.2.1 (hg q).2.2.2.2.1
                    ((hg q).2.2.2.2.2.1.trans hH) ((hg q).2.2.2.2.2.2.trans hH) (hg q).2.2.1 U (hf q U)
                    hz1 hz2 hH0 hH (frequencyRadius Tsec Z ξ) Q m χ₀ hQ hm hml hm2 E₁ E₂ hE₁ hE₂
                    (hleft q hq U n hzero) (hright q hq U n hzero)).trans_eq (by dsimp only [F,pairWeight];ring))).trans_eq
  dsimp only [F]
  calc
    _= Ck*Cm *(Z^(2*δ)*Z^ε)*profileCost s*s.η.modulus.absNorm*sourceRadius s*
        Real.sqrt (E₁*E₂)*heightEnvelope s.t^(J₁+J₂)*profileMoment J₁*profileMoment J₂/seed.absNorm:=by ring
    _=_:=by rw [show Z^(2*δ)*Z^ε=Z^(2*δ+ε) by rw [Real.rpow_add (zero_lt_one.trans hZ.1)]]
