module

public import OAI.NumberTheory.DirichletL.Moments.FirstReferenceSource
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalOriginalMask
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalZeroRadius

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstReferenceEnergy

open HeckeFamily ConcretePrimeRowBridge RayFourExpansion CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic CenteredMomentFirstReferenceSource CenteredMomentFirstReferenceBlock CenteredMomentFirstPhysicalSource CenteredMomentFirstNonexceptionalWeightSum CenteredMomentFirstNonexceptionalLocalWeightSum CenteredMomentFirstSourceReduction CenteredMomentSecondRetainedAggregate CenteredMomentActiveSource CenteredMomentSourceMass CenteredMomentCanonicalFirst CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization CenteredMomentExceptionalAmplitudePair CenteredMomentAmplificationChildInput CenteredMomentMobiusRegroup CenteredMomentFirstMixedAllowance CenteredMomentSecondWindowBudget CenteredMomentSecondHeightFamily

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

abbrev supported (s:Input ι)(R seed:Ideal O)(p:Labels s R seed):=
  commonLabels_supported (activeSource (finiteColumns (Fintype.piFinset s.pools))
    (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)) _ _ p.property

def ColumnBounds (s:Input ι)(R seed:Ideal O)(Z)(J₁ J₂)(EL ER:Fin 4→ℝ)
    (p)(E)(n:Fin 4→ℤ) :=
  let C:=p.val.1; let D:=p.val.2; let h:=supported s R seed p
  let F:=fixedPair s.η C D h.1 E 1 1
  let V:=volume s.toData
  let refL:= F.left.modulus.absNorm *(V/ C.absNorm)^2*Z^ allowance C D Z
  let refR:= F.right.modulus.absNorm *(V/ D.absNorm)^2*Z^ allowance D C Z
  (∀L∈divisorPool (Finset.univ:Finset (columns C D h.2.1 (original s R seed).columns))
    (fun b=>Ideal.span {element C D h.2.1 (original s R seed).columns b}),
    L.absNorm ≤sourceRadius s/ D.absNorm →Squarefree L→∀χ,∀v,
    (commonEnergy (original s R seed) C h.1 (fixedPair s.η C D h.1 E χ χ).left v L
      CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re≤
      (∑i,refL*EL i)/ L.absNorm *(1+‖v‖)^(2*J₁)) ∧
  ∀L∈divisorPool (Finset.univ:Finset (columns C D h.2.1 (original s R seed).columns))
    (fun b=>Ideal.span {element C D h.2.1 (original s R seed).columns b}),
    L.absNorm ≤sourceRadius s/ D.absNorm →Squarefree L→∀χ,∀v,
    (commonEnergy (original s R seed) D h.2 (fixedPair s.η C D h.1 E χ χ).right v L
      CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re≤
      (∑i,refR*ER i)/ L.absNorm *(1+‖v‖)^(2*J₂)

section
variable (J₁ J₂ : ℕ) (t : ℝ) (EL ER : Fin 4→ℝ)

def pairedBudget :=
  ∑i:Fin 4,∑j:Fin 4,windowBudget J₁ t (EL i)*windowBudget J₂ t (ER j)

lemma pairedBudget_nonneg:0≤pairedBudget J₁ J₂ t EL ER:=
  Finset.sum_nonneg (fun _i _=>Finset.sum_nonneg (fun _j _=>mul_nonneg
    (windowBudget_nonneg _ _ _) (windowBudget_nonneg _ _ _)))

end

section
variable (s : Input ι) (a₁ a₂ K : ℝ)

def sourceFactor :=
  Real.exp (Real.log 4)/((∏i,s.lo i)*a₁*a₂) *fixedPresentationCost*K* s.η.modulus.absNorm

omit [DecidableEq ι] in
lemma sourceFactor_nonneg(ha₁:0<a₁)(ha₂:0<a₂)(hK:0<K):
    0≤sourceFactor s a₁ a₂ K:=by
  have hlo:0<∏i,s.lo i:=Finset.prod_pos (fun i _=>s.lo_pos i)
  have hf:=fixedPresentationCost_pos
  unfold sourceFactor
  positivity

end

theorem actual_physical_mass (W)(J₁ J₂)(hi:ι→ℝ)(b₁ b₂ B ξ ε:ℝ)
    (hB:0≤B)(hξ:0≤ξ)(hε:0<ε):
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,∀s:Input ι,∀R seed:Ideal O,
      Squarefree seed→seed≠0→(∀i,|s.hi i|≤hi i)→|s.b₁|≤b₁→|s.b₂|≤b₂→
      ∀a₁ a₂ K:ℝ,0<a₁→0<a₂→0<K→
      (∀x,s.W₁ x≠0→a₁≤x)→(∀x,s.W₂ x≠0→a₂≤x)→
      volume s.toData≤Z^B→K⁻¹≤Z^B→∀EL ER:Fin 4→ℝ,(∀i,0≤EL i)→(∀i,0≤ER i)→
      (∀p:Labels s R seed,∀E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2,
        ∀n:SourceBlocks s R seed K Z ξ p E,
        CenteredMomentFirstReferenceSource.originalBlock s R seed W K Z ξ p E n≠0→ColumnBounds s R seed Z J₁ J₂ EL ER p E (fun i => (n i).val))→
      physicalMass s R seed fixedBadMask 1 W K Z ξ/volume s.toData≤
        C*Z^ε/(seed.absNorm:ℝ)*sourceFactor s a₁ a₂ K*pairedBudget J₁ J₂ s.t EL ER :=by
  obtain ⟨Cs,hCs,hsum⟩:=show ∃C₀:ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in atTop,∀s:Input ι,∀R seed:Ideal O, Squarefree seed→seed≠0→s.W₁ 0=0→s.W₂ 0=0→ (∀i,|s.hi i|≤hi i)→|s.b₁|≤b₁→|s.b₂|≤b₂→0<OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s→ ∀W:𝓢(ℝ,ℂ),∀K A:ℝ,0<K→0≤A→OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData≤Z^B→K⁻¹≤Z^B→ (∀p:Labels s R seed,∀E∈OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2, ∀n:SourceBlocks s R seed K Z ξ p E, ‖originalBlock s R seed W K Z ξ p E n‖/OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData≤A*radicalWeight s R seed p E)→ physicalMass s R seed (CenteredMomentSecondHeightFamily.fixedBadMask*idealGenerator R) 1 W K Z ξ/ OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData≤A*(C₀*Z^(ε/2)/(seed.absNorm:ℝ)) by
      obtain ⟨Cd,hCd,hd⟩:=show ∃C₀:ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in Filter.atTop, ∀s:Input ι,(∀i,|s.hi i|≤hi i)→|s.b₁|≤b₁→|s.b₂|≤b₂→0<OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s→ ∀(C D:Ideal O),C≠0→D≠0→∀(E:Finset (CommonIndex C D))(K:ℝ), 0<K→OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData≤Z^B→K⁻¹≤Z^B→ (Fintype.card (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicAssembly.Blocks (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicAssembly.effectiveScale C D E K) (frequencyRadius (OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale C D (∏P∈E,P.val) K (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData)) Z ξ) (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s/Ideal.absNorm C) (OAI.SevenEighths.CenteredMomentOriginalCommonHarmonic.sourceRadius s/Ideal.absNorm D)):ℝ)≤C₀*Z^(ε/2 /2) by
          obtain ⟨C₀,hC₀,hcount⟩:=show ∃C₀:ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in Filter.atTop, ∀(C D:Ideal O),C≠0→D≠0→∀(E:Finset (CommonIndex C D))(K V H:ℝ), 0<K→0≤V→0<H→V≤Z^B→K⁻¹≤Z^B→H≤Z^(B+1)→ (Fintype.card (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicAssembly.Blocks (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicAssembly.effectiveScale C D E K) (frequencyRadius (OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale C D (∏P∈E,P.val) K V) Z ξ) (H/Ideal.absNorm C) (H/Ideal.absNorm D)):ℝ)≤C₀*Z^(ε/2 /2) by
              obtain ⟨C₀,hC₀,hcount⟩:=OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount.original_blocks_subpower (B+1) (3*B+ξ/2) 1 (ε/2 /2)
                (by positivity) (by positivity) (by norm_num) (by linarith)
              refine ⟨C₀,hC₀,?_⟩
              filter_upwards [hcount,Filter.eventually_ge_atTop 1] with Z hcount hZ
              intro C D hC hD E K V H hK hV hH hVcap hKcap hHbound
              exact hcount C D hC hD E K _ H hK hH
                (by grind [OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount.local_frequency_radius_cap]) hHbound
          refine ⟨C₀,hC₀,?_⟩
          filter_upwards [hcount,Filter.eventually_ge_atTop 1,
            Filter.eventually_ge_atTop ((∏i,hi i)*b₁*b₂)] with Z hcount hZ hfixed
          intro s hhi hb₁ hb₂ hH C D hC hD E K hK hV hKi
          exact hcount C D hC hD E K _ _ hK (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume_pos s.toData).le hH hV hKi
            (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount.input_radius_cap hi b₁ b₂ B Z s hhi hb₁ hb₂ hZ hfixed hV)
      obtain ⟨Cm,hCm,hm⟩:=show ∃C:ℝ,0<C ∧ ∀Z:ℝ,2≤Z→∀seed:Ideal O,Squarefree seed→seed≠0→ ∀(S:Finset (Ideal O))(β:Ideal O→ℂ), (∀I∈S,β I≠0→seed∣I)→(∀I∈S,β I≠0→(I.absNorm:ℝ)≤Z^(B+1))→ ∀a:ℝ,0≤a→ ∑p:OAI.SevenEighths.CenteredMomentSecondBlockAggregate.ActiveLabel S β,∑E∈OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2, OAI.SevenEighths.CenteredMomentFirstInactiveRadicalMass.inactiveWeight p.val.1 p.val.2 E a/ (Ideal.absNorm (OAI.SevenEighths.CenteredMomentRankinRadical.commonRadical p.val.1 p.val.2):ℝ) ≤C*Z^(ε/2 /2)/(seed.absNorm:ℝ) by
          obtain ⟨C,hC,hb⟩:=OAI.SevenEighths.CenteredMomentSecondBlockRadicalHarmonicMass.actual_active_radical_mass (B+1) (ε/2 /2) (by linarith) (by linarith)
          refine ⟨C,hC,?_⟩
          intro Z hZ seed hs hs0 S β hm hn a ha
          apply le_trans _ (hb Z hZ seed hs hs0 S β hm hn)
          apply Finset.sum_le_sum
          intro p hp
          calc
            _≤_:=by
              apply Finset.sum_le_sum
              intro E hE
              exact div_le_div_of_nonneg_right (OAI.SevenEighths.CenteredMomentFirstInactiveRadicalMass.inactiveWeight_le_one _ _ E a ha) (Nat.cast_nonneg _)
            _≤_:=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _=>OAI.SevenEighths.CenteredMomentSecondBlockRadicalHarmonicMass.radicalWeight_nonneg _ _)
      refine ⟨Cd*Cm,mul_pos hCd hCm,?_⟩
      filter_upwards [hd,eventually_ge_atTop 2,eventually_ge_atTop ((∏i,hi i)*b₁*b₂)] with Z hd hZ hfixed
      intro s R seed hs hs0 hz₁ hz₂ hhi hb₁ hb₂ hH W K A hK hA hV hKi hblock
      have hsector (p:Labels s R seed)(E:Finset (CommonIndex p.val.1 p.val.2))
          (hE:E∈OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2):
          ∑n:SourceBlocks s R seed K Z ξ p E,‖originalBlock s R seed W K Z ξ p E n‖/OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData ≤
            Cd*Z^(ε/2 /2)*A *radicalWeight s R seed p E := by
        have hp:=commonLabels_supported (activeSource (finiteColumns (Fintype.piFinset s.pools))
          (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)) _ _ p.property
        have hcard:=hd s hhi hb₁ hb₂ hH p.val.1 p.val.2 hp.1.1 hp.2.1 E K hK hV hKi
        change Fintype.card (SourceBlocks s R seed K Z ξ p E) ≤Cd*Z^(ε/2 /2) at hcard
        calc
          _≤_:=
            Finset.sum_le_sum (fun n _=>hblock p E hE n)
          _ = _ := by
            simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hA ((radicalWeight_nonneg s R seed) p E))
          _ = _ := (mul_assoc _ _ _).symm
      rw [physicalMass_eq_sum]
      simp only [Finset.sum_div]
      calc
        _≤_:=by
          apply Finset.sum_le_sum;intro p _
          exact Finset.sum_le_sum (fun E hE=>hsector p E hE)
        _= Cd*Z^(ε/2 /2)*A * ∑p:Labels s R seed,∑E∈OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2,
            radicalWeight s R seed p E :=by simp_rw [←Finset.mul_sum]
        _≤_:=
          mul_le_mul_of_nonneg_left (hm Z hZ seed hs hs0
                (finiteColumns (Fintype.piFinset s.pools)) (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
                (fun I _ hI=>original_column_mask s R seed I hI)
                (fun I _ hI=>(original_column_norm s R seed I hz₁ hz₂ hI).2.trans (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount.input_radius_cap hi b₁ b₂ B Z s hhi hb₁ hb₂ (by linarith) hfixed hV)) 0 (le_refl _)) (by positivity)
        _=_ := by
          rw [show Z^(ε/2)=Z^(ε/2 /2)*Z^(ε/2 /2) by rw [←Real.rpow_add (by linarith)];simp]
          ring
  obtain ⟨Cb,hCb,hblock⟩:=actual_reference_block W 0 J₁ J₂ (B+1) (ε/2) (by linarith) (by linarith)
  refine ⟨Cs*Cb,mul_pos hCs hCb,?_⟩
  filter_upwards [hsum,hblock,eventually_ge_atTop ((∏i,hi i)*b₁*b₂)] with Z hsum hblock hfixed
  intro s R seed hseed hseed0 hhi hb₁ hb₂ a₁ a₂ K ha₁ ha₂ hK hs₁ hs₂ hV hKi EL ER hEL hER hcol
  have hz₁:s.W₁ 0=0:=by by_contra hn;linarith [hs₁ 0 hn]
  have hz₂:s.W₂ 0=0:=by by_contra hn;linarith [hs₂ 0 hn]
  by_cases hH:0<sourceRadius s
  case neg =>
    rw [CenteredMomentFirstPhysicalZeroRadius.physicalMass_zero s R seed hz₁ hz₂ (le_of_not_gt hH)]
    simp only [zero_div]
    have hsF:=sourceFactor_nonneg s a₁ a₂ K ha₁ ha₂ hK
    have hsP:=pairedBudget_nonneg J₁ J₂ s.t EL ER
    have hZpos:0<Z:=zero_lt_one.trans hblock.1
    positivity
  let A:=Cb*Z^(ε/2)*sourceFactor s a₁ a₂ K*pairedBudget J₁ J₂ s.t EL ER
  have hA:0≤A:=mul_nonneg (mul_nonneg (mul_nonneg hCb.le (Real.rpow_nonneg (by linarith) _))
    (sourceFactor_nonneg s a₁ a₂ K ha₁ ha₂ hK)) (pairedBudget_nonneg _ _ _ _ _)
  have hpblock (p:Labels s R seed)(E:Finset (CommonIndex p.val.1 p.val.2))
      (hE:E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2)
      (n:SourceBlocks s R seed K Z ξ p E):
      ‖CenteredMomentFirstReferenceSource.originalBlock s R seed W K Z ξ p E n‖/volume s.toData≤A*radicalWeight s R seed p E:=by
    by_cases hne:CenteredMomentFirstReferenceSource.originalBlock s R seed W K Z ξ p E n=0
    · rw [hne,norm_zero,zero_div]
      exact mul_nonneg hA (radicalWeight_nonneg s R seed p E)
    have hp:=supported s R seed p
    have hh:=hblock.2 s R seed a₁ a₂ ha₁ ha₂ hs₁ hs₂ p.val.1 p.val.2 hp.1 hp.2 (actual_common_gates s R seed hseed hz₁ hz₂ p.val.1 p.val.2 p.property).2.2.1 E 1 1
      (fixedPair s.η p.val.1 p.val.2 hp.1 E 1 1) (retainedRows (localRadius s R seed K Z ξ p E) 1)
      K hK (fun i => (n i).val) ((div_le_self hH.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1))).trans (CenteredMomentFirstPhysicalDyadicCount.input_radius_cap hi b₁ b₂ B Z s hhi hb₁ hb₂ hblock.1.le hfixed hV)) EL ER hEL hER (hcol p E hE n hne).1 (hcol p E hE n hne).2
    simp only [pow_zero,one_mul] at hh
    convert hh using 1 <;>
      simp only [CenteredMomentFirstReferenceSource.originalBlock,A,sourceFactor,pairedBudget,radicalWeight,
        CenteredMomentFirstInactiveRadicalMass.inactiveWeight,Real.rpow_zero,div_one,
        CenteredMomentFirstPhysicalSource.inactiveWeight, CenteredMomentAmplificationChildInput.original,
        CenteredMomentFirstAmplificationChoice.OriginalData.columns,
        CenteredMomentFirstAmplificationChoice.OriginalData.beta,
        CenteredMomentFirstAmplificationChoice.OriginalData.profile,
        CenteredMomentOriginalCommonHarmonic.coefficient,
        CenteredMomentAmplificationChildInput.volume,
        CenteredMomentExceptionalAmplitudePair.volume] ; ring
  have hh:=hsum s R seed hseed hseed0 hz₁ hz₂ hhi hb₁ hb₂ hH W K A hK hA hV hKi hpblock
  rw [CenteredMomentFirstPhysicalOriginalMask.original_physicalMass] at hh
  calc
    _≤_:=hh
    _=_:=by
      rw [show Z^ε=Z^(ε/2)*Z^(ε/2) by rw [←Real.rpow_add (by linarith)];simp]
      ring
