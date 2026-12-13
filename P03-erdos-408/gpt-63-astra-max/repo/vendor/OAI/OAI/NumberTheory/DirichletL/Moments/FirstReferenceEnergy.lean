module

public import OAI.NumberTheory.DirichletL.Moments.FirstDivisorCommonBound
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedWindow
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalActiveDictionary
public import OAI.NumberTheory.DirichletL.Moments.FirstNonexceptionalLocalWeightSum
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalZeroRadius

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstReferenceBlock
open scoped Classical SchwartzMap
open Filter HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcretePrimeRowBridge
open CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
open CenteredMomentFirstPhysicalSource CenteredMomentCanonicalFirst RayFourExpansion
open CenteredMomentSecondWindowBudget CenteredMomentSectorLocalization CenteredMomentLogDyadic
open CenteredMomentMobiusRegroup CenteredMomentSecondHeightFamily
open CenteredMomentOriginalCommonHarmonic CenteredMomentFirstMixedAllowance
open CenteredMomentFirstMixedWindow CenteredMomentFirstWindowBudgets CenteredMomentRankinRadical

theorem actual_reference_block (W:𝒮ℂ) (decay J₁ J₂:ℕ)
    (B δ:ℝ)(hB:0≤B)(hδ:0<δ):
    ∃Cb:ℝ,0<Cb ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀{ι:Type*}[Fintype ι][DecidableEq ι],∀s:Input ι,∀R seed:HeckeIdeal,
    ∀a₁ a₂:ℝ,0<a₁→0<a₂→
    (∀x,s.W₁ x≠0→a₁≤x)→(∀x,s.W₂ x≠0→a₂≤x)→
    ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D),primeSupport C=primeSupport D→
    ∀E:Finset <| CommonIndex C D,∀ξ₁ ξ₂:RayCharacter,
    ∀F:FixedPair s.η C D hC E ξ₁ ξ₂,∀rows:Finset HeckeO,∀K:ℝ,0<K→∀n:Fin 4→ℤ,
    sourceRadius s/𝒩 D≤Z^B→∀EL ER:Fin 4→ℝ,(∀i,0≤EL i)→(∀i,0≤ER i)→
    let V:=volume s;
    let refL:=(F.left.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z;
    let refR:=(F.right.modulus.absNorm:ℝ)*(V/𝒩 D)^2*Z^allowance D C Z;
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 (original s R seed).columns))
      fun b=>⟮element C D hD.1 (original s R seed).columns b⟯,
      𝒩 L≤sourceRadius s/𝒩 D→Squarefree L→∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy (original s R seed) C hC (fixedPair s.η C D hC E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re≤
        (∑i,refL*EL i)/𝒩 L*(1+‖v‖)^(2*J₁))→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 (original s R seed).columns))
      fun b=>⟮element C D hD.1 (original s R seed).columns b⟯,
      𝒩 L≤sourceRadius s/𝒩 D→Squarefree L→∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy (original s R seed) D hD (fixedPair s.η C D hC E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re≤
        (∑i,refR*ER i)/𝒩 L*(1+‖v‖)^(2*J₂))→
    (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay*
      ‖block s.η (fixedBadMask*idealGenerator R) 1 s.t (original s R seed).columns
        (original s R seed).beta C D hC hD E rows W (fun _=>logAnnulus)
        K (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) <| dyadicScale <| n 3‖/V≤
      Cb*Z^δ*(‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏i,s.lo i)*a₁*a₂))*
        fixedPresentationCost*K*(s.η.modulus.absNorm:ℝ)/(commonRadical C D).absNorm)*
      (∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (EL i)*windowBudget J₂ s.t (ER j)):=by
  obtain ⟨Cb,hCb,hev⟩:=CenteredMomentFirstDivisorCommonBound.actual_supported_annular_harmonic
    W decay J₁ J₂ B δ hB hδ
  refine ⟨Cb,hCb,?_⟩
  filter_upwards [hev] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro ι _ _ s R seed a₁ a₂ ha₁ ha₂ hs₁ hs₂ C D hC hD hCD E ξ₁ ξ₂ F rows K hK n hcap EL ER hEL hER
    V refL refR hleft hright
  have hz:0≤Z:=zero_le_one.trans hZ.1.le
  have hcb:0≤Cb:=hCb.le
  have hf:0≤fixedPresentationCost:=fixedPresentationCost_pos.le
  have hprodlo:0≤∏i,s.lo i:=Finset.prod_nonneg fun i _=>s.lo_pos i |>.le
  have hV:0<V:=volume_pos s
  have hRL:0≤refL:=by dsimp [refL]; positivity
  have hRR:0≤refR:=by dsimp [refR]; positivity
  have hLE:∀i:Fin 4,0≤refL*EL i:=fun i=>mul_nonneg hRL <| hEL i
  have hRE:∀i:Fin 4,0≤refR*ER i:=fun i=>mul_nonneg hRR <| hER i
  have hz₁:s.W₁ 0=0:=by by_contra hn;have hh:=hs₁ 0 hn;linarith
  have hz₂:s.W₂ 0=0:=by by_contra hn;have hh:=hs₂ 0 hn;linarith
  have hb:=hZ.2 s.η (original s R seed) s.t C D hC hD hCD E rows K hK n
    (sourceRadius s) (fun I hI=>original_column_norm s R seed I hz₁ hz₂ hI |>.2)
    hcap (∑i,refL*EL i) (∑i,refR*ER i)
    (Finset.sum_nonneg fun i _=>hLE i) (Finset.sum_nonneg fun i _=>hRE i) hleft hright
  have hw:=windowBudget_pair_sum Finset.univ Finset.univ (fun i=>refL*EL i) (fun i=>refR*ER i)
    (fun i _=>hLE i) (fun i _=>hRE i) J₁ J₂ s.t
  have hb':=hb.trans <| mul_le_mul_of_nonneg_left hw <| by positivity
  by_cases hn:block s.η (fixedBadMask*idealGenerator R) 1 s.t (original s R seed).columns
      (original s R seed).beta C D hC hD E rows W (fun _=>logAnnulus)
      K (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) (dyadicScale <| n 3)=0
  · simp only [hn,norm_zero,mul_zero,zero_div]
    have he:0≤∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (EL i)*windowBudget J₂ s.t (ER j):=
      Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>mul_nonneg
        (windowBudget_nonneg _ _ _) <| windowBudget_nonneg _ _ _
    positivity
  · have href:=original_four_budget_reference s R seed a₁ a₂ ha₁ ha₂ hs₁ hs₂
      (fixedBadMask*idealGenerator R) 1 s.t (original s R seed).columns C D hC hD hCD E
      ξ₁ ξ₂ F rows W (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
      (dyadicScale <| n 2) (dyadicScale <| n 3) (Real.log 4) Z EL ER J₁ J₂ s.t hK
      (dyadicScale_pos _) (dyadicScale_pos _) hZ.1 hEL hER
      (fun _ x hx=>by
        have hh:=logAnnulus_support hx
        exact abs_le.mpr ⟨hh.1,hh.2.trans <| Real.log_nonneg <| by norm_num⟩) hn
    have hh:=div_le_div_of_nonneg_right hb' hV.le
    have hscale:0≤Cb*Z^δ:=by positivity
    have hmul:=mul_le_mul_of_nonneg_left href hscale
    calc
      _ ≤ _ := hh
      _ = Cb*Z^δ*(‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖/V*
          (∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (refL*EL i)*windowBudget J₂ s.t (refR*ER j))) := by ring
      _ ≤ _ := by convert hmul using 1 <;> (try dsimp [refL,refR,V,volume,CenteredMomentExceptionalAmplitudePair.volume]) ; ring

end OAI.SevenEighths.CenteredMomentFirstReferenceBlock

namespace OAI.SevenEighths.CenteredMomentFirstReferenceSource
open scoped Classical SchwartzMap
open Filter ActualEisensteinCubic ConcretePrimeRowBridge CenteredMomentCommonRadialData
open CenteredMomentOriginalCommonHarmonic CenteredMomentFirstPhysicalSource
open CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentFirstPhysicalDyadicCount
open CenteredMomentFirstNonexceptionalWeightSum CenteredMomentFirstNonexceptionalLocalWeightSum
open CenteredMomentFirstPhysicalActiveDictionary CenteredMomentFirstSourceReduction
open CenteredMomentFirstInactiveRadicalMass CenteredMomentFirstDiscardedEnergy
open CenteredMomentSecondRetainedAggregate CenteredMomentActiveSource CenteredMomentSourceMass
open CenteredMomentCanonicalFirst CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization
open CenteredMomentLogDyadic CenteredMomentExceptionalAmplitudePair CenteredMomentRankinRadical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

section
variable (s:Input ι) (R seed:EisIdeal)

section
variable (W:𝒮ℂ) (K Z ξ:ℝ) (p:Labels s R seed) (E:Finset <| CommonIndex p.val.1 p.val.2)

abbrev SourceBlocks :=
  Blocks (effectiveScale p.val.1 p.val.2 E K) (localRadius s R seed K Z ξ p E)
    (sourceRadius s/p.val.1.absNorm) <| sourceRadius s/p.val.2.absNorm

def originalBlock (n:SourceBlocks s R seed K Z ξ p E):ℂ:=
  block s.η (CenteredMomentSecondHeightFamily.fixedBadMask*idealGenerator R) 1 s.t
    (finiteColumns <| Fintype.piFinset s.pools) (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
    p.val.1 p.val.2
    (commonLabels_supported (activeSource (finiteColumns <| Fintype.piFinset s.pools)
      <| CenteredMomentOriginalCommonHarmonic.coefficient s R seed) _ _ p.property).1
    (commonLabels_supported (activeSource (finiteColumns <| Fintype.piFinset s.pools)
      <| CenteredMomentOriginalCommonHarmonic.coefficient s R seed) _ _ p.property).2 E
    (retainedRows (localRadius s R seed K Z ξ p E) 1) W (fun _=>logAnnulus)
    K (dyadicScale <| n 0) (dyadicScale <| n 1) (dyadicScale <| n 2) <| dyadicScale <| n 3

end

section
variable (p:Labels s R seed) (E:Finset <| CommonIndex p.val.1 p.val.2)

def radicalWeight :ℝ:=
  CenteredMomentFirstInactiveRadicalMass.inactiveWeight p.val.1 p.val.2 E 0/
    𝒩 (commonRadical p.val.1 p.val.2)

omit [DecidableEq ι] in
lemma radicalWeight_nonneg :0≤radicalWeight s R seed p E:=
  div_nonneg (inactiveWeight_nonneg _ _ _ _) <| Nat.cast_nonneg _

end

lemma physicalMass_eq_sum (W:𝒮ℂ)(K Z ξ:ℝ):
    physicalMass s R seed (CenteredMomentSecondHeightFamily.fixedBadMask*idealGenerator R) 1 W K Z ξ=
      ∑p:Labels s R seed,∑E∈inactiveSubsets p.val.1 p.val.2,
        ∑n:SourceBlocks s R seed K Z ξ p E,‖originalBlock s R seed W K Z ξ p E n‖:=by
  rw [physicalMass_full_source]
  rfl

end

theorem original_block_sum (hi:ι→ℝ)(b₁ b₂ B ξ ε:ℝ)
    (hB:0≤B)(hξ:0≤ξ)(hε:0<ε):
    ∃C₀:ℝ,0<C₀ ∧ ∀ᶠZ:ℝ in atTop,∀s:Input ι,∀R seed:EisIdeal,
      Squarefree seed→seed≠0→s.W₁ 0=0→s.W₂ 0=0→
      (∀i,|s.hi i|≤hi i)→|s.b₁|≤b₁→|s.b₂|≤b₂→0<sourceRadius s→
    ∀W:𝒮ℂ,∀K A:ℝ,0<K→0≤A→volume s.toData≤Z^B→K⁻¹≤Z^B→
    (∀p:Labels s R seed,∀E∈inactiveSubsets p.val.1 p.val.2,
      ∀n:SourceBlocks s R seed K Z ξ p E,
      ‖originalBlock s R seed W K Z ξ p E n‖/volume s.toData≤A*radicalWeight s R seed p E)→
    physicalMass s R seed (CenteredMomentSecondHeightFamily.fixedBadMask*idealGenerator R) 1 W K Z ξ/
      volume s.toData≤A*(C₀*Z^ε/𝒩 seed) := by
  obtain ⟨Cd,hCd,hd⟩:=original_input_local_blocks_subpower hi b₁ b₂ B ξ (ε/2) hB hξ <| by linarith
  obtain ⟨Cm,hCm,hm⟩:=actual_inactive_radical_mass (B+1) (ε/2) (by linarith) <| by linarith
  refine ⟨Cd*Cm,mul_pos hCd hCm,?_⟩
  filter_upwards [hd,eventually_ge_atTop (2:ℝ),eventually_ge_atTop ((∏i,hi i)*b₁*b₂)] with Z hd hZ hfixed
  intro s R seed hs hs0 hz₁ hz₂ hhi hb₁ hb₂ hH W K A hK hA hV hKi hblock
  have hcap:=input_radius_cap hi b₁ b₂ B Z s hhi hb₁ hb₂ (by linarith) hfixed hV
  have hmass:=hm Z hZ seed hs hs0
    (finiteColumns <| Fintype.piFinset s.pools) (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
    (fun I _ hI=>original_column_mask s R seed I hI)
    (fun I _ hI=>original_column_norm s R seed I hz₁ hz₂ hI |>.2.trans hcap) 0 <| le_refl _
  have hsector (p:Labels s R seed)(E:Finset <| CommonIndex p.val.1 p.val.2)
      (hE:E∈inactiveSubsets p.val.1 p.val.2):
      (∑n:SourceBlocks s R seed K Z ξ p E,‖originalBlock s R seed W K Z ξ p E n‖/volume s.toData)≤
        Cd*Z^(ε/2)*A*radicalWeight s R seed p E := by
    have hp:=commonLabels_supported (activeSource (finiteColumns <| Fintype.piFinset s.pools)
      <| CenteredMomentOriginalCommonHarmonic.coefficient s R seed) _ _ p.property
    have hcard:=hd s hhi hb₁ hb₂ hH p.val.1 p.val.2 hp.1.1 hp.2.1 E K hK hV hKi
    change (Fintype.card <| SourceBlocks s R seed K Z ξ p E:ℝ)≤Cd*Z^(ε/2) at hcard
    exact le_trans
      (le_of_le_of_eq
        (Finset.sum_le_sum fun n _=>hblock p E hE n)
        <| by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard <| mul_nonneg hA <| radicalWeight_nonneg s R seed p E) (mul_assoc _ _ _).symm
  rw [physicalMass_eq_sum]
  simp only [Finset.sum_div]
  calc
    _≤∑p:Labels s R seed,∑E∈inactiveSubsets p.val.1 p.val.2,
        Cd*Z^(ε/2)*A*radicalWeight s R seed p E:=by
      apply Finset.sum_le_sum;intro p _
      exact Finset.sum_le_sum <| hsector p
    _=Cd*Z^(ε/2)*A*(∑p:Labels s R seed,∑E∈inactiveSubsets p.val.1 p.val.2,
        radicalWeight s R seed p E):=by simp_rw [←Finset.mul_sum]
    _≤_:=
      mul_le_mul_of_nonneg_left hmass <| by positivity
    _=_ := by
      rw [show Z^ε=Z^(ε/2)*Z^(ε/2) by rw [←Real.rpow_add (by linarith : 0<Z)];simp]
      ring

end OAI.SevenEighths.CenteredMomentFirstReferenceSource

namespace OAI.SevenEighths.CenteredMomentFirstReferenceEnergy
open scoped Classical SchwartzMap
open Filter HeckeFamily RayFourExpansion CenteredMomentCommonRadialData
open CenteredMomentOriginalCommonHarmonic CenteredMomentFirstReferenceSource
open CenteredMomentFirstReferenceBlock CenteredMomentFirstPhysicalSource
open CenteredMomentFirstNonexceptionalWeightSum CenteredMomentFirstNonexceptionalLocalWeightSum
open CenteredMomentFirstSourceReduction CenteredMomentSecondRetainedAggregate
open CenteredMomentActiveSource CenteredMomentSourceMass CenteredMomentCanonicalFirst
open CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization
open CenteredMomentExceptionalAmplitudePair CenteredMomentAmplificationChildInput
open CenteredMomentMobiusRegroup CenteredMomentFirstMixedAllowance CenteredMomentSecondWindowBudget
open CenteredMomentSecondHeightFamily
variable {ι:Type*}[Fintype ι][DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

section
variable (s:Input ι) (R seed:HeckeIdeal) (Z:ℝ) (J₁ J₂:ℕ) (EL ER:Fin 4→ℝ) (p:Labels s R seed)

abbrev supported :=
  commonLabels_supported (activeSource (finiteColumns <| Fintype.piFinset s.pools)
    <| CenteredMomentOriginalCommonHarmonic.coefficient s R seed) _ _ p.property

def ColumnBounds (E:Finset <| CommonIndex p.val.1 p.val.2)(n:Fin 4→ℤ):Prop:=
  let C:=p.val.1; let D:=p.val.2; let h:=supported s R seed p
  let F:=fixedPair s.η C D h.1 E 1 1
  let V:=volume s.toData
  let refL:=(F.left.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z
  let refR:=(F.right.modulus.absNorm:ℝ)*(V/𝒩 D)^2*Z^allowance D C Z
  (∀L∈divisorPool (Finset.univ:Finset (columns C D h.2.1 (original s R seed).columns))
    fun b=>⟮element C D h.2.1 (original s R seed).columns b⟯,
    𝒩 L≤sourceRadius s/𝒩 D→Squarefree L→∀χ:RayCharacter,∀v:ℝ,
    (commonEnergy (original s R seed) C h.1 (fixedPair s.η C D h.1 E χ χ).left v L
      CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re≤
      (∑i,refL*EL i)/𝒩 L*(1+‖v‖)^(2*J₁)) ∧
  (∀L∈divisorPool (Finset.univ:Finset (columns C D h.2.1 (original s R seed).columns))
    fun b=>⟮element C D h.2.1 (original s R seed).columns b⟯,
    𝒩 L≤sourceRadius s/𝒩 D→Squarefree L→∀χ:RayCharacter,∀v:ℝ,
    (commonEnergy (original s R seed) D h.2 (fixedPair s.η C D h.1 E χ χ).right v L
      CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re≤
      (∑i,refR*ER i)/𝒩 L*(1+‖v‖)^(2*J₂))

end

section
variable (J₁ J₂:ℕ) (t:ℝ) (EL ER:Fin 4→ℝ)

def pairedBudget :ℝ:=
  ∑i:Fin 4,∑j:Fin 4,windowBudget J₁ t (EL i)*windowBudget J₂ t (ER j)

lemma pairedBudget_nonneg :0≤pairedBudget J₁ J₂ t EL ER:=
  Finset.sum_nonneg fun _i _=>Finset.sum_nonneg fun _j _=>mul_nonneg
    (windowBudget_nonneg _ _ _) <| windowBudget_nonneg _ _ _

end

section
variable (s:Input ι) (a₁ a₂ K:ℝ)

def sourceFactor :ℝ:=
  Real.exp (Real.log 4)/((∏i,s.lo i)*a₁*a₂)*fixedPresentationCost*K*(s.η.modulus.absNorm:ℝ)

omit [DecidableEq ι] in
lemma sourceFactor_nonneg (ha₁:0<a₁)(ha₂:0<a₂)(hK:0<K):
    0≤sourceFactor s a₁ a₂ K:=by
  have hlo:0<∏i,s.lo i:=Finset.prod_pos fun i _=>s.lo_pos i
  have hf:=fixedPresentationCost_pos
  unfold sourceFactor
  positivity

end

theorem actual_physical_mass (W:𝒮ℂ)(J₁ J₂:ℕ)(hi:ι→ℝ)(b₁ b₂ B ξ ε:ℝ)
    (hB:0≤B)(hξ:0≤ξ)(hε:0<ε):
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,∀s:Input ι,∀R seed:HeckeIdeal,
      Squarefree seed→seed≠0→(∀i,|s.hi i|≤hi i)→|s.b₁|≤b₁→|s.b₂|≤b₂→
      ∀a₁ a₂ K:ℝ,0<a₁→0<a₂→0<K→
      (∀x,s.W₁ x≠0→a₁≤x)→(∀x,s.W₂ x≠0→a₂≤x)→
      volume s.toData≤Z^B→K⁻¹≤Z^B→∀EL ER:Fin 4→ℝ,(∀i,0≤EL i)→(∀i,0≤ER i)→
      (∀p:Labels s R seed,∀E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2,
        ∀n:SourceBlocks s R seed K Z ξ p E,
        CenteredMomentFirstReferenceSource.originalBlock s R seed W K Z ξ p E n≠0→ColumnBounds s R seed Z J₁ J₂ EL ER p E (fun i => n i |>.val))→
      physicalMass s R seed fixedBadMask 1 W K Z ξ/volume s.toData≤
        C*Z^ε/𝒩 seed*sourceFactor s a₁ a₂ K*pairedBudget J₁ J₂ s.t EL ER:=by
  obtain ⟨Cs,hCs,hsum⟩:=original_block_sum hi b₁ b₂ B ξ (ε/2) hB hξ <| by linarith
  obtain ⟨Cb,hCb,hblock⟩:=actual_reference_block W 0 J₁ J₂ (B+1) (ε/2) (by linarith) <| by linarith
  refine ⟨Cs*Cb,mul_pos hCs hCb,?_⟩
  filter_upwards [hsum,hblock,eventually_ge_atTop ((∏i,hi i)*b₁*b₂)] with Z hsum hblock hfixed
  intro s R seed hseed hseed0 hhi hb₁ hb₂ a₁ a₂ K ha₁ ha₂ hK hs₁ hs₂ hV hKi EL ER hEL hER hcol
  have hz₁:s.W₁ 0=0:=by by_contra hn;have hh:=hs₁ 0 hn;linarith
  have hz₂:s.W₂ 0=0:=by by_contra hn;have hh:=hs₂ 0 hn;linarith
  by_cases hH:0<sourceRadius s
  case neg =>
    rw [CenteredMomentFirstPhysicalZeroRadius.physicalMass_zero s R seed hz₁ hz₂ <| le_of_not_gt hH]
    simp only [zero_div]
    have hsF:=sourceFactor_nonneg s a₁ a₂ K ha₁ ha₂ hK
    have hsP:=pairedBudget_nonneg J₁ J₂ s.t EL ER
    have hZpos :=zero_lt_one.trans hblock.1
    positivity
  let A:=Cb*Z^(ε/2)*sourceFactor s a₁ a₂ K*pairedBudget J₁ J₂ s.t EL ER
  have hA:0≤A:=mul_nonneg (mul_nonneg (mul_nonneg hCb.le <| Real.rpow_nonneg (by linarith [hblock.1]) _)
    <| sourceFactor_nonneg s a₁ a₂ K ha₁ ha₂ hK) <| pairedBudget_nonneg _ _ _ _ _
  have hcap:=CenteredMomentFirstPhysicalDyadicCount.input_radius_cap hi b₁ b₂ B Z s hhi hb₁ hb₂ hblock.1.le hfixed hV
  have hpblock (p:Labels s R seed)(E:Finset <| CommonIndex p.val.1 p.val.2)
      (hE:E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2)
      (n:SourceBlocks s R seed K Z ξ p E):
      ‖CenteredMomentFirstReferenceSource.originalBlock s R seed W K Z ξ p E n‖/volume s.toData≤A*radicalWeight s R seed p E:=by
    by_cases hne:CenteredMomentFirstReferenceSource.originalBlock s R seed W K Z ξ p E n=0
    · rw [hne,norm_zero,zero_div]
      exact mul_nonneg hA <| radicalWeight_nonneg s R seed p E
    have hp:=supported s R seed p
    have hg:=actual_common_gates s R seed hseed hz₁ hz₂ p.val.1 p.val.2 p.property
    have hND:1≤𝒩 p.val.2:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1
    have hh:=hblock.2 s R seed a₁ a₂ ha₁ ha₂ hs₁ hs₂ p.val.1 p.val.2 hp.1 hp.2 hg.2.2.1 E 1 1
      (fixedPair s.η p.val.1 p.val.2 hp.1 E 1 1) (retainedRows (localRadius s R seed K Z ξ p E) 1)
      K hK (fun i => n i |>.val) (div_le_self hH.le hND |>.trans hcap) EL ER hEL hER (hcol p E hE n hne).1 (hcol p E hE n hne).2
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
  exact le_of_le_of_eq hh <| by
      rw [show Z^ε=Z^(ε/2)*Z^(ε/2) by rw [←Real.rpow_add (by linarith [hblock.1]:0<Z)];simp]
      ring

end OAI.SevenEighths.CenteredMomentFirstReferenceEnergy
