module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceBound
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.SecondMaskedWindow

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource

section
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow
open CenteredMomentFirstAmplificationChoice CenteredMomentFirstSectors
open CenteredMomentSourceLiveColumn CenteredMomentCommonAllocationSum CenteredMomentCommonProfile
open CenteredMomentSourceMass CenteredMomentAmplificationLiveMask CenteredMomentLiveDomain
open CenteredMomentRemainingBox CenteredMomentGaussEnergy CenteredMomentSourceAllocationEnergy
open CenteredMomentHeckeColumnWindow CenteredMomentOriginalChildEnergy
variable {ι:Type*}[Fintype ι]

local instance : DecidableEq (ι⊕Fin 2):=Classical.decEq _

variable (D:OriginalData ι)

section
variable (C L:EisIdeal) (B:actualAllocations D.S C)

def allocatedData :
    OriginalData <| liveIndices B.val where
  S:=remainingSets B.val fun i=>residualPool (B.val i)
    (allocation_data D.S C B (Finset.mem_filter.mp B.property).1 |>.1 i) <| D.S i
  R:=D.R*C
  s:=L
  nu:=fun i=>D.nu i.val
  slot:=fun i=>D.slot i.val
  lengths:=fun i=>D.lengths i.val
  W₁:=D.W₁
  W₂:=D.W₂
  X₁:=D.X₁
  X₂:=D.X₂
  Y₁:=D.Y₁
  Y₂:=D.Y₂
  B₁:=D.B₁*B.val (Sum.inr 0)
  B₂:=D.B₂*B.val (Sum.inr 1)

lemma allocated_pools :
    Fintype.piFinset (allocatedData D C L B).S=
      liveBox D.S B.val (allocation_data D.S C B (Finset.mem_filter.mp B.property).1).1:=rfl

lemma allocated_profile :
    (allocatedData D C L B).profile=maskedLiveProfile B.val C D.R L D.nu D.slot D.lengths
      D.W₁ D.W₂ D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂:=rfl

end

variable (hS:∀i,∀I∈D.S i,I≠0) (hp:∀i,∀I∈D.S <| Sum.inl i,Prime I) (C:EisIdeal) (hC:Supported C)
  (hseed:D.s∣C) (τ:Character) (t:ℝ) (L:EisIdeal) (z:Eis)

def commonGauss :ℂ:=
  let Q:=residualPool C hC.1 D.columns
  gaussPolynomial Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
    (fun I:supportedColumns Q=>(if IsCoprime C (I:EisIdeal) ∧ L∣(I:EisIdeal)
      then D.beta <| C*I else 0)*heightCoeff τ t I) z

include hS hp hseed in
theorem common_gauss_allocation :
    commonGauss D C hC τ t L z=
      ∑B:actualAllocations D.S C,frozenCoefficient B.val C D.R D.nu D.slot D.lengths*
        gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
          (sourceGenerator_supported (allocatedData D C L B).columns)
          (fun I=>((allocatedData D C L B).beta I)*heightCoeff τ t I) z:=by
  let Q:=residualPool C hC.1 D.columns
  let b:=fun B:actualAllocations D.S C=>frozenCoefficient B.val C D.R D.nu D.slot D.lengths
  let d:=fun (B:actualAllocations D.S C)(I:supportedColumns Q)=>
    finiteColumnCoefficient (liveBox D.S B.val (allocation_data D.S C B (Finset.mem_filter.mp B.property).1).1)
      (liveProfile B.val C D.R D.nu D.slot D.lengths D.W₁ D.W₂ D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂) I*
        ((if L∣(I:EisIdeal) then 1 else 0)*heightCoeff τ t I)
  have he (I:supportedColumns Q):
      (if IsCoprime C (I:EisIdeal) ∧ L∣(I:EisIdeal) then D.beta <| C*I else 0)*heightCoeff τ t I=
        ∑B,b B*d B I:=by
    have hc:=original_source_punctured_column D.S hS hp C D.R D.s I hC.1
      (Finset.mem_filter.mp I.property).2.1 hseed D.nu D.slot D.lengths D.W₁ D.W₂
      D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂
    change (if IsCoprime C (I:EisIdeal) then D.beta <| C*I else 0)=_ at hc
    by_cases hl:L∣(I:EisIdeal)
    · simp only [hl,and_true]
      rw [hc,Finset.sum_mul]
      simp only [b,d,hl,ite_true,one_mul,mul_assoc]
    · simp only [hl,and_false,ite_false,zero_mul,b,d,mul_zero,Finset.sum_const_zero]
  unfold commonGauss
  change gaussPolynomial Finset.univ (sourceGenerator Q) _ _ z=_
  rw [funext he,gaussPolynomial_allocation]
  apply Finset.sum_congr rfl
  intro B hB
  apply congrArg (b B*·)
  have hh:=live_gaussPolynomial D.S hS hp B.val
    (allocation_data D.S C B (Finset.mem_filter.mp B.property).1).1 C D.R hC
    (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2
    D.nu D.slot D.lengths D.W₁ D.W₂ D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂
    (fun I=>(if L∣I then 1 else 0)*heightCoeff τ t I) z
  change gaussPolynomial Finset.univ (sourceGenerator Q) _ (d B) z=_ at hh
  rw [hh]
  congr 1
  funext I
  change _=finiteColumnCoefficient _ (allocatedData D C L B).profile I*heightCoeff τ t I
  rw [allocated_profile,maskedLiveProfile,column_mask]
  dsimp only [liveProfile]
  rw [allocated_pools]
  ring

end

section
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentLiveDomain CenteredMomentGaussEnergy

theorem columns_gauss_polynomial_filter (Q C:EisIdeal)(hC:Supported C)(S:EisIdeals)
    (f:EisIdeal→ℂ)(z:Eis):
    gaussPolynomial Finset.univ (element Q C hC.1 S) (element_supported Q C hC.1 S)
      (fun a=>f a) z=
    gaussPolynomial Finset.univ (sourceGenerator <| residualPool C hC.1 S)
      (sourceGenerator_supported _) (fun I=>if IsCoprime Q (I:EisIdeal) then f I else 0) z:=by
  rw [source_gaussPolynomial (residualPool C hC.1 S)
    (fun I=>if IsCoprime Q I then f I else 0) z,supported_residualPool C hC S]
  have he (a:columns Q C hC.1 S):
      gaussRow (element Q C hC.1 S a) (element_supported Q C hC.1 S a) z=
        primaryGaussRow a z:=by
    rw [primaryGaussRow,dite_eq_left <| column_supported Q C hC.1 S a]
    rfl
  simp only [gaussPolynomial,he]
  rw [Finset.sum_coe_sort (columns Q C hC.1 S) fun I=>f I*primaryGaussRow I z]
  unfold columns
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  simp

end
open scoped Classical ContDiff
open ActualEisensteinCubic ConcreteTraceCRT
variable {ι:Type*}[Fintype ι]

lemma element_norm (Q C:EisIdeal)(hC:C≠0)(S:EisIdeals)(I:columns Q C hC S):
    ‖eisEmbedding <| element Q C hC S I‖^2=𝒩 (I:EisIdeal):=by
  rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]

open HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstAmplificationChoice
open CenteredMomentGaussEnergy CenteredMomentSmooth CenteredMomentFirstColumns
open CenteredMomentChildAssembly CenteredMomentCanonicalFirst RayFourExpansion

section
variable (s:OriginalData ι) (η:Character) (m:Eis) (t:ℝ) (C D:EisIdeal) (hC:Supported C)
  (hD:Supported D) (E:Finset <| CommonIndex C D) (χ:RayCharacter) (L:EisIdeal) (θ X:ℝ) (V:ℝ→ℂ)
  (z:Eis)

def leftWindowChild :ℂ:=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let r:=activeConductor C D
  let ρ:=finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D
  gaussPolynomial Finset.univ (element C C hC.1 s.columns) (element_supported C C hC.1 s.columns)
    (fun I=>divisorCoefficient L (element C C hC.1 s.columns)
      (fun a=>coefficient η m 1 t s.beta C a*leftCoefficient e r ρ (element C C hC.1 s.columns a)) χ I*
      columnPhase V (Real.log <| ‖eisEmbedding <| element C C hC.1 s.columns I‖^2/X) θ) z

def rightWindowChild :ℂ:=
  let e:=primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E
  let r:=activeConductor C D
  let ρ:=finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D
  gaussPolynomial Finset.univ (element C D hD.1 s.columns) (element_supported C D hD.1 s.columns)
    (fun I=>divisorCoefficient L (element C D hD.1 s.columns)
      (fun a=>coefficient η m 1 t s.beta D a*rightCoefficient e r ρ (element C D hD.1 s.columns a)) χ I*
      star (columnPhase V (Real.log <| ‖eisEmbedding <| element C D hD.1 s.columns I‖^2/X) θ)) z

end
open scoped SchwartzMap
open CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentHeckeColumnWindow
open CenteredMomentHeckeWindowEnergy CenteredMomentSmoothedWindowEnergy
open CenteredMomentSecondSectorColumns IdealMobiusDivisorSum

section
variable (s:OriginalData ι)

def commonEnergy (C:EisIdeal)(hC:Supported C)(τ:Character)
    (t:ℝ)(L:EisIdeal)(U:𝒮ℂ)(K:ℝ):ℂ:=
  let Q:=residualPool C hC.1 s.columns
  gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
    (fun I:supportedColumns Q=>(if IsCoprime C (I:EisIdeal) ∧ L∣(I:EisIdeal)
      then s.beta <| C*I else 0)*heightCoeff τ t I) U K

variable (Q C:EisIdeal) (hQ:Q≠0) (hC:Supported C) (hQC:primeSupport Q=primeSupport C)
  (τ:Character)
include hQ hQC

section
variable (t:ℝ) (L:EisIdeal)

lemma column_unwindowed_common (z:Eis):
    gaussPolynomial Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>(if L∣(I:EisIdeal) then s.beta <| C*I else 0)*heightCoeff τ t I) z=
      commonGauss s C hC τ t L z:=by
  rw [columns_gauss_polynomial_filter Q C hC s.columns
    (fun I=>(if L∣I then s.beta <| C*I else 0)*heightCoeff τ t I) z]
  unfold commonGauss
  congr 1
  funext I
  rw [coprime_of_same_support Q C I hQ hC.1 (Finset.mem_filter.mp I.property).2.1 hQC]
  grind

theorem column_unwindowed_energy (U:𝒮ℂ)(K:ℝ):
    gaussEnergy Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>(if L∣(I:EisIdeal) then s.beta <| C*I else 0)*heightCoeff τ t I) U K=
      commonEnergy s C hC τ t L U K:=by
  unfold gaussEnergy commonEnergy
  apply tsum_congr
  intro z
  rw [column_unwindowed_common s Q C hQ hC hQC τ t L z]
  rfl

end

theorem column_window_energy (t θ X:ℝ)(hX:0<X)
    (V:ℝ→ℂ)(hVc:HasCompactSupport V)(hVs:ContDiff ℝ ∞ V)(L:EisIdeal)
    (a:columns Q C hC.1 s.columns→ℂ)
    (ha:∀I:columns Q C hC.1 s.columns,
      a I=(if L∣(I:EisIdeal) then s.beta <| C*I else 0)*heightCoeff τ t I)
    (U:𝒮ℂ)(K:ℝ)(hK:0<K)(hU:∀z:Eis,0≤(U <| ‖eisEmbedding z‖^2/K).re)
    (J:ℕ)(E:ℝ)(hE:0≤E)
    (henergy:∀v:ℝ,(commonEnergy s C hC τ v L U K).re≤E*(1+‖v‖)^(2*J)):
    (gaussEnergy Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>a I*columnPhase V
        (Real.log <| ‖eisEmbedding <| element Q C hC.1 s.columns I‖^2/X) θ) U K).re≤
      E*heightCost t θ^(2*J)*(∫w:ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2:=by
  have hh:=smoothed_window_energy_from_height V hVc hVs J Finset.univ
    (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
    (fun I:columns Q C hC.1 s.columns=>if L∣(I:EisIdeal) then s.beta <| C*I else 0)
    τ t θ X hX U K hK hU E hE fun v=>by
      simp only [element_span]
      rw [column_unwindowed_energy s Q C hQ hC hQC]
      exact henergy v
  simpa only [ha,element_span,element_norm] using hh

end
open CenteredMomentLogDyadic CenteredMomentSecondWindowSource CenteredMomentSecondWindowBudget

variable (s:OriginalData ι) (Q C:EisIdeal) (hQ:Q≠0) (hC:Supported C)
  (hQC:primeSupport Q=primeSupport C) (τ:Character) (t θ X:ℝ) (hX:0<X) (L:EisIdeal)
  (a:columns Q C hC.1 s.columns→ℂ)
  (ha:∀I:columns Q C hC.1 s.columns,
    a I=(if L∣(I:EisIdeal) then s.beta <| C*I else 0)*heightCoeff τ t I)
  (U:𝒮ℂ) (K:ℝ) (hK:0<K) (hU:∀z:Eis,0≤(U <| ‖eisEmbedding z‖^2/K).re) (J:ℕ) (E:ℝ) (hE:0≤E)
  (henergy:∀v:ℝ,(commonEnergy s C hC τ v L U K).re≤E*(1+‖v‖)^(2*J))
include hQ hQC hX ha hK hU hE henergy

theorem column_dyadic_window_energy :
    (gaussEnergy Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>a I*columnPhase logAnnulus
        (Real.log <| ‖eisEmbedding <| element Q C hC.1 s.columns I‖^2/X) θ) U K).re≤
      (windowBudget J t E*(1+‖θ‖)^J)^2:=column_window_energy s Q C hQ hC hQC τ t θ X hX
    logAnnulus logAnnulus_compact logAnnulus_smooth L a ha U K hK hU J E hE henergy |>.trans
      <| shifted_window_budget J t θ E hE

theorem column_star_dyadic_window_energy :
    (gaussEnergy Finset.univ (element Q C hC.1 s.columns) (element_supported Q C hC.1 s.columns)
      (fun I=>a I*star (columnPhase logAnnulus
        (Real.log <| ‖eisEmbedding <| element Q C hC.1 s.columns I‖^2/X) θ)) U K).re≤
      (windowBudget J t E*(1+‖θ‖)^J)^2:=by
  simpa only [star_logAnnulus_column,norm_neg] using
    column_dyadic_window_energy s Q C hQ hC hQC τ t (-θ) X hX L a ha U K hK hU J E hE henergy

end OAI.SevenEighths.CenteredMomentFirstPhysicalSource
