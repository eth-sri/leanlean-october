module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalCommonSaving

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalPhysical
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve UniqueFactorizationMonoid
open CenteredMomentSecondPhysicalLedger CenteredMomentFiniteProfileExceptional
open CenteredMomentFiniteProfileExceptionalCommon CenteredMomentCommonRadialData
open CenteredMomentExceptionalAmplitudePair CenteredMomentCommonExceptionalCost
open CenteredMomentAllocatedDetectorAmplitude CenteredMomentCanonicalFirst CenteredMomentForcing
open CenteredMomentSecondCanonicalNonunit CenteredMomentHeckeColumnWindow CenteredMomentLogDyadic
open CenteredMomentSectorLocalization CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondCanonicalScalar
universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

lemma profileMass_self {wlo whi:ℝ} (Sprofile:Finset (ℕ×ℕ)) (s:Input ι)(p:Profiles wlo whi)(J:ℕ):
    profileMass Sprofile s.toData s.toData p p J=
      p.control Sprofile^2*(1+‖s.t‖)^(2*J)*slotControl s.toData^2*volume s.toData:=by
  have hs:volume s.toData=Real.sqrt (volume s.toData)*Real.sqrt (volume s.toData):=by
    nlinarith [Real.sq_sqrt (volume_pos s.toData).le]
  unfold CenteredMomentFiniteProfileExceptionalCommon.profileMass
  rw [show 2*J=J+J by omega,pow_add]
  conv_rhs => rw [hs]
  ring

lemma count_power (Z h f e:ℝ)(hZ:1<Z)(hh:0<h)(hf:0<f):
    Z^((Real.logb Z h-4*Real.logb Z f)/6+e)=
      h ^ᵣ (1/6)/f ^ᵣ (2/3)*Z^e:=by
  have hz :=zero_lt_one.trans hZ
  rw [show (Real.logb Z h-4*Real.logb Z f)/6+e=
    Real.logb Z h*(1/6)-Real.logb Z f*(2/3)+e by ring,
    Real.rpow_add hz,Real.rpow_sub hz,Real.rpow_mul hz.le,Real.rpow_mul hz.le,
    Real.rpow_logb hz (ne_of_gt hZ) hh,Real.rpow_logb hz (ne_of_gt hZ) hf]

section
variable {wlo whi:ℝ} (Sprofile:Finset (ℕ×ℕ)) (s:Input ι) (p:Profiles wlo whi) (J:ℕ)

section
variable (Q:HeckeIdeal) (K:ℝ)

def profileFactor :ℝ:=
  K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card)*(1+2*Real.pi)^(4*J)*
    p.control Sprofile^2*(1+‖s.t‖)^(2*J)*slotControl s.toData^2*frozenProfile s^2*
    (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2

omit [DecidableEq ι] in
lemma profileFactor_nonneg (hK:0≤K):
    0≤profileFactor Sprofile s p J Q K:=by
  unfold profileFactor
  positivity

end

variable (Q C D:HeckeIdeal) (hC:Supported C) (_hD:Supported D) (U:Finset <| CommonIndex C D)
include hC

lemma sourceBudget_exact (K Z ε δ θ r h:ℝ)
    (hZ:1<Z)(hh:0<h):
    sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z h)=
      profileFactor Sprofile s p J Q K*
      Z^(2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
      (𝒩 C*D.absNorm)^θ*
      (h ^ᵣ (1/6)/(forcingNorm C D U) ^ᵣ (2/3)*volume s.toData^2/
        (𝒩 C*D.absNorm)):=by
  have hf:0<forcingNorm C D U:=common_product_pos C D hC _
  unfold sourceBudget
  simp only [forcingNorm] at hf ⊢
  rw [Real.one_rpow, mul_one,
    show (Real.logb Z h-4*Real.logb Z 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val) (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+2*ε+δ-
      max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0=
      (Real.logb Z h-4*Real.logb Z 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val) (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+
        (2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0) by ring,
    count_power Z h 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val) (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U) _ hZ hh hf,profileMass_self]
  unfold profileFactor
  ring

include _hD in
theorem central_sourceBudget_exact (K Z ε δ θ r Kphys:ℝ)(n:Fin 4→ℤ)(hZ:1<Z):
    1/volume s.toData*outerScalar C D Kphys n*normalizer C D U*
      sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z <| dyadicScale <| n 1)/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))=
    profileFactor Sprofile s p J Q K*
      Z^(2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
      (𝒩 C*D.absNorm)^θ*
      centralPhysicalCost C D U Kphys (volume s.toData) n/
      (𝒩 (∏P:CommonIndex C D,P.val)*(forcingNorm C D U) ^ᵣ (1/3)):=by
  have hf:0<forcingNorm C D U:=common_product_pos C D hC _
  have hp:=common_product_pos C D hC Finset.univ
  rw [sourceBudget_exact Sprofile s p J Q C D hC U K Z ε δ θ r _ hZ <| dyadicScale_pos _,show (forcingNorm C D U) ^ᵣ (2/3)=
      (forcingNorm C D U) ^ᵣ (1/3)*(forcingNorm C D U) ^ᵣ (1/3) by
    rw [←Real.rpow_add hf];congr 1;ring]
  unfold centralPhysicalCost
  field_simp

end
open scoped SchwartzMap
open IdealMobiusDivisorSum CenteredMomentSecondExceptionalPhysicalSaving
open CenteredMomentFirstCanonicalAllowance CenteredMomentRankinRadical

theorem original_budget_physical_saving_full
    {wlo whi:ℝ} (Sprofile:Finset (ℕ×ℕ)) (s:Input ι)(p:Profiles wlo whi)(J:ℕ)(Q C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(U:Finset <| CommonIndex C D)
    (K Z ε δ θ r Kphys a:ℝ)(n:Fin 4→ℤ)(hK:0≤K)(hZ:1<Z)
    (hKphys:0<Kphys)(ha:0<a)
    (η:Character)(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)
    (R:ℝ)(rows:Finset HeckeO)(hrows:∀z∈rows,z≠0)(W:𝒮ℂ)
    (hlower:∀I:HeckeIdeal,β I≠0→a*volume s.toData≤𝒩 I)
    (hne:physicalBlock η t S β C D hC hD U R rows W Kphys n≠0) :
    1/volume s.toData*outerScalar C D Kphys n*normalizer C D U*
      sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z <| dyadicScale <| n 1)/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))≤
    profileFactor Sprofile s p J Q K*
      Z^(2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
      (𝒩 C*D.absNorm)^θ*
      ((volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*a ^ᵣ (-2/3))*
      Z^(-(Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3)/
      𝒩 (commonRadical C D) := by
  have hp:0<𝒩 (commonRadical C D):=by
    rw [←common_ideal_product]
    exact common_product_pos C D hC Finset.univ
  have hf:=forcingNorm_ge_one C D hC U
  have hfp:1≤(forcingNorm C D U) ^ᵣ (1/3):=Real.one_le_rpow hf <| by norm_num
  have hcost:=original_block_physical_cost η t S β C D hC hD hCD U R rows hrows W Kphys n
    hKphys (volume s.toData) a Z (volume_pos s.toData) ha hZ hlower hne
  let A :=profileFactor Sprofile s p J Q K*
    Z^(2*ε+δ-max (r-min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)) 0)*
    (𝒩 C*D.absNorm)^θ
  let E :=(volume s.toData) ^ᵣ (1/3)*Kphys ^ᵣ (5/6)*a ^ᵣ (-2/3)*
    Z^(-(Real.logb Z 𝒩 C+Real.logb Z 𝒩 D)/3)
  have hA:0≤A:=mul_nonneg
    (mul_nonneg (profileFactor_nonneg Sprofile s p J Q K hK) <| Real.rpow_nonneg (by linarith) _)
    <| Real.rpow_nonneg (by positivity) _
  have hv:=volume_pos s.toData
  have hz :=zero_lt_one.trans hZ
  have hE:0≤E:=by dsimp [E];positivity
  rw [central_sourceBudget_exact Sprofile s p J Q C D hC hD U K Z ε δ θ r Kphys n hZ,
    common_ideal_product]
  change A*centralPhysicalCost C D U Kphys (volume s.toData) n/
    (𝒩 (commonRadical C D)*(forcingNorm C D U) ^ᵣ (1/3))≤_
  calc
    _≤A*E/(𝒩 (commonRadical C D)*(forcingNorm C D U) ^ᵣ (1/3)):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hA)
        <| mul_nonneg hp.le <| Real.rpow_nonneg (by linarith) _
    _≤A*E/𝒩 (commonRadical C D):=by
      bound
    _= _:=by ring

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalPhysical
