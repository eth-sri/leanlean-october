module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalBudget
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPhysicalSaving
public import OAI.NumberTheory.DirichletL.Moments.FirstCanonicalAllowance

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFiniteProfileExceptionalPhysical

open HeckeFamily CanonicalQuadraticSieve IdealMobiusDivisorSum CenteredMomentCommonRadialData CenteredMomentExceptionalAmplitudePair CenteredMomentFiniteProfileExceptional CenteredMomentSecondPhysicalLedger CenteredMomentSecondPhysicalBlock CenteredMomentSecondCanonicalScalar CenteredMomentCanonicalFirst CenteredMomentSectorLocalization CenteredMomentFirstCanonicalAllowance CenteredMomentRankinRadical

local notation "O"=>HeckeFamily.O

universe u

variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem original_budget_physical_saving_full
    {wlo whi:ℝ} (Sprofile:Finset (ℕ×ℕ)) (s:Input ι)(p:Profiles wlo whi)(J)(Q C D:Ideal O)(hC:Supported C)(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(U:Finset (CommonIndex C D))
    (K Z ε δ θ r Kphys a)(n)(hK:0≤K)(hZ:1<Z)
    (hKphys:0<Kphys)(ha:0<a)
    (η)(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (R)(rows:Finset O)(hrows:∀z∈rows,z≠0)(W)
    (hlower:∀I:Ideal O,β I≠0→a*volume s.toData≤(Ideal.absNorm I:ℝ))
    (hne:physicalBlock η t S β C D hC hD U R rows W Kphys n≠0) :
    1/volume s.toData *outerScalar C D Kphys n*normalizer C D U*
      sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z (dyadicScale (n 1)))/
      (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))≤
    profileFactor Sprofile s p J Q K*
      Z^(2*ε+δ-max (r-min (Real.logb Z (C.absNorm:ℝ)) (Real.logb Z (D.absNorm:ℝ))) 0)*
      ((C.absNorm:ℝ)*D.absNorm)^θ*
      (volume s.toData ^(1/3:ℝ)*Kphys^(5/6:ℝ)*a^(-2/3:ℝ))*
      Z^(-(Real.logb Z (C.absNorm:ℝ)+Real.logb Z (D.absNorm:ℝ))/3)/
      (Ideal.absNorm (commonRadical C D):ℝ) := by
  have hp:0<(Ideal.absNorm (commonRadical C D):ℝ):=by
    rw [←common_ideal_product]
    exact common_product_pos C D hC Finset.univ
  have hf:=show 1≤forcingNorm C D U by
      have hf:0<forcingNorm C D U:=common_product_pos C D hC _
      unfold forcingNorm at hf ⊢
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne_of_gt hf)
  have hfp:1≤ forcingNorm C D U ^(1/3:ℝ):=Real.one_le_rpow hf (by norm_num)
  have hcost:=original_block_physical_cost η t S β C D hC hD hCD U R rows hrows W Kphys n
    hKphys (volume s.toData) a Z (volume_pos s.toData) ha hZ hlower hne
  let A:ℝ:=profileFactor Sprofile s p J Q K*
    Z^(2*ε+δ-max (r-min (Real.logb Z (C.absNorm:ℝ)) (Real.logb Z D.absNorm)) 0)*
    (C.absNorm*D.absNorm)^θ
  let E:ℝ:= volume s.toData ^(1/3)*Kphys^(5/6)*a^(-2/3:ℝ)*
    Z^(-(Real.logb Z C.absNorm+Real.logb Z D.absNorm)/3)
  have hA:0≤A:=mul_nonneg
    (mul_nonneg (profileFactor_nonneg Sprofile s p J Q K hK) (Real.rpow_nonneg (by linarith) _))
    (Real.rpow_nonneg (by positivity) _)
  have hv:=volume_pos s.toData
  rw [show 1/volume s.toData *outerScalar C D Kphys n*normalizer C D U* sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z (dyadicScale (n 1)))/ (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))= profileFactor Sprofile s p J Q K* Z^(2*ε+δ-max (r-min (Real.logb Z (C.absNorm:ℝ)) (Real.logb Z (D.absNorm:ℝ))) 0)* ((C.absNorm:ℝ)*D.absNorm)^θ* centralPhysicalCost C D U Kphys (volume s.toData) n/ ((Ideal.absNorm (∏P:CommonIndex C D,P.val):ℝ)* forcingNorm C D U ^(1/3:ℝ)) by
      have hp:=common_product_pos C D hC Finset.univ
      rw [show sourceBudget Sprofile s p J Q C D U K Z ε δ θ r 1 (Real.logb Z (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 1)))= profileFactor Sprofile s p J Q K* Z^(2*ε+δ-max (r-min (Real.logb Z (C.absNorm:ℝ)) (Real.logb Z (D.absNorm:ℝ))) 0)* ((C.absNorm:ℝ)*D.absNorm)^θ* (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 1) ^(1/6:ℝ)/ forcingNorm C D U ^(2/3:ℝ)*OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData^2/ ((C.absNorm:ℝ)*D.absNorm)) by
          have hf:0<forcingNorm C D U:=common_product_pos C D hC _
          unfold sourceBudget
          simp only [forcingNorm] at hf ⊢
          rw [Real.one_rpow, mul_one, show (Real.logb Z (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 1))-4*Real.logb Z (Ideal.absNorm (OAI.SevenEighths.CenteredMomentForcing.forcingIdeal (fun P=>P.val) (leftExponent C D) (rightExponent C D) (OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitPartitionSet C D U))))/6+2*ε+δ-
              max (r-min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm)) 0=
              (Real.logb Z (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 1))-4*Real.logb Z (Ideal.absNorm (OAI.SevenEighths.CenteredMomentForcing.forcingIdeal (fun P=>P.val) (leftExponent C D) (rightExponent C D) (OAI.SevenEighths.CenteredMomentSecondCanonicalNonunit.nonunitPartitionSet C D U))))/6+
                (2*ε+δ-max (r-min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm)) 0) by ring,
            count_power Z (OAI.SevenEighths.CenteredMomentSectorLocalization.dyadicScale (n 1)) _ _ hZ (dyadicScale_pos _) hf,profileMass_self]
          unfold profileFactor
          ring,show forcingNorm C D U ^(2/3:ℝ)= forcingNorm C D U ^(1/3:ℝ)* forcingNorm C D U ^(1/3:ℝ) by
          rw [←Real.rpow_add (show 0<forcingNorm C D U from common_product_pos C D hC _)]
          ring]
      unfold centralPhysicalCost
      field_simp,
    common_ideal_product]
  calc
    _≤_:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hA)
        (mul_nonneg hp.le (Real.rpow_nonneg (by linarith) _))
    _≤_:=by
      apply div_le_div_of_nonneg_left (mul_nonneg hA (by positivity)) hp
      nlinarith
    _= _:=by ring
