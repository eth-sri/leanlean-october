module

public import OAI.NumberTheory.DirichletL.Moments.CommonPairedSource
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonAsymmetric

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalGates
open scoped Classical
open HeckeFamily ConcretePrimeRowBridge CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentFixedRowMask CenteredExceptionalProfile
open CenteredMomentSecondHeightFamily
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s:Input ι)

section
variable (C:HeckeIdeal)

omit [DecidableEq ι] in
theorem coordinate_dvd (B:actualAllocations s.pools C)(j:ι⊕Fin 2):
    B.val j∣C:=Finset.dvd_prod_of_mem B.val (Finset.mem_univ j) |>.trans
    <| dvd_of_eq (Finset.mem_filter.mp B.property).2

variable (hC:C≠0) (B:actualAllocations s.pools C) (j:ι⊕Fin 2)
include hC

omit [DecidableEq ι] in
theorem coordinate_norm_le :
    𝒩 (B.val j)≤Ideal.absNorm C:=by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC)
    <| map_dvd Ideal.absNorm <| coordinate_dvd s C B j

omit [DecidableEq ι] in
theorem extracted_lower (Z r X:ℝ)(hZ:1<Z)(hX:Z^r≤X):
    Z^(r-Real.logb Z 𝒩 C)≤X/Ideal.absNorm (B.val j):=by
  have hz:=zero_lt_one.trans hZ
  rw [Real.rpow_sub hz,Real.rpow_logb hz hZ.ne' <| by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC]
  exact div_le_div₀ (Real.rpow_nonneg hz.le r |>.trans hX) hX (alloc_norm_pos s C B j)
    <| coordinate_norm_le s C hC B j

end

omit [DecidableEq ι] in
theorem common_mask_inducing (C R Q:HeckeIdeal)(hC:C≠0)(hR:R≠0)
    (B:actualAllocations s.pools C)(z:HeckeO)(hz:z≠0):
    FixedInducingRow (commonData s C R B).η Q (commonData s C R B).m
      (commonData s C R B).A z ↔ FixedInducingRow s.η Q fixedBadMask 1 z:=fixedInducingRow_mul_mask_iff s.η Q fixedBadMask (idealGenerator <| R*C) 1 z
    fixedBadMask_ne_zero (idealGenerator_ne_zero _ <| mul_ne_zero hR hC) one_ne_zero hz
    (dvd_mul_right _ _) <| dvd_mul_left _ _

omit [DecidableEq ι] in
theorem common_conductor (C R:HeckeIdeal)(B:actualAllocations s.pools C)(z:HeckeO):
    HeckeRowClosure.rowConductorBound (commonData s C R B).η (commonData s C R B).m 1
      ((commonData s C R B).A*z)=
      s.η.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*C.absNorm)*⟮z⟯.absNorm:=by
  simp only [commonData,HeckeRowClosure.rowConductorBound,one_mul,
    ←Ideal.span_singleton_mul_span_singleton,span_idealGenerator,map_mul,Ideal.span_singleton_one,Ideal.absNorm_top,one_pow]
  ring

end OAI.SevenEighths.CenteredMomentCommonExceptionalGates

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon
open scoped Classical
open HeckeFamily ConcretePrimeRowBridge CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredExceptionalProfile CenteredMomentSecondHeightFamily
open CenteredMomentCommonExceptionalGates CenteredMomentFiniteProfileExceptional
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {wlo whi:ℝ}

omit [DecidableEq ι] in
theorem common_admissible (s:Input ι)(p:Profiles wlo whi)(C R Q:HeckeIdeal)(hC:C≠0)(hR:R≠0)
    (B:actualAllocations s.pools C)(Z width r:ℝ)(hZ:1<Z)(z:HeckeO)(hz:z≠0)
    (hP:∀i,1≤s.P i)(hex:FixedInducingRow s.η Q fixedBadMask 1 z)
    (hcond:(s.η.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
      ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*C.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^width)
    (hW₁:s.W₁=p.profile 0)(hW₂:s.W₂=p.profile 1)
    (hX₁:Z^r≤s.X₁)(hX₂:Z^r≤s.X₂)(hY₁:Z^r≤s.Y₁)(hY₂:Z^r≤s.Y₂):
    ProfileAdmissible (commonData s C R B) p Q Z width
      (r-Real.logb Z 𝒩 C) z:=by
  refine ⟨fun i=>hP i.val,?_,one_ne_zero,hz,?_,?_,?_,?_,hW₁,hW₂,?_,?_,?_,?_⟩
  · exact mul_ne_zero fixedBadMask_ne_zero <| idealGenerator_ne_zero _ <| mul_ne_zero hR hC
  · exact dvd_mul_right _ _ |>.trans <| dvd_mul_right _ _
  · exact dvd_mul_left _ _ |>.trans <| dvd_mul_right _ _
  · rw [common_conductor]
    simpa only [Nat.cast_mul] using hcond
  · exact common_mask_inducing s C R Q hC hR B z hz |>.mpr hex
  · apply extracted_lower <;> assumption
  · apply extracted_lower <;> assumption
  · apply extracted_lower <;> assumption
  · apply extracted_lower <;> assumption

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon
