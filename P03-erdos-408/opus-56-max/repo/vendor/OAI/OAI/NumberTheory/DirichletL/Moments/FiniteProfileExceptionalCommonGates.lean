module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonAsymmetric
public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalGates
public import OAI.NumberTheory.DirichletL.Moments.CommonLinearSource
public import OAI.NumberTheory.DirichletL.Moments.FixedRowMask

public section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon

open ConcretePrimeRowBridge CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredExceptionalProfile CenteredMomentSecondHeightFamily

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

open CenteredMomentCommonExceptionalGates CenteredMomentFiniteProfileExceptional

variable {wlo whi:ℝ}

omit [DecidableEq ι] in
theorem common_admissible (s:Input ι)(p:Profiles wlo whi)(C R Q:Ideal O)(hC:C≠0)(hR:R≠0)
    (B)(Z width r)(hZ:1<Z)(z)(hz:z≠0)
    (hP:∀i,1≤s.P i)(hex:FixedInducingRow s.η Q fixedBadMask 1 z)
    (hcond:(s.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm*
      (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^width)
    (hW₁:s.W₁=p.profile 0)(hW₂:s.W₂=p.profile 1)
    (hX₁:Z^r≤s.X₁)(hX₂:Z^r≤s.X₂)(hY₁:Z^r≤s.Y₁)(hY₂:Z^r≤s.Y₂):
    ProfileAdmissible (commonData s C R B) p Q Z width
      (r-Real.logb Z (Ideal.absNorm C:ℝ)) z :=by
  refine ⟨fun i=>hP i.val, mul_ne_zero fixedBadMask_ne_zero (idealGenerator_ne_zero _ (mul_ne_zero hR hC)),one_ne_zero,hz, (dvd_mul_right _ _).trans (dvd_mul_right _ _), (dvd_mul_left _ _).trans (dvd_mul_right _ _),?_, (OAI.SevenEighths.CenteredMomentFixedRowMask.fixedInducingRow_mul_mask_iff s.η Q fixedBadMask (idealGenerator (R*C)) 1 z
      fixedBadMask_ne_zero (idealGenerator_ne_zero _ (mul_ne_zero hR hC)) one_ne_zero hz
      (dvd_mul_right _ _) (dvd_mul_left _ _)).mpr hex,hW₁,hW₂, extracted_lower s C hC B (Sum.inr 0) Z r s.X₁ hZ hX₁, extracted_lower s C hC B (Sum.inr 1) Z r s.X₂ hZ hX₂, extracted_lower s C hC B (Sum.inr 0) Z r s.Y₁ hZ hY₁, extracted_lower s C hC B (Sum.inr 1) Z r s.Y₂ hZ hY₂⟩
  · rw [common_conductor]
    grind
