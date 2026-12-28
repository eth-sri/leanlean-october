module

public import OAI.NumberTheory.DirichletL.Hecke.RayFamily
public import OAI.NumberTheory.DirichletL.PrimeCounting.RayAsymptotic
public import OAI.NumberTheory.DirichletL.PrimeCounting.IdealPrimeMass

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Topology

namespace SevenEighths.HeckeRayPrimes

open HeckeFamily

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

theorem quotientClassCoeff_ratio_tendsto
    (H) (hH : RayOrthogonality.globalUnits M ≤ H) :
    Tendsto (fun N => cumsum (PNT.RayAsymptotic.quotientClassCoeff M H) N / N)
      atTop (𝓝 ((RayQuotient.classNumber M H)⁻¹)) :=
  PNT.RayAsymptotic.quotientClassCoeff_ratio_tendsto M H hH (show PNT.RayAsymptotic.AnalyticFamily M (fun χ => LFunction (HeckeRayFamily.character M χ)) (HeckeOrigin.poleRemoved (HeckeRayFamily.character M 1) 1) by
      refine ⟨?_, ?_, ?_, ?_, HeckeOrigin.poleRemoved_one_ne_zero _ rfl⟩
      · intro χ s hs
        exact LFunction_eq_series _ hs
      · intro χ s hs hpole
        rcases hpole with hχ | hs1
        · exact (LFunction_entire_nonprincipal _ (fun h => hχ ((OAI.SevenEighths.HeckeRayFamily.principal_iff M χ).mp h))).analyticAt s
        · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
          filter_upwards [isOpen_ne.mem_nhds (show s ≠ 0 by
              intro h
              norm_num [h] at hs), isOpen_ne.mem_nhds hs1] with z hz0 hz1
          exact LFunction_differentiableAt _ hz0 (Or.inl hz1)
      · intro χ s hs hpole
        exact HeckeRayFamily.character_boundary_ne_zero M χ hs hpole.symm
      · apply PNT.RayAsymptotic.principalRegularization_analyticAt_of_local
          _ (HeckeOrigin.poleRemoved (HeckeRayFamily.character M 1))
          ((HeckeOrigin.poleRemoved_entire _).analyticAt 1)
        filter_upwards [isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0)] with s hs0
        intro hs1
        exact (HeckeOrigin.poleRemoved_eq _ hs0 hs1).symm)
