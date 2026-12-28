module

public import OAI.NumberTheory.DirichletL.Detector.RayPoolGood
public import OAI.NumberTheory.DirichletL.Detector.RayPoolDisjoint

public section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.ProbeRaySlots

open PrincipalSignalComparison ProbePrincipalResidueActual

local notation "Id" => Ideal HeckeFamily.O

variable (M : Id) [NeZero M]

variable (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

include hH

theorem power_ray_mass_and_normalizer {ι } [Fintype ι]
    (S) (W) (c d) (hc : 0<c) (hd : c≤d)
    (hsupp : ∀j,Function.support (W j)⊆Set.Ioo c d)
    (hW : ∀j,ContDiff ℝ ∞ (W j)) (hcompact : ∀j,HasCompactSupport (W j))
    (hp : ∀j,tsupport (W j)⊆Set.Ioi 0) (hW0 : ∀j y,0≤W j y) (hne : ∀j,W j≠0)
    (ell : ι→ℝ) (hell : ∀j,0<ell j) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠZ : ℝ in atTop,
      let T := fun j=>pool (RayQuotient.identityClass M H) S c d (Z^ ell j)
      (∀j,0<slotMass T (residueWeights W (fun j=>Z^ ell j)) j) ∧
      |(Probe.principalScalar Finset.univ Z (∑j,ell j)
        (slotMass T (residueWeights W (fun j=>Z^ ell j))))⁻¹|≤Z^eps := by
  filter_upwards [show ∀ᶠZ : ℝ in atTop,∀j,0<slotMass (fun j=>pool (RayQuotient.identityClass M H) S c d (Z^ ell j)) (residueWeights W (fun j=>Z^ ell j)) j by
      apply Filter.eventually_all.mpr
      intro j
      exact (tendsto_rpow_atTop (hell j)).eventually
        (show ∀ᶠx : ℝ in atTop,0<∑P∈pool (RayQuotient.identityClass M H) S c d x, (W j) ((Ideal.absNorm P.val:ℝ)/x)*(Ideal.absNorm P.val:ℝ)^(-(5/6:ℝ)) by
            filter_upwards [by
                apply PNT.AnnularPrimeMass.weightedPrimeSumDeleted_eventually_pos _ S
                  (inv_pos.mpr (by
                    simp))
                  (HeckeRayPrimes.quotientClassCoeff_ratio_tendsto M H hH) (W j) (hW j) (hcompact j) (hp j) (hW0 j) (hne j),
              eventually_gt_atTop 0] with x hx hx0
            rwa [pool_mass_eq_deleted _ _ _ hc hd (hsupp j) hx0]), ProbeRayNormalization.ray_principalScalar_inverse_subpower M H hH Finset.univ S W
        (fun _=>c) (fun _=>d) ell (fun _ _=>hc) (fun _ _=>hd) (fun j _=>hsupp j)
        (fun j _=>hW j) (fun j _=>hcompact j) (fun j _=>hp j) (fun j _=>hW0 j) (fun j _=>hne j)
        (fun j _=>hell j) eps heps] with Z hmass hinv
  exact ⟨hmass,hinv⟩
