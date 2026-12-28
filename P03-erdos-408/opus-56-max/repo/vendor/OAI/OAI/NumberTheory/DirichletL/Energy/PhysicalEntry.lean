module

public import OAI.NumberTheory.DirichletL.Energy.OriginalSource

public section

namespace OAI.SevenEighths.CenteredMomentEnergyPhysicalEntry

open CenteredMomentEnergyState

lemma natural_inverse_scale {Z Bmask bΦ } (state:NaturalState Z Bmask bΦ)
    (B:ℝ)(hB:0≤B):state.radial.scale⁻¹≤Z^B :=(inv_le_one_of_one_le₀ (by
      rw [state.scale_eq]
      exact Real.one_le_rpow state.base_ge_one state.row_nonneg)).trans (Real.one_le_rpow state.base_ge_one hB)
