module

public import RequestProject.LocalConformalVekuaTransport
public import RequestProject.LocalConformalHardySubspace
public import RequestProject.PositiveFourierBasis

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Filter
open scoped Topology InnerProductSpace

local notation "H₀" => nonpositiveFourierSubspace

theorem exists_localConformal_fixed_fourier_complement_of_cutC_ne_zero
    (D : ConformalChart) {E₀ : ℝ} (hE₀ : 0 ≤ E₀) {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : IsTransport (physicalCircleTrace D.F) E₀ W)
    (hcut : cutC (W (2 * Real.pi)) (basisVec 0) ≠ 0) :
    ∃ (d : ℕ) (u : Fin d → H₀ᗮ) (v : Fin d → L2Z),
      (∀ r, (Function.support ((u r : L2Z) : ℤ → ℂ)).Finite) ∧
      (∀ r, (Function.support (v r : ℤ → ℂ)).Finite) ∧
      ∃ U ∈ 𝓝 E₀,
        (∀ E ∈ U, IsUnit ((normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
          (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
          (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ)).comp (H₀).subtypeL ∘L
          (H₀).orthogonalProjection +
          (Submodule.subtypeL H₀ᗮ + ∑ r, InnerProductSpace.rankOne ℂ (v r) (u r)) ∘L
            H₀ᗮ.orthogonalProjection)) ∧
        ContinuousOn (fun E : ℝ => Ring.inverse ((normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
          (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
          (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ)).comp (H₀).subtypeL ∘L
          (H₀).orthogonalProjection +
          (Submodule.subtypeL H₀ᗮ + ∑ r, InnerProductSpace.rankOne ℂ (v r) (u r)) ∘L
            H₀ᗮ.orthogonalProjection)) U := by
  let hβ := localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs
  let ha := localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs
  let hg := localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs
  have hJ : Continuous fun E : ℝ => (normalizedConormal hβ ha hg (E : ℂ)).comp (H₀).subtypeL :=
    ((continuous_normalizedConormal hβ ha hg).comp Complex.continuous_ofReal).clm_comp continuous_const
  have heq : (normalizedConormal hβ ha hg (E₀ : ℂ)).comp (H₀).subtypeL ∘L (H₀).orthogonalProjection +
      Submodule.subtypeL H₀ᗮ ∘L H₀ᗮ.orthogonalProjection - (1 : L2Z →L[ℂ] L2Z) =
      (normalizedConormal hβ ha hg (E₀ : ℂ) - (1 : L2Z →L[ℂ] L2Z)) ∘L ((H₀).subtypeL ∘L (H₀).orthogonalProjection) := by
    ext1 x
    have hx := (H₀).starProjection_add_starProjection_orthogonal x
    rw [Submodule.starProjection_apply, Submodule.starProjection_apply] at hx
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, Submodule.subtypeL_apply]
    rw [← sub_eq_zero, show (H₀ᗮ.orthogonalProjection x : L2Z) = x - ((H₀).orthogonalProjection x : L2Z) from
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hx)]
    abel
  have hcpt : IsCompactOperator ((normalizedConormal hβ ha hg (E₀ : ℂ)).comp (H₀).subtypeL ∘L
      (H₀).orthogonalProjection + Submodule.subtypeL H₀ᗮ ∘L H₀ᗮ.orthogonalProjection - (1 : L2Z →L[ℂ] L2Z)) :=
    heq ▸ (isCompactOperator_normalizedConormal_sub_one hβ ha hg E₀).comp_clm _
  have hinj : Function.Injective ((normalizedConormal hβ ha hg (E₀ : ℂ)).comp (H₀).subtypeL) := fun b d hbd =>
    Subtype.ext (localConformalVekuaConormal_injective_on_nonpositive_of_cutC_ne_zero D E₀ hE₀ hW hcut b.property d.property hbd)
  obtain ⟨d, u, v, hu, hv, U, hU, hunit, hcont⟩ :=
    exists_fixed_complement_basis H₀ hJ hcpt hinj stdBasisZ positiveFourierHilbertBasis
  exact ⟨d, u, v, (fun r => finite_support_of_mem_span_positiveFourierHilbertBasis (hu r)),
    (fun r => finite_support_of_mem_span_stdBasisZ (hv r)), U, hU, hunit, hcont⟩

end PolyaNeumann

end
