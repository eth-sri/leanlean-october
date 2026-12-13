module

public import RequestProject.RiemannMappingSmoothCollar
public import RequestProject.LocalConformalBoundaryParamSync
public import RequestProject.LocalConformalReducedBoundaryBound
public import RequestProject.LocalConformalHerglotzBoundaryTransfer
public import RequestProject.BoundaryOrigin
public import RequestProject.CayleyChosenOrigin
public import RequestProject.Reparam

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric
open scoped Real

theorem uniform_cayley_rank_bound_of_original_smooth_domain
    {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    (E₀ : ℝ) (hE₀ : 0 < E₀) (m : ℕ)
    (hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E₀}.encard = m)
    (hU₀ : monodromyAt γ E₀ ≠ 1) :
    ∃ A δ : ℝ, 0 < δ ∧ ∀ E, 0 < E → |E - E₀| < δ →
      (∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) →
      CayleyRankBound (monodromyAt γ E) A m := by
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  let Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2 := fun E => Classical.choose (transport_exists_of_lipschitz γ hKγ E)
  have hWs : ∀ E, IsTransport γ E (Ws E) := fun E => Classical.choose_spec (transport_exists_of_lipschitz γ hKγ E)
  obtain ⟨t, ht, ε, hε, _, hcut⟩ :=
    exists_boundary_origin_of_boundaryParam hγ hWs hE₀ (by simpa only [monodromyAt_eq hKγ (hWs E₀)] using hU₀)
  let γt : ℝ → ℂ := fun θ => γ (θ + t)
  have hγt : IsBoundaryParam Ω γt := hγ.shift t
  obtain ⟨R, C, K, F, e, hR, _, _, hFs, hhol, _, himage, _, hC, hK, he, hsource, hes, _, _⟩ :=
    exists_smoothConformal_coordinates Ω hb hS hsc
  obtain ⟨φ, _, c, L, himageφ, _, hFsφ, hbφ, hLφ, hholφ, hinjφ, hCφ, hKφ, heφ, hsourceφ, hesφ, hγtφ, hτ, _, hcoord, hΓLip, _⟩ :=
    exists_localConformal_original_boundary_coordinates hR F hFs (himage ▸ hb) (himage ▸ hS.isLipschitzDomain) hhol
      hC hK e he hsource hes (himage ▸ hγt)
  let D : ConformalChart := ⟨R, C, K, hR, localConformalRotate F φ, hFsφ, hbφ, hLφ, hholφ,
    hinjφ.mono ball_subset_closedBall, hCφ, hKφ, localConformalRotatePartialHomeomorph e φ, heφ, hsourceφ, hesφ⟩
  let τ : ℝ → ℝ := localConformalRotateTraceReparam (normalizedArcReparam (physicalCircleTrace F)) φ
  let Γ : ℝ → ℂ := physicalCircleTrace D.F
  let WΓ : ℝ → ℝ → Ell2 →L[ℂ] Ell2 := fun E => Classical.choose (transport_exists_of_lipschitz Γ hΓLip E)
  have hWΓ : ∀ E, IsTransport Γ E (WΓ E) := fun E => Classical.choose_spec (transport_exists_of_lipschitz Γ hΓLip E)
  obtain ⟨Kγt, hKγt⟩ := hγt.lipschitz
  obtain ⟨Wt, hWt⟩ := transport_exists_of_lipschitz γt hKγt E₀
  obtain ⟨Kτ, hKτ⟩ := hτ.lipschitz
  have hmono : monodromy (WΓ E₀) = monodromy Wt :=
    monodromy_comp hKγt hτ.monotone hKτ hτ.zero hτ.endpoint hWt (by rw [← show Γ = γt ∘ τ from funext hcoord]; exact hWΓ E₀)
  have hcutΓ : cutC (WΓ E₀ (2 * π)) (basisVec 0) ≠ 0 := by
    have heq : cutC (WΓ E₀ (2 * π)) (basisVec 0) = cutC (Wt (2 * π)) (basisVec 0) := by
      change monodromy (WΓ E₀) (basisVec 0) - basisVec 0 = monodromy Wt (basisVec 0) - basisVec 0; rw [hmono]
    rw [heq]; exact hcut E₀ ⟨by linarith, by linarith⟩ Wt hWt
  have himageφΩ : D.Ω = Ω := himageφ.trans himage
  have hmult : originalNeumannMultiplicity D.Ω E₀ = m := by
    unfold originalNeumannMultiplicity; rw [himageφΩ, hm]; exact ENat.toNat_coe m
  obtain ⟨A, δ, _, hδ, hbound⟩ :=
    exists_uniform_originalHerglotz_bound_of_normalized D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC
      hγtφ hτ hcoord hΓLip WΓ hWΓ E₀ hcutΓ
      (exists_localConformal_normalized_reduced_boundary_bound D hγtφ hτ hcoord hΓLip WΓ hWΓ hE₀ hcutΓ)
  refine uniform_cayley_rank_bound_of_chosen_origin hKγ hγ.periodic E₀ m
    (fun E => ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) ⟨t, ht, A, δ, hδ, fun E hE hnear hnr W hW => ?_⟩
  subst m
  exact hbound E hE hnear (by simpa only [himageφΩ] using hnr) W hW

end PolyaNeumann

end
