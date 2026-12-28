import GS.Geo
open Matrix Polynomial
namespace GS
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- orthogonal projections for a positive definite form -/
theorem exists_proj (hs : ∀ x y, B x y = B y x) (hp : ∀ x, B x x = 0 → x = 0) (W : Submodule ℝ V) :
    ∃ p : V →ₗ[ℝ] V, ∀ x y, p x = y ↔ y ∈ W ∧ ∀ z ∈ W, B z (x - y) = 0 := by
  have h : IsCompl W (B.orthogonal W) := (B.isCompl_orthogonal_iff_disjoint fun x y h => hs y x ▸ h).2 (Submodule.disjoint_def.2 fun x h h' => hp x (h' x h))
  refine ⟨W.projection _ h, fun x y => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨Submodule.projection_apply_mem h x, Submodule.sub_projection_mem h x⟩
  · rw [← sub_add_cancel x y, map_add, (Submodule.projection_apply_eq_zero_iff h).2 h2, (Submodule.projection_eq_self_iff h _).2 h1, zero_add]

/-- a symmetric operator has a pseudo-inverse that is a polynomial in it -/
theorem exists_pinv (hp : ∀ x, B x x = 0 → x = 0) {N : Module.End ℝ V} (hN : ∀ x y, B (N x) y = B x (N y)) :
    ∃ f : ℝ[X], N * N * aeval N f = N := by
  have key (g : ℝ[X]) : g ≠ 0 → N * aeval N g = 0 → ∃ f : ℝ[X], N * N * aeval N f = N := by
    refine g.recOnHorner (by simp) (fun p a h0 ha _ _ h => ?_) fun p hp0 ih _ h => ih hp0 ?_
    · refine ⟨-C a⁻¹ * divX p, ?_⟩
      have e := divX_mul_X_add p
      rw [h0, C_0, add_zero, mul_comm] at e
      rw [← e] at h
      simp [mul_add, Algebra.algebraMap_eq_smul_one] at h ⊢
      rw [mul_assoc, eq_neg_of_add_eq_zero_left h]
      simp [ha]
    · rw [mul_comm] at h
      ext x
      refine hp _ ((hN _ _).trans ?_)
      simpa using congr(B (aeval N p x) ($h x))
  exact key _ N.charpoly_monic.ne_zero (by rw [LinearMap.aeval_self_charpoly, mul_zero])
end
end GS
