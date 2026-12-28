import GS.Topo
open Set Filter Topology
open scoped Manifold ContDiff
namespace GS
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- a chart of a subset near `X` from an analytic immersion that is locally onto the subset -/
theorem exists_chart {S : Set F} {φ : E → F} {j : E →L[ℝ] F} {q : F →L[ℝ] E} {X : S} (hφ : ContDiff ℝ ⊤ φ) (hS : ∀ e, φ e ∈ S) (h0 : φ 0 = X) (hj : HasFDerivAt φ j 0)
    (hq : ∀ e, q (j e) = e) (hN : 𝓝[S] X.1 ≤ map φ (𝓝 0)) : ∃ (c : OpenPartialHomeomorph S E) (ψ : F → E), X ∈ c.source ∧ c X = 0 ∧
      (∀ Y, c Y = ψ Y) ∧ (∀ Y ∈ c.source, ContDiffAt ℝ ⊤ ψ Y) ∧ ∀ e, (c.symm e : F) = φ e := by
  have h1 : ContDiffAt ℝ ⊤ (fun e => q (φ e - X)) 0 := by fun_prop
  have h2 : HasFDerivAt (fun e => q (φ e - X)) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
    (q.hasFDerivAt.comp (0 : E) (hj.sub_const X.1)).congr_fderiv (by ext e; exact hq e)
  let f := h1.toOpenPartialHomeomorph _ h2 (by simp)
  let ψ Y := f.symm (q (Y - X))
  have hf : (0 : E) ∈ f.source := h1.mem_toOpenPartialHomeomorph_source h2 (by simp)
  have hf0 : f 0 = 0 := by change q (φ 0 - X) = 0; simp [h0]
  have hs0 : f.symm 0 = 0 := by simpa only [hf0] using f.left_inv hf
  have t : Tendsto (fun Y : F => q (Y - X)) (𝓝 X) (𝓝 0) := (by fun_prop : Continuous fun Y : F => q (Y - X)).tendsto' _ _ (by simp)
  have hs : ∀ᶠ Y in 𝓝 X.1, ContDiffAt ℝ ⊤ ψ Y ∧ (Y ∈ S → φ (ψ Y) = Y ∧ ψ Y ∈ f.source) := by
    refine .and ?_ (eventually_nhdsWithin_iff.1 (hN (mem_map.2 ?_)))
    · have : ContDiffAt ℝ ⊤ f.symm 0 := f.contDiffAt_symm (hf0 ▸ f.map_source hf) (by rw [hs0]; exact h2) (by rw [hs0]; exact h1)
      filter_upwards [t.eventually (this.eventually (by simp))] with Y hY
      exact hY.comp Y (by fun_prop)
    · filter_upwards [f.open_source.mem_nhds hf] with e he
      have : ψ (φ e) = e := f.left_inv he
      exact ⟨congrArg φ this, this.symm ▸ he⟩
  obtain ⟨N, hN, hNo, hX⟩ := mem_nhds_iff.1 hs
  refine ⟨{ toFun := fun Y => ψ Y
            invFun := fun e => ⟨φ e, hS e⟩
            source := Subtype.val ⁻¹' N
            target := f.source ∩ φ ⁻¹' N
            map_source' := fun Y hY => ⟨((hN hY).2 Y.2).2, by simpa [((hN hY).2 Y.2).1] using hY⟩
            map_target' := fun e he => he.2
            left_inv' := fun Y hY => Subtype.ext ((hN hY).2 Y.2).1
            right_inv' := fun e he => f.left_inv he.1
            open_source := hNo.preimage continuous_subtype_val
            open_target := f.open_source.inter (hNo.preimage hφ.continuous)
            continuousOn_toFun := fun Y hY => ((hN hY).1.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
            continuousOn_invFun := (hφ.continuous.subtype_mk _).continuousOn }, ψ, hX, ?_, fun Y => rfl, fun Y hY => (hN hY).1, fun e => rfl⟩
  change f.symm (q (X - X)) = 0
  simpa using hs0
end GS
