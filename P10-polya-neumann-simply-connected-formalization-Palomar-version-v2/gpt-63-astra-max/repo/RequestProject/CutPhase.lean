module

public import RequestProject.SpectralExpansion

/-! Cut logarithms and negative phase sums, indexed by an orthonormal
eigenfamily, so multiplicities need not enter the formulas. -/

@[expose] public section

noncomputable section

open scoped Real ComplexConjugate
open MeasureTheory

namespace PolyaNeumann

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The argument of `z` for the branch of the logarithm with cut through `e^{iε}` and value `0`
at `1`: the value in `(ε - 2π, ε)` (for unimodular `z ≠ 1, e^{iε}`). -/
def argCut (ε : ℝ) (z : ℂ) : ℝ := if argNeg z + 2 * π < ε then argNeg z + 2 * π else argNeg z

local notation "Op" => (Ell2 →L[ℂ] Ell2)

def cutPhaseSum (ε : ℝ) (U : Op) : ℝ := ∑' i, argCut ε (eigVal U i)

def phaseValue (Ω : Set ℂ) (γ : ℝ → ℂ) (E : ℝ) : ℝ :=
  ((volume Ω).toReal * E / 2 - ∑' i, argNeg (eigVal (monodromyAt γ E) i)) / (2 * π)

/-- A nonunit spectral value of `U` with `U - I` compact is an eigenvalue. -/
lemma exists_eigen_of_mem_spectrum {U : H →L[ℂ] H} (hC : IsCompactOperator ⇑(U - 1)) {k : ℂ}
    (hk : k ∈ spectrum ℂ U) (hk1 : k ≠ 1) : ∃ v : H, v ≠ 0 ∧ U v = k • v := by
  have hk' : k - 1 ∈ spectrum ℂ (U - 1) := by
    rw [spectrum.mem_iff] at hk ⊢
    convert hk using 2
    rw [map_sub, map_one]; abel
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_mem_spectrum hC hk' (sub_ne_zero.mpr hk1)
  refine ⟨v, hv0, ?_⟩
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_smul, one_smul] at hv
  simpa using congrArg (· + v) hv

lemma Diagonal.mem_spectrum {U : Op} (h : Diagonal U) (i) : eigVal U i ∈ spectrum ℂ U := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.HasEigenvalue.mem_spectrum
    (Module.End.hasEigenvalue_of_hasEigenvector (x := eigVec U i)
      ⟨Module.End.mem_eigenspace_iff.mpr (h.apply i),(eigVec U).orthonormal.ne_zero _⟩)

lemma Diagonal.exists_index {U : Op} (h : Diagonal U) {z : ℂ} (hz : z ∈ spectrum ℂ U)
    (hn : z ≠ 1) : ∃ i, eigVal U i = z := by
  obtain ⟨v,hv,he⟩ := exists_eigen_of_mem_spectrum h.compact hz hn
  by_contra! ht
  apply hv
  apply (eigVec U).repr.injective
  ext i
  have h1 := ContinuousLinearMap.adjoint_inner_left U v (eigVec U i)
  rw [← ContinuousLinearMap.star_eq_adjoint,h.star_apply,he,inner_smul_left,
    inner_smul_right, Complex.conj_conj] at h1
  rw [map_zero, HilbertBasis.repr_apply_apply]
  exact (mul_eq_mul_right_iff.mp h1).resolve_left (ht i)

end General

/-- The monodromy `U_E` of a Lipschitz curve is unitary. -/
lemma monodromyAt_mem_unitary {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (E : ℝ) :
    monodromyAt γ E ∈ unitary (Ell2 →L[ℂ] Ell2) := by
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
  rw [monodromyAt_eq hW, monodromy, ← ContinuousLinearMap.star_eq_adjoint]
  exact Unitary.star_mem (transport_mem_unitary hW ⟨by positivity, le_rfl⟩)

lemma diagonal_monodromy {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {E : ℝ} (hE : 0 ≤ E) : Diagonal (monodromyAt γ E) :=
  ⟨monodromyAt_mem_unitary hK _,isCompactOperator_monodromyAt_sub_one hK hclosed hE⟩

end PolyaNeumann
