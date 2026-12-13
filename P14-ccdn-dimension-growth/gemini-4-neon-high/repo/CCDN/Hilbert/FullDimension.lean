/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
import CCDN.Hilbert.CoordinateIndependence

/-! Full ambient Hilbert dimension forces the ideal to be zero. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem ideal_eq_bot_of_full_hilbert_dimension
    {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤)
    (hdim : (filteredHilbertPolynomial I).natDegree = Fintype.card σ) : I = ⊥ := by
  classical
  obtain ⟨U, hU, hAI⟩ := exists_hilbert_dimension_independent_coordinates I hI
  have hcard : Fintype.card U = Fintype.card σ := by simpa only [Nat.card_eq_fintype_card, hdim] using hU
  have hmem (i : σ) : i ∈ U := by_contra fun hn => by
    have := Fintype.card_subtype_lt hn
    have : Fintype.card U = Fintype.card {x // x ∈ U} := Fintype.card_congr (Equiv.refl _)
    omega
  have hi : AlgebraicIndependent K (fun i : σ => (Ideal.Quotient.mk I) (X i)) :=
    hAI.comp (fun i => ⟨i, hmem i⟩) fun _ _ h => congrArg Subtype.val h
  have he : aeval (fun i : σ => (Ideal.Quotient.mk I) (X i)) = Ideal.Quotient.mkₐ K I := by ext; simp
  have hk := (RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mkₐ K I).toRingHom).mp (he ▸ hi)
  simpa only [Ideal.Quotient.mkₐ_toRingHom, Ideal.mk_ker] using hk

end
end CCDN
