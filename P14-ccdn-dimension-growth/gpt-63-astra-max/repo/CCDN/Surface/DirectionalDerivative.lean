/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.AffineLineLeading
public import CCDN.Algebra.HomogeneousTranslation
public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hilbert.AffineCurveDegree
import CCDN.Algebra.BinaryHomogeneousIrreducibility
import CCDN.Determinant.PlaneSingularities
public import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Surface.TopFormIrreducibility

/-! Directional derivatives of surfaces with absolutely irreducible top form. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The derivative `∑ i, v i * ∂f/∂xᵢ` of the polynomial `f` in the direction `v`. -/
def directionalDerivative {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (f : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, C (v i) * pderiv i f

/-- A directional derivative of `f` has total degree at most `f.totalDegree - 1`. -/
lemma directionalDerivative_totalDegree_le {K σ : Type*} [Field K] [Fintype σ]
    (v : σ → K) (f : MvPolynomial σ K) :
    (directionalDerivative v f).totalDegree ≤ f.totalDegree - 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simpa using pderiv_totalDegree_le f i)

private lemma directionalDerivative_map {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ]
    (φ : R →+* S) (v : σ → R) (f : MvPolynomial σ R) :
    directionalDerivative (fun i => φ (v i)) (map φ f) = map φ (directionalDerivative v f) := by
  simp [directionalDerivative, pderiv_map]

private lemma pderiv_homogeneousComponent {R σ : Type*} [CommRing R]
    (i : σ) (f : MvPolynomial σ R) {d : ℕ} (hd : 0 < d) :
    pderiv i (homogeneousComponent d f) = homogeneousComponent (d - 1) (pderiv i f) := by
  ext m
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
  have he : (m + Finsupp.single i 1).degree = m.degree + 1 := by simp
  grind

private lemma directionalDerivative_homogeneousComponent {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (f : MvPolynomial σ R) {d : ℕ} (hd : 0 < d) :
    directionalDerivative v (homogeneousComponent d f) =
      homogeneousComponent (d - 1) (directionalDerivative v f) := by
  simp [directionalDerivative, pderiv_homogeneousComponent _ _ hd]

private lemma irreducible_of_rename_succ {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (hf : Irreducible (rename Fin.succ f)) :
    Irreducible f := by
  have he (g : MvPolynomial (Fin n) K) :
      eval₂Hom C (Fin.cons 0 X) (rename Fin.succ g) = g := by
    rw [eval₂Hom_rename]
    simp
  refine ⟨fun h => hf.not_isUnit (h.map (rename Fin.succ)), ?_⟩
  intro a b hab
  rcases (hf.isUnit_or_isUnit (by rw [hab, map_mul])) with ha | hb
  · exact Or.inl (by simpa only [he] using ha.map (eval₂Hom C (Fin.cons 0 X)))
  · exact Or.inr (by simpa only [he] using hb.map (eval₂Hom C (Fin.cons 0 X)))

private lemma ternary_homogeneous_irreducible_pderiv_zero_ne_zero
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {d : ℕ}
    (f : MvPolynomial (Fin 3) K) (hf : f.IsHomogeneous d) (hir : Irreducible f)
    (hd : 2 ≤ d) : pderiv 0 f ≠ 0 := by
  intro hz
  have hv := notMem_vars_of_pderiv_eq_zero hz fun n hn _ ↦ Nat.cast_ne_zero.mpr hn.ne'
  have hs : ↑f.vars ⊆ Set.range (Fin.succ : Fin 2 → Fin 3) := by simp_all
  obtain ⟨g, hg⟩ := exists_rename_eq_of_vars_subset_range f Fin.succ (Fin.succ_injective 2) hs
  have hgh :=
    (IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective 2)).mp (hg ▸ hf)
  have := binary_homogeneous_irreducible_degree_le_one g hgh (irreducible_of_rename_succ g (hg ▸ hir))
  omega

private lemma homogeneousTranslation_directionalDerivative {K : Type*} [Field K] {n : ℕ}
    (v : Fin (n + 1) → K) (hv : v 0 ≠ 0) (f : MvPolynomial (Fin (n + 1)) K) :
    C (v 0) * pderiv 0 (homogeneousTranslation K (fun j => v j.succ / v 0) f) =
      homogeneousTranslation K (fun j => v j.succ / v 0) (directionalDerivative v f) := by
  let e := homogeneousTranslation K (fun j => v j.succ / v 0)
  have hX (i : Fin (n + 1)) : C (v 0) * pderiv 0 (e (X i)) = C (v i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e, homogeneousTranslation, homogeneousTranslationHom]
    · simp only [e, homogeneousTranslation, homogeneousTranslationHom, AlgEquiv.ofAlgHom_apply,
        aeval_X, Fin.cons_succ, map_add, pderiv_mul, pderiv_X_of_ne (Fin.succ_ne_zero j), pderiv_C,
        zero_mul, pderiv_X_self, mul_one, zero_add]
      rw [← C_mul]
      congr 1
      field_simp
  change C (v 0) * pderiv 0 (e f) = e (directionalDerivative v f)
  have hchain := MvPolynomial.pderiv_algHom e.toAlgHom f 0
  change pderiv 0 (e f) = ∑ i, e (pderiv i f) * pderiv 0 (e (X i)) at hchain
  rw [hchain, Finset.mul_sum]
  simp [directionalDerivative, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hC : e (C (v i)) = C (v i) := e.commutes _
  grind

private lemma directionalDerivative_renameEquiv {K σ : Type*} [CommRing K] [Fintype σ]
    (e : σ ≃ σ) (v : σ → K) (f : MvPolynomial σ K) :
    directionalDerivative (fun i => v (e.symm i)) (rename e f) =
      rename e (directionalDerivative v f) := by
  unfold directionalDerivative
  rw [← e.sum_comp]
  simp [pderiv_rename e.injective]

private lemma homogeneous_surface_directionalDerivative_ne_zero
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {d : ℕ}
    (f : MvPolynomial (Fin 3) K) (hf : f.IsHomogeneous d) (hir : Irreducible f)
    (hd : 2 ≤ d) (v : Fin 3 → K) (hv : v ≠ 0) : directionalDerivative v f ≠ 0 := by
  have hex : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  let e := Equiv.swap j 0
  let w : Fin 3 → K := fun i => v (e.symm i)
  have hw : w 0 ≠ 0 := by simpa [w, e] using hj
  let F := rename e f
  have hF : F.IsHomogeneous d := hf.rename_isHomogeneous
  have hiF :=
    (MulEquiv.irreducible_iff (f := (renameEquiv K e).toMulEquiv)).mpr hir
  let a : Fin 2 → K := fun i => w i.succ / w 0
  have hG :=
    homogeneousTranslation_homogeneous a hF
  have hiG :=
    (MulEquiv.irreducible_iff (f := (homogeneousTranslation K a).toMulEquiv)).mpr hiF
  intro hz
  have hzw : directionalDerivative w F = 0 := by
    change directionalDerivative (fun i => v (e.symm i)) (rename e f) = 0
    rw [directionalDerivative_renameEquiv, hz, map_zero]
  have h := homogeneousTranslation_directionalDerivative w hw F
  rw [hzw, map_zero] at h
  exact (ternary_homogeneous_irreducible_pderiv_zero_ne_zero _ hG hiG hd)
    ((mul_eq_zero.mp h).resolve_left (by simpa using hw))

private theorem top_irreducible_directionalDerivative_ne_zero
    {K L : Type*} [Field K] [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K →+* L) (f : MvPolynomial (Fin 3) K) {d : ℕ}
    (hir : Irreducible (map φ (homogeneousComponent d f))) (hd : 2 ≤ d)
    (v : Fin 3 → K) (hv : v ≠ 0) : directionalDerivative v f ≠ 0 := by
  have hhom : (map φ (homogeneousComponent d f)).IsHomogeneous d := by
    rw [map_homogeneousComponent]
    exact homogeneousComponent_isHomogeneous _ _
  have hvm : (fun i => φ (v i)) ≠ 0 := by
    intro hh
    apply hv
    funext i
    simpa using congrFun hh i
  intro hz
  have hh := homogeneous_surface_directionalDerivative_ne_zero _ hhom hir hd
    (fun i => φ (v i)) hvm
  apply hh
  rw [directionalDerivative_map, directionalDerivative_homogeneousComponent v f (by omega),
    hz, map_zero, map_zero]

/-- If the integer surface equation `f` has degree at least two and an absolutely irreducible
top-degree form, then its derivative over `ℚ` in every nonzero direction `v` is nonzero. -/
theorem surface_directionalDerivative_ne_zero
    (f : MvPolynomial (Fin 3) ℤ)
    (hir : HasAbsIrreducibleTopForm f) (hd : 2 ≤ f.totalDegree)
    (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    directionalDerivative v (map (Int.castRingHom ℚ) f) ≠ 0 := by
  apply top_irreducible_directionalDerivative_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))
    (map (Int.castRingHom ℚ) f) (d := f.totalDegree) _ hd v hv
  rwa [← map_homogeneousComponent, map_map]

/-- Every directional derivative of a constant polynomial is zero. -/
@[simp] lemma directionalDerivative_C {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (a : R) : directionalDerivative v (C a) = 0 := by
  simp [directionalDerivative]

/-- The derivative of the coordinate `X j` in the direction `v` is the constant `v j`. -/
@[simp] lemma directionalDerivative_X {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (j : σ) : directionalDerivative v (X j) = C (v j) := by
  classical
  simp [directionalDerivative, pderiv_X, Pi.single_apply]

end
end CCDN
