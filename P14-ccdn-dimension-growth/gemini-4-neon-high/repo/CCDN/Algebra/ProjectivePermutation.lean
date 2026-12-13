/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveBox
public import CCDN.Hilbert.AffineCurveDegree

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def projectivePermutedIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : Equiv.Perm (Fin (n + 1))) :
    Ideal (MvPolynomial (Fin (n + 1)) K) :=
  RingHom.ker ((Ideal.Quotient.mkₐ K I).comp (renameEquiv K e).toAlgHom)

lemma mem_projectivePermutedIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : Equiv.Perm (Fin (n + 1)))
    (f : MvPolynomial (Fin (n + 1)) K) : f ∈ projectivePermutedIdeal I e ↔ rename e f ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

instance projectivePermutedIdeal_isPrime {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) [I.IsPrime] (e : Equiv.Perm (Fin (n + 1))) :
    (projectivePermutedIdeal I e).IsPrime := RingHom.ker_isPrime _

theorem projectiveCurveDegree_permuted {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : Equiv.Perm (Fin (n + 1)))
    (hdegree : HasProjectiveCurveDegree I d) :
    HasProjectiveCurveDegree (projectivePermutedIdeal I e) d := by
  obtain ⟨N, c, hN⟩ := hdegree
  refine ⟨N, c, fun M hM => ?_⟩
  let ψ := (Ideal.Quotient.mkₐ K I).comp (renameEquiv K e).toAlgHom
  let φ := Ideal.kerLiftAlg ψ
  let V := homogeneousCoordinateSpace (RingHom.ker ψ) M
  have he : V.map φ.toLinearMap = homogeneousCoordinateSpace I M := by
    ext x; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨rename e f, hf.rename_isHomogeneous, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨(Ideal.Quotient.mk (RingHom.ker ψ)) (rename e.symm f), ⟨rename e.symm f, hf.rename_isHomogeneous, rfl⟩,
        congrArg (Ideal.Quotient.mk I) ((renameEquiv K e).apply_symm_apply f)⟩
  have h := (Submodule.equivMapOfInjective φ.toLinearMap (Ideal.kerLiftAlg_injective ψ) V).finrank_eq
  rw [he] at h; change (Module.finrank K V : ℤ) = _; rw [h]; exact hN M hM

theorem projectiveCount_le_permuted {n : ℕ}
    (I : Ideal (CoordinatePolynomial (n + 1))) (e : Equiv.Perm (Fin (n + 1))) (B : ℝ) :
    projectiveCount (projectiveIdealZeroLocus I) B ≤
      projectiveCount (projectiveIdealZeroLocus (projectivePermutedIdeal I e)) B := by
  let L : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) :=
    { toFun := (· ∘ e), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := fun _ _ h => funext fun j => by simpa [L] using congrFun h (e.symm j)
  let P := Projectivization.map L hL
  refine Finset.card_le_card_of_injOn P (fun x hx => ?_) (Projectivization.map_injective L hL).injOn
  obtain ⟨hxB, hxI⟩ := mem_projectivePoints.mp hx
  refine mem_projectivePoints.mpr ⟨?_, fun v hv hvx f hf => ?_⟩
  · have hht : (P x).mulHeight = x.mulHeight := by
      conv_lhs => rw [← x.mk_rep]
      dsimp only [P]
      rw [Projectivization.map_mk, Projectivization.mulHeight_mk]
      change Height.mulHeight (x.rep ∘ e) = x.mulHeight
      rw [Height.mulHeight_comp_equiv, projective_rep_height]
    rwa [hht]
  · have hxperm : L x.rep ≠ 0 := fun h => x.rep_nonzero (hL (by simpa only [map_zero] using h))
    have he : Projectivization.mk ℚ v hv = Projectivization.mk ℚ (L x.rep) hxperm := by
      change Projectivization.mk ℚ v hv = P (Projectivization.mk ℚ x.rep x.rep_nonzero); rw [x.mk_rep]; exact hvx
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp he
    have hw : (c : ℚ) • x.rep ≠ 0 := smul_ne_zero c.ne_zero x.rep_nonzero
    have h := hxI ((c : ℚ) • x.rep) hw (((Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨c, rfl⟩).trans x.mk_rep)
      (rename e f) ((mem_projectivePermutedIdeal I e f).mp hf)
    rw [eval_rename] at h; rwa [show ((c : ℚ) • x.rep) ∘ e = v from hc] at h

end
end CCDN
