/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Analysis.PrimeCutoff
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimes
public import CCDN.Plane.IntegerPlaneLogHeight
import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma hypersurfaceBadReduction_renameEquiv {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ ℤ) (p : ℕ) :
    HypersurfaceBadReduction (rename e f) p ↔ HypersurfaceBadReduction f p :=
  exists_congr fun hp => by
    let : Fact p.Prime := ⟨hp⟩
    dsimp only; rw [map_rename,
      show (rename e (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f)).totalDegree = _ from totalDegree_renameEquiv e _,
      show (rename e f).totalDegree = f.totalDegree from totalDegree_renameEquiv e f]
    exact or_congr Iff.rfl (not_congr (MulEquiv.irreducible_iff (f := renameEquiv _ e)))

lemma polynomial_coefficient_bound_renameEquiv {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ ℤ) (H : ℝ) (hf : CoefficientHeightLE f H) :
    CoefficientHeightLE (rename e f) H := fun m => by
  have hc := coeff_rename_mapDomain e.symm e.symm.injective (rename e f) m
  rw [show rename e.symm (rename e f) = f by simp [rename_rename]] at hc
  exact hc ▸ hf _

theorem exists_fin_hypersurface_bad_prime_charge
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : Irreducible (map (Int.castRingHom L) f))
    (hpos : 0 < f.totalDegree) (H : ℝ) (hH : 1 ≤ H)
    (hcoeff : CoefficientHeightLE f H) :
    ∃ bad : Finset ℕ,
      (∀ p, p ∈ bad ↔ stepanovThreshold f.totalDegree < p ∧ HypersurfaceBadReduction f p) ∧
      (∑ p ∈ bad, Real.log p / p) ≤
        Real.log (hypersurfaceHeightConstant (n + 1) *
          (1 + Real.log H / (f.totalDegree : ℝ) ^ 2)) + 2 * mertensError + 1 := by
  classical
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv' 0
  let g := rename e f
  have hg : Irreducible (map (Int.castRingHom L) g) := by
    rw [show g = rename e f from rfl, map_rename]
    exact (MulEquiv.irreducible_iff (f := renameEquiv L e)).mpr hf
  have hd : g.totalDegree = f.totalDegree := totalDegree_renameEquiv e f
  let bad := (finite_hypersurface_bad_primes g hg (hd ▸ hpos)).toFinset
  have hmem (p : ℕ) : p ∈ bad ↔ stepanovThreshold f.totalDegree < p ∧ HypersurfaceBadReduction f p := by
    simp only [bad, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hd, g, hypersurfaceBadReduction_renameEquiv]
  refine ⟨bad, hmem, ?_⟩
  simpa only [hd, Fintype.card_option, Fintype.card_fin] using
    hypersurface_bad_prime_charge g hg (hd ▸ hpos) H hH (polynomial_coefficient_bound_renameEquiv e f H hcoeff) bad
      (fun p hp => (hypersurfaceBadReduction_renameEquiv e f p).mpr ((hmem p).mp hp).2)
      (fun p hp => hd ▸ ((hmem p).mp hp).1)

theorem finite_fin_hypersurface_bad_primes
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : Irreducible (map (Int.castRingHom L) f)) (hpos : 0 < f.totalDegree) :
    {p : ℕ | stepanovThreshold f.totalDegree < p ∧ HypersurfaceBadReduction f p}.Finite := by
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv' 0
  have hg : Irreducible (map (Int.castRingHom L) (rename e f)) := by
    rw [map_rename]; exact (MulEquiv.irreducible_iff (f := renameEquiv L e)).mpr hf
  have hd : (rename e f).totalDegree = f.totalDegree := totalDegree_renameEquiv e f
  simpa only [hd, hypersurfaceBadReduction_renameEquiv] using finite_hypersurface_bad_primes (rename e f) hg (hd ▸ hpos)

lemma homogeneous_hypersurfaceBadReduction_iff {σ : Type*} {d : ℕ}
    (f : MvPolynomial σ ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (p : ℕ) [Fact p.Prime] :
    HypersurfaceBadReduction f p ↔
      ¬Irreducible (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f) :=
  ⟨fun ⟨_, hbad⟩ hi => hbad.elim (fun h => h ((hf.map _).totalDegree hi.ne_zero |>.trans (hf.totalDegree hf0).symm)) (· hi),
   fun h => ⟨Fact.out, Or.inr h⟩⟩

lemma hypersurface_good_reduction {σ : Type*} (f : MvPolynomial σ ℤ)
    (p : ℕ) [Fact p.Prime] (hgood : ¬HypersurfaceBadReduction f p) :
    HasGoodReduction f p := by
  have hg : Irreducible (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f) := by
    by_contra hn; exact hgood ⟨Fact.out, Or.inr hn⟩
  have hi : Irreducible (map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (map (Int.castRingHom (ZMod p)) f)) := by
    simpa only [map_map, show (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (Int.castRingHom (ZMod p)) =
      Int.castRingHom (AlgebraicClosure (ZMod p)) by ext; simp] using hg
  exact ⟨fun hz => hi.ne_zero (by rw [hz, map_zero]), hi⟩

theorem exists_hypersurface_bad_prime_finset
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (Int.castRingHom L) f)) :
    ∃ bad : Finset ℕ, ∀ p, p ∈ bad ↔ stepanovThreshold d < p ∧ HypersurfaceBadReduction f p := by
  have hdeg : f.totalDegree = d := hf.totalDegree (ne_zero_of_irreducible_map hir)
  exact ⟨(finite_fin_hypersurface_bad_primes f hir (hdeg ▸ hd)).toFinset, fun p => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hdeg]⟩

lemma hasGoodReduction_of_not_mem {σ : Type*} {f : MvPolynomial σ ℤ} {d : ℕ}
    {bad : Finset ℕ} (hbad : ∀ p, p ∈ bad ↔ stepanovThreshold d < p ∧ HypersurfaceBadReduction f p)
    (p : ℕ) [Fact p.Prime] (hp : p ∉ bad) (hcut : stepanovThreshold (d : ℝ) < p) :
    HasGoodReduction f p :=
  hypersurface_good_reduction f p fun hb => hp ((hbad p).mpr ⟨by exact_mod_cast hcut, hb⟩)

end
end CCDN
