/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.Algebraic.Defs
import CCDN.Algebra.SectionImageRank
import CCDN.Hilbert.FunctionFieldRank
import CCDN.Hilbert.PlaneHilbert
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.SimpleModule.Basic

/-! A linear plane projection of a curve with a transcendental coordinate has principal prime kernel. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_plane_projection_equation {K τ : Type*} [Field K] [Fintype τ]
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    (a : Fin 2 → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (d : ℕ) (hdegree : HasFilteredCurveDegree I d)
    (j : Fin 2) (hj : Transcendental K ((Ideal.Quotient.mk I) (a j))) :
    ∃ f : MvPolynomial (Fin 2) K, Irreducible f ∧
      RingHom.ker (projectionCoordinateMap I a) = Ideal.span {f} := by
  let ψ := projectionCoordinateMap I a
  have hker : RingHom.ker ψ ≠ ⊥ := fun he => by
    have hinj := (RingHom.injective_iff_ker_eq_bot ψ.toRingHom).mpr he
    have hlow (M : ℕ) : (M + 2).choose 2 ≤ Module.finrank K (filteredCoordinateSpace I M) := by
      let V := restrictTotalDegree (Fin 2) K M
      let T : V →ₗ[K] filteredCoordinateSpace I M :=
        (ψ.toLinearMap.comp V.subtype).codRestrict _ fun v =>
          projectionCoordinateMap_filtered I a ha v.1 ((mem_restrictTotalDegree _ _ _).mp v.2)
      have hh := LinearMap.finrank_le_finrank_of_injective (f := T) fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
      rwa [finrank_restrictTotalDegree_two] at hh
    obtain ⟨N₀, c, hN₀⟩ := hdegree
    let M := 4 * (d + c.natAbs + N₀ + 1)
    have hlo : (((M + 2).choose 2 : ℕ) : ℤ) ≤ (d : ℤ) * M + c := by rw [← hN₀ M (by dsimp [M]; omega)]; exact_mod_cast hlow M
    have hchoose : (2 : ℤ) * ((M + 2).choose 2 : ℕ) = ((M : ℤ) + 2) * (M + 1) := by exact_mod_cast two_mul_choose_add_two M
    have hm4d : (4 : ℤ) * d ≤ M := by simp only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; omega
    have hm4c : (4 : ℤ) * c.natAbs + 4 ≤ M := by simp only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; omega
    have hprod := mul_le_mul_of_nonneg_right hm4d (Nat.cast_nonneg M : (0 : ℤ) ≤ M)
    have hc : c ≤ (c.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  obtain ⟨f, hfmem, hf⟩ := (RingHom.ker_isPrime ψ.toRingHom).exists_mem_prime_of_ne_bot hker
  have hψf : ψ f = 0 := hfmem
  refine ⟨f, hf.irreducible, Ideal.ext fun g => (Iff.intro (fun hg => ?_) (fun ⟨u, hu⟩ => by
    change ψ g = 0; rw [hu, map_mul, hψf, zero_mul])).trans Ideal.mem_span_singleton.symm⟩
  by_contra hnd
  let p : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  have : p.IsPrime := Ideal.isPrime_span_singleton_of_prime hf
  let φ : (MvPolynomial (Fin 2) K ⧸ p) →ₐ[K] (MvPolynomial τ K ⧸ I) :=
    Ideal.Quotient.liftₐ p ψ fun l hl => by obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hl; rw [map_mul, hψf, zero_mul]
  have hφ (l : MvPolynomial (Fin 2) K) : φ ((Ideal.Quotient.mk p) l) = ψ l := rfl
  let N := f.totalDegree * g.totalDegree + 1
  have hψj : ψ (X j) = (Ideal.Quotient.mk I) (a j) := by simp [ψ, projectionCoordinateMap]
  have hh := section_image_rank_le p f.totalDegree
    ⟨f.totalDegree, (f.totalDegree : ℤ) - f.totalDegree.choose 2, fun M hM => principal_plane_hilbert_function f hf.ne_zero hM⟩
    φ (fun i : Fin N => X j ^ i.val)
    (by simpa only [hφ, map_pow, hψj] using transcendental_powers_independent ((Ideal.Quotient.mk I) (a j)) hj N)
    g (by simpa only [p, Ideal.mem_span_singleton] using hnd) g.totalDegree le_rfl hg
  simp only [Fintype.card_fin, N] at hh; omega

end
end CCDN
