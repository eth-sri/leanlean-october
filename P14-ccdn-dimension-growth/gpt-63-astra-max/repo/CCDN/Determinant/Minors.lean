/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ForMathlib.Matrix
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

/-! Only the divisibility consequence of Cauchy–Binet is needed. By expanding the
rows multilinearly we can work with all indexings of minors, with no signs or sorting. -/

@[expose] public section
open Matrix Finset

namespace CCDN

theorem dvd_det_mul {R ι : Type*} [CommRing R] [Fintype ι] {s : ℕ}
    (U : Matrix (Fin s) ι R) (V : Matrix ι (Fin s) R) (d : R)
    (h : ∀ t : Fin s ↪ ι, d ∣ (V.submatrix t id).det) : d ∣ (U * V).det := by
  let δ := (detRowAlternating (n := Fin s) (R := R)).toMultilinearMap
  have he : U * V = Matrix.of fun i => ∑ j, U i j • V j := by
    ext; simp [Matrix.mul_apply]
  rw [he]
  change d ∣ δ (fun i => ∑ j, U i j • V j)
  rw [MultilinearMap.map_sum (α := fun _ => ι)]
  apply dvd_sum
  intro t _
  rw [δ.map_smul_univ]
  apply dvd_mul_of_dvd_right
  change d ∣ (V.submatrix t id).det
  by_cases ht : Function.Injective t
  · exact h ⟨t, ht⟩
  obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp ht
  rw [det_zero_of_row_eq hn (congrArg V hij)]
  exact dvd_zero _

end CCDN

namespace Int.Matrix

variable {s N : ℕ}

/-- GCD of the maximal minors. Repeated columns contribute only zeros. -/
noncomputable def minorGcd (A : Matrix (Fin s) (Fin N) ℤ) :=
  univ.gcd fun c : Fin s → Fin N => (A.submatrix id c).det

theorem minorGcd_dvd (A : Matrix (Fin s) (Fin N) ℤ) (c : Fin s → Fin N) :
    minorGcd A ∣ (A.submatrix id c).det :=
  gcd_dvd (mem_univ c)

theorem exists_minor {A : Matrix (Fin s) (Fin N) ℤ}
    (h : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row) :
    ∃ c, (A.submatrix id c).det ≠ 0 := by
  obtain ⟨c, _, hc⟩ := exists_det_submatrix_ne_zero_of_linearIndependent_row _ h
  refine ⟨c, fun he => hc ?_⟩
  change ((Int.castRingHom ℚ).mapMatrix (A.submatrix id c)).det = _
  rw [← RingHom.map_det, he, map_zero]

theorem one_le_minorGcd {A : Matrix (Fin s) (Fin N) ℤ}
    (h : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row) : 1 ≤ minorGcd A := by
  obtain ⟨c, hc⟩ := exists_minor h
  have := Int.one_le_abs (ne_zero_of_dvd_ne_zero hc (minorGcd_dvd A c))
  rwa [Int.abs_eq_normalize, minorGcd, Finset.normalize_gcd] at this

end Int.Matrix
