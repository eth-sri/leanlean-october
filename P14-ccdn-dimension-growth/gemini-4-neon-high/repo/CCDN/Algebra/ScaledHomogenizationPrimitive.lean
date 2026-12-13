/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
import Mathlib.Data.Nat.Prime.Int

/-! A prime scaling preserves primitive integer equations when it does not
divide the constant coefficient. This is the arithmetic input for affine scaling. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- If `f` is a primitive integer polynomial and the prime `p` does not divide its constant
coefficient, then the scaled homogenization `scaledHomogenize d p f` is primitive. -/
theorem PrimitiveIntegerPolynomial.scaledHomogenize {n : ℕ} {f : MvPolynomial (Fin n) ℤ}
    (hf : PrimitiveIntegerPolynomial f) (d : ℕ) {p : ℕ} (hp : p.Prime)
    (hp0 : ¬ (p : ℤ) ∣ f.coeff 0) :
    PrimitiveIntegerPolynomial (CCDN.scaledHomogenize d (p : ℤ) f) := by
  intro c hc
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hunit
  obtain ⟨l, hl, hlc⟩ := Nat.exists_prime_and_dvd hunit
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hld (m) : (l : ℤ) ∣ (CCDN.scaledHomogenize d (p : ℤ) f).coeff m :=
    (Int.natCast_dvd.mpr hlc).trans (hc m)
  have hn : ¬ (l : ℤ) ∣ (p : ℤ) := fun h => by
    have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).mp (by exact_mod_cast h)
    subst hlp
    simpa [scaledHomogenize_coefficient] using hp0 <| by
      simpa [scaledHomogenize_coefficient] using hld (homogenizedExponent d 0)
  refine hlZ.not_isUnit (hf l fun m => ?_)
  have h := hld (homogenizedExponent d m)
  rw [scaledHomogenize_coefficient] at h
  exact (hlZ.dvd_or_dvd h).resolve_left fun h' => hn (hlZ.dvd_of_dvd_pow h')

end
end CCDN
