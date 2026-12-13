/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.BlockDeterminant
public import CCDN.Algebra.OriginShift
public import CCDN.Determinant.LocalDeterminant
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
import CCDN.Determinant.SingularLocalDeterminant

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem singular_plane_chart_det_divisibility_mod {p μ s : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) ℤ) (F : Fin s → MvPolynomial (Fin 2) ℤ)
    (x : Fin s → Fin 2 → ℤ) (a : Fin 2 → ℤ)
    (hf : map (Int.castRingHom (ZMod p)) (originShift a f) ∈
      idealOfVars (Fin 2) (ZMod p) ^ μ)
    (hμ : homogeneousComponent μ (map (Int.castRingHom (ZMod p)) (originShift a f)) ≠ 0)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j)
    (hfx : ∀ i, (p : ℤ) ^ multiplicityExponent s μ ∣ eval (x i) f) :
    (p : ℤ) ^ multiplicityExponent s μ ∣
      (Matrix.of fun i j => eval (x i) (F j)).det := by
  simpa only [eval_sub_originShift] using singular_plane_pow_dvd_det_mod (originShift a f) hf hμ
    (fun i j => x i j - a j) hx (fun i => by simpa only [eval_sub_originShift] using hfx i)
    (fun j => originShift a (F j))

theorem singular_plane_residue_minorGcd {p c s N : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) ℤ) (F : Fin N → MvPolynomial (Fin 2) ℤ)
    (x : Fin s → Fin 2 → ℤ) (label : Fin s → Fin c)
    (a : Fin c → Fin 2 → ℤ) (μ : Fin c → ℕ)
    (hf : ∀ i, map (Int.castRingHom (ZMod p)) (originShift (a i) f) ∈
      idealOfVars (Fin 2) (ZMod p) ^ μ i)
    (hμ : ∀ i, homogeneousComponent (μ i)
      (map (Int.castRingHom (ZMod p)) (originShift (a i) f)) ≠ 0)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a (label i) j) (hfx : ∀ i, eval (x i) f = 0) :
    (p : ℤ) ^ (∑ i : Fin c, multiplicityExponent
      (Fintype.card {k : Fin s // label k = i}) (μ i)) ∣
      Int.Matrix.minorGcd (Matrix.of fun i j => eval (x i) (F j)) :=
  residue_prime_powers_dvd_minorGcd _ label _ _ fun i cols =>
    singular_plane_chart_det_divisibility_mod f (fun j => F (cols j))
      (fun k => x (residueRows label i k)) (a i) (hf i) (hμ i)
      (fun k j => by simpa only [residueRows_label] using hx (residueRows label i k) j)
      (fun _ => by rw [hfx]; exact dvd_zero _)

end
end CCDN
