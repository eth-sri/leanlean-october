/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Basic
import CCDN.Noether.FormalImplicitRoot

@[expose] public section
namespace CCDN
noncomputable section

def formalPlanePolynomial {K : Type*} [CommRing K] (j : Fin 2) (a : K) :
    MvPolynomial (Fin 2) K →+* Polynomial (PowerSeries K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp PowerSeries.C)
    (fun k => if k = j then Polynomial.X else Polynomial.C (PowerSeries.X + PowerSeries.C a))

@[simp] lemma formalPlanePolynomial_X {K : Type*} [CommRing K] (j k : Fin 2) (a : K) :
    formalPlanePolynomial j a (MvPolynomial.X k) =
      if k = j then Polynomial.X else Polynomial.C (PowerSeries.X + PowerSeries.C a) := by
  simp [formalPlanePolynomial]

lemma plane_coordinate_cases {K : Type*} (z : Fin 2 → K) (j : Fin 2) :
    (fun k => if k = j then z j else z j.rev) = z := funext fun k => by fin_cases j <;> fin_cases k <;> simp

theorem exists_unique_formal_plane_branch {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (z : Fin 2 → K) (j : Fin 2)
    (hz : MvPolynomial.eval z f = 0) (hj : MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) :
    ∃! g : PowerSeries K, PowerSeries.constantCoeff g = z j ∧
      MvPolynomial.eval₂ PowerSeries.C
        (fun k => if k = j then g else PowerSeries.X + PowerSeries.C (z j.rev)) f = 0 := by
  have hder_eq (p : MvPolynomial (Fin 2) K) :
      (formalPlanePolynomial j (z j.rev) p).derivative = formalPlanePolynomial j (z j.rev) (MvPolynomial.pderiv j p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [formalPlanePolynomial]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      by_cases h : k = j
      · subst k; simp [map_mul, Polynomial.derivative_mul, hp]; ring
      · simp [map_mul, Polynomial.derivative_mul, hp, h]; ring
  have heval (p : MvPolynomial (Fin 2) K) (g : PowerSeries K) : (formalPlanePolynomial j (z j.rev) p).eval g =
      MvPolynomial.eval₂ PowerSeries.C (fun k => if k = j then g else PowerSeries.X + PowerSeries.C (z j.rev)) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [formalPlanePolynomial]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp => by_cases h : k = j <;> simp [map_mul, hp, h]
  have hceval (p : MvPolynomial (Fin 2) K) :
      ((formalPlanePolynomial j (z j.rev) p).map PowerSeries.constantCoeff).eval (z j) = MvPolynomial.eval z p := by
    have h0 : ((formalPlanePolynomial j (z j.rev) p).map PowerSeries.constantCoeff).eval (z j) =
        MvPolynomial.eval (fun k => if k = j then z j else z j.rev) p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [formalPlanePolynomial]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp => by_cases h : k = j <;> simp [map_mul, hp, h]
    rwa [plane_coordinate_cases] at h0
  let F := formalPlanePolynomial j (z j.rev) f
  have hder : (F.derivative.map PowerSeries.constantCoeff).eval (z j) ≠ 0 := by
    rw [show F = formalPlanePolynomial j (z j.rev) f from rfl, hder_eq, hceval]; exact hj
  obtain ⟨g, hg, hfg⟩ := exists_formal_simple_root F (z j) (by rw [show F = _ from rfl, hceval]; exact hz) hder
  exact ⟨g, ⟨hg, by rwa [heval] at hfg⟩, fun h hh =>
    formal_simple_root_unique F (z j) hder hh.1 hg (by rw [heval]; exact hh.2) hfg⟩

end
end CCDN
