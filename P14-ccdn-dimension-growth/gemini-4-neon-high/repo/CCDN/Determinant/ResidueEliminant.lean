/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
import CCDN.ForMathlib.Polynomial

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

def residueParameterLift {F : Type*} [CommRing F] : F[X] →+* F[X][X] :=
  mapRingHom (C : F →+* F[X])

def residueParameterZero {F : Type*} [CommRing F] : F[X][X] →+* F[X] :=
  mapRingHom (evalRingHom (0 : F))

@[simp] lemma residueParameterZero_lift {F : Type*} [CommRing F] (a : F[X]) :
    residueParameterZero (residueParameterLift a) = a := by
  ext i; simp [residueParameterZero, residueParameterLift]

@[simp] lemma residueParameterZero_map_lift {F : Type*} [CommRing F] (f : F[X][X]) :
    (f.map residueParameterLift).map residueParameterZero = f := by
  ext i; simp

def residueEliminationEquation {F : Type*} [CommRing F] (f g : F[X][X]) : F[X][X][X] :=
  C (C X) * (f.map residueParameterLift).derivative - g.map residueParameterLift

def residueEliminant {F : Type*} [CommRing F] (f g : F[X][X]) : F[X][X] :=
  (f.map residueParameterLift).resultant (residueEliminationEquation f g)
    f.natDegree (f.natDegree - 1)

@[simp] lemma residueEliminationEquation_zero {F : Type*} [CommRing F] (f g : F[X][X]) :
    (residueEliminationEquation f g).map residueParameterZero = -g := by
  simp only [residueEliminationEquation, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
  rw [show residueParameterZero (C X : F[X][X]) = 0 by simp [residueParameterZero],
    C_0, zero_mul, zero_sub, residueParameterZero_map_lift]

lemma residueEliminationEquation_natDegree_le {F : Type*} [CommRing F]
    (f g : F[X][X]) (hg : g.natDegree < f.natDegree) :
    (residueEliminationEquation f g).natDegree ≤ f.natDegree - 1 :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right natDegree_map_le 1)))
    (natDegree_map_le.trans (by omega)))

theorem residueEliminant_natDegree_le {F : Type*} [CommRing F]
    (f g : F[X][X]) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D)
    (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (residueEliminant f g).natDegree ≤ (f.natDegree + (f.natDegree - 1)) * D := by
  have hfl (i) : ((f.map residueParameterLift).coeff i).natDegree ≤ D := by
    simp only [coeff_map, residueParameterLift, coe_mapRingHom]; exact natDegree_map_le.trans (hf i)
  refine Polynomial.natDegree_resultant_le _ _ _ _ D hfl fun i => ?_
  simp only [residueEliminationEquation, coeff_sub, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_) ?_)
  · rw [show (f.map residueParameterLift).derivative.coeff i = (i + 1) • (f.map residueParameterLift).coeff (i + 1) by
      rw [coeff_derivative]; simp [nsmul_eq_mul, mul_comm]]
    exact (natDegree_smul_le _ _).trans (hfl _)
  · simp only [coeff_map, residueParameterLift, coe_mapRingHom]; exact natDegree_map_le.trans (hg i)

theorem residueEliminant_ne_zero {F : Type*} [Field F]
    (f g : F[X][X]) (hf : Irreducible (f.map (algebraMap F[X] (RatFunc F))))
    (hg : g ≠ 0) (hdeg : g.natDegree < f.natDegree) :
    residueEliminant f g ≠ 0 := fun h => by
  let φ := algebraMap F[X] (RatFunc F)
  have hinj : Function.Injective φ := RatFunc.algebraMap_injective F
  have hres := Polynomial.resultant_ne_zero_of_irreducible_of_natDegree_lt (f.map φ) ((-g).map φ) hf
    (fun hz => (neg_ne_zero.mpr hg) (Polynomial.map_injective φ hinj (hz.trans (Polynomial.map_zero φ).symm)))
    (by simpa only [natDegree_map_eq_of_injective hinj, natDegree_neg] using hdeg)
    (f.natDegree - 1) (by rw [natDegree_map_eq_of_injective hinj, natDegree_neg]; omega)
  have hz := congrArg φ (congrArg residueParameterZero h)
  rw [map_zero, map_zero, residueEliminant, ← resultant_map_map, residueParameterZero_map_lift,
    residueEliminationEquation_zero, ← resultant_map_map] at hz
  exact hres (by simpa only [natDegree_map_eq_of_injective hinj] using hz)

end
end CCDN
