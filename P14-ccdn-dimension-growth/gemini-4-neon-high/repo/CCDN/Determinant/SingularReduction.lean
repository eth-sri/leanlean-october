/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.PlaneMultiplicity
public import CCDN.Plane.FiniteFieldConstants
import CCDN.Determinant.BlockDeterminant
import CCDN.Determinant.ResidueAggregation

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def PlaneResidue (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) :=
  {a : Fin 2 → ZMod p // eval₂ (Int.castRingHom (ZMod p)) a f = 0}

instance (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [NeZero p] : Fintype (PlaneResidue f p) := by
  classical unfold PlaneResidue; infer_instance

def PlaneResidueCountBound (C : ℝ) (d : ℕ) (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → stepanovThreshold (d : ℝ) < p →
    Irreducible (MvPolynomial.map (Int.castRingHom (ZMod p)) f) →
      (Nat.card (PlaneResidue f p) : ℝ) ≤ p + C * (d : ℝ) ^ 2 * Real.sqrt p

def planeResidueLift {f : MvPolynomial (Fin 2) ℤ} {p : ℕ} (a : PlaneResidue f p) :
    Fin 2 → ℤ := fun j => (a.val j).val

lemma cast_planeResidueLift {f : MvPolynomial (Fin 2) ℤ} {p : ℕ} [NeZero p]
    (a : PlaneResidue f p) (j : Fin 2) : (planeResidueLift a j : ZMod p) = a.val j := by
  simp [planeResidueLift]

lemma planeResidueLift_zero {f : MvPolynomial (Fin 2) ℤ} {p : ℕ} [NeZero p]
    (a : PlaneResidue f p) :
    eval₂ (Int.castRingHom (ZMod p)) (fun j => (planeResidueLift a j : ZMod p)) f = 0 := by
  simpa only [cast_planeResidueLift] using a.property

def planeResidueMultiplicity (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime]
    (hf : map (Int.castRingHom (ZMod p)) f ≠ 0) (a : PlaneResidue f p) : ℕ :=
  Classical.choose (exists_hypersurface_reduction_multiplicity f (planeResidueLift a) hf (planeResidueLift_zero a))

theorem planeResidueMultiplicity_spec (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime]
    (hf : map (Int.castRingHom (ZMod p)) f ≠ 0) (a : PlaneResidue f p) :
    0 < planeResidueMultiplicity f p hf a ∧
      planeResidueMultiplicity f p hf a ≤ f.totalDegree ∧
      map (Int.castRingHom (ZMod p)) (originShift (planeResidueLift a) f) ∈
        idealOfVars (Fin 2) (ZMod p) ^ planeResidueMultiplicity f p hf a ∧
      homogeneousComponent (planeResidueMultiplicity f p hf a)
        (map (Int.castRingHom (ZMod p)) (originShift (planeResidueLift a) f)) ≠ 0 :=
  Classical.choose_spec (exists_hypersurface_reduction_multiplicity f (planeResidueLift a) hf (planeResidueLift_zero a))

def planeTotalMultiplicity (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime]
    (hf : map (Int.castRingHom (ZMod p)) f ≠ 0) : ℕ :=
  ∑ a : PlaneResidue f p, planeResidueMultiplicity f p hf a

theorem singular_reduction_minorGcd {s N p : ℕ} [Fact p.Prime] (hs : 0 < s)
    (f : MvPolynomial (Fin 2) ℤ) (g : Fin N → MvPolynomial (Fin 2) ℤ)
    (z : Fin s → Fin 2 → ℤ)
    (hf : map (Int.castRingHom (ZMod p)) f ≠ 0)
    (hz : ∀ i, eval (z i) f = 0) :
    0 < planeTotalMultiplicity f p hf ∧ ∃ e : ℕ,
      s ^ 2 ≤ 2 * planeTotalMultiplicity f p hf * (e + s) ∧
      (s : ℝ) ^ 2 / (2 * planeTotalMultiplicity f p hf) - s ≤ e ∧
      (p : ℤ) ^ e ∣ Int.Matrix.minorGcd (Matrix.of fun i k => eval (z i) (g k)) := by
  classical
  let red : Fin s → PlaneResidue f p := fun i =>
    ⟨fun k => (z i k : ZMod p), by
      have h := congrArg (Int.castRingHom (ZMod p)) (hz i)
      simpa only [map_eval, eval_map, map_zero, Function.comp_def, Int.coe_castRingHom] using h⟩
  let E := Fintype.equivFin (PlaneResidue f p)
  let label := fun i => E (red i)
  let a := fun i => planeResidueLift (E.symm i)
  let μ := fun i => planeResidueMultiplicity f p hf (E.symm i)
  let n := fun i => Fintype.card {k : Fin s // label k = i}
  let e := ∑ i, multiplicityExponent (n i) (μ i)
  have hμ (i) := planeResidueMultiplicity_spec f p hf (E.symm i)
  have hsum : ∑ i, μ i = planeTotalMultiplicity f p hf := E.symm.sum_comp (planeResidueMultiplicity f p hf)
  have hsize : ∑ i, n i = s := sum_residue_class_sizes label
  have hpos : 0 < planeTotalMultiplicity f p hf :=
    (Fintype.card_pos_iff.mpr ⟨red ⟨0, hs⟩⟩).trans_le
      (by simpa [planeTotalMultiplicity] using Finset.sum_le_sum (s := Finset.univ) fun x _ =>
        Nat.succ_le_of_lt (planeResidueMultiplicity_spec f p hf x).1)
  have hlow : (s : ℝ) ^ 2 / (2 * planeTotalMultiplicity f p hf) - s ≤ e := by
    simpa only [hsize] using aggregate_exponent_lower Finset.univ n μ
      (fun i => multiplicityExponent (n i) (μ i)) (fun i _ => multiplicityExponent_lower_bound _ _ (hμ i).1)
      (N := (planeTotalMultiplicity f p hf : ℝ)) (by exact_mod_cast hpos) (by rw [hsum])
  refine ⟨hpos, e,
    by simpa only [hsize, hsum] using aggregate_multiplicity_exponents Finset.univ n μ (fun i _ => (hμ i).1),
    hlow,
    singular_plane_residue_minorGcd f g z label a μ (fun i => (hμ i).2.2.1) (fun i => (hμ i).2.2.2)
      (fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
        rw [Int.cast_sub, cast_planeResidueLift]; change (z i j : ZMod p) - (E.symm (E (red i))).val j = 0
        rw [E.symm_apply_apply]; exact sub_self _)) hz⟩

end
end CCDN
