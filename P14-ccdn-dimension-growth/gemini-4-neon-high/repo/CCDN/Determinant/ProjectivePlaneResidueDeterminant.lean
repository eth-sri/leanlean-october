/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.ProjectiveHypersurfaceResidueDeterminant
import CCDN.Determinant.ResidueAggregation

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

abbrev ProjectivePlaneResidue (f : MvPolynomial (Fin 3) ℤ) (p : ℕ) [Fact p.Prime] :=
  ProjectiveHypersurfaceResidue (n := 0) f p

abbrev projectivePlaneResidueMultiplicity {p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) (r : ProjectivePlaneResidue f p) : ℕ :=
  projectiveHypersurfaceResidueMultiplicity f hf hf0 r

theorem projectivePlaneResidueMultiplicity_spec {p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) (r : ProjectivePlaneResidue f p) :
    0 < projectivePlaneResidueMultiplicity f hf hf0 r ∧
    projectivePlaneResidueMultiplicity f hf hf0 r ≤ d ∧
    map (Int.castRingHom (ZMod p)) (originShift (projectiveResidueChartLift r.val)
      (projectivePlaneChart (projectiveResiduePivot r.val) f)) ∈
        idealOfVars (Fin 2) (ZMod p) ^ projectivePlaneResidueMultiplicity f hf hf0 r ∧
    homogeneousComponent (projectivePlaneResidueMultiplicity f hf hf0 r)
      (map (Int.castRingHom (ZMod p)) (originShift (projectiveResidueChartLift r.val)
        (projectivePlaneChart (projectiveResiduePivot r.val) f))) ≠ 0 :=
  projectiveHypersurfaceResidueMultiplicity_spec f hf hf0 r

abbrev projectivePlaneTotalMultiplicity {p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) : ℕ :=
  projectiveHypersurfaceTotalMultiplicity f hf hf0

theorem projective_reduction_minorGcd {s N p d M : ℕ} [Fact p.Prime] (hs : 0 < s)
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0)
    (F : Fin N → MvPolynomial (Fin 3) ℤ) (hF : ∀ j, (F j).IsHomogeneous M)
    (z : Fin s → IntPoint 3) (hprim : ∀ i, Finset.univ.gcd (z i) = 1)
    (hz : ∀ i, eval (z i) f = 0) :
    0 < projectivePlaneTotalMultiplicity f hf hf0 ∧ ∃ e : ℕ,
      s ^ 2 ≤ 2 * projectivePlaneTotalMultiplicity f hf hf0 * (e + s) ∧
      (s : ℝ) ^ 2 / (2 * projectivePlaneTotalMultiplicity f hf hf0) - s ≤ e ∧
      (p : ℤ) ^ e ∣ Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j)) := by
  classical
  let red : Fin s → ProjectivePlaneResidue f p := fun i =>
    ⟨primitiveProjectiveReduction (z i) (hprim i), primitiveProjectiveReduction_zero f hf (z i) (hprim i) (hz i)⟩
  let E := Fintype.equivFin (ProjectivePlaneResidue f p)
  let label := fun i => E (red i)
  let k := fun i => projectiveResiduePivot (E.symm i).val
  let a := fun i => projectiveResidueChartLift (E.symm i).val
  let μ := fun i => projectivePlaneResidueMultiplicity f hf hf0 (E.symm i)
  let n := fun i => Fintype.card {j : Fin s // label j = i}
  let e := ∑ i, multiplicityExponent (n i) (μ i)
  have hμ (i) := projectivePlaneResidueMultiplicity_spec f hf hf0 (E.symm i)
  have hsum : ∑ i, μ i = projectivePlaneTotalMultiplicity f hf hf0 := E.symm.sum_comp (projectivePlaneResidueMultiplicity f hf hf0)
  have hsize : ∑ i, n i = s := sum_residue_class_sizes label
  have hpos : 0 < projectivePlaneTotalMultiplicity f hf hf0 :=
    (Fintype.card_pos_iff.mpr ⟨red ⟨0, hs⟩⟩).trans_le (projectiveHypersurfaceTotalMultiplicity_bounds f hf hf0).1
  have hlow : (s : ℝ) ^ 2 / (2 * projectivePlaneTotalMultiplicity f hf hf0) - s ≤ e := by
    simpa only [hsize] using aggregate_exponent_lower Finset.univ n μ
      (fun i => multiplicityExponent (n i) (μ i)) (fun i _ => multiplicityExponent_lower_bound _ _ (hμ i).1)
      (N := (projectivePlaneTotalMultiplicity f hf hf0 : ℝ)) (by exact_mod_cast hpos) (by rw [hsum])
  refine ⟨hpos, e,
    by simpa only [hsum, hsize] using aggregate_multiplicity_exponents Finset.univ n μ (fun i _ => (hμ i).1),
    hlow,
    projective_plane_residue_minorGcd f hf F hF z label k a μ (fun i => (hμ i).2.2.1) (fun i => (hμ i).2.2.2)
      (fun i => by simpa only [k, label, E.symm_apply_apply] using (primitiveProjectiveReduction_chart (z i) (hprim i) (red i).val rfl).1)
      (fun i j => by simpa only [k, a, label, E.symm_apply_apply] using (primitiveProjectiveReduction_chart (z i) (hprim i) (red i).val rfl).2 j)
      hz⟩

end
end CCDN
