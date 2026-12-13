/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.BlockDeterminant
public import CCDN.Determinant.ProjectiveHypersurfaceReduction
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import CCDN.Determinant.HypersurfaceMultiplicityEstimate

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem aggregate_hypersurface_exponents_cutoff {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 0 < m) (s μ : ι → ℕ) (hμ : ∀ i, 0 < μ i) (K : ℕ) :
    (∑ i, s i) * K ≤ (∑ i, hypersurfaceMultiplicityExponent m (μ i) (s i)) +
      (∑ i, μ i) * (m + K).choose (m + 1) := by
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => hypersurfaceMultiplicityExponent_cutoff_pos m (s i) K hm (hμ i)

lemma projectiveHypersurfaceChart_mod_ne_zero {n p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) (k : Fin (n + 3)) :
    map (Int.castRingHom (ZMod p)) (projectiveHypersurfaceChart k f) ≠ 0 := fun h => by
  have he : rename (Equiv.swap 0 k) (map (Int.castRingHom (ZMod p)) f) = 0 :=
    affineChart_injective_on_homogeneous (hf.map _).rename_isHomogeneous (isHomogeneous_zero _ _ d)
      (by rw [← map_rename, affineChart_map, map_zero]; exact h)
  exact hf0 ((rename_injective (Equiv.swap 0 k) (Equiv.swap 0 k).injective) (he.trans (map_zero _).symm))

def ProjectiveHypersurfaceResidue {n : ℕ} (f : MvPolynomial (Fin (n + 3)) ℤ) (p : ℕ)
    [Fact p.Prime] :=
  {r : ProjectiveResidueSpace (n + 2) p | eval r.rep (map (Int.castRingHom (ZMod p)) f) = 0}

instance {n : ℕ} (f : MvPolynomial (Fin (n + 3)) ℤ) (p : ℕ) [Fact p.Prime] :
    Fintype (ProjectiveHypersurfaceResidue f p) := Fintype.ofFinite _

def projectiveHypersurfaceResidueMultiplicity {n p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) (r : ProjectiveHypersurfaceResidue f p) : ℕ :=
  Classical.choose (exists_hypersurface_reduction_multiplicity
    (projectiveHypersurfaceChart (hypersurfaceResiduePivot r.val) f)
    (hypersurfaceResidueChartLift r.val)
    (projectiveHypersurfaceChart_mod_ne_zero f hf hf0 _)
    (hypersurfaceResidueChartLift_zero f hf r.val r.property))

theorem projectiveHypersurfaceResidueMultiplicity_spec {n p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) (r : ProjectiveHypersurfaceResidue f p) :
    0 < projectiveHypersurfaceResidueMultiplicity f hf hf0 r ∧
    projectiveHypersurfaceResidueMultiplicity f hf hf0 r ≤ d ∧
    map (Int.castRingHom (ZMod p)) (originShift (hypersurfaceResidueChartLift r.val)
      (projectiveHypersurfaceChart (hypersurfaceResiduePivot r.val) f)) ∈
        idealOfVars (Fin (n + 2)) (ZMod p) ^ projectiveHypersurfaceResidueMultiplicity f hf hf0 r ∧
    homogeneousComponent (projectiveHypersurfaceResidueMultiplicity f hf hf0 r)
      (map (Int.castRingHom (ZMod p)) (originShift (hypersurfaceResidueChartLift r.val)
        (projectiveHypersurfaceChart (hypersurfaceResiduePivot r.val) f))) ≠ 0 := by
  have h := Classical.choose_spec (exists_hypersurface_reduction_multiplicity
    (projectiveHypersurfaceChart (hypersurfaceResiduePivot r.val) f)
    (hypersurfaceResidueChartLift r.val)
    (projectiveHypersurfaceChart_mod_ne_zero f hf hf0 _)
    (hypersurfaceResidueChartLift_zero f hf r.val r.property))
  exact ⟨h.1, h.2.1.trans ((affineChart_totalDegree_le _).trans hf.rename_isHomogeneous.totalDegree_le), h.2.2⟩

def projectiveHypersurfaceTotalMultiplicity {n p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) : ℕ :=
  ∑ r : ProjectiveHypersurfaceResidue f p, projectiveHypersurfaceResidueMultiplicity f hf hf0 r

theorem projectiveHypersurfaceTotalMultiplicity_bounds {n p d : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0) :
    Fintype.card (ProjectiveHypersurfaceResidue f p) ≤
      projectiveHypersurfaceTotalMultiplicity f hf hf0 ∧
    projectiveHypersurfaceTotalMultiplicity f hf hf0 ≤
      Fintype.card (ProjectiveHypersurfaceResidue f p) * d :=
  ⟨by simpa [projectiveHypersurfaceTotalMultiplicity] using Finset.sum_le_sum (s := Finset.univ) fun r _ =>
      Nat.succ_le_of_lt (projectiveHypersurfaceResidueMultiplicity_spec f hf hf0 r).1,
   by simpa [projectiveHypersurfaceTotalMultiplicity] using Finset.sum_le_sum (s := Finset.univ) fun r _ =>
      (projectiveHypersurfaceResidueMultiplicity_spec f hf hf0 r).2.1⟩

theorem projective_hypersurface_reduction_minorGcd {n s N p d M : ℕ}
    [Fact p.Prime] (hs : 0 < s)
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d)
    (hf0 : map (Int.castRingHom (ZMod p)) f ≠ 0)
    (F : Fin N → MvPolynomial (Fin (n + 3)) ℤ) (hF : ∀ j, (F j).IsHomogeneous M)
    (z : Fin s → IntPoint (n + 3)) (hprim : ∀ i, Finset.univ.gcd (z i) = 1)
    (hz : ∀ i, eval (z i) f = 0) :
    0 < projectiveHypersurfaceTotalMultiplicity f hf hf0 ∧ ∃ e : ℕ,
      (∀ K : ℕ, s * K ≤ e + projectiveHypersurfaceTotalMultiplicity f hf hf0 *
        (n + 1 + K).choose (n + 2)) ∧
      (((n + 1).factorial : ℝ) / projectiveHypersurfaceTotalMultiplicity f hf hf0) ^
        (1 / (n + 1 : ℝ)) * (n + 1 : ℝ) / (n + 2 : ℝ) *
        (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) - (n + 2 : ℝ) * s ≤ e ∧
      (p : ℤ) ^ e ∣ Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j)) := by
  classical
  let red : Fin s → ProjectiveHypersurfaceResidue f p := fun i =>
    ⟨primitiveProjectiveReduction (z i) (hprim i), primitiveProjectiveReduction_zero f hf (z i) (hprim i) (hz i)⟩
  let E := Fintype.equivFin (ProjectiveHypersurfaceResidue f p)
  let label := fun i => E (red i)
  let k := fun i => hypersurfaceResiduePivot (E.symm i).val
  let a := fun i => hypersurfaceResidueChartLift (E.symm i).val
  let μ := fun i => projectiveHypersurfaceResidueMultiplicity f hf hf0 (E.symm i)
  let sizes := fun i => Fintype.card {j : Fin s // label j = i}
  let e := ∑ i, hypersurfaceMultiplicityExponent (n + 1) (μ i) (sizes i)
  have hμ (i) := projectiveHypersurfaceResidueMultiplicity_spec f hf hf0 (E.symm i)
  have hsum : ∑ i, μ i = projectiveHypersurfaceTotalMultiplicity f hf hf0 :=
    E.symm.sum_comp (projectiveHypersurfaceResidueMultiplicity f hf hf0)
  have hsize : ∑ i, sizes i = s := sum_residue_class_sizes label
  have hpos : 0 < projectiveHypersurfaceTotalMultiplicity f hf hf0 :=
    (Fintype.card_pos_iff.mpr ⟨red ⟨0, hs⟩⟩).trans_le (projectiveHypersurfaceTotalMultiplicity_bounds f hf hf0).1
  refine ⟨hpos, e, fun K => by
      simpa only [hsum, hsize] using aggregate_hypersurface_exponents_cutoff (n + 1) (by omega) sizes μ (fun i => (hμ i).1) K,
    by simpa only [hsum, hsize, Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring] using
      local_exponent_separated_lower_bound (n + 1) (∑ i, sizes i) e (by omega) (by rwa [hsum])
        (aggregate_hypersurface_exponents_cutoff (n + 1) (by omega) sizes μ fun i => (hμ i).1),
    projective_hypersurface_residue_minorGcd f hf F hF z label k a μ
      (fun i => (hμ i).2.2.1) (fun i => (hμ i).2.2.2)
      (fun i => by simpa only [k, label, E.symm_apply_apply] using (primitiveProjectiveReduction_hypersurface_chart (z i) (hprim i) (red i).val rfl).1)
      (fun i j => by simpa only [k, a, label, E.symm_apply_apply] using (primitiveProjectiveReduction_hypersurface_chart (z i) (hprim i) (red i).val rfl).2 j)
      hz⟩

end
end CCDN
