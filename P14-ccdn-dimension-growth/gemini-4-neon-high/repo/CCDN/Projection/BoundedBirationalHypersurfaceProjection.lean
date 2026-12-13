/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Projection.BoundedIntegerNormalization
public import CCDN.Projection.CurvePrimitivePair
public import CCDN.Projection.ImageFractionField
import CCDN.Projection.LeadingCoordinateExtension
import CCDN.Projection.LinearParameterPrimitive

/-! A bounded integer linear finite birational projection of a homogeneous prime quotient to a hypersurface. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def integerBirationalProjectionHeight (n d : ℕ) : ℕ :=
  max (integerNormalizationHeight n d) ((n * d ^ 2 + 1) ^ n)

theorem exists_bounded_birational_hypersurface_projection_of_le
    (m n : ℕ) (hmn : m + 1 ≤ n)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) [I.IsPrime] (hI : IsHomogeneousIdeal I)
    (d : ℕ) (hdimdeg : HasProjectiveDimensionDegree I m d) :
    ∃ (b : Fin (m + 2) → Fin n → ℤ) (f : MvPolynomial (Fin (m + 2)) ℚ),
      (∀ i j, |b i j| ≤ integerBirationalProjectionHeight n d) ∧
      IsNoetherNormalization I (fun i : Fin (m + 1) => integerLinearForm (b i.succ)) ∧
      IsBirationalProjection I (fun i => integerLinearForm (b i)) f ∧
      f.IsHomogeneous d ∧ f.totalDegree = d := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  let n := m + 1 + k
  let F := FractionRing (MvPolynomial (Fin n) ℚ ⧸ I)
  obtain ⟨a, ha, hinta, hinja⟩ := exists_bounded_integer_normalization m k I d hdimdeg
  obtain ⟨t, ht, hfield⟩ := exists_bounded_linear_parameter_primitive (F := F)
    I _ (fun _ => linearForm_totalDegree_le _) hinja d hdimdeg
  let b : Fin (m + 2) → Fin n → ℤ := Fin.cases (fun j => (t : ℤ) ^ j.val) a
  let l : Fin (m + 2) → MvPolynomial (Fin n) ℚ := fun i => integerLinearForm (b i)
  have hl : l = Fin.cases (momentCoordinate ℚ n t) (fun i => integerLinearForm (a i)) :=
    funext fun i => Fin.cases (by simp only [l, b, Fin.cases_zero, integerLinearForm, linearForm,
      momentCoordinate, Int.cast_pow, Int.cast_natCast]) (fun _ => rfl) i
  have hfield' : IntermediateField.adjoin ℚ (Set.range fun i => algebraMap _ F ((Ideal.Quotient.mk I) (l i))) = ⊤ := by
    rwa [hl]
  obtain ⟨f, hf, hfhom, hfdeg, _, hker⟩ := exists_homogeneous_extended_projection_equation
    (F := F) I hI l (fun _ => linearForm_isHomogeneous _) hinta hinja hfield' d hdimdeg
  refine ⟨b, f, fun i j => Fin.cases ?_ (fun s => (ha s j).trans (by exact_mod_cast le_max_left _ _)) i,
    ⟨hinta, hinja⟩, ⟨hfield', hf, hker, projectionCoordinateMap_isIntegral_of_tail I l hinta⟩, hfhom, hfdeg⟩
  change |(t : ℤ) ^ j.val| ≤ _
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg t)]
  exact_mod_cast ((Nat.pow_le_pow_left (ht.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (by omega) j.isLt.le)).trans (le_max_right (integerNormalizationHeight n d) _)

def birationalProjectionHeightConstant (n : ℕ) : ℕ :=
  n.factorial * 2 ^ n + (n + 1) ^ n

lemma birationalProjectionHeightConstant_pos (n : ℕ) : 0 < birationalProjectionHeightConstant n := by
  unfold birationalProjectionHeightConstant; positivity

theorem integerBirationalProjectionHeight_le (n d : ℕ) (hd : 1 ≤ d) :
    integerBirationalProjectionHeight n d ≤ birationalProjectionHeightConstant n * d ^ (2 * n) := by
  have hpow : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
  refine max_le ?_ ?_
  · have h1 : integerNormalizationHeight n d ≤ (n.factorial * 2 ^ n) * d ^ (2 * n) := by
      unfold integerNormalizationHeight
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : d + 1 ≤ 2 * d) n)).trans <| by
        rw [Nat.mul_pow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by omega : n ≤ 2 * n))
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have h2 : (n * d ^ 2 + 1) ^ n ≤ (n + 1) ^ n * d ^ (2 * n) :=
      (Nat.pow_le_pow_left (show n * d ^ 2 + 1 ≤ (n + 1) * d ^ 2 by nlinarith) n).trans_eq (by rw [Nat.mul_pow, ← pow_mul])
    exact h2.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end
end CCDN
