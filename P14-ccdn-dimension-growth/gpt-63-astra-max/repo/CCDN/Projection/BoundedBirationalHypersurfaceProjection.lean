/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module
public import CCDN.Projection.CurvePrimitivePair

public import CCDN.Projection.BirationalDegree
import CCDN.Hilbert.PrimeIdealDimensionDrop
import CCDN.Hilbert.PrincipalHilbertPolynomial
import CCDN.Hilbert.FullDimension
import CCDN.Projection.LinearParameterPrimitive

/-! Adjoin one primitive element to the bounded linear parameters. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def integerBirationalProjectionHeight (n d : ℕ) := (((n+1)*(d+1))^2)^n

theorem integerLinearForm_moment_cons {m n : ℕ} (t : ℕ) (a : Fin (m + 1) → Fin n → ℤ) :
    (fun i => integerLinearForm
      ((Fin.cases (fun j => (t : ℤ) ^ j.val) a : Fin (m + 2) → Fin n → ℤ) i)) =
      Fin.cases (momentCoordinate ℚ n t) (fun i => integerLinearForm (a i)) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simp [integerLinearForm, linearForm, momentCoordinate]

/-- A bounded integral linear substitution into a hypersurface equation,
preserving the degree and with a uniform bound on the module generators. -/
theorem bounded_projection {m n d : ℕ} (I : Ideal (CoordinatePolynomial n)) [I.IsPrime]
    (hd : HasProjectiveDimensionDegree I m d) :
    ∃ (b : Matrix (Fin (m+2)) (Fin n) ℤ) (f : CoordinatePolynomial (m+2)),
      (∀ i j, |b i j| ≤ integerBirationalProjectionHeight n d) ∧
      Irreducible f ∧ f.totalDegree = d ∧
      RingHom.ker (projectionCoordinateMap I (intForms b)) = Ideal.span {f} ∧
      Reduces I (intForms b) (n*d) := by
  obtain ⟨_,_,hn,_⟩ := filteredHilbertPolynomial_positive_multiplicity I
    (Ideal.IsPrime.ne_top ‹I.IsPrime›)
  rw [hd.natDegree_eq, Fintype.card_fin] at hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  let n := m+1+k
  let A := CoordinatePolynomial n ⧸ I
  let F := FractionRing A
  obtain ⟨a,ha,h⟩ := bounded_reduction (m+1) k hd (by omega)
  have hi : Function.Injective (projectionCoordinateMap I (intForms a)) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    exact ideal_eq_bot_of_full_hilbert_dimension _ (RingHom.ker_ne_top _)
      (by rw [h.dim (fun _ => linearForm_totalDegree_le _), hd.natDegree_eq, Fintype.card_fin])
  obtain ⟨t,ht,hfield⟩ := exists_bounded_linear_parameter_primitive (F := F)
    I _ (fun _ => linearForm_totalDegree_le _) hi d hd
  let b : Matrix (Fin (m+2)) (Fin n) ℤ := Fin.cases (fun j => (t : ℤ) ^ j.val) a
  have hl : ∀ i, (intForms b i).totalDegree ≤ 1 := fun _ => linearForm_totalDegree_le _
  have hb : Reduces I (intForms b) (n*d) := by
    intro u
    apply (h u).trans
    apply mul_le_mul'
    · refine pow_le_pow_left' (a := generators (projectionCoordinateMap I (intForms a))) (b := generators (projectionCoordinateMap I (intForms b))) ?_ u
      refine generators_mono (generators_one _) (fun i => ?_)
      simpa only [intForms,projectionCoordinateMap,AlgHom.comp_apply,aeval_X,show b i.succ = a i from rfl] using
        generator_mem (projectionCoordinateMap I (intForms b)) i.succ
    · rw [filtered_pow, filtered_pow]
      exact pow_le_pow_right' (generators_one _) (Nat.mul_le_mul_right d (by unfold n; omega))
  let J := RingHom.ker (projectionCoordinateMap I (intForms b))
  have : J.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f,hf,hpos,hJ⟩ := exists_prime_generator_of_hilbert_dimension J
    ((hb.dim hl).trans hd.natDegree_eq)
  refine ⟨b,f,?_,hf.irreducible,?_,hJ,hb⟩
  · intro i j
    have lt : t ≤ ((n+1)*(d+1))^2 := ht.trans (by unfold n; ring_nf; omega)
    refine Fin.cases ?_ (fun s => ?_) i
    · change |(t : ℤ) ^ j.val| ≤ _
      rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.pow_le_pow_left lt j.val).trans (Nat.pow_le_pow_right (by positivity) j.isLt.le)
    · apply (ha s j).trans
      exact_mod_cast (Nat.pow_le_pow_left (show d+1 ≤ ((n+1)*(d+1))^2 by ring_nf; omega) k).trans
        (Nat.pow_le_pow_right (by positivity) (show k ≤ n by unfold n; omega))
  · have he := Reduces.leadingCoeff (IsScalarTower.toAlgHom ℚ A F)
      (IsFractionRing.injective A F) hb hl (by
        have eq : intForms b = Fin.cases (momentCoordinate ℚ n t) (intForms a) :=
          integerLinearForm_moment_cons t a
        rwa [eq])
    change (filteredHilbertPolynomial J).leadingCoeff = _ at he
    rw [hJ, principal_filteredHilbertPolynomial_leadingCoeff f hf.ne_zero hpos,
      hd.leadingCoeff_eq, div_left_inj' (by positivity)] at he
    exact_mod_cast he

end
end CCDN
