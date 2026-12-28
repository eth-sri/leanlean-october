module

public import OAI.NumberTheory.DirichletL.CubicSieve.CompactDescent

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss CanonicalQuadraticSieve

open scoped Classical SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {n : Type*}

lemma finite_sum_restrict {A } [Fintype n] [AddCommMonoid A]
    (p : n → Prop) (f : n → A) (hf : ∀ j, ¬p j → f j = 0) :
    ∑ j, f j = ∑ j : {j // p j}, f j.val := by
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hz : ∑ j : {j // ¬p j}, f j.val = 0 :=
    Finset.sum_eq_zero (fun j hj => hf j.val j.property)
  grind

lemma cubicSmoothedCoprime_restrict [Fintype n]
    (cols) (a) (p : n → Prop)
    (ha : ∀ j, ¬p j → a j = 0) (W) (M) :
    cubicSmoothedCoprime cols a W M =
      cubicSmoothedCoprime (fun j : {j // p j} => cols j.val) (fun j => a j.val) W M := by
  unfold cubicSmoothedCoprime
  rw [finite_sum_restrict p _ (by
    intro j hj
    simp [ha j hj])]
  grind [finite_sum_restrict]

section
variable (D : Ideal O) (cols : n → Ideal O)

def quotientColumn
    (j : {j // D ∣ cols j}) : Ideal O := idealQuotient D (cols j.val)

def quotientCoefficient
    (a : n → ℂ) (d) (j : {j // D ∣ cols j})  :=
  cubicRow (quotientColumn D cols j) d * a j.val

end

variable [Fintype n] (D : Ideal O) (cols : n → Ideal O) (a : n → ℂ) (d : O)

lemma compact_descendant_restrict
    (W) (M) :
    cubicSmoothedCoprime (fun j => totalQuotient D (cols j))
      (descendedCoefficient D cols a d) W M =
    cubicSmoothedCoprime (quotientColumn D cols) (quotientCoefficient D cols a d) W M := by
  rw [cubicSmoothedCoprime_restrict _ _ (fun j => D ∣ cols j) (by
    intro j hj
    simp only [descendedCoefficient, ite_eq_right hj, mul_zero])]
  have hc : (fun j : {j // D ∣ cols j} => totalQuotient D (cols j.val)) = quotientColumn D cols := by
    funext j
    simp only [totalQuotient, ite_eq_left j.property, quotientColumn]
  have ha : (fun j : {j // D ∣ cols j} => descendedCoefficient D cols a d j.val) =
      quotientCoefficient D cols a d := by
    funext j
    simp only [descendedCoefficient, totalQuotient, ite_eq_left j.property, quotientCoefficient, quotientColumn]
  grind

lemma quotientCoefficient_energy :
    ∑ j : {j // D ∣ cols j}, ‖quotientCoefficient D cols a d j‖^2 =
      ∑ j, ‖descendedCoefficient D cols a d j‖^2 := by
  rw [finite_sum_restrict (fun j => D ∣ cols j) _ (by
    intro j hj
    simp only [descendedCoefficient, ite_eq_right hj, mul_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)])]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [quotientCoefficient, quotientColumn, descendedCoefficient, totalQuotient, ite_eq_left j.property]
