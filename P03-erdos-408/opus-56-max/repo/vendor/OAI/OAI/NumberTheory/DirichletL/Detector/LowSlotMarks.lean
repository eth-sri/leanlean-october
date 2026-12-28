module

public import OAI.NumberTheory.DirichletL.Detector.LowSlotPolynomial
public import OAI.NumberTheory.DirichletL.Detector.CanonicalSlots

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ}

section
variable (slots : Fin K→Finset O) (J : Finset (Fin K)) (b : LowSelectedTuple slots J)

lemma lowSelectedIdeal_eq_product :
    lowSelectedIdeal slots J b=∏i : SelectedSlot J,Ideal.span {(b i).val} := by
  exact map_prod CanonicalRowCompletion.principalIdealHom _ _

lemma lowSelectedIdeal_dvd_iff
    (hcop : Pairwise (fun i j =>IsCoprime (Ideal.span {(b i).val}) (Ideal.span {(b j).val})))
    (A) : lowSelectedIdeal slots J b∣A ↔ ∀i,Ideal.span {(b i).val}∣A := by
  rw [lowSelectedIdeal_eq_product]
  constructor
  · intro h i
    exact (Finset.dvd_prod_of_mem (fun i=>Ideal.span {(b i).val}) (Finset.mem_univ i)).trans h
  · exact Fintype.prod_dvd_of_coprime hcop

end

variable (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)

section
variable (J : Finset (Fin K)) (b : LowSelectedTuple (fun i=>canonicalSlotSupport (T i)) J) (i : SelectedSlot J)

def lowCanonicalSelectedPrime  :=
  ((canonicalSlotEquiv (T i.val) (hT i.val)).symm (b i)).val

lemma lowCanonicalSelectedPrime_mem :
    lowCanonicalSelectedPrime T hT J b i∈T i.val :=
  ((canonicalSlotEquiv (T i.val) (hT i.val)).symm (b i)).property

lemma lowCanonicalSelectedPrime_span :
    Ideal.span {(b i).val}=(lowCanonicalSelectedPrime T hT J b i).val := by
  have hh := canonicalSlotEquiv_span (T i.val) (hT i.val)
    ((canonicalSlotEquiv (T i.val) (hT i.val)).symm (b i))
  simpa only [Equiv.apply_symm_apply,lowCanonicalSelectedPrime] using hh

end

lemma lowCanonicalSelectedPrime_injective (hdis : Pairwise (fun i j=>Disjoint (T i) (T j)))
    (J) (b : LowSelectedTuple (fun i=>canonicalSlotSupport (T i)) J) :
    Function.Injective (lowCanonicalSelectedPrime T hT J b) := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (hdis hne) (lowCanonicalSelectedPrime_mem T hT J b i)
    (hij.symm ▸ lowCanonicalSelectedPrime_mem T hT J b j)
