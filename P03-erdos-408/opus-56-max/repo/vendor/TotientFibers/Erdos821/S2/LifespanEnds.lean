module

public import Erdos821.S2.PrimeLifespans
public import Mathlib.Data.Fintype.BigOperators

/-! A finite enumeration of the possible ghost endpoints of an active prime. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

section
variable {n : ℕ}

def prefixChoice (a : Fin n) (f : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some j => if j < a then -f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) else 0

def suffixChoice (z : Fin n) (f : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some j => if z < j then -f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) else 0

theorem prefixChoice_sum (a) (f) :
    ∑ b : Option (Fin n), prefixChoice a f b =
      1 - ∑ j ∈ Finset.univ.filter (fun j => j < a),
        f j * ∏ i ∈ Finset.univ.filter (fun i => j < i ∧ i < a), (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [prefixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem suffixChoice_sum (z) (f) :
    ∑ e : Option (Fin n), suffixChoice z f e =
      1 - ∑ j ∈ Finset.univ.filter (fun j => z < j),
        f j * ∏ i ∈ Finset.univ.filter (fun i => z < i ∧ i < j), (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [suffixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

end

/-- `none` means the corresponding endpoint is the first/last active visit.
A selected earlier/later ghost endpoint supplies its own negative eta factor. -/
def activeSpanTerm (p n) [NeZero p] (eta : Fin n → ℝ) (h : Fin n → ZMod p)
    (active : Finset (Fin n)) (a z) (birth stop)  :=
  let f i := eta i * if h i = h a then 1 else 0
  if ∀ i ∈ active, h i = h a then
    (p : ℝ)⁻¹ * prefixChoice a f birth *
      (∏ i ∈ Finset.univ.filter (fun i => a < i ∧ i < z ∧ i ∉ active), (1 - f i)) *
      suffixChoice z f stop
  else 0
