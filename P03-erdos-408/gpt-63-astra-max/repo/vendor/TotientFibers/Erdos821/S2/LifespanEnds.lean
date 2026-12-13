module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Fintype.BigOperators

/-! Polynomial identities underlying the one-prime lifespan expansion. -/

@[expose] public noncomputable section

namespace Erdos821.S2

lemma prefix_ghost_ordered {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (1 - f i)) =
      1 - ∑ j ∈ s, f j * ∏ i ∈ s.filter (j < ·), (1 - f i) := by
  classical
  exact Finset.prod_one_sub_ordered (ι := OrderDual ι) s f

end Erdos821.S2

namespace Erdos821.S2Core

/-! The active-prime part of the exact lifespan expansion. -/

section
attribute [local instance] Classical.propDecidable

section
variable (p n : ℕ) [NeZero p] (eta : Fin n → ℝ) (h : Fin n → ZMod p) (active : Finset <| Fin n)

/-- Independent-residue expectation for one prime and prescribed active visits. -/
def onePrimeExpectation : ℝ :=
  (p : ℝ)⁻¹ * ∑ r : ZMod p, ∏ i : Fin n,
    if i ∈ active then (if r + h i = 0 then 1 else 0)
    else 1 - eta i * if r + h i = 0 then 1 else 0

/-- Any active visit pins the residue. Compatibility of all other active
 offsets is retained explicitly. No later hit pays a reciprocal prime. -/
theorem onePrimeExpectation_active (a : Fin n) (ha : a ∈ active) :
    onePrimeExpectation p n eta h active = (p : ℝ)⁻¹ *
      (if ∀ i ∈ active, h i = h a then
        ∏ i ∈ Finset.univ.filter (· ∉ active),
          (1 - eta i * if h i = h a then 1 else 0)
      else 0) := by
  have hh (i : Fin n) : -h a + h i = 0 ↔ h i = h a := by
    constructor
    · grind
    · rintro he
      simp [he]
  unfold onePrimeExpectation
  congr 1
  rw [Finset.sum_eq_single <| -h a]
  · simp only [hh]
    by_cases hc : ∀ i ∈ active, h i = h a
    · rw [ite_eq_left hc]
      exact Eq.trans (by
          simp_all)
        (Finset.prod_filter _ _).symm
    · rw [ite_eq_right hc]
      obtain ⟨i, hi, he⟩ : ∃ i ∈ active, h i ≠ h a := by
        push Not at hc
        exact hc
      apply Finset.prod_eq_zero <| Finset.mem_univ i
      simp only [ite_eq_left hi, ite_eq_right he]
  · intro r _ hr
    apply Finset.prod_eq_zero <| Finset.mem_univ a
    grind
  simp

end

/-- Split the unmarked product into a prefix, gaps within the active span,
and a suffix. This is the interval decomposition used by the memory identity. -/
theorem unmarked_product_split {R : Type*} [CommMonoid R] (n : ℕ)
    (f : Fin n → R) (active : Finset <| Fin n) (a z : Fin n)
    (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (· ∉ active), f i) =
      (∏ i ∈ Finset.univ.filter (· < a), f i) *
      (∏ i ∈ Finset.univ.filter fun i => a < i ∧ i < z ∧ i ∉ active, f i) *
      (∏ i ∈ Finset.univ.filter (z < ·), f i) := by
  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  grind

/-- Prefix/suffix ghost endpoints are charged only at their own visits.
The middle product records pending hits between the first and last activity. -/
theorem active_lifespan_expansion (n : ℕ) (f : Fin n → ℝ)
    (active : Finset <| Fin n) (a z : Fin n) (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∏ i ∈ Finset.univ.filter (· ∉ active), (1 - f i)) =
      (1 - ∑ j ∈ Finset.univ.filter (· < a),
        f j * ∏ i ∈ Finset.univ.filter fun i => j < i ∧ i < a, (1 - f i)) *
      (∏ i ∈ Finset.univ.filter fun i => a < i ∧ i < z ∧ i ∉ active, (1 - f i)) *
      (1 - ∑ j ∈ Finset.univ.filter (z < ·),
        f j * ∏ i ∈ Finset.univ.filter fun i => z < i ∧ i < j, (1 - f i)) := by
  rw [unmarked_product_split n (1 - f ·) active a z ha hz hfirst hlast]
  have hp : (∏ i ∈ Finset.univ.filter (· < a), (1 - f i)) =
      1 - ∑ j ∈ Finset.univ.filter (· < a),
        f j * ∏ i ∈ Finset.univ.filter fun i => j < i ∧ i < a, (1 - f i) := by
    simpa only [Finset.filter_filter, and_comm] using
      Erdos821.S2.prefix_ghost_ordered (Finset.univ.filter (· < a)) f
  have hs : (∏ i ∈ Finset.univ.filter (z < ·), (1 - f i)) =
      1 - ∑ j ∈ Finset.univ.filter (z < ·),
        f j * ∏ i ∈ Finset.univ.filter fun i => z < i ∧ i < j, (1 - f i) := by
    simpa only [Finset.filter_filter] using
      Finset.prod_one_sub_ordered (Finset.univ.filter (z < ·)) f
  rw [hp, hs]

end

/-! A finite enumeration of the possible ghost endpoints of an active prime. -/

attribute [local instance] Classical.propDecidable

section
variable {n : ℕ}

def prefixChoice (a : Fin n) (f : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some j => if j < a then -f j * ∏ i ∈ Finset.univ.filter fun i => j < i ∧ i < a, (1 - f i) else 0

def suffixChoice (z : Fin n) (f : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some j => if z < j then -f j * ∏ i ∈ Finset.univ.filter fun i => z < i ∧ i < j, (1 - f i) else 0

theorem prefixChoice_sum (a : Fin n) (f : Fin n → ℝ) :
    (∑ b : Option (Fin n), prefixChoice a f b) =
      1 - ∑ j ∈ Finset.univ.filter (· < a),
        f j * ∏ i ∈ Finset.univ.filter fun i => j < i ∧ i < a, (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [prefixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem suffixChoice_sum (z : Fin n) (f : Fin n → ℝ) :
    (∑ e : Option (Fin n), suffixChoice z f e) =
      1 - ∑ j ∈ Finset.univ.filter (z < ·),
        f j * ∏ i ∈ Finset.univ.filter fun i => z < i ∧ i < j, (1 - f i) := by
  rw [Fintype.sum_option]
  simp only [suffixChoice]
  rw [← Finset.sum_filter]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

end

/-- `none` means the corresponding endpoint is the first/last active visit.
A selected earlier/later ghost endpoint supplies its own negative eta factor. -/
def activeSpanTerm (p n : ℕ) [NeZero p] (eta : Fin n → ℝ) (h : Fin n → ZMod p)
    (active : Finset <| Fin n) (a z : Fin n) (birth stop : Option <| Fin n) : ℝ :=
  let f i := eta i * if h i = h a then 1 else 0
  if ∀ i ∈ active, h i = h a then
    (p : ℝ)⁻¹ * prefixChoice a f birth *
      (∏ i ∈ Finset.univ.filter fun i => a < i ∧ i < z ∧ i ∉ active, (1 - f i)) *
      suffixChoice z f stop
  else 0

/-- One reciprocal-prime charge covers every active use and every later hit. -/
theorem active_span_sum (p n : ℕ) [NeZero p] (eta : Fin n → ℝ) (h : Fin n → ZMod p)
    (active : Finset <| Fin n) (a z : Fin n) (ha : a ∈ active) (hz : z ∈ active)
    (hfirst : ∀ i ∈ active, a ≤ i) (hlast : ∀ i ∈ active, i ≤ z) :
    (∑ birth : Option (Fin n), ∑ stop : Option (Fin n), activeSpanTerm p n eta h active a z birth stop) =
      onePrimeExpectation p n eta h active := by
  let f (i : Fin n) := eta i * if h i = h a then (1 : ℝ) else 0
  let mid := ∏ i ∈ Finset.univ.filter fun i => a < i ∧ i < z ∧ i ∉ active, (1 - f i)
  have he := active_lifespan_expansion n f active a z ha hz hfirst hlast
  rw [onePrimeExpectation_active p n eta h active a ha]
  by_cases hc : ∀ i ∈ active, h i = h a
  · simp only [activeSpanTerm, ite_eq_left hc]
    have hs :
        (∑ birth : Option (Fin n), ∑ stop : Option (Fin n),
          (p : ℝ)⁻¹ * prefixChoice a f birth * mid * suffixChoice z f stop) =
        (p : ℝ)⁻¹ * (∑ birth : Option (Fin n), prefixChoice a f birth) * mid *
          (∑ stop : Option (Fin n), suffixChoice z f stop) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hs, prefixChoice_sum, suffixChoice_sum]
    simpa only [mid, mul_assoc] using congrArg ((p : ℝ)⁻¹ * ·) he.symm
  · simp only [activeSpanTerm, ite_eq_right hc, Finset.sum_const_zero, mul_zero]

end Erdos821.S2Core
