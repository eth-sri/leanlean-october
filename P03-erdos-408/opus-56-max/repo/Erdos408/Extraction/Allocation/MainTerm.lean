module

public import Erdos408.Extraction.Allocation.TwoSided

/-!
# The signed expansion of the retained patterns

On the retained patterns the clipped-core sum
`∑_w Φ(w/x) P(w) (f_𝔟 - C_𝔟)(w) G(w + 1) S(w)` expands into
`∑_{(P, Q)} ∑_{(U, S)} ± c₁^{|P ∪ Q|} c_w^{|S|} x · Σ(P ∪ Q, S)`, where
`(P, Q)` runs over the retained patterns `P` and the expanded failure sets
`Q ⊆ 𝒞 ∖ P`, `(U, S)` over the monomials of the inert polynomial, and
`Σ(Act, S)` is the two-sided correlation sum of `TwoSidedCorrelation`. There
are at most `4^{|𝒞|} · 2^K 2^{K N/K}` terms, each with coefficient at most
`1` in absolute value.
-/

@[expose] public section

namespace Erdos408

open Finset

noncomputable section

/-- The pairs `(P, Q)`: a retained pattern `P` and a set `Q ⊆ 𝒞 ∖ P` of
expanded failure factors. -/
def patternIndex (c₂ x)  :=
  ((candidateGroups x).powerset.filter (ManySuccesses c₂ x)).sigma
    fun P => (candidateGroups x \ P).powerset

/-- The monomials `(U, S)` of the inert polynomial. -/
def monomialIndex (K) (CN x)  :=
  (range K).powerset.sigma fun U => (U ×ˢ range (inertPerCluster K CN x)).powerset

/-- The coefficient `(-1)^{|Q|} c₁^{|P ∪ Q|} (-1)^{|U| + |S|} c_w^{|S|}` of a
term. -/
def expansionCoeff (c₁ cw : ℝ) (i : Σ _ : Finset (Finset ℕ), Finset (Finset ℕ))
    (m : Σ _ : Finset ℕ, Finset (ℕ × ℕ))  :=
  (-1) ^ i.2.card * c₁ ^ (i.1 ∪ i.2).card * ((-1) ^ (m.1.card + m.2.card) * cw ^ m.2.card)

/-- The signed expansion is at most the number of terms times `x C* L^{-A}`. -/
theorem abs_sum_expansion_le {c₁ cw c₂ x } {K } {CN } (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1)
    (hcw : 0 ≤ cw) (hcw' : cw ≤ 1) (hx : 0 ≤ x) {F : (Σ _, Finset (Finset ℕ)) →
      (Σ _, Finset (ℕ × ℕ)) → ℝ} {R }
    (hF : ∀ i ∈ patternIndex c₂ x, ∀ m ∈ monomialIndex K CN x, |F i m| ≤ R) :
    |∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x * F i m| ≤
      (patternIndex c₂ x).card * (monomialIndex K CN x).card * (x * R) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx]
  have h1 := show |expansionCoeff c₁ cw i m| ≤ 1 by
      simp only [expansionCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hc₁, abs_of_nonneg hcw]
      have h3 : 0 ≤ cw ^ m.2.card := by positivity
      nlinarith [pow_le_one₀ (n := (i.1 ∪ i.2).card) hc₁ hc₁', pow_le_one₀ (n := m.2.card) hcw hcw']
  have h2 := hF i hi m hm
  calc _ ≤ 1 * x * R := by gcongr
    _ = x * R := by ring
