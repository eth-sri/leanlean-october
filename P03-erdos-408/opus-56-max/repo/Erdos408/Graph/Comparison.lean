module

public import Erdos408.Graph.Kernel

/-!
# Comparison patterns as sums of product terms

A comparison pattern of upstream's residual family has coefficient
`-(-1)^{Σ|C|} K_false(D_A, X_A) K_true(D_B, X_B)`. Expanding both kernels over
good cells and characters (`selectedKernel_eq_sum`) writes it as a sum over
`terms` of `β φ(D_A) φ'(D_B) ψ(X_A) ψ'(X_B)` (`termKernel`), with
`|β| = v_j⁻¹ v_{j'}⁻¹`. As `patternPairing` is linear in its kernel
(`patternPairing_sum`), the pattern's pairing is the sum of the term pairings
(`rawPairing_comparison`). Each term weight is at most the pattern's
supremum (`inv_mul_inv_le_sSup`), and there are at most `ξ⁻² Q⁴` terms, so the
term weights of a comparison pattern sum to at most `ξ⁻² Q⁴` times its
supremum (`sum_norm_termWeight_le`).
-/

@[expose] public section

namespace Erdos408.Graph

open Erdos821.Blueprint.Graph

open Erdos821.Blueprint.Analytic (cell primitiveCharacters CharacterIndex)

open scoped Classical

variable {G : PrimeGroups} {J m : ℕ}

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))

/-! ### Linearity of `patternPairing` -/

/-- `patternPairing` is additive in its kernel. -/
lemma patternPairing_add
    (K K') (ζ)
    (S) (f g) :
    patternPairing P q₀ C (fun p p' a => K p p' a + K' p p' a) ζ S f g =
      patternPairing P q₀ C K ζ S f g + patternPairing P q₀ C K' ζ S f g := by
  simp only [patternPairing, mul_add, add_mul, Finset.sum_add_distrib]

/-- `patternPairing` is linear in its kernel. -/
lemma patternPairing_sum {α } (T)
    (K : α → (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ)
    (S) (f g) :
    patternPairing P q₀ C (fun p p' a => ∑ τ ∈ T, K τ p p' a) ζ S f g =
      ∑ τ ∈ T, patternPairing P q₀ C (K τ) ζ S f g := by
  induction T using Finset.induction_on with
  | empty => simpa using by simp [patternPairing]
  | insert τ T hτ ih =>
    simp_rw [Finset.sum_insert hτ]
    rw [patternPairing_add, ih]

end

section
variable (ν : Pattern G J 1 m) (block : G.BigGroup → Bool)

/-! ### The terms of a comparison pattern -/

/-- The terms of a comparison pattern: a good cell and a character for each
block. -/
noncomputable def terms (Q)
    (h ξ : ℝ)  :=
  goodCells ν block false h ξ ×ˢ primitiveCharacters Q ×ˢ goodCells ν block true h ξ ×ˢ
    primitiveCharacters Q

section
variable {Q : ℕ} (h : ℝ) (τ : ℤ × CharacterIndex Q × ℤ × CharacterIndex Q)

/-- The weight `β = -(-1)^{Σ|C|} v_j⁻¹ v_{j'}⁻¹` of a term. -/
noncomputable def termWeight  :=
  - (-1) ^ (∑ g, (ν.changed g).card) *
    ((selectedCellMass ν block false h τ.1)⁻¹ *
      (selectedCellMass ν block true h τ.2.2.1)⁻¹ : ℂ)

/-- The kernel `β φ(D_A) φ'(D_B) ψ(X_A) ψ'(X_B)` of a term, with `A, B` the
block slots, `D` the auxiliary labels, `X_A` the target and `X_B` the source
labels. -/
noncomputable def termKernel
    (p p' : Fin G.count → Fin (J + 1) → ℕ) (a : Fin G.count → Fin J → ℕ)  :=
  termWeight ν block h τ * cellTest h τ.1 τ.2.1 (slotProduct (blockSlots ν block false) a) *
    cellTest h τ.2.2.1 τ.2.2.2 (slotProduct (blockSlots ν block true) a) *
    cellMark h τ.1 τ.2.1 (slotProduct (blockSlots ν block false) fun g i => p' g i.castSucc) *
    cellMark h τ.2.2.1 τ.2.2.2 (slotProduct (blockSlots ν block true) fun g i => p g i.castSucc)

end

end

/-- The slot product of trimmed upstream auxiliary labels is positive. -/
lemma slotProduct_trim_pos (C A : Fin G.count → Finset (Fin J)) (u : G.Aux J) :
    0 < slotProduct A (trim C u) := by
  refine Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => ?_
  unfold trim
  split_ifs
  · exact (G.prime g _ (u g i).property).pos
  · exact one_pos

/-- A product of two double sums is a sum over the four-fold product. -/
private lemma sum_mul_sum_four {α β γ δ } (s) (t) (s')
    (t') (x : α → β → ℂ) (y : γ → δ → ℂ) :
    (∑ i ∈ s, ∑ k ∈ t, x i k) * ∑ i' ∈ s', ∑ k' ∈ t', y i' k' =
      ∑ τ ∈ s ×ˢ t ×ˢ s' ×ˢ t', x τ.1 τ.2.1 * y τ.2.2.1 τ.2.2.2 := by
  simp_rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

variable {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}

/-- The pairing of a comparison pattern of upstream's residual form is the sum
of its term pairings. -/
theorem rawPairing_comparison (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (ζ) (v) (block) (Q) {h ξ : ℝ} (hξ : 0 < ξ)
    (hcoef : ∀ a b u, (B.pattern v).coefficient a b u =
      - (-1 : ℂ) ^ (∑ g, ((B.pattern v).changed g).card) *
        selectedKernel (B.pattern v) block false Q h ξ
          (selectedProduct (B.pattern v) block false u)
          (selectedEndpoint (B.pattern v) block false b) *
        selectedKernel (B.pattern v) block true Q h ξ
          (selectedProduct (B.pattern v) block true u)
          (selectedEndpoint (B.pattern v) block true a))
    (hV : ∀ g, G.V g ≠ 0) (S S') (f g) (hg : ∀ n ∉ S', g n = 0) :
    rawPairing (B.model 1 ζ) v S S' f g =
      ∑ τ ∈ terms (B.pattern v) block Q h ξ,
        patternPairing G.primes q₀ (B.pattern v).changed (termKernel (B.pattern v) block h τ)
          ζ S f g := by
  rw [← patternPairing_sum]
  refine rawPairing_eq B ζ v _ (fun a b u => ?_) hV S S' f g hg
  rw [hcoef, selectedProduct_eq, selectedProduct_eq, selectedEndpoint_eq, selectedEndpoint_eq,
    selectedKernel_eq_sum _ _ _ _ hξ (slotProduct_trim_pos _ _ u),
    selectedKernel_eq_sum _ _ _ _ hξ (slotProduct_trim_pos _ _ u), mul_assoc,
    sum_mul_sum_four, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [termKernel, termWeight]
  push_cast
  ring

variable (ν : Pattern G J 1 m)

/-! ### The term weights -/

/-- The supremum of a pattern's coefficient is nonnegative. -/
lemma sSup_norm_nonneg :
    0 ≤ sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
      ‖ν.coefficient z.1 z.2.1 z.2.2‖) :=
  Real.sSup_nonneg fun _ ⟨_, hz⟩ => hz ▸ norm_nonneg _

/-- The term weights of a comparison pattern sum to at most `ξ⁻² Q⁴` times its
supremum. -/
lemma sum_norm_termWeight_le (block) {Q }
    {h ξ : ℝ} (hξ : 0 < ξ) (hV : ∀ g, G.V g ≠ 0) (hJ : 0 < J)
    (hcoef : ∀ a b u, ν.coefficient a b u =
      - (-1) ^ (∑ g, (ν.changed g).card) *
        selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
          (selectedEndpoint ν block false b) *
        selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
          (selectedEndpoint ν block true a)) :
    ∑ τ ∈ terms ν block Q h ξ, ‖termWeight ν block h τ‖ ≤
      ξ⁻¹ ^ 2 * Q ^ 4 *
        sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J =>
          ‖ν.coefficient z.1 z.2.1 z.2.2‖) := by
  -- each term weight is at most the supremum
  refine (Finset.sum_le_sum (show ∀ τ ∈ terms ν block Q h ξ, ‖termWeight ν block h τ‖ ≤ sSup (Set.range fun z : G.BigLabels (J + 1) × G.BigLabels (J + 1) × G.BigAux J => ‖ν.coefficient z.1 z.2.1 z.2.2‖) by
      intro τ hτ
      simp only [terms, Finset.mem_product] at hτ
      rw [termWeight, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (selectedCellMass_nonneg _ _ _ _ _)),
        Real.norm_of_nonneg (inv_nonneg.mpr (selectedCellMass_nonneg _ _ _ _ _))]
      have hQ := (Fin.pos τ.2.1.1)
      have hj := hτ.1
      have hj' := hτ.2.2.1
      obtain ⟨u₁, -, hu₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
      obtain ⟨u₂, -, hu₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj').1
      let u : G.BigAux J := fun g => if block g = false then u₁ g else u₂ g
      have hp₁ : selectedProduct ν block false u = selectedProduct ν block false u₁ := by
        refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
        grind
      have hp₂ : selectedProduct ν block true u = selectedProduct ν block true u₂ := by
        refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
        grind
      let e : G.BigLabels (J + 1) := fun g k =>
        if hk : k.val < J then u g ⟨k.val, hk⟩ else u g ⟨0, hJ⟩
      have he : ∀ s, selectedEndpoint ν block s e = selectedProduct ν block s u := by
        intro s
        refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
        simp [e, Pattern.slot]
      exact (show ‖ν.coefficient e e u‖ ≥ (selectedCellMass ν block false h τ.1)⁻¹ * (selectedCellMass ν block true h τ.2.2.1)⁻¹ by
          rw [hcoef, he, he, hp₁, hp₂, norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, norm_one,
            one_pow, one_mul]
          exact mul_le_mul (inv_le_norm_selectedKernel ν block false hQ hj hu₁)
            (inv_le_norm_selectedKernel ν block true hQ hj' hu₂)
            (inv_nonneg.mpr (selectedCellMass_nonneg ν block true h τ.2.2.1)) (norm_nonneg _)).trans (le_csSup (Set.finite_range _).bddAbove ⟨(e, e, u), rfl⟩))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sSup_norm_nonneg ν)
  have hg₁ := card_goodCells_le ν block false (h := h) hξ hV
  have hg₂ := card_goodCells_le ν block true (h := h) hξ hV
  have hχ : (primitiveCharacters Q).card ≤ (Q : ℝ) ^ 2 := by
    exact_mod_cast by
        calc _ ≤ _ :=
              (Finset.card_filter_le _ _).trans_eq Finset.card_univ
          _ = _ := Fintype.card_sigma
          _ ≤ ∑ _r : Fin Q, Q := Finset.sum_le_sum fun r _ => by
              rw [← Nat.card_eq_fintype_card,
                DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
              exact (Nat.totient_le _).trans r.isLt
          _ = Q ^ 2 := by simp [sq]
  simp only [terms, Finset.card_product]
  push_cast
  calc _
      ≤ ξ⁻¹ * ((Q : ℝ) ^ 2 * (ξ⁻¹ * (Q : ℝ) ^ 2)) := by gcongr
    _ = ξ⁻¹ ^ 2 * (Q : ℝ) ^ 4 := by ring
