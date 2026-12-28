module

public import ADR11.Identifiability

@[expose] public section

namespace ADR11.Challenge

open Finset Real
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The probabilities of `AB|CD`, `AC|BD`, `AD|BC` when the internal edge of the unrooted species tree `AB|CD` has length `x`. -/
local notation "laws[" σ ", " x "]" => SpeciesTree.unrootedDist σ id {{0, 1}, {2, 3}, {0}, {1}, {2}, {3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3},
        {0, 1, 2}} = 1 - 2 / 3 * exp (-x) ∧
    SpeciesTree.unrootedDist σ id {{0, 2}, {1, 3}, {0}, {1}, {2}, {3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3},
        {0, 1, 2}} = 1 / 3 * exp (-x) ∧
    SpeciesTree.unrootedDist σ id {{0, 3}, {1, 2}, {0}, {1}, {2}, {3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3},
        {0, 1, 2}} = 1 / 3 * exp (-x)

theorem laws {σ : SpeciesTree (Fin 4)} (h : {0, 1} ∈ σ.clusters) {x : ℝ} (hx : σ.unrootedLength {0, 1} = x) : laws[σ, x] := by
  have h0 : J σ (id ∘ e4 0) = x := (J_eq σ (.refl _)).trans hx
  have h1 : J σ (id ∘ e4 0) ≠ 0 := by
    rw [h0, ← hx, length_ne]
    exact mem_union_left _ (mem_erase.2 ⟨by decide, h⟩)
  have q := quartets σ id
  simp only [Fin.sum_univ_three, h0, J_zero h1 (by decide : (1 : Fin 3) ≠ 0), J_zero h1 (by decide : (2 : Fin 3) ≠ 0), neg_zero, exp_zero] at q
  have key {a b : ℝ} (h : 3 * a = b) : a = b / 3 := by linarith
  refine ⟨(key (q 0)).trans ?_, (key (q 1)).trans ?_, (key (q 2)).trans ?_⟩
  · rw [h0]; ring
  · rw [J_zero h1 (by decide), neg_zero, exp_zero]; ring
  · rw [J_zero h1 (by decide), neg_zero, exp_zero]; ring

theorem fourTaxa_balanced (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}) :
    laws[σ, (σ.length {0, 1} + σ.length {2, 3})] :=
  laws (by simp [hσ]) (by rw [SpeciesTree.unrootedLength, hσ, ← sum_pair (by decide)]; congr 1)

theorem fourTaxa_caterpillar (σ : SpeciesTree (Fin 4)) (hσ : σ.clusters = {univ, {0, 1}, {0, 1, 2}, {0}, {1}, {2}, {3}}) :
    laws[σ, σ.length {0, 1}] :=
  laws (by simp [hσ]) (by rw [SpeciesTree.unrootedLength, hσ, ← sum_singleton σ.length]; congr 1)

theorem unrootedDist_nonneg {L : Type*} [Fintype L] [DecidableEq L] (σ : SpeciesTree X)
    (s : L → X) (T : Finset (Finset L)) : 0 ≤ σ.unrootedDist s T := ud_nonneg σ s T

theorem unrootedDist_sum {L : Type*} [Fintype L] [DecidableEq L] (σ : SpeciesTree X)
    (s : L → X) : ∑ T, σ.unrootedDist s T = 1 := ud_sum σ s

theorem proposition11_theorem9 (hX : 5 ≤ Fintype.card X) (σ σ' : SpeciesTree X)
    (h : σ.unrootedDist id = σ'.unrootedDist id) : σ.SameRootedMetricTree σ' :=
  (ident σ σ' Function.surjective_id hX h).1

theorem theorem9 (hX : 5 ≤ Fintype.card X) (σ σ' : SpeciesTree X) (hσ : σ.IsBinary)
    (hσ' : σ'.IsBinary) (h : σ.unrootedDist id = σ'.unrootedDist id) :
    σ.SameRootedMetricTree σ' := proposition11_theorem9 hX σ σ' h

theorem proposition11_theorem9_four (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) :
    σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' := four_iff hX σ σ'

theorem theorem9_four (hX : Fintype.card X = 4) (σ σ' : SpeciesTree X) (hσ : σ.IsBinary)
    (hσ' : σ'.IsBinary) :
    σ.unrootedDist id = σ'.unrootedDist id ↔ σ.SameUnrootedMetricTree σ' := four_iff hX σ σ'

theorem proposition3 (hX : Fintype.card X = 4) :
    (∀ σ σ' : SpeciesTree X, σ.IsBinary → σ'.IsBinary →
        σ.unrootedDist id = σ'.unrootedDist id → σ.SameUnrootedMetricTree σ') ∧
      ∃ σ σ' : SpeciesTree X, σ.IsBinary ∧ σ'.IsBinary ∧
        σ.unrootedDist id = σ'.unrootedDist id ∧ ¬ σ.SameRootedMetricTree σ' := by
  let e := (Fintype.equivFinOfCardEq hX).symm
  let C : Finset (Finset (Fin 4)) := {univ, {0, 1}, {0, 1, 2}, {0}, {1}, {2}, {3}}
  let τ (l : ℝ) (hl : 0 < l) : SpeciesTree X := {
    clusters := C.image (image e)
    univ_mem := mem_image.2 ⟨univ, by decide, image_univ_equiv e⟩
    singleton_mem x := mem_image.2 ⟨{e.symm x}, by generalize e.symm x = y; revert y; decide, by simp⟩
    nonempty_of_mem := by simp only [forall_mem_image, image_nonempty]; decide
    laminar := by simp only [forall_mem_image, image_subset_image_iff e.injective, disjoint_image e.injective]; decide
    length B := if #B = 3 then l else 1
    length_pos _ _ _ := by split_ifs <;> positivity }
  have h1 (l) (hl : 0 < l) : (τ l hl).IsBinary := by
    simp only [SpeciesTree.IsBinary, τ, forall_mem_image, exists_mem_image, disjoint_image e.injective, ← image_union,
      (image_injective e.injective).eq_iff, card_image_of_injective _ e.injective]
    decide
  refine ⟨fun σ σ' _ _ => (four_iff hX σ σ').1, τ 1 one_pos, τ 2 two_pos, h1 _ one_pos, h1 _ two_pos, (four_iff hX _ _).2 ⟨rfl, fun A _ h2 h3 => sum_congr rfl fun B hB => ?_⟩, fun h => ?_⟩
  · have := card_add_card_compl A
    have h4 : #B = 2 := by rcases (mem_filter.1 hB).2.2 with rfl | rfl <;> omega
    simp [τ, h4]
  · have h5 : #(image e {0, 1, 2}) = 3 := by rw [card_image_of_injective _ e.injective]; rfl
    have h4 := h.2 (image e {0, 1, 2}) (mem_image_of_mem _ (by decide)) (by omega) fun h => by rw [h, card_univ, hX] at h5; omega
    simp only [τ, h5, ite_true] at h4
    norm_num at h4

section
variable (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x) (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨ (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y)) (σ σ' : SpeciesTree X)
include hℓ hcond

theorem proposition11_corollary10 (h : σ.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X) = σ'.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X)) :
    σ.SameRootedMetricTree σ' ∧ ∀ x, 2 ≤ ℓ x → σ.length {x} = σ'.length {x} := by
  have h1 : 5 ≤ Fintype.card (Σ x, Fin (ℓ x)) ∧ 3 ≤ Fintype.card X := by
    have h2 : ∑ x, ℓ x = ∑ x, (ℓ x - 1) + Fintype.card X := by
      rw [Fintype.card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by have := hℓ x; omega
    simp only [Fintype.card_sigma, Fintype.card_fin, h2]
    rcases hcond with ⟨h3, x, hx⟩ | ⟨h3, x, y, hxy, hx, hy⟩
    · have := single_le_sum (f := fun x => ℓ x - 1) (fun _ _ => Nat.zero_le _) (mem_univ x)
      omega
    · have := sum_le_sum_of_subset (f := fun x => ℓ x - 1) (subset_univ {x, y})
      rw [sum_pair hxy] at this
      omega
  obtain ⟨h2, h3⟩ := ident σ σ' (fun x => ⟨⟨x, 0, hℓ x⟩, rfl⟩) h1.1 h
  refine ⟨h2, fun x hx => h3 ⟨x, 0, hℓ x⟩ ⟨x, 1, hx⟩ (by simp) rfl fun h4 => ?_⟩
  have := congrArg card h4
  simp at this
  omega

theorem corollary10 (hσ : σ.IsBinary) (hσ' : σ'.IsBinary) (h : σ.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X) = σ'.unrootedDist (Sigma.fst : (Σ x, Fin (ℓ x)) → X)) :
    σ.SameRootedMetricTree σ' ∧ ∀ x, 2 ≤ ℓ x → σ.length {x} = σ'.length {x} := proposition11_corollary10 ℓ hℓ hcond σ σ' h
end
