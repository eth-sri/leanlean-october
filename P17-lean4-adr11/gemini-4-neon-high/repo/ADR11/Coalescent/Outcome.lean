module

public import ADR11.Coalescent.Absorption

@[expose] public section

namespace ADR11

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def unrootedOutcome (F T : Finset (Finset L)) : ℝ :=
  ∑ G, if unroot G = T then kingmanAbsorption F G else 0

private theorem unroot_eq_of_mem_merges {F G : Finset (Finset L)} (hF : IsForest F)
    (hcov : lineages F = univ) (h₃ : #(roots F) ≤ 3) (hG : G ∈ merges F) : unroot G = unroot F := by
  obtain ⟨A, hA, B, hB, hAB, rfl⟩ := mem_merges.1 hG
  have hcard : #(((roots F).erase A).erase B) ≤ 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hAB.symm, hB⟩), card_erase_of_mem hA]; omega
  rcases Nat.eq_zero_or_pos (#(((roots F).erase A).erase B)) with h0 | h1
  · have hroots : roots F = {A, B} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hA, hB]) (by rw [card_pair hAB]; have := card_erase_of_mem (mem_erase.2 ⟨hAB.symm, hB⟩); have := card_erase_of_mem hA; omega)).symm
    rw [show A ∪ B = univ by rw [← hcov, ← lineages_roots, hroots]; simp [lineages]]; simp [unroot]
  · obtain ⟨C, hC⟩ := card_eq_one.1 (le_antisymm hcard h1)
    obtain ⟨hCB, hCA, hCr⟩ := by simpa [mem_erase] using (hC ▸ mem_singleton_self C : C ∈ ((roots F).erase A).erase B)
    have hroots : roots F = insert A {B, C} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hA, hB, hCr])
      (by rw [card_insert_of_notMem (by simp [hAB, Ne.symm hCA]), card_pair (Ne.symm hCB)]; omega)).symm
    have hunion : A ∪ (B ∪ C) = univ := by rw [← hcov, ← lineages_roots, hroots]; simp [lineages]
    have hdisjA := hF.disjoint_of_mem_roots hCr hA hCA
    have hdisjB := hF.disjoint_of_mem_roots hCr hB hCB
    have hcompl : (A ∪ B)ᶜ = C := by
      ext x; have hx := hunion ▸ mem_univ x
      have h1 : x ∈ C → x ∉ A := fun h => disjoint_left.1 hdisjA h
      have h2 : x ∈ C → x ∉ B := fun h => disjoint_left.1 hdisjB h
      simp only [mem_compl, mem_union] at hx ⊢; tauto
    have hD : A ∪ B ∈ unroot F := mem_unroot.2 (.inr ⟨hcompl ▸ roots_subset F hCr, fun hCu =>
      let ⟨a, ha⟩ := hF.1 A (roots_subset F hA); disjoint_left.1 hdisjA (hcompl ▸ hCu ▸ mem_univ a) ha⟩)
    have hD' := compl_mem_unroot.2 hD
    ext E; simp only [mem_unroot, mem_insert] at hD hD' ⊢; grind [compl_compl]

theorem unrootedOutcome_eq_jump {F : Finset (Finset L)} (hF : IsForest F) (hlin : lineages F = univ)
    (hk : 1 ≤ #(roots F)) (U : Finset (Finset L)) :
    unrootedOutcome F U = ∑ G, (jumpMatrix ^ (#(roots F) - 3)) F G * if unroot G = U then 1 else 0 := by
  have habs G : kingmanAbsorption F G = (jumpMatrix ^ (#(roots F) - 1)) F G := by
    rw [kingmanAbsorption_apply hF, ite_eq_right (by omega)]
    split_ifs with hG; · rfl
    · symm; by_contra h; exact hG (by have := (jumpMatrix_pow_support hF h).2.2.2; split_ifs at this <;> omega)
  rw [unrootedOutcome, sum_congr rfl fun G _ => show (if unroot G = U then kingmanAbsorption F G else 0) =
    (jumpMatrix ^ (#(roots F) - 1)) F G * if unroot G = U then 1 else 0 by rw [habs G]; split_ifs <;> simp]
  clear habs; generalize hkc : #(roots F) = k at hk ⊢
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rfl
    · have hstep {n} {H : Finset (Finset L)} (h2 : 2 ≤ #(roots H)) :
          ∑ G, (jumpMatrix ^ (n + 1)) H G * (if unroot G = U then (1 : ℝ) else 0) =
            (((#(roots H)).choose 2 : ℕ) : ℝ)⁻¹ * ∑ H' ∈ merges H, ∑ G, (jumpMatrix ^ n) H' G * if unroot G = U then 1 else 0 := by
        simp_rw [jumpMatrix_pow_succ_apply h2, mul_assoc, ← mul_sum, sum_mul]; rw [sum_comm]
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, hstep (by omega)]
      have hih : ∀ H' ∈ merges F, ∑ G, (jumpMatrix ^ (k - 1)) H' G * (if unroot G = U then (1 : ℝ) else 0) =
          ∑ G, (jumpMatrix ^ (k - 3)) H' G * if unroot G = U then 1 else 0 := fun H' hH' => by
        obtain ⟨hH'f, hc, -, -, hH'lin⟩ := hF.of_mem_merges hH'
        exact ih hH'f (hH'lin.trans hlin) (by omega) (by omega)
      rw [sum_congr rfl hih]
      by_cases h3 : k + 1 ≤ 3
      · rw [show k + 1 - 3 = 0 by omega, show k - 3 = 0 by omega]
        simp_rw [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        rw [sum_congr rfl fun H' hH' => by rw [unroot_eq_of_mem_merges hF hlin (by omega) hH'],
          sum_const, hF.card_merges, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ #(roots F))).ne'), one_mul]
      · rw [show k + 1 - 3 = (k - 3) + 1 by omega, hstep (by omega)]

end ADR11
