module

public import ADR11.Checks
public import ADR11.Coalescent

/-! # Four lineages -/

@[expose] public section

namespace ADR11

open Finset
variable {X : Type*} [Fintype X] [DecidableEq X] {σ σ' : SpeciesTree X}

/-- The indicator of the two traces inducing the split `01 | 23`. -/
abbrev jj (P : Finset (Fin 4)) : ℤ := if P = {0, 1} ∨ P = {2, 3} then 1 else 0

/-- The internal length of the quartet `01|23`. -/
noncomputable abbrev J (σ : SpeciesTree X) (s : Fin 4 → X) : ℝ := T σ s jj

theorem J_eq_zero {s : Fin 4 → X} : J σ s = 0 ↔ ∀ P ∈ tc σ s, ¬ (P = {0, 1} ∨ P = {2, 3}) := by
  rw [J, T_eq_zero fun P => by unfold jj; positivity]
  simp

theorem J_nonneg {s : Fin 4 → X} : 0 ≤ J σ s := T_nonneg fun P => by unfold jj; positivity

theorem quartet (σ : SpeciesTree X) (s : Fin 4 → X) : 3 * σ.unrootedDist s U4 = if J σ s = 0 then Om σ s 2 univ else 3 - 2 * Om σ s 2 univ := by
  obtain ⟨w, -, h2, h3, h4, -, h6⟩ := key σ s (m := 2) (by simp) (by simp)
  let y : ℝ := if J σ s = 0 then 0 else 3
  have h8 F : w F * wt O4 (fun k => if k = 4 then 1 else 3) F = w F * y + if F = F0 _ then w F * (1 - y) else 0 := by
    by_cases h : w F = 0
    · simp [h]
    obtain ⟨h9, h10⟩ := h4 F h
    split_ifs with h11
    · rw [h11, (by decide +kernel : wt O4 (fun k => if k = 4 then 1 else 3) (F0 (Fin 4)) = 1)]
      push_cast
      ring
    obtain ⟨⟨C, hC, h12⟩, h13⟩ := F0_lt h9 h11
    have h14 C (hC : C ∈ F) (h : C ∉ F0 _) : #C = 2 ∧ C ∈ tc σ s := by
      obtain ⟨h15, P, hP, h16, h17⟩ := h10 C hC h
      exact ⟨(card_le_card h17).trans h16 |>.antisymm h15, eq_of_subset_of_card_le h17 (by omega) ▸ hP⟩
    rw [Fintype.card_fin] at h13
    simp only [wt, h13.ne', ite_false, y, J_eq_zero, add_zero]
    congr 1
    split_ifs with h15 h16 h16 <;> try simp
    · obtain ⟨h17, h18⟩ := h14 C hC h12
      exact h16 _ h18 ((show ∀ C ∈ O4, #C = 2 → C = {0, 1} ∨ C = {2, 3} by decide +kernel) _ ((h15 C hC).resolve_left h12) h17)
    · push Not at h16
      obtain ⟨P, hP, h16⟩ := h16
      refine h15 fun C hC => or_iff_not_imp_left.2 fun h => ?_
      obtain ⟨h17, h18⟩ := h14 C hC h
      exact (show ∀ C D : Finset (Fin 4), #C = 2 → (D = {0, 1} ∨ D = {2, 3}) → (C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) → C ∈ O4 by decide +kernel) _ _ h17 h16 (nested h18 hP)
  have h7 := h6 test4 0 fun _ _ _ => rfl
  simp only [h8, sum_add_distrib, ← sum_mul, h2, sum_ite_eq', mem_univ, ite_true, h3, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, one_mul] at h7
  rw [h7]
  dsimp only [y]
  split_ifs <;> ring

/-- The three quartet trees on `Fin 4`: `01|23`, `02|13`, `03|12`. -/
abbrev Q4 : Fin 3 → St (Fin 4) := ![U4, {{0, 2}, {1, 3}, {0}, {1}, {2}, {3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}},
  {{0, 3}, {1, 2}, {0}, {1}, {2}, {3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}}]

/-- Relabellings turning them into `01|23`. -/
abbrev e4 : Fin 3 → Equiv.Perm (Fin 4) := ![1, .swap 1 2, .swap 1 3]

theorem card_pl {n : ℕ} {e : Fin n → Fin n} (he : e.Injective) (P : Finset (Fin n)) : #(pl e P) = #P :=
  card_nbij e (by simp [Set.MapsTo]) he.injOn fun b hb => let ⟨a, ha⟩ := Finite.injective_iff_surjective.1 he b; ⟨a, by simpa [ha] using hb, ha⟩

variable {s : Fin 4 → X}

theorem J_zero {i j : Fin 3} (h : J σ (s ∘ e4 i) ≠ 0) (hj : j ≠ i) : J σ (s ∘ e4 j) = 0 := by
  simp only [Ne, J_eq_zero, tc_comp, forall_mem_image] at *
  push Not at h
  obtain ⟨P, hP, h⟩ := h
  exact fun Q hQ h1 => (show ∀ i j (P Q : Finset (Fin 4)), j ≠ i → (pl (e4 i) P = {0, 1} ∨ pl (e4 i) P = {2, 3}) → (P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q) →
    ¬ (pl (e4 j) Q = {0, 1} ∨ pl (e4 j) Q = {2, 3}) by decide +kernel) i j P Q hj h (nested hP hQ) h1

theorem J_sum : Om σ s 2 univ = Real.exp (-∑ i, J σ (s ∘ e4 i)) := by
  rw [Om_eq, T_lin 1 (fun i P => jj (pl (e4 i) P)) (by decide +kernel)]
  simp [J, T_comp]

theorem one_J {i : Fin 3} (h : J σ (s ∘ e4 i) ≠ 0) : Om σ s 2 univ = Real.exp (-J σ (s ∘ e4 i)) := by
  rw [J_sum, Fintype.sum_eq_single i fun j => J_zero h]

/-- The probabilities of the three quartet trees. -/
theorem quartets (σ : SpeciesTree X) (s : Fin 4 → X) (i : Fin 3) :
    3 * σ.unrootedDist s (Q4 i) = 1 + 3 * (1 - Real.exp (-J σ (s ∘ e4 i))) - ∑ j, (1 - Real.exp (-J σ (s ∘ e4 j))) := by
  have h : σ.unrootedDist s (Q4 i) = σ.unrootedDist (s ∘ e4 i) U4 := by
    rw [relabel (T := Q4 i) (e4 i).injective] <;> (revert i; decide +kernel)
  rw [h, quartet, show Om σ (s ∘ e4 i) 2 univ = Om σ s 2 univ by simp only [Om_eq, T_comp, card_pl (e4 i).injective]]
  by_cases h1 : ∃ j, J σ (s ∘ e4 j) ≠ 0
  · obtain ⟨j, h1⟩ := h1
    rw [one_J h1, Fintype.sum_eq_single j fun k hk => by simp [J_zero h1 hk]]
    split_ifs with h2
    · simp [h2]
    · rw [not_not.1 (mt (J_zero h1) h2)]
      ring
  · push Not at h1
    simp [h1, J_sum]
