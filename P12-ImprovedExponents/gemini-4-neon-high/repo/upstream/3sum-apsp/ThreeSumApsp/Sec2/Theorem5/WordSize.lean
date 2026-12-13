module

public import ThreeSumApsp.Sec2.Lemma10
public import ThreeSumApsp.Sec2.Recursion
public import ThreeSumApsp.Sec2.Theorem5.Equation6

public section

open Finset

namespace ThreeSumApsp

private theorem sum_table_eq_zero_or {L m : ℕ} {A : Type*} [AddCommMonoid A] (lay : Layout L m)
    (F : Fin (K0 L m) × Fin (K0 L m) → A) (Q : Finset (Fin L)) :
    (∑ gh, if lay.table gh = Q then F gh else 0) = 0
      ∨ ∃ gh, (∑ gh', if lay.table gh' = Q then F gh' else 0) = F gh := by
  by_cases hQ : ∃ gh, lay.table gh = Q
  · obtain ⟨gh, rfl⟩ := hQ; exact .inr ⟨gh, by simp [lay.table_injective.eq_iff]⟩
  · exact .inl (sum_eq_zero fun gh _ => if_neg (not_exists.mp hQ gh))

theorem abs_bandArrayL_le {L m N : ℕ} (lay : Layout L m) {X : Matrix (Fin N) (Fin (D m)) ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hX : ∀ I k, |X I k| ≤ A) (β : ℕ) (u : LeftStr L) :
    |bandArrayL lay X β u| ≤ A := by
  unfold bandArrayL arrayL bandFamilyL; split_ifs
  · rcases sum_table_eq_zero_or lay (fun gh => rowBlock lay X (β * K0 L m + gh.1)) (innerSetL u)
      with h | ⟨gh, h⟩
    · simpa [h] using hA
    · rw [h]; unfold rowBlock padRows; split_ifs; exact hX _ _; simpa using hA
  · simpa using hA

theorem abs_bandArrayR_le {L m N : ℕ} (lay : Layout L m) {Y : Matrix (Fin (D m)) (Fin N) ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hY : ∀ k J, |Y k J| ≤ B) (β : ℕ) (v : RightStr L) :
    |bandArrayR lay Y β v| ≤ B := by
  unfold bandArrayR arrayR bandFamilyR; split_ifs
  · rcases sum_table_eq_zero_or lay (fun gh => colBlock lay Y (β * K0 L m + gh.2)) (innerSetR v)
      with h | ⟨gh, h⟩
    · simpa [h] using hB
    · rw [h]; unfold colBlock padCols; split_ifs; exact hY _ _; simpa using hB
  · simpa using hB

private theorem abs_encodeWith_le {α : Type} [Fintype α] {c : Term → α → ℤ}
    (hc : ∀ lam s, |c lam s| ≤ 1) {L : ℕ} {a : (Fin L → α) → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A)
    (τ : Leaf L) : |encodeWith c τ a| ≤ Fintype.card (Fin L → α) * A := by
  simpa only [encodeWith, mul_comm, card_univ] using
    abs_sum_mul_le univ (c := fun u => ∏ ℓ, c (τ ℓ) (u ℓ))
      (fun _ _ => abs_prod_le_one _ fun _ _ => hc _ _) fun u _ => ha u

theorem abs_encodingL_le {L : ℕ} {a : LeftStr L → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodingL a τ| ≤ 7 ^ L * A := by
  have h := abs_encodeWith_le abs_phi_le_one ha τ; rw [card_leftStr] at h; exact_mod_cast h

theorem abs_encodingR_le {L : ℕ} {b : RightStr L → ℤ} {B : ℤ} (hb : ∀ v, |b v| ≤ B) (τ : Leaf L) :
    |encodingR b τ| ≤ 7 ^ L * B := by
  have h := abs_encodeWith_le abs_psi_le_one hb τ; rw [card_rightStr] at h; exact_mod_cast h

end ThreeSumApsp
