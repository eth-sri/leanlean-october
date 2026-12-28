import GS.Topo
open Matrix
namespace GS

theorem rank_criterion {n : ℕ} (b₁ b₂ : ℕ) (σ : Equiv.Perm (Fin n)) (A : Mat n) :
    InA2 b₁ b₂ (permMatrix σ) A ↔
      ∀ a b : ℕ,
        (Matrix.of fun i j : Fin n =>
          if a = i.val / b₂ ∧ b = j.val / b₁ then A i j else 0).rank ≤
        Fintype.card {t : Fin n // a = (σ t).val / b₂ ∧ b = t.val / b₁} := by
  have hP (B C : Mat n) (i j) : product2 C (permMatrix σ) B i j = ∑ t, C i (σ t) * B t j := by
    simp [product2, permMatrix, mul_apply]
  constructor
  · rintro ⟨B, C, hB, hC, rfl⟩ a b
    refine (congrArg rank ?_).trans_le ((rank_mul_le_left
      (of fun i (t : {t : Fin n // a = (σ t).val / b₂ ∧ b = t.val / b₁}) => if a = i.1 / b₂ then C i (σ t) else 0)
      (of fun t j => if b = j.1 / b₁ then B t j else 0)).trans (rank_le_card_width _))
    ext i j
    rw [mul_apply]
    refine Eq.trans ?_ (Fintype.sum_of_injective Subtype.val Subtype.val_injective _
      (fun t => (if a = i.1 / b₂ then C i (σ t) else 0) * if b = j.1 / b₁ then B t j else 0) (fun t ht => ?_) fun t => rfl).symm
    · by_cases h : a = i.1 / b₂ <;> by_cases h' : b = j.1 / b₁ <;> simp [h, h', hP]
    · have h1 := hC i (σ t)
      have h2 := hB t j
      have ht : ¬(a = (σ t).1 / b₂ ∧ b = t.1 / b₁) := fun h => ht ⟨⟨t, h⟩, rfl⟩
      grind
  · intro h
    have (a b : ℕ) : ∃ U V : Mat n, ∀ i j, (if a = i.1 / b₂ ∧ b = j.1 / b₁ then A i j else 0) =
        ∑ t, if a = (σ t).1 / b₂ ∧ b = t.1 / b₁ then U i t * V t j else 0 := by
      obtain ⟨U, V, e⟩ := rank_fac (h a b)
      refine ⟨of fun i t => if h : a = (σ t).1 / b₂ ∧ b = t.1 / b₁ then U i ⟨t, h⟩ else 0, of fun t j => if h : a = (σ t).1 / b₂ ∧ b = t.1 / b₁ then V ⟨t, h⟩ j else 0, fun i j => ?_⟩
      refine (congr($e i j).trans (mul_apply ..)).trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun t ht => ?_) fun t => ?_)
      · exact ite_eq_right fun h => ht ⟨⟨t, h⟩, rfl⟩
      · simp [t.2]
    choose U V e using this
    refine ⟨of fun t j => if t.1 / b₁ = j.1 / b₁ then V ((σ t).1 / b₂) (j.1 / b₁) t j else 0,
      of fun i s => if i.1 / b₂ = s.1 / b₂ then U (i.1 / b₂) ((σ.symm s).1 / b₁) i (σ.symm s) else 0,
      fun i j h => by simp [h], fun i j h => by simp [h], ?_⟩
    ext i j
    have := e (i.1 / b₂) (j.1 / b₁) i j
    simp only [and_self, ite_true] at this
    rw [hP, this]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [of_apply, Equiv.symm_apply_apply]
    grind
end GS
