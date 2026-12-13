module

public import ThreeSumApsp.Sec2.Lemma7_8
public import ThreeSumApsp.Util.Counting
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

open Finset

namespace ThreeSumApsp

theorem OutVar.privateTerm_eq_P0_iff (z : OutVar) : z.privateTerm = Term.P0 ↔ z.IsInner := by
  cases z <;> simp [OutVar.IsInner, OutVar.privateTerm]

@[simp] theorem mem_P0Levels {L : ℕ} {τ : Leaf L} {ℓ : Fin L} :
    ℓ ∈ P0Levels τ ↔ τ ℓ = Term.P0 := by simp [P0Levels]

@[simp] theorem mem_innerSetO {L : ℕ} {η : OutStr L} {ℓ : Fin L} :
    ℓ ∈ innerSetO η ↔ (η ℓ).IsInner := by simp [innerSetO]

theorem P0Levels_subset {L : ℕ} {τ : Leaf L} {w : OutStr L} (h : Leaf.Contributes τ w) :
    P0Levels τ ⊆ innerSetO w := fun ℓ hℓ => by
  rw [mem_P0Levels] at hℓ; rw [mem_innerSetO]
  rcases (Term.contributes_iff _ _).mp (h ℓ) with hi | hp
  · exact hi
  · exact (OutVar.privateTerm_eq_P0_iff _).mp (hp.symm.trans hℓ)

theorem order_nonneg {L m : ℕ} {w : OutStr L} (hw : (innerSetO w).card = m) {τ : Leaf L}
    (h : Leaf.Contributes τ w) : 0 ≤ order m τ := by
  have := card_le_card (P0Levels_subset h); unfold order; omega

theorem order_eq_iff {L : ℕ} (m d : ℕ) (τ : Leaf L) :
    order m τ = d ↔ (P0Levels τ).card + d = m := by unfold order; omega

theorem card_filter_contributes {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w).card = 10 ^ m := by
  have hc : ∀ z : OutVar, (univ.filter fun lam : Term => lam.Contributes z).card
      = if z.IsInner then 10 else 1 := by decide +revert
  simp only [Leaf.filter_contributes_eq_piFinset, Fintype.card_piFinset, hc]
  rw [prod_ite, prod_const, prod_const_one, mul_one, ← hw]; rfl

theorem sec2_card_contributing_of_order {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m)
    (d : ℕ) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card = alpha m d := by
  by_cases hd : d ≤ m
  · have hc1 : ∀ z : OutVar,
        ((univ.filter fun lam : Term => lam.Contributes z).filter (· = Term.P0)).card
          = if z.IsInner then 1 else 0 := by decide +revert
    have hc2 : ∀ z : OutVar,
        ((univ.filter fun lam : Term => lam.Contributes z).filter (¬ · = Term.P0)).card
          = if z.IsInner then 9 else 1 := by decide +revert
    have hcount := Finset.card_pi_places_card
      (fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ)) (· = Term.P0) (m - d)
    simp only [hc1, hc2] at hcount
    have hgiven : ∀ S ∈ powersetCard (m - d) (univ : Finset (Fin L)),
        (∏ ℓ, if ℓ ∈ S then (if (w ℓ).IsInner then 1 else 0) else (if (w ℓ).IsInner then 9 else 1))
          = if S ⊆ innerSetO w then 9 ^ d else 0 := fun S hS => by
      have hQS := prod_ite_ite_subset (innerSetO w) S 9
      rw [hw, (mem_powersetCard.mp hS).2, Nat.sub_sub_self hd] at hQS
      exact (prod_congr rfl fun _ _ => by simp).trans hQS
    rw [sum_congr rfl hgiven, sum_powersetCard_ite_subset, hw, Nat.choose_symm hd] at hcount
    rw [alpha, ← hcount]
    refine congrArg card (Finset.ext fun τ => ?_)
    simp only [mem_filter, mem_univ, true_and, order_eq_iff]
    exact and_congr Iff.rfl (by unfold P0Levels; omega)
  · rw [alpha, Nat.choose_eq_zero_of_lt (by omega), zero_mul, card_eq_zero]
    exact filter_eq_empty_iff.mpr fun τ _ h => by unfold order at h; omega

theorem card_filter_order_eq {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd : d ≤ m) :
    (univ.filter fun τ : Leaf L => order m τ = d).card = beta L m d := by
  have h1 : (univ.filter fun lam : Term => lam = Term.P0).card = 1 := by decide
  have h9 : (univ.filter fun lam : Term => ¬ lam = Term.P0).card = 9 := by decide
  have hsort : (univ.filter fun τ : Leaf L => order m τ = d)
      = univ.filter fun τ : Leaf L => (univ.filter fun ℓ => τ ℓ = Term.P0).card = m - d := by
    ext τ; simp only [mem_filter, mem_univ, true_and, order_eq_iff]; unfold P0Levels; omega
  rw [hsort, Finset.card_places_card (· = Term.P0) (m - d), h1, h9, one_pow, one_mul,
    Fintype.card_fin, beta, show L - (m - d) = L - m + d by omega]

theorem beta_zero (L m : ℕ) : beta L m 0 = L.choose m * 9 ^ (L - m) := by simp [beta]

theorem beta_zero_eq_M (L m : ℕ) : beta L m 0 = M L m := by
  rw [beta_zero, M, K, N0, ← pow_mul, mul_comm (L - m) 2, pow_mul]; norm_num

end ThreeSumApsp
