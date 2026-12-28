import GS.Topo
import GS.Exp
open Matrix
namespace GS
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- block-diagonal matrices whose blocks of equal label agree, as the commutant of the block translations -/
def Pat (𝕜 : Type*) [RCLike 𝕜] (n b : ℕ) (τ : ℕ → ℕ) : StarSubalgebra ℝ (Matrix (Fin n) (Fin n) 𝕜) :=
  StarSubalgebra.centralizer ℝ {t | ∃ q r, τ q = τ r ∧ t = of fun i j => if i.1 / b = q ∧ j.1 / b = r ∧ i.1 % b = j.1 % b then 1 else 0}

theorem mem_Pat {b : ℕ} (hb : 0 < b) (hd : b ∣ n) {τ : ℕ → ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} : A ∈ Pat 𝕜 n b τ ↔ (∀ i j, i.1 / b ≠ j.1 / b → A i j = 0) ∧
    ∀ i j i' j' : Fin n, i.1 / b = j.1 / b → i'.1 / b = j'.1 / b → τ (i.1 / b) = τ (i'.1 / b) → i.1 % b = i'.1 % b → j.1 % b = j'.1 % b → A i j = A i' j' := by
  have u {i l : Fin n} (h : l.1 / b = i.1 / b) (h' : l.1 % b = i.1 % b) : l = i :=
    Fin.ext (by rw [← Nat.div_add_mod l.1 b, h, h', Nat.div_add_mod])
  have key (i j : Fin n) : ∃ k : Fin n, k.1 / b = i.1 / b ∧ k.1 % b = j.1 % b := by
    obtain ⟨m, rfl⟩ := hd
    have h1 := Nat.mod_lt j.1 hb
    refine ⟨⟨b * (i.1 / b) + j.1 % b, ?_⟩, ?_, ?_⟩
    · have := Nat.div_lt_of_lt_mul i.2
      nlinarith
    · simp [Nat.mul_add_div hb, Nat.div_eq_of_lt h1]
    · simp
  rw [Pat, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h
    have h q r (e : τ q = τ r) (i j) := congr($((h _ ⟨q, r, e, rfl⟩).1) i j)
    simp only [mul_apply, of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h
    constructor
    · intro i j hij
      have := h (j.1 / b) _ rfl i j
      rw [Finset.sum_eq_zero fun l _ => by simp [hij], Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun e => hl (u e.1 e.2.2)) (by simp)] at this
      simpa using this.symm
    · intro i j i' j' h1 h2 h3 h4 h5
      have := h _ _ h3 i j'
      rw [Finset.sum_eq_single i' (fun l _ hl => ite_eq_right fun e => hl (u e.2.1 (e.2.2.symm.trans h4))) (by simp),
        Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun e => hl (u (e.1.trans h1) (e.2.2.trans h5.symm))) (by simp)] at this
      simpa [h1, h2, h4, h5] using this.symm
  · rintro ⟨h1, h2⟩ _ ⟨q, r, e, rfl⟩
    have (q r) (e : τ q = τ r) : (of fun i j : Fin n => if i.1 / b = q ∧ j.1 / b = r ∧ i.1 % b = j.1 % b then (1 : 𝕜) else 0) * A = A * of fun i j => if i.1 / b = q ∧ j.1 / b = r ∧ i.1 % b = j.1 % b then 1 else 0 := by
      ext i j
      simp only [mul_apply, of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      obtain ⟨l, hl, hl'⟩ := key j i
      obtain ⟨m, hm, hm'⟩ := key i j
      rw [Finset.sum_eq_single l ?_ (by simp), Finset.sum_eq_single m ?_ (by simp)]
      · have a1 := h1 l j
        have a2 := h1 i m
        have a3 := h2 i m l j
        grind
      · intro x _ hx
        refine ite_eq_right_iff.2 fun e' => ?_
        by_contra h0
        exact hx (u (hm ▸ not_imp_comm.1 (h1 i x) h0 ▸ rfl) (e'.2.2.trans hm'.symm))
      · intro x _ hx
        refine ite_eq_right_iff.2 fun e' => ?_
        by_contra h0
        exact hx (u (hl ▸ not_imp_comm.1 (h1 x j) h0) (e'.2.2.symm.trans hl'.symm))
    refine ⟨this q r e, ?_⟩
    convert this r q e.symm <;> ext i j <;> simp [apply_ite] <;> grind
end
end GS
