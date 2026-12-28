import GS.Exp
open Matrix NormedSpace
namespace GS
section
variable {𝕜 κ α : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [DecidableEq α] {f : κ → α}

/-- block diagonal with respect to a labelling -/
def Sp (f : κ → α) (M : Matrix κ κ 𝕜) : Prop := ∀ i j, f i ≠ f j → M i j = 0

theorem Sp.mul {A B : Matrix κ κ 𝕜} (hA : Sp f A) (hB : Sp f B) : Sp f (A * B) := fun i j h => (mul_apply ..).trans <| Finset.sum_eq_zero fun k _ => by
  by_cases e : f i = f k
  · rw [hB k j (e ▸ h), mul_zero]
  · rw [hA i k e, zero_mul]

theorem Sp.exp {A : Matrix κ κ 𝕜} (hA : Sp f A) : Sp f (exp A) := fun i j h => by
  have : Commute (diagonal fun k => if f k = f i then 1 else 0) A := by
    ext a b
    have := hA a b
    simp; grind
  simpa [h.symm] using congr($(this.exp_right.eq) i j)
end

/-- the family of products of block-diagonal unitaries for the two labellings of a product -/
def Fam (𝕜 ι₁ ι₂ : Type*) [RCLike 𝕜] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] : Set (Matrix (ι₁ × ι₂) (ι₁ × ι₂) 𝕜) :=
  {M | ∃ w v u, Sp Prod.fst w ∧ Sp Prod.snd v ∧ Sp Prod.fst u ∧ w ∈ unitary _ ∧ v ∈ unitary _ ∧ u ∈ unitary _ ∧ M = u * v * w}

theorem unit_sub {𝕜 κ κ' : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (e : κ ≃ κ') {A : Matrix κ' κ' 𝕜} : A.submatrix e e ∈ unitary _ ↔ A ∈ unitary _ := by
  have h {X Y : Matrix κ' κ' 𝕜} : X.submatrix e e = Y.submatrix e e ↔ X = Y := (reindex e.symm e.symm).injective.eq_iff
  rw [Unitary.mem_iff, Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, ← submatrix_one_equiv e, h, h]
  rfl

theorem fam_iff {𝕜 : Type*} [RCLike 𝕜] {k b : ℕ} {P M : Matrix (Fin (k*b)) (Fin (k*b)) 𝕜} (hP : P = fun i j => if i = scalarShuffle k b j then 1 else 0) :
    (∃ B₁ B₂ B₃ : Matrix (Fin (k*b)) (Fin (k*b)) 𝕜, Sp (·.1 / b) B₁ ∧ Sp (·.1 / k) B₂ ∧ Sp (·.1 / b) B₃ ∧
      B₁ ∈ unitary _ ∧ B₂ ∈ unitary _ ∧ B₃ ∈ unitary _ ∧ M = B₃ * Pᴴ * B₂ * P * B₁) ↔ M.submatrix finProdFinEquiv finProdFinEquiv ∈ Fam 𝕜 (Fin k) (Fin b) := by
  let e : Fin k × Fin b ≃ Fin (k*b) := finProdFinEquiv
  let σ := scalarShuffle k b
  have he x : (e x).1 / b = x.1 := by simp [e, Nat.add_mul_div_left, x.2.pos]
  have hc (y : Fin (b * k)) : (cast (congrArg Fin (Nat.mul_comm b k)) y).1 = y := by grind
  have hg x : (e.trans σ x).1 / k = x.2 := by
    simp [e, σ, scalarShuffle, hc, Nat.add_mul_div_left, x.1.pos]
  have a (h : Fin k × Fin b ≃ Fin (k*b)) {α β : Type} (l : Fin (k*b) → α) (f : Fin k × Fin b → β) (H : ∀ x y, l (h x) = l (h y) ↔ f x = f y) (B : Matrix (Fin (k*b)) (Fin (k*b)) 𝕜) :
      (∀ i j, l i ≠ l j → B i j = 0) ↔ Sp f (B.submatrix h h) := by
    rw [h.surjective.forall₂]; simp [Sp, H]
  have a1 := a e (·.1 / b) Prod.fst fun x y => by simp only [he, Fin.ext_iff]
  refine (reindex e.symm e.symm).exists_congr fun B₁ => (reindex (e.trans σ).symm (e.trans σ).symm).exists_congr fun B₂ => (reindex e.symm e.symm).exists_congr fun B₃ =>
    and_congr (a1 _) (and_congr (a (e.trans σ) (·.1 / k) Prod.snd (fun x y => by simp only [hg, Fin.ext_iff]) _) (and_congr (a1 _) (and_congr (unit_sub e).symm (and_congr (unit_sub (e.trans σ)).symm (and_congr (unit_sub e).symm ?_)))))
  have hP i j : P i j = _ := congr($hP i j)
  have hP : Pᴴ * B₂ * P = B₂.submatrix σ σ := by ext; simp [mul_apply, hP, σ]
  rw [Matrix.mul_assoc _ Pᴴ, Matrix.mul_assoc _ (Pᴴ * _), hP, ← (reindex e.symm e.symm).injective.eq_iff]
  simp [← submatrix_mul_equiv _ _ _ e]
  rfl
end GS
