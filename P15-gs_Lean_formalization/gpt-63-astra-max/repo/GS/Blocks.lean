module
public import GS.Basic

@[expose] public section

/-! # The two views of a perfect shuffle

Use ring equivalences to calculate with matrices of blocks. The other view
exchanges the two tensor indices; it is exactly conjugation by the prescribed
permutation, including its dimension cast. -/
noncomputable section
open Matrix
namespace GS
variable {k b n : ℕ} {K : Type} [RCLike K]

abbrev Grid (K : Type) (k b : ℕ) := M (M K b) k

def view (e : Fin k × Fin b ≃ Fin n) : M K n ≃+* Grid K k b :=
  (reindexRingEquiv K e.symm).trans (compRingEquiv _ _ _).symm

abbrev blocks : M K (k*b) ≃+* Grid K k b := view finProdFinEquiv

def flipGrid : Grid K k b ≃+* Grid K b k :=
  ((compRingEquiv _ _ _).trans (reindexRingEquiv K (.prodComm _ _))).trans (compRingEquiv _ _ _).symm

@[simp] theorem view_apply (e : Fin k × Fin b ≃ Fin n) (A : M K n) (i j r s) :
    view e A i j r s = A (e (i,r)) (e (j,s)) := rfl

@[simp] theorem flip_apply (A : Grid K k b) (i j r s) : flipGrid A i j r s = A r s i j := rfl

theorem view_u (e : Fin k × Fin b ≃ Fin n) (A : M K n) : IsU (view e A) ↔ IsU A := by
  simp only [IsU, show (view e A)ᴴ = view e Aᴴ from rfl, ← map_mul,
    ← map_one (view e), (view e).injective.eq_iff]

theorem IsU.flip {A : Grid K k b} (h : IsU A) : IsU (flipGrid A) :=
  .of (by rw [show (flipGrid A)ᴴ = flipGrid Aᴴ from rfl, ← map_mul,h.1,map_one])

theorem diagonal_u {R : Type} [Ring R] [StarRing R] (d : Fin k → R) :
    IsU (diagonal d) ↔ ∀ i, d i ∈ unitary R := by
  simp only [IsU, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one,
    diagonal_injective.eq_iff, funext_iff, Pi.star_apply, Unitary.mem_iff, forall_and]

theorem flat_label (i : Fin k) (j : Fin b) :
    (finProdFinEquiv (i,j)).val / b = i.val := by
  change (j.val + b * i.val) / b = _
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, zero_add]

theorem view_diag (e : Fin k × Fin b ≃ Fin n)
    (he : ∀ i r, (e (i,r)).val / b = i.val) (A : M K n) : BD b A ↔ (view e A).IsDiag := by
  simp only [BD, Supp, e.surjective.forall, Prod.forall, he, ne_eq, Fin.val_inj,
    IsDiag, Pairwise, ← Matrix.ext_iff, view_apply, Matrix.zero_apply]
  grind

lemma bd_exists (e : Fin k × Fin b ≃ Fin n) (h : ∀ i r, (e (i,r)).val / b = i.val)
    (P : M K n → Prop) : (∃ A, BD b A ∧ P A) ↔ ∃ d, P ((view e).symm (diagonal d)) := by
  simp only [(view (K := K) e).symm.surjective.exists,view_diag e h,RingEquiv.apply_symm_apply]
  exact ⟨fun ⟨A,g,p⟩ => ⟨diag A,by rwa [g.diagonal_diag]⟩, fun ⟨d,p⟩ => ⟨_,isDiag_diagonal d,p⟩⟩

lemma view_ud (e : Fin k × Fin b ≃ Fin n) (d : Fin k → M K b) :
    IsU ((view e).symm (diagonal d)) ↔ ∀ i, IsU (d i) := by
  rw [← view_u e,RingEquiv.apply_symm_apply]; exact diagonal_u _

abbrev Shuffle (A : M K (k*b)) :=
  let P := perm K (scalarShuffle k b)
  Layers b k b P Pᴴ A

theorem shuffle_iff (A : M K (k*b)) : Shuffle A ↔
    ∃ (X : Fin k → M K b) (Y : Fin b → M K k) (Z : Fin k → M K b),
      (∀ i, IsU (X i)) ∧ (∀ i, IsU (Y i)) ∧ (∀ i, IsU (Z i)) ∧
      blocks A = diagonal Z * flipGrid (diagonal Y) * diagonal X := by
  let σ := scalarShuffle k b
  let e := (Equiv.prodComm (Fin b) (Fin k)).trans (finProdFinEquiv.trans σ)
  have he (i : Fin b) (j : Fin k) : (e (i,j)).val / k = i.val := by
    simp [e, σ, scalarShuffle, Equiv.cast_apply]
    rw [← Fin.cast_eq_cast (Nat.mul_comm b k), Fin.val_cast, flat_label]
  have hy (Y : M K (k*b)) : blocks ((perm K σ)ᴴ * Y * perm K σ) = flipGrid (view e Y) := by
    ext i j r s
    simp [blocks, e]
  have f (X Y Z : M K (k*b)) : A = Z * (perm K σ)ᴴ * Y * perm K σ * X ↔
      blocks A = blocks Z * flipGrid (view e Y) * blocks X := by
    rw [← hy,← map_mul,← map_mul,blocks.injective.eq_iff]
    simp [Matrix.mul_assoc]
  unfold σ at f
  simp only [Shuffle, Layers, exists_and_left, bd_exists e he, bd_exists _ flat_label, view_ud,
    f, blocks, RingEquiv.apply_symm_apply]
end GS
