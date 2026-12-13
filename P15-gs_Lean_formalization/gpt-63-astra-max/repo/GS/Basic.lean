module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Common matrix language

We use the same proofs over the two fields. On real matrices conjugate
transpose is definitionally transpose. `IsU` spells out the two equations
of mathlib's `unitary` so they can be projected directly. -/

noncomputable section
open Matrix
namespace GS

abbrev M (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

section
variable {ι : Type*}

def Orthogonal [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) := Aᵀ * A = 1 ∧ A * Aᵀ = 1

/-- Exact zero pattern: entries connecting different block labels vanish. -/
def Supported (block : ι → ℕ) (A : Matrix ι ι ℝ) :=
  ∀ i j, block i ≠ block j → A i j = 0

/-- Consecutive, equal-size blocks, with the zero-based convention of the paper. -/
def BlockDiagonal (b : ℕ) (A : Mat n) :=
  Supported (fun i => i.val / b) A

/-- Block sizes used in theorem statements are nonzero and divide the dimension. -/
structure BlockSpec (n : ℕ) where
  size : ℕ
  count : ℕ
  size_pos : 0 < size
  dimension : count * size = n

/-- The permutation matrix convention is P e_j = e_(sigma j). -/
def permMatrix [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  fun i j => if i = σ j then 1 else 0

end

variable (b₁ b₂ b₃ b₄ : ℕ)

section
variable (B₄ P₃ B₃ P₂ B₂ P₁ P B₁ : Mat n)

/-- A concrete two-factor matrix expression. -/
def product2 : Mat n := B₂ * P * B₁

def product3 : Mat n := B₃ * P₂ * B₂ * P₁ * B₁

def product4 : Mat n :=
  B₄ * P₃ * B₃ * P₂ * B₂ * P₁ * B₁

end

section
variable (P P₁ P₂ P₃ A : Mat n)

def InA2 :=
  ∃ B₁ B₂, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ A = product2 B₂ P B₁

def InA2Orth :=
  ∃ B₁ B₂, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧
    Orthogonal B₁ ∧ Orthogonal B₂ ∧ A = product2 B₂ P B₁

def InA3 :=
  ∃ B₁ B₂ B₃, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ BlockDiagonal b₃ B₃ ∧
    A = product3 B₃ P₂ B₂ P₁ B₁

def InA3Orth :=
  ∃ B₁ B₂ B₃, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ BlockDiagonal b₃ B₃ ∧
    Orthogonal B₁ ∧ Orthogonal B₂ ∧ Orthogonal B₃ ∧ A = product3 B₃ P₂ B₂ P₁ B₁

def InA4 :=
  ∃ B₁ B₂ B₃ B₄, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧
    BlockDiagonal b₃ B₃ ∧ BlockDiagonal b₄ B₄ ∧ A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁

def InA4Orth :=
  ∃ B₁ B₂ B₃ B₄, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧
    BlockDiagonal b₃ B₃ ∧ BlockDiagonal b₄ B₄ ∧
    Orthogonal B₁ ∧ Orthogonal B₂ ∧ Orthogonal B₃ ∧ Orthogonal B₄ ∧
    A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁

end

abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def Unitary (A : CMat n) := Aᴴ*A=1 ∧ A*Aᴴ=1

def scalarShuffle (k b : ℕ) : Equiv.Perm (Fin (k*b)) :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin k) (Fin b))).trans
    (finProdFinEquiv.trans (Equiv.cast (congrArg Fin (Nat.mul_comm b k))))

def localFamily (q : ℕ) : Set (Mat (q*2)) :=
  let P := permMatrix (scalarShuffle q 2)
  {M | InA3Orth 2 q 2 P Pᵀ M}

def basePoint {q : ℕ} (Q₀ : Mat q) : Mat (q*2) := fun i j =>
  let ri : Fin q × Fin 2 := finProdFinEquiv.symm i
  let rj : Fin q × Fin 2 := finProdFinEquiv.symm j
  Q₀ ri.1 rj.1 * (1 : Mat 2) ri.2 rj.2

def EuclideanAtSubset {X : Type*} [TopologicalSpace X] (S : Set X) (x : X) :=
  x ∈ S ∧ ∃ (U : Set X), IsOpen U ∧ x ∈ U ∧
    ∃ (d : ℕ) (V : Set (EuclideanSpace ℝ (Fin d))), IsOpen V ∧
      Nonempty (↥(S ∩ U) ≃ₜ ↥V)

namespace UnitaryGeometry

def CSupported (block : Fin n → ℕ) (A : CMat n) :=
  ∀ i j, block i ≠ block j → A i j = 0

def cPermMatrix (σ : Equiv.Perm (Fin n)) : CMat n :=
  fun i j => if i = σ j then 1 else 0

def CBlockDiagonal (b : ℕ) (A : CMat n) :=
  CSupported (fun i => i.val / b) A

section
variable (B₄ P₃ B₃ P₂ B₂ P₁ P B₁ : CMat n)

def product2 : CMat n := B₂ * P * B₁

def product3 : CMat n :=
  B₃ * P₂ * B₂ * P₁ * B₁

def product4 : CMat n :=
  B₄ * P₃ * B₃ * P₂ * B₂ * P₁ * B₁
end

variable (P P₁ P₂ P₃ A : CMat n)

def CInA2 :=
  ∃ B₁ B₂, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧
    A = product2 B₂ P B₁

def CInA2Unitary :=
  ∃ B₁ B₂, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧
    Unitary B₁ ∧ Unitary B₂ ∧ A = product2 B₂ P B₁

def CInA3 :=
  ∃ B₁ B₂ B₃, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧
    CBlockDiagonal b₃ B₃ ∧ A = product3 B₃ P₂ B₂ P₁ B₁

def CInA3Unitary :=
  ∃ B₁ B₂ B₃, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧
    CBlockDiagonal b₃ B₃ ∧ Unitary B₁ ∧ Unitary B₂ ∧ Unitary B₃ ∧
    A = product3 B₃ P₂ B₂ P₁ B₁

def CInA4 :=
  ∃ B₁ B₂ B₃ B₄, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧
    CBlockDiagonal b₃ B₃ ∧ CBlockDiagonal b₄ B₄ ∧
    A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁

def CInA4Unitary :=
  ∃ B₁ B₂ B₃ B₄, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧
    CBlockDiagonal b₃ B₃ ∧ CBlockDiagonal b₄ B₄ ∧
    Unitary B₁ ∧ Unitary B₂ ∧ Unitary B₃ ∧ Unitary B₄ ∧
    A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁

end UnitaryGeometry

variable {K ι : Type} [RCLike K]

def Supp (b : ι → ℕ) (A : Matrix ι ι K) := ∀ i j, b i ≠ b j → A i j = 0

theorem Supp.adj {b : ι → ℕ} {A : Matrix ι ι K} (h : Supp b A) : Supp b Aᴴ :=
  fun i j e => by simp [h j i e.symm]

theorem Supp.mul [Fintype ι] {b : ι → ℕ} {A B : Matrix ι ι K}
    (h : Supp b A) (k : Supp b B) : Supp b (A * B) := by
  intro i j e
  apply Finset.sum_eq_zero
  grind [Supp]

section
variable {R : Type} [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

def IsU (A : Matrix ι ι R) := Aᴴ * A = 1 ∧ A * Aᴴ = 1

theorem IsU.of [IsStablyFiniteRing R] (h : Aᴴ * A = 1) : IsU A := ⟨h, mul_eq_one_comm.mp h⟩
theorem IsU.one : IsU (1 : Matrix ι ι R) := (unitary _).one_mem
theorem IsU.adj (h : IsU A) : IsU Aᴴ := _root_.Unitary.star_mem h
theorem IsU.mul (h : IsU A) (k : IsU B) : IsU (A * B) := (unitary _).mul_mem h k
theorem IsU.unit (h : IsU A) : IsUnit A := _root_.Unitary.isUnit_coe (U := ⟨A,h⟩)
theorem IsU.cancel (h : IsU A) (B : Matrix ι ι R) : Aᴴ * (A * B) = B := by
  rw [← Matrix.mul_assoc, h.1, Matrix.one_mul]
theorem IsU.cancel' (h : IsU A) (B : Matrix ι ι R) : A * (Aᴴ * B) = B := by
  simpa using h.adj.cancel B

end

section
variable [Fintype ι] [DecidableEq ι]

def perm (K : Type) [RCLike K] (σ : Equiv.Perm ι) : Matrix ι ι K :=
  fun i j => if i = σ j then 1 else 0

variable (σ : Equiv.Perm ι)
@[simp] theorem mul_perm (A : Matrix ι ι K) (i j) :
    (A * perm K σ) i j = A i (σ j) := by simp [mul_apply, perm]

@[simp] theorem perm_mul (A : Matrix ι ι K) (i j) :
    (perm K σ * A) i j = A (σ.symm i) j := by
  simp [mul_apply, perm, ← Equiv.symm_apply_eq]

omit [Fintype ι] in
@[simp] theorem perm_adj : (perm K σ)ᴴ = perm K σ.symm := by
  ext
  simp [perm, Equiv.eq_symm_apply, eq_comm]

theorem perm_u : IsU (perm K σ) :=
  .of (by ext; rw [mul_perm]; simp [perm, Matrix.one_apply, eq_comm])
end

abbrev BD (b : ℕ) (A : M K n) := Supp (fun i => i.val / b) A

/-- Common real/complex three-layer conclusion. -/
def Layers (a b c : ℕ) (P Q A : M K n) :=
  ∃ X Y Z, BD a X ∧ BD b Y ∧ BD c Z ∧ IsU X ∧ IsU Y ∧ IsU Z ∧ A = Z * Q * Y * P * X

theorem Layers.unit {a b c} {P Q A : M K n} (h : Layers a b c P Q A) (p : IsU P) (q : IsU Q) : IsU A := by
  grind [Layers,IsU.mul]

open LinearMap
set_option backward.isDefEq.respectTransparency false in
/-- Embed the image in the space of slots and split that embedding. -/
theorem factor {m : ℕ} {ι : Type} [Fintype ι] (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank ≤ Fintype.card ι ↔ ∃ L : Matrix (Fin m) ι ℝ, ∃ R : Matrix ι (Fin n) ℝ, A = L * R := by
  classical
  constructor
  · intro h
    let f := A.mulVecLin
    have h' : Module.finrank ℝ (range f) ≤ Module.finrank ℝ (ι → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card]; exact h
    obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp h'
    obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
    refine ⟨toMatrix' ((range f).subtype ∘ₗ g), toMatrix' (i ∘ₗ f.rangeRestrict), toLin'.injective ?_⟩
    rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', comp_assoc, ← comp_assoc _ i g, hg,
      id_comp, subtype_comp_rangeRestrict]
    rfl
  · rintro ⟨L, R, rfl⟩
    exact (rank_mul_le_left L R).trans (rank_le_card_width L)

end GS
