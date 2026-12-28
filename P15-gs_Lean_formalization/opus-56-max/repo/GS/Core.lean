import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Matrix Manifold ContDiff

namespace GS

section
variable {ι : Type*}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Orthogonal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) := Aᵀ * A = 1 ∧ A * Aᵀ = 1

/-- Exact zero pattern: entries connecting different block labels vanish. -/
def Supported (block : ι → ℕ) (A : Matrix ι ι ℝ) := ∀ i j, block i ≠ block j → A i j = 0

/-- Block sizes used in theorem statements are nonzero and divide the dimension. -/
structure BlockSpec (n : ℕ) where
  size : ℕ
  count : ℕ
  size_pos : 0 < size
  dimension : count * size = n

/-- The permutation matrix convention is P e_j = e_(sigma j). -/
def permMatrix [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℝ := fun i j => if i = σ j then 1 else 0
end

section
variable {n : ℕ} (B₄ P₃ B₃ P₂ B₂ P₁ P B₁ : Mat n)

def product2 : Mat n := B₂ * P * B₁
def product3 : Mat n := B₃ * P₂ * B₂ * P₁ * B₁
def product4 : Mat n := B₄ * P₃ * B₃ * P₂ * B₂ * P₁ * B₁
end

section
variable {n : ℕ} (b₁ b₂ b₃ b₄ b : ℕ) (P P₁ P₂ P₃ A : Mat n)

/-- Consecutive, equal-size blocks, with the zero-based convention of the paper. -/
def BlockDiagonal := Supported (fun i : Fin n => i.val / b) A

def InA2 := ∃ B₁ B₂, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ A = product2 B₂ P B₁
def InA2Orth := ∃ B₁ B₂, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ Orthogonal B₁ ∧ Orthogonal B₂ ∧ A = product2 B₂ P B₁
def InA3 := ∃ B₁ B₂ B₃, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ BlockDiagonal b₃ B₃ ∧ A = product3 B₃ P₂ B₂ P₁ B₁
def InA3Orth := ∃ B₁ B₂ B₃, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ BlockDiagonal b₃ B₃ ∧ Orthogonal B₁ ∧ Orthogonal B₂ ∧ Orthogonal B₃ ∧ A = product3 B₃ P₂ B₂ P₁ B₁
def InA4 := ∃ B₁ B₂ B₃ B₄, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ BlockDiagonal b₃ B₃ ∧ BlockDiagonal b₄ B₄ ∧ A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁
def InA4Orth := ∃ B₁ B₂ B₃ B₄, BlockDiagonal b₁ B₁ ∧ BlockDiagonal b₂ B₂ ∧ BlockDiagonal b₃ B₃ ∧ BlockDiagonal b₄ B₄ ∧ Orthogonal B₁ ∧ Orthogonal B₂ ∧ Orthogonal B₃ ∧ Orthogonal B₄ ∧ A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁
end

/-- The fixed perfect-shuffle permutation matrix, with column convention P e_j = e_(sigma j). -/
def M4.P : Mat 6 := !![1, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1]

abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def Unitary {n : ℕ} (A : CMat n) := Aᴴ * A = 1 ∧ A * Aᴴ = 1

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
  x ∈ S ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ d, ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ Nonempty (↥(S ∩ U) ≃ₜ V)

namespace UnitaryGeometry
section
variable {n : ℕ} (B₄ P₃ B₃ P₂ B₂ P₁ P B₁ : CMat n)

def product2 : CMat n := B₂ * P * B₁
def product3 : CMat n := B₃ * P₂ * B₂ * P₁ * B₁
def product4 : CMat n := B₄ * P₃ * B₃ * P₂ * B₂ * P₁ * B₁
end

variable {n : ℕ} (block : Fin n → ℕ) (b₁ b₂ b₃ b₄ b : ℕ) (P P₁ P₂ P₃ A : CMat n)

def CSupported := ∀ i j, block i ≠ block j → A i j = 0
def cPermMatrix (σ : Equiv.Perm (Fin n)) : CMat n := fun i j => if i = σ j then 1 else 0
def CBlockDiagonal := CSupported (fun i => i.val / b) A

def CInA2 := ∃ B₁ B₂, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧ A = product2 B₂ P B₁
def CInA2Unitary := ∃ B₁ B₂, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧ Unitary B₁ ∧ Unitary B₂ ∧ A = product2 B₂ P B₁
def CInA3 := ∃ B₁ B₂ B₃, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧ CBlockDiagonal b₃ B₃ ∧ A = product3 B₃ P₂ B₂ P₁ B₁
def CInA3Unitary := ∃ B₁ B₂ B₃, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧ CBlockDiagonal b₃ B₃ ∧ Unitary B₁ ∧ Unitary B₂ ∧ Unitary B₃ ∧ A = product3 B₃ P₂ B₂ P₁ B₁
def CInA4 := ∃ B₁ B₂ B₃ B₄, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧ CBlockDiagonal b₃ B₃ ∧ CBlockDiagonal b₄ B₄ ∧ A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁
def CInA4Unitary := ∃ B₁ B₂ B₃ B₄, CBlockDiagonal b₁ B₁ ∧ CBlockDiagonal b₂ B₂ ∧ CBlockDiagonal b₃ B₃ ∧ CBlockDiagonal b₄ B₄ ∧ Unitary B₁ ∧ Unitary B₂ ∧ Unitary B₃ ∧ Unitary B₄ ∧ A = product4 B₄ P₃ B₃ P₂ B₂ P₁ B₁
end UnitaryGeometry

namespace GlobalGeometry
variable {n : ℕ} (b₁ b₂ b : ℕ) (τ₁ τ₂ τ : ℕ → ℕ) (P X A : Mat n)

/-- Complete physical blocks carrying the same label have identical entries. -/
def TiedEntries := ∀ i j i' j' : Fin n, i.val / b = j.val / b → i'.val / b = j'.val / b →
    τ (i.val / b) = τ (i'.val / b) → i.val % b = i'.val % b → j.val % b = j'.val % b → A i j = A i' j'

/-- An orthogonal block diagonal layer with complete within-layer sharing. -/
def SharedOrthogonalFactor := BlockDiagonal b A ∧ Orthogonal A ∧ TiedEntries b τ A

/-- The actual two-layer image; the carrier P may be singular. -/
def InSharedA2Orth := ∃ L R, SharedOrthogonalFactor b₂ τ₂ L ∧ SharedOrthogonalFactor b₁ τ₁ R ∧ X = product2 L P R

/-- Exact real tangent directions with the prescribed layer supports and ties. -/
def _root_.GSPalomar.RealDirections (Z : Mat n) := ∃ C Ω : Mat n,
    (BlockDiagonal b₂ C ∧ Cᵀ = -C ∧ TiedEntries b₂ τ₂ C) ∧ (BlockDiagonal b₁ Ω ∧ Ωᵀ = -Ω ∧ TiedEntries b₁ τ₁ Ω) ∧ Z = C * X + X * Ω
end GlobalGeometry

namespace UnitarySharing
open UnitaryGeometry
variable {n : ℕ} (b₁ b₂ b : ℕ) (τ₁ τ₂ τ : ℕ → ℕ) (P X A : CMat n)

/-- Complete equal-size complex blocks tied by their layer labels. -/
def TiedEntries := ∀ i j i' j' : Fin n, i.val / b = j.val / b → i'.val / b = j'.val / b →
    τ (i.val / b) = τ (i'.val / b) → i.val % b = i'.val % b → j.val % b = j'.val % b → A i j = A i' j'

/-- A unitary layer subject to its physical block support and sharing. -/
def SharedUnitaryFactor := CSupported (fun i => i.val / b) A ∧ Unitary A ∧ TiedEntries b τ A

/-- The actual shared two-layer unitary image. -/
def InSharedA2Unitary := ∃ L R, SharedUnitaryFactor b₂ τ₂ L ∧ SharedUnitaryFactor b₁ τ₁ R ∧ X = UnitaryGeometry.product2 L P R

/-- Exact real tangent directions in the unitary case; phases are retained. -/
def _root_.GSPalomar.ComplexDirections (Z : CMat n) := ∃ C Ω : CMat n,
    (CBlockDiagonal b₂ C ∧ Cᴴ = -C ∧ TiedEntries b₂ τ₂ C) ∧ (CBlockDiagonal b₁ Ω ∧ Ωᴴ = -Ω ∧ TiedEntries b₁ τ₁ Ω) ∧ Z = C * X + X * Ω
end UnitarySharing

notation "𝓶" => modelWithCornersSelf ℝ

/-- A finite-dimensional atlas on the given matrix subtype, an injective
inclusion differential with exactly the prescribed tangent image, a jointly
smooth orthogonal projector, a smooth whole-tangent-bundle retraction, and
smooth gradient sections for every smooth ambient loss. The topology of the
subtype is fixed before the atlas is chosen. -/
def _root_.GSPalomar.EmbeddedGeometry {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (pairing : A → A → ℝ) (S : Set A) (D : A → A → Prop) :=
  ∃ E : Type, ∃ normE : NormedAddCommGroup E, letI := normE
  ∃ spaceE : NormedSpace ℝ E, letI := spaceE
  FiniteDimensional ℝ E ∧
  ∃ cs : ChartedSpace E S, letI := cs
  ∃ hm : IsManifold (𝓶 E) ⊤ S, letI := hm
  ContMDiff (𝓶 E) (𝓶 A) ⊤ (fun X : S => X.val) ∧
  (∀ X : S, Function.Injective (mfderiv (𝓶 E) (𝓶 A) (fun Y : S => Y.val) X)) ∧
  (∀ (X : S) Z, D X.val Z ↔ ∃ v : E, mfderiv (𝓶 E) (𝓶 A) (fun Y : S => Y.val) X v = Z) ∧
  (∃ π : S × A → A, ContMDiff ((𝓶 E).prod (𝓶 A)) (𝓶 A) ⊤ π ∧
    ∀ (X : S) Z, D X.val (π (X, Z)) ∧ ∀ Y, D X.val Y → pairing (Z - π (X, Z)) Y = 0) ∧
  (∃ R : TangentBundle (𝓶 E) S → S, ContMDiff (𝓶 E).tangent (𝓶 E) ⊤ R ∧
    (∀ X : S, R ⟨X, 0⟩ = X) ∧ ∀ X : S, mfderiv (𝓶 E) (𝓶 E) (fun v : E => R ⟨X, v⟩) 0 = .id ℝ E) ∧
  ∀ f : A → ℝ, ContDiff ℝ ∞ f → ∃ g : S → E,
    ContMDiff (𝓶 E) (𝓶 E).tangent ∞ (fun X : S => (⟨X, g X⟩ : TangentBundle (𝓶 E) S)) ∧
    ∀ (X : S) (v : E), pairing (mfderiv (𝓶 E) (𝓶 A) (fun Y : S => Y.val) X (g X)) (mfderiv (𝓶 E) (𝓶 A) (fun Y : S => Y.val) X v) =
      mfderiv (𝓶 E) (𝓶 ℝ) (fun Y : S => f Y.val) X v

end GS
