module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import GS.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Geometry in the prescribed topology -/
noncomputable section
open Matrix
open scoped ContDiff Manifold
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n : ℕ} (b : ℕ) (τ : ℕ → ℕ) (b₁ b₂ : ℕ) (τ₁ τ₂ : ℕ → ℕ)

namespace GS.GlobalGeometry

/-- Complete physical blocks carrying the same label have identical entries. -/
def TiedEntries (A : GS.Mat n) :=
  ∀ i j i' j' : Fin n,
    i.val / b = j.val / b → i'.val / b = j'.val / b →
    τ (i.val / b) = τ (i'.val / b) →
    i.val % b = i'.val % b → j.val % b = j'.val % b → A i j = A i' j'

/-- An orthogonal block diagonal layer with complete within-layer sharing. -/
def SharedOrthogonalFactor (A : GS.Mat n) :=
  GS.BlockDiagonal b A ∧ GS.Orthogonal A ∧ TiedEntries b τ A

/-- The actual two-layer image; the carrier P may be singular. -/
def InSharedA2Orth (P X : GS.Mat n) :=
  ∃ L R, SharedOrthogonalFactor b₂ τ₂ L ∧ SharedOrthogonalFactor b₁ τ₁ R ∧
    X = GS.product2 L P R

end GS.GlobalGeometry

namespace GS.UnitarySharing

/-- Complete equal-size complex blocks tied by their layer labels. -/
def TiedEntries (A : GS.CMat n) :=
  ∀ i j i' j' : Fin n,
    i.val / b = j.val / b → i'.val / b = j'.val / b →
    τ (i.val / b) = τ (i'.val / b) →
    i.val % b = i'.val % b → j.val % b = j'.val % b → A i j = A i' j'

/-- A unitary layer subject to its physical block support and sharing. -/
def SharedUnitaryFactor (A : GS.CMat n) :=
  GS.UnitaryGeometry.CSupported (fun i => i.val / b) A ∧ GS.Unitary A ∧ TiedEntries b τ A

/-- The actual shared two-layer unitary image. -/
def InSharedA2Unitary (P X : GS.CMat n) :=
  ∃ L R, SharedUnitaryFactor b₂ τ₂ L ∧ SharedUnitaryFactor b₁ τ₁ R ∧
    X = GS.UnitaryGeometry.product2 L P R

end GS.UnitarySharing

namespace GSPalomar

open GS GS.UnitaryGeometry

local notation:max "𝓘ᵣ" E:max => modelWithCornersSelf ℝ E

/-- A finite-dimensional atlas on the given matrix subtype, an injective
inclusion differential with exactly the prescribed tangent image, a jointly
smooth orthogonal projector, a smooth whole-tangent-bundle retraction, and
smooth gradient sections for every smooth ambient loss. The topology of the
subtype is fixed before the atlas is chosen. -/
def EmbeddedGeometry {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (pairing : A → A → ℝ) (S : Set A) (D : A → A → Prop) :=
  ∃ E : Type, ∃ normE : NormedAddCommGroup E, letI := normE
  ∃ spaceE : NormedSpace ℝ E, letI := spaceE
  FiniteDimensional ℝ E ∧
  ∃ cs : ChartedSpace E S, letI := cs
  ∃ hm : IsManifold 𝓘ᵣ E ⊤ S, letI := hm
  ContMDiff 𝓘ᵣ E 𝓘ᵣ A ⊤ (fun X : S => X.val) ∧
  (∀ X : S, Function.Injective (mfderiv 𝓘ᵣ E 𝓘ᵣ A
    (fun Y : S => Y.val) X)) ∧
  (∀ (X : S) (Z : A), D X.val Z ↔ ∃ v : E,
    mfderiv 𝓘ᵣ E 𝓘ᵣ A (fun Y : S => Y.val) X v = Z) ∧
  (∃ π : S × A → A,
    ContMDiff ((𝓘ᵣ E).prod 𝓘ᵣ A) 𝓘ᵣ A ⊤ π ∧
    ∀ (X : S) (Z : A), D X.val (π (X, Z)) ∧
      ∀ Y : A, D X.val Y → pairing (Z - π (X, Z)) Y = 0) ∧
  (∃ R : TangentBundle 𝓘ᵣ E S → S,
    ContMDiff (𝓘ᵣ E).tangent 𝓘ᵣ E ⊤ R ∧
    (∀ X : S, R ⟨X, 0⟩ = X) ∧
    ∀ X : S, mfderiv 𝓘ᵣ E 𝓘ᵣ E
      (fun v : E => R ⟨X, v⟩) 0 = ContinuousLinearMap.id ℝ E) ∧
  (∀ f : A → ℝ, ContDiff ℝ ∞ f → ∃ g : S → E,
    ContMDiff 𝓘ᵣ E (𝓘ᵣ E).tangent ∞
      (fun X : S => (⟨X, g X⟩ : TangentBundle 𝓘ᵣ E S)) ∧
    ∀ (X : S) (v : E),
      pairing (mfderiv 𝓘ᵣ E 𝓘ᵣ A (fun Y : S => Y.val) X (g X))
        (mfderiv 𝓘ᵣ E 𝓘ᵣ A (fun Y : S => Y.val) X v) =
      mfderiv 𝓘ᵣ E 𝓘ᵣ ℝ (fun Y : S => f Y.val) X v)

/-- Exact real tangent directions with the prescribed layer supports and ties. -/
def RealDirections (X Z : Mat n) :=
  ∃ C Ω : Mat n,
    (BlockDiagonal b₂ C ∧ Cᵀ = -C ∧ GS.GlobalGeometry.TiedEntries b₂ τ₂ C) ∧
    (BlockDiagonal b₁ Ω ∧ Ωᵀ = -Ω ∧ GS.GlobalGeometry.TiedEntries b₁ τ₁ Ω) ∧
    Z = C * X + X * Ω

/-- Exact real tangent directions in the unitary case; phases are retained. -/
def ComplexDirections (X Z : CMat n) :=
  ∃ C Ω : CMat n,
    (CBlockDiagonal b₂ C ∧ Cᴴ = -C ∧ GS.UnitarySharing.TiedEntries b₂ τ₂ C) ∧
    (CBlockDiagonal b₁ Ω ∧ Ωᴴ = -Ω ∧ GS.UnitarySharing.TiedEntries b₁ τ₁ Ω) ∧
    Z = C * X + X * Ω

end GSPalomar
