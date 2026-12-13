module

public import GSChecked

@[expose] public section

noncomputable section
set_option autoImplicit false
open Matrix
open scoped BigOperators Manifold ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace GSPalomar

open GS GS.UnitaryGeometry

theorem two_factor (n : ℕ) (s₁ s₂ : GS.BlockSpec n)
    (σ : Equiv.Perm (Fin n)) (A : GS.Mat n) :
    GS.InA2 s₁.size s₂.size (GS.permMatrix σ) A ∧ GS.Orthogonal A ↔
      GS.InA2Orth s₁.size s₂.size (GS.permMatrix σ) A := by
  have hp : GS.permMatrix σ = pMat σ := by ext i j; simp [GS.permMatrix, pMat]
  simpa only [InA2, InA2Orth, BlockDiagonal, Supported, GS.product2, Supp, isU_real_iff, hp] using
    GS.Factorization.twoFactor_RCLike (𝕜 := ℝ) s₁.size s₂.size σ A

theorem three_factor (n : ℕ) (s₁ s₂ s₃ : GS.BlockSpec n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (A : GS.Mat n) :
    GS.InA3 s₁.size s₂.size s₃.size (GS.permMatrix σ₁) (GS.permMatrix σ₂) A ∧
      GS.Orthogonal A ↔
    GS.InA3Orth s₁.size s₂.size s₃.size (GS.permMatrix σ₁) (GS.permMatrix σ₂) A := by
  have hp1 : GS.permMatrix σ₁ = pMat σ₁ := by ext i j; simp [GS.permMatrix, pMat]
  have hp2 : GS.permMatrix σ₂ = pMat σ₂ := by ext i j; simp [GS.permMatrix, pMat]
  simpa only [InA3, InA3Orth, BlockDiagonal, Supported, GS.product3, Supp, isU_real_iff, hp1, hp2] using
    GS.Factorization.threeFactor_RCLike (𝕜 := ℝ) s₁.size s₂.size s₃.size σ₁ σ₂ A

theorem four_factor_counterexample :
    ∃ A : GS.Mat 6,
      GS.InA4 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P A ∧ GS.Orthogonal A ∧
      ¬ GS.InA4Orth 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P A :=
  GS.Factorization.four_factor_counterexample

theorem unitary_two_factor {n : ℕ} (b₁ b₂ : ℕ)
    (σ : Equiv.Perm (Fin n)) (A : CMat n) :
    CInA2 b₁ b₂ (cPermMatrix σ) A ∧ Unitary A ↔
      CInA2Unitary b₁ b₂ (cPermMatrix σ) A := by
  have hp : cPermMatrix σ = pMat σ := by ext i j; simp [cPermMatrix, pMat]
  simpa only [CInA2, CInA2Unitary, CBlockDiagonal, CSupported, UnitaryGeometry.product2,
    Supp, Unitary, IsU, hp] using GS.Factorization.twoFactor_RCLike (𝕜 := ℂ) b₁ b₂ σ A

theorem unitary_three_factor {n : ℕ} (b₁ b₂ b₃ : ℕ)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (A : CMat n) :
    CInA3 b₁ b₂ b₃ (cPermMatrix σ₁) (cPermMatrix σ₂) A ∧ Unitary A ↔
      CInA3Unitary b₁ b₂ b₃ (cPermMatrix σ₁) (cPermMatrix σ₂) A := by
  have hp1 : cPermMatrix σ₁ = pMat σ₁ := by ext i j; simp [cPermMatrix, pMat]
  have hp2 : cPermMatrix σ₂ = pMat σ₂ := by ext i j; simp [cPermMatrix, pMat]
  simpa only [CInA3, CInA3Unitary, CBlockDiagonal, CSupported, UnitaryGeometry.product3,
    Supp, Unitary, IsU, hp1, hp2] using GS.Factorization.threeFactor_RCLike (𝕜 := ℂ) b₁ b₂ b₃ σ₁ σ₂ A

theorem unitary_four_factor_counterexample :
    ∃ A : CMat 6, let P : CMat 6 := fun i j => (GS.M4.P i j : ℂ)
      CInA4 2 2 2 2 P P P A ∧ Unitary A ∧ ¬CInA4Unitary 2 2 2 2 P P P A :=
  GS.Factorization.unitary_four_factor_counterexample

theorem real_cs_exhaustion {p : ℕ} {A : Mat (2*p)} :
    InA3Orth p 2 p (permMatrix (scalarShuffle 2 p))
      (permMatrix (scalarShuffle 2 p))ᵀ A ↔ Orthogonal A := by
  have hp : permMatrix (scalarShuffle 2 p) = pMat (scalarShuffle 2 p) := by
    ext i j; simp [permMatrix, pMat]
  simpa only [InA3Orth, BlockDiagonal, Supported, GS.product3, Supp, isU_real_iff, hp,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    GS.CosineSine.cs_exhaustion_RCLike (𝕜 := ℝ) (p := p) (A := A)

theorem unitary_cs_exhaustion {p : ℕ} {A : CMat (2*p)} :
    CInA3Unitary p 2 p (cPermMatrix (scalarShuffle 2 p))
      (cPermMatrix (scalarShuffle 2 p))ᴴ A ↔ Unitary A := by
  have hp : cPermMatrix (scalarShuffle 2 p) = pMat (scalarShuffle 2 p) := by
    ext i j; simp [cPermMatrix, pMat]
  simpa only [CInA3Unitary, CBlockDiagonal, CSupported, UnitaryGeometry.product3,
    Supp, Unitary, IsU, hp] using GS.CosineSine.cs_exhaustion_RCLike (𝕜 := ℂ) (p := p) (A := A)

theorem rank_one_cone_singularity (d e : ℕ) (hd : 2 ≤ d) :
    ¬ EuclideanAtSubset
      {p : (Fin e → ℝ) × Matrix (Fin 2) (Fin d) ℝ | p.2.rank ≤ 1} (0, 0) :=
  GS.SingularityCharts.not_euclidean_top_congr
    (congrArg (fun t => @instTopologicalSpaceProd (Fin e → ℝ) (Matrix (Fin 2) (Fin d) ℝ) _ t)
      (GS.SingularityModels.matrix_normed_top_eq_pi 2 d ℝ).symm)
    (GS.SphereObstruction.rank_one_cone_singularity_thm d e hd)

theorem real_three_factor_singularity {q : ℕ} (hq : 3 ≤ q)
    (Q : Mat q) (hQ : Orthogonal Q) (hne : ∀ i j, Q i j ≠ 0) :
    ¬ EuclideanAtSubset (localFamily q) (basePoint Q) :=
  GS.SingularityCharts.real_three_factor_singularity_thm hq Q hQ hne

theorem real_singular_point (q : ℕ) (hq : 3 ≤ q) :
    ∃ A : Mat (q*2), A ∈ localFamily q ∧ ¬ EuclideanAtSubset (localFamily q) A :=
  GS.SingularityCharts.real_singular_point_thm q hq

theorem unitary_singular_point (q : ℕ) (hq : 3 ≤ q) (hodd : Odd q) :
    let P := cPermMatrix (scalarShuffle q 2)
    let S : Set (CMat (q*2)) := {A | CInA3Unitary 2 q 2 P Pᴴ A}
    ∃ A : CMat (q*2), A ∈ S ∧ ¬ EuclideanAtSubset S A :=
  GS.SingularityCharts.unitary_singular_point_thm q hq hodd

theorem orthogonal_shared_geometry {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (P : Mat n) :
    EmbeddedGeometry (fun A B : Mat n => ∑ i, ∑ j, A i j * B i j)
      {X | GS.GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ P X}
      (RealDirections b₁ b₂ τ₁ τ₂) :=
  GS.SharedOrbit.orthogonal_shared_geometry_thm b₁ b₂ hb₁ hb₂ hd₁ hd₂ τ₁ τ₂ P

theorem unitary_shared_geometry {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (P : CMat n) :
    EmbeddedGeometry (fun A B : CMat n =>
      ∑ i, ∑ j, ((A i j).re * (B i j).re + (A i j).im * (B i j).im))
      {X | GS.UnitarySharing.InSharedA2Unitary b₁ b₂ τ₁ τ₂ P X}
      (ComplexDirections b₁ b₂ τ₁ τ₂) :=
  GS.SharedOrbit.unitary_shared_geometry_thm b₁ b₂ hb₁ hb₂ hd₁ hd₂ τ₁ τ₂ P

theorem two_factor_rank_criterion {n : ℕ} (b₁ b₂ : ℕ)
    (σ : Equiv.Perm (Fin n)) (A : GS.Mat n) :
    GS.InA2 b₁ b₂ (GS.permMatrix σ) A ↔
      ∀ a b : ℕ,
        (Matrix.of fun i j : Fin n =>
          if a = i.val / b₂ ∧ b = j.val / b₁ then A i j else 0).rank ≤
        Fintype.card {t : Fin n // a = (σ t).val / b₂ ∧ b = t.val / b₁} :=
  GS.CellRank.two_factor_rank_criterion b₁ b₂ σ A

theorem orthogonal_shared_block_geodesic {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (σ : Equiv.Perm (Fin n))
    (hno : Function.Injective (fun i : Fin n => (i.val / b₁, (σ i).val / b₂)))
    (L R C Ω : Mat n)
    (hL : GS.GlobalGeometry.SharedOrthogonalFactor b₂ τ₂ L)
    (hR : GS.GlobalGeometry.SharedOrthogonalFactor b₁ τ₁ R)
    (hC : BlockDiagonal b₂ C ∧ Cᵀ = -C ∧ GS.GlobalGeometry.TiedEntries b₂ τ₂ C)
    (hΩ : BlockDiagonal b₁ Ω ∧ Ωᵀ = -Ω ∧ GS.GlobalGeometry.TiedEntries b₁ τ₁ Ω) :
    let γ : ℝ → Mat n := fun t =>
      L * NormedSpace.exp (t • C) * permMatrix σ * (NormedSpace.exp (t • Ω) * R)
    ∀ t : ℝ,
      GS.GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ (permMatrix σ) (γ t) ∧
      HasDerivAt γ (deriv γ t) t ∧
      HasDerivAt (deriv γ) (deriv (deriv γ) t) t ∧
      (∀ Z : Mat n, RealDirections b₁ b₂ τ₁ τ₂ (γ t) Z →
        (∑ i, ∑ j, deriv (deriv γ) t i j * Z i j) = 0) ∧
      (∑ i, ∑ j, (deriv γ t i j)^2) =
        (∑ i, ∑ j, (C i j)^2) + (∑ i, ∑ j, (Ω i j)^2) :=
  GS.Geodesic.orthogonal_shared_block_geodesic b₁ b₂ hb₁ hb₂ hd₁ hd₂ τ₁ τ₂ σ hno L R C Ω hL hR hC hΩ

end GSPalomar
