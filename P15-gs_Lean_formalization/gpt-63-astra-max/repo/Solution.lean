module
public import GSChecked

@[expose] public section

/-! # Structured orthogonal and unitary matrices

The statements are the original scalar-coordinate formulations.
The algebra and manifold proofs work over either `RCLike` field.
-/
noncomputable section
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace GSPalomar

section
variable (n : ℕ) (s₁ s₂ s₃ : GS.BlockSpec n)

/-- Every orthogonal matrix in the two-layer class admits orthogonal layers. -/
theorem two_factor
    (σ : Equiv.Perm (Fin n)) (A : GS.Mat n) :
    GS.InA2 s₁.size s₂.size (GS.permMatrix σ) A ∧ GS.Orthogonal A ↔
      GS.InA2Orth s₁.size s₂.size (GS.permMatrix σ) A :=
  GS.two s₁.size s₂.size σ A

/-- The same equality holds for three layers and arbitrary fixed permutations. -/
theorem three_factor
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (A : GS.Mat n) :
    GS.InA3 s₁.size s₂.size s₃.size (GS.permMatrix σ₁) (GS.permMatrix σ₂) A ∧
      GS.Orthogonal A ↔
    GS.InA3Orth s₁.size s₂.size s₃.size (GS.permMatrix σ₁) (GS.permMatrix σ₂) A :=
  GS.three s₁.size s₂.size s₃.size σ₁ σ₂ A

/-- Four 2-by-2-block layers need not admit an orthogonal-layer realization. -/
theorem four_factor_counterexample :
    ∃ A : GS.Mat 6,
      GS.InA4 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P A ∧ GS.Orthogonal A ∧
      ¬ GS.InA4Orth 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P A :=
  GS.M4.counterexample ℝ

end

open GS GS.UnitaryGeometry
variable {n : ℕ} (b₁ b₂ b₃ : ℕ)

/-- Unrestricted two-layer unitary matrices admit unitary layers. -/
theorem unitary_two_factor
    (σ : Equiv.Perm (Fin n)) (A : CMat n) :
    CInA2 b₁ b₂ (cPermMatrix σ) A ∧ Unitary A ↔
      CInA2Unitary b₁ b₂ (cPermMatrix σ) A := GS.two b₁ b₂ σ A

/-- Unrestricted three-layer unitary matrices admit unitary layers. -/
theorem unitary_three_factor
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (A : CMat n) :
    CInA3 b₁ b₂ b₃ (cPermMatrix σ₁) (cPermMatrix σ₂) A ∧ Unitary A ↔
      CInA3Unitary b₁ b₂ b₃ (cPermMatrix σ₁) (cPermMatrix σ₂) A := GS.three b₁ b₂ b₃ σ₁ σ₂ A

/-- Allowing complex unitary layers does not remove the four-layer obstruction. -/
theorem unitary_four_factor_counterexample :
    ∃ A : CMat 6, let P : CMat 6 := fun i j => (GS.M4.P i j : ℂ)
      CInA4 2 2 2 2 P P P A ∧ Unitary A ∧ ¬CInA4Unitary 2 2 2 2 P P P A := GS.M4.counterexample ℂ

/-- The scalar (p,2,p) family fills the orthogonal group (including p=0). -/
theorem real_cs_exhaustion {p : ℕ} {A : Mat (2*p)} :
    InA3Orth p 2 p (permMatrix (scalarShuffle 2 p))
      (permMatrix (scalarShuffle 2 p))ᵀ A ↔ Orthogonal A := GS.cs (A := A)

/-- Complex cosine-sine decomposition gives the entire unitary group. -/
theorem unitary_cs_exhaustion {p : ℕ} {A : CMat (2*p)} :
    CInA3Unitary p 2 p (cPermMatrix (scalarShuffle 2 p))
      (cPermMatrix (scalarShuffle 2 p))ᴴ A ↔ Unitary A := GS.cs (A := A)

set_option backward.isDefEq.respectTransparency false in
/-- Exact cell-rank criterion, including singular matrices and empty cells. -/
theorem two_factor_rank_criterion
    (σ : Equiv.Perm (Fin n)) (A : GS.Mat n) :
    GS.InA2 b₁ b₂ (GS.permMatrix σ) A ↔
      ∀ a b : ℕ,
        (Matrix.of fun i j : Fin n =>
          if a = i.val / b₂ ∧ b = j.val / b₁ then A i j else 0).rank ≤
        Fintype.card {t : Fin n // a = (σ t).val / b₂ ∧ b = t.val / b₁} := by
  change InA2 b₁ b₂ (perm ℝ σ) A ↔ _
  simp_rw [factor]
  constructor
  · rintro ⟨R, L, hR, hL, rfl⟩ i j
    refine ⟨Matrix.of fun u t => L u (σ t), Matrix.of fun t => R t, ?_⟩
    ext u v
    simp only [of_apply, GS.product2, mul_apply (N := R), mul_perm]
    rw [mul_apply,Finset.ite_sum_zero]
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    all_goals simp only [Subtype.range_val_subtype,Subtype.forall,of_apply]; grind [BlockDiagonal, Supported]
  · intro h
    choose L R e using h
    let U (u t : Fin n) := if u.val / b₂ = (σ t).val / b₂ then L _ _ u ⟨t,rfl,rfl⟩ else 0
    let V (t v : Fin n) := if t.val / b₁ = v.val / b₁ then R _ _ ⟨t,rfl,rfl⟩ v else 0
    refine ⟨Matrix.of V, Matrix.of fun u t => U u (σ.symm t), fun i j h => ite_eq_right h, ?_, ?_⟩
    · intro i j h; simp [U, h]
    ext u v
    have he := congr($(e (u.val / b₂) (v.val / b₁)) u v)
    simp at he
    rw [he,mul_apply,GS.product2,mul_apply]
    simp only [mul_perm,of_apply,Equiv.symm_apply_apply]
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · simp only [Subtype.range_val_subtype,U,V]; grind
    · rintro ⟨t, a, b⟩; simp [U,V,a,b]; congr!

-- Positivity is part of the public signatures. The arguments only need divisibility.
section
variable (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ)
include hb₁ hb₂ hd₁ hd₂
set_option linter.unusedSectionVars false

/-- Smooth geometry of the actual orthogonal image, including arbitrary overlap,
complete within-layer sharing, and arbitrary fixed carriers. -/
theorem orthogonal_shared_geometry (P : Mat n) :
    EmbeddedGeometry (fun A B : Mat n => ∑ i, ∑ j, A i j * B i j)
      {X | GS.GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ P X}
      (RealDirections b₁ b₂ τ₁ τ₂) := by
  simpa only [fr] using! shared hd₁ hd₂ τ₁ τ₂ P

/-- The same real differential geometry for shared unitary layers, with the
full continuous stabilizer allowed. No special-unitary restriction is imposed. -/
theorem unitary_shared_geometry (P : CMat n) :
    EmbeddedGeometry (fun A B : CMat n =>
      ∑ i, ∑ j, ((A i j).re * (B i j).re + (A i j).im * (B i j).im))
      {X | GS.UnitarySharing.InSharedA2Unitary b₁ b₂ τ₁ τ₂ P X}
      (ComplexDirections b₁ b₂ τ₁ τ₂) := by
  simpa [frob_eq,RCLike.star_def,RCLike.mul_re,-exists_and_left] using! shared hd₁ hd₂ τ₁ τ₂ P

/-- With no off-diagonal overlap, the explicit shared block exponentials stay
in the actual image and have normal ambient acceleration and constant speed.
The normality test ranges over the entire tangent image given above. -/
theorem orthogonal_shared_block_geodesic (σ : Equiv.Perm (Fin n))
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
        (∑ i, ∑ j, (C i j)^2) + (∑ i, ∑ j, (Ω i j)^2) := by
  intro γ t
  let P := perm ℝ σ
  let V := C * P + P * Ω
  let A := L * NormedSpace.exp (t • C)
  let B := NormedSpace.exp (t • Ω) * R
  have a : Factor b₂ τ₂ A := Factor.mul hd₂ hL (Gen.expFactor hd₂ hC t)
  have b : Factor b₁ τ₁ B := Factor.mul hd₁ (Gen.expFactor hd₁ hΩ t) hR
  refine ⟨⟨A,B,a,b,rfl⟩,(flow C Ω L R P t).differentiableAt.hasDerivAt,?_⟩
  erw [funext fun s => (flow C Ω L R P s).deriv]
  have da := flow C Ω L R V t
  refine ⟨da.differentiableAt.hasDerivAt,?_,?_⟩
  · rintro _ ⟨D,T,⟨d,hd,_⟩,⟨u,ht,_⟩,rfl⟩
    erw [da.deriv,← fr]
    have e : D * γ t + γ t * T = A * (Aᴴ * D * A * P + P * (B * T * Bᴴ)) * B := by
      change D * (A * P * B) + A * P * B * T = _
      simp only [mul_add,add_mul,Matrix.mul_assoc,a.2.1.cancel',b.2.1.1,mul_one]
    rw [e, frob_mul a.2.1 b.2.1]
    apply acceleration hno hC.1 hC.2.1 hΩ.1 hΩ.2.1
    · exact (a.1.adj.mul d).mul a.1
    · exact (b.1.mul u).mul b.1.adj
    · simp [hd,Matrix.mul_assoc]
    · simp [ht,Matrix.mul_assoc]
  · simp only [pow_two,← fr]
    rw [frob_mul a.2.1 b.2.1]
    exact GS.pairing hno hC.1 hC.2.1 hΩ.1 hΩ.2.1 hC.1 hΩ.1

end

/-- A rank-one determinantal singularity survives any Euclidean factor. -/
theorem rank_one_cone_singularity (d e : ℕ) (hd : 2 ≤ d) :
    ¬ EuclideanAtSubset
      {p : (Fin e → ℝ) × Matrix (Fin 2) (Fin d) ℝ | p.2.rank ≤ 1} (0, 0) := by
  exact cone (k := d-2) (.ofFinrankEq (by simp [Axis.Plane,Module.finrank_prod]; omega)) e

/-- Every all-nonzero orthogonal base gives a genuine topological singularity. -/
theorem real_three_factor_singularity {q : ℕ} (hq : 3 ≤ q)
    (Q : Mat q) (hQ : Orthogonal Q) (hne : ∀ i j, Q i j ≠ 0) :
    ¬ EuclideanAtSubset (localFamily q) (basePoint Q) :=
  (real_collision hq (Q := Q) hQ hne).2

/-- There is a singular point for every q≥3, with no conditional base assumption. -/
theorem real_singular_point (q : ℕ) (hq : 3 ≤ q) :
    ∃ A : Mat (q*2), A ∈ localFamily q ∧ ¬ EuclideanAtSubset (localFamily q) A := by
  obtain ⟨Q,u,h⟩ := reflection ℝ hq
  exact ⟨tensor Q,real_collision hq u h⟩

/-- The unitary topological result is restricted to odd q. -/
theorem unitary_singular_point (q : ℕ) (hq : 3 ≤ q) (hodd : Odd q) :
    let P := cPermMatrix (scalarShuffle q 2)
    let S : Set (CMat (q*2)) := {A | CInA3Unitary 2 q 2 P Pᴴ A}
    ∃ A : CMat (q*2), A ∈ S ∧ ¬ EuclideanAtSubset S A := by
  obtain ⟨Q,u,h⟩ := reflection ℂ hq
  exact ⟨tensor Q,complex_collision hq hodd u h⟩

end GSPalomar
