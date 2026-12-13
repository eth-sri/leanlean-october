module

public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import HypoellipticAleksandrov.KineticAleksandrov.HormanderBridge
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Block coordinates on `PDE.Vec (n + n)`

The straightened truncation problem of Proposition 2.1 lives on the
spatial space `PDE.Vec (n + n)` of the pair `(Y, z)`, with `Y = y - γ_k(σ)` the straightened
diffused coordinate and `z` the transported coordinate.  This module records the literal
block-coordinate definitions: the two coordinate projections, the packing map, and the block
matrix `diag(A, ε I)`, together with their basic evaluations, the block quadratic form, and
the Loewner-order and positive-definiteness facts used to discharge the premises of the
Dirichlet solvability theorem (Lieberman, Theorem 5.14).  No new vector carrier is introduced.
-/

@[expose] public noncomputable section

open scoped MatrixOrder ContDiff Matrix

namespace HypoellipticAleksandrov.KineticAleksandrov

section
variable {n : ℕ}

/-- The first (diffused `Y`) block of a vector of `PDE.Vec (n + n)`. -/
def spatialY (x : PDE.Vec (n + n)) : PDE.Vec n :=
  fun i => x (Fin.castAdd n i)

/-- The second (transported `z`) block of a vector of `PDE.Vec (n + n)`. -/
def spatialZ (x : PDE.Vec (n + n)) : PDE.Vec n :=
  fun i => x (Fin.natAdd n i)

/-- Pack a diffused block `y` and a transported block `z` into `PDE.Vec (n + n)`. -/
def spatialPack (y z : PDE.Vec n) : PDE.Vec (n + n) :=
  Fin.append y z

/-- The block matrix `diag(A, ε I)` on `PDE.Vec (n + n)`. -/
def viscousBlockMatrix (A : PDE.Mat n) (ε : ℝ) :
    PDE.Mat (n + n) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 0 (ε • (1 : PDE.Mat n)))

end

section Coordinates

variable {n : ℕ}

@[simp] theorem spatialZ_apply x i :
    spatialZ x i = x (i.addNat n) := by
  rw [← Fin.natAdd_eq_addNat]
  rfl

section
variable (y z : PDE.Vec n)

@[simp] theorem spatialPack_castAdd i :
    spatialPack y z (Fin.castAdd n i) = y i :=
  Fin.append_left y z i

theorem spatialPack_natAdd i :
    spatialPack y z (Fin.natAdd n i) = z i :=
  Fin.append_right y z i

@[simp] theorem spatialPack_addNat i :
    spatialPack y z (i.addNat n) = z i := by
  rw [← Fin.natAdd_eq_addNat]
  exact spatialPack_natAdd y z i

@[simp] theorem spatialY_spatialPack : spatialY (spatialPack y z) = y := by
  funext i
  exact spatialPack_castAdd y z i

@[simp] theorem spatialZ_spatialPack : spatialZ (spatialPack y z) = z := by
  funext i
  exact spatialPack_natAdd y z i

end

@[simp] theorem spatialPack_spatialY_spatialZ (x : PDE.Vec (n + n)) :
    spatialPack (spatialY x) (spatialZ x) = x := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [spatialPack_castAdd]; rfl
  · simp

theorem spatialPack_add (y z y' z' : PDE.Vec n) :
    spatialPack (y + y') (z + z') = spatialPack y z + spatialPack y' z' := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [spatialPack_natAdd]

theorem spatialPack_smul (c : ℝ) (y z : PDE.Vec n) :
    spatialPack (c • y) (c • z) = c • spatialPack y z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [spatialPack_natAdd]

@[simp] theorem spatialPack_zero : spatialPack (0 : PDE.Vec n) 0 = 0 := by
  simpa using spatialPack_smul 0 (0 : PDE.Vec n) 0

/-- The Euclidean dot product splits along the block decomposition. -/
theorem vecDot_eq_spatial (x x' : PDE.Vec (n + n)) :
    PDE.vecDot x x' = PDE.vecDot (spatialY x) (spatialY x') +
      PDE.vecDot (spatialZ x) (spatialZ x') := by
  simp [PDE.vecDot, Fin.sum_univ_add, spatialY, spatialZ]

/-- The first block projection is smooth. -/
theorem contDiff_spatialY {m} :
    ContDiff ℝ m (spatialY : PDE.Vec (n + n) → PDE.Vec n) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (Fin.castAdd n i)

/-- The second block projection is smooth. -/
theorem contDiff_spatialZ {m} :
    ContDiff ℝ m (spatialZ : PDE.Vec (n + n) → PDE.Vec n) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (Fin.natAdd n i)

/-- Packing two smooth block maps is smooth. -/
theorem contDiff_spatialPack {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m} {f g : E → PDE.Vec n} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x => spatialPack (f x) (g x)) := by
  refine contDiff_pi.2 fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [spatialPack_castAdd]
    exact contDiff_pi.1 hf i
  · simp [spatialPack_natAdd]
    exact contDiff_pi.1 hg i

end Coordinates

section BlockMatrix

variable {n : ℕ}

section
variable (A : PDE.Mat n) (ε : ℝ) (i j : Fin n)

@[simp] theorem viscousBlockMatrix_castAdd_castAdd :
    viscousBlockMatrix A ε (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp only [viscousBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

theorem viscousBlockMatrix_castAdd_natAdd :
    viscousBlockMatrix A ε (Fin.castAdd n i) (Fin.natAdd n j) = 0 := by
  simp only [viscousBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

theorem viscousBlockMatrix_natAdd_castAdd :
    viscousBlockMatrix A ε (Fin.natAdd n i) (Fin.castAdd n j) = 0 := by
  simp only [viscousBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp] theorem viscousBlockMatrix_castAdd_addNat :
    viscousBlockMatrix A ε (Fin.castAdd n i) (j.addNat n) = 0 := by
  rw [← Fin.natAdd_eq_addNat]
  exact viscousBlockMatrix_castAdd_natAdd A ε i j

@[simp] theorem viscousBlockMatrix_addNat_castAdd :
    viscousBlockMatrix A ε (i.addNat n) (Fin.castAdd n j) = 0 := by
  rw [← Fin.natAdd_eq_addNat]
  exact viscousBlockMatrix_natAdd_castAdd A ε i j

@[simp] theorem viscousBlockMatrix_addNat_addNat :
    viscousBlockMatrix A ε (i.addNat n) (j.addNat n) = ε * (1 : PDE.Mat n) i j := by
  rw [← Fin.natAdd_eq_addNat, ← Fin.natAdd_eq_addNat]
  simp only [viscousBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
    smul_eq_mul]

end

/-- Entrywise extensionality for matrices on `Fin (n + n)` along the block decomposition. -/
theorem matrix_ext_blocks {M M' : PDE.Mat (n + n)}
    (h₁₁ : ∀ i j, M (Fin.castAdd n i) (Fin.castAdd n j) = M' (Fin.castAdd n i) (Fin.castAdd n j))
    (h₁₂ : ∀ i j, M (Fin.castAdd n i) (Fin.natAdd n j) = M' (Fin.castAdd n i) (Fin.natAdd n j))
    (h₂₁ : ∀ i j, M (Fin.natAdd n i) (Fin.castAdd n j) = M' (Fin.natAdd n i) (Fin.castAdd n j))
    (h₂₂ : ∀ i j, M (Fin.natAdd n i) (Fin.natAdd n j) = M' (Fin.natAdd n i) (Fin.natAdd n j)) :
    M = M' := by
  ext k l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · exact h₁₁ i j
  · exact h₁₂ i j
  · exact h₂₁ i j
  · exact h₂₂ i j

/-- The block quadratic form. -/
theorem vecDot_viscousBlockMatrix_mulVec (A : PDE.Mat n) ε x :
    PDE.vecDot x (viscousBlockMatrix A ε *ᵥ x) =
      PDE.vecDot (spatialY x) (A *ᵥ spatialY x) + ε * PDE.vecNormSq (spatialZ x) := by
  rw [(show viscousBlockMatrix A ε *ᵥ x = spatialPack (A *ᵥ spatialY x) (ε • spatialZ x) from by
      funext k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, spatialY]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]), vecDot_eq_spatial]
  simp [PDE.vecDot, PDE.vecNormSq, Finset.mul_sum, mul_left_comm]

theorem viscousBlockMatrix_sub (A A' : PDE.Mat n) ε ε' :
    viscousBlockMatrix A ε - viscousBlockMatrix A' ε' = viscousBlockMatrix (A - A') (ε - ε') := by
  refine matrix_ext_blocks ?_ ?_ ?_ ?_ <;> intro i j <;> simp [sub_mul]

theorem viscousBlockMatrix_smul_one c :
    viscousBlockMatrix (c • (1 : PDE.Mat n)) c = c • 1 := by
  refine matrix_ext_blocks ?_ ?_ ?_ ?_ <;> intro i j
  · simp [Matrix.one_apply, Fin.castAdd_inj]
  · simp only [viscousBlockMatrix_castAdd_natAdd, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    grind
  · simp only [viscousBlockMatrix_natAdd_castAdd, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    grind
  · simp [Matrix.one_apply]

section
variable {A : PDE.Mat n}

theorem viscousBlockMatrix_isSymm (hA : A.IsSymm) ε :
    (viscousBlockMatrix A ε).IsSymm := by
  ext k l
  rw [Matrix.transpose_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · simp [hA.apply]
  · simp
  · simp
  · simp [Matrix.one_apply, eq_comm]

theorem viscousBlockMatrix_posSemidef (hA : A.PosSemidef) {ε}
    (hε : 0 ≤ ε) : (viscousBlockMatrix A ε).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · exact viscousBlockMatrix_isSymm hA.isHermitian.isSymm ε
  · have hA' := hA.dotProduct_mulVec_nonneg (spatialY x)
    simp only [star_trivial] at hA' ⊢
    change 0 ≤ PDE.vecDot x (viscousBlockMatrix A ε *ᵥ x)
    rw [vecDot_viscousBlockMatrix_mulVec A ε x]
    exact add_nonneg hA' (mul_nonneg hε (PDE.vecNormSq_nonneg (spatialZ x)))

theorem viscousBlockMatrix_posDef (hA : A.PosDef) {ε}
    (hε : 0 < ε) : (viscousBlockMatrix A ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · exact viscousBlockMatrix_isSymm hA.1.isSymm ε
  · change 0 < PDE.vecDot x (viscousBlockMatrix A ε *ᵥ x)
    rw [vecDot_viscousBlockMatrix_mulVec A ε x]
    by_cases hy : spatialY x = 0
    · have hz : spatialZ x ≠ 0 := by
        intro hz
        apply hx
        rw [← spatialPack_spatialY_spatialZ x, hy, hz]
        simp
      rw [hy]
      simp [Matrix.mulVec_zero, PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      refine mul_pos hε ?_
      rcases (PDE.vecNormSq_nonneg (spatialZ x)).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        apply hz
        funext i
        have := PDE.sq_apply_le_vecNormSq (spatialZ x) i
        rw [← h'] at this
        simpa using this
    · exact add_pos_of_pos_of_nonneg (hA.2 hy) (mul_nonneg hε.le (PDE.vecNormSq_nonneg (spatialZ x)))

end

/-- `c • 1 ≤ d • 1` for `c ≤ d`, in the Loewner order. -/
theorem smul_one_le_smul_one {m} {c d : ℝ} (h : c ≤ d) :
    c • 1 ≤ d • (1 : PDE.Mat m) := by gcongr

/-- The block matrix is monotone in both blocks for the Loewner order. -/
theorem viscousBlockMatrix_mono {A A' : PDE.Mat n} {ε ε'} (hA : A ≤ A') (hε : ε ≤ ε') :
    viscousBlockMatrix A ε ≤ viscousBlockMatrix A' ε' := by
  rw [Matrix.le_iff, viscousBlockMatrix_sub]
  exact viscousBlockMatrix_posSemidef (Matrix.le_iff.1 hA) (sub_nonneg.2 hε)

end BlockMatrix

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Straightened viscous coefficients for the truncation problem

For a smooth curve `g = γ_k` and a viscosity `ε`, the change of variable `Y = y - g(σ)` turns
the viscous transported operator `∂σ + B : D_y² + b(y) · ∇_z + ε Δ_z` into the scalar backward
operator on `(σ, (Y, z))` with block diffusion `diag(B(σ, g + Y, z), ε I)` and drift
`(-g'(σ), b(g(σ) + Y))`.  This module defines that coefficient and drift and proves the
premises of the classical smooth-data Dirichlet solvability theorem (Lieberman, Theorem 5.14)
`exists_isClassicalBackwardDirichletSolution_openEllipsoid_uniqueOn_of_lieberman` for them:
smoothness, pointwise symmetry, the Loewner bounds `min(lam, ε) ≤ · ≤ max(Lam, ε)`, and
smoothness of the (possibly unbounded) drift.  That theorem is not used in this file.
-/

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder ContDiff

namespace HypoellipticAleksandrov.KineticAleksandrov

section
variable {n : ℕ}

/-- The straightened block coefficient `diag(B(σ, g(σ) + Y, z), ε I)` on `(Y, z)`. -/
def straightenedCoefficient (B : FullKineticCoefficient n)
    (g : ℝ → PDE.Vec n) (ε : ℝ) : CoefficientField (n + n) :=
  fun s x => viscousBlockMatrix (B s (g s + spatialY x) (spatialZ x)) ε

/-- The straightened drift `(-g'(σ), b(g(σ) + Y))` on `(Y, z)`. -/
def straightenedDrift (b : PDE.Vec n → PDE.Vec n)
    (g : ℝ → PDE.Vec n) : ℝ → PDE.Vec (n + n) → PDE.Vec (n + n) :=
  fun s x => spatialPack (-deriv g s) (b (g s + spatialY x))

end

theorem straightenedCoefficient_apply {n : ℕ} (B : FullKineticCoefficient n) g
    ε s x :
    straightenedCoefficient B g ε s x =
      viscousBlockMatrix (B s (g s + spatialY x) (spatialZ x)) ε :=
  rfl

section Premises

variable {n : ℕ} {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}

/-- The straightened coefficient is a smooth coefficient field. -/
theorem isSmoothCoefficient_straightenedCoefficient
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    {g} (hg : ContDiff ℝ (⊤ : ℕ∞) g) ε :
    IsSmoothCoefficient (straightenedCoefficient B g ε) := by
  refine contDiff_pi.2 fun k => contDiff_pi.2 fun l => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · simp [coefficientAt, straightenedCoefficient_apply, viscousBlockMatrix_castAdd_castAdd]
    exact (hB_smooth i j).comp (contDiff_fst.prodMk
      (((hg.comp contDiff_fst).add (contDiff_spatialY.comp contDiff_snd)).prodMk
        (contDiff_spatialZ.comp contDiff_snd)))
  all_goals simp [coefficientAt, straightenedCoefficient_apply,
              viscousBlockMatrix_castAdd_addNat,
              viscousBlockMatrix_addNat_castAdd,
              viscousBlockMatrix_addNat_addNat, Fin.natAdd_eq_addNat]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- The straightened coefficient is pointwise symmetric. -/
theorem isSymm_straightenedCoefficient
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    g ε s x :
    (straightenedCoefficient B g ε s x).IsSymm :=
  viscousBlockMatrix_isSymm (hB_symm s _ _) ε

section
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
include hB_ell

/-- Lower Loewner bound `min(lam, ε) ≤ diag(B, ε I)`. -/
theorem straightenedCoefficient_lower
    g ε s x :
    min lam ε • 1 ≤ straightenedCoefficient B g ε s x := by
  rw [← viscousBlockMatrix_smul_one]
  exact viscousBlockMatrix_mono
    ((smul_one_le_smul_one (min_le_left lam ε)).trans (hB_ell s _ _).1) (min_le_right lam ε)

/-- Upper Loewner bound `diag(B, ε I) ≤ max(Lam, ε)`. -/
theorem straightenedCoefficient_upper
    g ε s x :
    straightenedCoefficient B g ε s x ≤ max Lam ε • 1 := by
  rw [← viscousBlockMatrix_smul_one]
  exact viscousBlockMatrix_mono
    ((hB_ell s _ _).2.trans (smul_one_le_smul_one (le_max_left Lam ε))) (le_max_right Lam ε)

end

/-- The straightened drift is smooth; no growth bound on `b` is needed. -/
theorem contDiff_straightenedDrift (hb_smooth : IsSmoothDrift b)
    {g} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : TimeVelocity (n + n) => straightenedDrift b g q.1 q.2) := by
  refine contDiff_spatialPack ((contDiff_infty_iff_deriv.mp hg).2.comp contDiff_fst).neg ?_
  exact hb_smooth.comp ((hg.comp contDiff_fst).add (contDiff_spatialY.comp contDiff_snd))

end Premises

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Geometry of the straightened truncation

The truncated straightened domain is the open ellipsoid
`{(Y, z) : |Y|² / r² + |z|² / R² < 1}` of `PDE.Vec (n + n)`, written through the literal
block matrix `diag(r⁻² I, R⁻² I)` and the existing `openEllipsoid`.  This module proves the
block interpretation of that ellipsoid together with positive definiteness of its matrix,
the smoothness and compact support of the transformed terminal datum
`x ↦ F (g(τ) + Y, z)`, and the fact that every compactly supported datum lies in all
sufficiently large truncation ellipsoids.  Together with the coefficient discharge of
`StraightenedCoefficients` this verifies every premise of the smooth-data Dirichlet solvability
theorem (Lieberman, Theorem 5.14) for the straightened problem.
-/

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped MatrixOrder ContDiff Matrix

namespace HypoellipticAleksandrov.KineticAleksandrov

/-- The matrix `diag(r⁻² I, R⁻² I)` of the straightened truncation ellipsoid. -/
def straightenedEllipsoidMatrix (n : ℕ) (r R : ℝ) : PDE.Mat (n + n) :=
  viscousBlockMatrix ((r ^ 2)⁻¹ • (1 : PDE.Mat n)) ((R ^ 2)⁻¹)

/-- Block form of the quadratic form of the ellipsoid matrix. -/
theorem vecDot_straightenedEllipsoidMatrix_mulVec n r R x :
    PDE.vecDot x (straightenedEllipsoidMatrix n r R *ᵥ x) =
      PDE.vecNormSq (spatialY x) / r ^ 2 + PDE.vecNormSq (spatialZ x) / R ^ 2 := by
  rw [straightenedEllipsoidMatrix, vecDot_viscousBlockMatrix_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, PDE.vecDot, PDE.vecNormSq, Pi.smul_apply,
    smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The straightened ellipsoid matrix is positive definite and its open ellipsoid is
`{|Y|² / r² + |z|² / R² < 1}`. -/
theorem straightenedEllipsoid_characterization
    n r R (hr : 0 < r) (hR : 0 < R) :
    (straightenedEllipsoidMatrix n r R).PosDef ∧
    ∀ x,
      x ∈ openEllipsoid (straightenedEllipsoidMatrix n r R) ↔
        PDE.vecNormSq (spatialY x) / r ^ 2 + PDE.vecNormSq (spatialZ x) / R ^ 2 < 1 := by
  refine ⟨?_, fun x => ?_⟩
  · exact viscousBlockMatrix_posDef (Matrix.PosDef.one.smul (inv_pos.2 (pow_pos hr 2)))
      (inv_pos.2 (pow_pos hR 2))
  · change PDE.vecDot x (straightenedEllipsoidMatrix n r R *ᵥ x) < 1 ↔ _
    rw [vecDot_straightenedEllipsoidMatrix_mulVec]

section TerminalDatum

variable {n : ℕ}

/-- The affine terminal-coordinate homeomorphism `(Y, z) ↦ (c + Y, z)`. -/
def terminalCoordinateHomeomorph (c : PDE.Vec n) :
    PDE.Vec (n + n) ≃ₜ (PDE.Vec n × PDE.Vec n) where
  toFun x := (c + spatialY x, spatialZ x)
  invFun p := spatialPack (p.1 - c) p.2
  left_inv x := by simp
  right_inv p := by simp
  continuous_toFun :=
    ((contDiff_const.add contDiff_spatialY).prodMk (contDiff_spatialZ (m := 0))).continuous
  continuous_invFun :=
    (contDiff_spatialPack (contDiff_fst.sub contDiff_const) contDiff_snd (m := 0)).continuous

end TerminalDatum

section AnchorPremises

variable {n : ℕ} {lam Lam : ℝ} {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n}

/-- Every premise of the smooth-data Dirichlet solvability theorem
(`exists_isClassicalBackwardDirichletSolution_openEllipsoid_uniqueOn_of_lieberman`) that concerns
the geometry, the straightened coefficient, the drift and the transformed terminal datum, in
dimension `N = n + n`, for the ellipsoid matrix `Q = diag(r⁻² I, R⁻² I)`, the coefficient
`straightenedCoefficient B g ε`, the drift `straightenedDrift b g`, the constants
`min(lam, ε) ≤ max(Lam, ε)` and the datum `φ(x) = F (g(τ) + Y, z)`.  The order of the
conjuncts is that of the theorem's binders `hQ`, `hlam`, `hlamLam`, `haSymm`, `haSmooth`,
`haLower`, `haUpper`, `hbSmooth`, `hφSmooth`, `hφCompact`; the support inclusion
`hφSupport` and `r₀ < r₁` are supplied data and are not repeated. -/
theorem straightened_base_premises
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    r R (hr : 0 < r) (hR : 0 < R)
    g (hg : ContDiff ℝ (⊤ : ℕ∞) g) ε (hε : 0 < ε)
    τ {F : PDE.Vec n × PDE.Vec n → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    (straightenedEllipsoidMatrix n r R).PosDef ∧
    0 < min lam ε ∧ min lam ε ≤ max Lam ε ∧
    (∀ s x, (straightenedCoefficient B g ε s x).IsSymm) ∧
    IsSmoothCoefficient (straightenedCoefficient B g ε) ∧
    (∀ s x, min lam ε • 1 ≤ straightenedCoefficient B g ε s x) ∧
    (∀ s x, straightenedCoefficient B g ε s x ≤ max Lam ε • 1) ∧
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : TimeVelocity (n + n) => straightenedDrift b g q.1 q.2) ∧
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x => F (g τ + spatialY x, spatialZ x)) ∧
    HasCompactSupport (fun x => F (g τ + spatialY x, spatialZ x)) := by
  exact ⟨(straightenedEllipsoid_characterization n r R hr hR).1, (lt_min hlam hε),
    ((min_le_left lam ε).trans (hlamLam.trans (le_max_left Lam ε))),
    (isSymm_straightenedCoefficient hB_symm g ε),
    (isSmoothCoefficient_straightenedCoefficient hB_smooth hg ε),
    (straightenedCoefficient_lower hB_ell g ε),
    (straightenedCoefficient_upper hB_ell g ε),
    (contDiff_straightenedDrift hb_smooth hg), hF.comp ((contDiff_const.add contDiff_spatialY).prodMk contDiff_spatialZ), hFc.comp_homeomorph (terminalCoordinateHomeomorph (g τ))⟩

end AnchorPremises

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped Topology

/-!
# Open and bounded geometry of the actual straightened ellipsoid

These facts allow the scalar finite-cylinder maximum principle to be applied directly
on the truncations used by the truncated problems, without a full-domain solution premise.
-/

section
variable (n : ℕ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
include hr hR

/-- The actual straightened ellipsoid is open. -/
theorem isOpen_straightenedEllipsoid :
    IsOpen (openEllipsoid (straightenedEllipsoidMatrix n r R)) := by
  rw [Set.ext ((straightenedEllipsoid_characterization n r R hr hR).2)]
  exact isOpen_lt
    (((PDE.continuous_vecNormSq.comp (contDiff_spatialY (m := 0)).continuous).div_const _).add
      ((PDE.continuous_vecNormSq.comp (contDiff_spatialZ (m := 0)).continuous).div_const _))
    continuous_const

/-- The actual straightened ellipsoid is bounded in the inherited topology; its geometric
characterization still uses the Euclidean block norms. -/
theorem isBounded_straightenedEllipsoid :
    Bornology.IsBounded (openEllipsoid (straightenedEllipsoidMatrix n r R)) := by
  let H := terminalCoordinateHomeomorph (0 : PDE.Vec n)
  have hc : IsCompact (H ⁻¹'
      (Metric.closedBall (0 : PDE.Vec n) r ×ˢ Metric.closedBall (0 : PDE.Vec n) R)) :=
    H.isCompact_preimage.mpr ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine hc.isBounded.subset ?_
  intro x hx
  have hsum := (straightenedEllipsoid_characterization n r R hr hR).2 x |>.mp hx
  have hZ := by
    have := div_nonneg (PDE.vecNormSq_nonneg (spatialY x)) (sq_nonneg r)
    exact (div_lt_one (sq_pos_of_pos hR)).mp (by linarith)
  have hball {s} (hs : 0 < s) (y : PDE.Vec n) (hy : PDE.vecNormSq y < s ^ 2) :
      y ∈ Metric.closedBall 0 s := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hs.le]
    intro i
    exact abs_le_of_sq_le_sq ((PDE.sq_apply_le_vecNormSq y i).trans hy.le) hs.le
  change (0 + spatialY x, spatialZ x) ∈
    Metric.closedBall (0 : PDE.Vec n) r ×ˢ Metric.closedBall (0 : PDE.Vec n) R
  simp only [zero_add, mem_prod]
  refine ⟨hball hr _ ?_, hball hR _ hZ⟩
  have := div_nonneg (PDE.vecNormSq_nonneg (spatialZ x)) (sq_nonneg R)
  exact (div_lt_one (sq_pos_of_pos hr)).mp (by linarith)

end

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Smooth compactly supported probes are uniformly dense in `C_c` of an open fiber

For an open set `U` of a finite-dimensional real normed space, every compactly supported
continuous function on the subtype `U` is within any `ε > 0` (uniformly on `U`) of a smooth
function on the whole space with compact support inside `U`.  The proof extends by zero,
convolves with a normed bump function of small radius, and uses uniform continuity of the
extension.  The terminal-evolution form (`exists_smooth_terminal_test_close`) packages the
approximant as a `BoundedBorel` smooth compact terminal datum on the open state fiber.
-/

open Set Filter MeasureTheory Metric Function
  HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped CompactlySupported Convolution Pointwise Topology ContDiff MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The extension by zero of a compactly supported continuous function on an open subtype is
continuous, with compact support. -/
theorem extendByZero_continuous_hasCompactSupport {U : Set E} (hU : IsOpen U) (f : C_c(U, ℝ)) :
    Continuous (Subtype.val.extend (f : U → ℝ) 0) ∧
      HasCompactSupport (Subtype.val.extend (f : U → ℝ) 0) :=
  ⟨f.hasCompactSupport.continuous_extend_zero hU f.continuous,
    f.hasCompactSupport.extend_zero continuous_subtype_val⟩

/-- Smooth uniform approximation of a compactly supported continuous function on an open
subset by a smooth function with compact support inside the subset. -/
theorem exists_smooth_compactSupport_close {U} (hU : IsOpen U) (f : C_c(U, ℝ))
    ε (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x : U, |φ x - f x| ≤ ε := by
  set g : E → ℝ := Subtype.val.extend f 0 with hg
  obtain ⟨hgc, hgs⟩ := extendByZero_continuous_hasCompactSupport hU f
  have hgx : ∀ x : U, g x = f x := Subtype.val_injective.extend_apply _ _
  set K : Set E := Subtype.val '' tsupport f with hKdef
  have hKc := f.hasCompactSupport.isCompact.image continuous_subtype_val
  obtain ⟨δ0, hδ0, hthick⟩ := hKc.exists_cthickening_subset_open hU (by
    rintro _ ⟨x, -, rfl⟩
    exact x.2)
  obtain ⟨δ1, hδ1, hδ1g⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) ε hε
  set r : ℝ := min δ0 δ1 with hr
  have hrpos := lt_min hδ0 hδ1
  set φb : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩ with hφb
  set μ : Measure E := Measure.addHaar with hμ
  have hconv_supp : HasCompactSupport (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
    φb.hasCompactSupport_normed.convolution _ hgs
  have hts : tsupport (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      closedBall (0 : E) r + K := by
    refine closure_minimal ?_ ((isCompact_closedBall (0 : E) r).add hKc).isClosed
    refine (support_convolution_subset _).trans (add_subset_add ?_ ?_)
    · exact subset_tsupport _ |>.trans (φb.tsupport_normed_eq (μ := μ)).subset
    · exact subset_tsupport _ |>.trans
        (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val)
  refine ⟨_,
    φb.hasCompactSupport_normed.contDiff_convolution_left _ φb.contDiff_normed hgc.locallyIntegrable, hconv_supp, ?_, ?_⟩
  · refine hts.trans ?_
    rintro _ ⟨a, ha, k, hk, rfl⟩
    refine hthick (mem_cthickening_of_dist_le (a + k) k δ0 K hk ?_)
    have : dist (a + k) k = ‖a‖ := by simp
    rw [this]
    exact (mem_closedBall_zero_iff.mp ha).trans (min_le_left _ _)
  · intro x
    rw [← hgx]
    have := φb.dist_normed_convolution_le (μ := μ) (x₀ := (x : E))
      hgc.aestronglyMeasurable (fun y hy => (hδ1g (lt_of_lt_of_le (mem_ball.mp hy)
        (min_le_right _ _))).le)
    exact this

end General

end HypoellipticAleksandrov.KineticAleksandrov
