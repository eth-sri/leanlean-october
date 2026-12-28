module

public import Mathlib

/-!
# Spectral expansions for real symmetric matrices

Helper layer for the Perron-Frobenius theorems of this directory.  For a real symmetric
(`Matrix.IsHermitian`) matrix `A` over a finite index type, we use Mathlib's orthonormal eigenvector
basis `Matrix.IsHermitian.eigenvectorBasis` (viewed as plain functions `ι → ℝ`, `eigvec`) and the
eigenvalues `Matrix.IsHermitian.eigenvalues` to prove

* `expansion`: `x = ∑ i, ⟨b i, x⟩ • b i`;
* `dotProduct_pow_mulVec`: `x ⬝ᵥ A ^ M *ᵥ y = ∑ i, μ i ^ M * (⟨b i, x⟩ * ⟨b i, y⟩)`;
* `trace_pow_eq_sum`: `trace (A ^ M) = ∑ i, μ i ^ M`;
* the Rayleigh bound `x ⬝ᵥ A x ≤ ρ * (x ⬝ᵥ x)` for any upper bound `ρ` of the eigenvalues, and the
  equality case `x ⬝ᵥ A x = ρ * (x ⬝ᵥ x) → A x = ρ x`;
* the largest eigenvalue `pfRoot A = sSup (spectrum ℝ A)` and its basic properties.
-/

@[expose] public section

open Matrix

namespace PottsDiscontinuity.PerronFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The orthonormal eigenvector basis of a real symmetric matrix, as plain functions `ι → ℝ`. -/
noncomputable def eigvec (hA : A.IsHermitian) (i : ι) : ι → ℝ := ⇑(hA.eigenvectorBasis i)

theorem eigvec_dot (hA : A.IsHermitian) (i j : ι) :
    eigvec hA i ⬝ᵥ eigvec hA j = if i = j then 1 else 0 := by
  have := hA.eigenvectorBasis.orthonormal
  simp_all [orthonormal_iff_ite, EuclideanSpace.inner_eq_star_dotProduct, eigvec, dotProduct_comm]

theorem mulVec_eigvec (hA : A.IsHermitian) (i : ι) :
    A *ᵥ eigvec hA i = hA.eigenvalues i • eigvec hA i :=
  hA.mulVec_eigenvectorBasis i

theorem expansion (hA : A.IsHermitian) (x : ι → ℝ) :
    x = ∑ i, (eigvec hA i ⬝ᵥ x) • eigvec hA i := by
  have := congrArg WithLp.ofLp (hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x))
  simp  at this
  refine this.symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm]
  rfl

theorem mulVec_pow_eigvec (hA : A.IsHermitian) (M : ℕ) (i : ι) :
    (A ^ M) *ᵥ eigvec hA i = (hA.eigenvalues i) ^ M • eigvec hA i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, mulVec_eigvec, smul_smul, ← pow_succ]

/-- Spectral expansion of the bilinear form `x ⬝ᵥ A ^ M *ᵥ y`. -/
theorem dotProduct_pow_mulVec (hA : A.IsHermitian) (M : ℕ) (x y : ι → ℝ) :
    x ⬝ᵥ ((A ^ M) *ᵥ y) =
      ∑ i, hA.eigenvalues i ^ M * ((eigvec hA i ⬝ᵥ x) * (eigvec hA i ⬝ᵥ y)) := by
  rw [(congrArg (fun z => x ⬝ᵥ ((A ^ M) *ᵥ z)) (expansion hA y)), mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, mulVec_pow_eigvec, dotProduct_smul, dotProduct_smul, dotProduct_comm x]
  ring

/-- `trace (A ^ M)` is the sum of the `M`-th powers of the eigenvalues. -/
theorem trace_pow_eq_sum (hA : A.IsHermitian) (M : ℕ) :
    (A ^ M).trace = ∑ i, hA.eigenvalues i ^ M := by
  conv_lhs =>
    rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_comm,
      ← mul_assoc]
  simp_all [diagonal_pow]

theorem dotProduct_self_eq_sum (hA : A.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ x = ∑ i, (eigvec hA i ⬝ᵥ x) ^ 2 := by
  have h := dotProduct_pow_mulVec hA 0 x x
  simp_all [sq]

theorem dotProduct_mulVec_eq_sum (hA : A.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, hA.eigenvalues i * (eigvec hA i ⬝ᵥ x) ^ 2 := by
  have h := dotProduct_pow_mulVec hA 1 x x
  grind

/-- Rayleigh bound: if `ρ` bounds the eigenvalues above then `x ⬝ᵥ A x ≤ ρ * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le (hA : A.IsHermitian) {ρ : ℝ} (hρ : ∀ i, hA.eigenvalues i ≤ ρ)
    (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec_eq_sum hA, dotProduct_self_eq_sum hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hρ i, sq_nonneg (eigvec hA i ⬝ᵥ x)]

/-- Equality case of the Rayleigh bound: a maximiser of the Rayleigh quotient is an eigenvector. -/
theorem mulVec_eq_of_dotProduct_mulVec_eq (hA : A.IsHermitian) {ρ : ℝ}
    (hρ : ∀ i, hA.eigenvalues i ≤ ρ) (x : ι → ℝ)
    (hx : x ⬝ᵥ (A *ᵥ x) = ρ * (x ⬝ᵥ x)) : A *ᵥ x = ρ • x := by
  rw [dotProduct_mulVec_eq_sum hA, dotProduct_self_eq_sum hA, Finset.mul_sum] at hx
  have h0 : ∑ i, (ρ * (eigvec hA i ⬝ᵥ x) ^ 2 - hA.eigenvalues i * (eigvec hA i ⬝ᵥ x) ^ 2) = 0 := by
    simp_all
  have key : ∀ i, hA.eigenvalues i • (eigvec hA i ⬝ᵥ x) = ρ • (eigvec hA i ⬝ᵥ x) := by
    intro i
    have := ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        nlinarith [hρ i, sq_nonneg (eigvec hA i ⬝ᵥ x)]).1 h0) i (Finset.mem_univ i)
    have h2 : (ρ - hA.eigenvalues i) * (eigvec hA i ⬝ᵥ x) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · grind
    simp_all
  conv_lhs => rw [expansion hA x]
  rw [mulVec_sum]
  conv_rhs => rw [expansion hA x, Finset.smul_sum]
  grind [mulVec_smul, mulVec_eigvec, smul_smul, smul_eq_mul]

/-! ### The largest eigenvalue -/

/-- The largest real eigenvalue (`sSup` of the real spectrum); for a nonnegative irreducible
symmetric matrix this is the Perron-Frobenius eigenvalue. -/
noncomputable def pfRoot (A : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ A)

theorem isGreatest_pfRoot [Nonempty ι] (hA : A.IsHermitian) :
    IsGreatest (spectrum ℝ A) (pfRoot A) := by
  have hne : (spectrum ℝ A).Nonempty := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.range_nonempty _
  exact ⟨hne.csSup_mem A.finite_real_spectrum, fun μ hμ => le_csSup A.finite_real_spectrum.bddAbove hμ⟩

theorem eigenvalues_le_pfRoot [Nonempty ι] (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ pfRoot A :=
  (isGreatest_pfRoot hA).2 (hA.eigenvalues_mem_spectrum_real i)

theorem exists_eigenvalues_eq_pfRoot [Nonempty ι] (hA : A.IsHermitian) :
    ∃ i, hA.eigenvalues i = pfRoot A := by
  have := (isGreatest_pfRoot hA).1
  rwa [hA.spectrum_real_eq_range_eigenvalues] at this

theorem dotProduct_mulVec_le_pfRoot [Nonempty ι] (hA : A.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ pfRoot A * (x ⬝ᵥ x) :=
  dotProduct_mulVec_le hA (eigenvalues_le_pfRoot hA) x

theorem mulVec_eq_pfRoot_smul_of_dotProduct_mulVec_eq [Nonempty ι] (hA : A.IsHermitian)
    (x : ι → ℝ) (hx : x ⬝ᵥ (A *ᵥ x) = pfRoot A * (x ⬝ᵥ x)) : A *ᵥ x = pfRoot A • x :=
  by grind [mulVec_eq_of_dotProduct_mulVec_eq, eigenvalues_le_pfRoot]

end PottsDiscontinuity.PerronFrobenius
