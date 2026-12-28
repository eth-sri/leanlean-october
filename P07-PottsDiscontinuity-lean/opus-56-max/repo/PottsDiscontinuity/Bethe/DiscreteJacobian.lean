module

public import Mathlib
public import PottsDiscontinuity.Bethe.DiscreteAnalysis
public import PottsDiscontinuity.Bethe.DiscreteCore

/-!
# Finite matrices in the discrete Bethe argument

The entries below are the source's displayed symmetric-coordinate matrix and its
gap rescaling.  The estimates here concern only the off-diagonal sign; the later
comparison of its diagonal entries with `2π` uses the excluded `ρ` estimates.
-/

@[expose] public section

open scoped BigOperators
open Set

namespace PottsDiscontinuity.Bethe

/-- First partial derivative of the Bethe phase. -/
noncomputable def thetaPartialFirst (Δ x y : ℝ) : ℝ :=
  deriv (fun s => theta Δ s y) x

/-- Second partial derivative of the Bethe phase. -/
noncomputable def thetaPartialSecond (Δ x y : ℝ) : ℝ :=
  deriv (fun t => theta Δ x t) y

/-- Chain rule for the phase along an affine path in both variables. -/
theorem hasDerivAt_theta_affine {Δ : ℝ} (hΔ : Δ < -1) (x y a b : ℝ) :
    HasDerivAt (fun t => theta Δ (x + t * a) (y + t * b))
      (a * thetaPartialFirst Δ x y + b * thetaPartialSecond Δ x y) 0 := by
  let F : ℝ × ℝ → ℝ := fun z => theta Δ z.1 z.2
  have hF  :=
    (analyticAt_theta_xy hΔ x y).differentiableAt.hasFDerivAt
  have h₁eq : thetaPartialFirst Δ x y = fderiv ℝ F _ _ := (analyticAt_theta_left hΔ x y).differentiableAt.hasDerivAt.unique (HasFDerivAt.comp_hasDerivAt (f := fun s  => (s, y))
      x hF ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))
  have h₂eq : thetaPartialSecond Δ x y = fderiv ℝ F _ _ := (analyticAt_theta_right hΔ x y).differentiableAt.hasDerivAt.unique (HasFDerivAt.comp_hasDerivAt 
      y hF ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))
  have hvec : (a, b) = a • (1, 0) + b • (0, 1) := by
    simp
  have hfd : fderiv ℝ F (x, y) (a, b) =
      a * thetaPartialFirst Δ x y + b * thetaPartialSecond Δ x y := by
    grind [map_smul, smul_eq_mul]
  have hxa : HasDerivAt (fun t  => x + t * a) a 0 := by
    have hm := (hasDerivAt_id 0).mul_const a
    simp_all
  have hyb : HasDerivAt (fun t  => y + t * b) b 0 := by
    have hm := (hasDerivAt_id 0).mul_const b
    simp_all
  have hF0 : HasFDerivAt F (fderiv ℝ F (x, y)) (x + 0 * a, y + 0 * b) := by
    grind
  have hcomp := HasFDerivAt.comp_hasDerivAt  0 hF0 (hxa.prodMk hyb)
  aesop

/-- The `j`th coordinate among the first `⌊n/2⌋` coordinates, regarded as a `Fin n`. -/
def discreteHalfIndex (n : ℕ) (j : Fin (n / 2)) : Fin n :=
  ⟨j.val, by omega⟩

/-- The next full index after a first-half coordinate. -/
def discreteHalfNextIndex (n : ℕ) (j : Fin (n / 2)) : Fin n :=
  ⟨j.val + 1, by omega⟩

/-- Every first-half coordinate lies strictly before its reflected coordinate. -/
theorem discreteHalfIndex_lt_rev {n : ℕ} (j : Fin (n / 2)) :
    discreteHalfIndex n j < Fin.rev (discreteHalfIndex n j) := by
  grind [discreteHalfIndex]

/-- Basis vector `e_j-e_(n+1-j)` for the symmetric subspace. -/
def discreteSymBasis (n : ℕ) (j : Fin (n / 2)) : Fin n → ℝ := fun ell =>
  if ell = discreteHalfIndex n j then 1
  else if ell = Fin.rev (discreteHalfIndex n j) then -1 else 0

/-- The basis vector has the required two point support. -/
theorem sum_discreteSymBasis_mul {n : ℕ} (j : Fin (n / 2)) (f : Fin n → ℝ) :
    (∑ ell : Fin n, discreteSymBasis n j ell * f ell) =
      f (discreteHalfIndex n j) - f (Fin.rev (discreteHalfIndex n j)) := by
  classical
  let a := discreteHalfIndex n j
  let b := a.rev
  have hab  := ne_of_lt (discreteHalfIndex_lt_rev j)
  have hpoint (ell : Fin n) : discreteSymBasis n j ell * f ell =
      (if ell = a then f a else 0) + (if ell = b then -f b else 0) := by
    grind [discreteSymBasis]
  calc
    _ = ∑ ell : Fin n,
          ((if ell = a then f a else 0) + (if ell = b then -f b else 0)) :=
      by grind
    _ = (∑ ell : Fin n, if ell = a then f a else 0) +
          ∑ ell : Fin n, if ell = b then -f b else 0 := Finset.sum_add_distrib
    _ = f a - f b := by simp ; ring

/-- A first-half basis vector is one at its own coordinate and zero at all other
first-half coordinates. -/
theorem discreteSymBasis_at_half {n : ℕ} (i k : Fin (n / 2)) :
    discreteSymBasis n k (discreteHalfIndex n i) = if i = k then 1 else 0 := by
  grind [discreteHalfIndex, discreteSymBasis]

/-- Each symmetric coordinate basis vector belongs to `R_n_sym`. -/
theorem discreteSymBasis_mem_R_n_sym {n : ℕ} (k : Fin (n / 2)) :
    discreteSymBasis n k ∈ R_n_sym n := by
  classical
  have haa  := ne_of_lt (discreteHalfIndex_lt_rev k)
  change ∀ j, discreteSymBasis n k _ = -discreteSymBasis n k j
  grind [discreteSymBasis]

/-- The source's explicit symmetric-coordinate matrix `A` for `d(I-T)`. -/
noncomputable def discreteBetheMatrixA (Δ : ℝ) (N n : ℕ) (p : Fin n → ℝ) :
    Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ := fun i k =>
  if i = k then
    1 + (∑ ell ∈ Finset.univ.erase (discreteHalfIndex n i),
      thetaPartialFirst Δ (p (discreteHalfIndex n i)) (p ell)) / N -
      thetaPartialSecond Δ (p (discreteHalfIndex n i))
        (p (Fin.rev (discreteHalfIndex n i))) / N
  else
    (thetaPartialSecond Δ (p (discreteHalfIndex n i)) (p (discreteHalfIndex n k)) -
      thetaPartialSecond Δ (p (discreteHalfIndex n i))
        (p (Fin.rev (discreteHalfIndex n k)))) / N

/-- The source's gap matrix `B`, with diagonal entries `N (p_(j+1)-p_j)`. -/
noncomputable def discreteBetheMatrixB (N n : ℕ) (p : Fin n → ℝ) :
    Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ := Matrix.diagonal fun j =>
      N * (p (discreteHalfNextIndex n j) - p (discreteHalfIndex n j))

/-- The rescaled matrix `Ã = A B` from the source. -/
noncomputable def discreteBetheMatrixATilde (Δ : ℝ) (N n : ℕ) (p : Fin n → ℝ) :
    Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ :=
  discreteBetheMatrixA Δ N n p * discreteBetheMatrixB N n p

/-- The residual `I-T` whose differential is used in Theorem 2.3. -/
noncomputable def discreteBetheResidual (Δ : ℝ) (N n : ℕ) (p : Fin n → ℝ) :
    Fin n → ℝ := fun j => p j - discreteBetheMap Δ N n p j

/-- Affine path through `p` in direction `v`. -/
def discreteBetheAffinePath {n : ℕ} (p v : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun j => p j + t * v j

/-- Directional derivative formula for the residual `I-T`. -/
theorem hasDerivAt_discreteBetheResidual_path {Δ : ℝ} (hΔ : Δ < -1)
    {N n : ℕ} (p v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt
      (fun t => discreteBetheResidual Δ N n (discreteBetheAffinePath p v t) i)
      (v i + (∑ ell : Fin n,
        (v i * thetaPartialFirst Δ (p i) (p ell) +
          v ell * thetaPartialSecond Δ (p i) (p ell))) / N) 0 := by
  have hcoord (j : Fin n) : HasDerivAt (fun t  => p j + t * v j) (v j) 0 := by
    have hm := (hasDerivAt_id 0).mul_const (v j)
    simp_all
  have hterm (ell : Fin n) : HasDerivAt
      (fun t  => theta Δ (p i + t * v i) (p ell + t * v ell))
      (v i * thetaPartialFirst Δ (p i) (p ell) +
        v ell * thetaPartialSecond Δ (p i) (p ell)) 0 :=
    by grind [hasDerivAt_theta_affine]
  have hsum : HasDerivAt
      (fun t  => ∑ ell : Fin n,
        theta Δ (p i + t * v i) (p ell + t * v ell))
      (∑ ell : Fin n,
        (v i * thetaPartialFirst Δ (p i) (p ell) +
          v ell * thetaPartialSecond Δ (p i) (p ell))) 0 := by
    simp_all [HasDerivAt.fun_sum]
  let c : ℝ := 2 * Real.pi * discreteBetheIndex n i / N
  have hbase : HasDerivAt (fun t  => p i + t * v i - c) (v i) 0 := by
    simp_all
  have hres := hbase.add (hsum.div_const N)
  have hfun : (fun t  =>
      discreteBetheResidual Δ N n (discreteBetheAffinePath p v t) i) =
      (fun t => p i + t * v i - c) +
        (fun t => (∑ ell : Fin n,
          theta Δ (p i + t * v i) (p ell + t * v ell)) / N) := by
    funext t
    simp [discreteBetheResidual, discreteBetheAffinePath, discreteBetheMap]
    ring
  grind

/-- On the diagonal, the two partial derivatives of `Θ` cancel. -/
theorem thetaPartial_diag_sum {Δ x : ℝ} (hΔ : Δ < -1) :
    thetaPartialFirst Δ x x + thetaPartialSecond Δ x x = 0 := by
  grind [thetaPartialFirst, thetaPartialSecond, deriv_theta_diag]

/-- The explicit source matrix `A` is the derivative of `I-T` in symmetric
coordinates: its `k`th column is the directional derivative along
`e_k-e_(n+1-k)`, read at the `i`th first-half coordinate. -/
theorem hasDerivAt_discreteBetheResidual_basis {Δ : ℝ} (hΔ : Δ < -1)
    {N n : ℕ} (p : Fin n → ℝ) (i k : Fin (n / 2)) :
    HasDerivAt
      (fun t => discreteBetheResidual Δ N n
        (discreteBetheAffinePath p (discreteSymBasis n k) t)
        (discreteHalfIndex n i))
      (discreteBetheMatrixA Δ N n p i k) 0 := by
  let ri := discreteHalfIndex n i
  let rk := discreteHalfIndex n k
  let v := discreteSymBasis n k
  have hgeneral := hasDerivAt_discreteBetheResidual_path (N := N)  hΔ p v ri
  have hv : v ri = if i = k then 1 else 0 := by
    grind [discreteSymBasis_at_half]
  have hsum1 : (∑ ell : Fin n,
      v ri * thetaPartialFirst Δ (p ri) (p ell)) =
      v ri * ∑ ell : Fin n, thetaPartialFirst Δ (p ri) (p ell) := by
    simp_all
  have hsum2 : (∑ ell : Fin n,
      v ell * thetaPartialSecond Δ (p ri) (p ell)) =
      thetaPartialSecond Δ (p ri) (p rk) -
        thetaPartialSecond Δ (p ri) (p rk.rev) := by
    simpa [v, rk] using (by simp_all [sum_discreteSymBasis_mul])
  have hcoef : v ri +
      (∑ ell : Fin n,
        (v ri * thetaPartialFirst Δ (p ri) (p ell) +
          v ell * thetaPartialSecond Δ (p ri) (p ell))) / N =
      discreteBetheMatrixA Δ N n p i k := by
    rw [Finset.sum_add_distrib]
    by_cases hik : i = k
    · grind [discreteBetheMatrixA, Finset.add_sum_erase, thetaPartial_diag_sum]
    grind [discreteBetheMatrixA]
  grind

/-- The second derivative of the phase difference is the difference of the two
second partial derivatives. -/
theorem deriv_discreteBetheG_right {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    deriv (fun t => discreteBetheG Δ x t) y =
      thetaPartialSecond Δ x y - thetaPartialSecond Δ (-x) y := by
  change deriv (fun t => theta Δ x t - theta Δ _ t) y = _
  rw [deriv_fun_sub (analyticAt_theta_right hΔ x y).differentiableAt (analyticAt_theta_right hΔ _ y).differentiableAt]
  rfl

/-- The derivative of `G` in the second coordinate is nonnegative on the
negative square. -/
theorem discreteBetheG_deriv_nonneg_neg {Δ x y : ℝ} (hΔ : Δ < -1)
    (hx : x ∈ Icc (-Real.pi) 0) (hy : y ∈ Icc (-Real.pi) 0) :
    0 ≤ deriv (fun t => discreteBetheG Δ x t) y := by
  let lam := lamOf Δ
  have hlam  := lamOf_pos hΔ
  have hx' : x ∈ Icc (-Real.pi) Real.pi :=
    by grind
  have hy' : y ∈ Icc (-Real.pi) Real.pi :=
    by grind
  obtain ⟨α, hα, hkx⟩ := (bijOn_kMap hlam).2.2 hx'
  obtain ⟨β, hβ, hky⟩ := (bijOn_kMap hlam).2.2 hy'
  have hαneg : α ∈ Icc (-Real.pi) 0 := by
    constructor
    · exact hα.1
    by_contra h
    have hka  := (strictMono_kMap hlam) (lt_of_not_ge h)
    grind [kMap_zero]
  have hβneg : β ∈ Icc (-Real.pi) 0 := by
    constructor
    · exact hβ.1
    by_contra h
    have hkb  := (strictMono_kMap hlam) (lt_of_not_ge h)
    grind [kMap_zero]
  have hsα  := Real.sin_nonpos_of_nonpos_of_neg_pi_le hαneg.2 hαneg.1
  have hsβ  := Real.sin_nonpos_of_nonpos_of_neg_pi_le hβneg.2 hβneg.1
  have hcos : Real.cos (-α - β) ≤ Real.cos (α - β) := by
    have htrig : Real.cos (α - β) - Real.cos (-α - β) =
        2 * α.sin * β.sin := by
      grind [Real.cos_sub, Real.cos_neg, Real.sin_neg]
    nlinarith
  have hkernel := Xi_le_of_cos_le (by linarith : 0 < 2 * lam) hcos
  have hchain : HasDerivAt
      (fun t => discreteBetheG Δ (kMap lam α) (kMap lam t))
      (deriv (fun z => discreteBetheG Δ (kMap lam α) z) (kMap lam β) * Xi lam β) β := by
    have hout : HasDerivAt (fun z => discreteBetheG Δ (kMap lam α) z)
        (deriv (fun z => discreteBetheG Δ (kMap lam α) z) (kMap lam β))
        (kMap lam β) := by
      rw [deriv_discreteBetheG_right hΔ _ _]
      exact (analyticAt_theta_right hΔ _ _).differentiableAt.hasDerivAt.sub (analyticAt_theta_right hΔ _ _).differentiableAt.hasDerivAt
    exact hout.comp β (hasDerivAt_kMap hlam β)
  have hcoeff := hchain.unique (hasDerivAt_discreteBetheG_kMap hΔ α β)
  have hpos  := Xi_pos hlam β
  rw [← hkx, ← hky]
  nlinarith

/-- When `p∈S_n`, its first-half coordinates are negative. -/
theorem discreteS_n_half_coord_neg {n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ S_n n) (j : Fin (n / 2)) : p (discreteHalfIndex n j) < 0 := by
  rcases hp with ⟨_, hmono, hsym⟩
  have hlt := hmono (discreteHalfIndex_lt_rev j)
  rw [hsym _] at hlt
  linarith

/-- Off-diagonal entries of `Ã=AB` telescope to the derivative of `G`. -/
theorem discreteBetheMatrixATilde_offdiag_eq {Δ : ℝ} (hΔ : Δ < -1) {N n : ℕ}
    (p : Fin n → ℝ) (hp : p ∈ R_n_sym n) (hN : 0 < N)
    (i k : Fin (n / 2)) (hik : i ≠ k) :
    discreteBetheMatrixATilde Δ N n p i k =
      (p (discreteHalfNextIndex n k) - p (discreteHalfIndex n k)) *
        deriv (fun y => discreteBetheG Δ (p (discreteHalfIndex n i)) y)
          (p (discreteHalfIndex n k)) := by
  have hNne : (N : ℝ) ≠ 0 := by simp_all [Nat.ne_of_gt]
  rw [discreteBetheMatrixATilde, Matrix.mul_apply]
  simp [discreteBetheMatrixB, Matrix.diagonal_apply]
  rw [discreteBetheMatrixA, ite_eq_right hik]
  have hsym := hp (discreteHalfIndex n k)
  grind [thetaPartialSecond, deriv_theta_right_neg, deriv_discreteBetheG_right]

/-- The off-diagonal entries of `Ã` are nonnegative at every configuration in `S_n`. -/
theorem discreteBetheMatrixATilde_offdiag_nonneg {Δ : ℝ} {N n : ℕ}
    (hΔ : Δ < -1) (hN : 0 < N) (p : Fin n → ℝ) (hp : p ∈ S_n n)
    (i k : Fin (n / 2)) (hik : i ≠ k) :
    0 ≤ discreteBetheMatrixATilde Δ N n p i k := by
  rw [discreteBetheMatrixATilde_offdiag_eq hΔ p hp.2.2 hN i k hik]
  have hxlo  := (hp.1 (discreteHalfIndex n i)).1
  have hylo  := (hp.1 (discreteHalfIndex n k)).1
  have hxhi  := discreteS_n_half_coord_neg hp i
  have hyhi  := discreteS_n_half_coord_neg hp k
  have hgap : 0 ≤ p (discreteHalfNextIndex n k) - p (discreteHalfIndex n k) := le_of_lt (sub_pos.mpr (hp.2.1 (by
        grind [discreteHalfIndex, discreteHalfNextIndex])))
  grind [discreteBetheG_deriv_nonneg_neg, mul_nonneg]

end PottsDiscontinuity.Bethe
