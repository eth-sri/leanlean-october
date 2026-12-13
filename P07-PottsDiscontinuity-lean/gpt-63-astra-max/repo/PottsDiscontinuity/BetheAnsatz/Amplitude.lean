module

public import PottsDiscontinuity.Bethe.Theta
public import PottsDiscontinuity.SixVertex.TransferMatrix

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.BetheAnsatz

open Finset Complex SixVertex Bethe Filter Topology Matrix
open scoped Classical

/-!
# Coordinate Bethe Ansatz: the objects of Theorem 3.1

Main source: arXiv:1611.09877v2, Theorem 3.1.
Companion source: arXiv:1611.09909v1, §2.2, equations `eq:BA_eigenvector`, `eq:A_si`.

The positions in a `State N n` are enumerated increasingly in `0, ..., N-1`.
`coordinateWave` also accepts arbitrary integer positions, as needed for the toroidal shift.
`betheVector` is exactly this wave on the n-particle block, extended by zero elsewhere.
The two eigenvalue expressions are separate definitions: using `eigenvalueRegular` at a zero
root does not assert that it is the eigenvalue there. No nonvanishing of the wave is asserted.
-/

/-- The anisotropy for `a = b = 1`. -/
def anisotropy (c : ℝ) : ℝ := (2 - c ^ 2) / 2

/-- The spectral parameter `e^{ip}`. -/
def z (p : ℝ) : ℂ := Complex.exp (I * p)

/-- The companion paper's `S(x,y)`. -/
def scattering (Δ x y : ℝ) : ℂ :=
  Complex.exp (-(I * x)) + z y - 2 * Δ

/-- `L` in the paper. Its intended domain is `z ≠ 1`. -/
def L (c : ℝ) (w : ℂ) : ℂ := 1 + c ^ 2 * w / (1 - w)

/-- `M` in the paper. Its intended domain is `z ≠ 1`. -/
def M (c : ℝ) (w : ℂ) : ℂ := 1 - c ^ 2 / (1 - w)

/-- The equations (BE), with their original exponential sign and the sum including `k = j`.
For `n = 0` this predicate is vacuous, so the natural subtraction in the sign is immaterial. -/
def BetheEquations (N : ℕ) (Δ : ℝ) {n : ℕ} (p : Fin n → ℝ) : Prop :=
  ∀ j, Complex.exp (I * N * p j) =
    (-1) ^ (n - 1) * Complex.exp (-(I * (∑ k, theta Δ (p j) (p k))))

/-- The coefficient `A_σ`, including the signature and every ordered pair `k < l`. -/
def amplitude {n : ℕ} (Δ : ℝ) (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  Equiv.Perm.sign σ *
    ∏ k, ∏ l ∈ Finset.Ioi k, z (p (σ k)) * scattering Δ (p (σ k)) (p (σ l))

/-- The plane wave for a fixed permutation, on arbitrary integer positions. -/
def planeWave {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℤ) : ℂ :=
  ∏ k, Complex.exp (I * p (σ k) * x k)

/-- The coordinate Bethe wave `ψ(x) = ∑σ A_σ ∏k exp(i p_{σ(k)} x_k)`. -/
def coordinateWave {n : ℕ} (Δ : ℝ) (p : Fin n → ℝ)
    (x : Fin n → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), amplitude Δ p σ * planeWave p σ x

/-- Increasing zero-based positions of a state. -/
def positions {N n : ℕ} (x : State N n) : Fin n → ℤ :=
  fun k => (x.1.orderEmbOfFin x.2 k).val

/-- The coordinate wave on `Ω_n`. -/
def blockWave {N n : ℕ} (Δ : ℝ) (p : Fin n → ℝ) (x : State N n) : ℂ :=
  coordinateWave Δ p (positions x)

/-- Eigenvalue expression when no momentum is zero. -/
def eigenvalueRegular {n : ℕ} (c : ℝ) (p : Fin n → ℝ) : ℂ :=
  (∏ j, L c (z (p j))) + ∏ j, M c (z (p j))

/-- Eigenvalue expression when `p l = 0`. The derivative is with respect to the first variable.
The integer `N - 1` in the source is represented as `(N : ℂ) - 1`, without truncated subtraction. -/
def eigenvalueZero {n : ℕ} (N : ℕ) (c : ℝ) (p : Fin n → ℝ) (l : Fin n) : ℂ :=
  (2 + c ^ 2 * (N - 1) + c ^ 2 *
    ∑ j ∈ univ.erase l, (deriv (fun t => theta (anisotropy c) t (p j)) 0 : ℂ)) *
    ∏ j ∈ univ.erase l, M c (z (p j))

theorem anisotropy_lt_neg_one {c : ℝ} (hc : 2 < c) : anisotropy c < -1 := by
  unfold anisotropy
  nlinarith [sq_nonneg (c - 2)]

@[simp] theorem z_zero : z 0 = 1 := by
  simp [z]

theorem z_ne_zero (p : ℝ) : z p ≠ 0 := Complex.exp_ne_zero _

/-!
# Coordinates, nonzero amplitudes, and the full-matrix/block bridge

The paper's positions `1,...,N` are our increasing `Fin N` positions plus one.
The resulting uniform phase is exactly `exp(i ∑j p_j)`, independently of the state.
The block-extension identity below is linear algebra for arbitrary vectors; it does not
assert the Bethe Ansatz for an unproved particle sector.
-/

/-!
# Scalar scattering identities for the coordinate Bethe Ansatz

Companion paper arXiv:1611.09909v1, Lemma `lem:ratios`, equation (6), and equation (19).
The positivity of the real part of `S` makes all scattering factors nonzero for `Δ < -1`.
The Bethe equations and distinctness of the roots are not needed for these identities.
-/

theorem scattering_re (Δ x y : ℝ) :
    (scattering Δ x y).re = Real.cos x + Real.cos y - 2 * Δ := by
  rw [scattering, z, exp_neg_I_mul_ofReal, exp_I_mul_ofReal]
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  norm_num

theorem scattering_re_pos {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    0 < (scattering Δ x y).re := by
  rw [scattering_re]
  exact cos_add_cos_sub_pos hΔ x y

theorem scattering_ne_zero {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    scattering Δ x y ≠ 0 := by
  intro h
  have := scattering_re_pos hΔ x y
  simp_all

/-- On the momentum interval used in Theorem 3.1, only the zero root gives `z = 1`. -/
theorem z_ne_one {p : ℝ} (hp : p ∈ Set.Ioo (-Real.pi) Real.pi) (hp0 : p ≠ 0) :
    z p ≠ 1 := by
  intro h
  have h' : Complex.exp (I * p) = Complex.exp 0 := by simpa
  have heq := (Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simp_all) (by simpa using hp.2.le)
    (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos.le) h'
  simp_all

theorem scattering_eq_inv_z (Δ x y : ℝ) :
    scattering Δ x y = (z x)⁻¹ + z y - 2 * Δ := by
  rw [scattering, Complex.exp_neg]
  rfl

theorem z_mul_scattering (Δ x y : ℝ) :
    z x * scattering Δ x y = 1 + z x * z y - 2 * Δ * z x := by
  rw [scattering_eq_inv_z, mul_sub, mul_add, mul_inv_cancel₀ (z_ne_zero x)]
  ring

/-- The positive-exponent version of the phase identity defining `Θ`. -/
theorem exp_I_theta_eq_scattering {Δ : ℝ} (hΔ : Δ < -1) (x y : ℝ) :
    Complex.exp (I * theta Δ x y) =
      z y * scattering Δ y x / (z x * scattering Δ x y) := by
  have h := exp_neg_I_theta hΔ y x
  rw [theta_swap, Complex.ofReal_neg, mul_neg, neg_neg] at h
  rw [h, thetaRhs, mul_sub, Complex.exp_sub]
  change z y / z x * (scattering Δ y x /
    (z y + Complex.exp (-(I * x)) - 2 * Δ)) = _
  rw [show z y + Complex.exp (-(I * x)) - 2 * Δ =
    scattering Δ x y by unfold scattering; ring]
  field_simp

theorem M_eq_neg_scattering_zero (c : ℝ) {y : ℝ} (hy : z y ≠ 1) :
    M c (z y) = -scattering (anisotropy c) 0 y / (1 - z y) := by
  rw [scattering_eq_inv_z, z_zero, inv_one]
  unfold M anisotropy; push_cast; field_simp; ring

theorem M_ne_zero {c y : ℝ} (hc : 2 < c) (hy : z y ≠ 1) : M c (z y) ≠ 0 := by
  rw [M_eq_neg_scattering_zero c hy]
  exact div_ne_zero (neg_ne_zero.mpr (scattering_ne_zero (anisotropy_lt_neg_one hc) 0 y))
    (sub_ne_zero.mpr hy.symm)

/-!
# Adjacent transpositions in the coordinate Bethe amplitudes

Companion paper, Lemma `lem:ratios`, equation (8). Products are over ordered index pairs.
The finite product argument explicitly isolates the single pair whose order is reversed
by an adjacent transposition.
-/

/-- An adjacent transposition changes exactly one factor in a product over `i < j`.
The multiplication form avoids dividing by factors that might vanish. -/
theorem pair_product_adjacent_swap {n : ℕ} (f : Fin n → Fin n → ℂ)
    {a b : Fin n} (hab : a.val + 1 = b.val) :
    (∏ i, ∏ j ∈ Ioi i, f (Equiv.swap a b i) (Equiv.swap a b j)) * f a b =
      (∏ i, ∏ j ∈ Ioi i, f i j) * f b a := by
  let D : Finset (Fin n × Fin n) := (univ ×ˢ univ).filter (fun q => q.1 < q.2)
  let s := Equiv.swap a b
  have hmem : (a, b) ∈ D := by grind
  have hstable : ∀ q ∈ D.erase (a, b), (s q.1, s q.2) ∈ D.erase (a, b) := by
    grind
  have hr : ∏ q ∈ D.erase (a, b), f (s q.1) (s q.2) =
      ∏ q ∈ D.erase (a, b), f q.1 q.2 := by
    apply Finset.prod_bij
    · exact hstable
    · intro q _ r _ he
      exact Prod.ext (s.injective (congrArg Prod.fst he)) (s.injective (congrArg Prod.snd he))
    · intro q hq
      refine ⟨(s q.1, s q.2), hstable q hq, ?_⟩
      simp [s]
    · simp
  have hpair : ∀ g : Fin n → Fin n → ℂ,
      ∏ i, ∏ j ∈ Ioi i, g i j = ∏ q ∈ D, g q.1 q.2 := by
    intro g
    simp only [D, Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  simp [hpair, ← Finset.mul_prod_erase D (fun q => f (s q.1) (s q.2)) hmem, ← Finset.mul_prod_erase D (fun q => f q.1 q.2) hmem, s, Equiv.swap_apply_left, Equiv.swap_apply_right, hr] <;> ring

/-- The adjacent amplitude relation, in multiplication form. Bethe equations are not needed.
Permutation multiplication is composition: `(σ * swap a b) i = σ (swap a b i)`. -/
theorem amplitude_adjacent_swap {n : ℕ} {Δ : ℝ} (hΔ : Δ < -1)
    (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a.val + 1 = b.val) :
    amplitude Δ p (σ * Equiv.swap a b) =
      -Complex.exp (I * Bethe.theta Δ (p (σ a)) (p (σ b))) * amplitude Δ p σ := by
  let f := fun i j =>
    z (p (σ i)) * scattering Δ (p (σ i)) (p (σ j))
  have hf : f a b ≠ 0 := mul_ne_zero (z_ne_zero _) (scattering_ne_zero hΔ _ _)
  have habne : a ≠ b := by omega
  have hsign : (Equiv.Perm.sign (σ * Equiv.swap a b) : ℂ) =
      -Equiv.Perm.sign σ := by
    simp [*]
  have he : Complex.exp (I * Bethe.theta Δ (p (σ a)) (p (σ b))) =
      f b a / f a b := exp_I_theta_eq_scattering hΔ _ _
  have hm : amplitude Δ p (σ * Equiv.swap a b) * f a b =
      -(amplitude Δ p σ * f b a) := by
    unfold amplitude
    rw [hsign]
    change (-Equiv.Perm.sign σ *
      (∏ i, ∏ j ∈ Ioi i, f (Equiv.swap a b i) (Equiv.swap a b j))) * f a b =
      _
    linear_combination -Equiv.Perm.sign σ * pair_product_adjacent_swap f hab
  grind

end PottsDiscontinuity.BetheAnsatz
