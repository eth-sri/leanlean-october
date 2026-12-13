module

public import Mathlib.Algebra.Order.Chebyshev
public import Erdos821.Classical.DirichletMean
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star

@[expose] public noncomputable section

namespace Erdos821.P5Core
open Blueprint.Analytic

def localAdditivePolynomial (s : Finset ℕ) (a : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, a n * e (θ * n)

/-- §4 local Fourier to Mellin energy, source eq. local-mellin-energy.
Proof outline: choose a compact smooth bump K of integral one with
|Fourier(K)|≥1/2 on [-1,1]. Plancherel gives the local additive energy
bounded by H⁻² times the squared convolution norm. Only centers v in a
fixed positive multiple of [Y,2Y] contribute. On that range replace
K((n-v)/H) by K(v*log(n/v)/H). Taylor and Cauchy–Schwarz over O(H) integers
give squared normalized error O((H/Y)²)*sqNorm; never use this kernel near
v=0. Put h=H/Y and v=Y*exp(u). Insert a compact cutoff in u, Fourier-expand
its u-dependent amplitude, and integrate by parts twice in u to obtain
(1+|s|)⁻²*(1+|h*t|)⁻ʲ decay (use a larger decay index first).
Minkowski and Plancherel in u leave H⁻²*Y*h²=Y⁻¹, proving this contract.
No arithmetic or unproved blueprint interface is required. -/
def LocalMellinEnergyTask : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ K : ℝ, 0 < K ∧
    ∀ (Y H : ℝ) (s : Finset ℕ) (a : ℕ → ℂ),
      10 ≤ Y → 1 ≤ H → H ≤ Y / 10 →
      (∀ n ∈ s, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) →
      (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
        K / Y * (∫ t : ℝ, (1 + |H / Y * t|) ^ (-(j : ℤ)) * ‖dp s a t‖ ^ 2) +
        K * (H / Y) ^ 2 * sqNorm s a

open Filter

/-- The minor-arc multiplier estimate after the two free products have
been collapsed to integer weights. The input is only the proved integer
bilinear theorem, not a placeholder value. Use Dirichlet approximation
to k*theta with Q=floor(U*V/L^C'). A denominator <=L^C' contradicts the
arc exclusion after division by k. Otherwise L^C'<r<=U*V/L^C'; the
normalized bilinear square is bounded by a fixed multiple of
L^(2C)*(1/V+1/r+r*log(2r)/(U*V)+log(2r)/U). Superlogarithmic U,V absorb
the first and last terms, and C' gives any saving in the other terms.
The upper product bound controls log(2r) by O(log x). -/
def MinorArcTask : Prop :=
  Erdos821.Blueprint.Analytic.integer_bilinear_statement →
  ∀ (C δ A : ℝ), 0 < C → 0 < δ → 0 < A →
    ∃ Carc K : ℝ, 0 < Carc ∧ 0 < K ∧
      ∀ᶠ x : ℝ in atTop,
        ∀ (U V θ : ℝ) (k : ℤ) (s t : Finset ℤ) (a b : ℤ → ℂ),
          Real.exp (L x ^ δ) ≤ U → Real.exp (L x ^ δ) ≤ V → U * V ≤ x ^ (2 : ℕ) →
          k ≠ 0 → |(k : ℝ)| ≤ L x ^ C →
          (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
          (∀ n ∈ t, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V) →
          (∑ n ∈ s, ‖a n‖ ^ 2) ≤ L x ^ C / U →
          (∑ n ∈ t, ‖b n‖ ^ 2) ≤ L x ^ C / V →
          (∀ (r : ℕ) (u : ℤ), 1 ≤ r → (r : ℝ) ≤ L x ^ Carc →
            L x ^ Carc / (U * V) < |θ - (u : ℝ) / r|) →
          ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * e (-(k : ℝ) * θ * n * v)‖ ≤ K * L x ^ (-A)

@[simp] theorem norm_mellin (n t : ℝ) : ‖mellin n t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

@[simp] theorem mellin_one (t : ℝ) : mellin 1 t = 1 := by
  simp [Blueprint.Analytic.mellin]

theorem mellin_mul (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    mellin (a * b) t = mellin a t * mellin b t := by
  simp [Blueprint.Analytic.mellin, Real.log_mul ha.ne' hb.ne', mul_add, Complex.exp_add]

theorem mellin_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : mellin (∏ i ∈ s, f i) t = ∏ i ∈ s, mellin (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      mellin_mul _ _ _ (hf a <| Finset.mem_insert_self _ _)
        <| Finset.prod_pos fun i hi => hf i <| Finset.mem_insert_of_mem hi,
      ih fun i hi => hf i <| Finset.mem_insert_of_mem hi]

theorem continuous_mellin (n : ℝ) : Continuous <| mellin n := by
  unfold Blueprint.Analytic.mellin
  fun_prop

section
variable (s : Finset ℕ)

theorem continuous_dp (c : ℕ → ℂ) : Continuous <| dp s c := by
  exact continuous_finsetSum _ fun n _ => continuous_const.mul <| continuous_mellin n

variable (b : ℕ → ℂ) (threshold Tmax : ℝ)

/-- The occupied cells are finite before any analytic estimate is used. -/
theorem occupied_finite :
    occupied s b threshold Tmax |>.Finite := by
  apply Set.finite_Icc (⌈-Tmax - 1⌉ : ℤ) ⌊Tmax⌋ |>.subset
  intro j hj
  obtain ⟨t, hjt, htj, ht, _⟩ := hj
  have ht' := abs_le.mp ht
  constructor
  · apply Int.ceil_le.mpr
    linarith
  · apply Int.le_floor.mpr
    linarith

/-- Each occupied cell has a witness, with its closed interval and time bound. -/
theorem occupied_witnesses :
    ∃ t : ℤ → ℝ, ∀ j ∈ occupied s b threshold Tmax,
      (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1 ∧ |t j| ≤ Tmax ∧
      threshold < ‖primePolynomial s b <| t j‖ := by
  classical
  choose t ht using fun j : occupied s b threshold Tmax => j.property
  refine ⟨fun j => if h : j ∈ occupied s b threshold Tmax then t ⟨j, h⟩ else 0, ?_⟩
  grind

end

/-- Selecting from cells with a common residue modulo three gives separated times. -/
theorem cell_times_separated (t : ℤ → ℝ) (j k : ℤ)
    (hj : (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1)
    (hk : (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1)
    (hne : j ≠ k) (hmod : j % 3 = k % 3) :
    1 ≤ |t j - t k| := by
  have hgap : j + 3 ≤ k ∨ k + 3 ≤ j := by omega
  rcases hgap with hgap | hgap
  · have hgap' : (j : ℝ) + 3 ≤ k := by exact_mod_cast hgap
    exact (le_abs_self <| -(t j - t k)).trans' (by linarith) |>.trans_eq (abs_neg _)
  · have hgap' : (k : ℝ) + 3 ≤ j := by exact_mod_cast hgap
    grind

open MeasureTheory

/-- Logarithmic Fourier inversion of a fixed positive-interval cutoff.
The cutoff frequency is chosen before the requested tail saving. Keeping
Fin 1 coordinates avoids an unnecessary measure-transport interface. -/
def MellinCutoffTask : Prop :=
  Blueprint.FourierSeparation →
  ∀ (C lo hi : ℝ) (bounds : ℕ → ℝ),
    0 < C → 0 < lo → lo < hi → (∀ j, 0 ≤ bounds j) →
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧
      ∀ A : ℝ, 0 < A → ∃ KA : ℝ, 0 < KA ∧
        ∀ᶠ x : ℝ in atTop, ∀ Ψ : ℝ → ℂ,
          CutoffBound x C lo hi Ψ bounds →
          ∃ a : (Fin 1 → ℝ) → ℂ,
            Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ L x ^ K ∧
            (∀ y : ℝ, 0 < y →
              Ψ y = ∫ ξ, a ξ * mellin y (2 * Real.pi * ξ 0)) ∧
            (∫ ξ in {ξ : Fin 1 → ℝ | L x ^ Cf < ‖ξ‖}, ‖a ξ‖) ≤
              KA * L x ^ (-A)

/-- The dyadic harmonic coefficient-square mass is O(1/P), with an explicit constant. -/
theorem harmonic_coefficient_square (s : Finset ℕ) (b : ℕ → ℂ) (P : ℝ)
    (hP : 1 ≤ P) (hs : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hb : ∀ p ∈ s, ‖b p‖ ≤ 1) :
    (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ≤ 3 / P := by
  have hPpos : 0 < P := by linarith
  have hcard : s.card ≤ ⌊2 * P⌋₊ + 1 := le_of_le_of_eq (by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr <| Nat.lt_succ_of_le <| Nat.le_floor (hs p hp).2)
      <| Finset.card_range _
  have hcardreal : (s.card : ℝ) ≤ 3 * P := by
    have hfloor := Nat.floor_le <| show 0 ≤ 2 * P by positivity
    have hcard' : (s.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  have hlocal (p : ℕ) (hp : p ∈ s) : ‖b p‖ ^ 2 / (p : ℝ) ^ 2 ≤ 1 / P ^ 2 := le_trans (div_le_div_of_nonneg_right
        (by simp [*]) <| sq_nonneg _)
      <| one_div_le_one_div_of_le (sq_pos_of_pos hPpos)
        <| pow_le_pow_left₀ hPpos.le (hs p hp).1 2
  calc
    _ ≤ (s.card : ℝ) * (1 / P ^ 2) := le_of_le_of_eq (Finset.sum_le_sum hlocal) <| by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardreal <| by positivity
    _ = _ := by field_simp

open scoped Classical

def integerAdditivePolynomial (s : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ s, a n * e (θ * n)

/-- Pure finite Fourier identities and the abstract major/minor arc bound.
No arithmetic, P5 energy, free-product law or other unfinished task is an
input. First prove integral_0^1 e(theta*n)=if n=0 then 1 else 0 from
intervalIntegral.integral_exp_mul_complex and exp_int_mul_two_pi_mul_I,
or from AddCircle Fourier orthogonality. Expand the finite sums to prove
the two identities. For the last bound split [0,1] into the finite union
of the arcs and its complement. On the complement use the pointwise
minor bound and integral Cauchy--Schwarz. On the union use norm M<=1,
nonnegative finite-union domination, and Cauchy--Schwarz on each arc;
the restricted G square integral is at most its global B bound.
Arcs crossing 0 or 1 are allowed because only their intersection with
[0,1] is used. Delta=0 and empty finite supports/arc sets are included.
Export exactly this proposition and audit all three components. -/
def FourierArcTask : Prop :=
  (∀ (s t : Finset ℤ) (a b : ℤ → ℂ) (d : ℤ),
    (∑ n ∈ s, ∑ m ∈ t, if m = n + d then star (a n) * b m else 0) =
      ∫ θ in (0 : ℝ)..1,
        star (integerAdditivePolynomial s a θ) * integerAdditivePolynomial t b θ *
          e (-θ * d)) ∧
  (∀ (s : Finset ℤ) (a : ℤ → ℂ),
    (∫ θ in (0 : ℝ)..1, ‖integerAdditivePolynomial s a θ‖ ^ 2) =
      ∑ n ∈ s, ‖a n‖ ^ 2) ∧
  (∀ (F G M : ℝ → ℂ) (centers : Finset ℝ) (Δ A B E ε : ℝ),
    Continuous F → Continuous G → Continuous M →
    0 ≤ Δ → 0 ≤ A → 0 ≤ B → 0 ≤ E → 0 ≤ ε →
    (∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 2) ≤ A →
    (∫ θ in (0 : ℝ)..1, ‖G θ‖ ^ 2) ≤ B →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ‖ ≤ 1) →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∀ c ∈ centers, Δ < |θ - c|) → ‖M θ‖ ≤ ε) →
    (∀ c ∈ centers, (∫ θ in (c - Δ)..(c + Δ), ‖F θ‖ ^ 2) ≤ E) →
    ‖∫ θ in (0 : ℝ)..1, star (F θ) * G θ * M θ‖ ≤
      ε * Real.sqrt A * Real.sqrt B +
        (centers.card : ℝ) * Real.sqrt E * Real.sqrt B)

def tupleProduct {s : Finset ℕ} {j : ℕ} (z : Fin j → ↥s) : ℕ :=
  ∏ i, (z i).val

def primePowerCoefficient (s : Finset ℕ) (b : ℕ → ℂ) (j n : ℕ) : ℂ :=
  ∑ z : Fin j → ↥s, if tupleProduct z = n then
    ∏ i, b (z i).val / (z i |>.val : ℂ) else 0

section
variable {s : Finset ℕ} {j : ℕ} (z : Fin j → ↥s)

theorem tupleProduct_pos
    (hprime : ∀ p ∈ s, p.Prime) : 0 < tupleProduct z := Finset.prod_pos fun i _ => hprime _ (z i).property |>.pos

theorem tupleProduct_le :
    tupleProduct z ≤ s.sup id ^ j := le_of_le_of_eq (Finset.prod_le_prod fun i _ => Finset.le_sup (f := id) (z i).property) <| by simp

end

/-- Expanding the power retains repeated primes and all ordered tuples. -/
theorem prime_polynomial_power (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (t : ℝ) :
    dp (Finset.Icc 1 <| s.sup id ^ j) (primePowerCoefficient s b j) t =
      primePolynomial s b t ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / (z i |>.val : ℂ)
  have hsupport (z : Fin j → ↥s) :=
    Finset.mem_Icc.mpr ⟨tupleProduct_pos z hprime, tupleProduct_le z⟩
  have hfiber (n : ℕ) : primePowerCoefficient s b j n * mellin n t =
      ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
        (tupleProduct · = n), w z * mellin (tupleProduct z) t := by
    rw [primePowerCoefficient, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : tupleProduct z = n
    · grind
    · simp only [h, ite_false, zero_mul]
  have hmellin (z : Fin j → ↥s) :
      mellin (tupleProduct z) t = ∏ i, mellin (z i).val t := by
    rw [tupleProduct, Nat.cast_prod]
    exact mellin_prod _ _ t fun i _ => by exact_mod_cast hprime _ (z i).property |>.pos
  calc
    _ = ∑ z : Fin j → ↥s, w z * mellin (tupleProduct z) t :=
      Eq.trans (by
      exact Finset.sum_congr rfl fun n _ => hfiber n) <| Finset.sum_fiberwise_of_maps_to (fun z _ => hsupport z) _
    _ = (∑ p : ↥s, b p.val / (p.val : ℂ) * mellin p.val t) ^ j := by
      simp_rw [hmellin, w, ← Finset.prod_mul_distrib]
      exact Fintype.sum_pow
        (fun p : ↥s => b p.val / (p.val : ℂ) * mellin p.val t) j |>.symm
    _ = _ := by
      congr 1
      exact Finset.sum_subtype s (by simp)
        (fun p => b p / (p : ℂ) * mellin p t) |>.symm

/-- Unique factorization bounds ordered prime-product fibers, including repeated primes. -/
theorem prime_product_fiber_card (s : Finset ℕ) (j n : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) :
    ((Finset.univ : Finset (Fin j → ↥s)).filter
      (tupleProduct · = n)).card ≤ Nat.factorial j := by
  classical
  let fiber := (Finset.univ : Finset (Fin j → ↥s)).filter (tupleProduct · = n)
  by_cases h : fiber.Nonempty
  · obtain ⟨z₀, hz₀⟩ := h
    let listOf := fun z : Fin j → ↥s => List.ofFn fun i => (z i).val
    have hcard : fiber.card ≤ (listOf z₀).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn listOf
      · intro z hz
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        apply perm_of_prod_eq_prod
        · simpa [listOf, List.prod_ofFn, tupleProduct] using
            ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz₀).2.symm)
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hprime _ (z i).property).prime
        · intro p hp
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (hprime _ (z₀ i).property).prime
      · intro z _ w _ hzw
        have hv := List.ofFn_injective hzw
        funext i
        exact Subtype.ext <| congrFun hv i
    exact hcard.trans <| by simpa only [listOf, List.length_permutations, List.length_ofFn] using
      (listOf z₀).permutations.toFinset_card_le
  · simp [fiber, Finset.not_nonempty_iff_eq_empty.mp h]

/-- A finite fiber Cauchy bound, independent of the prime-polynomial application. -/
theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ n ∈ s, f n‖ ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖f n‖ ^ 2 := le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
    sq_sum_le_card_mul_sum_sq

/-- The growing-power moment has exactly the factorial cost, for any finite index set. -/
theorem prime_polynomial_moment (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (r : Finset ℕ) :
    (∑ n ∈ r, ‖primePowerCoefficient s b j n‖ ^ 2) ≤
      Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / (z i |>.val : ℂ)
  have hlocal (n : ℕ) : ‖primePowerCoefficient s b j n‖ ^ 2 ≤
      (Nat.factorial j : ℝ) *
        ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (tupleProduct · = n), ‖w z‖ ^ 2 := by
    rw [primePowerCoefficient, ← Finset.sum_filter]
    exact le_trans (norm_sum_sq_le_card_mul_sum _ w) <| mul_le_mul_of_nonneg_right
        (by exact_mod_cast prime_product_fiber_card s j n hprime) <| by positivity
  calc
    _ ≤ (Nat.factorial j : ℝ) *
        ∑ n ∈ r, ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
          (tupleProduct · = n), ‖w z‖ ^ 2 := by
      rw [Finset.mul_sum]
      bound
    _ ≤ (Nat.factorial j : ℝ) * ∑ z : Fin j → ↥s, ‖w z‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      rw [Finset.sum_fiberwise_eq_sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg <| Finset.filter_subset _ _
      simp
    _ = _ := by
      congr 1
      simp only [w, norm_prod, norm_div, Complex.norm_natCast, ← Finset.prod_pow]
      simp only [div_pow]
      rw [← Fintype.sum_pow (fun p : ↥s => ‖b p.val‖ ^ 2 / (p.val : ℝ) ^ 2) j]
      congr 1
      exact Finset.sum_subtype s (by simp) (fun p => ‖b p‖ ^ 2 / (p : ℝ) ^ 2) |>.symm

theorem nat_mul_log_nonneg (N : ℕ) : 0 ≤ (N : ℝ) * Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    bound

/-- P1's discrete mean square applies to every prime-polynomial power with the same K. -/
theorem discrete_prime_polynomial_moment
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)
      (lo hi : ℝ) (E : Finset ℝ),
      (∀ p ∈ s, p.Prime) → lo ≤ hi →
      (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) →
      (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ E, ‖primePolynomial s b t‖ ^ (2 * j)) ≤
        K * (hi - lo + 1 + (s.sup id ^ j : ℕ) *
          Real.log (2 * (s.sup id ^ j : ℕ))) *
          Real.log (2 * (s.sup id ^ j : ℕ)) ^ 2 *
          Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j := by
  obtain ⟨K, hK, hmean⟩ := hm
  refine ⟨K, hK, ?_⟩
  intro s b j lo hi E hprime hI hE hsep
  have h := hmean (s.sup id ^ j) (primePowerCoefficient s b j) lo hi hI |>.2 E hE hsep
  have hmoment := prime_polynomial_moment s b j hprime <| Finset.Icc 1 <| s.sup id ^ j
  have hfactor : 0 ≤ K * (hi - lo + 1 + (s.sup id ^ j : ℕ) *
      Real.log (2 * (s.sup id ^ j : ℕ))) *
      Real.log (2 * (s.sup id ^ j : ℕ)) ^ 2 := by
    apply mul_nonneg
    · apply mul_nonneg hK.le
      have := nat_mul_log_nonneg <| s.sup id ^ j
      linarith
    · positivity
  calc
    _ ≤ _ :=
      le_of_eq_of_le (by
      apply Finset.sum_congr rfl
      intro t _
      rw [prime_polynomial_power s b j hprime, norm_pow, ← pow_mul, Nat.mul_comm j 2]) h
    _ ≤ _ := by
      simpa only [sqNorm, mul_assoc] using (mul_le_mul_of_nonneg_left hmoment hfactor)

/-- A separated-point estimate loses at most three when sampling closed integer cells. -/
theorem three_class_sum_bound (E : Finset ℤ) (t : ℤ → ℝ) (v : ℝ → ℝ) (M : ℝ)
    (hcell : ∀ k ∈ E, (k : ℝ) ≤ t k ∧ t k ≤ (k : ℝ) + 1)
    (hbound : ∀ J : Finset ℤ, J ⊆ E →
      (∀ k ∈ J, ∀ l ∈ J, k ≠ l → 1 ≤ |t k - t l|) →
      ∑ k ∈ J, v (t k) ≤ M) :
    ∑ k ∈ E, v (t k) ≤ 3 * M := by
  classical
  rw [← show ∑ i ∈ Finset.Ico (0 : ℤ) 3,
      ∑ k ∈ E.filter fun k => k % 3 = i, v (t k) = ∑ k ∈ E, v (t k) by
    apply Finset.sum_fiberwise_of_maps_to
    intro k _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ <| by norm_num, Int.emod_lt_of_pos _ <| by norm_num⟩]
  calc
    _ ≤ ∑ _i ∈ Finset.Ico (0 : ℤ) 3, M := by
      apply Finset.sum_le_sum
      intro i _
      apply hbound _ <| Finset.filter_subset _ _
      intro k hk l hl hkl
      obtain ⟨hkE, hkmod⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlE, hlmod⟩ := Finset.mem_filter.mp hl
      exact cell_times_separated t k l (hcell k hkE) (hcell l hlE) hkl
        <| hkmod.trans hlmod.symm
    _ = _ := by norm_num

/-- The finite high-moment bound underlying the exceptional-times lemma.
The power m is arbitrary, and the P1 mean-square constant is uniform in m. -/
theorem occupied_moment_bound
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ) (δ Tmax : ℝ),
      (∀ p ∈ s, p.Prime) → 0 ≤ δ → 0 ≤ Tmax →
      (occupied s b δ Tmax |>.ncard : ℝ) * δ ^ (2 * m) ≤
        3 * K * (2 * Tmax + 1 + (s.sup id ^ m : ℕ) *
          Real.log (2 * (s.sup id ^ m : ℕ))) *
          Real.log (2 * (s.sup id ^ m : ℕ)) ^ 2 *
          Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m := by
  classical
  obtain ⟨K, hK, hmean⟩ := discrete_prime_polynomial_moment hm
  refine ⟨K, hK, ?_⟩
  intro s b m δ Tmax hprime hδ hT
  let hfinite := occupied_finite s b δ Tmax
  let E := hfinite.toFinset
  obtain ⟨t, ht⟩ := occupied_witnesses s b δ Tmax
  have htE (k : ℤ) (hk : k ∈ E) := ht k <| by simpa [E] using hk
  let M := K * (2 * Tmax + 1 + (s.sup id ^ m : ℕ) *
      Real.log (2 * (s.sup id ^ m : ℕ))) *
      Real.log (2 * (s.sup id ^ m : ℕ)) ^ 2 *
      Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m
  have hsample : ∑ k ∈ E, ‖primePolynomial s b <| t k‖ ^ (2 * m) ≤ 3 * M := by
    apply three_class_sum_bound E t (‖primePolynomial s b ·‖ ^ (2 * m)) M
      fun k hk => ⟨htE k hk |>.1, htE k hk |>.2.1⟩
    intro J hJE hsep
    have hinj : Set.InjOn t (J : Set ℤ) := by
      intro k hk l hl hkl
      by_contra hne
      have h := hsep k hk l hl hne
      rw [hkl, sub_self, abs_zero] at h
      norm_num at h
    have htime : ∀ u ∈ J.image t, -Tmax ≤ u ∧ u ≤ Tmax := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      exact abs_le.mp (htE k <| hJE hk).2.2.1
    have h := hmean s b m (-Tmax) Tmax (J.image t) hprime (by linarith) htime <| by
      intro u hu v hv hne
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      exact hsep k hk l hl fun h => hne <| congrArg t h
    rw [Finset.sum_image hinj] at h
    simpa only [M, sub_neg_eq_add, ← two_mul] using h
  have hcard : (E.card : ℝ) * δ ^ (2 * m) ≤
      ∑ k ∈ E, ‖primePolynomial s b <| t k‖ ^ (2 * m) := le_of_eq_of_le (by simp)
      <| Finset.sum_le_sum fun k hk =>
        pow_le_pow_left₀ hδ (htE k hk).2.2.2.le _
  have h := hcard.trans hsample
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  linarith

theorem nat_log_two_nonneg (N : ℕ) : 0 ≤ Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    exact Real.log_nonneg <| by linarith

/-- The quantitative bound before selecting the growing power.
It uses only the prime dyad, bounded coefficients, and polynomial length ≤Y. -/
theorem occupied_count_bound
    (hm : Blueprint.MeanSquares := Erdos821.Classical.blueprint_meanSquares) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ)
      (P δ Tmax Y : ℝ),
      1 ≤ P → 0 < δ → 0 ≤ Tmax → Tmax ≤ Y → 1 ≤ Y →
      ((s.sup id ^ m : ℕ) : ℝ) ≤ Y →
      (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ s, ‖b p‖ ≤ 1) →
      (occupied s b δ Tmax |>.ncard : ℝ) ≤
        C * Y * (1 + Real.log (2 * Y)) ^ 3 *
          Nat.factorial m * (3 / P) ^ m / δ ^ (2 * m) := by
  classical
  obtain ⟨K, hK, hcount⟩ := occupied_moment_bound hm
  refine ⟨9 * K, by positivity, ?_⟩
  intro s b m P δ Tmax Y hP hδ hT hTY hY hNY hs hb
  let N := s.sup id ^ m
  let B := 1 + Real.log (2 * Y)
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg <| by linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hlogN := nat_log_two_nonneg N
  have hlogNY : Real.log (2 * N) ≤ Real.log (2 * Y) := by
    by_cases hN : N = 0
    · simpa [hN] using hlogY
    · gcongr
  have hbase : 2 * Tmax + 1 + N * Real.log (2 * N) ≤ 3 * Y * B := by
    have hprod := mul_le_mul hNY hlogNY hlogN (by linarith : 0 ≤ Y)
    dsimp [B]
    nlinarith
  have hsq : Real.log (2 * N) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ hlogN (by linarith) 2
  have hscale :
      3 * K * (2 * Tmax + 1 + N * Real.log (2 * N)) * Real.log (2 * N) ^ 2 *
        Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m ≤
      9 * K * Y * B ^ 3 * Nat.factorial m * (3 / P) ^ m := by
    calc
      _ ≤ 3 * K * (3 * Y * B) * B ^ 2 *
          Nat.factorial m * (3 / P) ^ m := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ <| by positivity
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hbase <| by positivity
          · exact hsq
          · positivity
          · positivity
        · exact pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity)
            (harmonic_coefficient_square s b P hP (fun p hp => hs p hp |>.2) hb) m
        · positivity
        · positivity
      _ = _ := by ring
  apply le_div_iff₀ (pow_pos hδ <| 2 * m) |>.mpr
  exact hcount s b m δ Tmax (fun p hp => hs p hp |>.1) hδ.le hT |>.trans hscale

/-- Floor choice of the growing moment, with all estimates made explicit. -/
theorem moment_power_choice (L Y P a b : ℝ)
    (hL : 1 ≤ L) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hY : 0 < Y) (hYlo : L / 2 ≤ Real.log Y) (hYhi : Real.log Y ≤ 2 * L)
    (hP : 0 < P) (hPlo : Real.exp (L ^ a) / 2 ≤ P)
    (hPhi : P ≤ Real.exp (L ^ b))
    (hsub : L ^ b + Real.log 2 ≤ L / 2) :
    let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
    1 ≤ m ∧ (2 * P) ^ m ≤ Y ∧
      (m : ℝ) ≤ 2 * L ^ (1 - a) ∧
      Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 ∧
      Real.log (m : ℝ) ≤ Real.log 2 + Real.log L := by
  dsimp only
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  have hLpos : 0 < L := by linarith
  have hpowpos := Real.rpow_pos_of_pos hLpos a
  have hdenlo : L ^ a ≤ Real.log (2 * P) := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos <| L ^ a)
      <| show Real.exp (L ^ a) ≤ 2 * P by linarith)
  have hden := hpowpos.trans_le hdenlo
  have hlogP : Real.log P ≤ L ^ b := by
    simpa only [Real.log_exp] using Real.log_le_log hP hPhi
  have hdenhi : Real.log (2 * P) ≤ Real.log 2 + L ^ b := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
    linarith
  have hlogYpos : 0 < Real.log Y := by linarith
  have hquot : 0 ≤ Real.log Y / Real.log (2 * P) := by positivity
  have hdenY : Real.log (2 * P) ≤ Real.log Y := by linarith
  have hm1 : 1 ≤ m := Nat.le_floor <| le_div_iff₀ hden |>.mpr
    <| by simpa using hdenY
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hprod :=
    le_div_iff₀ hden |>.mp <| Nat.floor_le hquot
  have hpowy : (2 * P) ^ m ≤ Y := by
    apply Real.log_le_log_iff (pow_pos (by positivity) m) hY |>.mp
    simpa only [Real.log_pow] using hprod
  have hmLa : (m : ℝ) * L ^ a ≤ 2 * L := by
    have h := mul_le_mul_of_nonneg_left hdenlo hmpos.le
    linarith
  have hdiv : 2 * L / L ^ a = 2 * L ^ (1 - a) := by
    rw [Real.rpow_sub hLpos, Real.rpow_one]
    ring
  have hmlength : (m : ℝ) ≤ 2 * L ^ (1 - a) := by
    rw [← hdiv]
    exact le_div_iff₀ hpowpos |>.mpr hmLa
  have hresid : Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 := by
    have h : Real.log Y < ((m : ℝ) + 1) * Real.log (2 * P) :=
      div_lt_iff₀ hden |>.mp <| Nat.lt_floor_add_one <| Real.log Y / Real.log (2 * P)
    conv_rhs at h => arg 2; rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
    nlinarith
  have hmL : (m : ℝ) ≤ 2 * L := by
    have hpow : L ^ (1 - a) ≤ L := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL <| show 1 - a ≤ 1 by linarith
    linarith
  have hlogm : Real.log (m : ℝ) ≤ Real.log 2 + Real.log L := by
    have h := Real.log_le_log hmpos hmL
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLpos.ne'] at h
  exact ⟨hm1, hpowy, hmlength, hresid, hlogm⟩

/-- The factorial moment bound becomes subpower after the floor choice. -/
theorem moment_numerical_bound (L Y P a b A C : ℝ)
    (hL : Real.exp 1 ≤ L) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : 0 < A) (hC : 0 < C) (hY : 0 < Y)
    (hYlo : L / 2 ≤ Real.log Y) (hYhi : Real.log Y ≤ 2 * L)
    (hP : 0 < P) (hPlo : Real.exp (L ^ a) / 2 ≤ P)
    (hPhi : P ≤ Real.exp (L ^ b)) (hsub : L ^ b + Real.log 2 ≤ L / 2) :
    let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
    C * Y * (1 + Real.log (2 * Y)) ^ 3 *
      Nat.factorial m * (3 / P) ^ m / (L ^ (-A)) ^ (2 * m) ≤
      Real.exp ((|Real.log C| + 30 + 4 * A) *
        (L ^ b + L ^ (1 - a) * Real.log L)) := by
  dsimp only
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  let B := 1 + Real.log (2 * Y)
  let R := C * Y * B ^ 3 * Nat.factorial m * (3 / P) ^ m / (L ^ (-A)) ^ (2 * m)
  have hL1 : 1 ≤ L := by
    have h : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr <| show (0 : ℝ) ≤ 1 by norm_num
    exact h.trans hL
  have hLpos : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hlogLpos : 0 ≤ Real.log L := by linarith
  obtain ⟨hm1, _, hmlength, hresid, hlogm⟩ :=
    moment_power_choice L Y P a b hL1 ha hab hb hY hYlo hYhi hP hPlo hPhi hsub
  change 1 ≤ m at hm1
  change (m : ℝ) ≤ 2 * L ^ (1 - a) at hmlength
  change Real.log Y - m * Real.log P ≤ Real.log 2 + L ^ b + m * Real.log 2 at hresid
  change Real.log (m : ℝ) ≤ Real.log 2 + Real.log L at hlogm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hfactpos : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hlogYpos : 0 < Real.log Y := by linarith
  have hlog2nonneg : 0 ≤ Real.log 2 := Real.log_nonneg <| by norm_num
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog3le : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hBpos : 0 < B := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
    linarith
  have hBup : B ≤ 4 * L := by
    dsimp [B]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
    linarith
  have hlogB : Real.log B ≤ 4 * Real.log L := by
    have h := Real.log_le_log hBpos hBup
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hLpos.ne'] at h
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hfact : Real.log (Nat.factorial m : ℝ) ≤ (m : ℝ) * (Real.log 2 + Real.log L) := by
    have hfac : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have h := Real.log_le_log hfactpos hfac
    rw [Real.log_pow] at h
    exact h.trans <| mul_le_mul_of_nonneg_left hlogm hmpos.le
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hlogR : Real.log R = Real.log C + Real.log Y + 3 * Real.log B +
      Real.log (Nat.factorial m : ℝ) + m * (Real.log 3 - Real.log P) +
      2 * A * m * Real.log L := by
    dsimp [R]
    rw [Real.log_div (by positivity) <| by positivity]
    repeat rw [Real.log_mul (by positivity) <| by positivity]
    simp only [Real.log_pow]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) hP.ne', Real.log_rpow hLpos]
    push_cast
    ring
  have hsmall : Real.log 3 + 2 * Real.log 2 ≤ 4 * Real.log L := by linarith
  have hpre : Real.log R ≤ |Real.log C| + 1 + L ^ b + 12 * Real.log L +
      (5 + 2 * A) * m * Real.log L := by
    rw [hlogR]
    have hCabs := le_abs_self <| Real.log C
    nlinarith only [hresid, hfact, hlogB, hCabs, (mul_le_mul_of_nonneg_left hsmall hmpos.le), hlog2le]
  have hunit : 1 ≤ L ^ (1 - a) := Real.one_le_rpow hL1 <| by linarith
  have hunitb : 1 ≤ L ^ b := Real.one_le_rpow hL1 <| by linarith
  have hunitlog := mul_le_mul_of_nonneg_right hunit hlogLpos
  have hlarge : (5 + 2 * A) * (m : ℝ) * Real.log L ≤
      (10 + 4 * A) * L ^ (1 - a) * Real.log L := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmlength hlogLpos) <| show 0 ≤ 5 + 2 * A by linarith
    convert h using 1 <;> ring
  have hconstant : |Real.log C| + 1 ≤ (|Real.log C| + 1) * L ^ b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hunitb
      <| show 0 ≤ |Real.log C| + 1 by positivity
  have hfinal : Real.log R ≤ (|Real.log C| + 30 + 4 * A) *
      (L ^ b + L ^ (1 - a) * Real.log L) := by
    have hpowlog : 0 ≤ L ^ (1 - a) * Real.log L := by positivity
    have hsecond : 12 * Real.log L + (5 + 2 * A) * (m : ℝ) * Real.log L ≤
        (22 + 4 * A) * (L ^ (1 - a) * Real.log L) := by
      nlinarith only [hunitlog, hlarge]
    have hcomb : Real.log R ≤ (|Real.log C| + 2) * L ^ b +
        (22 + 4 * A) * (L ^ (1 - a) * Real.log L) := by
      nlinarith only [hpre, hsecond, hconstant]
    have hcoefb := mul_le_mul_of_nonneg_right
      (show |Real.log C| + 2 ≤ |Real.log C| + 30 + 4 * A by linarith) <| Real.rpow_nonneg hLpos.le b
    nlinarith only [hcomb, hcoefb, (mul_le_mul_of_nonneg_right
      (show 22 + 4 * A ≤ |Real.log C| + 30 + 4 * A by linarith [abs_nonneg (Real.log C)])
      hpowlog)]
  have h := Real.exp_le_exp.mpr hfinal
  rw [Real.exp_log hRpos] at h
  exact h

end Erdos821.P5Core
