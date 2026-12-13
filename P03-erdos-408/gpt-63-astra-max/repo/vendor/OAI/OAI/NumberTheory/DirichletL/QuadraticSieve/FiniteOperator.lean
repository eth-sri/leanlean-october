module

public import OAI.NumberTheory.DirichletL.Arithmetic.SquarefreeDivisors

@[expose] public noncomputable section

namespace OAI
open Filter
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal UniqueFactorizationMonoid
open scoped ContDiff

namespace FiniteSieveOperator
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

section
variable (A : Matrix m n ℂ)

def operator : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq m] in
@[simp] theorem operator_apply (x : EuclideanSpace ℂ n) (i : m) :
    operator A x i = ∑ j, A i j * x j := rfl

theorem operator_conjTranspose :
    operator A.conjTranspose = (operator A).adjoint := by
  unfold operator
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

theorem operator_conjTranspose_norm :
    ‖operator A.conjTranspose‖ = ‖operator A‖ := by
  rw [operator_conjTranspose]
  exact ContinuousLinearMap.adjoint.norm_map _

end

omit [DecidableEq m] in
theorem operator_zero : operator (0 : Matrix m n ℂ) = 0 := by
  ext x i
  simp

omit [DecidableEq m] in
theorem operator_add (A B : Matrix m n ℂ) : operator (A + B) = operator A + operator B := by
  ext x i
  simp [add_mul, Finset.sum_add_distrib]

omit [DecidableEq m] in
theorem operator_smul (c : ℂ) (A : Matrix m n ℂ) : operator (c • A) = c • operator A := by
  ext x i
  simp [Finset.mul_sum, mul_assoc]

omit [DecidableEq m] in
theorem operator_sum {κ : Type*} (S : Finset κ) (A : κ → Matrix m n ℂ) :
    operator (∑ k ∈ S, A k) = ∑ k ∈ S, operator (A k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [operator_zero]
  | @insert a S ha ih => simp only [Finset.sum_insert ha, operator_add, ih]

omit [DecidableEq m] in
theorem diagonal_twist_norm_le (A : Matrix m n ℂ) (l : m → ℂ) (r : n → ℂ)
    (hl : ∀ i, ‖l i‖ ≤ 1) (hr : ∀ j, ‖r j‖ ≤ 1) :
    ‖operator fun i j => l i * A i j * r j‖ ≤ ‖operator A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ <| norm_nonneg _
  intro x
  let y := WithLp.toLp 2 fun j => r j * x j
  have hy : ‖y‖ ≤ ‖x‖ := by
    apply sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro j _
    change ‖r j * x j‖ ^ 2 ≤ ‖x j‖ ^ 2
    apply pow_le_pow_left₀ <| norm_nonneg _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) <| hr j
  have heq (i : m) : operator (fun i j => l i * A i j * r j) x i = l i * operator A y i := by
    simp only [operator_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change l i * A i j * r j * x j = l i * (A i j * (r j * x j))
    ring
  have hz : ‖operator (fun i j => l i * A i j * r j) x‖ ≤ ‖operator A y‖ := by
    apply sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [heq, norm_mul]
    apply pow_le_pow_left₀ <| by positivity
    exact mul_le_of_le_one_left (norm_nonneg _) <| hl i
  exact hz.trans ((operator A).le_opNorm y |>.trans
    (mul_le_mul_of_nonneg_left hy <| norm_nonneg _))

omit [DecidableEq m] in
theorem separated_phase_norm_le {κ : Type*} [Fintype κ]
    (A B : Matrix m n ℂ) (c : κ → ℂ) (l : κ → m → ℂ) (r : κ → n → ℂ)
    (hl : ∀ k i, ‖l k i‖ ≤ 1) (hr : ∀ k j, ‖r k j‖ ≤ 1)
    (heq : ∀ i j, A i j = ∑ k, c k * (l k i * B i j * r k j)) :
    ‖operator A‖ ≤ (∑ k, ‖c k‖) * ‖operator B‖ := by
  let T := fun k i j => l k i * B i j * r k j
  have hOp : operator A = ∑ k, c k • operator (T k) := Eq.trans
      (congrArg operator <| by
        ext i j
        rw [Matrix.sum_apply]
        exact heq i j)
      <| Eq.trans (operator_sum _ _) <| Finset.sum_congr rfl fun k _ => operator_smul (c k) <| T k
  rw [hOp]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ :=
      le_of_le_of_eq (by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (diagonal_twist_norm_le B (l k) (r k) (hl k) <| hr k)
        <| norm_nonneg _) (Finset.sum_mul ..).symm

omit [DecidableEq m] in
theorem energy_bound (A : Matrix m n ℂ) (u : n → ℂ) :
    (∑ i, ‖∑ j, A i j * u j‖ ^ 2) ≤ ‖operator A‖ ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  let x := WithLp.toLp 2 u
  have hs := pow_le_pow_left₀ (norm_nonneg _) (operator A |>.le_opNorm x) 2
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq, operator_apply, x, PiLp.toLp_apply] using hs

end FiniteSieveOperator

section

namespace QuadraticInitialBound
open RayFourExpansion

variable {ι m n : Type*}

def quadraticMatrix (p : ι → O) [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (rows : m → Finset ι) (cols : n → Finset ι) : Matrix m n ℂ :=
  fun i j => quadraticSymbol p hg (cols j) <| rows i

def quadraticSieveNorm [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (p : ι → O) [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (rows : m → Finset ι) (cols : n → Finset ι) : ℝ :=
  ‖FiniteSieveOperator.operator <| quadraticMatrix p hg rows cols‖ ^ 2

variable [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯) (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
  (rows : m → Finset ι) (cols : n → Finset ι)
include hp hcop hc

theorem quadratic_matrix_norm_reverse_le :
    ‖FiniteSieveOperator.operator <| quadraticMatrix p hg rows cols‖ ≤
      512 * ‖FiniteSieveOperator.operator <| quadraticMatrix p hg cols rows‖ := by
  let A := quadraticMatrix p hg rows cols
  let B := quadraticMatrix p hg cols rows |>.conjTranspose
  let c : RayCharacter × RayCharacter → ℂ := fun k => crossCoeff k.1 k.2
  let l : RayCharacter × RayCharacter → m → ℂ := fun k i =>
    rayCharacter k.2 <| ∏ s ∈ rows i, p s
  let r : RayCharacter × RayCharacter → n → ℂ := fun k j =>
    rayCharacter k.1 <| ∏ s ∈ cols j, p s
  have hB (i : m) (j : n) : B i j = quadraticSymbol p hg (rows i) (cols j) := by
    change star (quadraticSymbol p hg (rows i) <| cols j) = _
    exact quadraticRow_star _ _ _ _
  have hl (k : RayCharacter × RayCharacter) (i : m) : ‖l k i‖ ≤ 1 :=
    FiniteRayExpansion.norm_char_le_one k.2 _
  have hr (k : RayCharacter × RayCharacter) (j : n) : ‖r k j‖ ≤ 1 :=
    FiniteRayExpansion.norm_char_le_one k.1 _
  have hA (i : m) (j : n) : A i j = ∑ k, c k * (l k i * B i j * r k j) := by
    rw [hB, Fintype.sum_prod_type]
    change quadraticSymbol p hg (cols j) (rows i) = _
    rw [quadraticSymbol_reciprocity_characters p hp hcop hg hc]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro η _
    dsimp [c, l, r]
    ring
  calc
    _ ≤ 512 * ‖FiniteSieveOperator.operator B‖ := le_trans (FiniteSieveOperator.separated_phase_norm_le A B c l r hl hr hA) <| mul_le_mul_of_nonneg_right (by
        simpa only [c, Fintype.sum_prod_type] using crossCoeff_sum_norm_le) <| norm_nonneg _
    _ = _ := by
      rw [FiniteSieveOperator.operator_conjTranspose_norm]

theorem quadraticSieveNorm_reverse_le :
    quadraticSieveNorm p hg rows cols ≤ 262144 * quadraticSieveNorm p hg cols rows := by
  simpa only [quadraticSieveNorm, mul_pow, show (512 : ℝ) ^ 2 = 262144 by norm_num] using (pow_le_pow_left₀ (norm_nonneg _)
    (quadratic_matrix_norm_reverse_le p hp hcop hg hc rows cols) 2)

end QuadraticInitialBound
open IdealMobiusDivisorSum

namespace IdealDivisorBound

abbrev O := ActualEisensteinCubic.O

theorem divisor_ne_zero {I J : Ideal O} (hI : I ≠ ⊥) (hJ : J ∈ idealDivisors I) : J ≠ 0 := by
  intro hz
  have hd := mem_idealDivisors hI |>.mp hJ
  rw [hz, zero_dvd_iff] at hd
  exact hI hd

theorem divisor_card_le_product (I : Ideal O) (hI : I ≠ ⊥) :
    (idealDivisors I).card ≤
      ∏ P ∈ primeSupport I, ((normalizedFactors I).count P + 1) := by
  change (idealDivisors I).card ≤
    ∏ P ∈ normalizedFactors I |>.toFinset, ((normalizedFactors I).count P + 1)
  rw [← Multiset.card_Iic]
  apply Finset.card_le_card_of_injOn normalizedFactors
  · intro J hJ
    change normalizedFactors J ∈ Finset.Iic (normalizedFactors I)
    rw [Finset.mem_Iic]
    exact dvd_iff_normalizedFactors_le_normalizedFactors
      (divisor_ne_zero hI hJ) hI |>.mp <| mem_idealDivisors hI |>.mp hJ
  · intro J hJ K hK he
    exact Eq.trans (Ideal.prod_normalizedFactors_eq_self <| divisor_ne_zero hI hJ).symm <| Eq.trans (congrArg Multiset.prod he) <| Ideal.prod_normalizedFactors_eq_self <| divisor_ne_zero hI hK

theorem linear_le_geometric (b : ℝ) (hb : 1 < b) (n : ℕ) :
    (n : ℝ) + 1 ≤ (1 + (b - 1)⁻¹) * b ^ n := by
  have hn := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ b by linarith) n
  have hn' : (n : ℝ) ≤ b ^ n / (b - 1) := by
    apply le_div_iff₀ (sub_pos.mpr hb) |>.mpr
    linarith
  have h1 : (1 : ℝ) ≤ b ^ n := one_le_pow₀ hb.le
  grind

theorem support_norm_two_le {I P : Ideal O} (hP : P ∈ primeSupport I) :
    2 ≤ Ideal.absNorm P := by
  have hp := support_prime hP
  have h0 : Ideal.absNorm P ≠ 0 := fun h => hp.ne_zero <| Ideal.absNorm_eq_zero_iff.mp h
  have h1 : Ideal.absNorm P ≠ 1 := by
    intro h
    have ht := Ideal.absNorm_eq_one_iff.mp h
    apply hp.not_isUnit
    rw [ht]
    simpa only [Ideal.one_eq_top] using (show IsUnit (1 : Ideal O) from isUnit_one)
  omega

theorem norm_factor_product (I : Ideal O) (hI : I ≠ ⊥) :
    (∏ P ∈ primeSupport I, 𝒩 P ^ (normalizedFactors I).count P) =
      Ideal.absNorm I := by
  have he := congrArg (fun J => 𝒩 J)
    <| Ideal.prod_normalizedFactors_eq_self hI
  rw [Finset.prod_multiset_count] at he
  simpa only [primeSupport, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] using he

theorem ideal_divisor_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal O, I ≠ ⊥ →
      (idealDivisors I |>.card : ℝ) ≤ C * 𝒩 I ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| tendsto_rpow_atTop hε |>.comp tendsto_natCast_atTop_atTop |>.eventually <| eventually_ge_atTop (2 : ℝ)
  let small :=
    Ideal.finite_setOfPred_absNorm_le (S := O) N |>.toFinset
  let b := (2 : ℝ) ^ ε
  have hb : 1 < b := by
    dsimp [b]
    exact Real.one_lt_rpow (by norm_num) hε
  let c := 1 + (b - 1)⁻¹
  have hc : 1 ≤ c := by
    dsimp [c]
    have hi : 0 ≤ (b - 1)⁻¹ := inv_nonneg.mpr <| sub_nonneg.mpr hb.le
    linarith
  refine ⟨c ^ small.card, by positivity, ?_⟩
  intro I hI
  let S := primeSupport I
  let e := normalizedFactors I |>.count
  have hfac (P : Ideal O) (hP : P ∈ S) :
      ((e P + 1 : ℕ) : ℝ) ≤
        (if P ∈ small then c else 1) * (𝒩 P ^ ε) ^ e P := by
    have hbase : b ≤ 𝒩 P ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast support_norm_two_le hP) hε.le
    by_cases hp : P ∈ small
    · rw [ite_eq_left hp]
      have hl : ((e P + 1 : ℕ) : ℝ) ≤ c * b ^ e P := by
        simpa only [Nat.cast_add, Nat.cast_one, c] using (linear_le_geometric b hb <| e P)
      apply hl.trans
      gcongr
    · rw [ite_eq_right hp, one_mul]
      have hn : N ≤ Ideal.absNorm P := by
        have : ¬ Ideal.absNorm P ≤ N := fun h => hp <| by simpa [small] using h
        omega
      exact le_trans (by
          have hh := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) <| e P
          norm_num at hh ⊢
          linarith)
        <| pow_le_pow_left₀ (by norm_num) (hN _ hn) _
  have hprod := Finset.prod_le_prod₀
    (fun P (_ : P ∈ S) => (by positivity : (0 : ℝ) ≤ ((e P + 1 : ℕ) : ℝ))) hfac
  have hconst : (∏ P ∈ S, if P ∈ small then c else 1) ≤ c ^ small.card := by
    rw [show (∏ P ∈ S, if P ∈ small then c else 1) = c ^ (S ∩ small).card by
      simp []]
    exact pow_le_pow_right₀ hc <| Finset.card_le_card Finset.inter_subset_right
  have hpow : (∏ P ∈ S, (𝒩 P ^ ε) ^ e P) =
      𝒩 I ^ ε := by
    calc
      _ = ∏ P ∈ S, (𝒩 P ^ e P) ^ ε := by
        apply Finset.prod_congr rfl
        intro P hP
        rw [← Real.rpow_natCast, ← Real.rpow_mul <| by positivity,
          ← Real.rpow_natCast, ← Real.rpow_mul <| by positivity]
        rw [mul_comm]
      _ = _ := Eq.trans (Real.finsetProd_rpow S _ (fun _ _ => by positivity) ε) <| by rw [norm_factor_product I hI]
  have hcard : (idealDivisors I |>.card : ℝ) ≤ ∏ P ∈ S, ((e P + 1 : ℕ) : ℝ) := by
    exact_mod_cast divisor_card_le_product I hI
  apply hcard.trans
  rw [Finset.prod_mul_distrib, hpow] at hprod
  exact hprod.trans <| mul_le_mul_of_nonneg_right hconst <| by positivity

end IdealDivisorBound

end

namespace FirstPassCubeLabels

theorem conductorExponent_val (parityBit ε₁ ε₂ : Bool) :
    (conductorExponent parityBit ε₁ ε₂).val = (bit ε₁ + 5 * bit ε₂ + 3 * bit parityBit) % 6 := by
  cases parityBit <;> cases ε₁ <;> cases ε₂ <;> decide

theorem cube_pair_exponent_mod (m₁ m₂ : ℕ) (ε₁ ε₂ : Bool) :
    (bit ε₁ + 5 * bit ε₂ + 3 * m₁ + 15 * m₂) % 6 =
      (conductorExponent (parity <| m₁ + m₂) ε₁ ε₂).val := by
  have hmod := Nat.mod_lt (m₁ + m₂) (by decide : 0 < 2)
  rw [conductorExponent_val]
  cases ε₁ <;> cases ε₂ <;> by_cases h : (m₁ + m₂) % 2 = 1 <;>
    norm_num [parity, bit, h] <;> omega

section
variable (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P) (m₁ m₂ : ℕ) (ε₁ ε₂ : Bool)

def cubePairLocal (z : O) : ℂ :=
  let q := canonicalSextic P hg <| Ideal.Quotient.mk P z
  q ^ bit ε₁ * star (q ^ bit ε₂) * q ^ (3 * m₁) * star (q ^ (3 * m₂))

theorem cubePairLocal_eq_character (hm : 0 < m₁ + m₂ + bit ε₁ + bit ε₂) (z : O) :
    cubePairLocal P hg m₁ m₂ ε₁ ε₂ z =
      (canonicalSextic P hg ^ (conductorExponent (parity <| m₁ + m₂) ε₁ ε₂).val)
        (Ideal.Quotient.mk P z) := by
  let q := canonicalSextic P hg <| Ideal.Quotient.mk P z
  have hleft : cubePairLocal P hg m₁ m₂ ε₁ ε₂ z =
      q ^ (bit ε₁ + 5 * bit ε₂ + 3 * m₁ + 15 * m₂) := by
    change q ^ bit ε₁ * star (q ^ bit ε₂) * q ^ (3 * m₁) * star (q ^ (3 * m₂)) = _
    simp only [star_pow, show star q = q ^ 5 by
      have hs := canonicalSextic_conj_as_row_label P hg z
      change star q = q * q ^ 4 at hs
      rw [hs]
      ring, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hleft]
  by_cases hz : z ∈ P
  · rw [show q = 0 by
        change canonicalSextic P hg (Ideal.Quotient.mk P z) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero], Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero]
    exact zero_pow <| by omega
  · have hu : IsUnit <| Ideal.Quotient.mk P z := by
      let : Field <| O ⧸ P := Ideal.Quotient.field P
      exact isUnit_iff_ne_zero.mpr fun h => hz <| Ideal.Quotient.eq_zero_iff_mem.mp h
    have h6 : q ^ 6 = 1 := by
      have h := canonicalSextic_sixth_power_mask P hg z
      simp only [map_pow, ite_eq_right hz] at h
      exact h
    rw [pow_eq_pow_mod _ h6, cube_pair_exponent_mod]
    exact MulChar.pow_apply_coe _ _ hu.unit |>.symm

end

variable {κ : Type*}

section
variable (B : Finset κ) (v₁ v₂ : κ → ℕ) (ε₁ ε₂ : κ → Bool)

def cubeConductorSupport : Finset κ :=
  B.filter fun j => conductorExponent (parity <| v₁ j + v₂ j) (ε₁ j) (ε₂ j) ≠ 0

def cubePrincipalSupport : Finset κ :=
  B.filter fun j => conductorExponent (parity <| v₁ j + v₂ j) (ε₁ j) (ε₂ j) = 0

end

variable (P : κ → Ideal O) [∀ j, P j |>.IsMaximal]

section
variable (hg : ∀ j, lambda ∉ P j) (B : Finset κ)

def multiplicityRow (v : κ → ℕ) (z : O) : ℂ :=
  ∏ j ∈ B, canonicalSextic (P j) (hg j) (Ideal.Quotient.mk (P j) z) ^ v j

def cubePairRow (v₁ v₂ : κ → ℕ)
    (ε₁ ε₂ : κ → Bool) (z : O) : ℂ :=
  finiteSquarefreeRow P hg (B.filter fun j => ε₁ j) z *
    star (finiteSquarefreeRow P hg (B.filter fun j => ε₂ j) z) *
    multiplicityRow P hg B v₁ z ^ 3 * star (multiplicityRow P hg B v₂ z ^ 3)

private theorem row_filter_eq_power_product (ε : κ → Bool) (z : O) :
    finiteSquarefreeRow P hg (B.filter fun j => ε j) z =
      ∏ j ∈ B, canonicalSextic (P j) (hg j) (Ideal.Quotient.mk (P j) z) ^ bit (ε j) := by
  simp only [finiteSquarefreeRow, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  cases ε j <;> simp [bit]

theorem cubePairRow_eq_product (v₁ v₂ : κ → ℕ) (ε₁ ε₂ : κ → Bool) (z : O) :
    cubePairRow P hg B v₁ v₂ ε₁ ε₂ z =
      ∏ j ∈ B, cubePairLocal (P j) (hg j) (v₁ j) (v₂ j) (ε₁ j) (ε₂ j) z := by
  simp only [cubePairRow, row_filter_eq_power_product, multiplicityRow,
    ← Finset.prod_pow, star_prod, ← Finset.prod_mul_distrib, ← pow_mul]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [cubePairLocal, Nat.mul_comm]

end

private theorem principal_product_eq_mask (B : Finset κ) (z : O) :
    (∏ j ∈ B, (1 : MulChar (O ⧸ P j) ℂ) (Ideal.Quotient.mk (P j) z)) =
      rowCoprimeMask P B z := by
  by_cases h : ∃ j ∈ B, z ∈ P j
  · rw [rowCoprimeMask, ite_eq_left h]
    obtain ⟨j, hj, hz⟩ := h
    apply Finset.prod_eq_zero hj
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero]
  · rw [rowCoprimeMask, ite_eq_right h]
    apply Finset.prod_eq_one
    intro j hj
    apply MulChar.one_apply
    let := Ideal.Quotient.field <| P j
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => h ⟨j, hj, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩

theorem cubePairRow_conductor_selection (hg : ∀ j, lambda ∉ P j)
    (B : Finset κ) (v₁ v₂ : κ → ℕ) (ε₁ ε₂ : κ → Bool)
    (hcover : ∀ j ∈ B, 0 < v₁ j + v₂ j + bit (ε₁ j) + bit (ε₂ j)) (z : O) :
    cubePairRow P hg B v₁ v₂ ε₁ ε₂ z =
      rowCoprimeMask P (cubePrincipalSupport B v₁ v₂ ε₁ ε₂) z *
        finiteSexticRow (fun j : cubeConductorSupport B v₁ v₂ ε₁ ε₂ => P j.val)
          (fun j => hg j.val)
          (fun j => conductorExponent (parity <| v₁ j.val + v₂ j.val)
            (ε₁ j.val) (ε₂ j.val) |>.val) z := by
  let e := fun j => conductorExponent (parity <| v₁ j + v₂ j) (ε₁ j) <| ε₂ j
  let f := fun j => (canonicalSextic (P j) (hg j) ^ (e j).val) <| Ideal.Quotient.mk (P j) z
  have hlocal : cubePairRow P hg B v₁ v₂ ε₁ ε₂ z = ∏ j ∈ B, f j := by
    rw [cubePairRow_eq_product]
    apply Finset.prod_congr rfl
    intro j hj
    exact cubePairLocal_eq_character (P j) (hg j) (v₁ j) (v₂ j)
      (ε₁ j) (ε₂ j) (hcover j hj) z
  have hzero : (∏ j ∈ B.filter (e · = 0), f j) =
      rowCoprimeMask P (cubePrincipalSupport B v₁ v₂ ε₁ ε₂) z := by
    rw [← principal_product_eq_mask]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [f, Finset.mem_filter.mp hj |>.2, ZMod.val_zero, pow_zero]
  rw [hlocal, ← Finset.prod_filter_mul_prod_filter_not B (e · = 0) f, hzero]
  congr 1
  exact Finset.prod_coe_sort (s := cubeConductorSupport B v₁ v₂ ε₁ ε₂) (f := f) |>.symm

end FirstPassCubeLabels

end OAI
