module

public import OAI.NumberTheory.DirichletL.Arithmetic.SquarefreeDivisors

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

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

section
variable {κ : Type*}

omit [DecidableEq m] in
theorem operator_sum (S) (A : κ → Matrix m n ℂ) :
    operator (∑ k ∈ S, A k) = ∑ k ∈ S, operator (A k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [operator_zero]
  | @insert a S ha ih => simp only [Finset.sum_insert ha, operator_add, ih]

omit [DecidableEq m] in
theorem separated_phase_norm_le [Fintype κ]
    (A B) (c : κ → ℂ) (l : κ → m → ℂ) (r : κ → n → ℂ)
    (hl : ∀ k i, ‖l k i‖ ≤ 1) (hr : ∀ k j, ‖r k j‖ ≤ 1)
    (heq : ∀ i j, A i j = ∑ k, c k * (l k i * B i j * r k j)) :
    ‖operator A‖ ≤ (∑ k, ‖c k‖) * ‖operator B‖ := by
  let T : κ → Matrix m n ℂ := fun k i j => l k i * B i j * r k j
  rw [show operator A = ∑ k, c k • operator (T k) by
      calc
        _ = _ := congrArg operator (by
            ext i j
            rw [Matrix.sum_apply]
            exact heq i j)
        _ = _ := operator_sum _ _
        _ = _ := Finset.sum_congr rfl (fun k _ => show operator (c k • T k) = c k • operator (T k) by
            ext x i
            simp [Finset.mul_sum, mul_assoc])]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (by
          apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro x
          let y : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => (r k) j * x j)
          have heq (i : m) : operator (fun i j => (l k) i * B i j * (r k) j) x i = (l k) i * operator B y i := by
            simp only [operator_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            change (l k) i * B i j * (r k) j * x j = (l k) i * (B i j * ((r k) j * x j))
            ring
          exact (show ‖operator (fun i j => (l k) i * B i j * (r k) j) x‖ ≤ ‖operator B y‖ by
              apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              apply Finset.sum_le_sum
              intro i _
              rw [heq, norm_mul]
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_of_le_one_left (norm_nonneg _) ((hl k) i)).trans ((operator B).le_opNorm y |>.trans
            (mul_le_mul_of_nonneg_left (by
                apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                apply Finset.sum_le_sum
                intro j _
                apply pow_le_pow_left₀ (norm_nonneg _)
                rw [norm_mul]
                exact mul_le_of_le_one_left (norm_nonneg _) ((hr k) j)) (norm_nonneg _))))
        (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end

omit [DecidableEq m] in
theorem energy_bound (A : Matrix m n ℂ) (u : n → ℂ) :
    ∑ i, ‖∑ j, A i j * u j‖ ^ 2 ≤ ‖operator A‖ ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 u
  have h := (operator A).le_opNorm x
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq, operator_apply, x, PiLp.toLp_apply] using pow_le_pow_left₀ (norm_nonneg _) h 2

end FiniteSieveOperator

section

namespace QuadraticInitialBound

open RayFourExpansion

variable {ι m n : Type*}

def quadraticMatrix
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (rows : m → Finset ι) (cols : n → Finset ι) : Matrix m n ℂ :=
  fun i j => quadraticSymbol p hg (cols j) (rows i)

def quadraticSieveNorm [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (rows : m → Finset ι) (cols : n → Finset ι)  :=
  ‖FiniteSieveOperator.operator (quadraticMatrix p hg rows cols)‖ ^ 2

theorem quadraticSieveNorm_reverse_le [Fintype ι] [DecidableEq ι]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (rows : m → Finset ι) (cols : n → Finset ι) :
    quadraticSieveNorm p hg rows cols ≤ 262144 * quadraticSieveNorm p hg cols rows := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (by
        let A := quadraticMatrix p hg rows cols
        let B := (quadraticMatrix p hg cols rows).conjTranspose
        let c : RayCharacter × RayCharacter → ℂ := fun k => crossCoeff k.1 k.2
        let l : RayCharacter × RayCharacter → m → ℂ := fun k i =>
          rayCharacter k.2 (∏ s ∈ rows i, p s)
        let r : RayCharacter × RayCharacter → n → ℂ := fun k j =>
          rayCharacter k.1 (∏ s ∈ cols j, p s)
        have hB (i : m) (j : n) : B i j = quadraticSymbol p hg (rows i) (cols j) := by
          exact quadraticRow_star _ _ _ _
        have hl (k : RayCharacter × RayCharacter) (i : m) : ‖l k i‖ ≤ 1 :=
          FiniteRayExpansion.norm_char_le_one k.2 _
        have hr (k : RayCharacter × RayCharacter) (j : n) : ‖r k j‖ ≤ 1 :=
          FiniteRayExpansion.norm_char_le_one k.1 _
        have hA (i : m) (j : n) : A i j = ∑ k, c k * (l k i * B i j * r k j) := by
          rw [hB, Fintype.sum_prod_type]
          change quadraticSymbol p hg (cols j) (rows i) = _
          rw [quadraticSymbol_reciprocity_characters p hp hcop hg hc]
          grind
        calc
          _ ≤ _ :=
            FiniteSieveOperator.separated_phase_norm_le A B c l r hl hr hA
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (by simpa only [c, Fintype.sum_prod_type] using crossCoeff_sum_norm_le) (norm_nonneg _)
          _ = _ := by
            rw [FiniteSieveOperator.operator_conjTranspose_norm]) 2
  simpa only [quadraticSieveNorm, mul_pow, show (512 : ℝ) ^ 2 = 262144 by norm_num] using h

end QuadraticInitialBound

open IdealMobiusDivisorSum

namespace IdealDivisorBound

abbrev O := ActualEisensteinCubic.O

theorem divisor_ne_zero {I J : Ideal O} (hI : I ≠ ⊥) (hJ : J ∈ idealDivisors I) : J ≠ 0 := by
  intro hz
  have hd := (mem_idealDivisors hI).mp hJ
  rw [hz, zero_dvd_iff] at hd
  exact hI hd

theorem ideal_divisor_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal O, I ≠ ⊥ →
      (idealDivisors I).card ≤ C * Ideal.absNorm I ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2))
  let small : Finset (Ideal O) :=
    (Ideal.finite_setOfPred_absNorm_le (S := O) N).toFinset
  let b : ℝ := 2 ^ ε
  have hb : 1 < b := by
    dsimp [b]
    exact Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (b - 1)⁻¹
  have hc : 1 ≤ c := by
    have hi : 0 ≤ (b - 1)⁻¹ := by positivity
    linarith
  refine ⟨c ^ small.card, by positivity, ?_⟩
  intro I hI
  let S := primeSupport I
  let e := (normalizedFactors I).count
  have hfac (P : Ideal O) (hP : P ∈ S) :
      (e P + 1 : ℕ) ≤
        (if P ∈ small then c else 1) * (Ideal.absNorm P ^ ε) ^ e P := by
    have hbase : b ≤ Ideal.absNorm P ^ ε :=
      Real.rpow_le_rpow (by norm_num) (show (2 : ℝ) ≤ Ideal.absNorm P by exact_mod_cast (by
          have hp := support_prime hP
          have h0 : Ideal.absNorm P ≠ 0 := by
            intro h
            exact hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
          have h1 : Ideal.absNorm P ≠ 1 := by
            intro h
            apply hp.not_isUnit
            rw [Ideal.absNorm_eq_one_iff.mp h]
            simp
          omega)) hε.le
    by_cases hp : P ∈ small
    · rw [ite_eq_left hp]
      have hlin := show (e P : ℝ) + 1 ≤ (1 + (b - 1)⁻¹) * b ^ e P by
          have hn := one_add_mul_sub_le_pow (show -1 ≤ b by linarith) (e P)
          have hn' : e P ≤ b ^ e P / (b - 1) := by
            apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
            linarith
          have h1 : 1 ≤ b ^ e P := one_le_pow₀ hb.le
          grind
      apply (show ((e P + 1 : ℕ) : ℝ) ≤ c * b ^ e P by grind).trans
      gcongr
    · rw [ite_eq_right hp, one_mul]
      calc
        _ ≤ _ := by
          have hh := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) (e P)
          grind
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hN _ (by
            have : ¬ Ideal.absNorm P ≤ N := fun h => hp (by simpa [small] using h)
            omega)) _
  have hprod := Finset.prod_le_prod₀
    (fun P _ => (by positivity)) hfac
  have hconst : (∏ P ∈ S, if P ∈ small then c else 1) ≤ c ^ small.card := by
    rw [show (∏ P ∈ S, if P ∈ small then c else 1) = c ^ (S ∩ small).card by simp []]
    exact pow_le_pow_right₀ hc (Finset.card_le_card Finset.inter_subset_right)
  apply (show (idealDivisors I).card ≤ ∏ P ∈ S, ((e P + 1 : ℕ) : ℝ) by exact_mod_cast (by
      change (idealDivisors I).card ≤
        ∏ P ∈ (normalizedFactors I).toFinset, ((normalizedFactors I).count P + 1)
      rw [← Multiset.card_Iic]
      apply Finset.card_le_card_of_injOn normalizedFactors
      · intro J hJ
        change normalizedFactors J ∈ Finset.Iic (normalizedFactors I)
        rw [Finset.mem_Iic]
        exact (dvd_iff_normalizedFactors_le_normalizedFactors
          (divisor_ne_zero hI hJ) hI).mp ((mem_idealDivisors hI).mp hJ)
      · intro J hJ K hK he
        calc
          J = _ := (Ideal.prod_normalizedFactors_eq_self (divisor_ne_zero hI hJ)).symm
          _ = _ := congrArg Multiset.prod he
          _ = K := Ideal.prod_normalizedFactors_eq_self (divisor_ne_zero hI hK))).trans
  rw [Finset.prod_mul_distrib, show ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ ε) ^ e P = (Ideal.absNorm I : ℝ) ^ ε by
      calc
        _ = ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ e P) ^ ε := by
          apply Finset.prod_congr rfl
          intro P hP
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          ring
        _ = (∏ P ∈ S, (Ideal.absNorm P : ℝ) ^ e P) ^ ε :=
          Real.finsetProd_rpow S _ (fun _ _ => by positivity) ε
        _ = _ := by rw [show ∏ P ∈ primeSupport I, (Ideal.absNorm P : ℝ) ^ (normalizedFactors I).count P = Ideal.absNorm I by
            have he := congrArg (fun J : Ideal O => (Ideal.absNorm J : ℝ))
              (Ideal.prod_normalizedFactors_eq_self hI)
            rw [Finset.prod_multiset_count] at he
            simpa only [primeSupport, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] using he]] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

end IdealDivisorBound

end

namespace FirstPassCubeLabels

theorem conductorExponent_val (parityBit ε₁ ε₂) :
    (conductorExponent parityBit ε₁ ε₂).val = (bit ε₁ + 5 * bit ε₂ + 3 * bit parityBit) % 6 := by
  cases parityBit <;> cases ε₁ <;> cases ε₂ <;> decide

theorem cube_pair_exponent_mod (m₁ m₂) (ε₁ ε₂) :
    (bit ε₁ + 5 * bit ε₂ + 3 * m₁ + 15 * m₂) % 6 =
      (conductorExponent (parity (m₁ + m₂)) ε₁ ε₂).val := by
  rw [conductorExponent_val]
  cases ε₁ <;> cases ε₂ <;> by_cases h : (m₁ + m₂) % 2 = 1 <;>
    norm_num [parity, bit, h] <;> omega

section
variable (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P) (m₁ m₂ : ℕ) (ε₁ ε₂ : Bool)

def cubePairLocal (z)  :=
  let q := canonicalSextic P hg (Ideal.Quotient.mk P z)
  q ^ bit ε₁ * star (q ^ bit ε₂) * q ^ (3 * m₁) * star (q ^ (3 * m₂))

theorem cubePairLocal_eq_character (hm : 0 < m₁ + m₂ + bit ε₁ + bit ε₂) (z) :
    cubePairLocal P hg m₁ m₂ ε₁ ε₂ z =
      (canonicalSextic P hg ^ (conductorExponent (parity (m₁ + m₂)) ε₁ ε₂).val)
        (Ideal.Quotient.mk P z) := by
  let q := canonicalSextic P hg (Ideal.Quotient.mk P z)
  rw [show cubePairLocal P hg m₁ m₂ ε₁ ε₂ z = q ^ (bit ε₁ + 5 * bit ε₂ + 3 * m₁ + 15 * m₂) by
      change q ^ bit ε₁ * star (q ^ bit ε₂) * q ^ (3 * m₁) * star (q ^ (3 * m₂)) = _
      simp only [star_pow, show star q = q ^ 5 by
          have hs := canonicalSextic_conj_as_row_label P hg z
          grind, ← pow_mul, ← pow_add]
      congr 1
      omega]
  by_cases hz : z ∈ P
  · rw [show q = 0 by
        change canonicalSextic P hg (Ideal.Quotient.mk P z) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero], Ideal.Quotient.eq_zero_iff_mem.mpr hz, MulChar.map_zero]
    exact zero_pow (by omega)
  · rw [pow_eq_pow_mod _ (show q ^ 6 = 1 by
        have h := canonicalSextic_sixth_power_mask P hg z
        grind), cube_pair_exponent_mod]
    exact (MulChar.pow_apply_coe _ _ (show IsUnit (Ideal.Quotient.mk P z) by
        let : Field (O ⧸ P) := Ideal.Quotient.field P
        exact isUnit_iff_ne_zero.mpr (fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h))).unit).symm

end

variable {κ : Type*}

section
variable (B : Finset κ) (v₁ v₂ : κ → ℕ) (ε₁ ε₂ : κ → Bool)

def cubeConductorSupport  :=
  B.filter (fun j => conductorExponent (parity (v₁ j + v₂ j)) (ε₁ j) (ε₂ j) ≠ 0)

def cubePrincipalSupport  :=
  B.filter (fun j => conductorExponent (parity (v₁ j + v₂ j)) (ε₁ j) (ε₂ j) = 0)

end

variable (P : κ → Ideal O) [∀ j, (P j).IsMaximal]

section
variable (hg : ∀ j, lambda ∉ P j) (B : Finset κ)

def multiplicityRow (v : κ → ℕ) (z)  :=
  ∏ j ∈ B, canonicalSextic (P j) (hg j) (Ideal.Quotient.mk (P j) z) ^ v j

def cubePairRow (v₁ v₂)
    (ε₁ ε₂ : κ → Bool) (z : O)  :=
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

theorem cubePairRow_eq_product (v₁ v₂) (ε₁ ε₂) (z) :
    cubePairRow P hg B v₁ v₂ ε₁ ε₂ z =
      ∏ j ∈ B, cubePairLocal (P j) (hg j) (v₁ j) (v₂ j) (ε₁ j) (ε₂ j) z := by
  simp only [cubePairRow, row_filter_eq_power_product, multiplicityRow,
    ← Finset.prod_pow, star_prod, ← Finset.prod_mul_distrib, ← pow_mul]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [cubePairLocal, Nat.mul_comm]

end

private theorem principal_product_eq_mask (B) (z) :
    ∏ j ∈ B, (1 : MulChar (O ⧸ P j) ℂ) (Ideal.Quotient.mk (P j) z) =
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
    let : Field (O ⧸ P j) := Ideal.Quotient.field (P j)
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => h ⟨j, hj, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩

theorem cubePairRow_conductor_selection (hg : ∀ j, lambda ∉ P j)
    (B) (v₁ v₂) (ε₁ ε₂)
    (hcover : ∀ j ∈ B, 0 < v₁ j + v₂ j + bit (ε₁ j) + bit (ε₂ j)) (z) :
    cubePairRow P hg B v₁ v₂ ε₁ ε₂ z =
      rowCoprimeMask P (cubePrincipalSupport B v₁ v₂ ε₁ ε₂) z *
        finiteSexticRow (fun j : cubeConductorSupport B v₁ v₂ ε₁ ε₂ => P j.val)
          (fun j => hg j.val)
          (fun j => (conductorExponent (parity (v₁ j.val + v₂ j.val))
            (ε₁ j.val) (ε₂ j.val)).val) z := by
  let e := fun j => conductorExponent (parity (v₁ j + v₂ j)) (ε₁ j) (ε₂ j)
  let f := fun j => (canonicalSextic (P j) (hg j) ^ (e j).val) (Ideal.Quotient.mk (P j) z)
  rw [show cubePairRow P hg B v₁ v₂ ε₁ ε₂ z = ∏ j ∈ B, f j by
      rw [cubePairRow_eq_product]
      apply Finset.prod_congr rfl
      grind [cubePairLocal_eq_character], ← Finset.prod_filter_mul_prod_filter_not B (fun j => e j = 0) f, show ∏ j ∈ B.filter (fun j => e j = 0), f j = rowCoprimeMask P (cubePrincipalSupport B v₁ v₂ ε₁ ε₂) z by
      rw [← principal_product_eq_mask]
      apply Finset.prod_congr rfl
      intro j hj
      simp only [f, show e j = 0 by grind, ZMod.val_zero, pow_zero]]
  congr 1
  exact (Finset.prod_coe_sort (s := cubeConductorSupport B v₁ v₂ ε₁ ε₂) (f := f)).symm
