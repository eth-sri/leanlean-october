module

public import OAI.NumberTheory.DirichletL.Descent.DivisorSum

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss

section
variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem finite_squarefree_quadratic_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X →
    ∀ (rows cols : EisIdeals),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ J ∈ cols, Squarefree J ∧ 𝒩 J ≤ X) →
    ∀ a : EisIdeal → ℂ,
      (∑ k ∈ rows, ‖∑ J ∈ cols, quadraticRow k (primaryGenerator J) * a J‖ ^ 2) ≤
        C * (K * X) ^ ε * (K + X) * ∑ J ∈ cols, ‖a J‖ ^ 2 := by
  obtain ⟨C, hC, hsharp⟩ := sieveNorm_sharp ε hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro K X hK hX rows cols hrows hcols a
  have hf := squarefree_all_column_energy (fun J : cols => J.val) Subtype.val_injective X K
    (fun J => hcols J.val J.property) fun J => a J.val
  have hi (k : idealRange K) :=
    Finset.sum_coe_sort cols fun J => quadraticRow k.val (primaryGenerator J) * a J
  simp_rw [hi] at hf
  rw [Finset.sum_coe_sort (idealRange K)
    (‖∑ J ∈ cols, quadraticRow · (primaryGenerator J) * a J‖ ^ 2),
    Finset.sum_coe_sort cols (‖a ·‖ ^ 2)] at hf
  have hr := fun k hk => mem_idealRange.mpr <| hrows k hk
  apply Finset.sum_le_sum_of_subset_of_nonneg hr (by intro k _ _; exact sq_nonneg _) |>.trans hf |>.trans
  calc
    _ ≤ 4 * (C * (X * K) ^ ε * (X + K)) * ∑ J ∈ cols, ‖a J‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ <| Finset.sum_nonneg fun _ _ => sq_nonneg _
      bound
    _ = _ := by ring

theorem quadratic_squarefree_product_column_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X →
    ∀ (rows : EisIdeals) (pairs : Finset (EisIdeal × EisIdeal)),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ 𝒩 (p.1 * p.2) ≤ X) →
    ∀ a : EisIdeal × EisIdeal → ℂ,
      (∑ k ∈ rows, ‖∑ p ∈ pairs,
        quadraticRow k (primaryGenerator <| p.1 * p.2) * a p‖ ^ 2) ≤
      C * (K * X) ^ ε * (K + X) * ∑ p ∈ pairs, ‖a p‖ ^ 2 := by
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨Cq, hCq, hquad⟩ := finite_squarefree_quadratic_energy (ε / 2) hhalf
  obtain ⟨Cd, hCd, hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power (ε / 2) hhalf
  refine ⟨Cq * Cd, mul_pos hCq hCd, ?_⟩
  intro K X hK hX rows pairs hrows hpairs a
  let target := pairs.image fun p => p.1 * p.2
  have ht (J : EisIdeal) (hJ : J ∈ target) :
      Squarefree J ∧ 𝒩 J ≤ X := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hJ
    exact hpairs p hp
  have hfiber (J : EisIdeal) (hJ : J ∈ target) :
      (pairs.filter (fun p => p.1 * p.2 = J) |>.card : ℝ) ≤ Cd * X ^ (ε / 2) := by
    apply Nat.cast_le.mpr (product_fiber_card pairs J (ht J hJ).1.ne_zero) |>.trans
    exact hdiv J (ht J hJ).1.ne_zero |>.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (ht J hJ).2 hhalf.le) hCd.le
  have he := column_fiber_sieve rows pairs target (fun p => p.1 * p.2)
    (fun k J => quadraticRow k <| primaryGenerator J) a
    (Cq * (K * X) ^ (ε / 2) * (K + X)) (Cd * X ^ (ε / 2)) (by positivity)
    (fun p hp => Finset.mem_image_of_mem _ hp) hfiber
    <| hquad K X hK hX rows target hrows ht
  apply he.trans
  have hKX : 0 < K * X := mul_pos (by linarith) <| by linarith
  have hpow : (K * X) ^ (ε / 2) * X ^ (ε / 2) ≤ (K * X) ^ ε := by
    calc
      _ ≤ (K * X) ^ (ε / 2) * (K * X) ^ (ε / 2) := by
        apply mul_le_mul_of_nonneg_left _ <| Real.rpow_nonneg hKX.le _
        exact Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_left (by linarith) hK) hhalf.le
      _ = _ := by rw [← Real.rpow_add hKX]; simp
  calc
    _ = Cq * Cd * ((K * X) ^ (ε / 2) * X ^ (ε / 2)) * (K + X) *
        ∑ p ∈ pairs, ‖a p‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

end

theorem quadratic_fixed_factor_energy
    (rows : EisIdeals) (pairs : Finset (EisIdeal × EisIdeal))
    (hrows : ∀ k ∈ rows, Admissible k) (B : EisIdeal)
    (a : EisIdeal × EisIdeal → ℂ) :
    (∑ k ∈ rows, ‖∑ p ∈ pairs,
      quadraticRow k (primaryGenerator <| B * (p.1 * p.2)) * a p‖ ^ 2) ≤
    ∑ k ∈ rows, ‖∑ p ∈ pairs,
      quadraticRow k (primaryGenerator <| p.1 * p.2) * a p‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro k hk
  have he : (∑ p ∈ pairs,
      quadraticRow k (primaryGenerator <| B * (p.1 * p.2)) * a p) =
      quadraticRow k (primaryGenerator B) * ∑ p ∈ pairs,
        quadraticRow k (primaryGenerator <| p.1 * p.2) * a p := by
    simp only [primaryGenerator_mul,
      canonical_quadraticRow_argument_mul k <| hrows k hk, Finset.mul_sum, mul_assoc]
  rw [he]
  apply pow_le_pow_left₀ <| norm_nonneg _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| quadraticRow_norm_le_one k _

theorem quadratic_squarefree_product_energy_fixed_factor (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X →
    ∀ (rows : EisIdeals) (pairs : Finset (EisIdeal × EisIdeal)),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ 𝒩 (p.1 * p.2) ≤ X) →
    ∀ (B : EisIdeal) (a : EisIdeal × EisIdeal → ℂ),
      (∑ k ∈ rows, ‖∑ p ∈ pairs,
        quadraticRow k (primaryGenerator <| B * (p.1 * p.2)) * a p‖ ^ 2) ≤
      C * (K * X) ^ ε * (K + X) * ∑ p ∈ pairs, ‖a p‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := quadratic_squarefree_product_column_energy ε hε
  refine ⟨C, hC, ?_⟩
  intro K X hK hX rows pairs hrows hpairs B a
  exact quadratic_fixed_factor_energy rows pairs (fun k hk => hrows k hk |>.1) B a |>.trans
    <| hb K X hK hX rows pairs hrows hpairs a

theorem finite_inverse_cubic_energy
    (Jset Pset : EisIdeals) (N L : ℝ)
    (hJ : ∀ J ∈ Jset, CubicSieve.Admissible J ∧ 𝒩 J ≤ N)
    (hP : ∀ P ∈ Pset, CubicSieve.Admissible P ∧ 𝒩 P ≤ L)
    (a : EisIdeal → ℂ) :
    (∑ J ∈ Jset, ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2) ≤
      CubicSieve.sieveNorm N L * ∑ P ∈ Pset, ‖a P‖ ^ 2 := by
  let A : Matrix Jset Pset ℂ := fun J P => CubicSieve.idealKernel P.val J.val
  have hnorm : CubicSieve.squaredNorm (fun J P => star <| A J P) =
      CubicSieve.squaredNorm A :=
    congrArg (fun z : ℝ => z ^ 2) <| CubicSieve.operator_conjugate_norm A
  have hfamily : CubicSieve.squaredNorm A ≤ CubicSieve.sieveNorm N L :=
    CubicSieve.family_squared_norm_le
      (fun J : Jset => J.val) (fun P : Pset => P.val)
      Subtype.val_injective Subtype.val_injective N L
      (fun J => hJ J.val J.property) fun P => hP P.val P.property
  have he := CubicSieve.energy_le_squaredNorm (fun J P => star <| A J P) fun P => a P.val
  rw [hnorm] at he
  have he' := he.trans <| mul_le_mul_of_nonneg_right hfamily
    <| Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner (J : Jset) :
      (∑ P : Pset, star (A J P) * a P.val) =
        ∑ P ∈ Pset, a P * inverseCubicKernel P J.val := by
    simp only [A, inverseCubicKernel, CubicSieve.idealKernel, mul_comm]
    exact Finset.sum_coe_sort Pset
      fun P => a P * star (ConcreteTraceCRT.eisEmbedding
        <| CubicJacobiGlobal.idealSymbol P <| primaryGenerator J.val)
  simp_rw [hinner] at he'
  rw [Finset.sum_coe_sort Jset
    fun J => ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2,
    Finset.sum_coe_sort Pset fun P => ‖a P‖ ^ 2] at he'
  exact he'

section
variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem hybrid_quadratic_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ K X : ℝ, 1 ≤ K → 1 ≤ X →
    ∀ (rows : EisIdeals) (pairs : Finset (EisIdeal × EisIdeal)),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ 𝒩 (p.1 * p.2) ≤ X) →
    ∀ (B mBad : EisIdeal) (cset : EisIdeal → EisIdeals)
      (Pset : EisIdeals) (coef : EisIdeal → EisIdeal → ℂ)
      (beta : EisIdeal → EisIdeal → EisIdeal → ℂ) (Cbound : ℝ),
      (∀ p ∈ pairs, (cset p.1 |>.card : ℝ) ≤ Cbound) →
      (∀ p ∈ pairs, ∀ c ∈ cset p.1, ‖beta c p.1 p.2‖ ≤ 1) →
      (∑ k ∈ rows, ‖∑ p ∈ pairs,
        quadraticRow k (primaryGenerator <| B * (p.1 * p.2)) *
          (∑ c ∈ cset p.1, beta c p.1 p.2 *
            (∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1))))‖ ^ 2) ≤
      C * (K * X) ^ ε * (K + X) * Cbound *
        ∑ p ∈ pairs, ∑ c ∈ cset p.1,
          ‖∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1))‖ ^ 2 := by
  obtain ⟨C, hC, hquadratic⟩ := quadratic_squarefree_product_energy_fixed_factor ε hε
  refine ⟨C, hC, ?_⟩
  intro K X hK hX rows pairs hrows hpairs B mBad cset Pset coef beta Cbound hcount hbeta
  let F (p : EisIdeal × EisIdeal) (c : EisIdeal) :=
    ∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1))
  apply hquadratic K X hK hX rows pairs hrows hpairs B
    (fun p => ∑ c ∈ cset p.1, beta c p.1 p.2 * F p c) |>.trans
  have hlocal (p : EisIdeal × EisIdeal) (hp : p ∈ pairs) := (bounded_finset_coefficient_sum_sq (cset p.1)
      (beta · p.1 p.2) (F p) <| hbeta p hp).trans
        <| mul_le_mul_of_nonneg_right (hcount p hp) <| Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ C * (K * X) ^ ε * (K + X) *
        ∑ p ∈ pairs, Cbound * ∑ c ∈ cset p.1, ‖F p c‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left <| Finset.sum_le_sum hlocal
      positivity
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem cubic_product_row_bound_of_sieve :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 1 ≤ N →
    ∀ (pairs : Finset (EisIdeal × EisIdeal)) (Jset Pset : EisIdeals)
      (mBad : EisIdeal) (S : ℝ),
      (∀ p ∈ pairs, p.2 * (mBad * p.1) ∈ Jset) →
      (∀ J ∈ Jset, CubicSieve.Admissible J ∧ 𝒩 J ≤ N) →
      (∀ a : EisIdeal → ℂ,
        (∑ J ∈ Jset, ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2) ≤
          S * ∑ P ∈ Pset, ‖a P‖ ^ 2) →
      ∀ a : EisIdeal → ℂ,
        (∑ p ∈ pairs, ‖∑ P ∈ Pset,
          a P * inverseCubicKernel P (p.2 * (mBad * p.1))‖ ^ 2) ≤
          D * N ^ ε * S * ∑ P ∈ Pset, ‖a P‖ ^ 2 := by
  obtain ⟨D, hD, hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power ε hε
  refine ⟨D, hD, ?_⟩
  intro N hN pairs Jset Pset mBad S hmap hJset hcubic a
  let E (J : EisIdeal) := ‖∑ P ∈ Pset, a P * inverseCubicKernel P J‖ ^ 2
  have hfiber (J : EisIdeal) (hJ : J ∈ Jset) :
      (∑ _p ∈ pairs with _p.2 * (mBad * _p.1) = J, (1 : ℝ)) ≤ D * N ^ ε := by
    have hJ0 := hJset J hJ |>.1.1.ne_zero
    have hc : (pairs.filter (fun p => p.2 * (mBad * p.1) = J) |>.card : ℝ) ≤
        (IdealMobiusDivisorSum.idealDivisors J |>.card : ℝ) :=
      Nat.cast_le.mpr <| scaled_product_fiber_card pairs mBad J hJ0
    exact (by simpa using hc :
      (∑ _p ∈ pairs with _p.2 * (mBad * _p.1) = J, (1 : ℝ)) ≤
        (IdealMobiusDivisorSum.idealDivisors J |>.card : ℝ)).trans <| hdiv J hJ0 |>.trans <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hJset J hJ).2 hε.le) hD.le
  have hf := fiber_energy_bound pairs Jset (fun p => p.2 * (mBad * p.1))
    (fun _ => 1) (fun _ => D * N ^ ε) E hmap (fun _ _ => sq_nonneg _) hfiber
  simp only [one_mul, ← Finset.mul_sum] at hf
  apply hf.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (hcubic a) <| by positivity) <| by ring

theorem cubic_product_row_sieve_norm :
    ∃ D : ℝ, 0 < D ∧ ∀ N L : ℝ, 1 ≤ N →
    ∀ (pairs : Finset (EisIdeal × EisIdeal)) (Jset Pset : EisIdeals)
      (mBad : EisIdeal),
      (∀ p ∈ pairs, p.2 * (mBad * p.1) ∈ Jset) →
      (∀ J ∈ Jset, CubicSieve.Admissible J ∧ 𝒩 J ≤ N) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ 𝒩 P ≤ L) →
      ∀ a : EisIdeal → ℂ,
        (∑ p ∈ pairs, ‖∑ P ∈ Pset,
          a P * inverseCubicKernel P (p.2 * (mBad * p.1))‖ ^ 2) ≤
          D * N ^ ε * CubicSieve.sieveNorm N L * ∑ P ∈ Pset, ‖a P‖ ^ 2 := by
  obtain ⟨D, hD, hb⟩ := cubic_product_row_bound_of_sieve ε hε
  refine ⟨D, hD, ?_⟩
  intro N L hN pairs Jset Pset mBad hmap hJ hP a
  exact hb N hN pairs Jset Pset mBad (CubicSieve.sieveNorm N L) hmap hJ
    (finite_inverse_cubic_energy Jset Pset N L hJ hP) a

theorem hybrid_fixed_block_sieve_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ K X N L : ℝ, 1 ≤ K → 1 ≤ X → 1 ≤ N →
    ∀ (rows : EisIdeals) (pairs cubicPairs : Finset (EisIdeal × EisIdeal))
      (Hset Jset Pset : EisIdeals),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧ 𝒩 (p.1 * p.2) ≤ X) →
    ∀ (B mBad : EisIdeal) (cset : EisIdeal → EisIdeals)
      (coef : EisIdeal → EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ)
      (Cbound Ebound : ℝ), 0 ≤ Cbound →
      (∀ p ∈ pairs, (cset p.1 |>.card : ℝ) ≤ Cbound) →
      (∀ p ∈ pairs, ∀ c ∈ cset p.1, ‖beta c p.1 p.2‖ ≤ 1) →
      (∀ p ∈ pairs, p.2 ∈ Hset) →
      (∀ p ∈ pairs, ∀ c ∈ cset p.1, (p.1, c) ∈ cubicPairs) →
      (∀ u ∈ cubicPairs, u.2 * (mBad * u.1) ∈ Jset) →
      (∀ J ∈ Jset, CubicSieve.Admissible J ∧ 𝒩 J ≤ N) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ 𝒩 P ≤ L) →
      (∀ h ∈ Hset, (∑ P ∈ Pset, ‖coef h P‖ ^ 2) ≤ Ebound) →
      (∑ k ∈ rows, ‖∑ p ∈ pairs,
        quadraticRow k (primaryGenerator <| B * (p.1 * p.2)) *
          (∑ c ∈ cset p.1, beta c p.1 p.2 *
            (∑ P ∈ Pset, coef p.2 P * inverseCubicKernel P (c * (mBad * p.1))))‖ ^ 2) ≤
      C * (K * X * N) ^ ε * (K + X) * Cbound * (Hset.card : ℝ) *
        CubicSieve.sieveNorm N L * Ebound := by
  obtain ⟨Cq, hCq, hquad⟩ := hybrid_quadratic_reduction ε hε
  obtain ⟨D, hD, hcube⟩ := cubic_product_row_sieve_norm ε hε
  refine ⟨Cq * D, mul_pos hCq hD, ?_⟩
  intro K X N L hK hX hN rows pairs cubicPairs Hset Jset Pset hrows hpairs
    B mBad cset coef beta Cbound Ebound hCbound hcount hbeta hH hmc hmap hJ hP hcoef
  let E (h m c : EisIdeal) := ‖∑ P ∈ Pset,
    coef h P * inverseCubicKernel P (c * (mBad * m))‖ ^ 2
  have he := hquad K X hK hX rows pairs hrows hpairs B mBad cset Pset coef beta
    Cbound hcount hbeta
  have htotal : (∑ p ∈ pairs, ∑ c ∈ cset p.1, E p.2 p.1 c) ≤
      (Hset.card : ℝ) * (D * N ^ ε * CubicSieve.sieveNorm N L * Ebound) := by
    apply positive_triple_enlarge pairs cset Hset cubicPairs E hH hmc
      (fun _ _ _ => sq_nonneg _) |>.trans
    calc
      _ ≤ ∑ _h ∈ Hset, D * N ^ ε * CubicSieve.sieveNorm N L * Ebound := by
        apply Finset.sum_le_sum
        intro h hh
        apply hcube N L hN cubicPairs Jset Pset mBad hmap hJ hP (coef h) |>.trans
        exact mul_le_mul_of_nonneg_left (hcoef h hh)
          <| mul_nonneg (mul_nonneg hD.le <| Real.rpow_nonneg (by linarith) _) <| sq_nonneg _
      _ = _ := by simp
  apply he.trans
  calc
    _ ≤ Cq * (K * X) ^ ε * (K + X) * Cbound *
        ((Hset.card : ℝ) * (D * N ^ ε * CubicSieve.sieveNorm N L * Ebound)) := by
      apply mul_le_mul_of_nonneg_left htotal
      positivity
    _ = _ := by
      rw [Real.mul_rpow (show 0 ≤ K * X by positivity) <| show 0 ≤ N by linarith]
      ring

end

section FiniteGrid
variable {M H C A : Type*} [DecidableEq M] [DecidableEq H] [DecidableEq C] [AddCommMonoid A]

variable (T : Finset ((M × H) × C))

def gridCommonSupport (m : M) : Finset C :=
  (T.filter fun u => u.1.1 = m).image Prod.snd

theorem finite_triple_support_reindex (f : (M × H) × C → A) :
    (∑ u ∈ T, f u) = ∑ p ∈ T.image Prod.fst,
      ∑ c ∈ gridCommonSupport T p.1, if (p, c) ∈ T then f (p, c) else 0 := by
  have hp := Finset.sum_fiberwise_of_maps_to
    (s := T) (t := T.image Prod.fst) (g := Prod.fst)
    (fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩) f
  rw [← hp]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_filter]
  apply Finset.sum_bij fun u _ => u.2
  · intro u hu
    obtain ⟨huT, hup⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huT, congrArg Prod.fst hup⟩, rfl⟩
    · simpa only [← hup, Prod.eta] using huT
  · grind
  · intro c hc
    exact ⟨(p, c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mp hc |>.2, rfl⟩, rfl⟩
  grind

end FiniteGrid

def HybridColumnData.gridIndex (d : HybridColumnData) :
    (EisIdeal × EisIdeal) × EisIdeal := ((d.residualN, d.residualB), d.common)

theorem HybridColumnData.gridIndex_injective_on_square (t : EisIdeal) :
    Set.InjOn HybridColumnData.gridIndex {d | d.square = t} := by
  intro d hd e he hg
  have hm := congrArg (·.1.1) hg
  have hh := congrArg (·.1.2) hg
  have hc := congrArg Prod.snd hg
  have ht := hd.trans he.symm
  cases d
  cases e
  cases hc
  cases hm
  cases hh
  cases ht
  rfl

def hybridGridSupport (D : Finset HybridColumnData) :
    Finset ((EisIdeal × EisIdeal) × EisIdeal) := D.image HybridColumnData.gridIndex

theorem hybrid_original_quotient_block (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K X N L A H : ℝ,
      1 ≤ K → 1 ≤ X → 1 ≤ N → 1 ≤ A → 1 ≤ H →
    ∀ (R r t : Ideal Eis), R ≠ 0 → r ≠ 0 →
    ∀ (rows nset Pset : Finset <| Ideal Eis) (pairs : Finset (Ideal Eis × Ideal Eis))
      (cset : Ideal Eis → Finset (Ideal Eis))
      (a : Ideal Eis → ℂ) (beta : Ideal Eis → Ideal Eis → Ideal Eis → ℂ),
      (∀ k ∈ rows, Admissible k ∧ (Ideal.absNorm k : ℝ) ≤ K) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ (Ideal.absNorm n : ℝ) ≤ N) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧
        L ≤ (Ideal.absNorm P : ℝ) ∧ (Ideal.absNorm P : ℝ) ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
      (∀ p ∈ pairs, Squarefree (p.1 * p.2) ∧
        (Ideal.absNorm <| p.1 * p.2 : ℝ) ≤ X) →
      (∀ p ∈ pairs, p.2 ≠ 0 ∧ (Ideal.absNorm p.2 : ℝ) ≤ H) →
      (∀ p ∈ pairs, ∀ c ∈ cset p.1,
        c ≠ 0 ∧ (Ideal.absNorm c : ℝ) ≤ A ∧ r * c * p.1 ∈ nset) →
      (∀ p ∈ pairs, ∀ c ∈ cset p.1, ‖beta (r * c) p.1 p.2‖ ≤ 1) →
      (∑ k ∈ quotientSupport (R * r) rows,
        ‖(Real.sqrt (Ideal.absNorm R : ℝ) : ℂ)⁻¹ *
          (∑ p ∈ pairs, quadraticRow k (primaryGenerator <| p.1 * p.2) *
            (∑ c ∈ cset p.1, hybridColumnCoefficient R r beta c p.1 p.2 *
              (∑ P ∈ quotientSupport R Pset,
                hybridCubicCoefficient R r p.2 t a P * inverseCubicKernel P (c * p.1))))‖ ^ 2) ≤
      C * (K * X * N) ^ ε * (K + X) * A * H /
        (Ideal.absNorm R : ℝ) * CubicSieve.sieveNorm N (2 * L) := by
  obtain ⟨C, hC, hblock⟩ := hybrid_fixed_block_sieve_norm ε hε
  refine ⟨C * (128 * 128 * 256), by positivity, ?_⟩
  intro K X N L A H hK hX hN hA hH R r t hR hr rows nset Pset pairs cset a beta
    hrows hn hP ha hpairs hhs hcs hbeta
  let Hset := pairs.image Prod.snd
  let mc := pairs.image Prod.fst |>.biUnion fun m => cset m |>.image fun c => (m, c)
  have hRr := mul_ne_zero hR hr
  have hn0 := fun n hn' => hn n hn' |>.1.1.ne_zero
  have hP0 := fun P hP' => hP P hP' |>.1.1.ne_zero
  have hHcount : (Hset.card : ℝ) ≤ 128 * H := by
    apply DescentFiberCost.finite_ideal_count_real Hset H hH
    · intro h hh
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
      exact hhs p hp |>.1
    · intro h hh
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
      exact hhs p hp |>.2
  have hcCount : ∀ p ∈ pairs, (cset p.1 |>.card : ℝ) ≤ 128 * A := fun p hp => DescentFiberCost.finite_ideal_count_real (cset p.1) A hA
      (fun c hc => hcs p hp c hc |>.1) fun c hc => hcs p hp c hc |>.2.1
  have hmc : ∀ p ∈ pairs, ∀ c ∈ cset p.1, (p.1, c) ∈ mc := fun p hp c hc => Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
  have hmap : ∀ u ∈ mc, u.2 * (1 * u.1) ∈ quotientSupport r nset := by
    intro u hu
    obtain ⟨m, hm, cu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp cu
    apply mem_quotientSupport r (c * (1 * p.1)) hr nset |>.mpr
    simpa only [one_mul, mul_assoc] using hcs p hp c hc |>.2.2
  have he := hblock K X N (2 * L) hK hX hN
    (quotientSupport (R * r) rows) pairs mc Hset (quotientSupport r nset)
    (quotientSupport R Pset)
    (fun k hk => ⟨quotientSupport_quadratic_admissible (R * r) hRr rows
        (fun k hk => hrows k hk |>.1) k hk,
      quotientSupport_norm_le (R * r) hRr rows K
        (fun k hk => hrows k hk |>.1.1) (fun k hk => hrows k hk |>.2) k hk⟩)
    hpairs 1 1 cset (hybridCubicCoefficient R r · t a)
    (hybridColumnCoefficient R r beta) (128 * A) 256 (by positivity) hcCount
    (fun p hp c hc => hybridColumnCoefficient_norm_le_one R r c p.1 p.2 beta <| hbeta p hp c hc)
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) hmc hmap
    (fun J hJ => ⟨quotientSupport_cubic_admissible r hr nset (fun n hn' => hn n hn' |>.1) J hJ,
      quotientSupport_norm_le r hr nset N hn0 (fun n hn' => hn n hn' |>.2) J hJ⟩)
    (fun P hP' => ⟨quotientSupport_cubic_admissible R hR Pset (fun P hP' => hP P hP' |>.1) P hP',
      quotientSupport_norm_le R hR Pset (2 * L) hP0 (fun P hP' => hP P hP' |>.2.2) P hP'⟩)
    fun h _ => quotient_hybridCubicCoefficient_energy R r h t hR Pset L hP0
      (fun P hP' => hP P hP' |>.2) a ha
  simp only [one_mul] at he
  simp_rw [norm_mul, mul_pow, show ‖(Real.sqrt (Ideal.absNorm R : ℝ) : ℂ)⁻¹‖ ^ 2 =
      (Ideal.absNorm R : ℝ)⁻¹ by
    rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| Real.sqrt_nonneg _, Real.sq_sqrt <| Nat.cast_nonneg _]]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left he (inv_nonneg.mpr <| Nat.cast_nonneg _) |>.trans
  calc
    _ ≤ (Ideal.absNorm R : ℝ)⁻¹ *
      (C * (K * X * N) ^ ε * (K + X) * (128 * A) * (128 * H) *
        CubicSieve.sieveNorm N (2 * L) * 256) := by
      gcongr
      exact sq_nonneg _
    _ = _ := by ring

end

section
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss
local notation "Grid" => Finset ((EisIdeal × EisIdeal) × EisIdeal)

def quotientGridSupport (r : EisIdeal) (T : Grid) : Grid :=
  (T.filter fun u => r ∣ u.2).image fun u => (u.1, idealQuotient r u.2)

@[simp] theorem mem_quotientGridSupport (r : EisIdeal) (hr : r ≠ 0)
    (T : Grid) (p : EisIdeal × EisIdeal) (c : EisIdeal) :
    (p, c) ∈ quotientGridSupport r T ↔ (p, r * c) ∈ T := by
  constructor
  · intro hu
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hu
    obtain ⟨huT, hru⟩ := Finset.mem_filter.mp hu
    have hp : u.1 = p := congrArg Prod.fst he
    have hc : idealQuotient r u.2 = c := congrArg Prod.snd he
    have hec : r * c = u.2 := by rw [← hc, idealQuotient_mul hru]
    simpa only [← hp, hec, Prod.eta] using huT
  · intro hu
    refine Finset.mem_image.mpr ⟨(p, r * c), Finset.mem_filter.mpr ⟨hu, dvd_mul_right _ _⟩, ?_⟩
    refine Prod.ext (show p = p from rfl) ?_
    exact mul_left_cancel₀ hr <| idealQuotient_mul <| dvd_mul_right r c

theorem sum_quotientGridSupport {A : Type*} [AddCommMonoid A]
    (r : EisIdeal) (T : Grid) (f : (EisIdeal × EisIdeal) × EisIdeal → A) :
    (∑ u ∈ T, if r ∣ u.2 then f u else 0) =
      ∑ u ∈ quotientGridSupport r T, f (u.1, r * u.2) := by
  rw [← Finset.sum_filter, quotientGridSupport, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [idealQuotient_mul (Finset.mem_filter.mp hu).2]
  · intro u hu v hv he
    apply Prod.ext
    · simpa only using congrArg Prod.fst he
    · exact idealQuotient_injective_on r (Finset.mem_filter.mp hu).2
        (Finset.mem_filter.mp hv).2 <| congrArg Prod.snd he

section
variable (r : EisIdeal) (hr : r ≠ 0) (D : Finset HybridColumnData)
include hr

theorem quotientGridSupport_origin (p : EisIdeal × EisIdeal) (c : EisIdeal)
    (hu : (p, c) ∈ quotientGridSupport r (hybridGridSupport D)) :
    ∃ d ∈ D, (d.residualN, d.residualB) = p ∧ d.common = r * c := by
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp <| mem_quotientGridSupport r hr (hybridGridSupport D) p c |>.mp hu
  exact ⟨d, hd, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem quotientGridCommonSupport_origin (m c : EisIdeal)
    (hc : c ∈ gridCommonSupport (quotientGridSupport r <| hybridGridSupport D) m) :
    ∃ d ∈ D, d.residualN = m ∧ d.common = r * c := by
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hc
  obtain ⟨huQ, hum⟩ := Finset.mem_filter.mp hu
  obtain ⟨d, hd, hp, hdc⟩ := quotientGridSupport_origin r hr D u.1 u.2 huQ
  grind

end

variable (T : Grid)

section
variable (R t : EisIdeal) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ)

def extractedGridCoefficient (c m h : EisIdeal) : ℂ :=
  if ((m, h), c) ∈ T then beta c m h * (if IsCoprime R <| h * t then 1 else 0) else 0

theorem extractedGridCoefficient_norm_le_one
    (hb : ∀ u ∈ T, ‖beta u.2 u.1.1 u.1.2‖ ≤ 1)
    (c m h : EisIdeal) : ‖extractedGridCoefficient T R t beta c m h‖ ≤ 1 := by
  unfold extractedGridCoefficient
  split_ifs with hu hcop
  · simpa using hb ((m, h), c) hu
  · simp
  · simp

end

variable (Pset : EisIdeals) (a : EisIdeal → ℂ)
  (beta : EisIdeal → EisIdeal → EisIdeal → ℂ) (t k R r : EisIdeal)

def gridDivisorHybridBlock : ℂ :=
  ∑ u ∈ T, if r ∣ u.2 then ∑ P ∈ Pset, if R ∣ P then
    a P / (Real.sqrt 𝒩 P : ℂ) * beta u.2 u.1.1 u.1.2 *
      (quadraticRow k (primaryGenerator <| u.1.1 * u.1.2) * inverseCubicKernel P (u.2 * u.1.1)) *
        (if IsCoprime P <| u.1.2 * t then 1 else 0)
    else 0 else 0

theorem gridDivisorHybridBlock_eq_zero_of_quotientGrid_empty (hQ : quotientGridSupport r T = ∅) :
    gridDivisorHybridBlock T Pset a beta t k R r = 0 := by
  unfold gridDivisorHybridBlock
  rw [sum_quotientGridSupport, hQ]
  exact Finset.sum_empty

theorem gridDivisorHybridBlock_extract (hR : R ≠ 0) (hr : r ≠ 0)
    (hk : Admissible <| R * r * k)
    (hP : ∀ P ∈ Pset, CubicSieve.Admissible P) :
    gridDivisorHybridBlock T Pset a beta t (R * r * k) R r =
      (Real.sqrt 𝒩 R : ℂ)⁻¹ *
        ∑ p ∈ quotientGridSupport r T |>.image Prod.fst,
          quadraticRow k (primaryGenerator <| p.1 * p.2) *
            ∑ c ∈ gridCommonSupport (quotientGridSupport r T) p.1,
              hybridColumnCoefficient R r (extractedGridCoefficient T R t beta) c p.1 p.2 *
                ∑ P ∈ quotientSupport R Pset,
                  hybridCubicCoefficient R r p.2 t a P * inverseCubicKernel P (c * p.1) := by
  have hmask (P h : EisIdeal) :
      (if IsCoprime (R * P) <| h * t then (1 : ℂ) else 0) =
      (if IsCoprime R <| h * t then 1 else 0) *
        (if IsCoprime P <| h * t then 1 else 0) := by
    simp only [IsCoprime.mul_left_iff]
    split_ifs <;> simp_all
  unfold gridDivisorHybridBlock
  rw [sum_quotientGridSupport]
  have hinner (u : (EisIdeal × EisIdeal) × EisIdeal) :
      (∑ P ∈ Pset, if R ∣ P then
        a P / (Real.sqrt 𝒩 P : ℂ) * beta (r * u.2) u.1.1 u.1.2 *
          (quadraticRow (R * r * k) (primaryGenerator <| u.1.1 * u.1.2) *
            inverseCubicKernel P (r * u.2 * u.1.1)) *
              (if IsCoprime P <| u.1.2 * t then 1 else 0) else 0) =
      ∑ P ∈ quotientSupport R Pset,
        a (R * P) / (Real.sqrt 𝒩 (R * P) : ℂ) * beta (r * u.2) u.1.1 u.1.2 *
          (quadraticRow (R * r * k) (primaryGenerator <| u.1.1 * u.1.2) *
            inverseCubicKernel (R * P) (r * u.2 * u.1.1)) *
              (if IsCoprime (R * P) <| u.1.2 * t then 1 else 0) := by
    rw [← Finset.sum_filter]
    exact sum_quotientSupport R Pset _
  simp_rw [hinner]
  rw [finite_triple_support_reindex]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hu : (p, c) ∈ quotientGridSupport r T
  · have huc := mem_quotientGridSupport r hr T p c |>.mp hu
    simp only [hu, ite_true]
    apply Finset.sum_congr rfl
    intro P hPP
    have hid := hybrid_extracted_block_identity R r k P c p.1 p.2 t hk (quotientSupport_cubic_admissible R hR Pset hP P hPP).2 a
      <| extractedGridCoefficient T R t beta
    simp only [extractedGridCoefficient, huc, ite_true] at hid
    grind
  · simp [hu, hybridColumnCoefficient, extractedGridCoefficient, mem_quotientGridSupport r hr T p c |>.not.mp hu]

end

section
open scoped Classical
open CanonicalQuadraticSieve

variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem hybrid_extracted_dyadic_block_nonempty :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L C T : ℝ,
      1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ C → 1 ≤ T →
    ∀ (R r t : EisIdeal), R ≠ 0 → r ≠ 0 → T ≤ 𝒩 t →
    ∀ (rows nset Pset : EisIdeals) (D : Finset HybridColumnData)
      (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ N) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
      (∀ d ∈ D, d.square = t ∧ C ≤ 𝒩 d.common ∧
        𝒩 d.common ≤ 2 * C ∧ d.common * d.residualN ∈ nset ∧
        𝒩 (d.common * d.residualB * d.square ^ 2) ≤ B) →
      (∀ d ∈ D, ‖beta d.common d.residualN d.residualB‖ ≤ 1) →
      (quotientGridSupport r <| hybridGridSupport D).Nonempty →
      (∑ k ∈ quotientSupport (R * r) rows,
        ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t (R * r * k) R r‖ ^ 2) ≤
      C₀ * (K * (N * B) * N) ^ ε * (K + N * B) * B /
        (𝒩 R * 𝒩 r * T ^ 2) *
          CubicSieve.sieveNorm N (2 * L) := by
  obtain ⟨C₁, hC₁, hblock⟩ := hybrid_original_quotient_block ε hε
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro K N B L C T hK hN hB hC hT R r t hR hr ht rows nset Pset D a beta
    hrows hn hP ha hD hbeta hQ
  let Q := quotientGridSupport r <| hybridGridSupport D
  let X := N * B / (C ^ 2 * T ^ 2)
  let A := 2 * C / 𝒩 r
  let H := B / (C * T ^ 2)
  have hC0 : 0 < C := by linarith
  have hT0 : 0 < T := by linarith
  have hnorm (d : HybridColumnData) (hd : d ∈ D) :
      𝒩 d.residualN ≤ N / C ∧
      𝒩 d.residualB ≤ H ∧
      𝒩 (d.residualN * d.residualB) ≤ X := by
    have hd' := hD d hd
    apply d.residual_norm_bounds N B C T (by linarith) (by linarith) hC0 hT0
      (hn _ hd'.2.2.2.1).2 hd'.2.2.2.2 hd'.2.1
    simpa only [hd'.1] using ht
  have hcBound (d : HybridColumnData) (hd : d ∈ D) (c : EisIdeal)
      (hdc : d.common = r * c) : c ≠ 0 ∧ 𝒩 c ≤ A := by
    refine ⟨by
      intro hz
      apply d.common_ne_zero
      simp [hdc, hz], le_div_iff₀ (QuadraticMainBoundary.norm_pos hr) |>.mpr ?_⟩
    have hdcN := hD d hd |>.2.2.1
    rw [hdc, map_mul, Nat.cast_mul] at hdcN
    simpa only [mul_comm] using hdcN
  have hpair (p : EisIdeal × EisIdeal) (hp : p ∈ Q.image Prod.fst) :
      Squarefree (p.1 * p.2) ∧ 𝒩 (p.1 * p.2) ≤ X ∧
      p.2 ≠ 0 ∧ 𝒩 p.2 ≤ H := by
    obtain ⟨u, hu, hup⟩ := Finset.mem_image.mp hp
    obtain ⟨d, hd, he, hdc⟩ := quotientGridSupport_origin r hr D u.1 u.2 hu
    have he' : (d.residualN, d.residualB) = p := he.trans hup
    have hm := congrArg Prod.fst he'
    have hh := congrArg Prod.snd he'
    exact ⟨by simpa only [← hm, ← hh] using d.residual_product_squarefree,
      by simpa only [← hm, ← hh] using hnorm d hd |>.2.2,
      by simpa only [← hh] using (ne_zero_of_dvd_ne_zero d.g_squarefree.ne_zero <| dvd_mul_left _ _),
      by simpa only [← hh] using hnorm d hd |>.2.1⟩
  have hcset (p : EisIdeal × EisIdeal) (hp : p ∈ Q.image Prod.fst)
      (c : EisIdeal) (hc : c ∈ gridCommonSupport Q p.1) :
      c ≠ 0 ∧ 𝒩 c ≤ A ∧ r * c * p.1 ∈ nset := by
    obtain ⟨d, hd, hm, hdc⟩ := quotientGridCommonSupport_origin r hr D p.1 c hc
    have hc' := hcBound d hd c hdc
    exact ⟨hc'.1, hc'.2, by simpa only [hdc, hm] using hD d hd |>.2.2.2.1⟩
  obtain ⟨u₀, hu₀⟩ := hQ
  have hp₀ : u₀.1 ∈ Q.image Prod.fst := Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩
  have hc₀ : u₀.2 ∈ gridCommonSupport Q u₀.1.1 :=
    Finset.mem_image.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, rfl⟩, rfl⟩
  have hX :=
    QuadraticMainBoundary.norm_one_le (hpair u₀.1 hp₀).1.ne_zero |>.trans (hpair u₀.1 hp₀).2.1
  have hH :=
    QuadraticMainBoundary.norm_one_le (hpair u₀.1 hp₀).2.2.1 |>.trans (hpair u₀.1 hp₀).2.2.2
  have hA :=
    QuadraticMainBoundary.norm_one_le (hcset u₀.1 hp₀ u₀.2 hc₀).1 |>.trans
      (hcset u₀.1 hp₀ u₀.2 hc₀).2.1
  have he := hblock K X N L A H hK hX hN hA hH R r t hR hr rows nset Pset
    (Q.image Prod.fst) (gridCommonSupport Q) a
    (extractedGridCoefficient (hybridGridSupport D) R t beta)
    hrows hn hP ha (fun p hp => ⟨hpair p hp |>.1, hpair p hp |>.2.1⟩)
    (fun p hp => hpair p hp |>.2.2) hcset
    fun p _ c _ => extractedGridCoefficient_norm_le_one _ R t beta (by
      intro u hu
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
      exact hbeta d hd) (r * c) p.1 p.2
  have hrow (k : EisIdeal) (hk : k ∈ quotientSupport (R * r) rows) :=
    gridDivisorHybridBlock_extract (hybridGridSupport D) Pset a beta t k R r hR hr
      (hrows _ <| mem_quotientSupport (R * r) k (mul_ne_zero hR hr) rows |>.mp hk).1
      fun P hP' => hP P hP' |>.1
  have he' : (∑ k ∈ quotientSupport (R * r) rows,
      ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t (R * r * k) R r‖ ^ 2) ≤
      C₁ * (K * X * N) ^ ε * (K + X) * A * H /
        𝒩 R * CubicSieve.sieveNorm N (2 * L) := le_of_eq_of_le (Finset.sum_congr rfl (fun k hk => congrArg (‖·‖ ^ 2) <| hrow k hk))
      he
  have hXupper : X ≤ N * B := by
    apply div_le_self (by positivity : 0 ≤ N * B)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) <| one_le_pow₀ hT
  apply he'.trans
  calc
    _ ≤ C₁ * (K * (N * B) * N) ^ ε * (K + N * B) * A * H /
        𝒩 R * CubicSieve.sieveNorm N (2 * L) := by
      have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
      gcongr
    _ = _ := by
      dsimp only [A, H]
      field_simp

theorem hybrid_extracted_dyadic_block :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ K N B L C T : ℝ,
      1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ C → 1 ≤ T →
    ∀ (R r t : EisIdeal), R ≠ 0 → r ≠ 0 → T ≤ 𝒩 t →
    ∀ (rows nset Pset : EisIdeals) (D : Finset HybridColumnData)
      (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ N) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) →
      (∀ d ∈ D, d.square = t ∧ C ≤ 𝒩 d.common ∧
        𝒩 d.common ≤ 2 * C ∧ d.common * d.residualN ∈ nset ∧
        𝒩 (d.common * d.residualB * d.square ^ 2) ≤ B) →
      (∀ d ∈ D, ‖beta d.common d.residualN d.residualB‖ ≤ 1) →
      (∑ k ∈ quotientSupport (R * r) rows,
        ‖gridDivisorHybridBlock (hybridGridSupport D) Pset a beta t (R * r * k) R r‖ ^ 2) ≤
      C₀ * (K * (N * B) * N) ^ ε * (K + N * B) * B /
        (𝒩 R * 𝒩 r * T ^ 2) *
          CubicSieve.sieveNorm N (2 * L) := by
  obtain ⟨C₀, hC₀, he⟩ := hybrid_extracted_dyadic_block_nonempty ε hε
  refine ⟨C₀, hC₀, ?_⟩
  intro K N B L C T hK hN hB hC hT R r t hR hr ht rows nset Pset D a beta
    hrows hn hP ha hD hbeta
  by_cases hQ : (quotientGridSupport r <| hybridGridSupport D).Nonempty
  · exact he K N B L C T hK hN hB hC hT R r t hR hr ht
      rows nset Pset D a beta hrows hn hP ha hD hbeta hQ
  · simp only [gridDivisorHybridBlock_eq_zero_of_quotientGrid_empty _ _ _ _ _ _ _ _ <| Finset.not_nonempty_iff_eq_empty.mp hQ,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    have hs : 0 ≤ CubicSieve.sieveNorm N (2 * L) := sq_nonneg _
    positivity

end
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss IdealMobiusDivisorSum UniqueFactorizationMonoid
local notation "Grid" => Finset ((EisIdeal × EisIdeal) × EisIdeal)

section
variable (T : Grid) (Pset : EisIdeals) (a : EisIdeal → ℂ)
  (beta : EisIdeal → EisIdeal → EisIdeal → ℂ)

section
variable (t k : EisIdeal)

def maskedGridHybridRow : ℂ :=
  ∑ u ∈ T, ∑ P ∈ Pset, (if IsCoprime k <| P * u.2 then 1 else 0) *
    (a P / (Real.sqrt 𝒩 P : ℂ) * beta u.2 u.1.1 u.1.2 *
      (quadraticRow k (primaryGenerator <| u.1.1 * u.1.2) * inverseCubicKernel P (u.2 * u.1.1)) *
        (if IsCoprime P <| u.1.2 * t then 1 else 0))

theorem maskedGridHybridRow_mobius (hk : k ≠ 0) :
    maskedGridHybridRow T Pset a beta t k =
      ∑ D ∈ (idealDivisors k) ×ˢ (idealDivisors k),
        (moebius D.1 : ℂ) * (moebius D.2 : ℂ) *
          gridDivisorHybridBlock T Pset a beta t k D.1 D.2 := by
  have hm (P c : EisIdeal) :
      (if IsCoprime k <| P * c then (1 : ℂ) else 0) =
      ∑ D ∈ (idealDivisors k) ×ˢ (idealDivisors k),
        if D.1 ∣ P ∧ D.2 ∣ c then (moebius D.1 : ℂ) * (moebius D.2 : ℂ) else 0 := by
    rw [hybrid_double_mask_mobius k P c hk, Finset.sum_product]
  unfold maskedGridHybridRow
  simp_rw [hm, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D hD
  unfold gridDivisorHybridBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hrc : D.2 ∣ u.2
  · simp only [hrc, ite_true, and_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    by_cases hRP : D.1 ∣ P <;> simp [hRP]
  · simp [hrc]

end

theorem gridDivisorHybridBlock_zero_of_not_coprime
    (t k R r : EisIdeal) (hRr : ¬ IsCoprime R r)
    (hP : ∀ P ∈ Pset, primaryGenerator P ≠ 0)
    (hT : ∀ u ∈ T, primaryGenerator (u.2 * u.1.1) ≠ 0) :
    gridDivisorHybridBlock T Pset a beta t k R r = 0 := by
  unfold gridDivisorHybridBlock
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hrc : r ∣ u.2
  · simp only [hrc, ite_true]
    apply Finset.sum_eq_zero
    intro P hPP
    by_cases hRP : R ∣ P
    · simp only [hRP, ite_true]
      rw [inverseCubicKernel_divisor_overlap_zero R r P u.2 u.1.1
        (hP P hPP) (hT u hu) hRP hrc hRr]
      simp
    · simp only [hRP, ite_false]
  · simp only [hrc, ite_false]

end

theorem maskedGridHybridRow_divisor_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K →
    ∀ (rows : EisIdeals) (T : Grid) (Pset : EisIdeals)
      (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ) (t : EisIdeal),
      (∀ k ∈ rows, k ≠ 0 ∧ 𝒩 k ≤ K) →
      (∑ k ∈ rows, ‖maskedGridHybridRow T Pset a beta t k‖ ^ 2) ≤
        C * K ^ ε *
          ∑ D ∈ rows.biUnion fun k => (idealDivisors k) ×ˢ (idealDivisors k),
            ∑ k ∈ rows, if D ∈ (idealDivisors k) ×ˢ (idealDivisors k) then
              ‖gridDivisorHybridBlock T Pset a beta t k D.1 D.2‖ ^ 2 else 0 := by
  obtain ⟨C, hC, hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power (ε / 2) <| by positivity
  refine ⟨C ^ 2, pow_pos hC 2, ?_⟩
  intro K hK rows T Pset a beta t hrows
  have he (k : EisIdeal) (hk : k ∈ rows) :=
    maskedGridHybridRow_mobius T Pset a beta t k (hrows k hk).1
  simp_rw [Finset.sum_congr rfl (fun k hk => congrArg (‖·‖ ^ 2) <| he k hk)]
  apply finite_expansion_energy rows
    (rows.biUnion fun k => (idealDivisors k) ×ˢ (idealDivisors k))
    (fun k => (idealDivisors k) ×ˢ (idealDivisors k))
    (fun _ D => (moebius D.1 : ℂ) * (moebius D.2 : ℂ))
    (fun k D => gridDivisorHybridBlock T Pset a beta t k D.1 D.2) <| C ^ 2 * K ^ ε
  · intro k hk D hD
    exact Finset.mem_biUnion.mpr ⟨k, hk, hD⟩
  · intro k hk D hD
    rw [norm_mul]
    exact le_of_le_of_eq (mul_le_mul
        (QuadraticInitialBound.norm_ideal_moebius_le_one D.1)
        (QuadraticInitialBound.norm_ideal_moebius_le_one D.2) (norm_nonneg _) <| by norm_num) <| by norm_num
  · intro k hk
    calc
      _ = _ := by simp [Finset.card_product, pow_two]
      _ ≤ C ^ 2 * K ^ ε :=
        le_of_le_of_eq (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv k (hrows k hk).1 |>.trans
        <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (hrows k hk).2 <| by positivity) hC.le) 2) <| by
        rw [mul_pow, pow_two <| K ^ (ε / 2), ← Real.rpow_add (by linarith : 0 < K)]
        congr 1
        congr 1
        ring

end OAI.SevenEighths.InverseMoment
