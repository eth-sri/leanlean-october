module

public import OAI.NumberTheory.DirichletL.CubicSieve.FrequencyCutoffs

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField RingOfIntegers Set

open scoped SchwartzMap Classical

namespace CubicEisenstein

open CubicJacobiGlobal CompletedGauss

open PrimaryIdealUnitReindex (GoodIdeal)

variable (s : ℂ)

lemma constant_dirichlet_support :
    Function.support (arithmeticDirichletTerm s 0) ⊆
      {c : LevelLower | c.1 ≠ 0 ∧ ∃ a,c.1=a^3} := by
  intro c hc
  by_cases hzero : c.1=0
  · simp [arithmeticDirichletTerm,hzero] at hc
  · refine ⟨hzero, ?_⟩
    exact (arithmeticResidueSum_ne_zero_iff_cube c.1 hzero c.2).mp (by
        intro hA
        apply hc
        simp only [arithmeticDirichletTerm,ite_eq_right hzero,hA,mul_zero])

lemma totient_sum_good :
    ∑' I : GoodIdeal, idealTotient I.1 *unramifiedNormWeight s I.1 =unramifiedTotientSeries s := by
  unfold unramifiedTotientSeries
  apply tsum_subtype_eq_of_support_subset (s := {I : Ideal O | primaryGenerator I ≠ 0})
    (f := fun I => idealTotient I *unramifiedNormWeight s I)
  intro I hI
  change idealTotient I *unramifiedNormWeight s I ≠ 0 at hI
  change primaryGenerator I ≠ 0
  intro hg
  apply hI
  rw [unramifiedNormWeight_of_bad _ I hg,mul_zero]

lemma norm_ramifiedRatio_lt_one (hs : 1<s.re) : ‖ramifiedRatio s‖<1 := by
  change ‖((3:ℝ):ℂ)^(3-3*s)‖<1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
  norm_num
  linarith

theorem constantDirichlet_summable_norm (hs : 4 /3<s.re) :
    Summable (fun c => ‖arithmeticDirichletTerm s 0 c‖) := by
  have hi := (unramifiedTotientSeries_summable_norm (3*s-2) (by
      norm_num
      linarith)).subtype
    (fun I => primaryGenerator I ≠ 0)
  have hni := (show Summable (fun n : ℕ => ‖ramifiedRatio s^(n+1)‖) by
      have hh := (summable_geometric_of_lt_one (norm_nonneg (ramifiedRatio s)) (norm_ramifiedRatio_lt_one s (show 1<s.re by linarith))).mul_right
        ‖ramifiedRatio s‖
      simpa only [pow_succ,norm_mul,norm_pow] using hh).mul_norm hi
  have hb : Summable (fun _ : Bool => ‖(1:ℂ)‖) := summable_of_hasFiniteSupport (Set.toFinite _)
  have hind := (summable_subtype_iff_indicator
    (s := {c : LevelLower | c.1 ≠ 0 ∧ ∃ a : O,c.1=a^3})
    (f := fun c => ‖arithmeticDirichletTerm s 0 c‖)).mp (cubeColumnEquiv.summable_iff.mp (show Summable (fun p => ‖arithmeticDirichletTerm s 0 (cubeColumnMap p).1‖) by
            apply (hb.mul_norm hni).congr
            rintro ⟨b,n,I⟩
            simp only [one_mul,cubeColumn_dirichletTerm]))
  apply hind.congr
  intro c
  by_cases hc : c.1 ≠ 0 ∧ ∃ a : O,c.1=a^3
  · simp [Set.indicator,hc]
  · simp [Set.indicator,hc,show arithmeticDirichletTerm s 0 c=0 by
        by_contra h
        exact hc (constant_dirichlet_support s h)]

lemma ramified_geometric_sum (hs : 1<s.re) :
    ∑' n : ℕ,ramifiedRatio s^(n+1) =(3 ^(3*s-3)-1)⁻¹ := by
  have hn := norm_ramifiedRatio_lt_one s hs
  have hne : ramifiedRatio s ≠ 0 := by
    unfold ramifiedRatio
    simp
  have hone : ramifiedRatio s ≠ 1 := by intro h; rw [h,norm_one] at hn; grind
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one hn,show 3^(3*s-3)=(ramifiedRatio s)⁻¹ by
      rw [ramifiedRatio,← Complex.cpow_neg]
      congr 1
      ring]
  field_simp

variable (hs : (4:ℝ)/3<s.re)
include hs

theorem arithmeticDirichletSeries_zero_totient :
    arithmeticDirichletSeries s 0 =
      2*(3 ^(3*s-3)-1)⁻¹*unramifiedTotientSeries (3*s-2) := by
  have hc := (constantDirichlet_summable_norm s hs).of_norm
  have hsub : Summable (fun c : CubeLower => arithmeticDirichletTerm s 0 c.1) := hc.subtype _
  have hp := cubeColumnEquiv.summable_iff.mpr hsub
  change Summable (fun p : Bool × ℕ × GoodIdeal =>
    arithmeticDirichletTerm s 0 (cubeColumnMap p).1) at hp
  calc
    _ = ∑' c : CubeLower,arithmeticDirichletTerm s 0 c.1 :=
      (tsum_subtype_eq_of_support_subset (constant_dirichlet_support s)).symm
    _ = ∑' p : Bool × ℕ × GoodIdeal,arithmeticDirichletTerm s 0 (cubeColumnMap p).1 :=
      (cubeColumnEquiv.tsum_eq _).symm
    _ = ∑' b : Bool,∑' n : ℕ,∑' I : GoodIdeal,
        arithmeticDirichletTerm s 0 (cubeColumnMap (b,n,I)).1 := by
      rw [hp.tsum_prod]
      apply tsum_congr
      intro b
      exact (hp.prod_factor b).tsum_prod
    _ = _ := by
      apply tsum_congr; intro b
      apply tsum_congr; intro n
      exact tsum_congr (fun I => cubeColumn_dirichletTerm s b n I)
    _ = ∑' _ : Bool,∑' n : ℕ,ramifiedRatio s^(n+1)*unramifiedTotientSeries (3*s-2) := by
      apply tsum_congr; intro b
      apply tsum_congr; intro n
      rw [tsum_mul_left,totient_sum_good]
    _ = _ := by
      apply tsum_congr; intro b
      rw [tsum_mul_right,ramified_geometric_sum s (by linarith)]
    _ = _ := by
      rw [tsum_fintype]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
      ring

theorem scatteringCoefficient_zero_zeta :
    scatteringCoefficient s 0 =
      2/ (9*Real.sqrt 3/2:ℝ) *
      (3 ^(3*s-3)-1)⁻¹ *
      (unramifiedIdealZeta (3*s-3)/unramifiedIdealZeta (3*s-2)) := by
  rw [scatteringCoefficient,arithmeticDirichletSeries_zero_totient s hs,
    unramifiedTotientSeries_quotient (3*s-2) (by
      norm_num
      linarith)]
  grind

end CubicEisenstein

namespace CanonicalQuadraticSieve

section

open CompletedGauss ConcretePrimeRowBridge

theorem matrix_eq_primePool (M N : ℝ) (F : Finset (Ideal O))
    (hF : ∀ I ∈ F, Admissible I)
    (hM : idealRange M ⊆ F) (hN : idealRange N ⊆ F) :
    letI : ∀ i : primePool F, (Ideal.span {poolPrimary F i}).IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    matrix M N = QuadraticInitialBound.quadraticMatrix (poolPrimary F)
      (poolPrimary_good F hF)
      (fun I : idealRange M => idealSupport F I.val)
      (fun J : idealRange N => idealSupport F J.val) := by
  ext I J
  change quadraticRow J.val (primaryGenerator I.val) = _
  rw [quadraticRow_eq_primaryPool F hF J.val (hN J.property), primaryGenerator_eq_poolProduct F hF I.val (hM I.property)]
  rfl

theorem sieveNorm_reverse_le (M N) :
    sieveNorm M N ≤ 262144 * sieveNorm N M := by
  let F := idealRange M ∪ idealRange N
  have hF : ∀ I ∈ F, Admissible I := by
    intro I hI
    rcases Finset.mem_union.mp hI with hI | hI
    · exact (mem_idealRange.mp hI).1
    · exact (mem_idealRange.mp hI).1
  have hM : idealRange M ⊆ F := Finset.subset_union_left
  have hN : idealRange N ⊆ F := Finset.subset_union_right
  let : ∀ i : primePool F, (Ideal.span {poolPrimary F i}).IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  simpa only [QuadraticInitialBound.quadraticSieveNorm,
    ← matrix_eq_primePool M N F hF hM hN,
    ← matrix_eq_primePool N M F hF hN hM, sieveNorm] using QuadraticInitialBound.quadraticSieveNorm_reverse_le
          (poolPrimary F) (poolPrimary_ne_zero F hF) (poolPrimary_coprime F hF)
          (poolPrimary_good F hF) (poolPrimary_odd F hF)
          (fun I : idealRange M => idealSupport F I.val)
          (fun J : idealRange N => idealSupport F J.val)

end

section

open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson GaussGeneratorTransport UnrestrictedIdealReindex QuadraticSquarefreeKernel

variable (I J : Ideal O)

def dualPrincipalIdeal (V : ℝ → ℂ) (X)  :=
  ∑' A : NonzeroIdeal,
    idealZeroMask I (idealGenerator A.val) * idealZeroMask J (idealGenerator A.val) *
      V (Ideal.absNorm A.val / X)

theorem canonical_pair_ideal_fourier_summable (W : 𝓢(ℝ, ℂ))
    (t) (ht : 0 < t) :
    Summable (fun lengthScale : NonzeroIdeal => unrestrictedPairCharacter I J lengthScale.val *
      paperRadialFourier W (t * (Ideal.absNorm lengthScale.val : ℝ))) := by
  simpa only [Function.comp_def, idealGenerator_norm_sq, unrestrictedPairCharacter] using (canonical_pair_fourier_summable I J W t ht).comp_injective (show Function.Injective (fun lengthScale : NonzeroIdeal => idealGenerator lengthScale.val) by
      intro A B he
      apply Subtype.ext
      have hs := congrArg (fun z => Ideal.span {z}) he
      simpa only [span_idealGenerator] using hs)

end

open CompletedGauss FiniteSieveRestriction

section
variable (N : ℝ)

def CoefficientOnShell (X) (a : idealRange N → ℂ)  :=
  ∀ J, a J ≠ 0 → X / 2 < (Ideal.absNorm J.val : ℝ) ∧ Ideal.absNorm J.val ≤ X

theorem column_dyadic_exists (lengthScale) (hNL : N ≤ 2 ^ lengthScale) (J : idealRange N) :
    ∃ j ∈ Finset.range (lengthScale + 1), (2 : ℝ) ^ j / 2 < (Ideal.absNorm J.val : ℝ) ∧
      (Ideal.absNorm J.val : ℝ) ≤ (2 : ℝ) ^ j := exists_dyadic_shell (Ideal.absNorm J.val) lengthScale (Nat.one_le_iff_ne_zero.mpr
        (fun hz => (mem_idealRange.mp J.property).1.1 (Ideal.absNorm_eq_zero_iff.mp hz))) ((mem_idealRange.mp J.property).2.trans hNL)

section
variable (lengthScale : ℕ) (hNL : N ≤ (2 : ℝ) ^ lengthScale)

def columnDyadicSector (J : idealRange N) : Fin (lengthScale + 1) :=
  ⟨(column_dyadic_exists N lengthScale hNL J).choose,
    Finset.mem_range.mp (column_dyadic_exists N lengthScale hNL J).choose_spec.1⟩

section
variable (j : Fin (lengthScale + 1)) (a : idealRange N → ℂ)

def dyadicColumnCoefficient  :=
  sectorCoefficient (columnDyadicSector N lengthScale hNL) j a

theorem dyadicColumnCoefficient_shell :
    CoefficientOnShell N (2 ^ j.val) (dyadicColumnCoefficient N lengthScale hNL j a) := by
  intro J hJ
  have he : columnDyadicSector N lengthScale hNL J = j := by
    by_contra hn
    exact hJ (by simp only [dyadicColumnCoefficient, sectorCoefficient, ite_eq_right hn])
  have hs := (column_dyadic_exists N lengthScale hNL J).choose_spec.2
  have hv : (columnDyadicSector N lengthScale hNL J).val = j.val := congrArg Fin.val he
  change (column_dyadic_exists N lengthScale hNL J).choose = j.val at hv
  grind

end

theorem dyadicColumnCoefficient_energy
    (a) :
    ∑ j : Fin (lengthScale + 1), ∑ J, ‖dyadicColumnCoefficient N lengthScale hNL j a J‖ ^ 2 = ∑ J, ‖a J‖ ^ 2 :=
  sectorCoefficient_energy (columnDyadicSector N lengthScale hNL) a

end

end

theorem weighted_energy_column_shells {m } [Fintype m]
    (N) (lengthScale : ℕ) (hNL : N ≤ 2 ^ lengthScale)
    (A : Matrix m (idealRange N) ℂ) (v : m → ℝ) (hv : ∀ i, 0 ≤ v i)
    (a) :
    ∑ i, v i * ‖∑ J, A i J * a J‖ ^ 2 ≤
      (lengthScale + 1 : ℝ) * ∑ j : Fin (lengthScale + 1), ∑ i,
        v i * ‖∑ J, A i J * dyadicColumnCoefficient N lengthScale hNL j a J‖ ^ 2 := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, dyadicColumnCoefficient] using
    sector_weighted_energy_bound A (columnDyadicSector N lengthScale hNL) a v hv

section
variable (N X : ℝ) (a : idealRange N → ℂ)

def coefficientAtScale (J : idealRange X)  :=
  if h : J.val ∈ idealRange N then a ⟨J.val, h⟩ else 0

theorem coefficientAtScale_shell
    (ha : CoefficientOnShell N X a) : CoefficientOnShell X X (coefficientAtScale N X a) := by
  intro J hJ
  unfold coefficientAtScale at hJ
  split_ifs at hJ with h
  · exact ha ⟨J.val, h⟩ hJ
  grind

section
variable (ha : ∀ J, a J ≠ 0 → (Ideal.absNorm J.val : ℝ) ≤ X)
include ha

theorem coefficientAtScale_row_sum (z) :
    ∑ J : idealRange N, quadraticRow J.val z * a J =
      ∑ J : idealRange X, quadraticRow J.val z * coefficientAtScale N X a J := by
  let f : Ideal O → ℂ := fun I => if h : I ∈ idealRange N then quadraticRow I z * a ⟨I, h⟩ else 0
  rw [show ∑ J : idealRange N, quadraticRow J.val z * a J = ∑ I ∈ idealRange N, f I by
      rw [← Finset.sum_coe_sort (idealRange N) f]
      grind, show ∑ J : idealRange X, quadraticRow J.val z * coefficientAtScale N X a J = ∑ I ∈ idealRange X, f I by
      rw [← Finset.sum_coe_sort (idealRange X) f]
      apply Finset.sum_congr rfl
      intro J _
      unfold coefficientAtScale
      grind]
  rcases le_total N X with hNX | hXN
  · apply Finset.sum_subset (idealRange_mono hNX)
    grind
  · symm
    apply Finset.sum_subset (idealRange_mono hXN)
    intro I hIN hIX
    have haI : a ⟨I, hIN⟩ = 0 := by
      by_contra hn
      exact hIX (mem_idealRange.mpr ⟨(mem_idealRange.mp hIN).1, ha ⟨I, hIN⟩ hn⟩)
    grind

theorem coefficientAtScale_energy :
    ∑ J : idealRange N, ‖a J‖ ^ 2 = ∑ J : idealRange X, ‖coefficientAtScale N X a J‖ ^ 2 := by
  let f : Ideal O → ℝ := fun I => if h : I ∈ idealRange N then ‖a ⟨I, h⟩‖ ^ 2 else 0
  rw [show ∑ J : idealRange N, ‖a J‖ ^ 2 = ∑ I ∈ idealRange N, f I by
      rw [← Finset.sum_coe_sort (idealRange N) f]
      grind, show ∑ J : idealRange X, ‖coefficientAtScale N X a J‖ ^ 2 = ∑ I ∈ idealRange X, f I by
          rw [← Finset.sum_coe_sort (idealRange X) f]
          apply Finset.sum_congr rfl
          intro J _
          unfold coefficientAtScale
          split_ifs with h <;> simp only [f, h, ↓reduceDIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]]
  rcases le_total N X with hNX | hXN
  · apply Finset.sum_subset (idealRange_mono hNX)
    grind
  · symm
    apply Finset.sum_subset (idealRange_mono hXN)
    intro I hIN hIX
    simp only [f, dite_eq_left hIN, show a ⟨I, hIN⟩ = 0 by
        by_contra hn
        exact hIX (mem_idealRange.mpr ⟨(mem_idealRange.mp hIN).1, ha ⟨I, hIN⟩ hn⟩), norm_zero, zero_pow (by decide : 2 ≠ 0)]

end

end

theorem annularHighEnergy_coefficientAtScale (M N X K : ℝ) (a)
    (ha : ∀ J, a J ≠ 0 → (Ideal.absNorm J.val : ℝ) ≤ X) :
    annularHighEnergy M N K a = annularHighEnergy M X K (coefficientAtScale N X a) := by
  unfold annularHighEnergy
  simp_rw [coefficientAtScale_row_sum N X a ha]

theorem dyadicColumnCoefficient_at_scale_energy (N) (lengthScale) (hNL : N ≤ 2 ^ lengthScale)
    (a) :
    ∑ j : Fin (lengthScale + 1), ∑ J : idealRange (2 ^ j.val),
      ‖coefficientAtScale N (2 ^ j.val) (dyadicColumnCoefficient N lengthScale hNL j a) J‖ ^ 2 =
        ∑ J : idealRange N, ‖a J‖ ^ 2 := by
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (coefficientAtScale_energy N _ _
        (fun J hJ => (dyadicColumnCoefficient_shell N lengthScale hNL j a J hJ).2)).symm
    _ = _ := dyadicColumnCoefficient_energy N lengthScale hNL a
