module

public import OAI.NumberTheory.DirichletL.CubicSieve.QuotientColumns
public import OAI.NumberTheory.DirichletL.CubicSieve.Majorant
public import OAI.NumberTheory.DirichletL.CubicSieve.ZeroMode

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic EisensteinSchwartzPoisson

theorem cubic_smoothed_frequency_recurrence_all (W : 𝒮ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M N : ℝ) (_hM : 0 < M) (_hN : 1 ≤ N)
        (cols : n → EisIdeal) (_hc : Function.Injective cols)
        (_hcols : ∀ j, Admissible (cols j) ∧ N / 2 ≤ 𝒩 (cols j) ∧
          𝒩 (cols j) ≤ N)
        (a : n → ℂ),
        ‖cubicSmoothedCoprime cols a W M‖ ≤
          M * (((2 / N) * ∑ j, ‖a j‖^2) * ‖paperRadialFourier W 0‖ + C * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
            ((2 / N) * ∑ j, ‖a j‖^2) * ∑' l : ℕ, frequencyMajorant M N l) := by
  obtain ⟨C, hC, hshell⟩ := cubic_dual_shell_bound W 3
  refine ⟨C, hC, ?_⟩
  intro n _ _ ε hε M N hM hN cols hc hcols a
  have hN0 : 0 < N := by linarith
  let f := cubicDualRow cols (fun j => (hcols j).1) a W M
  let B := C * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
    ((2 / N) * ∑ j, ‖a j‖^2)
  have hf := cubicDualRow_summable cols (fun j => (hcols j).1) a W M hM
  have hblock (l : ℕ) : ‖∑ h : frequencyDyad l, f h.val‖ ≤ B * frequencyMajorant M N l := by
    have hp := hshell ε hε M ((2 : ℝ)^l) N hM (by positivity) hN0
      (fun h : frequencyDyad l => h.val) cols Subtype.val_injective hc
      (fun h => (frequencyDyad_bounds l h.val h.property).2) hcols a
    have hs : (∑ h : frequencyDyad l, ‖f h.val‖) ≤ B * frequencyMajorant M N l := by
      have he : B * frequencyMajorant M N l =
          (C * (elementSieveNorm ((2 : ℝ)^l) N *
            (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
              ((2 / N) * ∑ j, ‖a j‖^2))) / (1 + M * (2 : ℝ)^l / N^2)^3 := by
        dsimp only [B, frequencyMajorant]
        ring
      rw [he]
      apply (le_div_iff₀ (by positivity)).mpr
      simpa only [mul_comm] using hp
    exact (norm_sum_le _ _).trans hs
  have hg :=
    (frequencyMajorant_summable M N hM hN).mul_left B
  have hb := (hg.of_norm_bounded hblock).hasSum.norm_le_of_bounded hg.hasSum hblock
  rw [tsum_mul_left] at hb
  rw [cubicSmoothedCoprime_poisson cols (fun j => (hcols j).1) a W M hM, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  rw [tsum_frequencyDyads_with_zero f hf]
  apply mul_le_mul_of_nonneg_left _ hM.le
  exact (norm_add_le _ _).trans <| add_le_add
    (cubicDualRow_zero_bound cols (fun j => (hcols j).1) hc a W M N hN0
      fun j => (hcols j).2.1) hb

open CompletedGauss ConcretePrimeRowBridge CanonicalQuadraticSieve IdealMobiusDivisorSum
open SecondPassArithmetic

def frequencyCost (C ε : ℝ) (hε : 0 < ε) (M N : ℝ) : ℝ :=
  M * (2/N) * (‖paperRadialFourier rowMajorant 0‖ +
    C * (IdealCoprimeSieveOperator.supportConstant ε hε * N^ε) *
      ∑' l : ℕ, frequencyMajorant M N l)

theorem cubic_common_factor_frequency_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M N : ℝ) (_hM : 0 < M)
        (cols : n → EisIdeal) (_hinj : Function.Injective cols)
        (_hc : ∀ j, Admissible <| cols j)
        (_hcols : ∀ j, N/2 ≤ 𝒩 (cols j) ∧ 𝒩 (cols j) ≤ N)
        (a : n → ℂ) (R : Finset Eis)
        (_hR : ∀ z ∈ R, 𝒩 ⟮z⟯ ≤ M),
        (∑ z ∈ R, ‖∑ j, cubicRow (cols j) z * a j‖^2) ≤
          ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
            frequencyCost C ε hε (M / 𝒩 E) (N / 𝒩 D) *
              ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2 := by
  obtain ⟨C,hC,hrec⟩ := cubic_smoothed_frequency_recurrence_all rowMajorant
  refine ⟨C,hC,?_⟩
  intro n _ _ ε hε M N hM cols hinj hc hcols a R hR
  apply finite_energy_le_compact_descendants cols hc a R M hM hR |>.trans
  apply Finset.sum_le_sum
  intro D hD
  have hc0 (j : n) : cols j ≠ 0 := primaryGenerator_ne_zero_ideal _ (hc j).2
  have hDN := columnDivisorPool_norm_bounds cols hc0 N (fun j => hcols j |>.2) D <| gcdPool_subset_columnDivisorPool cols hc0 hD
  have hD0 := gcdPool_ne_zero cols hc0 D hD
  have hNshort := one_le_div (by linarith [hDN.1]) |>.mpr hDN.2
  apply Finset.sum_le_sum
  intro E hE
  have hEdiv := mem_idealDivisors hD0 |>.mp hE
  have hEN : 0 < 𝒩 E := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| ne_zero_of_dvd_ne_zero hD0 hEdiv
  rw [compact_descendant_restrict]
  have hh := hrec ε hε (M / 𝒩 E) (N / 𝒩 D)
    (div_pos hM hEN) hNshort (quotientColumn D cols) (quotientColumn_injective D cols hinj)
    (fun j => ⟨quotientColumn_admissible D cols hc j, cubic_quotient_in_shell D cols hc N hcols j⟩)
    <| quotientCoefficient D cols a <| idealGenerator E
  rw [quotientCoefficient_energy] at hh
  convert hh using 1
  dsimp only [frequencyCost]
  ring

theorem common_factor_uniform_cost {n : Type*} [Fintype n]
    (C ε U M N : ℝ) (hε : 0 < ε) (hU : 0 ≤ U) (hN : 0 ≤ N)
    (cols : n → EisIdeal) (hc : ∀ j, Admissible <| cols j)
    (hnorm : ∀ j, 𝒩 (cols j) ≤ N) (a : n → ℂ)
    (hcost : ∀ D ∈ gcdPool cols, ∀ E ∈ idealDivisors D,
      frequencyCost C ε hε (M/𝒩 E) (N/𝒩 D) ≤ U) :
    (∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
      frequencyCost C ε hε (M/𝒩 E) (N/𝒩 D) *
        ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2) ≤
      U*(DivisorBlockCauchy.divisorConstant ε hε*N^ε)^2*∑ j, ‖a j‖^2 := by
  have he := descended_energy_small_power ε hε cols hc N hN hnorm a
  have hsub := gcdPool_subset_columnDivisorPool cols
    fun j => primaryGenerator_ne_zero_ideal _ (hc j).2
  calc
    _ ≤ ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
        U * ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2 := by
      apply Finset.sum_le_sum
      intro D hD
      apply Finset.sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_right (hcost D hD E hE) <| by positivity
    _ = U*(∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
        ∑ j, ‖descendedCoefficient D cols a (idealGenerator E) j‖^2) := by
      simp only [Finset.mul_sum]
    _ ≤ U*((DivisorBlockCauchy.divisorConstant ε hε*N^ε)^2*∑ j, ‖a j‖^2) :=
      le_trans (by
      gcongr) <| mul_le_mul_of_nonneg_left he hU
    _ = _ := by ring

end

lemma descendant_unit_scale_le (M N D E : ℝ) (hM : 0 ≤ M) (hN : 0 < N)
    (hD : 1 ≤ D) (hE : 1 ≤ E) (hDN : D ≤ N) :
    M/E*(2/(N/D)) ≤ 2*M := by
  have hD0 : 0 < D := by linarith
  have hY := one_le_div hD0 |>.mpr hDN
  exact le_of_le_of_eq (mul_le_mul (div_le_self hM hE) (div_le_self (by norm_num) hY) (by positivity) hM) <| mul_comm _ _

end OAI.SevenEighths.CubicSieve
