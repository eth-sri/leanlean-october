module

public import OAI.NumberTheory.DirichletL.CubicSieve.SecondPoisson
public import OAI.NumberTheory.DirichletL.Poisson.PrincipalTruncation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField RingOfIntegers Set

open scoped SchwartzMap Classical

namespace JointLogSeparation

open FourierBridge

lemma logPhase_temperate (t) : (logPhase t).HasTemperateGrowth := Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

section
variable (g : 𝓢(ℝ, ℂ)) (t : ℝ)

def frequencyTwist  :=
  SchwartzMap.smulLeftCLM ℂ (logPhase t) g

@[simp] lemma frequencyTwist_apply (x : ℝ) :
    frequencyTwist g t x = logPhase t x * g x := SchwartzMap.smulLeftCLM_apply_apply (logPhase_temperate t) g x

end

section
variable (t : ℝ)

lemma logPhase_add_frequency (s x) :
    logPhase (t + s) x = logPhase t x * logPhase s x := by
  unfold logPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def phaseDerivative  := (2 * Real.pi * t : ℝ) * Complex.I

lemma logPhase_iteratedDeriv (n) :
    iteratedDeriv n (logPhase t) = fun x => phaseDerivative t ^ n * logPhase t x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [show deriv (fun y => phaseDerivative t ^ n * logPhase t y) x =
        phaseDerivative t ^ n * (phaseDerivative t * logPhase t x) from
      ((show HasDerivAt (logPhase t) (phaseDerivative t * logPhase t x) x by
          have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (phaseDerivative t)).cexp
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
          have he (y : ℝ) : Complex.exp (phaseDerivative t * (y : ℂ)) = logPhase t y := by
            unfold phaseDerivative logPhase
            congr 1
            push_cast
            ring
          simp_rw [he] at h
          simpa only [mul_comm] using h).const_mul _).deriv]
    ring

lemma phaseDerivative_norm : ‖phaseDerivative t‖ = 2 * Real.pi * ‖t‖ := by
  simp only [phaseDerivative, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  simp

lemma logPhase_iteratedFDeriv_norm (x) (n) :
    ‖iteratedFDeriv ℝ n (logPhase t) x‖ = (2 * Real.pi * ‖t‖) ^ n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, logPhase_iteratedDeriv]
  simp only [norm_mul, norm_pow, phaseDerivative_norm, logPhase_norm, mul_one]

end

variable (g : 𝓢(ℝ, ℂ))

section
variable (k n : ℕ)

def derivativeSeminormSum  :=
  ∑ i ∈ Finset.range (n + 1), (SchwartzMap.seminorm ℝ k i) g

lemma derivativeSeminormSum_nonneg :
    0 ≤ derivativeSeminormSum g k n := by unfold derivativeSeminormSum; positivity

end

theorem frequencyTwist_seminorm_polynomial (t) (k n) :
    (SchwartzMap.seminorm ℝ k n) (frequencyTwist g t) ≤
      2 ^n * (1 + 2 * Real.pi)^n * derivativeSeminormSum g k n * (1 + ‖t‖)^n := by
  have hsum := derivativeSeminormSum_nonneg g k n
  have hp : 1 + 2 * Real.pi * ‖t‖ ≤ (1 + 2 * Real.pi) * (1 + ‖t‖) := by
    nlinarith [Real.pi_pos, norm_nonneg t]
  calc
    _ ≤ _ :=
      show (SchwartzMap.seminorm ℝ k n) (frequencyTwist g t) ≤ (2 : ℝ)^n * (1 + 2 * Real.pi * ‖t‖)^n * derivativeSeminormSum g k n by
          apply SchwartzMap.seminorm_le_bound ℝ k n _
            (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (derivativeSeminormSum_nonneg _ _ _))
          intro x
          have hh := norm_iteratedFDeriv_mul_le (logPhase_temperate t).1 (g.smooth ⊤) x
            (n := n) (by exact_mod_cast le_top)
          rw [show frequencyTwist g t = fun x => logPhase t x * g x by
              funext x
              simp]
          calc
            _ ≤ ‖x‖^k * ∑ i ∈ Finset.range (n + 1), n.choose i *
                ‖iteratedFDeriv ℝ i (logPhase t) x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ := by gcongr
            _ = ∑ i ∈ Finset.range (n + 1), n.choose i *
                (2 * Real.pi * ‖t‖)^i * (‖x‖^k * ‖iteratedFDeriv ℝ (n-i) g x‖) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              rw [logPhase_iteratedFDeriv_norm]
              ring
            _ ≤ _ := by
              apply Finset.sum_le_sum
              intro i hi
              have hs := (SchwartzMap.le_seminorm ℝ k (n-i) g x).trans
                (by
                    apply Finset.single_le_sum (s := Finset.range (n + 1))
                      (f := fun j => (SchwartzMap.seminorm ℝ k j) g) (a := (n - i))
                    · simp
                    grind)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (by
                  calc
                    _ ≤ (1 + 2 * Real.pi * ‖t‖)^i := by gcongr; linarith
                    _ ≤ _ := pow_le_pow_right₀ (by
                      have hc : 0 ≤ 2 * Real.pi * ‖t‖ := by positivity
                      linarith) (Finset.mem_range_succ_iff.mp hi)) (by positivity)) hs (by positivity)
                (by positivity)
            _ = _ := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
              norm_cast
    _ ≤ 2^n * ((1 + 2 * Real.pi) * (1 + ‖t‖))^n * derivativeSeminormSum g k n := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

def twistSourceBound (K)  :=
  ∑ i ∈ Finset.range (K + 1),
    2 ^i * (1 + 2 * Real.pi)^i *
      (derivativeSeminormSum g 0 i + derivativeSeminormSum g (volume : Measure ℝ).integrablePower i)

end JointLogSeparation

namespace SecondPassArithmetic

open FirstCauchyArithmetic (supportMobius)

open RayFourExpansion (RayCharacter gCoeff crossCoeff)

section
variable (Ψ : O →* ℂ) (z : SecondRayIndex) (a : O)

lemma secondRayMinus_norm_le :
    ‖secondRayMinus Ψ z a‖ ≤ ‖Ψ a‖ := by
  simp only [secondRayMinus, MonoidHom.mul_apply, norm_mul, conjugateRayMonoid_apply, norm_star]
  calc
    _ ≤ 1 * (1 * ‖Ψ a‖) := by
      gcongr <;> exact FiniteRayExpansion.norm_char_le_one _ _
    _ = _ := by ring

lemma secondRayPlus_norm_le :
    ‖secondRayPlus Ψ z a‖ ≤ ‖Ψ a‖ := by
  simp only [secondRayPlus, MonoidHom.mul_apply, norm_mul, conjugateRayMonoid_apply, rayMonoid_apply, norm_star]
  calc
    _ ≤ 1 * (1 * ‖Ψ a‖) := by
      gcongr <;> exact FiniteRayExpansion.norm_char_le_one _ _
    _ = _ := by ring

end

section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, lambda ∉ Ideal.span {p i})

theorem secondPreColumn_norm_le
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (Ψ) (m c d e k) (S) :
    ‖secondPreColumn p hp hcop hg Ψ m c d e k (fun _ => 1) S‖ ≤ ‖Ψ (∏ i ∈ S, p i)‖ := by
  have hm : ‖rowCoprimeMask (fun i => Ideal.span {p i}) S m‖ ≤ 1 := by
    unfold rowCoprimeMask
    split_ifs <;> norm_num
  simp only [secondPreColumn, norm_mul, norm_pow, norm_star, norm_one,
    columnCoefficient_norm_one p hp hcop hg hc S]
  calc
    _ ≤ 1 * ‖Ψ _‖ * 1 * 1 ^ 4 * 1 * 1 * 1 * 1 := by
      gcongr <;> exact finiteSquarefreeRow_norm_le_one _ hg S _
    _ = _ := by ring

theorem secondCommonWeight_norm_le
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (Ψ₁ Ψ₂) (m r c d e k₁ k₂) (S) :
    ‖secondCommonWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k₁ k₂ S‖ ≤
      ‖Ψ₁ (∏ i ∈ S, p i)‖ * ‖Ψ₂ (∏ i ∈ S, p i)‖ := by
  have hprime (i : ι) : Prime (Ideal.span {p i}) :=
    Ideal.prime_of_isPrime (NeZero.ne (Ideal.span {p i})) inferInstance
  simp only [secondCommonWeight, norm_mul, norm_star, show ‖supportMobius (fun i => Ideal.span {p i}) S‖ = 1 by
      have h := congrArg norm (FirstCauchyArithmetic.supportMobius_sq _ hprime hinj S)
      simp only [norm_mul, norm_one] at h
      nlinarith [norm_nonneg (supportMobius (fun i => Ideal.span {p i}) S)], one_mul]
  exact mul_le_mul (secondPreColumn_norm_le p hp hcop hg hc Ψ₁ _ _ _ _ _ S)
    (secondPreColumn_norm_le p hp hcop hg hc Ψ₂ _ _ _ _ _ S) (norm_nonneg _) (norm_nonneg _)

end

theorem secondRayCoefficient_mass :
    ∑ z : SecondRayIndex, ‖secondRayCoefficient z‖ ≤ 512 * 32 ^ 2 := by
  rw [show ∑ z : SecondRayIndex, ‖secondRayCoefficient z‖ = (∑ χ : RayCharacter, ∑ η : RayCharacter, ‖crossCoeff χ η‖) * (∑ a : RayCharacter, ‖gCoeff a‖) ^ 2 by
      simp only [secondRayCoefficient, Fintype.sum_prod_type, norm_mul, norm_star, pow_two,
        Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      grind]
  exact mul_le_mul RayFourExpansion.crossCoeff_sum_norm_le (pow_le_pow_left₀ (by positivity) RayFourExpansion.gCoeff_sum_norm_le 2) (by positivity) (by norm_num)
