module

public import OAI.NumberTheory.DirichletL.CubicSieve.SecondPoisson
public import OAI.NumberTheory.DirichletL.Poisson.PrincipalTruncation

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology SchwartzMap Classical
open ActualEisensteinCubic
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace JointLogSeparation
open FourierBridge

lemma logPhase_temperate (t : ℝ) : logPhase t |>.HasTemperateGrowth := by
  exact Complex.hasTemperateGrowth_exp_mul_I.comp <| by
    simpa [Pi.smul_def, smul_eq_mul] using ((2 * Real.pi * t) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth

section
variable (g : 𝒮ℂ)

def frequencyTwist (t : ℝ) : 𝒮ℂ :=
  SchwartzMap.smulLeftCLM ℂ (logPhase t) g

@[simp] lemma frequencyTwist_apply (t x : ℝ) :
    frequencyTwist g t x = logPhase t x * g x := SchwartzMap.smulLeftCLM_apply_apply (logPhase_temperate t) g x

end

lemma logPhase_add_frequency (t s x : ℝ) :
    logPhase (t + s) x = logPhase t x * logPhase s x := by
  unfold logPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def phaseDerivative (t : ℝ) : ℂ := ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I

lemma logPhase_hasDerivAt (t x : ℝ) :
    HasDerivAt (logPhase t) (phaseDerivative t * logPhase t x) x := by
  have h := Complex.ofRealCLM.hasDerivAt (x := x) |>.const_mul (phaseDerivative t) |>.cexp
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
  have he (y : ℝ) : Complex.exp (phaseDerivative t * (y : ℂ)) = logPhase t y := by
    unfold phaseDerivative logPhase
    congr 1
    push_cast
    ring
  simp_rw [he] at h
  simpa only [mul_comm] using h

lemma logPhase_iteratedDeriv (t : ℝ) (n : ℕ) :
    iteratedDeriv n (logPhase t) = fun x => phaseDerivative t ^ n * logPhase t x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [show deriv (phaseDerivative t ^ n * logPhase t ·) x =
        phaseDerivative t ^ n * (phaseDerivative t * logPhase t x) from
      (logPhase_hasDerivAt t x |>.const_mul _).deriv]
    ring

lemma phaseDerivative_norm (t : ℝ) : ‖phaseDerivative t‖ = 2 * Real.pi * ‖t‖ := by
  simp only [phaseDerivative, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
  simp

lemma logPhase_iteratedFDeriv_norm (t x : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (logPhase t) x‖ = (2 * Real.pi * ‖t‖) ^ n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, logPhase_iteratedDeriv]
  simp only [norm_mul, norm_pow, phaseDerivative_norm, logPhase_norm, mul_one]

variable (g : 𝒮ℂ)

def derivativeSeminormSum (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range <| n + 1, SchwartzMap.seminorm ℝ k i g

lemma derivativeSeminormSum_nonneg (k n : ℕ) :
    0 ≤ derivativeSeminormSum g k n := by unfold derivativeSeminormSum; positivity

lemma seminorm_le_derivativeSeminormSum (k n i : ℕ) (hi : i ≤ n) :
    SchwartzMap.seminorm ℝ k i g ≤ derivativeSeminormSum g k n := by
  apply Finset.single_le_sum (s := Finset.range <| n + 1)
    (f := fun j => SchwartzMap.seminorm ℝ k j g) (a := i)
  · simp
  · exact Finset.mem_range.mpr <| by omega

section
variable (t : ℝ) (k n : ℕ)

theorem frequencyTwist_seminorm_bound :
    SchwartzMap.seminorm ℝ k n (frequencyTwist g t) ≤
      (2 : ℝ)^n * (1 + 2 * Real.pi * ‖t‖)^n * derivativeSeminormSum g k n := by
  apply SchwartzMap.seminorm_le_bound ℝ k n _
    <| mul_nonneg (mul_nonneg (by positivity) <| by positivity) <| derivativeSeminormSum_nonneg _ _ _
  intro x
  have hh := norm_iteratedFDeriv_mul_le (logPhase_temperate t).1 (g.smooth ⊤) x
    (n := n) <| by exact_mod_cast le_top
  rw [show (frequencyTwist g t : ℝ → ℂ) = fun x => logPhase t x * g x by
    funext x; exact frequencyTwist_apply g t x]
  calc
    _ ≤ ‖x‖^k * ∑ i ∈ Finset.range <| n + 1, (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (logPhase t) x‖ * ‖iteratedFDeriv ℝ (n-i) g x‖ := by gcongr
    _ = ∑ i ∈ Finset.range <| n + 1, (n.choose i : ℝ) *
        (2 * Real.pi * ‖t‖)^i * (‖x‖^k * ‖iteratedFDeriv ℝ (n-i) g x‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [logPhase_iteratedFDeriv_norm]
      ring
    _ ≤ ∑ i ∈ Finset.range <| n + 1, (n.choose i : ℝ) *
        (1 + 2 * Real.pi * ‖t‖)^n * derivativeSeminormSum g k n := by
      apply Finset.sum_le_sum
      intro i hi
      have hp : (2 * Real.pi * ‖t‖)^i ≤ (1 + 2 * Real.pi * ‖t‖)^n := le_trans (by gcongr; linarith)
          <| pow_le_pow_right₀ (by
            have hc : 0 ≤ 2 * Real.pi * ‖t‖ := by positivity
            linarith) <| Finset.mem_range_succ_iff.mp hi
      have hs := SchwartzMap.le_seminorm ℝ k (n-i) g x |>.trans
        <| seminorm_le_derivativeSeminormSum g k n (n-i) <| Nat.sub_le n i
      gcongr <;> linarith
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast

theorem frequencyTwist_seminorm_polynomial :
    SchwartzMap.seminorm ℝ k n (frequencyTwist g t) ≤
      (2 : ℝ)^n * (1 + 2 * Real.pi)^n * derivativeSeminormSum g k n * (1 + ‖t‖)^n := by
  have hsum := derivativeSeminormSum_nonneg g k n
  have hp : 1 + 2 * Real.pi * ‖t‖ ≤ (1 + 2 * Real.pi) * (1 + ‖t‖) := by
    nlinarith [Real.pi_pos, norm_nonneg t]
  calc
    _ ≤ (2 : ℝ)^n * ((1 + 2 * Real.pi) * (1 + ‖t‖))^n * derivativeSeminormSum g k n :=
      le_trans (frequencyTwist_seminorm_bound g t k n) <| by
      gcongr
    _ = _ := by rw [mul_pow]; ring

end

def twistSourceBound (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range <| K + 1,
    ((2 : ℝ)^i * (1 + 2 * Real.pi)^i *
      (derivativeSeminormSum g 0 i + derivativeSeminormSum g (volume : Measure ℝ).integrablePower i))

lemma twistSourceBound_nonneg (K : ℕ) : 0 ≤ twistSourceBound g K := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (mul_nonneg (by positivity) <| by positivity)
    <| add_nonneg (derivativeSeminormSum_nonneg _ _ _) <| derivativeSeminormSum_nonneg _ _ _

theorem profileSourceBound_frequencyTwist (t : ℝ) (K : ℕ) :
    profileSourceBound (frequencyTwist g t) K ≤ twistSourceBound g K * (1 + ‖t‖)^K := by
  unfold profileSourceBound twistSourceBound
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin := Finset.mem_range_succ_iff.mp hi
  have hb := add_le_add (frequencyTwist_seminorm_polynomial g t 0 i)
    <| frequencyTwist_seminorm_polynomial g t (volume : Measure ℝ).integrablePower i
  exact le_trans (by convert hb using 1 ; ring)
    <| mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg t]) hin) <| mul_nonneg (mul_nonneg (by positivity) <| by positivity)
        <| add_nonneg (derivativeSeminormSum_nonneg _ _ _) <| derivativeSeminormSum_nonneg _ _ _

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
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

theorem secondPreColumn_norm_le
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (Ψ : O →* ℂ) (m c d e k : O) (S : Finset ι) :
    ‖secondPreColumn p hp hcop hg Ψ m c d e k (fun _ => 1) S‖ ≤ ‖Ψ <| ∏ i ∈ S, p i‖ := by
  have hm : ‖rowCoprimeMask (spans p) S m‖ ≤ 1 := by
    unfold rowCoprimeMask
    split_ifs <;> norm_num
  simp only [secondPreColumn, norm_mul, norm_pow, norm_star, norm_one,
    columnCoefficient_norm_one p hp hcop hg hc S]
  calc
    _ ≤ 1 * ‖Ψ <| ∏ i ∈ S, p i‖ * 1 * 1 ^ 4 * 1 * 1 * 1 * 1 := by
      gcongr <;> exact finiteSquarefreeRow_norm_le_one _ hg S _
    _ = _ := by ring

theorem secondCommonWeight_norm_le
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (Ψ₁ Ψ₂ : O →* ℂ) (m r c d e k₁ k₂ : O) (S : Finset ι) :
    ‖secondCommonWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k₁ k₂ S‖ ≤
      ‖Ψ₁ <| ∏ i ∈ S, p i‖ * ‖Ψ₂ <| ∏ i ∈ S, p i‖ := by
  have hprime (i : ι) :=
    Ideal.prime_of_isPrime (NeZero.ne ⟮p i⟯) inferInstance
  have hmu : ‖supportMobius (spans p) S‖ = 1 := by
    have h := congrArg norm <| FirstCauchyArithmetic.supportMobius_sq _ hprime hinj S
    simp only [norm_mul, norm_one] at h
    nlinarith [norm_nonneg (supportMobius (spans p) S)]
  simp only [secondCommonWeight, norm_mul, norm_star, hmu, one_mul]
  exact mul_le_mul (secondPreColumn_norm_le p hp hcop hg hc Ψ₁ _ _ _ _ _ S)
    (secondPreColumn_norm_le p hp hcop hg hc Ψ₂ _ _ _ _ _ S) (norm_nonneg _) <| norm_nonneg _

end

theorem secondRayCoefficient_mass :
    (∑ z : SecondRayIndex, ‖secondRayCoefficient z‖) ≤ 512 * 32 ^ 2 := by
  have hG := RayFourExpansion.gCoeff_sum_norm_le
  have hQ := RayFourExpansion.crossCoeff_sum_norm_le
  have heq : (∑ z : SecondRayIndex, ‖secondRayCoefficient z‖) =
      (∑ χ : RayCharacter, ∑ η : RayCharacter, ‖crossCoeff χ η‖) *
        (∑ a : RayCharacter, ‖gCoeff a‖) ^ 2 := by
    simp only [secondRayCoefficient, Fintype.sum_prod_type, norm_mul, norm_star, pow_two,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro χ hχ
    apply Finset.sum_congr rfl
    intro η hη
    ring
  rw [heq]
  gcongr

end SecondPassArithmetic

end OAI
