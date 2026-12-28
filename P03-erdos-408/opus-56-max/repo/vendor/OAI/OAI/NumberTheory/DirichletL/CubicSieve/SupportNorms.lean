module

public import OAI.NumberTheory.DirichletL.Eisenstein.SmoothSummands
public import OAI.NumberTheory.DirichletL.Poisson.LatticeEnvelopes

@[expose] public noncomputable section

namespace OAI

open MulChar Real Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers

open scoped SchwartzMap Classical

namespace SecondPassArithmetic

section

open FirstCauchyArithmetic (supportMobius)

open FirstPassCubeLabels (primeProductNorm)

open ConcreteTraceCRT (eisEmbedding)

variable {ι : Type*} [DecidableEq ι] (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal] (hg : ∀ i, lambda ∉ Ideal.span {p i}) (hinj : Function.Injective (fun i => Ideal.span {p i}))

section
variable (E : Finset ι)

include hinj in
theorem sourceSupportMobius_norm :
    ‖supportMobius (fun i => Ideal.span {p i}) E‖ = 1 := by
  have hprime (i : ι) : Prime (Ideal.span {p i}) :=
    Ideal.prime_of_isPrime (NeZero.ne (Ideal.span {p i})) inferInstance
  have h := congrArg norm (FirstCauchyArithmetic.supportMobius_sq _ hprime hinj E)
  simp only [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (supportMobius (fun i => Ideal.span {p i}) E)]

omit [DecidableEq ι] [∀ i, (span {p i}).IsMaximal] in
theorem primeSubsetGenerator_norm_eq_productNorm :
    ‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E)‖ ^ 2 = primeProductNorm p E := by
  rw [primeSubsetGenerator_norm_sq, primeProductNorm_eq_ideal_norm]

end

omit [DecidableEq ι] in
theorem secondInputCoefficient_norm_le_test
    (Ψ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (m c d) (H) (S) :
    ‖secondInputCoefficient p hg Ψ m c d H S‖ ≤ ‖H S‖ := by
  rw [show secondInputCoefficient p hg Ψ m c d H S = secondInputCoefficient p hg Ψ m c d (fun _ => 1) S * H S by simp only [secondInputCoefficient, mul_one], norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((secondInputCoefficient_norm_le p hg Ψ m c d S).trans (hΨ _))

end

theorem tail_radial_scalar_le (Y E n lengthScale H P : ℝ) (A)
    (hY : 0 < Y) (hE : 0 < E) (hn : 1 ≤ n) (hL : 1 ≤ lengthScale)
    (hden : E*n^2 ≤ lengthScale^3) (hH : 0 ≤ H) (hP : 0 ≤ P) :
    Y/n * (P / (min 1 (Y/(E*n^2)) ^2 * (1+H)^A)) ≤
      Y*P*(1+lengthScale^3/Y)^2 / (1+H)^A := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hs : 0 < Y/(E*n^2) := div_pos hY (by positivity)
  have hr : 0 ≤ lengthScale^3/Y := by positivity
  calc
    _ = Y/n *P* (min 1 (Y/(E*n^2)))⁻¹ ^2 / (1+H)^A := by
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_self hY.le hn) hP) (pow_le_pow_left₀ (show 0 ≤ (min 1 (Y/(E*n^2)))⁻¹ by positivity) (by
              by_cases h : 1 ≤ Y/(E*n^2)
              · grind
              · rw [min_eq_right (le_of_lt (lt_of_not_ge h)), inv_div]
                exact (div_le_div_of_nonneg_right hden hY.le).trans (by linarith)) 2) (sq_nonneg _) (mul_nonneg hY.le hP)

theorem sum_pair_indicator {α : Type*} (s) (P : α → Prop) [DecidablePred P] (U) :
    (∑ a ∈ s, ∑ b ∈ s, if P a ∧ P b then U else 0) =
      ((s.filter P).card : ℝ)^2 * U := by
  calc
    _ = ∑ a ∈ s.filter P, ∑ b ∈ s.filter P, U := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : P a
      · grind
      · simp only [h, false_and, ite_false, Finset.sum_const_zero]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, pow_two]; ring

end SecondPassArithmetic

namespace CanonicalQuadraticSieve

open EisensteinSchwartzPoisson

theorem original_middle_rectangle_upper (M B b D₁ D₂ d e U)
    (hM : 0 < M) (hB : 0 < B) (hb : B / 2 ≤ b) (hU : 0 ≤ U)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hd : D₁ ≤ d) (he : D₂ ≤ e)
    (hcut : d * e ≤ U * Real.sqrt (M / b)) :
    D₁ * D₂ ≤ 2 * U * Real.sqrt (M / B) := by
  calc
    _ ≤ _ := mul_le_mul hd he hD₂ (hD₁.trans hd)
    _ ≤ _ := hcut
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (by
          simpa  using principal_middle_prefactor_bound
            M B b 1 1 1 1 hM hB hb (by norm_num) le_rfl (by norm_num) le_rfl) hU
    _ = _ := by ring

theorem dual_middle_rectangle_upper (M F B b N D₁ D₂ d e U)
    (hM : 0 < M) (hF : 0 < F) (hB : 0 < B) (hb : B / 2 ≤ b) (hN : 0 ≤ N) (hU : 0 ≤ U)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hd : D₁ ≤ d) (he : D₂ ≤ e)
    (hcut : d * e ≤ U * (N * Real.sqrt (F / (M * b)))) :
    D₁ * D₂ ≤ 2 * U * (N * Real.sqrt (F / (M * B))) := by
  have harg (z : ℝ) : F / (M * z) = F / M / z := by ring
  simp only [harg] at hcut ⊢
  have hh := original_middle_rectangle_upper (F / M) B b D₁ D₂ d e (U * N)
    (div_pos hF hM) hB hb (mul_nonneg hU hN) hD₁ hD₂ hd he
    (by linarith)
  linarith

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

variable (W : 𝓢(ℝ, ℂ)) (S T : Finset (Ideal O)) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ) (M : ℝ)

def originalMiddleWindowAt (P : Ideal O → m → Prop) (h : O) : ℝ := by
  classical
  exact ∑ D : S, ∑ E : T, ∑ i, if P (D.val * E.val) i then
    (Real.sqrt (M / (Ideal.absNorm (rows i) : ℝ)) /
      ((Ideal.absNorm D.val : ℝ) * (Ideal.absNorm E.val : ℝ))) *
    ‖∑ j, ∑ k, originalTerm rows left right a b D.val E.val i j k * paperRadialFourier W
      (Real.sqrt (M / (Ideal.absNorm (rows i) : ℝ)) * ‖eisEmbedding h‖ ^ 2 /
        ((Ideal.absNorm D.val : ℝ) * (Ideal.absNorm E.val : ℝ)))‖ else 0

def dualMiddleWindowAt (F : ℝ) (P : Ideal O → m → Prop) (h : O) : ℝ := by
  classical
  exact ∑ D : S, ∑ E : T, ∑ i, if P (D.val * E.val) i then
    (Real.sqrt ((M / F) / (Ideal.absNorm (rows i) : ℝ)) /
      ((Ideal.absNorm D.val : ℝ) * (Ideal.absNorm E.val : ℝ))) *
    ‖∑ j, ∑ k, originalTerm rows left right a b D.val E.val i j k * paperRadialFourier W
      (Real.sqrt (F * (Ideal.absNorm (left j) : ℝ) * (Ideal.absNorm (right k) : ℝ) /
        (M * (Ideal.absNorm (rows i) : ℝ))) * ‖eisEmbedding h‖ ^ 2 /
          ((Ideal.absNorm D.val : ℝ) * (Ideal.absNorm E.val : ℝ)))‖ else 0

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem originalMiddleWindowAt_eq_zero (P) (h : O)
    (hP : ∀ (D : S) (E : T) i, ¬ P (D.val * E.val) i) :
    originalMiddleWindowAt W S T rows left right a b M P h = 0 := by
  classical
  simp only [originalMiddleWindowAt, hP, ite_false, Finset.sum_const_zero]

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem dualMiddleWindowAt_eq_zero (F) (P) (h : O)
    (hP : ∀ (D : S) (E : T) i, ¬ P (D.val * E.val) i) :
    dualMiddleWindowAt W S T rows left right a b M F P h = 0 := by
  classical
  simp only [dualMiddleWindowAt, hP, ite_false, Finset.sum_const_zero]
