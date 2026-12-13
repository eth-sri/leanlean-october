module

public import OAI.NumberTheory.DirichletL.Eisenstein.SmoothSummands
public import OAI.NumberTheory.DirichletL.Poisson.LatticeEnvelopes

@[expose] public noncomputable section

namespace OAI
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace SecondPassArithmetic

section
open FirstCauchyArithmetic (supportMobius)
open FirstPassCubeLabels (columnLog primeProductNorm)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

include hinj in
theorem sourceSupportMobius_norm (E : Finset ι) :
    ‖supportMobius (spans p) E‖ = 1 := by
  have hprime (i : ι) :=
    Ideal.prime_of_isPrime (NeZero.ne ⟮p i⟯) inferInstance
  have h := congrArg norm <| FirstCauchyArithmetic.supportMobius_sq _ hprime hinj E
  simp only [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (supportMobius (spans p) E)]

omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
theorem primeSubsetGenerator_norm_eq_productNorm (E : Finset ι) :
    ‖eisEmbedding <| primeSubsetGenerator (spans p) E‖ ^ 2 = primeProductNorm p E := by
  rw [primeSubsetGenerator_norm_sq, primeProductNorm_eq_ideal_norm]

variable (Ψ : O →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (m c d : O)
include hΨ

include hp hinj in
theorem secondSourceCommonCoefficient_norm_le_one (G E : Finset ι) :
    ‖secondSourceCommonCoefficient p hg Ψ m c d G E‖ ≤ 1 := by
  have hA2 : ‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (secondInputCoefficient_norm_le p hg Ψ m c d G |>.trans <| hΨ _) 2
  have hN := primeProductNorm_ge_one p hp E
  have hμ := sourceSupportMobius_norm p hinj E
  change ‖(UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ)‖ = 1 at hμ
  simp only [secondSourceCommonCoefficient, norm_mul, norm_div,
    Complex.norm_of_nonneg <| sq_nonneg _, primeSubsetGenerator_norm_eq_productNorm,
    Complex.norm_of_nonneg (FirstPassCubeLabels.primeProductNorm_pos p hp E).le, hμ]
  bound

omit [DecidableEq ι] in
theorem secondInputCoefficient_norm_le_test (H : Finset ι → ℂ) (S : Finset ι) :
    ‖secondInputCoefficient p hg Ψ m c d H S‖ ≤ ‖H S‖ := by
  rw [show secondInputCoefficient p hg Ψ m c d H S =
      secondInputCoefficient p hg Ψ m c d (fun _ => 1) S * H S by
    simp only [secondInputCoefficient, mul_one], norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| secondInputCoefficient_norm_le p hg Ψ m c d S |>.trans <| hΨ _

end

section

theorem tail_radial_scalar_le (Y E n lengthScale H P : ℝ) (A : ℕ)
    (hY : 0 < Y) (hE : 0 < E) (hn : 1 ≤ n) (hL : 1 ≤ lengthScale)
    (hden : E*n^2 ≤ lengthScale^3) (hH : 0 ≤ H) (hP : 0 ≤ P) :
    (Y/n) * (P / ((min 1 <| Y/(E*n^2))^2 * (1+H)^A)) ≤
      Y*P*(1+lengthScale^3/Y)^2 / (1+H)^A := by
  have hn0 := lt_of_lt_of_le zero_lt_one hn
  have hs := div_pos hY <| mul_pos hE <| sq_pos_of_pos hn0
  have hr : 0 ≤ lengthScale^3/Y := div_nonneg (pow_nonneg (zero_le_one.trans hL) _) hY.le
  have hi : (min 1 <| Y/(E*n^2))⁻¹ ≤ 1+lengthScale^3/Y := by
    by_cases h : 1 ≤ Y/(E*n^2)
    · grind
    · rw [min_eq_right <| le_of_lt <| lt_of_not_ge h, inv_div]
      exact (div_le_div_of_nonneg_right hden hY.le).trans <| by linarith
  have hi2 := pow_le_pow_left₀ (inv_nonneg.mpr <| le_min zero_le_one hs.le) hi 2
  have hyn := div_le_self hY.le hn
  calc
    _ = (Y/n)*P*((min 1 <| Y/(E*n^2))⁻¹)^2 / (1+H)^A := by
      ring
    _ ≤ _ := by
      gcongr

theorem sum_pair_indicator {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] (U : ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, if P a ∧ P b then U else 0) =
      (s.filter P |>.card : ℝ)^2 * U := by
  calc
    _ = ∑ a ∈ s.filter P, ∑ b ∈ s.filter P, U := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : P a
      · simp only [h, true_and, ite_true]
      · simp [*]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, pow_two]; ring

end

end SecondPassArithmetic

namespace CanonicalQuadraticSieve
open EisensteinSchwartzPoisson

theorem sqrt_scale_shell_upper (M B b : ℝ) (hM : 0 < M) (hB : 0 < B)
    (hb : B / 2 ≤ b) : Real.sqrt (M / b) ≤ 2 * Real.sqrt (M / B) := by
  simpa using principal_middle_prefactor_bound
    M B b 1 1 1 1 hM hB hb (by norm_num) le_rfl (by norm_num) le_rfl

theorem original_middle_rectangle_upper (M B b D₁ D₂ d e U : ℝ)
    (hM : 0 < M) (hB : 0 < B) (hb : B / 2 ≤ b) (hU : 0 ≤ U)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hd : D₁ ≤ d) (he : D₂ ≤ e)
    (hcut : d * e ≤ U * Real.sqrt (M / b)) :
    D₁ * D₂ ≤ 2 * U * Real.sqrt (M / B) := le_trans
    (le_trans (mul_le_mul hd he hD₂ <| hD₁.trans hd) hcut)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (sqrt_scale_shell_upper M B b hM hB hb) hU) <| by ring

theorem dual_middle_rectangle_upper (M F B b N D₁ D₂ d e U : ℝ)
    (hM : 0 < M) (hF : 0 < F) (hB : 0 < B) (hb : B / 2 ≤ b) (hN : 0 ≤ N) (hU : 0 ≤ U)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hd : D₁ ≤ d) (he : D₂ ≤ e)
    (hcut : d * e ≤ U * (N * Real.sqrt (F / (M * b)))) :
    D₁ * D₂ ≤ 2 * U * (N * Real.sqrt (F / (M * B))) := by
  have harg (z : ℝ) : F / (M * z) = F / M / z := by ring
  simp only [harg] at hcut ⊢
  simpa only [mul_assoc] using (original_middle_rectangle_upper (F / M) B b D₁ D₂ d e (U * N)
    (div_pos hF hM) hB hb (mul_nonneg hU hN) hD₁ hD₂ hd he
    <| by simpa only [mul_assoc] using hcut)

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

variable (W : 𝒮ℂ) (S T : Finset <| Ideal O) (rows : m → Ideal O) (left : n → Ideal O)
  (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ)

def originalMiddleWindowAt (M : ℝ) (P : Ideal O → m → Prop) (h : O) : ℝ := by
  classical
  exact ∑ D : S, ∑ E : T, ∑ i, if P (D.val * E.val) i then
    Real.sqrt (M / 𝒩 (rows i)) /
      (𝒩 D.val * 𝒩 E.val) *
    ‖∑ j, ∑ k, originalTerm rows left right a b D.val E.val i j k * paperRadialFourier W
      (Real.sqrt (M / 𝒩 (rows i)) * ‖eisEmbedding h‖ ^ 2 /
        (𝒩 D.val * 𝒩 E.val))‖ else 0

def dualMiddleWindowAt (M F : ℝ) (P : Ideal O → m → Prop) (h : O) : ℝ := by
  classical
  exact ∑ D : S, ∑ E : T, ∑ i, if P (D.val * E.val) i then
    Real.sqrt (M / F / 𝒩 (rows i)) /
      (𝒩 D.val * 𝒩 E.val) *
    ‖∑ j, ∑ k, originalTerm rows left right a b D.val E.val i j k * paperRadialFourier W
      (Real.sqrt (F * 𝒩 (left j) * 𝒩 (right k) /
        (M * 𝒩 (rows i))) * ‖eisEmbedding h‖ ^ 2 /
          (𝒩 D.val * 𝒩 E.val))‖ else 0

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem originalMiddleWindowAt_bounds (M : ℝ) (P : Ideal O → m → Prop) (h : O) :
    0 ≤ originalMiddleWindowAt W S T rows left right a b M P h ∧
    originalMiddleWindowAt W S T rows left right a b M P h ≤
      originalMiddleAt W S T rows left right a b M h := by
  classical
  constructor
  · unfold originalMiddleWindowAt
    positivity
  · unfold originalMiddleWindowAt originalMiddleAt
    gcongr with D _ E _ i _
    split_ifs <;> first | exact le_rfl | positivity

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem dualMiddleWindowAt_bounds (M F : ℝ) (P : Ideal O → m → Prop) (h : O) :
    0 ≤ dualMiddleWindowAt W S T rows left right a b M F P h ∧
    dualMiddleWindowAt W S T rows left right a b M F P h ≤
      dualMiddleAt W S T rows left right a b M F h := by
  classical
  constructor
  · unfold dualMiddleWindowAt
    positivity
  · unfold dualMiddleWindowAt dualMiddleAt
    gcongr with D _ E _ i _
    split_ifs <;> first | exact le_rfl | positivity

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem originalMiddleWindowAt_eq_zero (M : ℝ) (P : Ideal O → m → Prop) (h : O)
    (hP : ∀ (D : S) (E : T) i, ¬ P (D.val * E.val) i) :
    originalMiddleWindowAt W S T rows left right a b M P h = 0 := by
  classical
  simp only [originalMiddleWindowAt, hP, ite_false, Finset.sum_const_zero]

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem dualMiddleWindowAt_eq_zero (M F : ℝ) (P : Ideal O → m → Prop) (h : O)
    (hP : ∀ (D : S) (E : T) i, ¬ P (D.val * E.val) i) :
    dualMiddleWindowAt W S T rows left right a b M F P h = 0 := by
  classical
  simp only [dualMiddleWindowAt, hP, ite_false, Finset.sum_const_zero]

end CanonicalQuadraticSieve

end OAI
