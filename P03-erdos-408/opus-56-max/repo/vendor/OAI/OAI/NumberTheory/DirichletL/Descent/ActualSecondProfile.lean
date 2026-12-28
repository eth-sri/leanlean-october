module

public import OAI.NumberTheory.DirichletL.Descent.SecondWholeKernel
public import OAI.NumberTheory.DirichletL.Descent.SecondFiniteMeasure

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic

open scoped SchwartzMap

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

structure SecondProfileData (ι : Type*) where
  common : Finset ι
  overlap : Finset ι
  extractedLeft : Finset ι
  extractedRight : Finset ι
  rayLeft : Eis →* ℂ
  rayRight : Eis →* ℂ
  puncture : Eis
  quotient : Eis
  oldLabel : Eis
  oldDivisor : Eis
  divisor : Eis
  frequency : Eis

def secondActualNorms {ι } (p : ι → Eis) (x : SecondProfileData ι)
    (N M : Finset ι) : Fin 6 → ℝ :=
  ![primeProductNorm p x.common, ‖eisEmbedding x.divisor‖^2,
    primeProductNorm p x.overlap, ‖eisEmbedding x.frequency‖^2,
    primeProductNorm p N, primeProductNorm p M]

def secondActualCoefficient {ι σ } [DecidableEq ι] [DecidableEq σ]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    (x : SecondProfileData ι) (slots₁ slots₂)
    (lists₁ lists₂) (a₁ a₂ : σ → ι → ℂ) (N M)  :=
  star (secondChildColumn p hp hcop hg x.rayLeft (x.puncture*x.quotient)
    (x.oldLabel*x.divisor*∏ i ∈ x.overlap,p i) (x.oldDivisor*x.divisor*x.frequency) (fun _ => 1) N) *
  secondChildColumn p hp hcop hg x.rayRight (x.puncture*x.quotient)
    (x.oldLabel*x.divisor*∏ i ∈ x.overlap,p i) (x.oldDivisor*x.divisor* -x.frequency) (fun _ => 1) M *
  (star (primeMark slots₁ lists₁ a₁ (x.extractedLeft ∪ (x.overlap ∪ N))) *
    primeMark slots₂ lists₂ a₂ (x.extractedRight ∪ (x.overlap ∪ M)))

def actualSecondProfileRow {ι σ } [DecidableEq ι] [DecidableEq σ]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    (F) (x : SecondProfileData ι) (slots₁ slots₂)
    (lists₁ lists₂) (a₁ a₂ : σ → ι → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ) (Y X)  :=
  (‖eisEmbedding x.divisor‖^2 : ℂ)⁻¹ *
  secondChildKernelPair p hp hcop hg F x.overlap x.rayLeft x.rayRight x.puncture x.quotient
    x.oldLabel x.oldDivisor x.divisor x.frequency (-x.frequency)
    (secondSourcePairKernel p x.divisor x.frequency
      (fun U => primeMark slots₁ lists₁ a₁ (x.extractedLeft ∪ U)*
        W₁ (primeProductNorm p x.common*primeProductNorm p U/X))
      (fun U => primeMark slots₂ lists₂ a₂ (x.extractedRight ∪ U)*
        W₂ (primeProductNorm p x.common*primeProductNorm p U/X)) Φ Y)

theorem actualSecondProfileRow_eq_whole {ι σ } [DecidableEq ι] [DecidableEq σ]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    (F : Finset ι) (x : SecondProfileData ι) (slots₁ slots₂ : Finset σ)
    (lists₁ lists₂) (a₁ a₂)
    (W₁ W₂) (Φ) (Y X) :
    actualSecondProfileRow p hp hcop hg F x slots₁ slots₂ lists₁ lists₂ a₁ a₂ W₁ W₂ Φ Y X =
      ∑ N ∈ (F \ x.overlap).powerset, ∑ M ∈ (F \ x.overlap).powerset,
        secondActualCoefficient p hp hcop hg x slots₁ slots₂ lists₁ lists₂ a₁ a₂ N M *
          secondNormProfile (fun z => star (W₁ (z/X))) (fun z => W₂ (z/X)) Φ (fun _ _ => 1) Y
            (secondActualNorms p x N M) :=
  show (‖eisEmbedding x.divisor‖^2 : ℂ)⁻¹ * secondChildKernelPair p hp hcop hg F x.overlap x.rayLeft x.rayRight x.puncture x.quotient x.oldLabel x.oldDivisor x.divisor x.frequency (-x.frequency) (secondSourcePairKernel p x.divisor x.frequency (fun U => primeMark slots₁ lists₁ a₁ (x.extractedLeft ∪ U)*(fun z => W₁ (z/X)) (primeProductNorm p x.common*primeProductNorm p U)) (fun U => primeMark slots₂ lists₂ a₂ (x.extractedRight ∪ U)*(fun z => W₂ (z/X)) (primeProductNorm p x.common*primeProductNorm p U)) Φ Y) = ∑ N ∈ (F \ x.overlap).powerset, ∑ M ∈ (F \ x.overlap).powerset, star (secondChildColumn p hp hcop hg x.rayLeft (x.puncture*x.quotient) (x.oldLabel*x.divisor*∏ i ∈ x.overlap,p i) (x.oldDivisor*x.divisor*x.frequency) (fun _ => 1) N) * secondChildColumn p hp hcop hg x.rayRight (x.puncture*x.quotient) (x.oldLabel*x.divisor*∏ i ∈ x.overlap,p i) (x.oldDivisor*x.divisor* -x.frequency) (fun _ => 1) M * (star (primeMark slots₁ lists₁ a₁ (x.extractedLeft ∪ (x.overlap ∪ N))) * primeMark slots₂ lists₂ a₂ (x.extractedRight ∪ (x.overlap ∪ M))) * secondNormProfile (fun x => star ((fun z => W₁ (z/X)) x)) (fun z => W₂ (z/X)) Φ (fun _ _ => 1) Y ![primeProductNorm p x.common,‖eisEmbedding x.divisor‖^2,primeProductNorm p x.overlap, ‖eisEmbedding x.frequency‖^2,primeProductNorm p N,primeProductNorm p M] by
      unfold secondChildKernelPair
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      apply Finset.sum_congr rfl
      intro M hM
      rw [secondSourcePairKernel_mark_factors]
      have hp := show (‖eisEmbedding x.divisor‖^2 : ℂ)⁻¹ * secondSourcePairKernel p x.divisor x.frequency (fun U => (fun z => W₁ (z/X)) (primeProductNorm p x.common * primeProductNorm p U)) (fun U => (fun z => W₂ (z/X)) (primeProductNorm p x.common * primeProductNorm p U)) Φ Y (x.overlap ∪ N) (x.overlap ∪ M) = secondNormProfile (fun x => star ((fun z => W₁ (z/X)) x)) (fun z => W₂ (z/X)) Φ (fun _ _ => 1) Y ![primeProductNorm p x.common, ‖eisEmbedding x.divisor‖^2, primeProductNorm p x.overlap, ‖eisEmbedding x.frequency‖^2, primeProductNorm p N, primeProductNorm p M] by
          have hs (S : Finset ι) : ‖eisEmbedding (∏ i ∈ S, p i)‖ = Real.sqrt (primeProductNorm p S) := by
            simp only [primeProductNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hV := (primeProductNorm_pos p hp x.overlap).le
          unfold secondSourcePairKernel secondNormProfile
          simp only [hs,primeProductNorm_union p x.overlap N (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hN) disjoint_sdiff_self_right),primeProductNorm_union p x.overlap M (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hM) disjoint_sdiff_self_right),
            Matrix.cons_val_zero,  Fin.isValue, Finset.prod_const_one, one_mul]
          rw [show Y * ‖eisEmbedding x.frequency‖^2 / (‖eisEmbedding x.divisor‖^2 * (primeProductNorm p x.overlap*primeProductNorm p N * (primeProductNorm p x.overlap*primeProductNorm p M))) = Y * ‖eisEmbedding x.frequency‖^2 / (‖eisEmbedding x.divisor‖^2 * primeProductNorm p x.overlap ^2 * primeProductNorm p N * primeProductNorm p M) by ring, ← Complex.ofReal_mul, show Real.sqrt (primeProductNorm p x.overlap*primeProductNorm p N) * Real.sqrt (primeProductNorm p x.overlap*primeProductNorm p M) = primeProductNorm p x.overlap * Real.sqrt (primeProductNorm p N) * Real.sqrt (primeProductNorm p M) by
              rw [Real.sqrt_mul hV, Real.sqrt_mul hV]
              grind]
          push_cast
          ring_nf
      grind
