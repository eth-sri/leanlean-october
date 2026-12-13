module

public import OAI.NumberTheory.DirichletL.MeanSquare.SourceRemainders

@[expose] public noncomputable section

namespace OAI
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace FirstPassCubeLabels
open FiniteGaussPhase (canonicalProductGauss_cross_factors)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

lemma threeGaussRowFactor_empty
    (B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (C₁ C₂ : Finset ι→ℂ) (d h : O)
    (hB : cubeActiveSupport B v ε₁ ε₂=∅) :
    threeGaussRowFactor p hp hcop hg ∅ ∅ B v ε₁ ε₂ C₁ C₂ d h=
      star (C₁ ∅)*C₂ ∅ := by
  let : IsEmpty {i:ι // i∈(∅:Finset ι)∪∅∪cubeActiveSupport B v ε₁ ε₂} :=
    ⟨fun x=>by simpa [hB] using x.property⟩
  simp [MixedCrossSeparation.columnCoefficient,FiniteGaussPhase.canonicalProductCoefficient,
    threeGaussRowFactor,canonicalProductGauss_cross_factors,FiniteGaussPhase.angularFactor,
    blockRow,finiteSexticRow]

end FirstPassCubeLabels

namespace SecondPassArithmetic

section
open FirstPassCubeLabels
open EisensteinSchwartzPoisson (paperRadialFourier)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

section
variable (pool : Finset ι) (b : CubeCoordinates ι) (C : Finset ι)

lemma canonicalCubeResidual_empty
    (negative : Bool) (Ψ : O→*ℂ) (m f : O) (H : Finset ι→ℂ) :
    canonicalCubeResidual p hg b C negative Ψ m f H ∅=
      H ((if negative then b.rightDivisor else b.leftDivisor)∪C) := by
  simp [canonicalCubeResidual,originalLabelColumn,multiplicativeCoreColumn,
    finiteSquarefreeRow,rowCoprimeMask]

def canonicalCubeDualZero (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ)
    (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f*
    ∑D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
      (UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/(primeProductNorm p D:ℂ)*
      actualFirstKernel p hp hcop hg (pool\(b.support∪C)) b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
        (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁)
        (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂)
        W (fun _=>1) (fun _=>1) 1 1 K
        (primeSubsetGenerator (spans p) D) 0

end

variable (hinj : Function.Injective <| spans p) (hc : ∀i,ringChar (O⧸⟮p i⟯)≠2)
  (pool : Finset ι) (b : CubeCoordinates ι) (C : Finset ι) (Ψ₁ Ψ₂ : O→*ℂ) (hΨ₁ : ∀u,‖Ψ₁ u‖≤1)
  (hΨ₂ : ∀u,‖Ψ₂ u‖≤1) (m₁ m₂ f : O) (H₁ H₂ : Finset ι→ℂ) (W : 𝒮ℂ) (K : ℝ)
include hinj

theorem canonicalCubeDualZero_eq_density :
    canonicalCubeDualZero p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K=
      if cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit=∅ then
        canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f*
          (star (H₁ <| b.rightDivisor∪C)*H₂ (b.leftDivisor∪C))*
          (K:ℂ)*paperRadialFourier W 0*
          ∏i∈C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit,
            (1-(1:ℂ)/Ideal.absNorm ⟮p i⟯)
      else 0 := by
  unfold canonicalCubeDualZero
  simp_rw [actualFirstKernel_zero]
  split_ifs with hB
  · simp only [threeGaussRowFactor_empty p hp hcop hg _ _ _ _ _ _ _ _ hB,
      canonicalCubeResidual_empty,Bool.false_eq_true,ite_true,ite_false,one_mul]
    rw [←Finset.sum_mul]
    have hprime (i : ι) :=
      Ideal.prime_of_isPrime (NeZero.ne ⟮p i⟯) inferInstance
    have hd (D : Finset ι) : (primeProductNorm p D:ℂ)=
        (Ideal.absNorm <| ∏i∈D,⟮p i⟯:ℂ) := by
      rw [primeProductNorm_eq_ideal_norm,Complex.ofReal_natCast]
    simp_rw [hd]
    rw [primeSubset_moebius_norm_sum _ hprime hinj]
    ring
  simp

include hc hΨ₁ hΨ₂ in
theorem canonicalCubeDualZero_norm_le :
    ‖canonicalCubeDualZero p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K‖≤
      if cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit=∅ then
        ‖H₁ <| b.rightDivisor∪C‖*‖H₂ <| b.leftDivisor∪C‖*|K| *‖paperRadialFourier W 0‖ else 0 := by
  rw [canonicalCubeDualZero_eq_density p hp hcop hg hinj]
  split_ifs with hB
  · let M := C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit
    have hprod : (∏i∈M,(1-(1:ℂ)/Ideal.absNorm ⟮p i⟯))=
        ((∏i∈M,(1-(1:ℝ)/Ideal.absNorm ⟮p i⟯)):ℝ) := by
      simp only [Complex.ofReal_prod,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_div,Complex.ofReal_natCast]
    rw [show C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit=M from rfl,hprod]
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (primeDensity_nonneg_le_one (spans p) M).1]
    trans 1*(‖H₁ <| b.rightDivisor∪C‖*‖H₂ <| b.leftDivisor∪C‖)*|K| *‖paperRadialFourier W 0‖*
          ∏i∈M,(1-(1:ℝ)/Ideal.absNorm ⟮p i⟯)
    · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (canonicalCubeOuter_norm_le_one p hp hcop hg hc b C Ψ₁ Ψ₂ hΨ₁ hΨ₂ m₁ m₂ f)
                <| mul_nonneg (norm_nonneg _) <| norm_nonneg _) <| abs_nonneg _) <| norm_nonneg _)
          (primeDensity_nonneg_le_one (spans p) M).1
    · simpa only [one_mul] using mul_le_of_le_one_right
          (show 0≤1*(‖H₁ <| b.rightDivisor∪C‖*‖H₂ <| b.leftDivisor∪C‖)*|K| *‖paperRadialFourier W 0‖ by positivity)
          (primeDensity_nonneg_le_one (spans p) M).2
  · simp

end
open FirstPassCubeLabels

theorem boundedPrimeSupports_card_positive {ι : Type*} [DecidableEq ι]
    (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
    (hinj : Function.Injective <| spans p)
    (F : Finset ι) (X : ℝ) (hX : 0<X) :
    (boundedPrimeSupports p F X |>.card:ℝ)≤128*X := by
  by_cases hx : 1≤X
  · exact boundedPrimeSupports_card p hinj F X hx
  · rw [show boundedPrimeSupports p F X=∅ by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro S hS
        exact hx <| primeProductNorm_ge_one p hp S |>.trans (Finset.mem_filter.mp hS).2,Finset.card_empty,Nat.cast_zero]
    positivity

end SecondPassArithmetic

namespace FirstPassCubeLabels
open EisensteinSchwartzPoisson (paperRadialFourier)
open SecondPassArithmetic (boundedPrimeSupports boundedPrimeSupports_card_positive columnLog_norm_upper firstFrequencyDisk primeProductNorm_ge_one)

section
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

theorem actualFirstKernel_complement_eq_pairs
    (F B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
    (X₁ X₂ K : ℝ) (hK : 0<K) (d : O) (hd : d≠0) (T : Finset O) :
    (∑'h:{h:O // h∉T},actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val)=
      ∑N∈F.powerset,∑Q∈F.powerset,if Disjoint N Q then
        ∑'h:{h:O // h∉T},canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val
        else 0 := by
  have hs (N Q : Finset ι) : Summable fun h:{h:O // h∉T}=>if Disjoint N Q then
      canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val else 0 := by
    by_cases hNQ : Disjoint N Q
    · simp only [hNQ,ite_true]
      exact canonicalPairMode_summable p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K hK d hd |>.subtype _
    · simp_all
  change (∑'h:{h:O // h∉T},∑N∈F.powerset,∑Q∈F.powerset,if Disjoint N Q then
    canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val else 0)=_
  rw [Summable.tsum_finsetSum fun N hN=>summable_sum fun Q hQ=>hs N Q]
  apply Finset.sum_congr rfl
  intro N hN
  rw [Summable.tsum_finsetSum fun Q hQ=>hs N Q]
  apply Finset.sum_congr rfl
  intro Q hQ
  split_ifs <;> simp

end

end FirstPassCubeLabels

namespace SecondPassArithmetic
open FirstPassCubeLabels

section
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

variable (B : Finset ι) (ε₁ ε₂ : ι→Bool) (negative : Bool) (Ψ : O→*ℂ) (hΨ : ∀u,‖Ψ u‖≤1)
  (m c f : O) (H : Finset ι→ℂ) (S : Finset ι)

include hΨ in
omit [DecidableEq ι] in
lemma originalLabelColumn_core_norm_le :
    ‖originalLabelColumn p hg B ε₁ ε₂ negative (multiplicativeCoreColumn p Ψ m H) c f S‖≤‖H S‖ := by
  have hm (z:O):‖rowCoprimeMask (spans p) S z‖≤1:=by
    unfold rowCoprimeMask;split_ifs <;> simp
  have hrow (z:O):‖finiteSquarefreeRow (spans p) hg S z‖^4≤1:=by
    simpa using pow_le_pow_left₀ (norm_nonneg _)
      (finiteSquarefreeRow_norm_le_one (spans p) hg S z) 4
  simp only [originalLabelColumn,multiplicativeCoreColumn,norm_mul,norm_pow]
  calc
    _ ≤ 1*‖H S‖*1*1*1 := mul_le_mul
        (mul_le_mul
          (mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (hΨ _) (hm m) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1) <| norm_nonneg _)
            (hm _) (norm_nonneg _) <| by positivity)
          (hrow _) (pow_nonneg (norm_nonneg _) _) <| by positivity)
        (hrow _) (pow_nonneg (norm_nonneg _) _) <| by positivity
    _ = _ := by ring

omit [DecidableEq ι] in
lemma originalLabelColumn_core_test_ne_zero
    (h : originalLabelColumn p hg B ε₁ ε₂ negative
      (multiplicativeCoreColumn p Ψ m H) c f S≠0) : H S≠0 := by
  intro hz
  apply h
  simp only [originalLabelColumn,multiplicativeCoreColumn,hz,mul_zero,zero_mul]

end

end SecondPassArithmetic

end OAI
