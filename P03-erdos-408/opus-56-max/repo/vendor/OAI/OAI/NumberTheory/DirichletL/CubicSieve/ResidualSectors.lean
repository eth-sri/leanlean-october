module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.SquareParts

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap Classical

namespace SecondPassArithmetic

section

open ConcreteTraceCRT (eisEmbedding)

open EisensteinSchwartzPoisson (paperRadialFourier)

open FirstPassCubeLabels (primeProductNorm)

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hg : ∀ i, lambda ∉ Ideal.span {p i})
  (hinj : Function.Injective (fun i => Ideal.span {p i}))

def secondSourcePairKernel (e k : O) (H₁ H₂ : Finset ι → ℂ)
    (W : 𝓢(ℝ, ℂ)) (Y) (S T)  :=
  star (H₁ S) * H₂ T /
    (‖eisEmbedding (∏ i ∈ S, p i)‖ * ‖eisEmbedding (∏ i ∈ T, p i)‖) *
    paperRadialFourier W (Y * ‖eisEmbedding k‖ ^ 2 /
      (‖eisEmbedding e‖ ^ 2 * (primeProductNorm p S * primeProductNorm p T)))

theorem secondFrequencyKernel_eq_kernelPair (F)
    (Ψ₁ Ψ₂) (m r c d e k)
    (H₁ H₂) (W) (Y) :
    secondFrequencyKernel p hp hg hinj F Ψ₁ Ψ₂ m r c d e k H₁ H₂ W Y =
      Y * secondKernelPair p hp hg hinj F Ψ₁ Ψ₂ m r c d e k
        (secondSourcePairKernel p e k H₁ H₂ W Y) := by
  unfold secondFrequencyKernel secondKernelPair
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hd : Disjoint S T
  · simp only [ite_eq_left hd, secondSourcePairKernel]
    rw [secondGaussTerm_test_factors, Finset.prod_union hd, map_mul, norm_mul,
      Complex.ofReal_mul, FirstPassCubeLabels.primeProductNorm_union p S T hd]
    ring
  grind

theorem secondFrequencyKernel_eq_child_sectors
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (F) (Ψ₁ Ψ₂) (m r c d e k)
    (H₁ H₂) (W) (Y) :
    secondFrequencyKernel p hp hg hinj F Ψ₁ Ψ₂ m r c d e k H₁ H₂ W Y =
      Y * ∑ z : SecondRayIndex, ∑ V ∈ F.powerset,
        secondTotalWeight p hp hcop hg Ψ₁ Ψ₂ m r c d e k (z,V) *
          secondChildKernelPair p hp hcop hg F V (secondRayMinus Ψ₁ z) (secondRayPlus Ψ₂ z)
            m r c d e k (-k) (secondSourcePairKernel p e k H₁ H₂ W Y) := by
  rw [secondFrequencyKernel_eq_kernelPair,
    secondKernelPair_eq_children p hp hcop hg hinj hc hpr]

def secondSourceCommonCoefficient (Ψ) (m c d) (G E)  :=
  ↑(‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2) *
    ((UniqueFactorizationMonoid.moebius (∏ i ∈ E, Ideal.span {p i}) : ℂ) /
      (‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E)‖ ^ 2 : ℝ))

section
variable (F : Finset ι) (Ψ : O →* ℂ) (m c d : O) (H : Finset ι → ℂ) (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (K : Finset ι → Finset ι → Finset O)

def truncatedSecondSource  :=
  ∑ G ∈ F.powerset, ∑ E : G.powerset, ∑ k ∈ K G E.val,
    secondSourceCommonCoefficient p hg Ψ m c d G E.val *
      secondFrequencyKernel p hp hg hinj F Ψ Ψ m
        (secondMaskQuotient p E.val G (Finset.mem_powerset.mp E.property)) c d
        (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k
        (fun U => H (G ∪ U)) (fun U => H (G ∪ U)) W Y

def secondSourceTail  :=
  ∑ G ∈ F.powerset, ∑ E : G.powerset,
    secondSourceCommonCoefficient p hg Ψ m c d G E.val *
      ∑' k : {k : O // k ∉ K G E.val},
        secondFrequencyKernel p hp hg hinj F Ψ Ψ m
          (secondMaskQuotient p E.val G (Finset.mem_powerset.mp E.property)) c d
          (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k.val
          (fun U => H (G ∪ U)) (fun U => H (G ∪ U)) W Y

end

theorem inputConjugateRow_eq_truncated_add_tail
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (F) (Ψ) (m c d) (H)
    (W) (Y) (hY : 0 < Y) (K) :
    ∑' z : O, W (‖eisEmbedding z‖ ^ 2 / Y) *
      (↑(‖inputConjugateRow p hg F Ψ m c d H z‖ ^ 2) : ℂ) =
      truncatedSecondSource p hp hg hinj F Ψ m c d H W Y K +
        secondSourceTail p hp hg hinj F Ψ m c d H W Y K := by
  rw [show ∑' z : O, W (‖eisEmbedding z‖ ^ 2 / Y) * (↑(‖inputConjugateRow p hg F Ψ m c d H z‖ ^ 2) : ℂ) = ∑ G ∈ F.powerset, (↑(‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2) : ℂ) * ∑ E : G.powerset, (UniqueFactorizationMonoid.moebius (∏ i ∈ E.val, Ideal.span {p i}) : ℂ) / (‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val)‖ ^ 2 : ℝ) * ∑' k : O, secondFrequencyKernel p hp hg hinj F Ψ Ψ m (secondMaskQuotient p E.val G (Finset.mem_powerset.mp E.property)) c d (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k (fun U => H (G ∪ U)) (fun U => H (G ∪ U)) W Y by
      rw [inputConjugateRow_smoothed_second_poisson p hg hp hinj hc F Ψ m c d H W Y hY]
      apply Finset.sum_congr rfl
      intro G hG
      change secondOverlapBlock p hp hg hinj F G Ψ m c d H W Y = _
      rw [show secondOverlapBlock p hp hg hinj F G Ψ m c d H W Y = (↑(‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2) : ℂ) * ∑ E ∈ G.powerset, (UniqueFactorizationMonoid.moebius (∏ i ∈ E, Ideal.span {p i}) : ℂ) / (‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E)‖ ^ 2 : ℝ) * ∑' k : O, residualSecondMode p hp hg hinj F G Ψ Ψ m c d (fun U => H (G ∪ U)) (fun U => H (G ∪ U)) (primeSubsetGenerator (fun i => Ideal.span {p i}) E) k W Y by
          let a := (↑(‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2))
          let w := fun E =>
            (UniqueFactorizationMonoid.moebius (∏ i ∈ E, Ideal.span {p i}) : ℂ) /
              (‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E)‖ ^ 2 : ℝ)
          let f := fun (E S T) k => if Disjoint S T then
            star (OAI.FirstCauchyArithmetic.supportMobius (fun i => Ideal.span {p i}) S *
              secondInputCoefficient p hg Ψ m c d (fun U => H (G ∪ U)) S) *
            (OAI.FirstCauchyArithmetic.supportMobius (fun i => Ideal.span {p i}) T *
              secondInputCoefficient p hg Ψ m c d (fun U => H (G ∪ U)) T) *
            secondPairRadialMode p hp hg hinj S T (primeSubsetGenerator (fun i => Ideal.span {p i}) E) k W Y
            else 0
          have hterm (S T : Finset ι) :
              (if Disjoint S T then overlapPairWeight p hg Ψ m c d H G S T *
                maskedSecondDual p hg hp hinj G S T W Y else 0) =
              a * ∑ E ∈ G.powerset, w E * ∑' k : O, f E S T k := by
            by_cases hd : Disjoint S T
            · simp only [ite_eq_left hd, maskedSecondDual_eq_modes p hp hg hinj,
                overlapPairWeight, f, Finset.mul_sum, tsum_mul_left]
              grind
            · simp [hd, f]
          calc
            _ = a * ∑ S ∈ (F \ G).powerset, ∑ T ∈ (F \ G).powerset,
                ∑ E ∈ G.powerset, w E * ∑' k : O, f E S T k := by
              simp only [secondOverlapBlock, hterm, Finset.mul_sum]
            _ = a * ∑ S ∈ (F \ G).powerset, ∑ E ∈ G.powerset,
                ∑ T ∈ (F \ G).powerset, w E * ∑' k : O, f E S T k := by
              congr 1
              apply Finset.sum_congr rfl
              intro S hS
              rw [Finset.sum_comm]
            _ = a * ∑ E ∈ G.powerset, ∑ S ∈ (F \ G).powerset,
                ∑ T ∈ (F \ G).powerset, w E * ∑' k : O, f E S T k := by
              congr 1
              rw [Finset.sum_comm]
            _ = _ := by
              congr 1
              apply Finset.sum_congr rfl
              intro E hE
              rw [residualSecondMode_tsum p hp hg hinj F G Ψ Ψ m c d
                _ (fun U => H (G ∪ U))
                (primeSubsetGenerator (fun i => Ideal.span {p i}) E)
                (primeSubsetGenerator_ne_zero _ E) W Y hY]
              simp only [Finset.mul_sum]
              rfl]
      congr 1
      rw [← Finset.sum_coe_sort (s := G.powerset)]
      apply Finset.sum_congr rfl
      intro E hE
      congr 1
      apply tsum_congr
      intro k
      exact residualSecondMode_eq_frequencyKernel p hp hg hinj F G E.val
        (Finset.mem_powerset.mp E.property) Ψ Ψ m c d
        (fun U => H _) (fun U => H _) k W Y]
  unfold truncatedSecondSource secondSourceTail
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro G hG
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  rw [← (show Summable (fun k => secondFrequencyKernel p hp hg hinj F Ψ Ψ m (secondMaskQuotient p E.val G (Finset.mem_powerset.mp E.property)) c d (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k (fun U => H _) (fun U => H _) W Y) by
      simp_rw [← residualSecondMode_eq_frequencyKernel p hp hg hinj F G E.val
        (Finset.mem_powerset.mp E.property) Ψ Ψ m c d (fun U => H _) (fun U => H _)]
      apply summable_sum
      intro S hS
      apply summable_sum
      intro T hT
      by_cases hd : Disjoint S T
      · simp only [ite_eq_left hd]
        exact (secondPairRadialMode_summable p hp hg hinj S T (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) (primeSubsetGenerator_ne_zero _ _) W Y hY).mul_left _
      · simp only [ite_eq_right hd]
        exact summable_zero).sum_add_tsum_subtype_compl (K G E.val)]
  simp only [secondSourceCommonCoefficient, mul_add, Finset.mul_sum]
  ring_nf

theorem truncatedSecondSource_eq_child_sectors
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (F) (Ψ) (m c d) (H)
    (W) (Y) (K) :
    truncatedSecondSource p hp hg hinj F Ψ m c d H W Y K =
      ∑ G ∈ F.powerset, ∑ E : G.powerset,
        ∑ z : SecondRayIndex, ∑ V ∈ F.powerset, ∑ k ∈ K G E.val,
          Y * secondSourceCommonCoefficient p hg Ψ m c d G E.val *
            secondTotalWeight p hp hcop hg Ψ Ψ m
              (secondMaskQuotient p E.val G (Finset.mem_powerset.mp E.property)) c d
              (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k (z,V) *
          secondChildKernelPair p hp hcop hg F V (secondRayMinus Ψ z) (secondRayPlus Ψ z)
            m (secondMaskQuotient p E.val G (Finset.mem_powerset.mp E.property)) c d
            (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k (-k)
            (secondSourcePairKernel p (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) k
              (fun U => H (G ∪ U)) (fun U => H (G ∪ U)) W Y) := by
  unfold truncatedSecondSource
  apply Finset.sum_congr rfl
  intro G hG
  apply Finset.sum_congr rfl
  intro E hE
  simp_rw [secondFrequencyKernel_eq_child_sectors p hp hg hinj hcop hc hpr]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_comm]
  grind

end

@[ext] structure SecondExpansionData (ι : Type*) where
  sourceCommon : Finset ι
  divisor : Finset ι
  overlap : Finset ι
  frequency : O
  deriving DecidableEq

variable {ι : Type*} (P : ι → Ideal O) (S : Finset ι)

theorem rowCoprimeMask_eq_of_span_eq {a b : O} (hab : Ideal.span {a} = Ideal.span {b}) :
    rowCoprimeMask P S a = rowCoprimeMask P S b := by
  have hm (i : ι) : a ∈ P i ↔ b ∈ P i := by
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_le_iff_mem, hab]
  simp only [rowCoprimeMask, hm]

theorem rowCoprimeMask_mul_eq_of_span_eq (m : O) {a b : O} (hab : Ideal.span {a} = Ideal.span {b}) :
    rowCoprimeMask P S (m*a) = rowCoprimeMask P S (m*b) := by
  apply rowCoprimeMask_eq_of_span_eq P S
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton, hab]

end SecondPassArithmetic

namespace UnrestrictedIdealReindex

abbrev O := ActualEisensteinCubic.O

open ConcretePrimeRowBridge PrimaryIdealUnitReindex CanonicalQuadraticSieve

abbrev NonzeroIdeal := {I : Ideal O // I ≠ 0}

abbrev NonzeroElement := {z : O // z ≠ 0}

theorem span_unit_generator (u : Oˣ) (I : NonzeroIdeal) :
    Ideal.span {u.val * idealGenerator I.val} = I.val := by
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, span_idealGenerator]

def unitIdealToElement (p : Oˣ × NonzeroIdeal) : NonzeroElement :=
  ⟨p.1.val * idealGenerator p.2.val, mul_ne_zero p.1.ne_zero (idealGenerator_ne_zero p.2.val p.2.property)⟩

def unitIdealEquiv : Oˣ × NonzeroIdeal ≃ NonzeroElement :=
  Equiv.ofBijective unitIdealToElement (by
      constructor
      · intro p q hpq
        have he : p.1.val * idealGenerator p.2.val = q.1.val * idealGenerator q.2.val := congrArg Subtype.val hpq
        have hi : p.2 = q.2 := by
          apply Subtype.ext
          simpa only [span_unit_generator] using congrArg (fun z => Ideal.span {z}) he
        have hu : p.1 = q.1 := by
          apply Units.ext
          rw [hi] at he
          exact mul_right_cancel₀ (idealGenerator_ne_zero q.2.val q.2.property) he
        grind
      · intro z
        let I : NonzeroIdeal := ⟨Ideal.span {z.val}, Ideal.span_singleton_eq_bot.not.mpr z.property⟩
        obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (span_idealGenerator I.val)
        refine ⟨(u, I), Subtype.ext ?_⟩
        change u.val * idealGenerator I.val = z.val
        grind)

theorem tsum_unit_invariant_of_zero (f : O → ℂ) (hf : Summable f) (h0 : f 0 = 0)
    (hu : ∀ (u : Oˣ) (z : O), f (u.val * z) = f z) :
    ∑' z : O, f z = (6 : ℂ) * ∑' I : NonzeroIdeal, f (idealGenerator I.val) := by
  rw [← show ∑' z : NonzeroElement, f z.val = ∑' z : O, f z by
      apply tsum_subtype_eq_of_support_subset
      intro z hz
      exact fun hz0 => hz (hz0 ▸ h0)]
  let : Finite Oˣ := finite_units
  let : Fintype Oˣ := Fintype.ofFinite _
  have hs : Summable (fun p : Oˣ × NonzeroIdeal => f (p.1.val * idealGenerator p.2.val)) :=
    unitIdealEquiv.summable_iff.mpr (hf.subtype _)
  rw [show ∑' z : NonzeroElement, f z.val = ∑' p : Oˣ × NonzeroIdeal, f (p.1.val * idealGenerator p.2.val) from (unitIdealEquiv.tsum_eq (fun z => f z.val)).symm, hs.tsum_prod]
  simp only [hu, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show Fintype.card Oˣ = 6 by simpa  using card_units_eq_six]
  norm_num
