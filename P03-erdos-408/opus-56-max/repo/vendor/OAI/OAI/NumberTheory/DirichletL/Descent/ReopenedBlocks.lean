module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedSource

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic

open scoped SchwartzMap

open ConcreteTraceCRT (eisEmbedding)

open ConcretePrimeRowBridge (idealGenerator)

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

def varyingCanonicalSourceTotal
    (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
    (pool) (Q) (labels)
    (β) (Ψ : O→*ℂ) (m : O)
    (H : Ideal O→(ι→₀ℕ)→Finset ι→ℂ) (W) (K)  :=
  ∑b∈reopenedCubeFamily Q,∑C∈(pool\b.support).powerset,∑I∈labels,
    reopenedPairCoefficient β b C I *
      canonicalCubeBeforePoisson p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (H I b.rightExponent) (H I b.leftExponent) W K

theorem varying_reopened_smoothed_source
    (p : ι → ActualEisensteinCubic.O) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (pool : Finset ι) (Q) (hQ : ∀ v ∈ Q,v.support ⊆ pool)
    (labels : Finset (Ideal ActualEisensteinCubic.O)) (β)
    (Ψ) (m) (H) (W : 𝓢(ℝ,ℂ)) (K) (hK : 0 < K) :
    ∑ I ∈ labels,∑' z : ActualEisensteinCubic.O,W (‖eisEmbedding z‖^2/K)*
      (‖varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I)
        (H I) z‖^2 : ℝ) =
    varyingCanonicalSourceTotal p hp hcop hg pool Q labels β Ψ m H W K := by
  rw [varyingCanonicalSourceTotal,sum_reopenedCubeFamily]
  simp only [reopenedPairCoefficient,CubeCoordinates.support]
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro I hI
      exact show ∑'z:O,W (‖eisEmbedding z‖^2/K)*(‖varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I) (H I) z‖^2:ℝ) = ∑v₂∈Q,∑v₁∈Q, star ((β I) v₂)*(β I) v₁ * canonicalCubeCorrelation p hp hcop hg pool (v₁.support∪v₂.support) v₁ v₂ Ψ Ψ m m (idealGenerator I) ((H I) v₂) ((H I) v₁) W K by
          let a : (ι→₀ℕ)×Finset ι→ℂ := fun b=>(β I) b.1*canonicalSourceCoefficient p hp hcop hg Ψ m (idealGenerator I) ((H I) b.1) b.2
          let r : (ι→₀ℕ)×Finset ι→O→ℂ := fun b z=>
            OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg pool b.1 z^3*
              finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg b.2 z
          have hr (b : (ι→₀ℕ)×Finset ι) (hb:b∈Q×ˢpool.powerset) (z:O) : ‖r b z‖≤1 := by
            rw [norm_mul,norm_pow]
            calc
              _ ≤ 1 * ‖finiteSquarefreeRow (fun i => Ideal.span {p i}) hg b.2 z‖ :=
                mul_le_mul_of_nonneg_right
                  (pow_le_one₀ (norm_nonneg _) (by
                      simp only [OAI.FirstPassCubeLabels.multiplicityRow,norm_prod,norm_pow]
                      calc
                        _ ≤ _ := by
                          apply Finset.prod_le_prod₀ (fun i hi=>by positivity)
                          intro i hi
                          apply pow_le_one₀ (norm_nonneg _)
                          let : Fintype (O⧸Ideal.span {p i}) := Fintype.ofFinite _
                          exact FiniteRayExpansion.norm_char_le_one _ _
                        _ = _ := by simp))
                  (norm_nonneg _)
              _ ≤ 1 := by simpa using finiteSquarefreeRow_norm_le_one _ hg b.2 z
          have he:=show ∑'z:O,W (‖eisEmbedding z‖^2/K)*(‖∑b∈ Q×ˢpool.powerset,a b*r b z‖^2:ℝ) = ∑b∈ Q×ˢpool.powerset,∑c∈ Q×ˢpool.powerset, star (a b)*a c *∑'z:O, star (r b z)*r c z *W (‖eisEmbedding z‖^2/K) by
              have hs (b c : ((ι →₀ ℕ) × Finset ι)) (hb:b∈ Q×ˢpool.powerset) (hc:c∈ Q×ˢpool.powerset) : Summable (fun z =>
                  star (r b z)*r c z *W (‖eisEmbedding z‖^2/K)) := by
                apply Summable.of_norm
                apply Summable.of_nonneg_of_le (fun z=>norm_nonneg _) _ (by
                    simpa  using
                      EisensteinSchwartzPoisson.actual_eisenstein_summable_norm
                        (EisensteinSchwartzPoisson.scaledRadialTest W K hK))
                intro z
                simp only [norm_mul,norm_star]
                calc
                  _ ≤ 1*1*‖W (‖eisEmbedding z‖^2/K)‖ := by
                    gcongr
                    · grind
                    grind
                  _ = _ := by ring
              have he (z:O) : W (‖eisEmbedding z‖^2/K)*(‖∑b∈ Q×ˢpool.powerset,a b*r b z‖^2:ℝ)=
                  ∑b∈ Q×ˢpool.powerset,∑c∈ Q×ˢpool.powerset, star (a b)*a c *(star (r b z)*r c z *W (‖eisEmbedding z‖^2/K)) := by
                rw [Complex.sq_norm (∑b∈ Q×ˢpool.powerset,a b*r b z),Complex.normSq_eq_conj_mul_self]
                simp only [map_sum,map_mul,starRingEnd_apply]
                rw [Finset.sum_mul_sum]
                simp only [Finset.mul_sum]
                grind
              simp_rw [he]
              rw [Summable.tsum_finsetSum (fun b hb=>summable_sum (fun c hc=>(hs b c hb hc).mul_left _))]
              apply Finset.sum_congr rfl
              intro b hb
              rw [Summable.tsum_finsetSum (fun c hc=>(hs b c hb hc).mul_left _)]
              apply Finset.sum_congr rfl
              intro c hc
              exact tsum_mul_left
          simp only [Finset.sum_product] at he
          change ∑'z:O,W (‖eisEmbedding z‖^2/K)*
            (‖varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I) (H I) z‖^2:ℝ) =_ at he
          rw [he]
          apply Finset.sum_congr rfl
          intro v₂ hv₂
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v₁ hv₁
          simp only [canonicalCubeCorrelation,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S hS
          apply Finset.sum_congr rfl
          intro T hT
          have hr₁ (z:O) : OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg pool v₁ z=
              OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg (v₁.support∪v₂.support) v₁ z := by
            rw [multiplicityRow_support p hg pool v₁ (hQ v₁ hv₁),multiplicityRow_support p hg _ v₁ Finset.subset_union_left]
          have hr₂ (z:O) : OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg pool v₂ z=
              OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg (v₁.support∪v₂.support) v₂ z := by
            rw [multiplicityRow_support p hg pool v₂ (hQ v₂ hv₂),multiplicityRow_support p hg _ v₂ Finset.subset_union_right]
          simp only [a,r,canonicalCubeSourcePair,star_mul,hr₁,hr₂]
          have ht : ∑'z:O, star (finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S z)*
              star (OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg (v₁.support∪v₂.support) v₂ z^3)*
              (OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg (v₁.support∪v₂.support) v₁ z^3*
              finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg T z) *W (‖eisEmbedding z‖^2/K) =
              ∑'z:O, star (finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S z)*
              finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg T z*
              star (OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg (v₁.support∪v₂.support) v₂ z^3)*
              OAI.FirstPassCubeLabels.multiplicityRow (fun i=>Ideal.span {p i}) hg (v₁.support∪v₂.support) v₁ z^3 *W (‖eisEmbedding z‖^2/K) := by
            apply tsum_congr
            intro z
            ring
          grind
    _ = ∑ v₂ ∈ Q,∑ v₁ ∈ Q,∑ I ∈ labels, star (β I v₂)*β I v₁ *
        canonicalCubeCorrelation p hp hcop hg pool (v₁.support∪v₂.support) v₁ v₂
          Ψ Ψ m m (idealGenerator I) (H I v₂)
          (H I v₁) W K := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v₂ hv₂
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v₂ hv₂
      apply Finset.sum_congr rfl
      intro v₁ hv₁
      simp_rw [canonicalCubeCorrelation_eq_blocks p hp hcop hg hinj hpr pool v₁ v₂ (Finset.union_subset (hQ v₁ hv₁) (hQ v₂ hv₂)),
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A₂ hA₂
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A₁ hA₁
      rw [Finset.sum_comm]
