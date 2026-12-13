module

public import OAI.NumberTheory.DirichletL.Descent.Poisson
public import OAI.NumberTheory.DirichletL.Descent.Completion

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open CompletedGauss FirstPassCubeLabels SecondPassArithmetic
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

section
variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ p i - 1) (pool : Finset ι)
  (Ψ : Eis →* ℂ) (m f k : Eis) (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
  (W : ℝ → ℂ) (X : ℝ)

def finiteCanonicalMarkedRow : ℂ :=
  fixedChildRow p hp hcop hg pool Ψ m
    (fun U => primeMark slots lists a U * W (primeProductNorm p U / X)) f k

include hpr in
omit [DecidableEq σ] in
theorem finiteCanonicalMarkedRow_actual_columns :
    finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a W X =
      ∑ U ∈ pool.powerset,
        columnWeight (CanonicalRowCompletion.rowTwist Ψ m f k)
          ⟮∏ i ∈ U, p i⟯ *
        (primeMark slots lists a U * W (primeProductNorm p U / X)) := by
  unfold finiteCanonicalMarkedRow fixedChildRow
  apply Finset.sum_congr rfl
  intro U hU
  have he := CanonicalRowCompletion.columnWeight_finset p hp hcop hg hpr U Ψ m f k
    fun U => primeMark slots lists a U * W (primeProductNorm p U / X)
  symm
  convert he using 1 ; simp only [secondChildColumn, canonicalSourceCoefficient] ; ring

end

theorem secondChildSum_marked_canonical
    (F V A : Finset ι) (Ψ : Eis →* ℂ) (m r c d e k : Eis)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (W : ℝ → ℂ) (X : ℝ) :
    secondChildSum p hp hcop hg F V Ψ m r c d e k
      (fun U => primeMark slots lists a (A ∪ U) * W (primeProductNorm p U / X)) =
    ∑ J ∈ slots.powerset, primeMark J lists a (A ∪ V) *
      finiteCanonicalMarkedRow p hp hcop hg (F \ V) Ψ (m * r)
        (c * e * ∏ i ∈ V, p i) (d * e * k)
        (slots \ J) (lists · \ (A ∪ V)) a W (X / primeProductNorm p V) := by
  unfold secondChildSum finiteCanonicalMarkedRow fixedChildRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N hN
  have hn : primeProductNorm p (V ∪ N) / X = primeProductNorm p N / (X / primeProductNorm p V) := by
    rw [primeProductNorm_union p V N <| Finset.disjoint_left.mpr fun i hi hn =>
      Finset.mem_sdiff.mp (Finset.mem_powerset.mp hN hn) |>.2 hi]
    simp only [div_div_eq_mul_div]
    ring
  have hmark := primeMark_priority slots lists a (A ∪ V) N
  simp only [primeMark_residual_lists] at hmark
  simp only [secondChildColumn, ← Finset.union_assoc, hn]
  rw [hmark]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  ring

section
variable (pool B : Finset ι) (Ψ : Eis →* ℂ) (m f k : Eis) (slots : Finset σ)
  (lists : σ → Finset ι) (a : σ → ι → ℂ) (W : ℝ → ℂ) (X : ℝ)
  (hB : ∀ i ∈ B, m * f ∈ ⟮p i⟯)
include hB

omit [DecidableEq σ] in
theorem finiteCanonicalMarkedRow_restore_pool :
    finiteCanonicalMarkedRow p hp hcop hg (pool \ B) Ψ m f k slots lists a W X =
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a W X :=
  fixedChildRow_restore_killed_pool p hp hcop hg pool B Ψ m f k _ hB

omit [DecidableEq σ] in
theorem finiteCanonicalMarkedRow_restore_lists :
    finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots (lists · \ B) a W X =
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m f k slots lists a W X := by
  unfold finiteCanonicalMarkedRow fixedChildRow
  apply Finset.sum_congr rfl
  intro U hU
  by_cases hd : Disjoint B U
  · simp only [secondChildColumn, ← primeMark_residual_lists, Finset.sdiff_eq_self_of_disjoint hd.symm]
  · obtain ⟨i, hiB, hiU⟩ := Finset.not_disjoint_iff.mp hd
    rw [secondChildColumn_zero_of_mask_label_mem p hp hcop hg Ψ m f k _ U i hiU <| hB i hiB,
      secondChildColumn_zero_of_mask_label_mem p hp hcop hg Ψ m f k _ U i hiU <| hB i hiB]

end

theorem secondChildSum_marked_fixed_pool
    (F V A : Finset ι) (Ψ : Eis →* ℂ) (m r c d e k : Eis)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (W : ℝ → ℂ) (X : ℝ) :
    secondChildSum p hp hcop hg F V Ψ m r c d e k
      (fun U => primeMark slots lists a (A ∪ U) * W (primeProductNorm p U / X)) =
    ∑ J ∈ slots.powerset, primeMark J lists a (A ∪ V) *
      finiteCanonicalMarkedRow p hp hcop hg F Ψ (m * r)
        (c * e * ∏ i ∈ V, p i) (d * e * k)
        (slots \ J) (lists · \ A) a W (X / primeProductNorm p V) := by
  rw [secondChildSum_marked_canonical]
  apply Finset.sum_congr rfl
  intro J hJ
  congr 1
  have hV (i : ι) (hi : i ∈ V) :=
    Ideal.mem_span_singleton.mpr <| dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hi) <| c * e) <| m * r
  rw [finiteCanonicalMarkedRow_restore_pool p hp hcop hg F V Ψ (m * r)
    (c * e * ∏ i ∈ V, p i) (d * e * k) _ _ _ _ _ hV]
  rw [show (fun i => lists i \ (A ∪ V)) = (fun i => (lists i \ A) \ V) by
    funext i
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto]
  apply finiteCanonicalMarkedRow_restore_lists <;> assumption

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

theorem bounded_row_square_expansion {β : Type*}
    (C : Finset β) (a : β→ℂ) (r : β→Eis→ℂ) (hr : ∀b∈C,∀z,‖r b z‖≤1)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    (∑'z:Eis,W (‖eisEmbedding z‖^2/K)*(‖∑b∈C,a b*r b z‖^2:ℝ))=
      ∑b∈C,∑c∈C,star (a b)*a c*∑'z:Eis,star (r b z)*r c z*W (‖eisEmbedding z‖^2/K) := by
  have hs (b c : β) (hb:b∈C) (hc:c∈C) : Summable fun z:Eis =>
      star (r b z)*r c z*W (‖eisEmbedding z‖^2/K) := by
    have hW : Summable fun z:Eis=>‖W <| ‖eisEmbedding z‖^2/K‖ := by
      simpa only [EisensteinSchwartzPoisson.scaledRadialTest_apply] using
        EisensteinSchwartzPoisson.actual_eisenstein_summable_norm
          <| EisensteinSchwartzPoisson.scaledRadialTest W K hK
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun z=>norm_nonneg _) _ hW
    intro z
    simp only [norm_mul,norm_star]
    calc
      _ ≤ 1*1*‖W <| ‖eisEmbedding z‖^2/K‖ := by
        bound
      _ = _ := by ring
  have he (z:Eis) : W (‖eisEmbedding z‖^2/K)*(‖∑b∈C,a b*r b z‖^2:ℝ)=
      ∑b∈C,∑c∈C,star (a b)*a c*(star (r b z)*r c z*W (‖eisEmbedding z‖^2/K)) := by
    rw [Complex.sq_norm <| ∑b∈C,a b*r b z,Complex.normSq_eq_conj_mul_self]
    simp only [map_sum,map_mul,starRingEnd_apply]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum fun b hb=>summable_sum fun c hc=>hs b c hb hc |>.mul_left _]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Summable.tsum_finsetSum fun c hc=>hs b c hb hc |>.mul_left _]
  apply Finset.sum_congr rfl
  intro c hc
  exact tsum_mul_left

variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (hQ : ∀v∈Q,v.support⊆pool) (β : (ι→₀ℕ)→ℂ)
  (Ψ : Eis→*ℂ) (m f : Eis) (H : (ι→₀ℕ)→Finset ι→ℂ)

def varyingReopenedRow (z : Eis) : ℂ :=
  ∑v∈Q,∑S∈pool.powerset,
    β v*canonicalSourceCoefficient p hp hcop hg Ψ m f (H v) S*
    (multiplicityRow (spans p) hg pool v z^3*
      finiteSquarefreeRow (spans p) hg S z)

include hQ in
theorem varying_reopened_smoothed_expand (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    (∑'z:Eis,W (‖eisEmbedding z‖^2/K)*(‖varyingReopenedRow p hp hcop hg pool Q β Ψ m f H z‖^2:ℝ))=
      ∑v₂∈Q,∑v₁∈Q,star (β v₂)*β v₁*
        canonicalCubeCorrelation p hp hcop hg pool (v₁.support∪v₂.support) v₁ v₂ Ψ Ψ m m f (H v₂) (H v₁) W K := by
  let a : (ι→₀ℕ)×Finset ι→ℂ := fun b=>β b.1*canonicalSourceCoefficient p hp hcop hg Ψ m f (H b.1) b.2
  let r : (ι→₀ℕ)×Finset ι→Eis→ℂ := fun b z=>
    multiplicityRow (spans p) hg pool b.1 z^3*
      finiteSquarefreeRow (spans p) hg b.2 z
  have hr (b : (ι→₀ℕ)×Finset ι) (hb:b∈Q×ˢpool.powerset) (z:Eis) : ‖r b z‖≤1 := by
    dsimp [r]
    rw [norm_mul,norm_pow]
    exact le_trans (mul_le_mul_of_nonneg_right
          (pow_le_one₀ (norm_nonneg _) <| multiplicityRow_norm_le_one p hg pool b.1 z)
          <| norm_nonneg _) <| by simpa using finiteSquarefreeRow_norm_le_one _ hg b.2 z
  have he:=bounded_row_square_expansion (Q×ˢpool.powerset) a r hr W K hK
  simp only [Finset.sum_product] at he
  change (∑'z:Eis,W (‖eisEmbedding z‖^2/K)*
    (‖varyingReopenedRow p hp hcop hg pool Q β Ψ m f H z‖^2:ℝ))=_ at he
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
  have hr₁ (z:Eis) : multiplicityRow (spans p) hg pool v₁ z=
      multiplicityRow (spans p) hg (v₁.support∪v₂.support) v₁ z := by
    rw [multiplicityRow_support p hg pool v₁ <| hQ v₁ hv₁,multiplicityRow_support p hg _ v₁ Finset.subset_union_left]
  have hr₂ (z:Eis) : multiplicityRow (spans p) hg pool v₂ z=
      multiplicityRow (spans p) hg (v₁.support∪v₂.support) v₂ z := by
    rw [multiplicityRow_support p hg pool v₂ <| hQ v₂ hv₂,multiplicityRow_support p hg _ v₂ Finset.subset_union_right]
  simp only [a,r,canonicalCubeSourcePair,star_mul,hr₁,hr₂]
  grind

end

section
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic CompletedGauss
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

section
variable (Ψ : Eis →* ℂ)

theorem secondChildColumn_label_transfer (m a f k : Eis)
    (H : Finset ι → ℂ) (S : Finset ι) :
    secondChildColumn p hp hcop hg Ψ m (a*f) k H S =
      secondChildColumn p hp hcop hg Ψ m f (a^4*k) H S := by
  simp only [secondChildColumn, finiteSquarefreeRow, map_mul, map_pow,
    Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
  ring

theorem secondChildColumn_generator_unit (u : Eisˣ) (m f d k : Eis)
    (H : Finset ι → ℂ) (S : Finset ι) :
    secondChildColumn p hp hcop hg Ψ m ((u:Eis)*f) ((u:Eis)*d*k) H S =
      secondChildColumn p hp hcop hg Ψ m f (d*((u:Eis)^5*k)) H S := by
  rw [secondChildColumn_label_transfer]
  congr 1
  ring

end

omit [DecidableEq σ] in
theorem finiteCanonicalMarkedRow_label_transfer (F : Finset ι) (Ψ : Eis →* ℂ)
    (m a f k : Eis) (slots : Finset σ) (lists : σ → Finset ι) (coeff : σ → ι → ℂ)
    (W : ℝ → ℂ) (X : ℝ) :
    finiteCanonicalMarkedRow p hp hcop hg F Ψ m (a*f) k slots lists coeff W X =
      finiteCanonicalMarkedRow p hp hcop hg F Ψ m f (a^4*k) slots lists coeff W X := by
  simp only [finiteCanonicalMarkedRow,fixedChildRow,secondChildColumn_label_transfer]

theorem generator_eq_unit_primary (I : EisIdeal) (e : Eis)
    (he : ⟮e⟯ = I) (hI : primaryGenerator I ≠ 0) :
    ∃ u : Eisˣ, e = (u:Eis)*primaryGenerator I := by
  obtain ⟨u,hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp <| primaryGenerator_spec I hI |>.1.trans he.symm)
  exact ⟨u,by simpa only [mul_comm] using hu.symm⟩

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
open ConcretePrimeRowBridge (idealGenerator)

variable {ι : Type*} [DecidableEq ι]

def varyingCanonicalSourceTotal
    (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals)
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis)
    (H : EisIdeal→(ι→₀ℕ)→Finset ι→ℂ) (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑b∈reopenedCubeFamily Q,∑C∈(pool\b.support).powerset,∑I∈labels,
    reopenedPairCoefficient β b C I *
      canonicalCubeBeforePoisson p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (H I b.rightExponent) (H I b.leftExponent) W K

theorem varying_reopened_smoothed_source
    (p : ι → ActualEisensteinCubic.O) (hp : ∀ i,p i ≠ 0) [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
    (hinj : Function.Injective <| spans p)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (pool : Finset ι) (Q : Finset (ι →₀ ℕ)) (hQ : ∀ v ∈ Q,v.support ⊆ pool)
    (labels : EisIdeals) (β : EisIdeal → (ι →₀ ℕ) → ℂ)
    (Ψ : ActualEisensteinCubic.O →* ℂ) (m : ActualEisensteinCubic.O) (H : EisIdeal→(ι→₀ℕ)→Finset ι→ℂ) (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) :
    (∑ I ∈ labels,∑' z : ActualEisensteinCubic.O,W (‖eisEmbedding z‖^2/K)*
      (‖varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I)
        (H I) z‖^2 : ℝ)) =
    varyingCanonicalSourceTotal p hp hcop hg pool Q labels β Ψ m H W K := by
  rw [varyingCanonicalSourceTotal,sum_reopenedCubeFamily]
  simp only [reopenedPairCoefficient,CubeCoordinates.support]
  calc
    _ = ∑ I ∈ labels,∑ v₂ ∈ Q,∑ v₁ ∈ Q,star (β I v₂)*β I v₁*
        canonicalCubeCorrelation p hp hcop hg pool (v₁.support∪v₂.support) v₁ v₂
          Ψ Ψ m m (idealGenerator I) (H I v₂)
          (H I v₁) W K := by
      apply Finset.sum_congr rfl
      intro I hI
      apply varying_reopened_smoothed_expand <;> assumption
    _ = ∑ v₂ ∈ Q,∑ v₁ ∈ Q,∑ I ∈ labels,star (β I v₂)*β I v₁*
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
      simp_rw [canonicalCubeCorrelation_eq_blocks p hp hcop hg hinj hpr pool v₁ v₂ <| Finset.union_subset (hQ v₁ hv₁) <| hQ v₂ hv₂,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A₂ hA₂
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A₁ hA₁
      rw [Finset.sum_comm]

end
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι→Eis) [MaximalSpans p]
  (hinj : Function.Injective <| spans p)

omit [DecidableEq σ] in
include hinj in
theorem prime_dvd_span_primeProduct (S : Finset ι) (v : ι→ℕ) (i : ι) :
    (⟮p i⟯:EisIdeal)∣⟮primeProduct p S v⟯ ↔ i∈S ∧ 0<v i := by
  simp only [primeProduct,FiniteGaussPhase.span_finset_prod,←Ideal.span_singleton_pow]
  rw [←dvd_iff_emultiplicity_pos,primeIdealProduct_emultiplicity (spans p) hinj]
  by_cases hi : i∈S <;> simp [hi]

omit [DecidableEq σ] in
include hinj in
theorem prime_dvd_reopened_index (S : Finset ι) (v : ι→₀ℕ) (i : ι) :
    (⟮p i⟯:EisIdeal)∣⟮∏k∈S,p k⟯*⟮primeProduct p v.support v⟯^3 ↔
      i∈S∪v.support := by
  have hi : Prime (⟮p i⟯:EisIdeal) := Ideal.prime_of_isPrime (NeZero.ne _) inferInstance
  have hs := prime_dvd_span_primeProduct p hinj S (fun _=>1) i
  simp only [primeProduct,pow_one,Nat.zero_lt_one,and_true] at hs
  rw [hi.dvd_mul,hi.dvd_pow_iff_dvd (by decide : (3:ℕ)≠0),hs,
    prime_dvd_span_primeProduct p hinj v.support v i,Finset.mem_union]
  grind

include hinj in

omit [DecidableEq σ] in
theorem reopened_whole_mark_divisibility (slots : Finset σ) (lists : σ→Finset ι)
    (a : σ→ι→ℂ) (S : Finset ι) (v : ι→₀ℕ) :
    primeMark slots lists a (S∪v.support) =
    ∏j∈slots,∑i∈lists j,if (⟮p i⟯:EisIdeal)∣
      ⟮∏k∈S,p k⟯*⟮primeProduct p v.support v⟯^3 then a j i else 0 := by
  unfold primeMark primeSlot
  simp_rw [prime_dvd_reopened_index p hinj]

end OAI.SevenEighths.InverseMoment
