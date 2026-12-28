module

public import OAI.NumberTheory.DirichletL.Eisenstein.CompactEnergyFamilies

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic Ideal NumberField Set

open scoped Classical

namespace CanonicalRowCompletion

section

open CompletedGauss hiding O

open ConcretePrimeRowBridge hiding O

theorem idealRowHom_zero_of_dvd (x) {P I }
    (hP : Prime P) (hPI : P∣I) (hx : x∈P) : idealRowHom x I = 0 := by
  obtain ⟨J,rfl⟩ := hPI
  rw [map_mul]
  have hz : idealRowHom x P = 0 := by
    rw [idealRowHom,primeValueHom_prime _ P hP, show localRowValue x P = 0 by
        unfold localRowValue
        split_ifs with h
        · let : P.IsMaximal := h.1
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          simp
        · rfl]
  grind

theorem columnWeight_zero_of_mask (Ψ) (m f z) {P I : Ideal ActualEisensteinCubic.O}
    (hP : Prime P) (hPI : P∣I) (hm : m∈P) :
    columnWeight (rowTwist Ψ m f z) I = 0 := by
  unfold columnWeight
  by_cases hg : primaryGenerator I=0
  · rw [hg]
    change squarefreeGaussCoefficient I * (Ψ 0 * idealRowHom _ (Ideal.span {0})) = 0
    rw [Ideal.span_singleton_zero]
    change squarefreeGaussCoefficient I * (Ψ 0 * idealRowHom _ 0) = 0
    grind
  · change squarefreeGaussCoefficient I *
      (Ψ _ * idealRowHom _ (Ideal.span {primaryGenerator I})) = 0
    rw [(primaryGenerator_spec I hg).1,idealRowHom_zero_of_dvd _ hP hPI (by
        exact P.mul_mem_right z (P.mul_mem_right (f^4) (by
            rw [show m^6=m^5*m by ring]
            exact P.mul_mem_left (m^5) hm))),mul_zero,mul_zero]

theorem weighted_column_support (S : Finset (Ideal ActualEisensteinCubic.O)) (D : ℕ)
    (hSp : ∀P∈S,Prime P) (Ψ) (m f z) (hm : ∀P∈S,m∈P)
    (W : ℝ → ℂ) (b X) (hX : 0<X)
    (hW : ∀t,W t≠0 → t≤b) (hD : b*X≤D)
    {I : Ideal ActualEisensteinCubic.O}
    (hn : columnWeight (rowTwist Ψ m f z) I * W ((Ideal.absNorm I:ℝ)/X) ≠ 0) :
    I∈InitialMeanSquare.outsideSquarefreeIdeals S D := by
  have hc : columnWeight (rowTwist Ψ m f z) I ≠ 0 :=
    by grind
  have hI : I≠0 := fun h=>hc (by rw [h,columnWeight_zero])
  apply Finset.mem_filter.mpr
  refine ⟨mem_outsideIdealsUpTo.mpr ⟨?_,?_,?_⟩,by
      by_contra h
      exact hc (by simp [columnWeight,squarefreeGaussCoefficient,h])⟩
  · exact Nat.one_le_iff_ne_zero.mpr (fun h=>hI (Ideal.absNorm_eq_zero_iff.mp h))
  · exact_mod_cast ((div_le_iff₀ hX).mp (hW _ (show W (Ideal.absNorm I /X) ≠ 0 by grind))).trans hD
  grind [columnWeight_zero_of_mask]

end

section

open CompletedGauss hiding O

open FirstPassCubeLabels hiding O

theorem localRowValue_mul (a b) (P) :
    localRowValue (a*b) P = localRowValue a P * localRowValue b P := by
  unfold localRowValue
  grind

theorem idealRowHom_argument_mul (a b) (I) :
    idealRowHom (a*b) I = idealRowHom a I * idealRowHom b I := by
  by_cases hI : I=0
  · grind
  change (if I=0 then 0 else _) = (if I=0 then 0 else _) * if I=0 then 0 else _
  simp only [ite_eq_right hI]
  have hprod (s : Multiset (Ideal ActualEisensteinCubic.O)) :
      (s.map (localRowValue (a*b))).prod =
        (s.map (localRowValue a)).prod * (s.map (localRowValue b)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons P s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      rw [localRowValue_mul,ih]
      ring
  exact hprod _

theorem rowTwist_row_factor (Ψ) (m f z n) :
    rowTwist Ψ m f z n =
      rowTwist Ψ m f 1 n * idealRowHom z (Ideal.span {n}) := by
  change Ψ n * idealRowHom (m^6*f^4*z) (Ideal.span {n}) =
    Ψ n * idealRowHom (m^6*f^4*1) (Ideal.span {n}) * idealRowHom z (Ideal.span {n})
  rw [mul_one,idealRowHom_argument_mul]
  ring

theorem cubeWeight_row_factor (Ψ) (m f z) (B : Ideal ActualEisensteinCubic.O) :
    cubeWeight (rowTwist Ψ m f z) B =
      cubeWeight (rowTwist Ψ m f 1) B * idealRowHom z B^3 := by
  by_cases hB : primaryGenerator B=0
  · have hzero (x:ActualEisensteinCubic.O) : rowTwist Ψ m f x (primaryGenerator B) = 0 := by
      rw [hB]
      change Ψ 0 * idealRowHom _ (Ideal.span {0}) = 0
      rw [Ideal.span_singleton_zero]
      change Ψ 0 * idealRowHom _ 0 = 0
      grind
    change _ * rowTwist Ψ m f z (primaryGenerator B)^3 / _ =
      _ * rowTwist Ψ m f 1 (primaryGenerator B)^3 / _ * _
    grind
  · change _ * rowTwist Ψ m f z (primaryGenerator B)^3 / _ =
      _ * rowTwist Ψ m f 1 (primaryGenerator B)^3 / _ * _
    rw [rowTwist_row_factor,(primaryGenerator_spec B hB).1,mul_pow]
    ring

theorem idealRowHom_prime_powers {ι } (P : ι → Ideal ActualEisensteinCubic.O)
    [∀i,(P i).IsMaximal] (hg : ∀i,lambda∉P i) (pool)
    (v) (z) :
    idealRowHom z (∏i∈pool, P i ^v i) = multiplicityRow P hg pool v z := by
  rw [map_prod]
  simp only [map_pow,multiplicityRow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [idealRowHom_prime z (P i) (hg i)]

end

section

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

open SecondPassArithmetic hiding O

def excludedGenerator (S : Finset (Ideal ActualEisensteinCubic.O)) : ActualEisensteinCubic.O := idealGenerator (∏P∈S,P)

theorem excludedGenerator_mem (S) {P } (hP : P∈S) :
    excludedGenerator S∈P := by
  have hm : idealGenerator (∏Q∈S,Q)∈Ideal.span {idealGenerator (∏Q∈S,Q)} :=
    by simp
  rw [span_idealGenerator] at hm
  exact (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun Q=>Q) hP)) hm

theorem excludedGenerator_not_mem_pool (S : Finset (Ideal ActualEisensteinCubic.O)) (D)
    (hSp : ∀P∈S,Prime P)
    (i : primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)) :
    excludedGenerator S∉i.val := by
  intro hm
  have hprime := Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance
  have hspan := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  change Ideal.span {idealGenerator (∏Q∈S,Q)} ≤ i.val at hspan
  rw [span_idealGenerator] at hspan
  obtain ⟨P,hPS,hPi⟩ := (hprime.dvd_finsetProd_iff (fun Q=>Q)).mp (Ideal.dvd_iff_le.mpr hspan)
  obtain ⟨I,hI,hfactor⟩ := mem_primePool_iff.mp i.property
  exact (mem_outsideIdealsUpTo.mp ((Finset.mem_filter.mp hI).1)).2.2 P hPS ((prime_dvd_prime_iff_eq hprime (hSp P hPS)).mp hPi ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hfactor)

theorem outside_pool_fixed_mask (S : Finset (Ideal ActualEisensteinCubic.O)) (D)
    (hbad : fixedBadPrimes⊆S) (hSp : ∀P∈S,Prime P)
    (T) :
    rowCoprimeMask (fun i=>Ideal.span {poolPrimary (InitialMeanSquare.outsideSquarefreeIdeals S D) i})
      T (excludedGenerator S) = 1 := by
  unfold rowCoprimeMask
  rw [ite_eq_right]
  rintro ⟨i,hi,hmem⟩
  change excludedGenerator S ∈ Ideal.span {poolPrimary (InitialMeanSquare.outsideSquarefreeIdeals S D) i} at hmem
  rw [poolPrimary_span _ (InitialMeanSquare.outsideSquarefree_admissible S D hbad)] at hmem
  exact excludedGenerator_not_mem_pool S D hSp i hmem

theorem canonicalSourceCoefficient_fixed_mask {ι } [DecidableEq ι]
    (p : ι → ActualEisensteinCubic.O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hg : ∀i,lambda∉Ideal.span {p i}) (Ψ : ActualEisensteinCubic.O →* ℂ) (m c f : ActualEisensteinCubic.O)
    (H) (T)
    (hc : rowCoprimeMask (fun i=>Ideal.span {p i}) T c=1) :
    canonicalSourceCoefficient p hp hcop hg Ψ (m*c) f H T =
      canonicalSourceCoefficient p hp hcop hg Ψ m f H T := by
  simp only [canonicalSourceCoefficient,FirstPassCubeLabels.mask_mul _ hg,hc,mul_one]

end

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

open CompletedGauss hiding O

def cubeIndex (F : Finset (Ideal ActualEisensteinCubic.O)) (B : Ideal ActualEisensteinCubic.O) : primePool F →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i=>(UniqueFactorizationMonoid.normalizedFactors B).count i.val)

@[simp] theorem cubeIndex_apply (F : Finset (Ideal ActualEisensteinCubic.O)) (B : Ideal ActualEisensteinCubic.O) (i : primePool F) :
    cubeIndex F B i = (UniqueFactorizationMonoid.normalizedFactors B).count i.val := by
  simp [cubeIndex]

def cubeIdeal (F : Finset (Ideal ActualEisensteinCubic.O)) (v : primePool F →₀ ℕ) : Ideal ActualEisensteinCubic.O :=
  ∏i:primePool F,i.val^v i

theorem cubeIdeal_cubeIndex (F : Finset (Ideal ActualEisensteinCubic.O)) (B : Ideal ActualEisensteinCubic.O) (hB : B≠0)
    (hcover : ∀P∈UniqueFactorizationMonoid.normalizedFactors B,P∈primePool F) :
    cubeIdeal F (cubeIndex F B) = B := by
  calc
    _ = _ := by
      exact Finset.prod_coe_sort (s := primePool F)
        (f := fun P=>P^(UniqueFactorizationMonoid.normalizedFactors B).count P)
    _ = _ :=
      (Finset.prod_multiset_count_of_subset _ _ (by grind)).symm
    _ = B := Ideal.prod_normalizedFactors_eq_self hB

theorem cubeIndex_inj (F : Finset (Ideal ActualEisensteinCubic.O)) (B C : Ideal ActualEisensteinCubic.O) (hB : B≠0) (hC : C≠0)
    (hb : ∀P∈UniqueFactorizationMonoid.normalizedFactors B,P∈primePool F)
    (hc : ∀P∈UniqueFactorizationMonoid.normalizedFactors C,P∈primePool F)
    (heq : cubeIndex F B = cubeIndex F C) : B=C := by
  grind [cubeIdeal_cubeIndex]

theorem sum_outside_cubeIndex (S : Finset (Ideal ActualEisensteinCubic.O)) (D) (a : Ideal ActualEisensteinCubic.O → ℂ) :
    ∑B∈outsideIdealsUpTo S D,a B =
      ∑v∈(outsideIdealsUpTo S D).image (cubeIndex (InitialMeanSquare.outsideSquarefreeIdeals S D)),
        a (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro B hB
    rw [cubeIdeal_cubeIndex _ B (outsideIdealsUpTo_ne_bot S D B hB)
        (InitialMeanSquare.outside_factors_mem_pool S D hB)]
  · intro B hB C hC he
    exact cubeIndex_inj _ B C (outsideIdealsUpTo_ne_bot S D B hB)
      (outsideIdealsUpTo_ne_bot S D C hC)
      (InitialMeanSquare.outside_factors_mem_pool S D hB)
      (InitialMeanSquare.outside_factors_mem_pool S D hC) he

theorem cubeIdeal_ne_zero (F) (v) :
    cubeIdeal F v ≠ 0 := by
  unfold cubeIdeal
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (NeZero.ne i.val))
