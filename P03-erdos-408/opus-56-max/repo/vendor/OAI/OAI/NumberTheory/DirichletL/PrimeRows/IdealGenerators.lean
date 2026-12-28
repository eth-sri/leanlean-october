module

public import OAI.NumberTheory.DirichletL.GaussSum.SexticRadialPoisson

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers

open scoped SchwartzMap Classical

namespace ConcretePrimeRowBridge

variable (J : Ideal O) (hJ : J ≠ ⊥)
include hJ

theorem idealGenerator_ne_zero :
    idealGenerator J ≠ 0 := by
  intro h
  apply hJ
  rw [← span_idealGenerator J, h]
  simp

theorem tsum_ideal_eq_tsum_generator
    (f : O → ℂ) :
    (∑' u : O, if u ∈ J then f u else 0) =
      ∑' z : O, f (idealGenerator J * z) := by
  let d := idealGenerator J
  let F : O → ℂ := fun u => if u ∈ J then f u else 0
  have ht := (mul_right_injective₀ (idealGenerator_ne_zero J hJ)).tsum_eq (show Function.support F ⊆ Set.range (fun z : O => d * z) by
      intro u hu
      have huJ : u ∈ J := by
        by_contra hn
        exact hu (by grind)
      rw [← span_idealGenerator J, Ideal.mem_span_singleton] at huJ
      obtain ⟨z, hz⟩ := huJ
      grind)
  calc
    _ = _ := ht.symm
    _ = _ := by
      apply tsum_congr
      intro z
      have hz : d * z ∈ J := by
        rw [← span_idealGenerator J, Ideal.mem_span_singleton]
        exact ⟨z, rfl⟩
      grind

end ConcretePrimeRowBridge

namespace ActualEisensteinCubic

section
variable {ι : Type*}

section
variable (P : ι → Ideal O)

noncomputable def primeSubsetGenerator (E : Finset ι) : O :=
  ConcretePrimeRowBridge.idealGenerator (∏ i ∈ E, P i)

theorem primeSubsetGenerator_ne_zero [∀ i, (P i).IsMaximal] (E) :
    primeSubsetGenerator P E ≠ 0 := by
  apply ConcretePrimeRowBridge.idealGenerator_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (P i))

end

section
variable [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P) (S : Finset ι)
include hinj

theorem tsum_rowCoprimeMask_dilations (f) (hf : Summable f) :
    ∑' u : O, rowCoprimeMask P S u * f u =
      ∑ E ∈ S.powerset,
        UniqueFactorizationMonoid.moebius (∏ i ∈ E, P i) *
          ∑' z : O, f (primeSubsetGenerator P E * z) := by
  rw [show ∑' u : O, rowCoprimeMask P S u * f u = ∑ E ∈ S.powerset, (-1 : ℂ) ^ E.card * ∑' u : O, if ∀ i ∈ E, u ∈ P i then f u else 0 by
      have hterm (u : O) : rowCoprimeMask P S u * f u =
          ∑ E ∈ S.powerset, (-1 : ℂ) ^ E.card *
            if ∀ i ∈ E, u ∈ P i then f u else 0 := by
        rw [rowCoprimeMask_subsets, Finset.sum_mul]
        grind
      have hsum (E : Finset ι) :
          Summable (fun u : O => (-1 : ℂ) ^ E.card *
            if ∀ i ∈ E, u ∈ P i then f u else 0) := by
        have hi := hf.indicator {u : O | ∀ i ∈ E, u ∈ P i}
        simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using hi.mul_left ((-1) ^ E.card)
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum (fun E _ => hsum E)]
      apply Finset.sum_congr rfl
      intro E hE
      exact tsum_mul_left]
  have hprime (i : ι) : Prime (P i) :=
    Ideal.prime_of_isPrime (NeZero.ne (P i)) inferInstance
  apply Finset.sum_congr rfl
  intro E hE
  rw [prime_product_moebius P hprime hinj E]
  congr 1
  calc
    _ = _ := by
      apply tsum_congr
      intro u
      rw [mem_prime_product_iff P hinj E u]
      simp
    _ = _ := ConcretePrimeRowBridge.tsum_ideal_eq_tsum_generator _ (by
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (P i))) f

theorem tsum_masked_radial_dilations
    (r : O → ℂ) (hr : ∀ a b, r (a * b) = r a * r b)
    (W : ℝ → ℂ) (scale)
    (hsum : Summable (fun u : O => r u * W (‖eisEmbedding u‖ ^ 2 / scale))) :
    ∑' u : O, rowCoprimeMask P S u * r u * W (‖eisEmbedding u‖ ^ 2 / scale) =
      ∑ E ∈ S.powerset,
        (UniqueFactorizationMonoid.moebius (∏ i ∈ E, P i) : ℂ) *
          r (primeSubsetGenerator P E) *
          ∑' z : O, r z *
            W (‖eisEmbedding z‖ ^ 2 / (scale / ‖eisEmbedding (primeSubsetGenerator P E)‖ ^ 2)) := by
  calc
    _ = ∑' u : O, rowCoprimeMask P S u *
        (r u * W (‖eisEmbedding u‖ ^ 2 / scale)) := by
      grind
    _ = _ := by
      rw [tsum_rowCoprimeMask_dilations P hinj S _ hsum]
      apply Finset.sum_congr rfl
      intro E hE
      rw [mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro z
      rw [hr, map_mul, norm_mul, mul_pow, div_div_eq_mul_div]
      ring_nf

end

end

open EisensteinSchwartzPoisson

variable {α : Type*}

theorem primeSubset_reducedScale_pos
    (P : α → Ideal O) [∀ i, (P i).IsMaximal] (E)
    {scale } (hscale : 0 < scale) :
    0 < scale / ‖eisEmbedding (primeSubsetGenerator P E)‖ ^ 2 := div_pos hscale (sq_pos_of_pos (norm_pos_iff.mpr
    (eisEmbedding_ne_zero (primeSubsetGenerator_ne_zero P E))))

variable {ι : Type*} [DecidableEq α] [Fintype ι] (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P) (S : Finset α) (Q : ι → Ideal O) [∀ i, (Q i).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime Q)) (hgood : ∀ i, lambda ∉ Q i)
include hinj hcop

theorem canonical_masked_radial_dilations (j)
    (W : 𝓢(ℝ, ℂ)) (scale) (hscale : 0 < scale) :
    ∑' u : O, rowCoprimeMask P S u * finiteSexticRow Q hgood j u *
      W (‖eisEmbedding u‖ ^ 2 / scale) =
      ∑ E ∈ S.powerset,
        (UniqueFactorizationMonoid.moebius (∏ i ∈ E, P i) : ℂ) *
          finiteSexticRow Q hgood j (primeSubsetGenerator P E) *
          ∑' z : O, finiteSexticRow Q hgood j z *
            W (‖eisEmbedding z‖ ^ 2 /
              (scale / ‖eisEmbedding (primeSubsetGenerator P E)‖ ^ 2)) := tsum_masked_radial_dilations P hinj S _
    (finiteSexticRow_mul Q hgood j) W scale
    (by
        let c := finitePrimeModulus Q
        let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span (finitePrimeModulus_ne_zero Q)
        let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
        simpa  using actual_eisenstein_periodic_summable (scaledRadialTest W scale hscale)
              (Ideal.Quotient.mk (Ideal.span {c}))
              (principalSexticRow Q hcop hgood j c (span_finitePrimeModulus Q)))

variable (hchar : ∀ i, ringChar (O ⧸ Q i) ≠ 2) (j : ι → ℕ) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6) (W : 𝓢(ℝ, ℂ)) (scale : ℝ) (hscale : 0 < scale)
include hchar hj0 hj6 hscale

theorem canonical_masked_radial_poisson :
    let c := finitePrimeModulus Q
    ∑' u : O, rowCoprimeMask P S u * finiteSexticRow Q hgood j u *
      W (‖eisEmbedding u‖ ^ 2 / scale) =
      ∑ E ∈ S.powerset,
        let d := primeSubsetGenerator P E
        let reducedScale := scale / ‖eisEmbedding d‖ ^ 2
        UniqueFactorizationMonoid.moebius (∏ i ∈ E, P i) *
          finiteSexticRow Q hgood j d *
          (reducedScale * canonicalNormalizedGauss Q hcop hgood j /
            ‖eisEmbedding c‖) *
          ∑' h : O, star (finiteSexticRow Q hgood j h) *
            paperRadialFourier W
              (reducedScale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  dsimp only
  rw [canonical_masked_radial_dilations P hinj S Q hcop hgood j W scale hscale]
  apply Finset.sum_congr rfl
  intro E hE
  rw [canonical_radial_poisson_normalized Q hcop hgood hchar j hj0 hj6 W
    (scale / ‖eisEmbedding (primeSubsetGenerator P E)‖ ^ 2)
    (primeSubset_reducedScale_pos P E hscale)]
  ring

theorem canonical_masked_radial_poisson_collected :
    let c := finitePrimeModulus Q
    ∑' u : O, rowCoprimeMask P S u * finiteSexticRow Q hgood j u *
      W (‖eisEmbedding u‖ ^ 2 / scale) =
      scale * canonicalNormalizedGauss Q hcop hgood j / ‖eisEmbedding c‖ *
        ∑ E ∈ S.powerset,
          let d := primeSubsetGenerator P E
          UniqueFactorizationMonoid.moebius (∏ i ∈ E, P i) *
            finiteSexticRow Q hgood j d / (‖eisEmbedding d‖ ^ 2 : ℝ) *
            ∑' h : O, star (finiteSexticRow Q hgood j h) *
              paperRadialFourier W
                (scale * ‖eisEmbedding h‖ ^ 2 /
                  (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding c‖ ^ 2)) := by
  dsimp only
  rw [canonical_masked_radial_poisson P hinj S Q hcop hgood hchar j hj0 hj6 W scale hscale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  dsimp only
  have harg (h : O) :
      scale / ‖eisEmbedding (primeSubsetGenerator P E)‖ ^ 2 * ‖eisEmbedding h‖ ^ 2 /
          ‖eisEmbedding (finitePrimeModulus Q)‖ ^ 2 =
      scale * ‖eisEmbedding h‖ ^ 2 /
        (‖eisEmbedding (primeSubsetGenerator P E)‖ ^ 2 *
          ‖eisEmbedding (finitePrimeModulus Q)‖ ^ 2) := by
    ring
  simp_rw [harg]
  push_cast
  ring

end ActualEisensteinCubic

namespace GeneralPrimitiveTrace

theorem complex_exp_trace_integer {t }
    (ht : Complex.exp (2 * Real.pi * Complex.I * t) = 1) :
    ∃ n : ℤ, t = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp ht
  refine ⟨n, ?_⟩
  have hnonzero : 2 * Real.pi * Complex.I ≠ 0 := by
    simp
  grind

theorem eisTraceModChar_breveE_primitive (c : ActualEisensteinCubic.O) (hc : c ≠ 0) :
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc).IsPrimitive := by
  intro a ha hshift
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  let z : ℂ := eisEmbedding x / eisEmbedding c
  have hci : eisEmbedding c ≠ 0 := eisEmbedding_ne_zero hc
  have hbase : ∀ y : ActualEisensteinCubic.O,
      ShortDraftTrace.breveE (eisEmbedding (x * y) / (eisEmbedding c * eisLam)) = 1 := by
    intro y
    simpa only [AddChar.mulShift_apply, ← map_mul, eisTraceModChar,
      IdealGaussCRT.traceModChar_mk, AddChar.one_apply] using congrArg (fun f : AddChar (ActualEisensteinCubic.O ⧸ Ideal.span {c}) ℂ =>
            f (Ideal.Quotient.mk (Ideal.span {c}) y)) hshift
  obtain ⟨q, hq⟩ := toCoordinateSubring_surjective ⟨z, OAI.PrimitiveTrace.in_coordinate_lattice_of_two_phases z (by
          convert hbase 1 using 1
          simp only [mul_one]
          dsimp [z]
          ring_nf) (by
          convert hbase pb.gen using 1
          rw [map_mul, show eisEmbedding pb.gen = omega3 from embedding_gen omega3 omega3_sq]
          dsimp [z]
          ring_nf)⟩
  apply ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr ⟨q, (show c * q = x by
      apply eisEmbedding_injective
      rw [map_mul, show eisEmbedding q = z from congrArg Subtype.val hq]
      dsimp [z]
      field_simp).symm⟩

end GeneralPrimitiveTrace

namespace IdealGaussCRT

variable {ι T : Type*} [Fintype ι] (R : ι → Type*) [CommRing T]

theorem coordinateAddChar_isPrimitive [∀ i, CommRing (R i)]
    (e : T ≃+* ∀ i, R i) (ψ) (hψ : ψ.IsPrimitive) (i) :
    (coordinateAddChar R e ψ i).IsPrimitive := by
  classical
  intro a ha hshift
  let b : T := e.symm (Pi.single i a)
  apply hψ (show b ≠ 0 by
      intro hz
      have hh := congrArg (fun z : T => e z i) hz
      exact ha (by simpa [b] using hh))
  ext x
  change ψ (b * x) = 1
  have hx := congrArg (fun φ => φ (e x i)) hshift
  change ψ _ = 1 at hx
  have hprod : b * x = e.symm (Pi.single i (a * e x i)) := by
    apply e.injective
    rw [map_mul]
    simp only [b, e.apply_symm_apply]
    funext j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm hij)]
  rwa [hprod]

theorem norm_gauss_finite_crt_sq [∀ i, Field (R i)]
    [Fintype T] [∀ i, Fintype (R i)]
    (e : T ≃+* ∀ i, R i)
    (χ : ∀ i, MulChar (R i) ℂ) (ψ)
    (hχ : ∀ i, χ i ≠ 1)
    (hψ : ∀ i, (coordinateAddChar R e ψ i).IsPrimitive) :
    ‖∑ x : T, (∏ i, χ i (e x i)) * ψ x‖ ^ 2 = Fintype.card T := by
  classical
  have hbase := gauss_transform_finite_crt R e χ ψ hχ 1
  simp only [one_mul, map_one, Pi.one_apply, one_ne_zero, ↓reduceIte,
    inv_one, one_mul] at hbase
  rw [hbase, norm_prod, ← Finset.prod_pow]
  have hlocal (i : ι) : ‖gaussSum (χ i) (coordinateAddChar R e ψ i)‖ ^ 2 =
      Fintype.card (R i) := by
    rw [ShortDraftGauss.norm_gaussSum_eq_sqrt_card (χ i)
      (coordinateAddChar R e ψ i) (hχ i) (hψ i), Real.sq_sqrt (by positivity)]
  simp_rw [hlocal]
  rw [Fintype.card_congr e.toEquiv, Fintype.card_pi, Nat.cast_prod]

end IdealGaussCRT

namespace ActualEisensteinCubic

open EisensteinSchwartzPoisson

section
variable {ι : Type*}

theorem norm_canonicalNormalizedGauss [Fintype ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hgood : ∀ i, lambda ∉ P i)
    (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6) :
    ‖canonicalNormalizedGauss P hcop hgood j‖ = 1 := by
  rw [canonicalNormalizedGauss, norm_div,
    show ‖canonicalGaussSum P hcop hgood j‖ = ‖eisEmbedding (finitePrimeModulus P)‖ by
        classical
        let c := finitePrimeModulus P
        have hc0 : c ≠ 0 := finitePrimeModulus_ne_zero P
        let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc0
        let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
        let (i : ι) : Fintype (O ⧸ P i) := Fintype.ofFinite _
        let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field (P i)
        let e : O ⧸ Ideal.span {c} ≃+* ∀ i, O ⧸ P i :=
          (Ideal.quotEquivOfEq (span_finitePrimeModulus P)).trans
            (IdealGaussCRT.quotientProdEquivPi P hcop)
        let χ : ∀ i, MulChar (O ⧸ P i) ℂ := fun i => canonicalSextic (P i) (hgood i) ^ j i
        let ψ := eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc0
        have hψ : ψ.IsPrimitive := GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc0
        have hnormsq := IdealGaussCRT.norm_gauss_finite_crt_sq _
          e χ ψ (fun i =>
                canonicalSextic_pow_ne_one (P i) (hgood i) (hchar i) (hj0 i) (hj6 i)) (fun i => IdealGaussCRT.coordinateAddChar_isPrimitive
            (fun i => O ⧸ P i) e ψ hψ i)
        rw [show (Fintype.card (O ⧸ Ideal.span {c}) : ℝ) = ‖eisEmbedding c‖ ^ 2 by
            symm
            simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using
              eisEmbedding_norm_sq_eq_absNorm_span c] at hnormsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormsq,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero (finitePrimeModulus_ne_zero P)))]

section
variable (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hgood : ∀ i, lambda ∉ P i) (S : Finset ι)

theorem finiteSquarefreeRow_norm_le_one (u) :
    ‖finiteSquarefreeRow P hgood S u‖ ≤ 1 := by
  have hsq : ‖finiteSquarefreeRow P hgood S u‖ ^ 2 ≤ 1 := by
    calc
      _ = _ := by rw [norm_mul, norm_star, pow_two]
      _ = _ := congrArg norm (finiteSquarefreeRow_self_pair P hgood S u)
      _ ≤ 1 := by
          unfold rowCoprimeMask
          split_ifs <;> simp
  nlinarith

theorem finiteSquarefreeRow_pair_radial_summable (T)
    (W : 𝓢(ℝ, ℂ)) (scale) (hscale : 0 < scale) :
    Summable (fun u : O =>
      star (finiteSquarefreeRow P hgood S u) * finiteSquarefreeRow P hgood T u *
        W (‖eisEmbedding u‖ ^ 2 / scale)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun u => norm_nonneg _) _ (by
      simpa  using
        actual_eisenstein_summable_norm (scaledRadialTest W scale hscale))
  intro u
  simp only [norm_mul, norm_star]
  calc
    _ ≤
      1 * 1 * ‖W _‖ := by
        gcongr
        · exact finiteSquarefreeRow_norm_le_one P hgood S u
        · exact finiteSquarefreeRow_norm_le_one P hgood T u
    _ = _ := by ring

end

end

theorem norm_sq_finite_row_sum {β }
    (C) (a r : β → ℂ) :
    (↑(‖∑ n ∈ C, a n * r n‖ ^ 2) : ℂ) =
      ∑ n ∈ C, ∑ m ∈ C, star (a n) * a m * (star (r n) * r m) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, map_mul, starRingEnd_apply]
  rw [Finset.sum_mul_sum]
  grind

theorem finiteSquarefreeRow_smoothed_mean_square_summable
    {ι β } (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i)
    (C) (support : β → Finset ι) (a : β → ℂ)
    (W : 𝓢(ℝ, ℂ)) (scale) (hscale : 0 < scale) :
    Summable (fun u : O => W (‖eisEmbedding u‖ ^ 2 / scale) *
      (↑(‖∑ n ∈ C, a n * finiteSquarefreeRow P hgood (support n) u‖ ^ 2) : ℂ)) := by
  apply (summable_sum (s := C) (fun n hn =>
        summable_sum (s := C) (fun m hm =>
          (finiteSquarefreeRow_pair_radial_summable P hgood (support n) (support m)
            W scale hscale).mul_left (star (a n) * a m)))).congr
  intro u
  rw [norm_sq_finite_row_sum]
  simp only [Finset.mul_sum]
  grind
