module

public import OAI.NumberTheory.DirichletL.GaussSum.SexticRadialPoisson

@[expose] public noncomputable section

namespace OAI
open AddChar
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace ConcretePrimeRowBridge

variable (J : Ideal O) (hJ : J ≠ ⊥)
include hJ

theorem idealGenerator_ne_zero :
    idealGenerator J ≠ 0 := by
  intro h
  apply hJ
  rw [← span_idealGenerator J, h]
  simp

theorem tsum_ideal_eq_tsum_generator (f : O → ℂ) :
    (∑' u : O, if u ∈ J then f u else 0) =
      ∑' z : O, f (idealGenerator J * z) := by
  let d := idealGenerator J
  have hd := idealGenerator_ne_zero J hJ
  let F := fun u => if u ∈ J then f u else 0
  have hrange : Function.support F ⊆ Set.range (fun z : O => d * z) := by
    intro u hu
    have huJ : u ∈ J := by
      by_contra hn
      exact hu <| by simp [F, hn]
    rw [← span_idealGenerator J, Ideal.mem_span_singleton] at huJ
    obtain ⟨z, hz⟩ := huJ
    exact ⟨z, hz.symm⟩
  calc
    _ = ∑' z : O, F (d * z) := mul_right_injective₀ hd |>.tsum_eq hrange |>.symm
    _ = ∑' z : O, f (d * z) := by
      apply tsum_congr
      intro z
      have hz : d * z ∈ J := by
        rw [← span_idealGenerator J, Ideal.mem_span_singleton]
        exact ⟨z, rfl⟩
      simp only [F, ite_eq_left hz]

end ConcretePrimeRowBridge

namespace ActualEisensteinCubic

section
variable {ι : Type*}

theorem tsum_rowCoprimeMask_subsets [DecidableEq ι] (P : ι → Ideal O) (S : Finset ι)
    (f : O → ℂ) (hf : Summable f) :
    (∑' u : O, rowCoprimeMask P S u * f u) =
      ∑ E ∈ S.powerset, (-1 : ℂ) ^ E.card *
        ∑' u : O, if ∀ i ∈ E, u ∈ P i then f u else 0 := by
  have hterm (u : O) : rowCoprimeMask P S u * f u =
      ∑ E ∈ S.powerset, (-1 : ℂ) ^ E.card *
        (if ∀ i ∈ E, u ∈ P i then f u else 0) := by
    rw [rowCoprimeMask_subsets, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro E hE
    by_cases h : ∀ i ∈ E, u ∈ P i <;> simp [h]
  have hsum (E : Finset ι) :
      Summable fun u : O => (-1 : ℂ) ^ E.card *
        (if ∀ i ∈ E, u ∈ P i then f u else 0) := by
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using hf.indicator {u : O | ∀ i ∈ E, u ∈ P i} |>.mul_left <| (-1 : ℂ) ^ E.card
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun E _ => hsum E]
  apply Finset.sum_congr rfl
  intro E hE
  exact tsum_mul_left

section
variable (P : ι → Ideal O)

noncomputable def primeSubsetGenerator (E : Finset ι) : O :=
  ConcretePrimeRowBridge.idealGenerator <| ∏ i ∈ E, P i

theorem primeSubsetGenerator_ne_zero [∀ i, P i |>.IsMaximal] (E : Finset ι) :
    primeSubsetGenerator P E ≠ 0 := by
  apply ConcretePrimeRowBridge.idealGenerator_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| P i

end

theorem tsum_rowCoprimeMask_dilations [DecidableEq ι] (P : ι → Ideal O)
    [∀ i, P i |>.IsMaximal] (hinj : Function.Injective P)
    (S : Finset ι) (f : O → ℂ) (hf : Summable f) :
    (∑' u : O, rowCoprimeMask P S u * f u) =
      ∑ E ∈ S.powerset,
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) *
          ∑' z : O, f (primeSubsetGenerator P E * z) := by
  rw [tsum_rowCoprimeMask_subsets P S f hf]
  have hprime (i : ι) :=
    Ideal.prime_of_isPrime (NeZero.ne <| P i) inferInstance
  apply Finset.sum_congr rfl
  intro E hE
  rw [prime_product_moebius P hprime hinj E]
  congr 1
  exact Eq.trans (by
      apply tsum_congr
      intro u
      rw [mem_prime_product_iff P hinj E u]
      ring)
    <| ConcretePrimeRowBridge.tsum_ideal_eq_tsum_generator _ (by
      change (∏ i ∈ E, P i) ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| P i) f

end

theorem tsum_masked_radial_dilations
    {ι : Type*} [DecidableEq ι] (P : ι → Ideal O)
    [∀ i, P i |>.IsMaximal] (hinj : Function.Injective P) (S : Finset ι)
    (r : O → ℂ) (hr : ∀ a b, r (a * b) = r a * r b)
    (W : ℝ → ℂ) (scale : ℝ)
    (hsum : Summable fun u : O => r u * W (‖eisEmbedding u‖ ^ 2 / scale)) :
    (∑' u : O, rowCoprimeMask P S u * r u * W (‖eisEmbedding u‖ ^ 2 / scale)) =
      ∑ E ∈ S.powerset,
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) *
          r (primeSubsetGenerator P E) *
          ∑' z : O, r z *
            W (‖eisEmbedding z‖ ^ 2 / (scale / ‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2)) := by
  calc
    _ = ∑' u : O, rowCoprimeMask P S u *
        (r u * W (‖eisEmbedding u‖ ^ 2 / scale)) := by
      apply tsum_congr
      intro u
      ring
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

open EisensteinSchwartzPoisson

theorem primeSubset_reducedScale_pos {α : Type*}
    (P : α → Ideal O) [∀ i, P i |>.IsMaximal] (E : Finset α)
    {scale : ℝ} (hscale : 0 < scale) :
    0 < scale / ‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2 := div_pos hscale <| sq_pos_of_pos <| norm_pos_iff.mpr
    <| eisEmbedding_ne_zero <| primeSubsetGenerator_ne_zero P E

variable {α ι : Type*} [DecidableEq α] [Fintype ι] (P : α → Ideal O) [∀ i, P i |>.IsMaximal]
  (hinj : Function.Injective P) (S : Finset α) (Q : ι → Ideal O) [∀ i, Q i |>.IsMaximal]
  (hcop : Pairwise <| Function.onFun IsCoprime Q) (hgood : ∀ i, lambda ∉ Q i)
include hinj hcop

theorem canonical_masked_radial_dilations (j : ι → ℕ)
    (W : 𝒮ℂ) (scale : ℝ) (hscale : 0 < scale) :
    (∑' u : O, rowCoprimeMask P S u * finiteSexticRow Q hgood j u *
      W (‖eisEmbedding u‖ ^ 2 / scale)) =
      ∑ E ∈ S.powerset,
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) *
          finiteSexticRow Q hgood j (primeSubsetGenerator P E) *
          ∑' z : O, finiteSexticRow Q hgood j z *
            W (‖eisEmbedding z‖ ^ 2 /
              (scale / ‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2)) := tsum_masked_radial_dilations P hinj S (finiteSexticRow Q hgood j)
    (finiteSexticRow_mul Q hgood j) W scale
    <| finiteSexticRow_radial_summable Q hcop hgood j W scale hscale

variable (hchar : ∀ i, ringChar (O ⧸ Q i) ≠ 2) (j : ι → ℕ) (hj0 : ∀ i, j i ≠ 0)
  (hj6 : ∀ i, j i < 6) (W : 𝒮ℂ) (scale : ℝ) (hscale : 0 < scale)
include hchar hj0 hj6 hscale

theorem canonical_masked_radial_poisson :
    let c := finitePrimeModulus Q
    (∑' u : O, rowCoprimeMask P S u * finiteSexticRow Q hgood j u *
      W (‖eisEmbedding u‖ ^ 2 / scale)) =
      ∑ E ∈ S.powerset,
        let d := primeSubsetGenerator P E
        let reducedScale := scale / ‖eisEmbedding d‖ ^ 2
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) *
          finiteSexticRow Q hgood j d *
          ((reducedScale : ℂ) * canonicalNormalizedGauss Q hcop hgood j /
            (‖eisEmbedding c‖ : ℂ)) *
          ∑' h : O, star (finiteSexticRow Q hgood j h) *
            paperRadialFourier W
              (reducedScale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2) := by
  dsimp only
  rw [canonical_masked_radial_dilations P hinj S Q hcop hgood j W scale hscale]
  apply Finset.sum_congr rfl
  intro E hE
  rw [canonical_radial_poisson_normalized Q hcop hgood hchar j hj0 hj6 W
    (scale / ‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2)
    <| primeSubset_reducedScale_pos P E hscale]
  ring

theorem canonical_masked_radial_poisson_collected :
    let c := finitePrimeModulus Q
    (∑' u : O, rowCoprimeMask P S u * finiteSexticRow Q hgood j u *
      W (‖eisEmbedding u‖ ^ 2 / scale)) =
      (scale : ℂ) * canonicalNormalizedGauss Q hcop hgood j / (‖eisEmbedding c‖ : ℂ) *
        ∑ E ∈ S.powerset,
          let d := primeSubsetGenerator P E
          (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, P i : ℂ) *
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
      scale / ‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2 * ‖eisEmbedding h‖ ^ 2 /
          ‖eisEmbedding <| finitePrimeModulus Q‖ ^ 2 =
      scale * ‖eisEmbedding h‖ ^ 2 /
        (‖eisEmbedding <| primeSubsetGenerator P E‖ ^ 2 *
          ‖eisEmbedding <| finitePrimeModulus Q‖ ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [harg]
  push_cast
  ring

end ActualEisensteinCubic

namespace GeneralPrimitiveTrace
open scoped ComplexConjugate

theorem complex_exp_trace_integer {t : ℂ}
    (ht : Complex.exp (2 * Real.pi * Complex.I * t) = 1) :
    ∃ n : ℤ, t = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp ht
  refine ⟨n, ?_⟩
  have hnonzero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by simp) Complex.I_ne_zero
  grind

theorem phase_integer {z : ℂ}
    (hz : ShortDraftTrace.breveE (z / eisLam) = 1) :
    ∃ n : ℤ, z / eisLam + conj (z / eisLam) = n :=
  complex_exp_trace_integer hz

theorem omega_conj : conj omega3 = omega3 ^ 2 := by
  rw [show omega3 ^ 2 = -omega3 - 1 by
    linear_combination omega3_sq]
  unfold omega3
  simp only [map_div₀, map_add, map_neg, map_one, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem reconstruction (z : ℂ) :
    z = z / eisLam + conj (z / eisLam) +
      (omega3 * z / eisLam + conj (omega3 * z / eisLam)) +
      (z / eisLam + conj (z / eisLam)) * omega3 := by
  have hquad := omega3_sq
  have hl := eisLam_ne_zero
  simp only [map_div₀, map_mul, omega_conj, show conj eisLam = -eisLam by
    simp only [eisLam, map_add, map_one, map_mul, map_ofNat, omega_conj]
    linear_combination 2 * hquad, div_neg]
  dsimp [eisLam] at *
  field_simp
  linear_combination conj z * hquad

theorem in_coordinate_lattice_of_two_phases (z : ℂ)
    (hz : ShortDraftTrace.breveE (z / eisLam) = 1)
    (hwz : ShortDraftTrace.breveE (omega3 * z / eisLam) = 1) :
    z ∈ coordinateSubring := by
  obtain ⟨b, hb⟩ := phase_integer hz
  obtain ⟨c, hc⟩ := phase_integer hwz
  refine ⟨b + c, b, ?_⟩
  exact Eq.trans (reconstruction z) <| by
      rw [hb, hc]
      push_cast
      ring

theorem eisTraceModChar_breveE_primitive (c : ActualEisensteinCubic.O) (hc : c ≠ 0) :
    eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates c hc |>.IsPrimitive := by
  intro a ha hshift
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  let z : ℂ := eisEmbedding x / eisEmbedding c
  have hci : eisEmbedding c ≠ 0 := eisEmbedding_ne_zero hc
  have hbase : ∀ y : ActualEisensteinCubic.O,
      ShortDraftTrace.breveE (eisEmbedding (x * y) / (eisEmbedding c * eisLam)) = 1 := by
    intro y
    have hp := congrArg (fun f : AddChar (ActualEisensteinCubic.O ⧸ ⟮c⟯) ℂ =>
      f <| Ideal.Quotient.mk ⟮c⟯ y) hshift
    simpa only [AddChar.mulShift_apply, ← map_mul, eisTraceModChar,
      IdealGaussCRT.traceModChar_mk, AddChar.one_apply] using hp
  have h1 : ShortDraftTrace.breveE (z / eisLam) = 1 := by
    convert hbase 1 using 1
    simp only [mul_one]
    dsimp [z]
    ring_nf
  have hw : ShortDraftTrace.breveE (omega3 * z / eisLam) = 1 := by
    convert hbase pb.gen using 1
    rw [map_mul, show eisEmbedding pb.gen = omega3 from embedding_gen omega3 omega3_sq]
    dsimp [z]
    ring_nf
  have hz := in_coordinate_lattice_of_two_phases z h1 hw
  obtain ⟨q, hq⟩ := toCoordinateSubring_surjective ⟨z, hz⟩
  have hiq : eisEmbedding q = z := congrArg Subtype.val hq
  have hcq : c * q = x := by
    apply eisEmbedding_injective
    rw [map_mul, hiq]
    dsimp [z]
    field_simp
  apply ha
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr ⟨q, hcq.symm⟩

end GeneralPrimitiveTrace

namespace IdealGaussCRT

variable {ι T : Type*} [Fintype ι] (R : ι → Type*) [CommRing T]

theorem coordinateAddChar_isPrimitive [∀ i, CommRing <| R i]
    (e : T ≃+* ∀ i, R i) (ψ : AddChar T ℂ) (hψ : ψ.IsPrimitive) (i : ι) :
    coordinateAddChar R e ψ i |>.IsPrimitive := by
  classical
  intro a ha hshift
  let b := e.symm <| Pi.single i a
  have hb : b ≠ 0 := by
    intro hz
    have hh := congrArg (e · i) hz
    exact ha <| by simpa [b] using hh
  apply hψ hb
  ext x
  change ψ (b * x) = 1
  have hx := congrArg (· <| e x i) hshift
  change ψ (e.symm <| Pi.single i <| a * e x i) = 1 at hx
  have hprod : b * x = e.symm (Pi.single i <| a * e x i) := by
    apply e.injective
    rw [map_mul]
    simp only [b, e.apply_symm_apply]
    exact by
      funext j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Pi.single_eq_of_ne <| Ne.symm hij]
  rw [hprod]
  exact hx

theorem norm_gauss_finite_crt_sq [∀ i, Field <| R i]
    [Fintype T] [∀ i, Fintype <| R i]
    (e : T ≃+* ∀ i, R i)
    (χ : ∀ i, MulChar (R i) ℂ) (ψ : AddChar T ℂ)
    (hχ : ∀ i, χ i ≠ 1)
    (hψ : ∀ i, coordinateAddChar R e ψ i |>.IsPrimitive) :
    ‖∑ x : T, (∏ i, χ i (e x i)) * ψ x‖ ^ 2 = (Fintype.card T : ℝ) := by
  classical
  have hbase := gauss_transform_finite_crt R e χ ψ hχ (1 : T)
  simp only [one_mul, map_one, Pi.one_apply, one_ne_zero, ↓reduceIte,
    inv_one, one_mul] at hbase
  rw [hbase, norm_prod, ← Finset.prod_pow]
  have hlocal (i : ι) : ‖gaussSum (χ i) <| coordinateAddChar R e ψ i‖ ^ 2 =
      (Fintype.card <| R i : ℝ) := by
    rw [ShortDraftGauss.norm_gaussSum_eq_sqrt_card (χ i)
      (coordinateAddChar R e ψ i) (hχ i) <| hψ i, Real.sq_sqrt <| by positivity]
  simp_rw [hlocal]
  rw [Fintype.card_congr e.toEquiv, Fintype.card_pi, Nat.cast_prod]

end IdealGaussCRT

namespace ActualEisensteinCubic
open EisensteinSchwartzPoisson

section
variable {ι : Type*}

section
variable [Fintype ι] (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
  (hcop : Pairwise <| Function.onFun IsCoprime P) (hgood : ∀ i, lambda ∉ P i)
  (hchar : ∀ i, ringChar (O ⧸ P i) ≠ 2) (j : ι → ℕ) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
include hchar hj0 hj6

theorem norm_canonicalGaussSum :
    ‖canonicalGaussSum P hcop hgood j‖ = ‖eisEmbedding <| finitePrimeModulus P‖ := by
  classical
  let c := finitePrimeModulus P
  have hc0 := finitePrimeModulus_ne_zero P
  let := finite_quotient_span hc0
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  let (i : ι) : Fintype <| O ⧸ P i := Fintype.ofFinite _
  let (i : ι) := Ideal.Quotient.field <| P i
  let e :=
    Ideal.quotEquivOfEq (span_finitePrimeModulus P) |>.trans
      <| IdealGaussCRT.quotientProdEquivPi P hcop
  let χ := fun i => canonicalSextic (P i) (hgood i) ^ j i
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc0
  have hψ := GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc0
  have hnormsq := IdealGaussCRT.norm_gauss_finite_crt_sq (O ⧸ P ·)
    e χ ψ (fun i =>
      canonicalSextic_pow_ne_one (P i) (hgood i) (hchar i) (hj0 i) <| hj6 i) (fun i => IdealGaussCRT.coordinateAddChar_isPrimitive
      (O ⧸ P ·) e ψ hψ i)
  rw [show (Fintype.card <| O ⧸ ⟮c⟯ : ℝ) = ‖eisEmbedding c‖ ^ 2 by
    symm
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using
      eisEmbedding_norm_sq_eq_absNorm_span c] at hnormsq
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hnormsq

theorem norm_canonicalNormalizedGauss :
    ‖canonicalNormalizedGauss P hcop hgood j‖ = 1 := by
  rw [canonicalNormalizedGauss, norm_div,
    norm_canonicalGaussSum P hcop hgood hchar j hj0 hj6,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| norm_nonneg _, div_self <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| finitePrimeModulus_ne_zero P]

end

variable (P : ι → Ideal O) [∀ i, P i |>.IsMaximal] (hgood : ∀ i, lambda ∉ P i)

theorem finiteSquarefreeRow_norm_le_one (S : Finset ι) (u : O) :
    ‖finiteSquarefreeRow P hgood S u‖ ≤ 1 := by
  have hpair := finiteSquarefreeRow_self_pair P hgood S u
  have hsq : ‖finiteSquarefreeRow P hgood S u‖ ^ 2 ≤ 1 := by
    calc
      _ = ‖rowCoprimeMask P S u‖ := Eq.trans (by rw [norm_mul, norm_star, pow_two]) <| congrArg norm hpair
      _ ≤ 1 := by
        unfold rowCoprimeMask
        split_ifs <;> simp
  nlinarith [norm_nonneg (finiteSquarefreeRow P hgood S u)]

theorem finiteSquarefreeRow_pair_radial_summable (S T : Finset ι)
    (W : 𝒮ℂ) (scale : ℝ) (hscale : 0 < scale) :
    Summable fun u : O =>
      star (finiteSquarefreeRow P hgood S u) * finiteSquarefreeRow P hgood T u *
        W (‖eisEmbedding u‖ ^ 2 / scale) := by
  have hW : Summable fun u : O => ‖W <| ‖eisEmbedding u‖ ^ 2 / scale‖ := by
    simpa only [scaledRadialTest_apply] using
      actual_eisenstein_summable_norm <| scaledRadialTest W scale hscale
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun u => norm_nonneg _) _ hW
  intro u
  simp only [norm_mul, norm_star]
  calc
    _ ≤
      1 * 1 * ‖W <| ‖eisEmbedding u‖ ^ 2 / scale‖ := by
        gcongr
        · apply finiteSquarefreeRow_norm_le_one
        · apply finiteSquarefreeRow_norm_le_one
    _ = _ := by ring

end

private theorem norm_sq_finite_row_sum {β : Type*}
    (C : Finset β) (a r : β → ℂ) :
    (↑(‖∑ n ∈ C, a n * r n‖ ^ 2) : ℂ) =
      ∑ n ∈ C, ∑ m ∈ C, star (a n) * a m * (star (r n) * r m) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, map_mul, starRingEnd_apply]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem finiteSquarefreeRow_smoothed_mean_square_summable
    {ι β : Type*} (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
    (hgood : ∀ i, lambda ∉ P i)
    (C : Finset β) (support : β → Finset ι) (a : β → ℂ)
    (W : 𝒮ℂ) (scale : ℝ) (hscale : 0 < scale) :
    Summable fun u : O => W (‖eisEmbedding u‖ ^ 2 / scale) *
      (↑(‖∑ n ∈ C, a n * finiteSquarefreeRow P hgood (support n) u‖ ^ 2) : ℂ) := by
  have hs := summable_sum (s := C) fun n hn =>
    summable_sum (s := C) fun m hm =>
      finiteSquarefreeRow_pair_radial_summable P hgood (support n) (support m)
        W scale hscale |>.mul_left <| star (a n) * a m
  apply hs.congr
  intro u
  rw [norm_sq_finite_row_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  ring

end ActualEisensteinCubic
open MulChar Filter Asymptotics MeasureTheory Real
open scoped FourierTransform
open Complex ShortDraftLatticeCount NumberField RingOfIntegers UniqueFactorizationMonoid

namespace ActualEisensteinCubic

variable {α : Type*} [DecidableEq α]

def activeSupport (S T : Finset α) : Finset α :=
  (S \ T) ∪ (T \ S)

abbrev activePrimes
    (P : α → Ideal O) (S T : Finset α) (i : activeSupport S T) : Ideal O := P i.val

section
variable (S T : Finset α) (i : activeSupport S T)

def activeExponent : ℕ :=
  if i.val ∈ S \ T then 5 else 1

theorem activeExponent_ne_zero : activeExponent S T i ≠ 0 := by
  unfold activeExponent
  split_ifs <;> decide

theorem activeExponent_lt_six : activeExponent S T i < 6 := by
  unfold activeExponent
  split_ifs <;> decide

end

variable (P : α → Ideal O)

theorem activePrimes_injective (hinj : Function.Injective P) (S T : Finset α) :
    Function.Injective <| activePrimes P S T := by
  intro a b h
  apply Subtype.ext
  exact hinj h

variable [∀ i, P i |>.IsMaximal]

theorem activePrimes_pairwise_isCoprime
    (hinj : Function.Injective P) (S T : Finset α) :
    Pairwise <| Function.onFun IsCoprime <| activePrimes P S T := by
  intro a b hab
  exact Ideal.isCoprime_of_isMaximal fun h => hab <| activePrimes_injective P hinj S T h

variable (hgood : ∀ i, lambda ∉ P i) (S T : Finset α) (u : O)

theorem finiteSexticRow_activeSupport :
    finiteSexticRow (activePrimes P S T) (fun i => hgood i.val) (activeExponent S T) u =
      star (finiteSquarefreeRow P hgood (S \ T) u) *
        finiteSquarefreeRow P hgood (T \ S) u := by
  classical
  have hd : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.mem_sdiff.mp hi |>.2 (Finset.mem_sdiff.mp hj).1
  have hpow5 (i : α) :
      (canonicalSextic (P i) (hgood i) ^ 5) (Ideal.Quotient.mk (P i) u) =
        star (canonicalSextic (P i) (hgood i) <| Ideal.Quotient.mk (P i) u) := by
    rw [MulChar.pow_apply' _ (by decide : (5 : ℕ) ≠ 0)]
    rw [canonicalSextic_conj_as_row_label]
    ring
  unfold finiteSexticRow activePrimes activeExponent
  let f : α → ℂ := fun i =>
    (canonicalSextic (P i) (hgood i) ^ (if i ∈ S \ T then 5 else 1))
      <| Ideal.Quotient.mk (P i) u
  change (∏ i : activeSupport S T, f i.val) = _
  rw [Finset.prod_coe_sort (s := activeSupport S T) (f := f)]
  change (∏ i ∈ (S \ T) ∪ (T \ S),
    (canonicalSextic (P i) (hgood i) ^ (if i ∈ S \ T then 5 else 1))
      (Ideal.Quotient.mk (P i) u)) = _
  rw [Finset.prod_union hd]
  simp only [finiteSquarefreeRow, star_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_left hi, hpow5]
  · apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ S \ T := fun h => Finset.disjoint_left.mp hd h hi
    rw [ite_eq_right hnot, pow_one]

theorem finiteSquarefreeRow_pair_activeSupport :
    star (finiteSquarefreeRow P hgood S u) * finiteSquarefreeRow P hgood T u =
      rowCoprimeMask P (S ∩ T) u *
        finiteSexticRow (activePrimes P S T) (fun i => hgood i.val)
          (activeExponent S T) u := by
  rw [finiteSexticRow_activeSupport P hgood S T u]
  have hk := finiteSquarefreeRow_pair_kernel P hgood S T u
  simpa only [mul_assoc] using hk

end ActualEisensteinCubic

namespace IdealGaussCRT

theorem gauss_sum_finite_crt {ι T : Type*} [Fintype ι]
    (R : ι → Type*) [CommRing T] [∀ i, CommRing <| R i]
    [Fintype T] [∀ i, Fintype <| R i]
    (e : T ≃+* ∀ i, R i) (χ : ∀ i, MulChar (R i) ℂ) (ψ : AddChar T ℂ) :
    (∑ x : T, (∏ i, χ i (e x i)) * ψ x) =
      ∏ i, gaussSum (χ i) (coordinateAddChar R e ψ i) := by
  classical
  calc
    _ = ∑ x : T, ∏ i, χ i (e x i) * coordinateAddChar R e ψ i (e x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [addChar_finite_crt_factor R e ψ x, Finset.prod_mul_distrib]
    _ = ∑ x : ∀ i, R i, ∏ i, χ i (x i) * coordinateAddChar R e ψ i (x i) :=
      Equiv.sum_comp e.toEquiv fun x : ∀ i, R i =>
        ∏ i, χ i (x i) * coordinateAddChar R e ψ i (x i)
    _ = _ := by
      simpa only [gaussSum] using
        Fintype.prod_sum (fun i (x : R i) => χ i x * coordinateAddChar R e ψ i x) |>.symm

end IdealGaussCRT

namespace FiniteGaussPhase

abbrev O := ActualEisensteinCubic.O

open EisensteinSchwartzPoisson

section
variable {ι : Type*}

section
variable [Fintype ι] (p : ι → O) (i : ι)

def cofactor : O :=
  ∏ k ∈ Finset.univ.erase i, p k

theorem prime_mul_cofactor : p i * cofactor p i = ∏ k, p k :=
  Finset.mul_prod_erase Finset.univ p <| Finset.mem_univ i

end

theorem span_finset_prod (s : Finset ι) (p : ι → O) :
    ⟮∏ i ∈ s, p i⟯ = ∏ i ∈ s, ⟮p i⟯ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ← Ideal.span_singleton_mul_span_singleton, ih]

end

theorem cofactor_coprime {ι : Type*} [Fintype ι]
    (p : ι → O) (hcop : CoprimeSpans p)
    (i : ι) : IsCoprime ⟮p i⟯ ⟮cofactor p i⟯ := by
  rw [cofactor, span_finset_prod]
  exact IsCoprime.prod_right fun k hk => hcop <| Ne.symm (Finset.mem_erase.mp hk).1

section
variable {ι : Type*} [Fintype ι] (p : ι → O)

section
variable (hcop : CoprimeSpans p)

def productElementCRT :
    (O ⧸ ⟮∏ i, p i⟯) ≃+* ∀ i, O ⧸ ⟮p i⟯ :=
  Ideal.quotEquivOfEq (span_finset_prod Finset.univ p) |>.trans
    <| IdealGaussCRT.quotientProdEquivPi (spans p) hcop

@[simp] theorem productElementCRT_mk (a : O) (i : ι) :
    productElementCRT p hcop (Ideal.Quotient.mk ⟮∏ k, p k⟯ a) i =
      Ideal.Quotient.mk ⟮p i⟯ a := by
  simp only [productElementCRT, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    IdealGaussCRT.quotientProdEquivPi_mk]

theorem productElementCRT_axis
    (i : ι) (u v : O) (hbez : u * p i + v * cofactor p i = 1) (x : O) :
    (productElementCRT p hcop).symm (Pi.single i <| Ideal.Quotient.mk ⟮p i⟯ x) =
      Ideal.Quotient.mk ⟮∏ k, p k⟯ (x * v * cofactor p i) := by
  apply productElementCRT p hcop |>.injective
  rw [RingEquiv.apply_symm_apply]
  funext k
  rw [productElementCRT_mk]
  by_cases hk : k = i
  · subst k
    simp only [Pi.single_eq_same, map_mul]
    have hlocal := IdealGaussCRT.bezout_inverse_left hbez
    calc
      Ideal.Quotient.mk ⟮p i⟯ x =
          Ideal.Quotient.mk ⟮p i⟯ x *
            (Ideal.Quotient.mk ⟮p i⟯ (cofactor p i) *
              Ideal.Quotient.mk ⟮p i⟯ v) := by rw [hlocal, mul_one]
      _ = _ := by ring
  · have hd : p k ∣ cofactor p i := Finset.dvd_prod_of_mem p <| by simp [hk]
    have hz : Ideal.Quotient.mk ⟮p k⟯ (cofactor p i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr hd
    simp only [Pi.single_eq_of_ne hk, map_mul, hz, mul_zero]

end

variable (hp : ∀ i, p i ≠ 0)

section
variable (hcop : CoprimeSpans p)

theorem coordinate_trace_character
    (i : ι) (u v : O) (hbez : u * p i + v * cofactor p i = 1) :
    IdealGaussCRT.coordinateAddChar (fun i => O ⧸ ⟮p i⟯) (productElementCRT p hcop)
      (eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        (∏ k, p k) <| Finset.prod_ne_zero_iff.mpr fun k _ => hp k) i =
      (eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        (p i) <| hp i).mulShift (Ideal.Quotient.mk ⟮p i⟯ v) := by
  classical
  ext z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
      (∏ k, p k) (Finset.prod_ne_zero_iff.mpr fun k _ => hp k) (productElementCRT p hcop |>.symm
        <| Pi.single i <| Ideal.Quotient.mk ⟮p i⟯ x) =
    eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
      (p i) (hp i) (Ideal.Quotient.mk ⟮p i⟯ v *
        Ideal.Quotient.mk ⟮p i⟯ x)
  rw [productElementCRT_axis p hcop i u v hbez x, ← map_mul,
    eisTraceModChar_eq_paperE, eisTraceModChar_eq_paperE]
  congr 1
  have hb : eisEmbedding (cofactor p i) ≠ 0 :=
    eisEmbedding_ne_zero <| Finset.prod_ne_zero_iff.mpr fun k _ => hp k
  rw [← prime_mul_cofactor p i]
  simp only [map_mul]
  field_simp

theorem gauss_sum_product_element
    [Fintype <| O ⧸ ⟮∏ i, p i⟯] [∀ i, Fintype <| O ⧸ ⟮p i⟯]
    (χ : ∀ i, MulChar (O ⧸ ⟮p i⟯) ℂ) :
    (∑ x : O ⧸ ⟮∏ i, p i⟯,
      (∏ i, χ i (productElementCRT p hcop x i)) *
        eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
          (∏ i, p i) (Finset.prod_ne_zero_iff.mpr fun i _ => hp i) x) =
      ∏ i, χ i (Ideal.Quotient.mk ⟮p i⟯ <| cofactor p i) *
        gaussSum (χ i) (eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates (p i) <| hp i) := by
  rw [IdealGaussCRT.gauss_sum_finite_crt]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨u, v, hbez⟩ := IdealGaussCRT.bezout_of_principal_coprime <| cofactor_coprime p hcop i
  rw [coordinate_trace_character p hp hcop i u v hbez]
  exact IdealGaussCRT.gauss_shift_bezout_left hbez (χ i) _

variable (χ : ∀ i, MulChar (O ⧸ ⟮p i⟯) ℂ)

def normalizedProductTraceGauss : ℂ := by
  let hpall : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  letI : Finite <| O ⧸ ⟮∏ i, p i⟯ := finite_quotient_span hpall
  letI : Fintype <| O ⧸ ⟮∏ i, p i⟯ := Fintype.ofFinite _
  exact (∑ x : O ⧸ ⟮∏ i, p i⟯,
    (∏ i, χ i (productElementCRT p hcop x i)) *
      eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        (∏ i, p i) hpall x) / (‖eisEmbedding <| ∏ i, p i‖ : ℂ)

theorem normalizedProductTraceGauss_crt :
    normalizedProductTraceGauss p hp hcop χ =
      ∏ i, χ i (Ideal.Quotient.mk ⟮p i⟯ <| cofactor p i) *
        ConcreteBreveE.normalizedTraceGauss (p i) (hp i) (χ i) := by
  let hpall : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  let : Finite <| O ⧸ ⟮∏ i, p i⟯ := finite_quotient_span hpall
  let : Fintype <| O ⧸ ⟮∏ i, p i⟯ := Fintype.ofFinite _
  let (i : ι) : Finite <| O ⧸ ⟮p i⟯ := finite_quotient_span <| hp i
  let (i : ι) : Fintype <| O ⧸ ⟮p i⟯ := Fintype.ofFinite _
  have hn : (‖eisEmbedding <| ∏ i, p i‖ : ℂ) = ∏ i, (‖eisEmbedding <| p i‖ : ℂ) := by
    rw [map_prod, norm_prod]
    norm_cast
  change (∑ x : O ⧸ ⟮∏ i, p i⟯,
    (∏ i, χ i (productElementCRT p hcop x i)) *
      eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        (∏ i, p i) hpall x) / (‖eisEmbedding <| ∏ i, p i‖ : ℂ) = _
  rw [gauss_sum_product_element p hp hcop χ, hn, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change _ * _ / _ = _ * (_ / _)
  ring

theorem normalizedProductTraceGauss_cross_factors :
    normalizedProductTraceGauss p hp hcop χ =
      (∏ i, ∏ k ∈ Finset.univ.erase i, χ i (Ideal.Quotient.mk ⟮p i⟯ <| p k)) *
        ∏ i, ConcreteBreveE.normalizedTraceGauss (p i) (hp i) (χ i) := by
  rw [normalizedProductTraceGauss_crt, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [cofactor, map_prod]

end

variable [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hgood : ∀ i, lambda ∉ ⟮p i⟯)

section
variable (j : ι → ℕ)

def canonicalProductGauss : ℂ :=
  normalizedProductTraceGauss p hp hcop fun i => canonicalSextic ⟮p i⟯ (hgood i) ^ j i

theorem canonicalProductGauss_cross_factors :
    canonicalProductGauss p hp hcop hgood j =
      (∏ i, ∏ k ∈ Finset.univ.erase i,
        (canonicalSextic ⟮p i⟯ (hgood i) ^ j i)
          (Ideal.Quotient.mk ⟮p i⟯ <| p k)) *
        ∏ i, ConcreteBreveE.normalizedTraceGauss (p i) (hp i)
          (canonicalSextic ⟮p i⟯ (hgood i) ^ j i) :=
  normalizedProductTraceGauss_cross_factors p hp hcop _

end

theorem canonicalProductGauss_constant_power (j : ℕ) (hj : j ≠ 0) :
    canonicalProductGauss p hp hcop hgood (fun _ => j) =
      (∏ i, ∏ k ∈ Finset.univ.erase i,
        canonicalSextic ⟮p i⟯ (hgood i)
          (Ideal.Quotient.mk ⟮p i⟯ <| p k)) ^ j *
        ∏ i, ConcreteBreveE.normalizedTraceGauss (p i) (hp i)
          (canonicalSextic ⟮p i⟯ (hgood i) ^ j) := by
  rw [canonicalProductGauss_cross_factors]
  simp only [MulChar.pow_apply' _ hj, Finset.prod_pow]

end

def angularFactor (a : O) : ℂ := eisEmbedding a / (‖eisEmbedding a‖ : ℂ)

section
variable {ι : Type*} [Fintype ι] (p : ι → O)

theorem angularFactor_prod :
    angularFactor (∏ i, p i) = ∏ i, angularFactor (p i) := by
  unfold angularFactor
  rw [map_prod, norm_prod, Complex.ofReal_prod, Finset.prod_div_distrib]

section
variable [MaximalSpans p]

def canonicalCrossFactor (hgood : ∀ i, lambda ∉ ⟮p i⟯) : ℂ :=
  ∏ i, ∏ k ∈ Finset.univ.erase i,
    canonicalSextic ⟮p i⟯ (hgood i)
      (Ideal.Quotient.mk ⟮p i⟯ <| p k)

variable (hcop : CoprimeSpans p)
include hcop

theorem prime_generator_not_mem_other
    (i k : ι) (hik : i ≠ k) : p k ∉ ⟮p i⟯ := by
  intro h
  have hle : ⟮p k⟯ ≤ ⟮p i⟯ :=
    Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr h
  have ht := hcop hik |>.sup_eq
  rw [sup_eq_left.mpr hle] at ht
  exact (inferInstance : ⟮p i⟯.IsMaximal).ne_top ht

theorem canonicalCrossFactor_pow_six (hgood : ∀ i, lambda ∉ ⟮p i⟯) :
    canonicalCrossFactor p hgood ^ 6 = 1 := by
  unfold canonicalCrossFactor
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro k hk
  have hnot := prime_generator_not_mem_other p hcop i k
    <| Ne.symm (Finset.mem_erase.mp hk).1
  simpa only [map_pow, ite_eq_right hnot] using
    (canonicalSextic_sixth_power_mask ⟮p i⟯ (hgood i) <| p k)

end

section
variable (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hgood : ∀ i, lambda ∉ ⟮p i⟯)

def canonicalProductCoefficient : ℂ :=
  star (angularFactor <| ∏ i, p i) * canonicalProductGauss p hp hcop hgood (fun _ => 2)

theorem canonicalProductCoefficient_crt :
    canonicalProductCoefficient p hp hcop hgood =
      canonicalCrossFactor p hgood ^ 2 *
        ∏ i, star (angularFactor <| p i) *
          ConcreteBreveE.normalizedTraceGauss (p i) (hp i)
            (canonicalSextic ⟮p i⟯ (hgood i) ^ 2) := by
  rw [canonicalProductCoefficient, canonicalProductGauss_constant_power p hp hcop hgood 2
    <| by decide, angularFactor_prod, star_prod, Finset.prod_mul_distrib]
  unfold canonicalCrossFactor
  ring

end

variable (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
include hcop

theorem product_moebius_eq_sign :
    (UniqueFactorizationMonoid.moebius ⟮∏ i, p i⟯ : ℂ) =
      (-1 : ℂ) ^ Fintype.card ι := by
  have hinj : Function.Injective <| spans p := by
    intro i k h
    by_contra hik
    have ht := hcop hik |>.sup_eq
    rw [h, sup_idem] at ht
    exact (inferInstance : ⟮p k⟯.IsMaximal).ne_top ht
  have hprime (i : ι) : Prime ⟮p i⟯ :=
    Ideal.prime_of_isPrime (NeZero.ne ⟮p i⟯) inferInstance
  rw [span_finset_prod]
  simpa only [Finset.card_univ] using
    prime_product_moebius (spans p) hprime hinj Finset.univ

def canonicalProductG (hgood : ∀ i, lambda ∉ ⟮p i⟯) : ℂ :=
  (∏ i, canonicalSextic ⟮p i⟯ (hgood i)
      (Ideal.Quotient.mk ⟮p i⟯ (4 : O)))⁻¹ *
    canonicalProductGauss p hp hcop hgood (fun _ => 3)

end

section
variable (a : O) (ha : a ≠ 0)
include ha

theorem norm_angularFactor : ‖angularFactor a‖ = 1 := by
  rw [angularFactor, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| norm_nonneg _]
  exact div_self <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero ha

theorem angularFactor_mul_star :
    angularFactor a * star (angularFactor a) = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj', norm_angularFactor a ha]
  norm_num

end

theorem norm_canonicalProductGauss {ι : Type*} [Fintype ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [MaximalSpans p]
    (hcop : CoprimeSpans p)
    (hgood : ∀ i, lambda ∉ ⟮p i⟯)
    (hchar : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (j : ι → ℕ) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6) :
    ‖canonicalProductGauss p hp hcop hgood j‖ = 1 := by
  let c := ∏ i, p i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  let : Finite <| O ⧸ ⟮c⟯ := finite_quotient_span hc
  let : Fintype <| O ⧸ ⟮c⟯ := Fintype.ofFinite _
  let (i : ι) : Fintype <| O ⧸ ⟮p i⟯ := Fintype.ofFinite _
  let (i : ι) : Field <| O ⧸ ⟮p i⟯ := Ideal.Quotient.field _
  let e := productElementCRT p hcop
  let χ : ∀ i, MulChar (O ⧸ ⟮p i⟯) ℂ := fun i =>
    canonicalSextic ⟮p i⟯ (hgood i) ^ j i
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  have hψ : ψ.IsPrimitive := GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc
  have hχ : ∀ i, χ i ≠ 1 := fun i =>
    canonicalSextic_pow_ne_one ⟮p i⟯ (hgood i) (hchar i) (hj0 i) <| hj6 i
  have hnormsq := IdealGaussCRT.norm_gauss_finite_crt_sq
    (fun i => O ⧸ ⟮p i⟯) e χ ψ hχ
    fun i => IdealGaussCRT.coordinateAddChar_isPrimitive
      (fun i => O ⧸ ⟮p i⟯) e ψ hψ i
  have hcard : (Fintype.card <| O ⧸ ⟮c⟯ : ℝ) = ‖eisEmbedding c‖ ^ 2 := by
    symm
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      using eisEmbedding_norm_sq_eq_absNorm_span c
  rw [hcard] at hnormsq
  have hnorm := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hnormsq
  change ‖(∑ x : O ⧸ ⟮c⟯, (∏ i, χ i (e x i)) * ψ x) /
    (‖eisEmbedding c‖ : ℂ)‖ = 1
  rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| norm_nonneg _]
  exact div_self <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hc

end FiniteGaussPhase

end OAI
