module

public import OAI.NumberTheory.DirichletL.Eisenstein.Rows

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped SchwartzMap Classical

namespace CubicEisenstein

open CubicKubota

open scoped MatrixGroups

lemma levelThree_of_entries (M : SL(2,O))
    (h : ∀ i j, (3 : O) ∣ M i j - if i=j then 1 else 0) :
    M ∈ levelThree := by
  apply Subtype.ext
  funext i j
  change Ideal.Quotient.mk (Ideal.span {(3 : O)}) (M i j) =
    (1 : Matrix (Fin 2) (Fin 2) (O ⧸ Ideal.span {(3 : O)})) i j
  have hh : Ideal.Quotient.mk (Ideal.span {(3 : O)}) (M i j) =
      Ideal.Quotient.mk (Ideal.span {(3 : O)}) (if i=j then 1 else 0) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (Ideal.mem_span_singleton.mpr (h i j))
  simpa only [Matrix.one_apply, apply_ite, map_one, map_zero] using hh

lemma exists_matrix_of_primitive_row (c d) (hcop : IsCoprime c d)
    (hc : 3 ∣ c) (hd : 3 ∣ d-1) :
    ∃ M, row M = ![c,d] := by
  obtain ⟨r,s,hrs⟩ := hcop
  let M : SL(2,O) := ⟨!![s+r*c,r*(d-1); c,d], by
    rw [Matrix.det_fin_two]
    change (s+r*c)*d- r*(d-1) *c=1
    linear_combination hrs⟩
  exact ⟨⟨M,by
      apply levelThree_of_entries
      intro i j
      fin_cases i <;> fin_cases j
      · change 3 ∣ s+r*c-1
        rw [show s+r*c-1 = -s*(d-1) by linear_combination hrs]
        exact hd.mul_left (-s)
      · change 3 ∣ r*(d-1)-0
        simpa  using hd.mul_left r
      · change 3 ∣ c- if 1=0 then 1 else 0
        grind
      · exact hd⟩, rfl⟩

def PrimitiveRow := {v : Fin 2 → O //
  IsCoprime (v 0) (v 1) ∧ 3 ∣ v 0 ∧ 3 ∣ v 1-1}

def cosetPrimitiveRow (x : CuspCosets) : PrimitiveRow :=
  ⟨cosetRow x, by
    induction x using Quotient.inductionOn with | _ M =>
      change IsCoprime (row M 0) (row M 1) ∧ (3 : O) ∣ row M 0 ∧ (3 : O) ∣ row M 1-1
      exact ⟨by
          have h : (M : SL(2,O)) 0 0*(M : SL(2,O)) 1 1 -
              (M : SL(2,O)) 0 1*(M : SL(2,O)) 1 0 = 1 := by
            simpa only [Matrix.det_fin_two] using (M : SL(2,O)).property
          refine ⟨-(M : SL(2,O)) 0 1, (M : SL(2,O)) 0 0, ?_⟩
          change -(M : SL(2,O)) 0 1*(M : SL(2,O)) 1 0 +
            (M : SL(2,O)) 0 0*(M : SL(2,O)) 1 1 = 1
          linear_combination h, levelThree_lower M, by simpa [row] using levelThree_entry M 1 1⟩⟩

lemma cosetPrimitiveRow_bijective : Function.Bijective cosetPrimitiveRow := by
  constructor
  · intro x y hxy
    exact cosetRow_injective (congrArg Subtype.val hxy)
  · intro v
    obtain ⟨M,hM⟩ := exists_matrix_of_primitive_row _ _
      v.2.1 v.2.2.1 v.2.2.2
    refine ⟨cosetOf M, ?_⟩
    apply Subtype.ext
    change row M = v.1
    rw [hM]
    funext i
    fin_cases i <;> rfl

def primitiveRowEquiv  := Equiv.ofBijective _ cosetPrimitiveRow_bijective

open CubicJacobiGlobal

lemma inverse_cosetCharacter_eq_row_symbol (x) :
    (cosetCharacter x)⁻¹ = eisEmbedding (symbol (cosetRow x 0) (cosetRow x 1)) := by
  induction x using Quotient.inductionOn with | _ M => let a := (M : SL(2,O)) 0 0
                                                       let b := (M : SL(2,O)) 0 1
                                                       let c := (M : SL(2,O)) 1 0
                                                       let d := (M : SL(2,O)) 1 1
                                                       have hdet : a*d-b*c=1 := by
                                                         simpa only [a,b,c,d,Matrix.det_fin_two] using (M : SL(2,O)).property
                                                       obtain ⟨b0,hb⟩ := levelThree_upper M
                                                       obtain ⟨c0,hc⟩ := levelThree_lower M
                                                       have hs := symbol_denominator_congr c (a*d) 1 (primary_mul a d (levelThree_primary M) (lambda_sq_dvd_three.trans (by simpa [d] using levelThree_entry M 1 1))) (by simp) (by
                                                           refine ⟨b0*c0, ?_⟩
                                                           grind) (by
                                                               rw [show a*d-1=b*c by linear_combination hdet]
                                                               simp)
                                                       rw [symbol_mul_denominator, symbol_one] at hs
                                                       change (eisEmbedding (symbol c a))⁻¹ = eisEmbedding (symbol c d)
                                                       exact inv_eq_of_mul_eq_one_right (by simpa  using congrArg eisEmbedding hs)

lemma primitiveRowEquiv_symm_row (v) :
    cosetRow (primitiveRowEquiv.symm v) = v.1 := congrArg Subtype.val (primitiveRowEquiv.apply_symm_apply v)

end CubicEisenstein

namespace TruncatedPrincipalPoisson

section

local notation "O" => ActualEisensteinCubic.O

open EisensteinSchwartzPoisson

section
variable (W : ℝ → ℂ) (X : ℝ)

def radialSource  :=
  ∑' z : O, if z = 0 then 0 else W (‖eisEmbedding z‖ ^ 2 / X)

def radialDual  :=
  ∑' h : O, if h = 0 then 0 else paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2)

end

theorem radialSource_poisson (W : 𝓢(ℝ, ℂ)) (X) (hX : 0 < X) :
    radialSource W X = X * paperRadialFourier W 0 - W 0 +
      X * radialDual W X := by
  let P : Empty → Ideal O := Empty.elim
  let : ∀ i, (P i).IsMaximal := by simp
  have hp := masked_principal_radial_poisson_zero_split P (show Function.Injective P by
      intro i
      cases i) ∅ W X hX
  simp only [maskedPrincipalRemainder, Finset.prod_empty, Finset.powerset_empty,
    Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one, map_one,
    Int.cast_one, Nat.cast_one, div_one, mul_one] at hp
  simp only [rowCoprimeMask, Finset.notMem_empty, false_and, exists_false,
    ite_false, one_mul] at hp
  have hz := (show Summable (fun z => W (‖eisEmbedding z‖ ^ 2 / X)) by
      simpa  using
        (actual_eisenstein_summable_norm (scaledRadialTest W X hX)).of_norm).tsum_eq_add_tsum_ite 0
  simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hz
  change ∑' z : O, W _ =
    X * paperRadialFourier W 0 + X * radialDual W X at hp
  change ∑' z : O, W _ = W 0 + radialSource W X at hz
  grind

section
variable {ι : Type*} (P : ι → Ideal O) (E : Finset ι)

def subsetNorm : ℝ :=
  Ideal.absNorm (∏ i ∈ E, P i)

def subsetMobius : ℂ :=
  UniqueFactorizationMonoid.moebius (∏ i ∈ E, P i)

end

def smallDivisors {ι } [DecidableEq ι] (P) (S : Finset ι) (Z) :=
  S.powerset.filter (fun E => subsetNorm P E ≤ Z)

def largeDivisors {ι } [DecidableEq ι] (P) (S : Finset ι) (Z) :=
  S.powerset.filter (fun E => Z < subsetNorm P E)

variable {ι : Type*}

theorem subsetNorm_pos (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (E) :
    0 < subsetNorm P E := by
  rw [subsetNorm, ← primeSubsetGenerator_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero (primeSubsetGenerator_ne_zero P E)))

variable [DecidableEq ι] (P : ι → Ideal O)

theorem sum_small_add_large
    (S) (Z) (f : Finset ι → ℂ) :
    ∑ E ∈ smallDivisors P S Z, f E + ∑ E ∈ largeDivisors P S Z, f E =
      ∑ E ∈ S.powerset, f E := by
  simpa only [smallDivisors, largeDivisors, not_le] using
    Finset.sum_filter_add_sum_filter_not S.powerset (fun E => subsetNorm P E ≤ Z) f

theorem masked_radialSource_truncated_euler [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)
    (S) (W : 𝓢(ℝ, ℂ)) (X Z) (hX : 0 < X) :
    ∑' z : O, rowCoprimeMask P S z *
      (if z = 0 then 0 else W (‖eisEmbedding z‖ ^ 2 / X)) =
      X * paperRadialFourier W 0 *
        ∏ i ∈ S, (1 - (1 : ℂ) / Ideal.absNorm (P i)) -
      X * paperRadialFourier W 0 *
        ∑ E ∈ largeDivisors P S Z, subsetMobius P E / subsetNorm P E -
      W 0 * ∑ E ∈ smallDivisors P S Z, subsetMobius P E +
      X * ∑ E ∈ smallDivisors P S Z,
        subsetMobius P E / subsetNorm P E * radialDual W (X / subsetNorm P E) +
      ∑ E ∈ largeDivisors P S Z, subsetMobius P E * radialSource W (X / subsetNorm P E) := by
  rw [show ∑' z : O, rowCoprimeMask P S z * (if z = 0 then 0 else W (‖eisEmbedding z‖ ^ 2 / X)) = (X : ℂ) * paperRadialFourier W 0 * ∑ E ∈ smallDivisors P S Z, subsetMobius P E / (subsetNorm P E : ℂ) - W 0 * ∑ E ∈ smallDivisors P S Z, subsetMobius P E + (X : ℂ) * ∑ E ∈ smallDivisors P S Z, subsetMobius P E / (subsetNorm P E : ℂ) * radialDual W (X / subsetNorm P E) + ∑ E ∈ largeDivisors P S Z, subsetMobius P E * radialSource W (X / subsetNorm P E) by
      rw [show ∑' z : O, rowCoprimeMask P S z * (if z = 0 then 0 else W (‖eisEmbedding z‖ ^ 2 / X)) = ∑ E ∈ S.powerset, subsetMobius P E * radialSource W (X / subsetNorm P E) by
          rw [tsum_rowCoprimeMask_dilations P hinj S _ (by
              convert (show Summable (fun z : O => W (‖eisEmbedding z‖ ^ 2 / X)) by
                  simpa only [scaledRadialTest_apply] using
                    (actual_eisenstein_summable_norm (scaledRadialTest W X hX)).of_norm).indicator {z : O | z ≠ 0} using 1
              ext z
              by_cases hz : z = 0 <;> simp [hz])]
          apply Finset.sum_congr rfl
          intro E hE
          change subsetMobius P E * _ = _
          congr 1
          apply tsum_congr
          intro z
          rw [mul_eq_zero, or_iff_right (primeSubsetGenerator_ne_zero P E)]
          by_cases hz : z = 0
          · grind
          · rw [ite_eq_right hz, ite_eq_right hz, map_mul, norm_mul, mul_pow, primeSubsetGenerator_norm_sq]
            congr 1
            simp only [subsetNorm, div_div_eq_mul_div]
            ring,
        ← sum_small_add_large P S Z]
      congr 1
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro E hE
      rw [radialSource_poisson W _ (div_pos hX (subsetNorm_pos P E))]
      push_cast
      ring]
  have hs := sum_small_add_large P S Z (fun E => subsetMobius P E / subsetNorm P E)
  have he := primeSubset_moebius_norm_sum P (fun i => Ideal.prime_of_isPrime (NeZero.ne (P i)) inferInstance) hinj S
  change ∑ E ∈ S.powerset, subsetMobius P E / subsetNorm P E = _ at he
  rw [he] at hs
  linear_combination X * paperRadialFourier W 0 * hs

end

local notation "O" => ActualEisensteinCubic.O

open EisensteinSchwartzPoisson

def middleDivisors {ι } [DecidableEq ι] (P) (S : Finset ι) (Y Z) :=
  (smallDivisors P S Z).filter (fun E => Y < subsetNorm P E)

section
variable (W : ℝ → ℂ) (X lengthScale : ℝ)

def dualNear  :=
  ∑' h : O, if ‖eisEmbedding h‖ ^ 2 ≤ lengthScale then
    if h = 0 then 0 else paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2) else 0

def dualFar  :=
  ∑' h : O, if lengthScale < ‖eisEmbedding h‖ ^ 2 then
    if h = 0 then 0 else paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2) else 0

end

theorem radialDual_near_add_far (W : 𝓢(ℝ, ℂ)) (X lengthScale) (hX : 0 < X) :
    radialDual W X = dualNear W X lengthScale + dualFar W X lengthScale := by
  have hs := show Summable (fun h : O => if h = 0 then 0 else paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2)) by
      convert ((paperRadialFourier_lattice_summable_norm W X hX).of_norm).indicator {z : O | z ≠ 0} using 1
      ext z
      by_cases hz : z = 0 <;> simp [hz]
  have hf : Summable (fun h => if lengthScale < ‖eisEmbedding h‖ ^ 2 then
      if h = 0 then 0 else paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2) else 0) := hs.indicator {h : O | lengthScale < ‖eisEmbedding h‖ ^ 2}
  unfold radialDual dualNear dualFar
  rw [← (show Summable (fun h => if ‖eisEmbedding h‖ ^ 2 ≤ lengthScale then if h = 0 then 0 else paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2) else 0) by exact hs.indicator {h : O | ‖eisEmbedding h‖ ^ 2 ≤ lengthScale}).tsum_add hf]
  apply tsum_congr
  grind

theorem sum_small_add_middle {ι } [DecidableEq ι] (P)
    (S) (Y Z) (hYZ : Y ≤ Z) (f : Finset ι → ℂ) :
    ∑ E ∈ smallDivisors P S Y, f E + ∑ E ∈ middleDivisors P S Y Z, f E =
      ∑ E ∈ smallDivisors P S Z, f E := by
  have hsmall : (smallDivisors P S Z).filter (fun E => subsetNorm P E ≤ Y) =
      smallDivisors P S Y := by
    ext E
    simp only [Finset.mem_filter, smallDivisors]
    grind
  have hs := Finset.sum_filter_add_sum_filter_not (smallDivisors P S Z)
    (fun E => subsetNorm P E ≤ Y) f
  rw [hsmall] at hs
  simpa only [middleDivisors, not_le] using hs

end TruncatedPrincipalPoisson

namespace TruncatedPrincipalPoisson

local notation "O" => ActualEisensteinCubic.O

open EisensteinSchwartzPoisson

private theorem zero_removed_tsum (f : O → ℂ) :
    (∑' h : O, if h = 0 then 0 else f h) = ∑' h : {h : O // h ≠ 0}, f h.val := by
  rw [← tsum_subtype_eq_of_support_subset (s := {h : O | h ≠ 0}) (by
    intro h hh hz
    subst h
    exact hh (by simp))]
  apply tsum_congr
  grind

theorem subsetMobius_norm_le_one {ι : Type*} (P : ι → Ideal O) (E) :
    ‖subsetMobius P E‖ ≤ 1 := QuadraticInitialBound.norm_ideal_moebius_le_one _

private theorem scale_tail_bound (A) (B x Y X : ℝ)
    (hB : 0 ≤ B) (hx : 0 < x) (hxY : x ≤ Y) (hX : 0 < X) :
    X / x * (B / (1 + X / x) ^ (A + 1)) ≤ B * (Y / X) ^ A := by
  have hu := div_pos hX hx
  calc
    _ ≤ X / x * (B / (X / x) ^ (A + 1)) := by
      apply mul_le_mul_of_nonneg_left _ hu.le
      exact div_le_div_of_nonneg_left hB (pow_pos hu _) (pow_le_pow_left₀ hu.le (by linarith) _)
    _ = B * (x / X) ^ A := by
      simp only [div_pow, pow_succ]
      field_simp

    _ ≤ _ := by gcongr

private theorem norm_sum_subsets_le {ι } [DecidableEq ι]
    (S : Finset ι) (T) (hT : T ⊆ S.powerset) (f : Finset ι → ℂ)
    (B) (hB : 0 ≤ B) (hf : ∀ E ∈ T, ‖f E‖ ≤ B) :
    ‖∑ E ∈ T, f E‖ ≤ (2 : ℝ) ^ S.card * B := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum hf
    _ = T.card * B := by simp
    _ ≤ 2 ^ S.card * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      have hc := Finset.card_le_card hT
      rw [Finset.card_powerset] at hc
      exact_mod_cast hc

theorem small_divisor_dual_tail (A) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ {ι : Type*} [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
        (S : Finset ι) (W : 𝓢(ℝ, ℂ)) (X Y : ℝ), 0 < X → 0 ≤ Y → Y ≤ X →
        ‖ X * ∑ E ∈ smallDivisors P S Y,
          subsetMobius P E / subsetNorm P E * radialDual W (X / subsetNorm P E)‖ ≤
          2 ^ S.card * (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) * (Y / X) ^ A := by
  obtain ⟨s, C, hC, hb⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ (W : 𝓢(ℝ, ℂ)) (K : ℝ), 1 ≤ K → ‖radialDual W K‖ ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (1 + K) ^ (A + 1) by
      obtain ⟨s, C, hC, hb⟩ := paperRadialFourier_lattice_tail (A + 1)
      refine ⟨s, C, hC, ?_⟩
      intro W K hK
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hs := paperRadialFourier_lattice_summable_norm W K hK0
      let f : {h : O // h ≠ 0} → {h : O // K ≤ K * ‖eisEmbedding h‖ ^ 2} :=
        fun h => ⟨h.val, by nlinarith [one_le_eisenstein_norm_sq h.val h.property]⟩
      have hi : ∑' h : {h : O // h ≠ 0}, ‖paperRadialFourier W (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
          ∑' h : {h : O // K ≤ K * ‖eisEmbedding h‖ ^ 2}, ‖paperRadialFourier W (K * ‖eisEmbedding h.val‖ ^ 2)‖ :=
        (hs.subtype _).tsum_le_tsum_of_inj f (by
            intro a b hab
            grind) (fun _ _ => norm_nonneg _) (fun _ => le_rfl) (hs.subtype _)
      have ht := hb W K K hK0 hK0.le
      simp only [min_eq_left hK, one_pow, one_mul] at ht
      unfold radialDual
      rw [zero_removed_tsum]
      exact (norm_tsum_le_tsum_norm (hs.subtype _)).trans (hi.trans ht)
  refine ⟨s, C, hC, ?_⟩
  intro ι _ P _ S W X Y hX hY hYX
  let B := C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hB : 0 ≤ B := by positivity
  rw [Finset.mul_sum]
  have hf (E : Finset ι) (hE : E ∈ smallDivisors P S Y) :
      ‖(X : ℂ) * (subsetMobius P E / subsetNorm P E *
        radialDual W (X / subsetNorm P E))‖ ≤ B * (Y / X) ^ A := by
    have hn := subsetNorm_pos P E
    have hEY : subsetNorm P E ≤ Y := (Finset.mem_filter.mp hE).2
    have hscale : 1 ≤ X / subsetNorm P E := (le_div_iff₀ hn).mpr (by linarith)
    calc
      _ = X / subsetNorm P E * ‖subsetMobius P E‖ * ‖radialDual W (X / subsetNorm P E)‖ := by
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hX, abs_of_pos hn]
        ring
      _ ≤ X / subsetNorm P E * 1 * (B / (1 + X / subsetNorm P E) ^ (A + 1)) := by
        gcongr
        · exact subsetMobius_norm_le_one P E
        grind
      _ ≤ B * (Y / X) ^ A := by
        grind [scale_tail_bound]
  exact (norm_sum_subsets_le S _ (Finset.filter_subset _ _) _ _ (by positivity) hf).trans_eq (by ring)

theorem large_divisor_source_tail (A) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ {ι : Type*} [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
        (S : Finset ι) (W : 𝓢(ℝ, ℂ)) (X Z : ℝ), 0 < X → X ≤ Z →
        ‖∑ E ∈ largeDivisors P S Z,
          subsetMobius P E * radialSource W (X / subsetNorm P E)‖ ≤
          2 ^ S.card * (C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) /
            (1 + Z / X) ^ A := by
  obtain ⟨s, C, hC, hb⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ (W : 𝓢(ℝ, ℂ)) (K : ℝ), 1 ≤ K → ‖radialSource W K⁻¹‖ ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (1 + K) ^ A by
      obtain ⟨s, C, hC, hb⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ (W : 𝓢(ℝ, ℂ)) (K : ℝ), 1 ≤ K → ∑' h : {h : OAI.EisensteinSchwartzPoisson.O // h ≠ 0}, ‖W (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤ C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (1 + K) ^ A by
          let s : Finset (ℕ × ℕ) := Finset.Iic (A + 2, 0)
          let C : ℝ := 2 ^ (A + 2) * (eisensteinCauchyMass + 1)
          refine ⟨s, C, by
              have hm := eisensteinCauchyMass_nonneg
              positivity, ?_⟩
          intro W K hK
          have hK0 := lt_of_lt_of_le zero_lt_one hK
          let B : ℝ := 2 ^ (A + 2) * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
          have hb (q : ℝ) (hq : 0 ≤ q) : (1 + q) ^ (A + 2) * ‖W q‖ ≤ B := by
            have hh := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
              (m := (A + 2, 0)) (k := A + 2) (n := 0) le_rfl le_rfl W q
            simp only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hq] at hh
            change (1 + q) ^ (A + 2) * ‖W q‖ ≤ B at hh
            exact hh
          have hp (h : {h : O // h ≠ 0}) : ‖W (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
              B / (1 + K) ^ A * ((1 + ‖eisEmbedding h.val‖ ^ 2) ^ 2)⁻¹ := by
            have hh := polynomial_tail_majorant A K K (‖eisEmbedding h.val‖ ^ 2) B
              ‖W _‖ hK0 hK0.le (sq_nonneg _) (norm_nonneg _) (by nlinarith [one_le_eisenstein_norm_sq h.val h.property])
              (hb _ (by positivity))
            grind
          have hmajor := (eisenstein_cauchy_summable.subtype (fun h => h ≠ 0)).mul_left
            (B / (1 + K) ^ A)
          calc
            _ ≤ _ :=
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hmajor).tsum_le_tsum hp hmajor
            _ = _ := tsum_mul_left
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (eisensteinCauchyMass_subtype {h : O | h ≠ 0}) (by positivity)
            _ ≤ B / (1 + K) ^ A * (eisensteinCauchyMass + 1) := by
              gcongr
              linarith
            _ = _ := by ring
      refine ⟨s, C, hC, ?_⟩
      intro W K hK
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      unfold radialSource
      rw [zero_removed_tsum]
      simp only [div_inv_eq_mul, mul_comm (‖eisEmbedding _‖ ^ 2) K]
      exact (norm_tsum_le_tsum_norm ((show Summable (fun h : O => W (K * ‖eisEmbedding h‖ ^ 2)) by
          simpa only [scaledRadialTest_apply, div_inv_eq_mul, mul_comm] using
            (actual_eisenstein_summable_norm (scaledRadialTest W K⁻¹ (inv_pos.mpr hK0))).of_norm).norm.subtype _)).trans (hb W K hK)
  refine ⟨s, C, hC, ?_⟩
  intro ι _ P _ S W X Z hX hXZ
  let B := C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W
  have hZ : 0 < Z := hX.trans_le hXZ
  have hf (E : Finset ι) (hE : E ∈ largeDivisors P S Z) :
      ‖subsetMobius P E * radialSource W (X / subsetNorm P E)‖ ≤ B / (1 + Z / X) ^ A := by
    have hEZ : Z < subsetNorm P E := (Finset.mem_filter.mp hE).2
    have hh := hb W _ ((le_div_iff₀ hX).mpr (by linarith))
    rw [inv_div] at hh
    calc
      _ = _ := norm_mul _ _
      _ ≤ _ :=
        mul_le_mul (subsetMobius_norm_le_one P E) hh (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        simp only [one_mul]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        gcongr
  exact (norm_sum_subsets_le S _ (Finset.filter_subset _ _) _ _ (by positivity) hf).trans_eq (by ring)
