module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualShell
public import OAI.NumberTheory.DirichletL.CubicSieve.DescentEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical SchwartzMap
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson

lemma cubicRow_norm_le_one (I : EisIdeal) (hI : Admissible I) (z : Eis) : ‖cubicRow I z‖ ≤ 1 :=
  elementCharacter_norm_le_one I hI.2 z

lemma cubic_pair_fourier_summable (I J : EisIdeal) (hI : Admissible I) (hJ : Admissible J)
    (W : 𝒮ℂ) (t : ℝ) (ht : 0 < t) :
    Summable fun h : Eis => cubicRow I h * star (cubicRow J h) *
      paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun h => norm_nonneg _) _
    <| paperRadialFourier_lattice_summable_norm W t ht
  intro h
  simp only [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cubicRow_norm_le_one I hI h) (norm_nonneg _) |>.trans
      <| by simpa using cubicRow_norm_le_one J hJ h)
    (norm_nonneg _) |>.trans_eq <| one_mul _

def cubicSmoothedCoprime {n : Type*} [Fintype n] (cols : n → EisIdeal)
    (a : n → ℂ) (W : 𝒮ℂ) (M : ℝ) : ℂ :=
  ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
    star (a j) * a k * ∑' z : Eis, star (cubicRow (cols j) z) * cubicRow (cols k) z *
      W (‖eisEmbedding z‖ ^ 2 / M) else 0

lemma pair_modulus_norm_sq (I J : EisIdeal) (hI : Admissible I) (hJ : Admissible J) :
    ‖eisEmbedding <| primaryGenerator I * primaryGenerator J‖ ^ 2 =
      𝒩 I * 𝒩 J := by
  rw [map_mul, norm_mul, mul_pow, primaryGenerator_norm_sq I hI.2, primaryGenerator_norm_sq J hJ.2]

section
variable {n : Type*} [Fintype n] (cols : n → EisIdeal) (hc : ∀ j, Admissible <| cols j) (a : n → ℂ)
  (W : 𝒮ℂ) (M : ℝ) (hM : 0 < M)
include hM

lemma cubicDualRow_summable :
    Summable <| cubicDualRow cols hc a W M := by
  apply summable_sum
  intro j hj
  apply summable_sum
  intro k hk
  by_cases hcop : IsCoprime (cols j) (cols k)
  · simp only [ite_eq_left hcop]
    have hjN : 0 < 𝒩 (cols j) := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| primaryGenerator_ne_zero_ideal _ (hc j).2
    have hkN : 0 < 𝒩 (cols k) := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| primaryGenerator_ne_zero_ideal _ (hc k).2
    have hs := cubic_pair_fourier_summable (cols j) (cols k) (hc j) (hc k) W
      (M / (𝒩 (cols j) * 𝒩 (cols k))) (by positivity) |>.mul_left
      <| star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
        ((‖eisEmbedding <| primaryGenerator <| cols j‖ : ℂ) * (‖eisEmbedding <| primaryGenerator <| cols k‖ : ℂ))
    convert hs using 1
    ext z
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    grind
  · simp only [ite_eq_right hcop]
    exact summable_zero

lemma cubicDualRow_tsum :
    (∑' h : Eis, cubicDualRow cols hc a W M h) =
      ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
        star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
          ((‖eisEmbedding <| primaryGenerator <| cols j‖ : ℂ) * (‖eisEmbedding <| primaryGenerator <| cols k‖ : ℂ)) *
          ∑' h : Eis, cubicRow (cols j) h * star (cubicRow (cols k) h) *
            paperRadialFourier W (M * 𝒩 ⟮h⟯ /
              (𝒩 (cols j) * 𝒩 (cols k))) else 0 := by
  have hs (j k : n) : Summable fun h : Eis => cubicRow (cols j) h * star (cubicRow (cols k) h) *
      paperRadialFourier W (M * 𝒩 ⟮h⟯ /
        (𝒩 (cols j) * 𝒩 (cols k))) := by
    have hjN : 0 < 𝒩 (cols j) := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| primaryGenerator_ne_zero_ideal _ (hc j).2
    have hkN : 0 < 𝒩 (cols k) := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| primaryGenerator_ne_zero_ideal _ (hc k).2
    convert cubic_pair_fourier_summable (cols j) (cols k) (hc j) (hc k) W
      (M / (𝒩 (cols j) * 𝒩 (cols k))) <| by positivity using 1
    ext z
    rw [eisEmbedding_norm_sq_eq_absNorm_span,
      show M / (𝒩 (cols j) * 𝒩 (cols k)) *
      𝒩 ⟮z⟯ = M * 𝒩 ⟮z⟯ /
        (𝒩 (cols j) * 𝒩 (cols k)) by ring]
  unfold cubicDualRow
  rw [Summable.tsum_finsetSum (fun j hj => summable_sum (fun k hk => by
    split_ifs
    · simpa only [mul_assoc] using hs j k |>.mul_left
        <| star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
          ((‖eisEmbedding <| primaryGenerator <| cols j‖ : ℂ) * (‖eisEmbedding <| primaryGenerator <| cols k‖ : ℂ))
    · exact summable_zero))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Summable.tsum_finsetSum (fun k hk => by
    split_ifs
    · simpa only [mul_assoc] using hs j k |>.mul_left
        <| star (a j) * a k * (star (gaussTwo (cols j) (hc j).2) * gaussTwo (cols k) (hc k).2) /
          ((‖eisEmbedding <| primaryGenerator <| cols j‖ : ℂ) * (‖eisEmbedding <| primaryGenerator <| cols k‖ : ℂ))
    · exact summable_zero)]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp only [tsum_zero, mul_assoc, tsum_mul_left]

theorem cubicSmoothedCoprime_poisson :
    cubicSmoothedCoprime cols a W M =
      (M : ℂ) * ∑' h : Eis, cubicDualRow cols hc a W M h := by
  rw [cubicDualRow_tsum cols hc a W M hM]
  unfold cubicSmoothedCoprime
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hcop : IsCoprime (cols j) (cols k)
  · rw [ite_eq_left hcop, ite_eq_left hcop, cubic_pair_poisson _ _ (hc j) (hc k) hcop W M hM,
    pair_modulus_norm_sq _ _ (hc j) <| hc k]
    simp_rw [eisEmbedding_norm_sq_eq_absNorm_span]
    rw [map_mul, norm_mul, Complex.ofReal_mul]
    ring
  · simp only [ite_eq_right hcop, mul_zero]

end
open ConcretePrimeRowBridge CanonicalQuadraticSieve IdealMobiusDivisorSum SecondPassArithmetic

lemma majorant_radial_summable (P : Eis → ℂ) (M : ℝ) (hM : 0 < M) :
    Summable fun z : Eis => rowMajorant (‖eisEmbedding z‖^2 / M) * P z := by
  apply hasSum_sum_of_ne_finset_zero (s := rowMajorantBall M) ?_ |>.summable
  intro z hz
  rw [rowMajorant_zero_outside M hM z hz, zero_mul]

lemma majorant_rescale (d z : Eis) (_hd : d ≠ 0) (M : ℝ) :
    rowMajorant (‖eisEmbedding <| d*z‖^2 / M) =
      rowMajorant (‖eisEmbedding z‖^2 / (M / 𝒩 ⟮d⟯)) := by
  rw [map_mul, norm_mul, mul_pow, eisEmbedding_norm_sq_eq_absNorm_span d]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma dividedMajorant_tsum (P : Eis → ℂ) (d : Eis) (hd : d ≠ 0)
    (M : ℝ) (hM : 0 < M) :
    (∑ z ∈ dividedRows (rowMajorantBall M) d,
      rowMajorant (‖eisEmbedding <| d*z‖^2 / M) * P z) =
      ∑' z : Eis, rowMajorant (‖eisEmbedding z‖^2 /
        (M / 𝒩 ⟮d⟯)) * P z := by
  symm
  rw [← show (fun z => rowMajorant (‖eisEmbedding <| d*z‖^2 / M) * P z) =
      (fun z => rowMajorant (‖eisEmbedding z‖^2 /
        (M / 𝒩 ⟮d⟯)) * P z) by
          funext z; rw [majorant_rescale d z hd M]]
  apply tsum_eq_sum
  intro z hz
  have hout : d*z ∉ rowMajorantBall M := by
    intro hin
    apply hz
    apply Finset.mem_image.mpr
    refine ⟨d*z, Finset.mem_filter.mpr ⟨hin, dvd_mul_right d z⟩, ?_⟩
    apply mul_left_cancel₀ hd
    exact elementQuotient_mul d (d*z) <| dvd_mul_right d z
  rw [rowMajorant_zero_outside M hM (d*z) hout, zero_mul]

section
variable {n : Type*} [Fintype n]

section
variable (D : EisIdeal) (hD : primaryGenerator D ≠ 0) (cols : n → EisIdeal)
  (hc : ∀ j, Admissible <| cols j) (a : n → ℂ) (M : ℝ) (hM : 0 < M)
include hM

lemma majorant_coprime_tsum :
    (∑' z : Eis, rowMajorant (‖eisEmbedding z‖^2 / M) *
      ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
        star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) else 0) =
      cubicSmoothedCoprime cols a rowMajorant M := by
  have hs (j k : n) := majorant_radial_summable
    (fun z => if IsCoprime (cols j) <| cols k then
      star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) else 0) M hM
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun j hj => summable_sum fun k hk => hs j k]
  unfold cubicSmoothedCoprime
  apply Finset.sum_congr rfl
  intro j hj
  rw [Summable.tsum_finsetSum fun k hk => hs j k]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hcop : IsCoprime (cols j) (cols k)
  · simp only [ite_eq_left hcop]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [star_mul]
    ring
  · simp [*]

include hD hc in
lemma compact_gcd_mobius_descent :
    (∑ z ∈ rowMajorantBall M, rowMajorant (‖eisEmbedding z‖^2 / M) *
      ∑ j, ∑ k, cubicGcdTerm D cols a z j k) =
      ∑ E ∈ idealDivisors D, (UniqueFactorizationMonoid.moebius E : ℂ) *
        cubicSmoothedCoprime (fun j => totalQuotient D <| cols j)
          (descendedCoefficient D cols a <| idealGenerator E) rowMajorant
          (M / 𝒩 E) := by
  rw [cubic_gcd_mobius_descent D hD cols hc a]
  apply Finset.sum_congr rfl
  intro E hE
  have hE0 : E ≠ 0 := by
    intro he
    have hh := mem_idealDivisors (primaryGenerator_ne_zero_ideal D hD) |>.mp hE
    rw [he, zero_dvd_iff] at hh
    exact primaryGenerator_ne_zero_ideal D hD hh
  have hgen := idealGenerator_ne_zero E hE0
  congr 1
  rw [dividedMajorant_tsum _ _ hgen M hM, span_idealGenerator]
  apply majorant_coprime_tsum
  have hNE : 0 < 𝒩 E := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hE0
  positivity

end

variable (cols : n → EisIdeal)

lemma gcdPool_cubic_admissible (hc : ∀ j, Admissible <| cols j)
    (D : EisIdeal) (hD : D ∈ gcdPool cols) : Admissible D := by
  obtain ⟨⟨j,k⟩, _, rfl⟩ := Finset.mem_image.mp hD
  exact cubic_admissible_of_dvd (hc j) <| gcd_dvd_left _ _

lemma gcdPool_subset_columnDivisorPool (hc : ∀ j, cols j ≠ 0) :
    gcdPool cols ⊆ columnDivisorPool cols := by
  intro D hD
  obtain ⟨⟨j,k⟩, _, rfl⟩ := Finset.mem_image.mp hD
  exact mem_columnDivisorPool_of_dvd cols hc j _ <| gcd_dvd_left _ _

theorem finite_energy_le_compact_descendants (hc : ∀ j, Admissible <| cols j) (a : n → ℂ)
    (R : Finset Eis) (M : ℝ) (hM : 0 < M)
    (hR : ∀ z ∈ R, 𝒩 ⟮z⟯ ≤ M) :
    (∑ z ∈ R, ‖∑ j, cubicRow (cols j) z * a j‖^2) ≤
      ∑ D ∈ gcdPool cols, ∑ E ∈ idealDivisors D,
        ‖cubicSmoothedCoprime (fun j => totalQuotient D <| cols j)
          (descendedCoefficient D cols a <| idealGenerator E) rowMajorant
          <| M / 𝒩 E‖ := by
  have hs := finite_row_energy_le_rowMajorant
    (∑ j, cubicRow (cols j) · * a j) R M hM hR
  apply hs.trans
  apply Complex.re_le_norm _ |>.trans
  rw [rowMajorant_tsum_eq_sum _ M hM,
    cubic_weighted_energy_eq_gcd_blocks (rowMajorantBall M) _ cols a]
  have he (D : EisIdeal) (hD : D ∈ gcdPool cols) :=
    compact_gcd_mobius_descent D (gcdPool_cubic_admissible cols hc D hD).2 cols hc a M hM
  exact le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro D hD
      rw [he D hD]
      apply norm_sum_le _ _ |>.trans
      apply Finset.sum_le_sum
      intro E hE
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (QuadraticInitialBound.norm_ideal_moebius_le_one E)
        (norm_nonneg _) |>.trans_eq <| one_mul _

end

lemma finite_sum_restrict {n A : Type*} [Fintype n] [AddCommMonoid A]
    (p : n → Prop) (f : n → A) (hf : ∀ j, ¬p j → f j = 0) :
    (∑ j, f j) = ∑ j : {j // p j}, f j.val := by
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hz : (∑ j : {j // ¬p j}, f j.val) = 0 :=
    Finset.sum_eq_zero fun j hj => hf j.val j.property
  rw [hz, add_zero] at h
  exact h.symm

variable {n : Type*}

lemma cubicSmoothedCoprime_restrict [Fintype n]
    (cols : n → EisIdeal) (a : n → ℂ) (p : n → Prop)
    (ha : ∀ j, ¬p j → a j = 0) (W : 𝒮ℂ) (M : ℝ) :
    cubicSmoothedCoprime cols a W M =
      cubicSmoothedCoprime (fun j : {j // p j} => cols j.val) (fun j => a j.val) W M := by
  unfold cubicSmoothedCoprime
  rw [finite_sum_restrict p _ <| by
    simp_all]
  apply Finset.sum_congr rfl
  intro j hj
  exact finite_sum_restrict p _ <| by
    simp_all

section
variable (D : EisIdeal) (cols : n → EisIdeal)

section
variable (a : n → ℂ) (d : Eis) (j : {j // D ∣ cols j})

def quotientColumn : EisIdeal := idealQuotient D <| cols j.val

def quotientCoefficient : ℂ :=
  cubicRow (quotientColumn D cols j) d * a j.val

end

lemma quotientColumn_injective
    (hc : Function.Injective cols) : Function.Injective <| quotientColumn D cols := fun j k he => Subtype.ext <| hc <| idealQuotient_injective_on D j.property k.property he

variable (hc : ∀ j, Admissible <| cols j) (N : ℝ)
  (hcols : ∀ j, N/2 ≤ 𝒩 (cols j) ∧ 𝒩 (cols j) ≤ N)
  (j : {j // D ∣ cols j})
include hc

lemma quotientColumn_admissible :
    Admissible <| quotientColumn D cols j := cubic_admissible_quotient (hc j.val) j.property

include hcols in
lemma cubic_quotient_in_shell :
    N / 𝒩 D/2 ≤ 𝒩 (quotientColumn D cols j) ∧
      𝒩 (quotientColumn D cols j) ≤ N / 𝒩 D := by
  have hD0 := ne_zero_of_dvd_ne_zero (primaryGenerator_ne_zero_ideal _ (hc j.val).2) j.property
  have hDN : 0 < 𝒩 D := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD0
  have he : 𝒩 (quotientColumn D cols j) * 𝒩 D =
      𝒩 (cols j.val) := by
    rw [mul_comm, ← Nat.cast_mul, ← map_mul, quotientColumn, idealQuotient_mul j.property]
  refine ⟨?_, idealQuotient_norm_le hD0 j.property N (hcols j.val).2⟩
  have hh : N/2 / 𝒩 D ≤ 𝒩 (quotientColumn D cols j) := by
    apply div_le_iff₀ hDN |>.mpr
    rw [he]
    exact hcols j.val |>.1
  convert hh using 1; ring

end

variable [Fintype n] (D : EisIdeal) (cols : n → EisIdeal) (a : n → ℂ) (d : Eis)

lemma compact_descendant_restrict (W : 𝒮ℂ) (M : ℝ) :
    cubicSmoothedCoprime (fun j => totalQuotient D <| cols j)
      (descendedCoefficient D cols a d) W M =
    cubicSmoothedCoprime (quotientColumn D cols) (quotientCoefficient D cols a d) W M := by
  rw [cubicSmoothedCoprime_restrict _ _ (D ∣ cols ·) <| by
    intro j hj
    simp only [descendedCoefficient, ite_eq_right hj, mul_zero]]
  have hc : (fun j : {j // D ∣ cols j} => totalQuotient D <| cols j.val) = quotientColumn D cols := by
    funext j
    simp only [totalQuotient, ite_eq_left j.property, quotientColumn]
  have ha : (descendedCoefficient D cols a d ·.val) =
      quotientCoefficient D cols a d := by
    funext j
    simp only [descendedCoefficient, totalQuotient, ite_eq_left j.property, quotientCoefficient, quotientColumn]
  rw [hc, ha]

lemma quotientCoefficient_energy :
    (∑ j : {j // D ∣ cols j}, ‖quotientCoefficient D cols a d j‖^2) =
      ∑ j, ‖descendedCoefficient D cols a d j‖^2 := by
  rw [finite_sum_restrict (D ∣ cols ·) _ <| by
    intro j hj
    simp only [descendedCoefficient, ite_eq_right hj, mul_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [quotientCoefficient, quotientColumn, descendedCoefficient, totalQuotient, ite_eq_left j.property]

end OAI.SevenEighths.CubicSieve
