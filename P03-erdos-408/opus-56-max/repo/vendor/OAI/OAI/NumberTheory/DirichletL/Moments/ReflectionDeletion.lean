module

public import OAI.NumberTheory.DirichletL.Moments.ComparisonReflection
public import OAI.NumberTheory.DirichletL.Hecke.ModulusRefinement

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentReflectionDeletion

open HeckeFamily CenteredMomentComparisonReflection UniqueFactorizationMonoid IdealMobiusDivisorSum EisensteinSchwartzPoisson ConcreteTraceCRT

local notation "O" => HeckeFamily.O

local notation "NI" => UnrestrictedIdealReindex.NonzeroIdeal

section
variable (I : NI)

def norm : ℝ := I.val.absNorm

lemma norm_pos : 0 < norm I := CompletedGauss.nonzeroIdeal_norm_pos I

end

def outside (S : Finset (Ideal O)) (I)  := ∀ P ∈ S, ¬ P ∣ I

abbrev SmoothIdeal (S : Finset (Ideal O)) := {I : NI // primeSupport I.val ⊆ S}

abbrev OutsideIdeal (S) := {I : NI // outside S I.val}

section
variable (S : Finset (Ideal O))

section
variable (I : Ideal O)

def extract  :=
  ((normalizedFactors I).filter (· ∈ S)).prod

def residual  :=
  ((normalizedFactors I).filter (· ∉ S)).prod

lemma extract_factors :
    normalizedFactors (extract S I) = (normalizedFactors I).filter (· ∈ S) :=
  normalizedFactors_prod_eq_self_of_subset
    (fun _ h => (Multiset.mem_filter.mp h).1)

lemma residual_factors :
    normalizedFactors (residual S I) = (normalizedFactors I).filter (· ∉ S) :=
  normalizedFactors_prod_eq_self_of_subset
    (fun _ h => (Multiset.mem_filter.mp h).1)

lemma extract_ne_zero : extract S I ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors
    (fun _ h => (Multiset.mem_filter.mp h).1)

lemma residual_ne_zero : residual S I ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors
    (fun _ h => (Multiset.mem_filter.mp h).1)

lemma extract_smooth :
    primeSupport (extract S I) ⊆ S := by
  intro P hP
  exact (show P ∈ normalizedFactors I ∧ P ∈ S by simpa only [primeSupport, extract_factors, Multiset.mem_toFinset, Multiset.mem_filter] using hP).2

end

section
variable (hS : ∀ P ∈ S, Prime P)
include hS

lemma outside_iff_factors (I : NI) :
    outside S I.val ↔ ∀ P ∈ normalizedFactors I.val, P ∉ S := by
  constructor
  · intro h P hP hPS
    exact h P hPS (dvd_of_mem_normalizedFactors hP)
  · intro h P hPS hd
    exact h P ((mem_normalizedFactors_iff I.property).mpr ⟨hS P hPS, hd⟩) hPS

lemma residual_outside (I) :
    outside S (residual S I) := by
  rw [outside_iff_factors S hS ⟨_, residual_ne_zero S I⟩, residual_factors]
  simp

end

def splitEquiv (hS : ∀ P ∈ S, Prime P) :
    NI ≃ SmoothIdeal S × OutsideIdeal S where
  toFun I := (⟨⟨extract S I.val, extract_ne_zero S I.val⟩, extract_smooth S I.val⟩,
    ⟨⟨residual S I.val, residual_ne_zero S I.val⟩, residual_outside S hS I.val⟩)
  invFun p := ⟨p.1.val.val * p.2.val.val, mul_ne_zero p.1.val.property p.2.val.property⟩
  left_inv I := Subtype.ext (show extract S I.val * residual S I.val = I.val by
      rw [extract, residual, ← Multiset.prod_add, Multiset.filter_add_not]
      exact Ideal.prod_normalizedFactors_eq_self I.property)
  right_inv p := by
    obtain ⟨hd, hj⟩ := show extract S (p.1.val.val * p.2.val.val) = p.1.val.val ∧ residual S (p.1.val.val * p.2.val.val) = p.2.val.val by
        simp only [extract, residual, normalizedFactors_mul p.1.val.property p.2.val.property,
          Multiset.filter_add, show (normalizedFactors p.1.val.val).filter (· ∈ S) = normalizedFactors p.1.val.val from Multiset.filter_eq_self.mpr (fun P hP => p.1.property (Multiset.mem_toFinset.mpr hP)), show (normalizedFactors p.2.val.val).filter (· ∈ S) = 0 by
              apply Multiset.filter_eq_nil.mpr
              grind [outside_iff_factors], show (normalizedFactors p.1.val.val).filter (· ∉ S) = 0 by
              apply Multiset.filter_eq_nil.mpr
              intro P hP
              exact not_not.mpr (p.1.property (Multiset.mem_toFinset.mpr hP)), Multiset.filter_eq_self.mpr ((outside_iff_factors S hS p.2.val).mp p.2.property), add_zero, zero_add,
          Ideal.prod_normalizedFactors_eq_self p.1.val.property,
          Ideal.prod_normalizedFactors_eq_self p.2.val.property, and_self]
    grind

end

lemma deleted_coefficient (η) (S)
    (hS : ∀ P ∈ S, Prime P) (I : NI) :
    idealCoeff (η.excludePrimes S hS) I.val =
      if outside S I.val then idealCoeff η I.val else 0 := by
  rw [idealCoeff_excludePrimes, show outside S I.val ↔ ∀ P ∈ S, IsCoprime I.val P by
      have he (P : Ideal O) (hP : Prime P) : primeSupport P = {P} := by
        simp only [primeSupport]
        have hf : normalizedFactors P = {P} := by
          simpa using normalizedFactors_prod_of_prime (m := ({P} : Multiset (Ideal O)))
            (by intro Q hQ; simpa only [Multiset.mem_singleton.mp hQ] using hP)
        simp [hf]
      simp only [outside]
      apply forall_congr'
      intro P
      apply forall_congr'
      intro hP
      rw [← IdealCoprimeSieveOperator.primeSupport_disjoint_iff I.property (hS P hP).ne_zero,
        he P (hS P hP), Finset.disjoint_singleton_right]
      simp only [primeSupport, Multiset.mem_toFinset,
        mem_normalizedFactors_iff I.property, hS P hP, true_and]]
  simp

def DecayTwo (F : ℝ → ℂ)  := ∃ C, 0 ≤ C ∧ ∀ x, 0 < x → x^2 * ‖F x‖ ≤ C

section
variable (W : 𝓢(ℝ,ℂ))

lemma schwartz_decayTwo : DecayTwo W := by
  refine ⟨SchwartzMap.seminorm ℝ 2 0 W, apply_nonneg _ _, ?_⟩
  intro x hx
  simpa  using
    SchwartzMap.norm_pow_mul_le_seminorm ℝ W 2 x

lemma reflected_decayTwo : DecayTwo (paperRadialFourier W) := by
  obtain ⟨s,C,hC,hb⟩ := paperRadialFourier_source_weighted_bound 2
  refine ⟨C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W, by positivity, ?_⟩
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by nlinarith)
    (norm_nonneg _)).trans (hb W x hx.le)

end

lemma inverse_norm_sq_summable : Summable (fun I => (norm I ^ 2)⁻¹) := by
  convert CompletedGauss.nonzeroIdeal_norm_rpow_summable 2 (by norm_num) using 1
  funext I
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rfl

lemma radial_summable_norm (F) (hF : DecayTwo F) (X) (hX : 0 < X) :
    Summable (fun I => ‖F (norm I / X)‖) := by
  obtain ⟨C,hC,hb⟩ := hF
  apply (inverse_norm_sq_summable.mul_left (C*X^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro I
  have hx := div_pos (norm_pos I) hX
  have h : ‖F (norm I / X)‖ ≤ C / (norm I / X)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hx)).mpr (by grind)
  exact h.trans_eq (by field_simp)

section
variable (η : Character)

lemma plain_summable (F) (hF : DecayTwo F) (X) (hX : 0<X) :
    Summable (fun I => idealCoeff η I.val * F (norm I / X)) := by
  apply Summable.of_norm
  apply (radial_summable_norm F hF X hX).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro I
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η I.val)

section
variable (S : Finset (Ideal O))

lemma restricted_pair_summable
    (F) (hF : DecayTwo F) (X) (hX : 0 < X) :
    Summable (fun p : SmoothIdeal S × OutsideIdeal S =>
      idealCoeff η (p.1.val.val * p.2.val.val) * F (norm p.1.val * norm p.2.val / X)) := by
  apply ((show Summable (fun p : NI × NI => ‖F (norm p.1 * norm p.2 / X)‖) by
      obtain ⟨C,hC,hb⟩ := hF
      apply ((inverse_norm_sq_summable.mul_of_nonneg inverse_norm_sq_summable
            (fun I => by positivity) (fun I => by positivity)).mul_left (C*X^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro p
      have hx := div_pos (mul_pos (norm_pos p.1) (norm_pos p.2)) hX
      have h : ‖F (norm p.1 * norm p.2 / X)‖ ≤ C / (norm p.1 * norm p.2 / X)^2 :=
        (le_div_iff₀ (sq_pos_of_pos hx)).mpr (by grind)
      exact h.trans_eq (by field_simp)).comp_injective (show Function.Injective (fun p : SmoothIdeal S × OutsideIdeal S => (p.1.val,p.2.val)) by
      intro p q h
      grind)).of_norm_bounded
  intro p
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η _)

section
variable (hS : ∀ P ∈ S, Prime P) (F : ℝ → ℂ) (X : ℝ)

lemma outside_plain_tsum :
    ∑' I : OutsideIdeal S, idealCoeff η I.val.val * F (norm I.val / X) =
      ∑' I : NI, idealCoeff (η.excludePrimes S hS) I.val * F (norm I / X) := by
  have he := tsum_subtype {I : NI | outside S I.val}
    (fun I => idealCoeff η I.val * F (norm I / X))
  change ∑' I : OutsideIdeal S, idealCoeff η I.val.val * F _ = _ at he
  rw [he]
  apply tsum_congr
  intro I
  rw [deleted_coefficient]
  by_cases hI : outside S I.val <;> simp [Set.indicator, hI]

lemma restoration_inner (D : SmoothIdeal S) :
    ∑' J : OutsideIdeal S, idealCoeff η (D.val.val * J.val.val) *
      F (norm D.val * norm J.val / X) =
    idealCoeff η D.val.val *
      ∑' I : NI, idealCoeff (η.excludePrimes S hS) I.val * F (norm I / (X / norm D.val)) := by
  rw [← outside_plain_tsum η S hS F, ← tsum_mul_left]
  grind

end

end

end

lemma normalization_factor (X N) (hX : 0<X) (hN : 0<N) :
    (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt (X/N) : ℂ)⁻¹ = (Real.sqrt X : ℂ)⁻¹ := by
  rw [Real.sqrt_div hX.le, Complex.ofReal_div]
  have hn : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne'
  field_simp

section
variable (η : Character) (S : Finset (Ideal O))

section
variable (hS : ∀ P ∈ S, Prime P) (F : ℝ → ℂ)

lemma normalized_restoration_term (X) (hX : 0<X) (D : SmoothIdeal S) :
    idealCoeff η D.val.val / (Real.sqrt (norm D.val) : ℂ) *
      HeckeDyadic.polynomial (η.excludePrimes S hS) false F (X / norm D.val) 0 0 =
    (Real.sqrt X : ℂ)⁻¹ * (idealCoeff η D.val.val *
      ∑' I : NI, idealCoeff (η.excludePrimes S hS) I.val * F (norm I / (X / norm D.val))) := by
  rw [polynomial_plain _ _ _ (div_pos hX (norm_pos D.val))]
  change idealCoeff η D.val.val / (Real.sqrt (norm D.val) : ℂ) *
    ((Real.sqrt (X / norm D.val) : ℂ)⁻¹ *
    ∑' I : NI, idealCoeff (η.excludePrimes S hS) I.val * F (norm I / (X / norm D.val))) = _
  grind [normalization_factor, norm_pos]

theorem normalized_restoration (hF : DecayTwo F) (X) (hX : 0<X) :
    Summable (fun D : SmoothIdeal S => idealCoeff η D.val.val / Real.sqrt (norm D.val) *
      HeckeDyadic.polynomial (η.excludePrimes S hS) false F (X / norm D.val) 0 0) ∧
    HeckeDyadic.polynomial η false F X 0 0 =
      ∑' D : SmoothIdeal S, idealCoeff η D.val.val / Real.sqrt (norm D.val) *
        HeckeDyadic.polynomial (η.excludePrimes S hS) false F (X / norm D.val) 0 0 := by
  constructor
  · apply (((restricted_pair_summable η S F hF X hX).prod.congr
      (restoration_inner η S hS F X)).mul_left (Real.sqrt X : ℂ)⁻¹).congr
    intro D
    exact (normalized_restoration_term η S hS F X hX D).symm
  · rw [polynomial_plain _ _ _ hX]
    change (Real.sqrt X : ℂ)⁻¹ * ∑' I : NI, idealCoeff η I.val * F (norm I / X) = _
    rw [show ∑' I : NI, idealCoeff η I.val * F (norm I / X) = ∑' D : SmoothIdeal S, idealCoeff η D.val.val * ∑' I : NI, idealCoeff (η.excludePrimes S hS) I.val * F (norm I / (X / norm D.val)) by
        have he := (splitEquiv S hS).symm.tsum_eq
          (fun I : NI => idealCoeff η I.val * F (norm I / X))
        have hp := (restricted_pair_summable η S F hF X hX).tsum_prod
        have hpoint (p : SmoothIdeal S × OutsideIdeal S) :
            norm ((splitEquiv S hS).symm p) = norm p.1.val * norm p.2.val := by
          change (Ideal.absNorm (p.1.val.val * p.2.val.val) : ℝ) = _
          rw [map_mul, Nat.cast_mul]
          rfl
        simp only [hpoint] at he
        rw [← he]
        change ∑' p : SmoothIdeal S × OutsideIdeal S,
          idealCoeff η (p.1.val.val * p.2.val.val) * F _ = _
        rw [hp]
        exact tsum_congr (restoration_inner η S hS F X), ← tsum_mul_left]
    apply tsum_congr
    intro D
    exact (normalized_restoration_term η S hS F X hX D).symm

end

def outsideSum (F : ℝ → ℂ) (X)  :=
  ∑' I : NI, (if outside S I.val then idealCoeff η I.val else 0) * F (norm I / X)

end

section
variable (S : Finset (Ideal O))

lemma outside_mul_prime (hS : ∀ Q ∈ S, Prime Q)
    (P) (hP : Prime P) (hPS : P ∉ S) (I) :
    outside S (P*I) ↔ outside S I := by
  have hn (Q : Ideal O) (hQ : Q ∈ S) : ¬ Q ∣ P := by
    intro hd
    have he : Q = P := associated_iff_eq.mp (((hS Q hQ).dvd_prime_iff_associated hP).mp hd)
    grind
  simp only [outside]
  apply forall_congr'
  intro Q
  apply forall_congr'
  intro hQ
  rw [(hS Q hQ).dvd_mul, not_or, and_iff_right (hn Q hQ)]

section
variable (hS : ∀ P ∈ S, Prime P)
include hS

lemma subset_product_nonzero :
    ∏ P ∈ S, P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun P hP => (hS P hP).ne_zero)

lemma subset_product_norm_pos :
    0 < (Ideal.absNorm (∏ P ∈ S, P) : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (subset_product_nonzero S hS))

end

end

section
variable (η : Character)

theorem finite_deletion_plain (S)
    (hS : ∀ P ∈ S, Prime P) (F) (hF : DecayTwo F) (X) (hX : 0<X) :
    outsideSum η S F X = ∑ D ∈ S.powerset, (-1)^D.card * idealCoeff η (∏ P ∈ D, P) *
      ∑' I : NI, idealCoeff η I.val * F (norm I / (X / Ideal.absNorm (∏ P ∈ D, P))) := by
  induction S using Finset.induction_on generalizing X with
  | empty => simp [outsideSum, outside]
  | @insert P S hPS ih =>
    have hP := hS P (Finset.mem_insert_self _ _)
    have hSS : ∀ Q ∈ S, Prime Q := by grind
    rw [show outsideSum η (insert P S) F X = outsideSum η S F X - idealCoeff η P * outsideSum η S F (X / (P.absNorm : ℝ)) by
        have hs := show Summable (fun I : NI => (if outside S I.val then idealCoeff η I.val else 0) * F (norm I / X)) by
            apply (radial_summable_norm F hF X hX).of_norm_bounded
            intro I
            split_ifs
            · rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η I.val)
            · simp
        rw [← show (∑' I : NI, if P ∣ I.val then (if outside S I.val then idealCoeff η I.val else 0) * F (norm I / X) else 0) = idealCoeff η P * outsideSum η S F (X / (P.absNorm : ℝ)) by
            let f : NI → ℂ := fun I => if P ∣ I.val then
              (if outside S I.val then idealCoeff η I.val else 0) * F (norm I / X) else 0
            let g : NI → ℂ := fun I => idealCoeff η P *
              ((if outside S I.val then idealCoeff η I.val else 0) * F (norm I / (X / P.absNorm)))
            let e : NI → NI := fun I => ⟨P*I.val, mul_ne_zero hP.ne_zero I.property⟩
            have he (I : NI) : f (e I) = g I := by
              have hn : norm (e I) = P.absNorm * norm I := by
                simp only [norm, e, map_mul, Nat.cast_mul]
              simp only [f, e, dvd_mul_right, ite_true, outside_mul_prime S hSS P hP hPS,
                map_mul, g]
              grind
            change ∑' I, f I = _
            rw [show ∑' I, f I = ∑' I, g I by
                apply tsum_eq_tsum_of_ne_zero_bij (fun I => e I.val)
                · exact (show Function.Injective e by
                    intro I J hij
                    exact Subtype.ext (mul_left_cancel₀ hP.ne_zero (congrArg Subtype.val hij))).comp Subtype.val_injective
                · intro I hI
                  obtain ⟨J,hJ⟩ := show P ∣ I.val by
                      by_contra hn
                      exact hI (by grind)
                  have hj : J ≠ 0 := by grind
                  have hei : e ⟨J,hj⟩ = I := Subtype.ext hJ.symm
                  exact ⟨⟨⟨J,hj⟩,show g _ ≠ 0 by
                      rwa [← he, hei]⟩,hei⟩
                grind, tsum_mul_left]
            rfl]
        simp only [outsideSum]
        rw [← hs.tsum_sub (by exact hs.indicator {I : NI | P ∣ I.val})]
        apply tsum_congr
        intro I
        have hi : outside (insert P S) I.val = (¬ P ∣ I.val ∧ outside S I.val) := by
          simp [outside, Finset.mem_insert]
        grind,
      ih hSS X hX, ih hSS _ (div_pos hX (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero))),
      Finset.sum_powerset_insert hPS, Finset.mul_sum, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro D hD
    have hPD : P ∉ D := by grind
    rw [Finset.card_insert_of_notMem hPD, Finset.prod_insert hPD, map_mul,
      map_mul, Nat.cast_mul, pow_succ]
    grind

lemma normalized_dilation_term (F) (X)
    (hX : 0<X) (D) :
    idealCoeff η D.val / Real.sqrt (norm D) *
      HeckeDyadic.polynomial η false F (X / norm D) 0 0 =
    (Real.sqrt X : ℂ)⁻¹ * (idealCoeff η D.val *
      ∑' I : NI, idealCoeff η I.val * F (norm I / (X / norm D))) := by
  rw [polynomial_plain _ _ _ (div_pos hX (norm_pos D))]
  change idealCoeff η D.val / (Real.sqrt (norm D) : ℂ) *
    ((Real.sqrt (X / norm D) : ℂ)⁻¹ *
      ∑' I : NI, idealCoeff η I.val * F (norm I / (X / norm D))) = _
  grind [normalization_factor, norm_pos]

end

lemma subset_product_moebius (D : Finset (Ideal O)) (hD : ∀ P ∈ D, Prime P) :
    moebius (∏ P ∈ D,P) = (-1 : ℂ)^D.card := by
  have hf : normalizedFactors (∏ P ∈ D,P) = D.val := by
    simpa using normalizedFactors_prod_of_prime (m := D.val) hD
  rw [(show Squarefree (∏ P ∈ D,P) by
      rw [squarefree_iff_nodup_normalizedFactors (subset_product_nonzero D hD), hf]
      exact D.nodup).moebius_eq, factors_eq_normalizedFactors, hf]
  simp

theorem normalized_finite_deletion_moebius (η) (S)
    (hS : ∀ P ∈ S, Prime P) (F) (hF : DecayTwo F) (X) (hX : 0<X) :
    HeckeDyadic.polynomial (η.excludePrimes S hS) false F X 0 0 =
      ∑ D ∈ S.powerset, moebius (∏ P ∈ D,P) *
        (idealCoeff η (∏ P ∈ D,P) / Real.sqrt (Ideal.absNorm (∏ P ∈ D,P))) *
        HeckeDyadic.polynomial η false F (X / Ideal.absNorm (∏ P ∈ D,P)) 0 0 := by
  rw [show HeckeDyadic.polynomial (η.excludePrimes S hS) false F X 0 0 = ∑ D ∈ S.powerset, (-1 : ℂ)^D.card * (idealCoeff η (∏ P ∈ D,P) / (Real.sqrt (Ideal.absNorm (∏ P ∈ D,P) : ℝ) : ℂ)) * HeckeDyadic.polynomial η false F (X / (Ideal.absNorm (∏ P ∈ D,P) : ℝ)) 0 0 by
      rw [polynomial_plain _ _ _ hX, show ∑' I : NI, idealCoeff (η.excludePrimes S hS) I.val * F _ = outsideSum η S F X by
          apply tsum_congr
          intro I
          rw [deleted_coefficient]
          rfl, finite_deletion_plain η S hS F hF X hX, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      have ht := normalized_dilation_term η F X hX ⟨∏P∈D,P, subset_product_nonzero D (by grind)⟩
      dsimp only [norm] at ht
      dsimp only [norm]
      grind]
  apply Finset.sum_congr rfl
  grind [subset_product_moebius]

section
variable (η ηi : Character) (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P)

section
variable (F : ℝ → ℂ) (X Q : ℝ) (D : Finset (Ideal O)) (H : SmoothIdeal S)

def reflectedTerm  :=
  moebius (∏ P ∈ D,P) * idealCoeff η (∏ P ∈ D,P) * idealCoeff ηi H.val.val /
    Real.sqrt (Ideal.absNorm (∏ P ∈ D,P) * norm H.val) *
    HeckeDyadic.polynomial (ηi.excludePrimes S hS) false F
      (Q * Ideal.absNorm (∏ P ∈ D,P) / (X * norm H.val)) 0 0

lemma reflectedTerm_eq :
    reflectedTerm η ηi S hS F X Q D H =
      moebius (∏ P ∈ D,P) *
        (idealCoeff η (∏ P ∈ D,P) / Real.sqrt (Ideal.absNorm (∏ P ∈ D,P))) *
      (idealCoeff ηi H.val.val / Real.sqrt (norm H.val) *
        HeckeDyadic.polynomial (ηi.excludePrimes S hS) false F
          (Q / (X / Ideal.absNorm (∏ P ∈ D,P)) / norm H.val) 0 0) := by
  unfold reflectedTerm
  rw [show Q * Ideal.absNorm (∏ P ∈ D,P) / (X * norm H.val) = Q / (X / Ideal.absNorm (∏ P ∈ D,P)) / norm H.val by grind, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  ring

end

theorem deletion_reflection (W F) (hW : DecayTwo W) (hF : DecayTwo F)
    (G) (Q) (hQ : 0<Q)
    (hreflect : ∀ Y, 0<Y → HeckeDyadic.polynomial η false W Y 0 0 =
      G * HeckeDyadic.polynomial ηi false F (Q/Y) 0 0)
    (X) (hX : 0<X) :
    (∀ D ∈ S.powerset, Summable (reflectedTerm η ηi S hS F X Q D)) ∧
    HeckeDyadic.polynomial (η.excludePrimes S hS) false W X 0 0 =
      G * ∑ D ∈ S.powerset, ∑' H : SmoothIdeal S, reflectedTerm η ηi S hS F X Q D H := by
  have hnorm (D : Finset (Ideal O)) (hD : D ∈ S.powerset) :
      0 < (Ideal.absNorm (∏ P ∈ D,P) : ℝ) :=
    by grind [subset_product_norm_pos]
  constructor
  · intro D hD
    exact (((normalized_restoration ηi S hS F hF (Q/(X/(Ideal.absNorm (∏ P ∈ D,P) : ℝ)))
          (div_pos hQ (div_pos hX (hnorm D hD)))).1).mul_left ((moebius (∏ P ∈ D,P) : ℂ) *
      (idealCoeff η (∏ P ∈ D,P) / (Real.sqrt (Ideal.absNorm (∏ P ∈ D,P) : ℝ) : ℂ)))).congr
      (fun H => (reflectedTerm_eq η ηi S hS F X Q D H).symm)
  · rw [normalized_finite_deletion_moebius η S hS W hW X hX, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    rw [hreflect _ (div_pos hX (hnorm D hD)),
      (normalized_restoration ηi S hS F hF (Q/(X/(Ideal.absNorm (∏ P ∈ D,P) : ℝ)))
        (div_pos hQ (div_pos hX (hnorm D hD)))).2, mul_left_comm]
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr
    intro H
    rw [reflectedTerm_eq]

end

theorem primitive_deleted_reflection (c) [NeZero c]
    (χ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk (Ideal.span {c}) u.val) = 1)
    (hp : FiniteFourier.IsPrimitiveOnIdeals χ) (hχ : χ ≠ 1)
    (S) (hS : ∀ P ∈ S, Prime P)
    (W : 𝓢(ℝ,ℂ)) (X) (hX : 0<X) :
    let η := HeckePrimitive.character c χ hu
    let ηi := HeckePrimitive.character c χ⁻¹ (HeckePrimitive.inverse_unit_trivial c χ hu)
    let Q := ‖eisEmbedding c‖^2
    (∀ D ∈ S.powerset, Summable (reflectedTerm η ηi S hS (paperRadialFourier W) X Q D)) ∧
    HeckeDyadic.polynomial (η.excludePrimes S hS) false W X 0 0 =
      TraceCharacter.normalizedGauss c χ *
        ∑ D ∈ S.powerset, ∑' H : SmoothIdeal S,
          reflectedTerm η ηi S hS (paperRadialFourier W) X Q D H := by
  dsimp only
  apply deletion_reflection _ _ S hS W _
    (schwartz_decayTwo W) (reflected_decayTwo W) _ _ _
    (fun Y hY => primitive_normalized_reflection c χ hu hp hχ W Y hY) X hX
  exact sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero (NeZero.ne c)))
