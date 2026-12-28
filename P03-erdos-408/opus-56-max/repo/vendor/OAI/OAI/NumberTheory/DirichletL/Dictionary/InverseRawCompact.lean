module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawEnergy
public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionErrorMass

public section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseRawCompact

open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseMoment FourierBridge HeckePrimeAnnular CenteredMomentOriginalReflectionErrorMass CenteredMomentCounting ActualEisensteinCubic

local notation "O" => HeckeFamily.O

section
variable (χ : Character) (W : ℝ→ℂ)

lemma inverse_polynomial_all_ideals (D freq) :
    polynomial χ true W D 0 freq =
      D ^(-(1/2:ℂ))*∑'I:Ideal O,coefficient χ true I*annularWeight W D 0 freq I := by
  unfold polynomial
  congr 1
  simpa only [summand,HeckeDyadic.norm,annularWeight,mul_assoc] using by
      apply tsum_subtype_eq_of_support_subset (s:={I:Ideal O|I≠0})
        (f:=fun I=>coefficient χ true I*annularWeight W D 0 freq I)
      intro I hI hz
      subst I
      exact hI (by simp only [coefficient_zero,zero_mul])

theorem inverse_polynomial_bound (b B D freq)
    (hB : 0≤B) (hD : 0<D) (hW : ∀x,‖W x‖≤B)
    (hs : Function.support W⊆Set.Iic b) :
    ‖polynomial χ true W D 0 freq‖≤ 128*max 1 b*B *Real.sqrt D := by
  rw [inverse_polynomial_all_ideals]
  apply normalized_linear_bound D _ hD
  have hh:=norm_tsum_ideal_ball (fun I:Ideal O=>coefficient χ true I*annularWeight W D 0 freq I)
    (max 1 b*D) B (by positivity) hB (by
      change coefficient χ true (0:Ideal O)*_ = 0
      rw [coefficient_zero,zero_mul])
    (by
      intro I
      by_cases hI:I=0
      · subst I
        simpa only [coefficient_zero,zero_mul,norm_zero] using hB
      rw [norm_mul,annularWeight_zero_norm W D freq hD I hI]
      exact (mul_le_mul (coefficient_norm_le χ true I) (hW _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul B))
    (by
      intro I hne
      exact ((div_le_iff₀ hD).mp (hs (by
          intro hz
          exact hne (by simp only [annularWeight,hz,zero_mul,mul_zero])))).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 b) hD.le))
  linarith

end

lemma childLogTest_norm (W) (s x) :
    ‖childLogTest W s x‖=‖W x‖ := by
  simp only [childLogTest,norm_mul,logPhase_norm,mul_one]

lemma scale_le_rows (c H D : ℝ) (hc : 0≤c) (hH : 1≤H)
    (_hD : 0<D) (hDH : D^(1+c)≤H) : D≤H := by
  by_cases hD1:D≤1
  · exact hD1.trans hH
  · calc
      D=_ := (Real.rpow_one D).symm
      _≤_ := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hD1) (by linarith)
      _≤H := hDH

theorem rawMoment_of_large_rows_ge_one (W : SchwartzMap ℝ ℂ) (a b) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) (H0) (hH0 : 1≤H0) :
    ∃C0,0<C0 ∧ ∀ data c κ C J,
      0≤c → 0≤κ → 0≤C →
      (∀ s H D,H0≤H → 1≤D → D^(1+c)≤H →
        ∀rows,
          (∀v∈rows,((Ideal.span {v.val}).absNorm:ℝ)≤H) →
          ∑v∈rows,‖polynomial (data.character v) true (childLogTest W s) D 0 0‖^2 ≤
            C*(1+‖s‖)^(2*J) *H*(H*max 1 D)^κ) →
      ∀s,RawMoment data (childLogTest W s) c κ ((C+C0)*(1+‖s‖)^(2*J)) := by
  obtain ⟨K,hK,hbound⟩:=show ∃K:ℝ,0<K ∧ ∀(χ:NonzeroElement→Character) (rows:Finset NonzeroElement) (s H D:ℝ),1≤H → 0<D → (∀v∈rows,((Ideal.span {v.val}).absNorm:ℝ)≤H) → ∑v∈rows,‖polynomial (χ v) true (childLogTest W s) D 0 0‖^2 ≤K*H*D by
      obtain ⟨A,hA,hbound⟩:=show ∃A:ℝ,0<A ∧ ∀(χ:Character) (s D:ℝ),0<D → ‖polynomial χ true (childLogTest W s) D 0 0‖≤A*Real.sqrt D by
          obtain ⟨B,hB,hbound⟩:=show ∃B:ℝ,0<B ∧ ∀x,‖W x‖≤B by
              obtain ⟨B,hB,hbound⟩:=fixed_profile_norm_bound W W.continuous a b 0 0 ha
              refine ⟨B,hB,?_⟩
              intro x
              by_cases hx:W x=0
              · simpa only [hx,norm_zero] using hB.le
              · simpa using hbound 0 (by simp) x (hs hx)
          refine ⟨128*max 1 b*B,by positivity,?_⟩
          intro χ s D hD
          apply inverse_polynomial_bound χ (childLogTest W s) b B D 0 hB.le hD
          · intro x
            simpa only [childLogTest_norm] using hbound x
          · intro x hx
            exact (hs (by
                intro hz
                exact hx (by simp only [childLogTest,hz,zero_mul]))).2
      refine ⟨128*A^2,by positivity,?_⟩
      intro χ rows s H D hH hD hrows
      calc
        _≤∑v∈rows,A^2*D := by
          apply Finset.sum_le_sum
          intro v _
          have hh:=pow_le_pow_left₀ (norm_nonneg _) (hbound (χ v) s D hD) 2
          grind
        _=rows.card*(A^2*D) := by simp
        _≤_ := mul_le_mul_of_nonneg_right
          (show (rows.card:ℝ)≤128*H by
              have hh:=DescentFiberCost.finite_element_count_real (rows.image Subtype.val) H hH (by
                intro z hz
                obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
                rw [eisEmbedding_norm_sq_eq_absNorm_span]
                grind)
              rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hh) (by positivity)
        _= 128*A^2 *H*D := by ring
  refine ⟨K*H0,by positivity,?_⟩
  intro data c κ C J hc hκ hC hlarge s H D hH hD hDH rows hrows
  have hsmall (hDH0:D≤H0) :
      ∑v∈rows,‖polynomial (data.character v) true (childLogTest W s) D 0 0‖^2 ≤
        (C+K*H0)*(1+‖s‖)^(2*J) *H*(H*max 1 D)^κ := by
    calc
      _≤K*H*D := hbound data.character rows s H D hH hD hrows
      _≤K*H*H0 := mul_le_mul_of_nonneg_left hDH0 (by positivity)
      _= K*H0 *H := by ring
      _≤_ := by
          calc
            _≤(C+ K*H0)*H := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _≤_ := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))) (by positivity)
            _≤_ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hH.trans
                  (le_mul_of_one_le_right (by positivity) (le_max_left _ _))) hκ)
  by_cases hHH0:H≤H0
  · grind [scale_le_rows]
  by_cases hD1:D≤1
  · grind
  · apply (hlarge s H D (le_of_not_ge hHH0) (le_of_not_ge hD1) hDH rows hrows).trans
    gcongr
    nlinarith
