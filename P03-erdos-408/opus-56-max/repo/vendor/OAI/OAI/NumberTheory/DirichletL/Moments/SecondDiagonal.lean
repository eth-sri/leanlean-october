module

public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy
public import OAI.NumberTheory.DirichletL.IdealCharacter

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondDiagonal

open CenteredMomentCorrelation CenteredMomentCommonSupport CenteredMomentSupportedCorrelation CanonicalQuadraticSieve CompletedGauss

local notation "O" => ActualEisensteinCubic.O

section
variable (u v : O)

theorem full_zero_off_diagonal
    [Fintype (Residue u)] [Fintype (Residue v)]
    (χ : MulChar (Residue u) ℂ) (ψ : MulChar (Residue v) ℂ)
    (hne : Ideal.span {u} ≠ Ideal.span {v}) :
    fullModulusCorrelation u v χ ψ 0 = 0 := by
  unfold fullModulusCorrelation fullCorrelation
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [scaledResidue_congruence]
  split_ifs with hc
  · by_cases hx0 : χ (Ideal.Quotient.mk _ x) = 0
    · grind
    by_cases hy0 : ψ (Ideal.Quotient.mk _ y) = 0
    · grind
    have hvu := (((Ideal.isCoprime_span_singleton_iff y v).mp
          ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (MulChar.apply_ne_zero_iff.mp hy0))).symm).dvd_of_dvd_mul_right (show v ∣ u*y by
        convert dvd_sub (dvd_mul_right v x) ((dvd_mul_left v u).trans hc) using 1
        ring)
    exact False.elim (hne (le_antisymm (Ideal.span_singleton_le_span_singleton.mpr hvu)
      (Ideal.span_singleton_le_span_singleton.mpr ((((Ideal.isCoprime_span_singleton_iff x u).mp
                ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (MulChar.apply_ne_zero_iff.mp hx0))).symm).dvd_of_dvd_mul_right (show u ∣ v*x by
              have he := dvd_add ((dvd_mul_right u v).trans hc) (dvd_mul_right u y)
              convert he using 1
              ring)))))
  · rfl

theorem actual_zero_off_diagonal (hu : Supported (Ideal.span {u}))
    (hv : Supported (Ideal.span {v}))
    (hpu : ConcretePrimeRowBridge.goodLambda^2 ∣ u-1)
    (hpv : ConcretePrimeRowBridge.goodLambda^2 ∣ v-1) (hne : u ≠ v) :
    actualCorrelation u v hu hv 0 = 0 := by
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero u hu)
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero v hv)
  let : Fintype (Residue u) := Fintype.ofFinite _
  let : Fintype (Residue v) := Fintype.ofFinite _
  apply full_zero_off_diagonal u v
  intro he
  apply hne
  rw [← primaryGenerator_span u (supported_element_ne_zero u hu) hpu,
    ← primaryGenerator_span v (supported_element_ne_zero v hv) hpv,he]

end

theorem actual_same_zero_norm_le (u : O) (hu : Supported (Ideal.span {u})) :
    ‖actualCorrelation u u hu hu 0‖ ≤ (Ideal.absNorm (Ideal.span {u}) : ℝ) := by
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero u hu)
  let : Fintype (Residue u) := Fintype.ofFinite _
  simpa only [actualCorrelation,supportedCorrelation,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] using by
      rw [show fullModulusCorrelation u u (supportedModulusCharacter u hu) (supportedModulusCharacter u hu) 0 = ∑ x : Residue u, (supportedModulusCharacter u hu) x*star ((supportedModulusCharacter u hu) x) by
          have hcong (x y : Residue u) :
              scaledResidue u u (u*u) rfl x - scaledResidue u u (u*u) (mul_comm u u) y =
                Ideal.Quotient.mk (Ideal.span {u*u}) 0 ↔ x=y := by
            obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [scaledResidue_congruence,sub_zero,← mul_sub,mul_dvd_mul_iff_left (supported_element_ne_zero u hu)]
            exact Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq.symm
          simp only [fullModulusCorrelation,fullCorrelation,hcong,Finset.sum_ite_eq,Finset.mem_univ,ite_true]]
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ _x : Residue u, 1 := by
          apply Finset.sum_le_sum
          intro x hx
          by_cases hn : (supportedModulusCharacter u hu) x = 0
          · simp only [hn,zero_mul,norm_zero,zero_le_one]
          · rw [MulChar.star_apply',MulChar.inv_apply_eq_inv',mul_inv_cancel₀ hn,norm_one]
        _ = _ := by simp

theorem divisible_ideal_card (S : Finset (Ideal O)) (s) (hs : s ≠ 0)
    (hS : ∀ I ∈ S, I ≠ 0) (hdiv : ∀ I ∈ S, s ∣ I)
    (Y : ℝ) (hY : 0 ≤ Y) (hN : ∀ I ∈ S, (Ideal.absNorm I : ℝ) ≤ Y) :
    (S.card : ℝ) ≤ 128*Y/(Ideal.absNorm s : ℝ) := by
  by_cases hempty : S.Nonempty
  · have hquot (I : Ideal O) (hI : I ∈ S) : idealQuotient s I ≠ 0 :=
      ne_zero_of_dvd_ne_zero (hS I hI) (idealQuotient_dvd (hdiv I hI))
    have hbound (I : Ideal O) (hI : I ∈ S) := idealQuotient_norm_le hs (hdiv I hI) Y (hN I hI)
    obtain ⟨I,hI⟩ := hempty
    have hc := DescentFiberCost.finite_ideal_count_real (S.image (idealQuotient s)) _ (show 1 ≤ Y/(Ideal.absNorm s : ℝ) by
        have hn : (1:ℝ) ≤ Ideal.absNorm (idealQuotient s I) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hquot I hI))
        grind)
      (by intro J hJ; obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ; exact hquot I hI)
      (by intro J hJ; obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ; grind)
    rw [Finset.card_image_of_injOn (fun I hI J hJ he => idealQuotient_injective_on s
      (hdiv I hI) (hdiv J hJ) he)] at hc
    grind
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty,Finset.card_empty,Nat.cast_zero]
    positivity

variable {α : Type*} (S : Finset α) (a : α → O) (ha : ∀ i, Supported (Ideal.span {a i}))

def secondZeroEnergy (c : α → ℂ)  :=
  ∑ i ∈ S, ∑ j ∈ S, c i*star (c j) *
    (actualCorrelation (a i) (a j) (ha i) (ha j) 0 /
      (Real.sqrt (Ideal.absNorm (Ideal.span {a i})) *
       Real.sqrt (Ideal.absNorm (Ideal.span {a j}))))

variable (hp : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ a i-1) (hinj : Set.InjOn a S) (c : α → ℂ)
include hp hinj

theorem secondZeroEnergy_bound :
    ‖secondZeroEnergy S a ha c‖ ≤ ∑ i ∈ S, ‖c i‖^2 := by
  have hroot (i : α) :
      (Real.sqrt (Ideal.absNorm (Ideal.span {a i})) : ℂ)*
       Real.sqrt (Ideal.absNorm (Ideal.span {a i}) : ℝ) =
        Ideal.absNorm (Ideal.span {a i}) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [show secondZeroEnergy S a ha c = ∑ i ∈ S, c i*star (c i) * (actualCorrelation (a i) (a i) (ha i) (ha i) 0 /(Ideal.absNorm (Ideal.span {a i}) : ℂ)) by
      unfold secondZeroEnergy
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · grind
      · intro j hj hji
        have hne : a i ≠ a j := fun he => hji (hinj hi hj he).symm
        grind [actual_zero_off_diagonal]
      grind]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_mul,norm_star,norm_div,Complex.norm_natCast,← pow_two]
  exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (ha i).1))).mpr (actual_same_zero_norm_le _ _))

theorem secondZeroEnergy_divisor_bound (B) (_hB : 0 ≤ B)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ B) (s) (hs : s ≠ 0)
    (hdiv : ∀ i ∈ S, s ∣ Ideal.span {a i}) (Y : ℝ) (hY : 0 ≤ Y)
    (hN : ∀ i ∈ S, (Ideal.absNorm (Ideal.span {a i}) : ℝ) ≤ Y) :
    ‖secondZeroEnergy S a ha c‖ ≤ 128*B^2*Y/(Ideal.absNorm s : ℝ) := by
  calc
    _ ≤ _ := secondZeroEnergy_bound S a ha hp hinj c
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2)
    _ = B^2*S.card := by simp [mul_comm]
    _ ≤ B^2*(128*Y/ Ideal.absNorm s) :=
      mul_le_mul_of_nonneg_left (by
          have hspan : Set.InjOn (fun i => (Ideal.span {a i})) S := by
            intro i hi j hj he
            dsimp only at he
            apply hinj hi hj
            rw [← primaryGenerator_span (a i) (supported_element_ne_zero _ (ha i)) (hp i),
              ← primaryGenerator_span (a j) (supported_element_ne_zero _ (ha j)) (hp j),he]
          have hb := divisible_ideal_card (S.image (fun i => Ideal.span {a i})) s hs
            (by intro I hI; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI; exact (ha i).1)
            (by grind)
            Y hY (by grind)
          grind) (sq_nonneg _)
    _ = _ := by ring
