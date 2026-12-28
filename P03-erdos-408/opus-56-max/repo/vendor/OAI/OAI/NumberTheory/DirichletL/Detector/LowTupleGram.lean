module

public import OAI.NumberTheory.DirichletL.Detector.LowGramIntegrated
public import OAI.NumberTheory.DirichletL.Detector.LowInverseEnergy

@[expose] public noncomputable section

namespace OAI

open scoped ContDiff

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (C : CalibrationData)

def lowGramFactor (X Y δ : ℝ)  :=
  Real.sqrt (lowPhysicalScale C X Y/Y *(1+(Y^2/lowPhysicalScale C X Y)^(1/6:ℝ)+
    (Y^2/lowPhysicalScale C X Y)^2/Y)*Y^δ)

def lowInverseMass (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (X Y : ℝ) (hX : 0<X) (hY : 0<Y) (B : RayRing→O→ℂ)  :=
  ∑σ : RayRing,Real.sqrt (∑m∈lowNumeratorRows a b ha hb (lowPhysicalScale C X Y)
    (lowPhysicalScale_pos C X Y hX hY),‖B σ m‖^2)

end

lemma low_mellin_normalizer_norm (Q) (_hQ : 0<Q) :
    ‖(Real.sqrt Q:ℂ)⁻¹*(1/(2*Real.pi))‖=(Real.sqrt Q)⁻¹/(2*Real.pi) := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _), norm_div,norm_one,norm_mul]
  norm_num [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  ring

theorem compensation_tuple_actual_gram (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hM : 0≤M)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M) :
    ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→
    ∃C : ℝ,0<C ∧ ∀(K : ℕ)(η : HeckeFamily.Character)(slots : Fin K→Finset O)
      (hslots : ∀i x,x∈slots i→x≠0)(J : Finset (Fin K))(W : Fin K→ℝ→ℂ)(P : Fin K→ℝ)
      (X Y T t : ℝ)(hX : 0<X)(hY : 0<Y)(_hT : 0<T),
      (∀a : LowUnselectedTuple slots J,1≤Y/elementNorm (∏i : J,(a i).val))→
      (∀a : LowUnselectedTuple slots J,
        1≤(Y/elementNorm (∏i : J,(a i).val))^2/
          lowPhysicalScale (calibrationForSet S hS) (X/elementNorm (∏i : J,(a i).val))
            (Y/elementNorm (∏i : J,(a i).val)))→
      ‖∑p : ∀i,↥(slots i),compensationSubsetWeight η W P (fun i=>(p i).val) J*
        compensationRowTest η (calibrationForSet S hS) W0 W1 (fun i=>(p i).val) J X Y T t*
          selectedSlotFactor W P (fun i=>(p i).val) J t‖≤
      C*∑a : LowUnselectedTuple slots J,
        ‖lowUnselectedWeight slots J W P a‖*
        ((Real.sqrt (lowPhysicalScale (calibrationForSet S hS)
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))))⁻¹/(2*Real.pi))*
        lowGramFactor (calibrationForSet S hS)
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val)) δ*
        lowInverseMass (calibrationForSet S hS) (a0*a1) (max 1 (b0*b1))
          (mul_pos ha0 ha1) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
          (div_pos hX (lowUnselectedProduct_norm_pos slots hslots J a))
          (div_pos hY (lowUnselectedProduct_norm_pos slots hslots J a))
          (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W P t)
            η S hS (lowSelectedIdeal slots J) T t) := by
  have hW1c : HasCompactSupport W1 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
  intro S hS hbad
  obtain ⟨C,hC,hgram⟩ := lowSeparatedIntegral_actual_gram δ hδ hδ1 a1 b1 M ha1 hab1 hM
    W1 hW1c hW1 hW1s hWM (a0*a1) (max 1 (b0*b1)) (mul_pos ha0 ha1)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) W0 a0 b0 ha0 hW0 hW0s S hS hbad
  refine ⟨C,hC,?_⟩
  intro K η slots hslots J W P X Y T t hX hY hT hYs hPs
  rw [show ∑p : ∀i,↥(slots i),compensationSubsetWeight η W P (fun i=>(p i).val) J* compensationRowTest η (calibrationForSet S hS) W0 W1 (fun i=>(p i).val) J X Y T t* selectedSlotFactor W P (fun i=>(p i).val) J t = ∑a : LowUnselectedTuple slots J,lowUnselectedWeight slots J W P a* ((Real.sqrt (lowPhysicalScale (calibrationForSet S hS) (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))):ℂ)⁻¹*(1/(2*Real.pi):ℂ))* ∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1 (lowOuterCutoff (a0*a1) (max 1 (b0*b1))) (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val)) (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W P t) η S hS (lowSelectedIdeal slots J) T t) v by
      rw [sum_lowSlotJoin slots J (fun p=>compensationSubsetWeight η W P p J*
        compensationRowTest η (calibrationForSet S hS) W0 W1 p J X Y T t*selectedSlotFactor W P p J t)]
      apply Finset.sum_congr rfl
      intro a ha
      let L := elementNorm (∏i : J,(a i).val)
      have hL : 0<L := lowUnselectedProduct_norm_pos slots hslots J a
      let C := calibrationForSet S hS
      let Ω := lowOuterCutoff (a0*a1) (max 1 (b0*b1))
      let N : ℂ := (Real.sqrt (lowPhysicalScale C (X/L) (Y/L)):ℂ)⁻¹*(1/(2*Real.pi):ℂ)
      have hW1c : HasCompactSupport W1 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
      have hΩc : HasCompactSupport Ω := lowOuterCutoff_compact _ _ (mul_pos ha0 ha1)
        (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      have hΩ0 : Ω 0=0 := lowOuterCutoff_small _ _ (mul_pos ha0 ha1) 0 (by positivity)
      calc
        _ = lowUnselectedWeight slots J W P a*N*
            ∑b : LowSelectedTuple slots J,lowSelectedWeight η slots J W P t b*
              ∫v : ℝ,lowSeparatedIntegrand C W0 W1 Ω (X/L) (Y/L)
                (lowMarkedInverseRow η S hS (lowSelectedIdeal slots J b) T t) v := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          rw [show compensationRowTest η (calibrationForSet S hS) W0 W1 (lowSlotJoin slots J a b) J X Y T t= (Real.sqrt (lowPhysicalScale (calibrationForSet S hS) (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))):ℂ)⁻¹*(1/(2*Real.pi):ℂ)* ∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1 (lowOuterCutoff (a0*a1) (max 1 (b0*b1))) (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val)) (lowMarkedInverseRow η S hS (lowSelectedIdeal slots J b) T t) v by
              simpa only [lowSlotJoin_unselectedProduct,lowSlotJoin_selectedProduct,lowSelectedIdeal] using
                show compensationRowTest η (calibrationForSet S hS) W0 W1 (lowSlotJoin slots J a b) J X Y T t= (Real.sqrt (lowPhysicalScale (calibrationForSet S hS) (X/elementNorm (slotProduct (lowSlotJoin slots J a b) J)) (Y/elementNorm (slotProduct (lowSlotJoin slots J a b) J))):ℂ)⁻¹*(1/(2*Real.pi):ℂ)* ∫v : ℝ,lowSeparatedIntegrand (calibrationForSet S hS) W0 W1 (lowOuterCutoff (a0*a1) (max 1 (b0*b1))) (X/elementNorm (slotProduct (lowSlotJoin slots J a b) J)) (Y/elementNorm (slotProduct (lowSlotJoin slots J a b) J)) (lowMarkedInverseRow η S hS (Ideal.span {slotProduct (lowSlotJoin slots J a b) (Finset.univ\J)}) T t) v by
                    have hp := (fun i => hslots i _ ((lowSlotTupleEquiv slots J).symm (a,b) i).property)
                    unfold compensationRowTest
                    simp_rw [physicalRowMonoid_eq_ray]
                    rw [calibrationForSet_excluded S hS]
                    simp_rw [lowMarkedInverseRow_eq η S hS hbad _ T t hT]
                    have hX := (div_pos hX (slotProduct_norm_pos (lowSlotJoin slots J a b) hp J))
                    have hY := (div_pos hY (slotProduct_norm_pos (lowSlotJoin slots J a b) hp J))
                    have hW1c : HasCompactSupport W1 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
                    have hΩ := lowOuterCutoff_compact (a0*a1) (max 1 (b0*b1)) (mul_pos ha0 ha1)
                      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
                    rw [physicalRowWeight_tsum_low_mellin (calibrationForSet S hS) W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hW0s (X / OAI.SevenEighths.ProbePhysical.elementNorm (OAI.SevenEighths.ProbePhysical.slotProduct (lowSlotJoin slots J a b) J)) (Y / OAI.SevenEighths.ProbePhysical.elementNorm (OAI.SevenEighths.ProbePhysical.slotProduct (lowSlotJoin slots J a b) J)) hX hY]
                    grind [lowSeparatedIntegrand_eq]]
          grind [lowSlotJoin_weight]
        _ = _ := by
          rw [lowSeparatedIntegral_finite_sum Finset.univ (lowSelectedWeight η slots J W P t)
            C W0 W1 Ω a0 b0 ha0 hW0 hW0s hW1c hΩc hΩ0 (X/L) (Y/L)
            (div_pos hX hL) (div_pos hY hL)]
          rfl]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hL := lowUnselectedProduct_norm_pos slots hslots J a
  rw [norm_mul,norm_mul,low_mellin_normalizer_norm _ (lowPhysicalScale_pos _ _ _ (div_pos hX hL) (div_pos hY hL))]
  calc
    _≤‖lowUnselectedWeight slots J W P a‖*
      ((Real.sqrt (lowPhysicalScale (calibrationForSet S hS)
        (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))))⁻¹/(2*Real.pi))*
      (C*lowGramFactor (calibrationForSet S hS)
        (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val)) δ*
      lowInverseMass (calibrationForSet S hS) (a0*a1) (max 1 (b0*b1))
        (mul_pos ha0 ha1) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
        (div_pos hX hL) (div_pos hY hL) _) :=
      mul_le_mul_of_nonneg_left (hgram (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
            (div_pos hX hL) (hYs a)
            _ (hPs a)) (by positivity)
    _=_ := by ring
