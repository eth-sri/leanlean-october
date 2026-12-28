module

public import OAI.NumberTheory.DirichletL.Moments.SecondTail
public import OAI.NumberTheory.DirichletL.Moments.FirstTailAggregate
public import OAI.NumberTheory.DirichletL.Moments.SecondHeightFamily

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSupportedTailAggregate

open HeckeFamily CenteredMomentSourceRow CenteredMomentHeckeColumnWindow CenteredMomentSecondTail CenteredMomentFirstTailAggregate CenteredMomentSectorLocalization CenteredMomentSecondHeightFamily

local notation "O" => ActualEisensteinCubic.O

theorem pair_mass {α } [Fintype α] (c w : α → ℂ) (F : α → α → ℂ)
    (hw : ∀ i,‖w i‖≤1) (B) (_hB : 0≤B)
    (hF : ∀ i j,c i≠0 → c j≠0 → ‖F i j‖≤B) :
    ‖∑ i,∑ j, c i*w i *star (c j*w j) *F i j‖≤(∑ i,‖c i‖)^2*B := by
  have ht (i j : α) : ‖ c i*w i *star (c j*w j) *F i j‖≤‖c i‖*‖c j‖*B := by
    by_cases hi : c i=0
    · simp [hi]
    by_cases hj : c j=0
    · simp [hj]
    rw [norm_mul,norm_mul,norm_star]
    apply mul_le_mul _ (hF i j hi hj) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (hw i)
    · rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (hw j)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ht i j)))
    _ = _ := by rw [pow_two,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;rw [Finset.mul_sum,Finset.sum_mul]

def secondDiscardedEnergy (η) (t) (S)
    (c : Ideal O → ℂ) (W) (K Tsec Z ξ)  :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*heightCoeff η t I *star (c J*heightCoeff η t J) *
      secondDiscardedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K Tsec Z ξ

theorem second_discarded_energy_bound (Adec) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
      ∀ (η : Character) (t : ℝ) (S : Finset (Ideal O)) (c : Ideal O → ℂ)
        (W : 𝓢(ℝ,ℂ)) (K X H Tsec Z Csec ξ : ℝ),0<K → 0<X → 1<Z → 1≤Csec →
      (∀ I∈S,c I≠0 → Ideal.absNorm I ≤Real.exp H*X) →
      X^2/K≤Tsec → 2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4 →
      ‖secondDiscardedEnergy η t S c W K Tsec Z ξ‖≤
        (∑ I∈S,‖c I‖)^2*K*(Real.exp H*X)^2*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec) := by
  obtain ⟨s,C,hC,ht⟩ := show ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧ ∀ (W : 𝓢(ℝ,ℂ)) (I J : Ideal O) (hI : OAI.CanonicalQuadraticSieve.Supported I) (hJ : OAI.CanonicalQuadraticSieve.Supported J) (K X H Tsec Z Csec ξ : ℝ),0<K → 0<X → 1<Z → 1≤Csec → (Ideal.absNorm I:ℝ)≤Real.exp H*X → (Ideal.absNorm J:ℝ)≤Real.exp H*X → X^2/K≤Tsec → 2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4 → ‖secondDiscardedPair I J hI hJ W K Tsec Z ξ‖≤ K*(Real.exp H*X)^2*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/ (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec) by
      obtain ⟨s,C,hC,ht⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ (W : 𝓢(ℝ,ℂ)) (Tsec Z Csec H ξ K : ℝ), 0 < Tsec → 1 < Z → 1 ≤ Csec → 2*H/Real.log Z+Real.log (4*Csec)/Real.log Z < ξ/4 → kernelReference Tsec H ≤ K → ∀ (u v : O) (hu : CanonicalQuadraticSieve.Supported (Ideal.span {u})) (hv : CanonicalQuadraticSieve.Supported (Ideal.span {v})), ‖∑' h : O,(discardedWeight (frequencyRadius Tsec Z ξ) (normValue h):ℂ)* CenteredMomentSupportedCorrelation.actualCorrelation u v hu hv (-h)* OAI.EisensteinSchwartzPoisson.paperRadialFourier W (K*normValue h)‖ ≤ normValue u*normValue v *(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/ (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec) by
          obtain ⟨s,C,hC,ht⟩ := actual_discarded_lattice_tail Adec
          refine ⟨s,C,hC,?_⟩
          intro W Tsec Z Csec H ξ K hT hZ hCsec hthreshold hK u v hu hv
          exact ht W Tsec Z Csec H ξ K _ hT hZ hCsec hthreshold hK
            (by unfold normValue; positivity) _ (fun h => CenteredMomentTail.actualCorrelation_norm_le u v hu hv (-h))
      refine ⟨s,C,hC,?_⟩
      intro W I J hI hJ K X H Tsec Z Csec ξ hK hX hZ hCs hi hj hsec hthreshold
      have hb := ht W Tsec Z Csec H ξ _
        ((div_pos (sq_pos_of_pos hX) hK).trans_le hsec) hZ hCs hthreshold (by
            have hT : 0<Tsec := (div_pos (sq_pos_of_pos hX) hK).trans_le hsec
            have hNi := CenteredMomentFirstScale.norm_pos I hI.1
            have hNj := CenteredMomentFirstScale.norm_pos J hJ.1
            unfold kernelReference
            apply (le_div_iff₀ (mul_pos hNi hNj)).mpr
            calc
              _ ≤ Real.exp (-2*H)/Tsec *(Real.exp (2*H)*X^2) :=
                mul_le_mul_of_nonneg_left (by
                    apply (mul_le_mul hi hj hNj.le (by positivity)).trans_eq
                    rw [show 2*H=H+H by ring,Real.exp_add]
                    ring) (by positivity)
              _ = X^2/Tsec := by
                rw [show -2*H=-(2*H) by ring,Real.exp_neg]
                field_simp
              _ ≤ K := (div_le_iff₀ hT).mpr (by simpa only [mul_comm] using (div_le_iff₀ hK).mp hsec))
        (OAI.CompletedGauss.primaryGenerator I) (OAI.CompletedGauss.primaryGenerator J)
        ((OAI.CanonicalQuadraticSieve.supported_span_primaryGenerator_iff I).mpr hI) ((OAI.CanonicalQuadraticSieve.supported_span_primaryGenerator_iff J).mpr hJ)
      have he (h : O) : K*‖OAI.ConcreteTraceCRT.eisEmbedding h‖^2/‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.CompletedGauss.primaryGenerator I*OAI.CompletedGauss.primaryGenerator J)‖^2=
          K/(Ideal.absNorm I * Ideal.absNorm J) *normValue h := by
        rw [map_mul,norm_mul,mul_pow,OAI.SevenEighths.CenteredMomentSecondWholeKernel.primary_norm_sq I hI,OAI.SevenEighths.CenteredMomentSecondWholeKernel.primary_norm_sq J hJ,normValue_eq_embedding]
        ring
      rw [show normValue (OAI.CompletedGauss.primaryGenerator I)= Ideal.absNorm I by rw [normValue,primary_span_supported I hI],show normValue (OAI.CompletedGauss.primaryGenerator J)= Ideal.absNorm J by rw [normValue,primary_span_supported J hJ]] at hb
      unfold secondDiscardedPair
      simp_rw [he]
      rw [norm_mul]
      apply (mul_le_mul (by
          rw [norm_div,norm_mul]
          simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK,abs_of_nonneg (Real.sqrt_nonneg _)]
          exact div_le_self hK.le (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI.1))) (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ.1))))) hb (norm_nonneg _) hK.le).trans
      have hb' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul hi hj (Nat.cast_nonneg _) (by positivity)) (show 0≤ C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W / (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec) by positivity)) hK.le
      grind
  refine ⟨s,C,hC,?_⟩
  intro η t S c W K X H Tsec Z Csec ξ hK hX hZ hCs hN hsec hthreshold
  let B := K*(Real.exp H*X)^2*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
    (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec)
  have hB : 0≤B := by positivity
  have hweight (I : supportedColumns S) : ‖heightCoeff η t I‖≤1 := by
    rw [heightCoeff_eq_fixed_rowWeight η t I (Finset.mem_filter.mp I.property).2]
    exact rowWeight_norm_le_one η fixedBadMask 1 1 t I (Finset.mem_filter.mp I.property).2.1
  have hm : ∑ I : supportedColumns S,‖c I‖ ≤∑ I∈S,‖c I‖ := by
    rw [Finset.sum_coe_sort (supportedColumns S) (fun I => ‖c I‖)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  apply (pair_mass (fun I : supportedColumns S => c I) (fun I => heightCoeff η t I)
        (fun I J => secondDiscardedPair I J (Finset.mem_filter.mp I.property).2
          (Finset.mem_filter.mp J.property).2 W K Tsec Z ξ) hweight B hB
        (fun I J hi hj => ht W I J (Finset.mem_filter.mp I.property).2
          _ K X H Tsec Z Csec ξ hK hX hZ hCs
          (hN I (Finset.mem_filter.mp I.property).1 hi) (hN J (Finset.mem_filter.mp J.property).1 hj) hsec hthreshold)).trans
  convert mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ ∑ I : supportedColumns S, ‖c I‖ from
      Finset.sum_nonneg (fun I _ => norm_nonneg (c I))) hm 2) hB using 1 ; ring
