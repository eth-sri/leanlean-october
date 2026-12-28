module

public import OAI.NumberTheory.DirichletL.Moments.SupportedTailAggregate
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailPair
public import OAI.NumberTheory.DirichletL.Moments.FirstSectorLocalization

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSourceInputFirstSectorTail

open HeckeFamily CenteredMomentSourceRow CenteredMomentFirstTailAggregate CenteredMomentSectorLocalization

local notation "O"=>ActualEisensteinCubic.O

theorem local_discarded_energy_bound (Adec) (ε : ℝ) (hε : 0<ε) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
      ∀ (η : Character) (m A : O) (t : ℝ) (S : Finset (Ideal O)) (c : Ideal O → ℂ)
        (W : 𝓢(ℝ,ℂ)) (K X H Tsec Z Csec ξ : ℝ),0<K → 0<X → 1<Z → 1≤Csec →
      (∀ I∈S,c I≠0 → (Ideal.absNorm I:ℝ)≤Real.exp H*X) →
      X^2/K≤Tsec →
      2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4 →
      ‖CenteredMomentFirstSectorLocalization.discardedEnergy η m A t S c W K X Z ξ‖≤
        (∑ I∈S,‖c I‖)^2*(Real.exp H*X)^ε*K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec) := by
  obtain ⟨s,C,hC,ht⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),0<C ∧ ∀ (W : 𝓢(ℝ,ℂ)) (I J : Ideal O) (hI : CanonicalQuadraticSieve.Supported I) (hJ : CanonicalQuadraticSieve.Supported J) (K X HN Tsec Z Csec ξ : ℝ), 0<K → 0<X → 1<Z → 1≤Csec → (Ideal.absNorm I:ℝ)≤Real.exp HN*X → (Ideal.absNorm J:ℝ)≤Real.exp HN*X → X^2/K≤Tsec → 2*HN/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4 → ‖∑ E∈OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets I J,OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.canonicalDiscardedTerm I J hI hJ E W K (OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale I J (∏ P∈E,P.val) K X) Z ξ‖ ≤ (Ideal.absNorm I:ℝ)^ε*K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/ (min 1 (kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec) by
      obtain ⟨s,C,hC,ht⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),0<C ∧ ∀ (W : 𝓢(ℝ,ℂ)) (I J : Ideal O) (hI : CanonicalQuadraticSieve.Supported I) (hJ : CanonicalQuadraticSieve.Supported J) (E : Finset (OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex I J)) (K X HN Tsec Z Csec ξ : ℝ), 0<K → 0<X → 1<Z → 1≤Csec → (Ideal.absNorm I:ℝ)≤Real.exp HN*X → (Ideal.absNorm J:ℝ)≤Real.exp HN*X → OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale I J (∏ P∈E,P.val) K X≤Tsec → 2*HN/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4 → ‖OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.canonicalDiscardedTerm I J hI hJ E W K Tsec Z ξ‖ ≤ K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/ (min 1 (kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec) by
          obtain ⟨s,C,hC,ht⟩ := show ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),0<C ∧ ∀ (W : 𝓢(ℝ,ℂ)) (Tsec Z Csec H ξ k : ℝ), 0<Tsec → 1<Z → 1≤Csec → 0<k → 2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4 → ∀ (a b r : O) (ha : a≠0) (hb : b≠0) (hr : r≠0) (χa : MulChar (OAI.SevenEighths.CenteredMomentCommonSupport.Residue a) ℂ) (χb : MulChar (OAI.SevenEighths.CenteredMomentCommonSupport.Residue b) ℂ) (G : OAI.SevenEighths.CenteredMomentCommonSupport.Residue r → ℂ), (∀ x,‖G x‖≤1) → kernelReference Tsec H≤k/normValue (a*(b*r)) → ‖((k/normValue (a*(b*r)):ℝ):ℂ)*∑' h : O, (discardedWeight (frequencyRadius Tsec Z ξ) (normValue h):ℂ)* OAI.SevenEighths.CenteredMomentFirstReduced.tripleFourier a b r ha hb hr χa χb G h* OAI.EisensteinSchwartzPoisson.paperRadialFourier W (k/normValue (a*(b*r)) *normValue h)‖ ≤ k*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/ (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec) by
              obtain ⟨s,C,hC,ht⟩ := actual_discarded_lattice_tail Adec
              refine ⟨s,C,hC,?_⟩
              intro W Tsec Z Csec H ξ k hT hZ hCs hk hthreshold a b r ha hb hr χa χb G hG hscale
              have hN : 0<normValue (a*(b*r)) := OAI.SevenEighths.CenteredMomentFirstScale.norm_pos _
                (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero ha (mul_ne_zero hb hr)))
              rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hk hN)]
              apply (mul_le_mul_of_nonneg_left (ht W Tsec Z Csec H ξ _ _
                    hT hZ hCs hthreshold hscale hN.le (OAI.SevenEighths.CenteredMomentFirstReduced.tripleFourier a b r ha hb hr χa χb G)
                    (OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.tripleFourier_norm_le_full a b r ha hb hr χa χb G hG)) (div_pos hk hN).le).trans_eq
              field_simp
          refine ⟨s,C,hC,?_⟩
          intro W I J hI hJ E K X HN Tsec Z Csec ξ hK hX hZ hCs hi hj hsec hthreshold
          let e := OAI.ActualEisensteinCubic.primeSubsetGenerator (fun P : OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex I J => P.val) E
          have he : e≠0 := OAI.ActualEisensteinCubic.primeSubsetGenerator_ne_zero _ _
          have hE : ∏ P∈E,P.val ≠(0:Ideal O) := by
            have hh := Ideal.span_singleton_eq_bot.not.mpr he
            simpa only [e,OAI.ActualEisensteinCubic.primeSubsetGenerator,OAI.ConcretePrimeRowBridge.span_idealGenerator,Ideal.zero_eq_bot] using hh
          have hT := (OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale_pos I J _ hE K X hK hX).trans_le hsec
          have hscale := by
              simpa only [kernelReference,mul_one] using
                OAI.SevenEighths.CenteredMomentFirstScale.first_kernel_sector_lower I J (∏ P ∈ E, ↑P) hI.1 hJ.1 hE K X 1 HN Tsec hK hX zero_le_one hi hj hsec
          rw [← show K/normValue (OAI.ActualEisensteinCubic.primeSubsetGenerator (fun P : OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex I J => P.val) E) / normValue (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator I J*(OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator J I*OAI.SevenEighths.CenteredMomentCanonicalFirst.activeConductor I J)) = K/((Ideal.absNorm (∏ P∈E,P.val):ℝ)*(Ideal.absNorm (Ideal.span {OAI.SevenEighths.CenteredMomentCanonicalFirst.activeConductor I J}):ℝ)* (Ideal.absNorm (CenteredMomentCompleteCommon.residualPart I J):ℝ)* (Ideal.absNorm (CenteredMomentCompleteCommon.residualPart J I):ℝ)) by
              rw [normValue_mul,normValue_mul]
              unfold normValue
              rw [OAI.ActualEisensteinCubic.primeSubsetGenerator,OAI.ConcretePrimeRowBridge.span_idealGenerator,OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator_span I J hI,OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator_span J I hJ,div_div]
              congr 1
              ring] at hscale
          change ‖_ * _‖≤_
          rw [norm_mul]
          apply (mul_le_mul (by
              rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _)
                (QuadraticInitialBound.norm_ideal_moebius_le_one _)).trans
                (OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.tripleRow_norm_le_one _ _ _ (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator_supported I J hI))
                  (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator_supported J I hJ)) _ _ _ (OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.activeFunction_norm_le_one I J hI) e)) (ht W Tsec Z Csec HN ξ _ hT hZ hCs (div_pos hK (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos _ (Ideal.span_singleton_eq_bot.not.mpr he))) hthreshold
                        _ _ _
                        (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator_supported I J hI))
                        (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator_supported J I hJ)) (OAI.ActualEisensteinCubic.finitePrimeModulus_ne_zero _)
                        (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualCharacter I J hI) (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualCharacter J I hJ)⁻¹ (OAI.SevenEighths.CenteredMomentCanonicalFirst.activeFunction I J hI)
                        (OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.activeFunction_norm_le_one I J hI) hscale) (norm_nonneg _) zero_le_one).trans
          rw [one_mul]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self hK.le (by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr he)))) (by positivity)) (by positivity)
      obtain ⟨D,hD,hsub⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
      refine ⟨s,D*C,mul_pos hD hC,?_⟩
      intro W I J hI hJ K X HN Tsec Z Csec ξ hK hX hZ hCs hi hj hsec hthreshold
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ _E∈OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets I J,
            K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
              (min 1 (kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec) :=
          Finset.sum_le_sum (fun E hE => by
            let Tlocal:=OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale I J (∏ P∈E,P.val) K X
            exact (ht W I J hI hJ E K X HN Tlocal Z Csec ξ hK hX hZ hCs hi hj le_rfl hthreshold).trans (by
                have hT : 0<Tlocal := (OAI.SevenEighths.CenteredMomentFirstScale.firstNominalScale_pos I J _ (by
                          have he:=OAI.ActualEisensteinCubic.primeSubsetGenerator_ne_zero (fun P:OAI.SevenEighths.CenteredMomentCanonicalFirst.CommonIndex I J=>P.val) E
                          simpa only [OAI.ActualEisensteinCubic.primeSubsetGenerator,OAI.ConcretePrimeRowBridge.span_idealGenerator,Ideal.zero_eq_bot] using Ideal.span_singleton_eq_bot.not.mpr he) K X hK hX)
                have hupper := ((OAI.SevenEighths.CenteredMomentSourceInputFirstTailUniform.first_nominal_scale_le I J E K X hK).trans hsec)
                have hk:kernelReference Tsec HN≤kernelReference Tlocal HN:=div_le_div_of_nonneg_left (Real.exp_pos _).le hT hupper
                have hm:0<min 1 (kernelReference Tsec HN):=lt_min zero_lt_one (kernelReference_pos _ _ (hT.trans_le hupper))
                apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                gcongr))
        _ = (OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets I J).card *
            (K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
              (min 1 (kernelReference Tsec HN) ^2*(1+Z^(ξ/4))^Adec)) := by simp
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (show (OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets I J).card ≤D* Ideal.absNorm I ^ε by
              apply le_trans _ (hsub I hI.1)
              exact_mod_cast OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy.inactiveSubsets_card I J) (by positivity)
        _ = _ := by ring
  refine ⟨s,C,hC,?_⟩
  intro η m A t S c W K X H Tsec Z Csec ξ hK hX hZ hCs hN hsec hthreshold
  let B := (Real.exp H*X)^ε*K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
    (min 1 (kernelReference Tsec H) ^2*(1+Z^(ξ/4))^Adec)
  have hB : 0≤B := by positivity
  have hpair (I J : supportedColumns S) (hi : c I≠0) (hj : c J≠0) :
      ‖CenteredMomentFirstSectorLocalization.discardedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K X Z ξ‖≤B := by
    have hni := hN I (Finset.mem_filter.mp I.property).1 hi
    have hnj := hN J (Finset.mem_filter.mp J.property).1 hj
    apply (ht W I J (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2
      K X H Tsec Z Csec ξ hK hX hZ hCs hni hnj hsec hthreshold).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    gcongr
  have hm : ∑ I : supportedColumns S,‖c I‖ ≤∑ I∈S,‖c I‖ := by
    rw [Finset.sum_coe_sort (supportedColumns S) (fun I => ‖c I‖)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  apply (OAI.SevenEighths.CenteredMomentSupportedTailAggregate.pair_mass (fun I : supportedColumns S => c I)
        (fun I => CenteredMomentHeckeExpansion.rowWeight η m A 1 t I)
        _
        (fun I => rowWeight_norm_le_one η m A 1 t I (Finset.mem_filter.mp I.property).2.1) B hB hpair).trans
  convert mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ ∑ I : supportedColumns S, ‖c I‖ from
      Finset.sum_nonneg (fun I _ => norm_nonneg (c I))) hm 2) hB using 1 ; ring
