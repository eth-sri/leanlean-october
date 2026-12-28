module

public import OAI.NumberTheory.DirichletL.Moments.SecondSourceFrequency

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondRetainedAggregate

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentCanonicalFirst CenteredMomentSecondLocalization CenteredMomentSecondSourceRetained CenteredMomentSecondSectorFrequency CenteredMomentSecondSectorRetained CenteredMomentSectorLocalization CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit CenteredMomentHeckeColumnWindow CenteredMomentCompleteCommon

local notation "O" => ActualEisensteinCubic.O

theorem commonLabels_supported (S) (C D)
    (h : (C,D)∈commonLabels (supportedColumns S) (supportedColumns S)) :
    Supported C ∧ Supported D := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  have hp' := Finset.mem_product.mp hp
  exact ⟨commonPart_supported _ _ (Finset.mem_filter.mp hp'.1).2,
    commonPart_supported _ _ (Finset.mem_filter.mp hp'.2).2⟩

theorem original_retained_energy_GV (η) (t)
    (S) (β) (W)
    (K Tsec Z ξ) (hK : 0<K) :
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑ p : commonLabels (supportedColumns S) (supportedColumns S),
        heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
          ∑ U : Finset (CommonIndex p.val.1 p.val.2),∑' h : O,
            if canonicalPartition p.val.1 p.val.2 U
                (nonunitFrequencyGenerator p.val.1 p.val.2 U*h) then
              sectorFrequency η t S β p.val.1 p.val.2
                (commonLabels_supported S _ _ p.property).1
                (commonLabels_supported S _ _ p.property).2
                (physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ))
                (commonFrequencyGenerator p.val.1 p.val.2*
                  nonunitFrequencyGenerator p.val.1 p.val.2 U *h) else 0 := by
  rw [retainedEnergy_common_sectors, ←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro p hp
  have hC := (commonLabels_supported S _ _ p.property).1
  have hD := (commonLabels_supported S _ _ p.property).2
  have hCD := (commonLabels_data _ _ _ _ p.property).2.2
  rw [show ∑ q∈pairSector p.val.1 p.val.2 (supportedColumns S) (supportedColumns S), β q.1*heightCoeff η t q.1 *star (β q.2*heightCoeff η t q.2) * retainedKernel q.1 q.2 W K Tsec Z ξ = heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)* ∑' j : O,sectorFrequency η t S β p.val.1 p.val.2 hC hD (physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) j by
      rw [retained_sector_independent η t S β p.val.1 p.val.2 hC.1 hD.1 hCD]
      congr 1
      let c := fun I : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.1 hC.1 S=>β (p.val.1*I)*heightCoeff η t I
      let d := fun J : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.2 hD.1 S=>β (p.val.2*J)*heightCoeff η t J
      have hci (I : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.1 hC.1 S) : Supported (p.val.1*(I:Ideal O)) :=
        (supported_mul_iff _ _).mpr ⟨hC,OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool_supported p.val.1 hC.1 S I⟩
      have hdj (J : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.2 hD.1 S) : Supported (p.val.2*(J:Ideal O)) :=
        (supported_mul_iff _ _).mpr ⟨hD,OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool_supported p.val.2 hD.1 S J⟩
      let f := fun (I : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.1 hC.1 S) (J : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.2 hD.1 S) (j : O)=>
        if IsCoprime (I:Ideal O) (J:Ideal O) then
          c I*star (d J) *(OAI.SevenEighths.CenteredMomentSupport.idealCorrelation (p.val.1*I) (p.val.2*J) (hci I) (hdj J) j*
            physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ) j I J) else 0
      have hs (I : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.1 hC.1 S) (J : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.2 hD.1 S) : Summable (f I J) := by
        by_cases hc : IsCoprime (I:Ideal O) (J:Ideal O)
        · simpa only [f,ite_eq_left hc] using (OAI.SevenEighths.CenteredMomentSecondRetainedPair.physical_pair_summable p.val.1 p.val.2 I J (hci I) (hdj J)
            W K (frequencyRadius Tsec Z ξ) hK).mul_left (c I*star (d J))
        · simp only [f,ite_eq_right hc];exact summable_zero
      have hp (I : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.1 hC.1 S) (J : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.2 hD.1 S) :
          (if IsCoprime (I:Ideal O) (J:Ideal O) then
            β (p.val.1*I)*heightCoeff η t I *star (β (p.val.2*J)*heightCoeff η t J) *
              retainedKernel (p.val.1*I) (p.val.2*J) W K Tsec Z ξ else 0)=∑' j : O,f I J j := by
        by_cases hc : IsCoprime (I:Ideal O) (J:Ideal O)
        · simp only [f,ite_eq_left hc]
          rw [retainedKernel_physical p.val.1 p.val.2 I J (hci I) (hdj J),tsum_mul_left]
        · simp only [f,ite_eq_right hc,tsum_zero]
      have hf (j : O) : sectorFrequency η t S β p.val.1 p.val.2 hC hD
          (physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) j=
          ∑ I : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.1 hC.1 S,∑ J : OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool p.val.2 hD.1 S,f I J j := by
        apply Finset.sum_congr rfl
        grind
      simp_rw [hp]
      rw [tsum_congr hf, Summable.tsum_finsetSum (fun I _=>summable_sum (fun J _=>hs I J))]
      exact Finset.sum_congr rfl (fun I _=>(Summable.tsum_finsetSum (fun J _=>hs I J)).symm),
    show ∑' j : O,sectorFrequency η t S β p.val.1 p.val.2 hC hD (physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) j = ∑ U : Finset (CommonIndex p.val.1 p.val.2),∑' h : O, if canonicalPartition p.val.1 p.val.2 U (nonunitFrequencyGenerator p.val.1 p.val.2 U*h) then sectorFrequency η t S β p.val.1 p.val.2 hC hD (physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) (commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U *h) else 0 by
        rw [sectorFrequency_tsum_common η t S β p.val.1 p.val.2 hC hD hCD, show ∑' w : O,sectorFrequency η t S β p.val.1 p.val.2 hC hD (OAI.SevenEighths.CenteredMomentSecondSectorRetained.physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) (commonFrequencyGenerator p.val.1 p.val.2*w) = ∑ U : Finset (CommonIndex p.val.1 p.val.2),∑' w : O,if canonicalPartition p.val.1 p.val.2 U w then sectorFrequency η t S β p.val.1 p.val.2 hC hD (OAI.SevenEighths.CenteredMomentSecondSectorRetained.physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) (commonFrequencyGenerator p.val.1 p.val.2*w) else 0 by
            have he (w : O) : sectorFrequency η t S β p.val.1 p.val.2 hC hD (OAI.SevenEighths.CenteredMomentSecondSectorRetained.physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) (commonFrequencyGenerator p.val.1 p.val.2*w)=
                ∑ U : Finset (CommonIndex p.val.1 p.val.2),if canonicalPartition p.val.1 p.val.2 U w then
                  sectorFrequency η t S β p.val.1 p.val.2 hC hD (OAI.SevenEighths.CenteredMomentSecondSectorRetained.physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) (commonFrequencyGenerator p.val.1 p.val.2*w) else 0 := by
              simp [canonicalPartition,eq_comm]
            calc
              _ = _ := tsum_congr he
              _ = _ := Summable.tsum_finsetSum (fun U _=>((show Summable (sectorFrequency η t S β p.val.1 p.val.2 hC hD (physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ))) by
                  unfold sectorFrequency
                  apply summable_sum
                  intro I hI
                  apply summable_sum
                  intro J hJ
                  by_cases hcop : IsCoprime (I:Ideal O) (J:Ideal O)
                  · simp only [ite_eq_left hcop]
                    have hCI : Supported (p.val.1*(I:Ideal O)) := (supported_mul_iff _ _).mpr ⟨hC,OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool_supported p.val.1 hC.1 S I⟩
                    have hDJ : Supported (p.val.2*(J:Ideal O)) := (supported_mul_iff _ _).mpr ⟨hD,OAI.SevenEighths.CenteredMomentSecondSectorColumns.sectorPool_supported p.val.2 hD.1 S J⟩
                    have hk : 0<K/((Ideal.absNorm (p.val.1*(I:Ideal O)):ℝ)*Ideal.absNorm (p.val.2*(J:Ideal O))) :=
                      div_pos hK (mul_pos (CenteredMomentFirstScale.norm_pos _ hCI.1) (CenteredMomentFirstScale.norm_pos _ hDJ.1))
                    have hc (j : O) : ‖OAI.SevenEighths.CenteredMomentSupport.idealCorrelation (p.val.1*I) (p.val.2*J) hCI hDJ j‖≤
                        (Ideal.absNorm (p.val.1*(I:Ideal O)):ℝ)*Ideal.absNorm (p.val.2*(J:Ideal O)) := by
                      have hh := CenteredMomentTail.actualCorrelation_norm_le _ _
                        ((supported_span_primaryGenerator_iff _).mpr hCI) ((supported_span_primaryGenerator_iff _).mpr hDJ) j
                      simpa only [CenteredMomentSupport.idealCorrelation,primary_span_supported _ hCI,primary_span_supported _ hDJ] using hh
                    have he (j : O) : K*‖OAI.ConcreteTraceCRT.eisEmbedding j‖^2/‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.CompletedGauss.primaryGenerator (p.val.1*I)*OAI.CompletedGauss.primaryGenerator (p.val.2*J))‖^2=
                        K/((Ideal.absNorm (p.val.1*(I:Ideal O)):ℝ)*Ideal.absNorm (p.val.2*(J:Ideal O))) *normValue j := by
                      rw [map_mul,norm_mul,mul_pow,OAI.SevenEighths.CenteredMomentSecondWholeKernel.primary_norm_sq _ hCI,OAI.SevenEighths.CenteredMomentSecondWholeKernel.primary_norm_sq _ hDJ,normValue_eq_embedding]
                      ring
                    convert (OAI.SevenEighths.CenteredMomentFirstLocalization.weighted_fourier_summable W _ hk
                          (fun j=>OAI.SevenEighths.CenteredMomentSupport.idealCorrelation (p.val.1*I) (p.val.2*J) hCI hDJ j)
                          (fun j=>(retainedWeight (frequencyRadius Tsec Z ξ) (normValue j):ℂ)) _ hc (fun j=>OAI.SevenEighths.CenteredMomentFirstLocalization.retained_complex_norm (frequencyRadius Tsec Z ξ) _)).mul_left
                      (β (p.val.1*I)*heightCoeff η t I *star (β (p.val.2*J)*heightCoeff η t J) *
                        (K/(Real.sqrt (Ideal.absNorm (p.val.1*(I:Ideal O))) * Real.sqrt (Ideal.absNorm (p.val.2*(J:Ideal O)))))) using 1
                    funext j
                    dsimp only [physicalKernel]
                    rw [he]
                    ring
                  · simp only [ite_eq_right hcop,zero_mul]
                    exact summable_zero).comp_injective (mul_right_injective₀ (commonFrequencyGenerator_ne_zero p.val.1 p.val.2 hC))).indicator {w | canonicalPartition p.val.1 p.val.2 U w})]
        exact Finset.sum_congr rfl (fun U _=>by
            let f : O→ℂ := fun w=>if canonicalPartition p.val.1 p.val.2 U w then
              sectorFrequency η t S β p.val.1 p.val.2 hC hD (OAI.SevenEighths.CenteredMomentSecondSectorRetained.physicalKernel p.val.1 p.val.2 W K (frequencyRadius Tsec Z ξ)) (commonFrequencyGenerator p.val.1 p.val.2*w) else 0
            simpa only [f,mul_assoc] using ((mul_right_injective₀ (nonunitFrequencyGenerator_ne_zero p.val.1 p.val.2 hC U)).tsum_eq (by
                intro w hw
                obtain ⟨h,hh⟩ := show nonunitFrequencyGenerator p.val.1 p.val.2 U∣w by
                    apply Finset.prod_dvd_of_coprime ?_ ?_
                    · intro P hP Q hQ hPQ
                      exact commonPrime_coprime p.val.1 p.val.2 hC hPQ
                    · intro P hP
                      rw [nonunitPartitionSet_eq_actual p.val.1 p.val.2 U w (by
                            by_contra hn
                            exact hw (by grind))] at hP
                      exact (show commonPrime p.val.1 p.val.2 P∣OAI.SevenEighths.CenteredMomentPartition.dividedFrequency (commonPrime p.val.1 p.val.2) (leftExponent p.val.1 p.val.2) (rightExponent p.val.1 p.val.2) w P ↔ commonPrime p.val.1 p.val.2 P∣w by
                          constructor
                          · exact fun h=>(show IsCoprime (commonPrime p.val.1 p.val.2 P) (OAI.SevenEighths.CenteredMomentProductCRT.cofactor (fun Q=>commonPrime p.val.1 p.val.2 Q^min (leftExponent p.val.1 p.val.2 Q) (rightExponent p.val.1 p.val.2 Q)) P) by
                              unfold OAI.SevenEighths.CenteredMomentProductCRT.cofactor
                              apply IsCoprime.prod_right
                              intro Q hQ
                              exact (commonPrime_coprime p.val.1 p.val.2 hC (Finset.mem_erase.mp hQ).1.symm).pow_right).dvd_of_dvd_mul_left h
                          · exact fun h=>h.trans (dvd_mul_left _ _)).mp (Finset.mem_filter.mp hP).2.2.2
                grind)).symm)]
