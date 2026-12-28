module

public import OAI.NumberTheory.DirichletL.Detector.GramSourceEstimate

public section

namespace OAI

open scoped ContDiff Topology

namespace SevenEighths.ProbeGramCommon

open Filter ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion CenteredMomentGaussEnergy

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem original_energy_nonzero_bound (δ ε : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (hε : 0<ε) (hε1 : ε<1/6) (a b M₀) (ha : 0<a) (hab : a<b) (hM₀ : 0≤M₀)
    (W) (hcompact : HasCompactSupport W) (hs : Function.support W⊆Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (hWM : ∀x,‖W x‖≤M₀) :
    ∃(J : ℕ)(H₁ H₂ : Finset (ℕ×ℕ))(K₁ K₂ : ℝ),0<K₁ ∧ 0<K₂ ∧
      ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→∀(σ : RayRing)
      (U : SchwartzMap ℝ ℂ)(v Y Q : ℝ)(hY : 0<Y),0<Q→
      ‖gaussEnergy (lowGaussColumns W hcompact Y hY) (fun I=>primaryGenerator I.val)
        (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property)
        (lowGaussColumn (calibrationForSet S hS) W Y σ v) U Q-
        lowGramZeroMode (calibrationForSet S hS) W hcompact Y hY σ v U Q‖≤
        K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y)*(Y^2/Q)*
          (Y/((Ideal.absNorm (jointFixedModulus S hS):ℝ)*(Y^2/Q)))^(-1+δ)+
        K₂*H₂.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(Q/Y)*
          (Ideal.absNorm (jointFixedModulus S hS):ℝ)^ε*(Y^2/Q)^(1/6:ℝ) := by
  obtain ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,hbound⟩ := original_source_truncation_bound δ ε hδ hδ1 hε hε1 a b M₀ ha hab hM₀ W hcompact hs hW hWM
  refine ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,?_⟩
  intro S hS hbad σ U v Y Q hY hQ
  rw [original_energy_common_blocks S hS σ W hcompact Y Q hY hQ U v,add_sub_cancel_left]
  exact le_of_tendsto (show Tendsto (fun E : Finset GramFrequency=>sourceTruncation S hS σ (OAI.SevenEighths.ProbeGramCommon.commonPool (OAI.SevenEighths.ProbePhysical.lowGaussColumns W hcompact Y hY)) E W hcompact Y Q hY U v) atTop (𝓝 (((Q/Y^3:ℝ):ℂ)*∑C∈ OAI.SevenEighths.ProbeGramCommon.commonPool (OAI.SevenEighths.ProbePhysical.lowGaussColumns W hcompact Y hY),∑'k : GramFrequency,originalCommonBlock S hS σ C k W hcompact Y Q hY U v)) by
      have hs (C : SupportedIdeal) : Summable (fun k : GramFrequency=>originalCommonBlock S hS σ C k W hcompact Y Q hY U v) :=
        by
            unfold originalCommonBlock
            apply summable_sum
            intro I hI
            apply summable_sum
            intro J hJ
            by_cases hij : IsCoprime I.val J.val
            · simp only [hij,ite_true]
              simpa only [Function.comp_def,mul_assoc] using ((actual_correlation_radial_summable (supportedIdealProduct C I) (supportedIdealProduct C J)
                    (primaryGenerator C.val) (supported_primaryGenerator_ne_zero _ C.property) U Q hQ).subtype (fun k : O=>k≠0)).mul_left
                (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
                  lowGramProfile W v ((Ideal.absNorm (supportedIdealProduct C I).val:ℝ)/Y) *
                 star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
                  lowGramProfile W v ((Ideal.absNorm (supportedIdealProduct C J).val:ℝ)/Y)))
            · simpa only [hij,ite_false] using (summable_zero : Summable (fun _ : GramFrequency=>(0:ℂ)))
      have hh := (summable_sum (s:=(OAI.SevenEighths.ProbeGramCommon.commonPool (OAI.SevenEighths.ProbePhysical.lowGaussColumns W hcompact Y hY))) (fun C hC=>hs C)).hasSum.mul_left ((Q/Y^3:ℝ):ℂ)
      rw [Summable.tsum_finsetSum (fun C hC=>hs C)] at hh
      change Tendsto _ atTop (𝓝 _) at hh
      convert hh using 1
      funext E
      unfold sourceTruncation
      rw [←Finset.mul_sum,Finset.sum_comm]).norm
    (Eventually.of_forall (fun E=>hbound S hS hbad σ _ E U v Y Q hY hQ))
