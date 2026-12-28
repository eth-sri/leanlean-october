module

public import OAI.NumberTheory.DirichletL.Detector.GramEnergyNonzero
public import OAI.NumberTheory.DirichletL.Detector.GramWindowGcd

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT RayFourExpansion CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson CenteredMomentGaussEnergy

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (S : Finset Id) (hS : ∀p∈S,p.IsMaximal) (σ : RayRing) (W : ℝ→ℂ)

def originalPairWeight (Y v) (I J : SupportedIdeal)  :=
  lowGramCoefficient (calibrationForSet S hS) σ I*lowGramProfile W v (Ideal.absNorm I.val /Y) *
    star (lowGramCoefficient (calibrationForSet S hS) σ J*lowGramProfile W v (Ideal.absNorm J.val /Y))

theorem original_energy_common_blocks (hW : HasCompactSupport W) (Y Q) (hY : 0<Y) (hQ : 0<Q)
    (U) (v) :
    gaussEnergy (lowGaussColumns W hW Y hY) (fun I=>primaryGenerator I.val)
      (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property)
      (lowGaussColumn (calibrationForSet S hS) W Y σ v) U Q=
      lowGramZeroMode (calibrationForSet S hS) W hW Y hY σ v U Q+
      (Q/Y^3:ℝ) * ∑C∈commonPool (lowGaussColumns W hW Y hY),
        ∑'k : GramFrequency,originalCommonBlock S hS σ C k W hW Y Q hY U v := by
  rw [show gaussEnergy (lowGaussColumns W hW Y hY) (fun I=>primaryGenerator I.val) (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property) (lowGaussColumn (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) W Y σ v) U Q= lowGramZeroMode (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) W hW Y hY σ v U Q+ ((Q/Y^3:ℝ):ℂ)*∑I∈lowGaussColumns W hW Y hY,∑J∈lowGaussColumns W hW Y hY, lowGramCoefficient (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) σ I*lowGramProfile W v ((Ideal.absNorm I.val:ℝ)/Y) * star (lowGramCoefficient (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) σ J*lowGramProfile W v ((Ideal.absNorm J.val:ℝ)/Y)) * ∑'h : GramFrequency,actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val) ((supported_span_primaryGenerator_iff _).mpr I.property) ((supported_span_primaryGenerator_iff _).mpr J.property) (-h.val)* paperRadialFourier U (Q*‖eisEmbedding h.val‖^2/‖eisEmbedding (primaryGenerator I.val*primaryGenerator J.val)‖^2) by
      rw [show gaussEnergy (lowGaussColumns W hW Y hY) (fun s=>primaryGenerator s.val) (fun s=>(supported_span_primaryGenerator_iff s.val).mpr s.property) (lowGaussColumn (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) W Y σ v) U Q= ((Q/Y^3:ℝ):ℂ)* ∑s∈lowGaussColumns W hW Y hY,∑t∈lowGaussColumns W hW Y hY, lowGramCoefficient (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) σ s*lowGramProfile W v ((Ideal.absNorm s.val:ℝ)/Y) * star (lowGramCoefficient (OAI.SevenEighths.ProbePhysical.calibrationForSet S hS) σ t*lowGramProfile W v ((Ideal.absNorm t.val:ℝ)/Y)) * ∑'h : O,actualCorrelation (primaryGenerator s.val) (primaryGenerator t.val) ((supported_span_primaryGenerator_iff s.val).mpr s.property) ((supported_span_primaryGenerator_iff t.val).mpr t.property) (-h)* paperRadialFourier U (Q*‖eisEmbedding h‖^2/‖eisEmbedding (primaryGenerator s.val*primaryGenerator t.val)‖^2) by
          rw [gaussEnergy_poisson _ _ _ _ U Q hQ]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s hs
          apply Finset.sum_congr rfl
          intro t ht
          have hes := congrArg Ideal.absNorm ((primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1)
          have het := congrArg Ideal.absNorm ((primaryGenerator_spec t.val (supported_primaryGenerator_ne_zero t.val t.property)).1)
          grind [lowGram_pair_prefactor],lowGramZeroMode_eq_source]
      simp_rw [original_pair_zero_split _ _ U Q hQ,mul_add,Finset.sum_add_distrib]
      simp only [mul_add]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      grind]
  congr 1
  congr 1
  exact show ∑I∈lowGaussColumns W hW Y hY,∑J∈lowGaussColumns W hW Y hY, originalPairWeight S hS σ W Y v I J* ∑'h : GramFrequency,actualCorrelation (primaryGenerator I.val) (primaryGenerator J.val) ((supported_span_primaryGenerator_iff _).mpr I.property) ((supported_span_primaryGenerator_iff _).mpr J.property) (-h.val)* paperRadialFourier U (Q*‖eisEmbedding h.val‖^2/‖eisEmbedding (primaryGenerator I.val*primaryGenerator J.val)‖^2) = ∑C∈commonPool (lowGaussColumns W hW Y hY),∑'k : GramFrequency,originalCommonBlock S hS σ C k W hW Y Q hY U v by
      simp_rw [actual_gcd_nonzero_frequency_source]
      rw [original_window_gcd]
      apply Finset.sum_congr rfl
      intro C hC
      let F:=lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)
      let f := fun (I J : SupportedIdeal) (k : GramFrequency)=>
        if IsCoprime I.val J.val then
          originalPairWeight S hS σ W Y v (supportedIdealProduct C I) (supportedIdealProduct C J)*
          actualCorrelation (primaryGenerator (supportedIdealProduct C I).val) (primaryGenerator (supportedIdealProduct C J).val)
            ((supported_span_primaryGenerator_iff _).mpr (supportedIdealProduct C I).property)
            ((supported_span_primaryGenerator_iff _).mpr (supportedIdealProduct C J).property) (primaryGenerator C.val*k.val)*
          paperRadialFourier U (Q*‖eisEmbedding (primaryGenerator C.val*k.val)‖^2/
            ‖eisEmbedding (primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val)‖^2) else 0
      have hf (I J : SupportedIdeal) : Summable (f I J) := by
        by_cases hij : IsCoprime I.val J.val
        · have hh := ((actual_correlation_radial_summable (supportedIdealProduct C I) (supportedIdealProduct C J)
            (primaryGenerator C.val) (supported_primaryGenerator_ne_zero _ C.property) U Q hQ).subtype (fun k : O=>k≠0)).mul_left
              (originalPairWeight S hS σ W Y v (supportedIdealProduct C I) (supportedIdealProduct C J))
          grind
        · simpa only [f,hij,ite_false] using (summable_zero : Summable (fun _ : GramFrequency=>(0:ℂ)))
      rw [show ∑'k : GramFrequency,originalCommonBlock S hS σ C k W hW Y Q hY U v = ∑I∈F,∑J∈F,∑'k : GramFrequency,f I J k by
          change ∑'k : GramFrequency,∑I∈F,∑J∈F,f I J k =_
          rw [Summable.tsum_finsetSum (fun I hI=>summable_sum (fun J hJ=>hf I J))]
          apply Finset.sum_congr rfl
          intro I hI
          exact Summable.tsum_finsetSum (fun J hJ=>hf I J)]
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      by_cases hij : IsCoprime I.val J.val
      · simp only [hij,ite_true,f, show gcdCommon (supportedIdealProduct C I) (supportedIdealProduct C J)=C from congrArg (fun t=>t.val.1) (gcdTriple_multiply ⟨(C,I,J),hij⟩)]
        rw [←tsum_mul_left]
        grind
      · simp only [hij,ite_false,f,tsum_zero]
