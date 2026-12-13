module

public import QPBT.Combining.DirectLowDegree.Transport.Combining.Error
public import QPBT.Combining.DirectLowDegree.Transport.Combining.SimultaneousGeneral
public import QPBT.ExplicitConstants

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum

noncomputable section

theorem exists_direct_ld_soundness :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ (D : DirectLdParams) (ε : ℝ), 0 < ε →
        ∀ S : Strategy (directLdGame D), S.IsProjective → 1 - ε ≤ S.value →
          ∃ GA : DirectPolyMeasTuple D S.ιA, ∃ GB : DirectPolyMeasTuple D S.ιB,
            consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
                (fun u o => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
                  (directLdPointValuesOrZero D)).effect o) 1)
                (fun u o => heteroKron 1 ((GB.postprocess (evalDirectPolyTupleAt u)).effect o)) S.ψ ≤
              deltaLd a b ε D.q D.m D.d D.k ∧
            consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
                (fun u o => heteroKron ((GA.postprocess (evalDirectPolyTupleAt u)).effect o) 1)
                (fun u o => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
                  (directLdPointValuesOrZero D)).effect o)) S.ψ ≤
              deltaLd a b ε D.q D.m D.d D.k ∧
            consistencyDefect (uniformDistribution Unit)
                (fun _ g => heteroKron (GA.effect g) 1)
                (fun _ g => heteroKron 1 (GB.effect g)) S.ψ ≤
              deltaLd a b ε D.q D.m D.d D.k := by
  obtain ⟨a, b, ha, hb0, hb1, habs⟩ := exists_directCombinedTransportConstants
  refine ⟨a, b, ha, hb0, hb1, fun D ε hε S hS hwin => ?_⟩
  obtain ⟨GA, GB, h1, h2, h3⟩ := exists_directSimultaneousPolynomialMeasurements_combinedError D S hS ε hwin
  refine ⟨GA, GB, ?_, ?_, ?_⟩
  all_goals by_cases hε1 : ε ≤ 1
  · exact h1.trans (habs D ε hε hε1)
  · exact (consistencyDefect_heteroKron_le_one _ (uniformDistribution_isProbability _) _ _ S.ψ S.ψ_norm).trans
      (one_le_deltaLd_of_one_le_error ha hb0.le (not_le.mp hε1).le D.hm D.hd D.hk)
  · exact h2.trans (habs D ε hε hε1)
  · exact (consistencyDefect_heteroKron_le_one _ (uniformDistribution_isProbability _) _ _ S.ψ S.ψ_norm).trans
      (one_le_deltaLd_of_one_le_error ha hb0.le (not_le.mp hε1).le D.hm D.hd D.hk)
  · exact h3.trans ((le_add_of_nonneg_right (by positivity)).trans (habs D ε hε hε1))
  · exact (consistencyDefect_heteroKron_le_one _ (uniformDistribution_isProbability _) _ _ S.ψ S.ψ_norm).trans
      (one_le_deltaLd_of_one_le_error ha hb0.le (not_le.mp hε1).le D.hm D.hd D.hk)

theorem le_sqrt_of_le_of_le_one {x T : ℝ} (hxT : x ≤ T) (hT : T ≤ 1) : x ≤ Real.sqrt T := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.sqrt_nonneg T)
  · exact (Real.sqrt_sq hx.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))

theorem direct_ld_soundness_of_k_eq_one_explicit :
    ∀ (D : DirectLdParams) (ε : ℝ), D.k = 1 → 0 < ε →
        ∀ S : Strategy (directLdGame D), S.IsProjective → 1 - ε ≤ S.value →
          ∃ GA : DirectPolyMeasTuple D S.ιA, ∃ GB : DirectPolyMeasTuple D S.ιB,
            consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
                (fun u o => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
                  (directLdPointValuesOrZero D)).effect o) 1)
                (fun u o => heteroKron 1 ((GB.postprocess (evalDirectPolyTupleAt u)).effect o)) S.ψ ≤
              deltaLd pauliBaselineLowDegreeConstant pauliBaselineLowDegreePower ε D.q D.m D.d D.k ∧
            consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
                (fun u o => heteroKron ((GA.postprocess (evalDirectPolyTupleAt u)).effect o) 1)
                (fun u o => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
                  (directLdPointValuesOrZero D)).effect o)) S.ψ ≤
              deltaLd pauliBaselineLowDegreeConstant pauliBaselineLowDegreePower ε D.q D.m D.d D.k ∧
            consistencyDefect (uniformDistribution Unit)
                (fun _ g => heteroKron (GA.effect g) 1)
                (fun _ g => heteroKron 1 (GB.effect g)) S.ψ ≤
              deltaLd pauliBaselineLowDegreeConstant pauliBaselineLowDegreePower ε D.q D.m D.d D.k := by
  obtain ⟨ha₀, hb₀, _, habs₀⟩ := direct_ld_transport_constants_explicit 1 le_rfl
  intro D ε hk hε S hS hwin
  obtain ⟨GA, GB, h1, h2, h3⟩ := exists_directSimultaneousPolynomialMeasurements_of_k_eq_one D hk S hS ε hwin
  have hstep : ∀ {X α : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
      (μ : Distribution X) (hμ : μ.IsProbability)
      (A : X → Quantum.Measurement α S.ιA) (B : X → Quantum.Measurement α S.ιB),
      consistencyDefect μ (fun x c => heteroKron ((A x).effect c) 1)
          (fun x c => heteroKron 1 ((B x).effect c)) S.ψ ≤
        Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) →
      consistencyDefect μ (fun x c => heteroKron ((A x).effect c) 1)
          (fun x c => heteroKron 1 ((B x).effect c)) S.ψ ≤
        deltaLd pauliBaselineLowDegreeConstant pauliBaselineLowDegreePower ε D.q D.m D.d D.k := by
    intro X α _ _ _ _ μ hμ A B hdef
    have hle1 := consistencyDefect_heteroKron_le_one μ hμ A B S.ψ S.ψ_norm
    rcases le_or_gt ε 1 with hε1 | hε1
    · set T := Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) +
        ((D.m : ℝ) * D.d) / D.q + ε
      have habs : Real.sqrt T ≤
          deltaLd pauliBaselineLowDegreeConstant pauliBaselineLowDegreePower ε D.q D.m D.d D.k := by
        simpa only [pauliBaselineLowDegreeConstant, pauliBaselineLowDegreePower, T, mul_one, one_mul,
          hk, Nat.cast_one] using habs₀ D ε hε hε1
      have hmd : (0 : ℝ) ≤ ((D.m : ℝ) * D.d) / D.q := by positivity
      refine le_trans ?_ habs
      rcases le_or_gt T 1 with hT1 | hT1
      · exact hdef.trans (le_sqrt_of_le_of_le_one (show _ ≤ T by dsimp only [T]; linarith) hT1)
      · exact hle1.trans (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hT1.le))
    · exact hle1.trans (one_le_deltaLd_of_one_le_error
        (by simpa [pauliBaselineLowDegreeConstant] using ha₀) hb₀.le hε1.le D.hm D.hd D.hk)
  exact ⟨GA, GB, hstep _ (uniformDistribution_isProbability _) _ _ h1,
    hstep _ (uniformDistribution_isProbability _) _ _ h2,
    hstep (uniformDistribution Unit) (uniformDistribution_isProbability Unit) (fun _ => GA) (fun _ => GB) h3⟩

end

end MIPStarRE.QPBT
