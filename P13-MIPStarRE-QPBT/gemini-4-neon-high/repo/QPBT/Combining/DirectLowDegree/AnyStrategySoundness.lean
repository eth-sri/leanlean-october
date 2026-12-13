module

public import QPBT.Combining.DirectLowDegree.Soundness
public import QPBT.Games.MeasurementCompression

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum

noncomputable section

theorem direct_ld_soundness_of_k_eq_one_any_strategy_explicit :
    ∀ (D : DirectLdParams) (ε : ℝ), D.k = 1 → 0 < ε →
        ∀ S : Strategy (directLdGame D), 1 - ε ≤ S.value →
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
  intro D ε hk hε S hwin
  let S' : Strategy (directLdGame D) :=
    paddedStrategy S (none : Option (DirectLdAnswer D)) (none : Option (DirectLdAnswer D))
      (fun q => dilatedMeasurement (default : DirectLdAnswer D) (S.A q))
      (fun q => dilatedMeasurement (default : DirectLdAnswer D) (S.B q))
  have hproj : S'.IsProjective :=
    paddedStrategy_isProjective S none none _ _
      (fun q => dilatedMeasurement_isProjective (default : DirectLdAnswer D) (S.A q))
      (fun q => dilatedMeasurement_isProjective (default : DirectLdAnswer D) (S.B q))
  have hval : S'.value = S.value :=
    paddedStrategy_value S none none _ _
      (fun q a => dilatedMeasurement_compression (default : DirectLdAnswer D) a (S.A q))
      (fun q a => dilatedMeasurement_compression (default : DirectLdAnswer D) a (S.B q))
  obtain ⟨GA, GB, h1, h2, h3⟩ :=
    direct_ld_soundness_of_k_eq_one_explicit D ε hk hε S' hproj (hval.symm ▸ hwin)
  have hcomp : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (M : DirectLdQuestion D → Quantum.Measurement (DirectLdAnswer D) ι) (q : DirectLdQuestion D),
      ((dilatedMeasurement (default : DirectLdAnswer D) (M q)).postprocess
          (directLdPointValuesOrZero D)).compressAt (none : Option (DirectLdAnswer D)) =
        (M q).postprocess (directLdPointValuesOrZero D) := fun M q => by
    rw [Quantum.Measurement.compressAt_postprocess, Measurement.compressAt_dilatedMeasurement]
  let GA0 : DirectPolyMeasTuple D S.ιA := GA.compressAt (none : Option (DirectLdAnswer D))
  let GB0 : DirectPolyMeasTuple D S.ιB := GB.compressAt (none : Option (DirectLdAnswer D))
  refine ⟨GA0, GB0, ?_, ?_, ?_⟩
  · have ht := consistencyDefect_padState_compressAt (uniformDistribution (Fin D.m → DirectScalarQ D))
      (fun u => (S'.A (directLdPointQuestionOf D u)).postprocess (directLdPointValuesOrZero D))
      (fun u => GB.postprocess (evalDirectPolyTupleAt u))
      (none : Option (DirectLdAnswer D)) (none : Option (DirectLdAnswer D)) S.ψ
    have heq : consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).effect o) 1)
        (fun u o => heteroKron 1 ((GB0.postprocess (evalDirectPolyTupleAt u)).effect o)) S.ψ =
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron ((((S'.A (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).compressAt none).effect o) 1)
        (fun u o => heteroKron 1 (((GB.postprocess (evalDirectPolyTupleAt u)).compressAt none).effect o)) S.ψ :=
      consistencyDefect_congr _ _ _ _ _ S.ψ
        (fun u o => by change heteroKron _ 1 = heteroKron _ 1; rw [hcomp S.A])
        (fun u o => by dsimp only [GB0]; rw [Quantum.Measurement.compressAt_postprocess])
    exact (heq.trans ht.symm).trans_le h1
  · have ht := consistencyDefect_padState_compressAt (uniformDistribution (Fin D.m → DirectScalarQ D))
      (fun u => GA.postprocess (evalDirectPolyTupleAt u))
      (fun u => (S'.B (directLdPointQuestionOf D u)).postprocess (directLdPointValuesOrZero D))
      (none : Option (DirectLdAnswer D)) (none : Option (DirectLdAnswer D)) S.ψ
    have heq : consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron ((GA0.postprocess (evalDirectPolyTupleAt u)).effect o) 1)
        (fun u o => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).effect o)) S.ψ =
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron (((GA.postprocess (evalDirectPolyTupleAt u)).compressAt none).effect o) 1)
        (fun u o => heteroKron 1 ((((S'.B (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).compressAt none).effect o)) S.ψ :=
      consistencyDefect_congr _ _ _ _ _ S.ψ
        (fun u o => by dsimp only [GA0]; rw [Quantum.Measurement.compressAt_postprocess])
        (fun u o => by change heteroKron 1 _ = heteroKron 1 _; rw [hcomp S.B])
    exact (heq.trans ht.symm).trans_le h2
  · exact (consistencyDefect_padState_compressAt (uniformDistribution Unit)
      (fun _ => GA) (fun _ => GB)
      (none : Option (DirectLdAnswer D)) (none : Option (DirectLdAnswer D)) S.ψ).symm.trans_le h3

end

end MIPStarRE.QPBT
