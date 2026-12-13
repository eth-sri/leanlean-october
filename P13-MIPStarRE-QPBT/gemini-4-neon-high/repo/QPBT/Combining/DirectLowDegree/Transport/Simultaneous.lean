module

public import MIPStarRE.LDT.Preliminaries.PolynomialAgreement
public import MIPStarRE.LDT.Test.MainTheorem.MainFormal
public import QPBT.Combining.DirectLowDegree.Transport.Consistency
public import QPBT.Combining.DirectLowDegree.Transport.Error
public import QPBT.Combining.DirectLowDegree.Transport.PassConversion
public import QPBT.Combining.QuantitativeScalars

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum

noncomputable section

theorem directPolynomialAgreement_avg_le_mdq (D : DirectLdParams)
    (g g' : PolyIndex D.m (DirectScalarQ D) D.d) (hneq : g ≠ g') :
    avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u => if MvPolynomial.eval u g.1 = MvPolynomial.eval u g'.1 then (1 : Error) else 0) ≤
      (D.m * D.d : Error) / D.q := by
  letI := D.toLDTFieldModel
  let gL := directPolyEquivPolynomial D g
  let g'L := directPolyEquivPolynomial D g'
  calc avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u => if MvPolynomial.eval u g.1 = MvPolynomial.eval u g'.1 then (1 : Error) else 0)
      = avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u => if gL (directPointEquiv D u) = g'L (directPointEquiv D u) then (1 : Error) else 0) :=
        avgOver_congr _ _ _ fun u => by
          simp only [gL, g'L, directPolyEquivPolynomial_apply]
          exact if_congr (directScalarEquiv D).injective.eq_iff.symm rfl rfl
    _ = avgOver (uniformDistribution (Point D.toLDTParameters))
          (fun u => if gL u = g'L u then (1 : Error) else 0) := by
        simpa using avgOver_uniform_equiv (directPointEquiv D)
          (fun u => if gL (directPointEquiv D u) = g'L (directPointEquiv D u) then (1 : Error) else 0)
    _ ≤ (D.m * D.d : Error) / D.q :=
        polynomialAgreement_avg_le_mdq D.toLDTParameters gL g'L fun h =>
          hneq ((directPolyEquivPolynomial D).injective h)

private lemma postprocess_effect_const_tuple
    {α β ι d : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] [Unique ι] [Fintype d] [DecidableEq d]
    (M : Quantum.Measurement α d) (f : α → ι → β) (b : β) :
    (M.postprocess f).effect (fun _ => b) = (M.postprocess (fun a => f a default)).effect b := by
  simp only [Quantum.Measurement.postprocess_effect]
  exact Finset.sum_congr (Finset.filter_congr fun a _ => funext_iff.trans Unique.forall_iff) fun _ _ => rfl

theorem exists_directSimultaneousPolynomialMeasurements_of_k_eq_one
    (D : DirectLdParams) (hk : D.k = 1) (S : Strategy (directLdGame D))
    (hS : S.IsProjective) (ε : Error) (hwin : 1 - ε ≤ S.value) :
    ∃ GA : DirectPolyMeasTuple D S.ιA, ∃ GB : DirectPolyMeasTuple D S.ιB,
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u o => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
            (directLdPointValuesOrZero D)).effect o) 1)
          (fun u o => heteroKron 1 ((GB.postprocess (evalDirectPolyTupleAt u)).effect o)) S.ψ ≤
        Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) ∧
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u o => heteroKron ((GA.postprocess (evalDirectPolyTupleAt u)).effect o) 1)
          (fun u o => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
            (directLdPointValuesOrZero D)).effect o)) S.ψ ≤
        Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) ∧
      consistencyDefect (uniformDistribution Unit)
          (fun _ g => heteroKron (GA.effect g) 1)
          (fun _ g => heteroKron 1 (GB.effect g)) S.ψ ≤
        Test.mainFormalError D.toLDTParameters (directLdAuxParameter D) (3 * ε) := by
  letI := D.toLDTFieldModel
  haveI : Unique (Fin D.k) := ⟨⟨⟨0, by omega⟩⟩, fun i => Fin.ext (by omega)⟩
  obtain ⟨GA₀, GB₀, h1, h2, h3⟩ := Test.mainFormal D.toLDTParameters
    (directCoordinateProjStrat D S hS default) (3 * ε)
    (directCoordinate_passes D S hS default ε hwin).soundnessHypothesis
    (directLdAuxParameter D) (four_hundred_mul_le_directLdAuxParameter D)
    (directLdAuxParameter_pos D)
  refine ⟨(directPolynomialMeasurement D GA₀).postprocess (fun g _ => g),
    (directPolynomialMeasurement D GB₀).postprocess (fun g _ => g), ?_, ?_, ?_⟩
  · refine ((consistencyDefect_outcome_equiv _
      (Equiv.funUnique (Fin D.k) (DirectScalarQ D)).symm _ _ S.ψ).symm.trans
      (consistencyDefect_congr _ _ _ _ _ S.ψ
        (fun u a => congrArg (heteroKron · 1) (postprocess_effect_const_tuple _ _ a))
        (fun u a => by
          change heteroKron 1 ((((directPolynomialMeasurement D GB₀).postprocess _).postprocess _).effect (fun _ => a)) = _
          rw [Quantum.Measurement.postprocess_comp, postprocess_effect_const_tuple]; rfl))).trans_le
      (directPointPolynomial_consistencyDefect_le D S hS default GB₀ _ h1)
  · refine ((consistencyDefect_outcome_equiv _
      (Equiv.funUnique (Fin D.k) (DirectScalarQ D)).symm _ _ S.ψ).symm.trans
      (consistencyDefect_congr _ _ _ _ _ S.ψ
        (fun u a => by
          change heteroKron ((((directPolynomialMeasurement D GA₀).postprocess _).postprocess _).effect (fun _ => a)) 1 = _
          rw [Quantum.Measurement.postprocess_comp, postprocess_effect_const_tuple]; rfl)
        (fun u a => congrArg (heteroKron 1 ·) (postprocess_effect_const_tuple _ _ a)))).trans_le
      (directPolynomialPoint_consistencyDefect_le D S hS default GA₀ _ h2)
  · have hself : ∀ {ι} [Fintype ι] [DecidableEq ι]
        (M : Quantum.Measurement (PolyIndex D.m (DirectScalarQ D) D.d) ι) p,
        (M.postprocess (fun g (_ : Fin D.k) => g)).effect (fun _ => p) = M.effect p := fun M p => by
      rw [postprocess_effect_const_tuple]
      simp only [Quantum.Measurement.postprocess_effect, Finset.filter_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_singleton]
    refine ((consistencyDefect_outcome_equiv _
      (Equiv.funUnique (Fin D.k) (PolyIndex D.m (DirectScalarQ D) D.d)).symm _ _ S.ψ).symm.trans
      (consistencyDefect_congr _ _ _ _ _ S.ψ
        (fun _ p => congrArg (heteroKron · 1) (hself _ p))
        (fun _ p => congrArg (heteroKron 1 ·) (hself _ p)))).trans_le
      (directPolynomialPolynomial_consistencyDefect_le D S GA₀ GB₀ _ h3)

end

end MIPStarRE.QPBT
