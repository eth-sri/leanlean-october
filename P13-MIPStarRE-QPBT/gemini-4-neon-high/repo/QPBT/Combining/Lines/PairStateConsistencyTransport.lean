module

public import QPBT.Combining.ExtendedLineGame.StateTransport

@[expose] public section

namespace MIPStarRE.QPBT

open scoped MatrixOrder ComplexOrder
open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

namespace ProjectiveSetting

private theorem consistencyDefect_pairState_eq {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (h₁ : p₁.side = .alice) (h₂ : p₂.side = .bob)
    (ht : ∀ (A : Op (S.ExpandedLocalSpace .alice)) (B : Op (S.ExpandedLocalSpace .bob)),
      A.IsHermitian → B.IsHermitian →
      DistanceCalculus.stateQForm (ExtendedLineGame.pairState S) (heteroKron A B) =
        DistanceCalculus.stateQForm S.psiHat (S.place p₁ (h₁ ▸ A) * S.place p₂ (h₂ ▸ B)))
    {Sample Outcome : Type*} [Fintype Sample] [DecidableEq Sample] [Fintype Outcome] [DecidableEq Outcome]
    (law : Distribution Sample)
    (first : Sample → Measurement Outcome (S.ExpandedLocalSpace .alice))
    (second : Sample → Measurement Outcome (S.ExpandedLocalSpace .bob)) :
    consistencyDefect law
        (fun sample answer => heteroKron ((first sample).effect answer) 1)
        (fun sample answer => heteroKron 1 ((second sample).effect answer))
        (ExtendedLineGame.pairState S) =
      consistencyDefect law
        (fun sample answer => S.place p₁ (h₁ ▸ (first sample).effect answer))
        (fun sample answer => S.place p₂ (h₂ ▸ (second sample).effect answer)) S.psiHat := by
  classical
  refine avgOver_congr _ _ _ fun sample => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [h]
  · simp only [if_neg h]
    change DistanceCalculus.stateQForm (ExtendedLineGame.pairState S)
        (heteroKron ((first sample).effect a) 1 * heteroKron 1 ((second sample).effect b)) = _
    rw [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]
    exact ht _ _ (Matrix.nonneg_iff_posSemidef.mp ((first sample).pos a)).isHermitian
      (Matrix.nonneg_iff_posSemidef.mp ((second sample).pos b)).isHermitian

theorem consistencyDefect_pairState_eq_AA'_BA'' {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) {Sample Outcome : Type*} [Fintype Sample] [DecidableEq Sample]
    [Fintype Outcome] [DecidableEq Outcome] (law : Distribution Sample)
    (first : Sample → Measurement Outcome (S.ExpandedLocalSpace .alice))
    (second : Sample → Measurement Outcome (S.ExpandedLocalSpace .bob)) :
    consistencyDefect law
        (fun sample answer => heteroKron ((first sample).effect answer) 1)
        (fun sample answer => heteroKron 1 ((second sample).effect answer))
        (ExtendedLineGame.pairState S) =
      consistencyDefect law
        (fun sample answer => S.place .AA' ((first sample).effect answer))
        (fun sample answer => S.place .BA'' ((second sample).effect answer)) S.psiHat :=
  S.consistencyDefect_pairState_eq .AA' .BA'' rfl rfl (ExtendedLineGame.stateQForm_pairState_eq_AA'_BA'' S) law first second

theorem consistencyDefect_pairState_eq_AB''_BB' {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) {Sample Outcome : Type*} [Fintype Sample] [DecidableEq Sample]
    [Fintype Outcome] [DecidableEq Outcome] (law : Distribution Sample)
    (first : Sample → Measurement Outcome (S.ExpandedLocalSpace .alice))
    (second : Sample → Measurement Outcome (S.ExpandedLocalSpace .bob)) :
    consistencyDefect law
        (fun sample answer => heteroKron ((first sample).effect answer) 1)
        (fun sample answer => heteroKron 1 ((second sample).effect answer))
        (ExtendedLineGame.pairState S) =
      consistencyDefect law
        (fun sample answer => S.place .AB'' ((first sample).effect answer))
        (fun sample answer => S.place .BB' ((second sample).effect answer)) S.psiHat :=
  S.consistencyDefect_pairState_eq .AB'' .BB' rfl rfl (ExtendedLineGame.stateQForm_pairState_eq_AB''_BB' S) law first second

end ProjectiveSetting

end

end MIPStarRE.QPBT
