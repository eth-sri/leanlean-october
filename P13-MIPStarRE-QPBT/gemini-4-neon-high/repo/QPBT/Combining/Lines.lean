module

public import QPBT.Combining.Lines.Construction
public import QPBT.Combining.Lines.ConsistencyPositivity
public import QPBT.Combining.Lines.PairStateConsistencyTransport
public import QPBT.Combining.Lines.SubLine
public import QPBT.Combining.Points
public import QPBT.Combining.Witnesses
public import QPBT.Games.RestrictedAverage

@[expose] public section

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

theorem exists_combinedLinesWitness_ofPointsWitness (deltaQ : ℝ → ℝ) (hdeltaQ : IsPolyErr deltaQ) :
    ∃ deltaP : ℝ → ℝ → ℝ, IsPolyErr₂ deltaP ∧
      ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε)
        (points : CombinedPointsWitness S (deltaQ ε)),
        Nonempty (CombinedLinesWitness S points (deltaP ε (((P.m * P.d : ℕ) : ℝ) / (P.q : ℝ)))) := by
  obtain ⟨deltaP, hdeltaP, hconsistent⟩ := combined_line_measurement_consistency deltaQ hdeltaQ
  exact ⟨deltaP, hdeltaP, fun P ε S points => ⟨{
    T := S.combinedLineMeasurement
    axis_degree_X := S.combinedLineMeasurement_axis_degree_X
    axis_degree_Z := S.combinedLineMeasurement_axis_degree_Z
    consistent := hconsistent P ε S points }⟩⟩

end

end MIPStarRE.QPBT
