module

public import OAI.NumberTheory.DirichletL.Detector.GramClassification
public import OAI.NumberTheory.DirichletL.Detector.GramLatticeWindow

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open RayFourExpansion ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

def canonicalLatticeBlock (S : Finset Id) (hS : ∀p∈S,p.IsMaximal) (σ)
    (C) (k) (d) (W) (U)
    (v T N)  :=
  ∑'m : O×O,canonicalJoint S hS σ C k (d*m.1) (d*m.2)*
    shellProfile W v U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N)
