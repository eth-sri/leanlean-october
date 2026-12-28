module

public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateDepth
public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateTriples

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

def actualDepth (Mmax cutoff : ℝ)  := ⌈2*Mmax/(3*cutoff)⌉₊+1
