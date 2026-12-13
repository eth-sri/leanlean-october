module

public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateTriples

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical

def actualDepth (Mmax cutoff : ℝ) : ℕ := ⌈2*Mmax/(3*cutoff)⌉₊+1
lemma actualDepth_pos (Mmax cutoff : ℝ) : 0<actualDepth Mmax cutoff := Nat.succ_pos _

end OAI.SevenEighths.InverseMoment
