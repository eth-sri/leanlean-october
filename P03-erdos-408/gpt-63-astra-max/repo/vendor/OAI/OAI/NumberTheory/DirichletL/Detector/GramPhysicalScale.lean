module

public import OAI.NumberTheory.DirichletL.Detector.GramMobiusLattice
public import OAI.NumberTheory.DirichletL.Detector.GramNonexceptionalBlock

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open ConcreteTraceCRT

def frequencyScale (C : SupportedIdeal) (k : Eis) (Y Q : ℝ) : ℝ :=
  𝒩 C.val*‖eisEmbedding k‖^2/(Y^2/Q)

variable (N : ℝ) (hN : 0<N) (m : Eis×Eis)
include hN

lemma physicalPoint_first_norm :
    ‖WithLp.ofLp (ProbeGramLatticeDecay.physicalPoint N m) |>.1‖^2=‖eisEmbedding m.1‖^2/N := by
  simp only [ProbeGramLatticeDecay.physicalPoint,ProbeGramLatticeDecay.point,WithLp.ofLp_toLp]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.sqrt_pos.mpr hN,div_pow,Real.sq_sqrt hN.le]

lemma physicalPoint_second_norm :
    ‖WithLp.ofLp (ProbeGramLatticeDecay.physicalPoint N m) |>.2‖^2=‖eisEmbedding m.2‖^2/N := by
  simp only [ProbeGramLatticeDecay.physicalPoint,ProbeGramLatticeDecay.point,WithLp.ofLp_toLp]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.sqrt_pos.mpr hN,div_pow,Real.sq_sqrt hN.le]

end OAI.SevenEighths.ProbeGramCommon
