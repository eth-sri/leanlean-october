module

public import OAI.NumberTheory.DirichletL.Descent.FirstEnergy

public section

namespace OAI.SevenEighths.InverseMoment

open FourierBridge

noncomputable section

theorem firstOuterPhase_norm (h : Fin 9 → ℝ) (a) :
    ‖firstOuterPhase h a‖ = 1 := by
  simp [firstOuterPhase,norm_prod,logPhase_norm]
