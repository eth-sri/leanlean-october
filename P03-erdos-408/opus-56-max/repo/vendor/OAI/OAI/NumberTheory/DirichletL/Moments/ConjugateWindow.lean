module

public import OAI.NumberTheory.DirichletL.Moments.HeckeColumnWindow

public section

namespace OAI.SevenEighths.CenteredMomentConjugateWindow

open FourierBridge CenteredMomentSmooth

theorem star_logPhase (t u) : star (logPhase t u)=logPhase (-t) u := by
  simp only [logPhase,Complex.star_def,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  simp

theorem star_columnPhase (V) (u t) :
    star (columnPhase V u t)=columnPhase (fun x => star (V x)) u (-t) := by
  rw [columnPhase,star_mul,star_logPhase,columnPhase,mul_comm]
  congr 1
  simp only [rootWindow,Complex.star_def,map_div₀,Complex.conj_ofReal]
