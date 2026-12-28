module

public import Mathlib.Tactic.NormNum
public meta import Lean.Elab.SyntheticMVars

/-!
# `auto`: application with automatic side conditions
-/

public section

/-- `auto f a b` is the application `f a b` with its missing arguments inserted.  Hypotheses that are
left out (at the end, or by writing `_`) are found in the context or proved by automation. -/
syntax:lead (name := autoApp) "auto " term:lead : term

open Lean Elab Term Meta in
@[term_elab autoApp] meta def elabAutoApp : TermElab := fun stx ty? => do
  let f := stx[1]
  let e ← elabTerm (← if f.isOfKind ``Parser.Term.app then
    `($(⟨f[0]⟩) $(f[1].getArgs.map (⟨·⟩))* ..) else `($(⟨f⟩) ..)) ty?
  for m in ← getMVarsNoDelayed e do
    if (← m.getKind) matches .natural then
      if ← isProp (← m.getType) then
        m.assign (← mkTacticMVar (← m.getType)
          (← `(by first | assumption | omega | decide | (norm_num; done) | grind)) .term)
  return e
