module

public import OAI.NumberTheory.DirichletL.Reflection.Matrices

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss ShortDraftCusp

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p : ι → Eis} {p₀ : κ → Eis} {N a c : Eis} {mode : Bool}

theorem controlled_static_array_eq
    (D : ControlledStratumArithmetic p N a c mode)
    (D₀ : ControlledStratumArithmetic p₀ N a c mode) (hc : c ≠ 0)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (hbad : ramifiedTraceLambda^3*c ∣ N)
    (hr : N ∣ ∏ i, p i - ∏ i, p₀ i)
    (hd : N ∣ D.matrix (fun _ => 1) 1 1 - D₀.matrix (fun _ => 1) 1 1)
    (u) (m) (I J) :
    fixedCuspArrayWithPhase s.index u
      (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ (- D.matrix (fun _ => 1) 1 1 *D.U))
        (s.modelDualNumerator u) u) m I J =
    fixedCuspArrayWithPhase s.index u
      (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ (- D₀.matrix (fun _ => 1) 1 1 *D₀.U))
        (s.modelDualNumerator u) u) m I J := by
  rw [s.fixedCuspArrayWithPhase_reflectionStaticPhase, s.fixedCuspArrayWithPhase_reflectionStaticPhase]
  have he := congrFun (show ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U = ShortDraftCusp.A4BadPhase c hc (D₀.matrix (fun _ => 1) 1 1) D₀.U by
      rw [ShortDraftCusp.A4BadPhase_as_fixed_residue, ShortDraftCusp.A4BadPhase_as_fixed_residue]
      congr 1
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (ShortDraftCRT.inverse_weight_residue_congr
            (ramifiedTraceLambda^3*c) (∏ i, p i) (∏ i, p₀ i) D.U D₀.U
            (D.matrix (fun _ => 1) 1 1) (D₀.matrix (fun _ => 1) 1 1)
            (by
                refine ⟨D.w,D.U,?_⟩
                linear_combination D.bezout) (hbad.trans hr) (by
                refine ⟨-D.w, ?_⟩
                linear_combination D.bezout) (by
                refine ⟨-D₀.w, ?_⟩
                linear_combination D₀.bezout) (hbad.trans hd)))) (s.modelDualNumerator u m I J)
  rw [A4BadPhase_as_fixed_residue,A4BadPhase_as_fixed_residue] at he
  grind
