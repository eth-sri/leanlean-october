module

public import OAI.NumberTheory.DirichletL.Reflection.ShellDomains

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

open scoped Classical

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K) (S : Ideal Eis→PrimeFamily σ) (jF : φ→ℕ) (Pset : Finset (Ideal Eis)) (D : ∀ P : Pset, IsCoprime K P.val → ControlledStratumArithmetic (F.reflected K hK (S P.val)).generator N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0) (u : Eisˣ) (i : ℕ×ℕ×ℕ)

def literalDyadicRow (W) (θ X) (r aw : Ideal Eis→ℂ)  :=
  ∑ P : {P : Pset // IsCoprime K P.val}, r K*aw P.val.val*
    literalDyadicBlock (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc
      (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ)
      (CompletedHeight.normTwistedSource W θ) X u i

theorem literalDyadicRow_eq_physical (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
    (hKr : QK/2≤ Ideal.absNorm K ∧ Ideal.absNorm K ≤QK)
    (hprod : ∀ P∈Pset, ∏ j,(S P).ideal j =P)
    (hPr : ∀ P∈Pset, QP/2≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤QP)
    (W) (θ X) (r aw) :
    literalDyadicRow F K hK S jF Pset D s hc u i W θ X r aw=
      weightedFinitePhysicalKernelRow F K hK S jF Pset (reflectedNDyad i.2.2) (reflectedBDyad i.2.1)
        D s hc u i.1 (fun _ => completedShellWindow) QK QP (2 ^i.2.2) (2 ^i.2.1)
        W θ X r aw (fun _ _ => 1) := by
  unfold literalDyadicRow weightedFinitePhysicalKernelRow CoprimeSourceIndex
  simp only [Fintype.sum_prod_type,mul_one]
  apply Finset.sum_congr rfl
  intro P hP
  rw [show literalDyadicBlock (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i= ∑ n : reflectedNDyad i.2.2, ∑ b : reflectedBDyad i.2.1, actualKernelSourceTerm F K hK (S P.val.val) jF (D P.val P.property) s hc u i.1 n.val b.val (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1) W θ X by
      have hPr : QP/2≤(Ideal.absNorm (∏ i,(S P.val.val).ideal i):ℝ) ∧ (Ideal.absNorm (∏ i,(S P.val.val).ideal i):ℝ)≤QP := (by grind)
      rw [show literalDyadicBlock (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i= ∑ n : dualIdealDyad i.2.2, ∑ b : dualIdealDyad i.2.1, if CubicSieve.Admissible n.val ∧ primaryGenerator b.val≠0 then actualKernelSourceTerm F K hK (S P.val.val) jF (D P.val P.property) s hc u i.1 n.val b.val (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1) W θ X else 0 by
          apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_congr rfl
          intro b hb
          have hw := shell_windows_one QK QP hQK hQP K _ hK.1
            (Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne ((S P.val.val).ideal i))) hKr hPr i.2.1 i.2.2 n b
          by_cases hp : CubicSieve.Admissible n.val ∧ primaryGenerator b.val≠0
          · rw [ite_eq_left hp]
            unfold literalRawSeries rawDualKernelTerm literalRawCoefficient actualKernelSourceTerm actualMixedCoefficient literalRawScale
            rw [ite_eq_left (show Squarefree n.val ∧ primaryGenerator n.val≠0 ∧ primaryGenerator b.val≠0 from ⟨hp.1.1,hp.1.2,hp.2⟩),hw]
            dsimp only
            simp only [OAI.CompletedDyadic.ramifiedScale,one_mul]
            ring
          · simp only [ite_eq_right hp,literalRawSeries,rawDualKernelTerm,literalRawCoefficient,ite_eq_right (show ¬(Squarefree n.val ∧ primaryGenerator n.val≠0 ∧ primaryGenerator b.val≠0) from fun h => hp ⟨⟨h.1,h.2.1⟩,h.2.2⟩),zero_mul]]
      rw [double_sum_coe _ _
        (fun n b => if CubicSieve.Admissible n ∧ primaryGenerator b≠0 then (fun n b => actualKernelSourceTerm F K hK (S P.val.val) jF (D P.val P.property) s hc u i.1 n b (fun _ => completedShellWindow) QK QP (2^i.2.2) (2^i.2.1) W θ X) n b else 0),
        double_sum_coe _ _ (fun n b => actualKernelSourceTerm F K hK (S P.val.val) jF (D P.val P.property) s hc u i.1 n b (fun _ => completedShellWindow) QK QP (2^i.2.2) (2^i.2.1) W θ X)]
      simp only [reflectedNDyad,reflectedBDyad,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hn' : CubicSieve.Admissible n
      · grind
      · simp only [hn',false_and,ite_false,Finset.sum_const_zero]]
  simp only [Finset.mul_sum]
