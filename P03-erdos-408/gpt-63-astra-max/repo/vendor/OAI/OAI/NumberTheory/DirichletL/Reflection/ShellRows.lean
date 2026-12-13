module

public import OAI.NumberTheory.DirichletL.Reflection.FullDyadic
public import OAI.NumberTheory.DirichletL.Reflection.PhysicalIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CompletedDyadic CanonicalQuadraticSieve
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

lemma shell_windows_one (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
    (K P : EisIdeal) (hK : K≠0) (hP : P≠0)
    (hKr : QK/2≤𝒩 K ∧ 𝒩 K≤QK)
    (hPr : QP/2≤𝒩 P ∧ 𝒩 P≤QP)
    (j k : ℕ) (n : dualIdealDyad k) (b : dualIdealDyad j) :
    (∏ i : Fin 4, completedShellWindow (kernelLogCoordinates QK QP ((2:ℝ)^k) ((2:ℝ)^j)
      𝒩 K 𝒩 P 𝒩 n.val 𝒩 b.val i))=1 := by
  have hnorm (I : EisIdeal) (hI : I≠0) : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hn := dualIdealDyad_bounds k n.val n.property
  have hb := dualIdealDyad_bounds j b.val b.property
  apply Finset.prod_eq_one
  intro i hi
  fin_cases i <;> dsimp only [kernelLogCoordinates, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · exact completedShellWindow_log _ _ (hnorm K hK) hQK hKr.1 hKr.2
  · exact completedShellWindow_log _ _ (hnorm P hP) hQP hPr.1 hPr.2
  · exact completedShellWindow_log _ _ (hnorm n.val hn.1) (by positivity) hn.2.1 hn.2.2
  · exact completedShellWindow_log _ _ (hnorm b.val hb.1) (by positivity) hb.2.1 hb.2.2

section
variable (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (jF : φ→ℕ)
  (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) (u : Eisˣ)
  (i : ℕ×ℕ×ℕ)

theorem literalRawSeries_eq_shell_source (n : dualIdealDyad i.2.2) (b : dualIdealDyad i.2.1)
    (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
    (hKr : QK/2≤𝒩 K ∧ 𝒩 K≤QK)
    (hPr : QP/2≤𝒩 (∏ i,S.ideal i) ∧ 𝒩 (∏ i,S.ideal i)≤QP)
    (W : ℝ→ℂ) (θ X : ℝ) :
    literalRawSeries (F.reflected K hK S) D s hc (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X
      (u,i.1,⟨n.val,mem_dualIdealDyad _ _ |>.mp n.property |>.1⟩,
        ⟨b.val,mem_dualIdealDyad _ _ |>.mp b.property |>.1⟩)=
    if CubicSieve.Admissible n.val ∧ primaryGenerator b.val≠0 then
      actualKernelSourceTerm F K hK S jF D s hc u i.1 n.val b.val
        (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1) W θ X else 0 := by
  have hw := shell_windows_one QK QP hQK hQP K (∏ i,S.ideal i) hK.1
    (Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| S.ideal i) hKr hPr i.2.1 i.2.2 n b
  by_cases hp : CubicSieve.Admissible n.val ∧ primaryGenerator b.val≠0
  · have hp' : Squarefree n.val ∧ primaryGenerator n.val≠0 ∧ primaryGenerator b.val≠0 :=
      ⟨hp.1.1,hp.1.2,hp.2⟩
    rw [ite_eq_left hp]
    unfold literalRawSeries rawDualKernelTerm literalRawCoefficient actualKernelSourceTerm actualMixedCoefficient literalRawScale
    rw [ite_eq_left hp',hw]
    dsimp only
    simp only [ramifiedScale,one_mul]
    ring
  · have hp' : ¬(Squarefree n.val ∧ primaryGenerator n.val≠0 ∧ primaryGenerator b.val≠0) :=
      fun h => hp ⟨⟨h.1,h.2.1⟩,h.2.2⟩
    simp only [ite_eq_right hp,literalRawSeries,rawDualKernelTerm,literalRawCoefficient,ite_eq_right hp',zero_mul]

theorem literalDyadicBlock_eq_shell_source (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
    (hKr : QK/2≤𝒩 K ∧ 𝒩 K≤QK)
    (hPr : QP/2≤𝒩 (∏ i,S.ideal i) ∧ 𝒩 (∏ i,S.ideal i)≤QP)
    (W : ℝ→ℂ) (θ X : ℝ) :
    literalDyadicBlock (F.reflected K hK S) D s hc (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i=
      ∑ n : dualIdealDyad i.2.2, ∑ b : dualIdealDyad i.2.1,
        if CubicSieve.Admissible n.val ∧ primaryGenerator b.val≠0 then
          actualKernelSourceTerm F K hK S jF D s hc u i.1 n.val b.val
            (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1) W θ X else 0 := by
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro b hb
  exact literalRawSeries_eq_shell_source F K hK S jF D s hc u i n b QK QP hQK hQP hKr hPr W θ X

end

def reflectedNDyad (k : ℕ) : EisIdeals :=
  dualIdealDyad k |>.filter CubicSieve.Admissible

def reflectedBDyad (j : ℕ) : EisIdeals :=
  dualIdealDyad j |>.filter fun b => primaryGenerator b≠0

lemma reflectedNDyad_bounds (k : ℕ) : ∀ n∈reflectedNDyad k,
    CubicSieve.Admissible n ∧ (2:ℝ)^k/2≤𝒩 n ∧ 𝒩 n≤(2:ℝ)^k := fun n hn => ⟨Finset.mem_filter.mp hn |>.2,dualIdealDyad_bounds k n (Finset.mem_filter.mp hn).1 |>.2⟩

lemma reflectedBDyad_bounds (j : ℕ) : ∀ b∈reflectedBDyad j,
    primaryGenerator b≠0 ∧ (2:ℝ)^j/2≤𝒩 b ∧ 𝒩 b≤(2:ℝ)^j := fun b hb => ⟨Finset.mem_filter.mp hb |>.2,dualIdealDyad_bounds j b (Finset.mem_filter.mp hb).1 |>.2⟩

section
variable (A B : EisIdeals) (j k : ℕ) (f : EisIdeal→EisIdeal→ℂ)

lemma double_sum_coe :
    (∑ n : A, ∑ b : B, f n.val b.val)=∑ n∈A, ∑ b∈B, f n b := by
  rw [Finset.sum_coe_sort A (∑ b : B, f · b.val)]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_coe_sort

lemma sum_dual_mask :
    (∑ n : dualIdealDyad k, ∑ b : dualIdealDyad j,
      if CubicSieve.Admissible n.val ∧ primaryGenerator b.val≠0 then f n.val b.val else 0)=
      ∑ n : reflectedNDyad k, ∑ b : reflectedBDyad j, f n.val b.val := by
  rw [double_sum_coe (dualIdealDyad k) (dualIdealDyad j)
    fun n b => if CubicSieve.Admissible n ∧ primaryGenerator b≠0 then f n b else 0,
    double_sum_coe (reflectedNDyad k) (reflectedBDyad j) f]
  simp only [reflectedNDyad,reflectedBDyad,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hn' : CubicSieve.Admissible n
  · simp only [hn',true_and,ite_eq_left]
  · simp [*]

end

variable (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K)

theorem literalDyadicBlock_eq_filtered_source (S : PrimeFamily σ) (jF : φ→ℕ)
    (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (u : Eisˣ) (i : ℕ×ℕ×ℕ) (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
    (hKr : QK/2≤𝒩 K ∧ 𝒩 K≤QK)
    (hPr : QP/2≤𝒩 (∏ i,S.ideal i) ∧ 𝒩 (∏ i,S.ideal i)≤QP)
    (W : ℝ→ℂ) (θ X : ℝ) :
    literalDyadicBlock (F.reflected K hK S) D s hc (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i=
      ∑ n : reflectedNDyad i.2.2, ∑ b : reflectedBDyad i.2.1,
        actualKernelSourceTerm F K hK S jF D s hc u i.1 n.val b.val
          (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1) W θ X := by
  rw [literalDyadicBlock_eq_shell_source F K hK S jF D s hc u i QK QP hQK hQP hKr hPr W θ X]
  exact sum_dual_mask i.2.1 i.2.2 fun n b => actualKernelSourceTerm F K hK S jF D s hc u i.1 n b
    (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1) W θ X

variable (S : EisIdeal→PrimeFamily σ) (jF : φ→ℕ) (Pset : EisIdeals)
  (D : ∀ P : Pset, IsCoprime K P.val →
    ControlledStratumArithmetic (F.reflected K hK <| S P.val).generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) (u : Eisˣ)
  (i : ℕ×ℕ×ℕ) (QK QP : ℝ) (hQK : 0<QK) (hQP : 0<QP)
  (hKr : QK/2≤𝒩 K ∧ 𝒩 K≤QK)
  (hprod : ∀ P∈Pset, (∏ j,(S P).ideal j)=P)
  (hPr : ∀ P∈Pset, QP/2≤𝒩 P ∧ 𝒩 P≤QP) (W : ℝ→ℂ) (θ X : ℝ)
  (r aw : EisIdeal→ℂ)

def literalDyadicRow : ℂ :=
  ∑ P : {P : Pset // IsCoprime K P.val}, r K*aw P.val.val*
    literalDyadicBlock (F.reflected K hK <| S P.val.val) (D P.val P.property) s hc
      (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ)
      (CompletedHeight.normTwistedSource W θ) X u i

include hQK hQP hKr hprod hPr in
theorem literalDyadicRow_eq_physical :
    literalDyadicRow F K hK S jF Pset D s hc u i W θ X r aw=
      weightedFinitePhysicalKernelRow F K hK S jF Pset (reflectedNDyad i.2.2) (reflectedBDyad i.2.1)
        D s hc u i.1 (fun _ => completedShellWindow) QK QP ((2:ℝ)^i.2.2) ((2:ℝ)^i.2.1)
        W θ X r aw (fun _ _ => 1) := by
  unfold literalDyadicRow weightedFinitePhysicalKernelRow CoprimeSourceIndex
  simp only [Fintype.sum_prod_type,mul_one]
  apply Finset.sum_congr rfl
  intro P hP
  rw [literalDyadicBlock_eq_filtered_source F K hK (S P.val.val) jF (D P.val P.property)
    s hc u i QK QP hQK hQP hKr (by
      rw [hprod P.val.val P.val.property]
      exact hPr P.val.val P.val.property) W θ X]
  simp only [Finset.mul_sum]

end OAI.SevenEighths.InverseReflectedPhase
