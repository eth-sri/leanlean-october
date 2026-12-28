module

public import OAI.NumberTheory.DirichletL.Descent.SecondSquarefree

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic

open scoped Classical

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal]

omit [DecidableEq ι] in
theorem rowCoprimeMask_radical_generator (S) (a) :
    rowCoprimeMask (fun i => Ideal.span {p i}) S a =
      rowCoprimeMask (fun i => Ideal.span {p i}) S
        (ConcretePrimeRowBridge.idealGenerator (Ideal.span {a}).radical) := by
  have he (i : ι) : a ∈ Ideal.span {p i} ↔
      ConcretePrimeRowBridge.idealGenerator (Ideal.span {a}).radical ∈ Ideal.span {p i} := by
    rw [←Ideal.span_singleton_le_iff_mem,←Ideal.span_singleton_le_iff_mem,
      ConcretePrimeRowBridge.span_idealGenerator]
    exact (inferInstance : (Ideal.span {p i}).IsPrime).radical_le_iff.symm
  simp only [rowCoprimeMask,he]

def actualSecondRadicalPuncture (m : Eis) (γ : InverseSecondFibers.OuterTriple) : Eis :=
  ConcretePrimeRowBridge.idealGenerator (Ideal.span {actualSecondPuncture m γ}).radical

theorem radical_product_norm_le (I J B R : Ideal Eis) (hI : I ≠ 0) (hB : B ≠ 0)
    (hR : R ≠ 0) (hBJ : B ≤ J.radical) :
    Ideal.absNorm (I*J*R).radical ≤
      (Ideal.absNorm I.radical : ℝ)*Ideal.absNorm B*Ideal.absNorm R := by
  have hb := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
    (mul_ne_zero (mul_ne_zero (show I.radical ≠ 0 by
        intro he
        apply hI
        exact le_antisymm (he ▸ Ideal.le_radical) bot_le) hB) hR))) (Ideal.absNorm_dvd_absNorm_of_le (show I.radical*B*R ≤ (I*J*R).radical by
        rw [Ideal.radical_mul,Ideal.radical_mul]
        refine le_inf (le_inf (Ideal.mul_le_left.trans Ideal.mul_le_left) ((Ideal.mul_le_left.trans Ideal.mul_le_right).trans hBJ)) (Ideal.mul_le_right.trans Ideal.le_radical)
        ))
  simpa  using show (Ideal.absNorm (I*J*R).radical : ℝ) ≤
    Ideal.absNorm (I.radical*B*R) from by exact_mod_cast hb

variable (m : Eis) (γ : InverseSecondFibers.OuterTriple)

def actualSecondInheritedPuncture  :=
  actualSecondPuncture (m*ConcretePrimeRowBridge.idealGenerator γ.quotient) γ

def actualSecondInheritedRadicalPuncture  :=
  actualSecondRadicalPuncture (m*ConcretePrimeRowBridge.idealGenerator γ.quotient) γ
