module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicBridge
public import OAI.NumberTheory.DirichletL.Hecke.DetectorFinite

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.HeckeDetectorDyadicBridge

open ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

variable (U : ℝ)

def fourierSet : Finset (Ideal O) := idealsUpTo ⌈16*U⌉₊

lemma fourierSet_nonzero (J) (hJ : J∈fourierSet U) : J≠0 := by
  have hn := (mem_idealsUpTo.mp hJ).1
  grind

lemma annular_covered (D) (hD : 0<D) (hDU : D≤8*U)
    (W : ℝ→ℂ) (hW : ∀ x : ℝ, 2≤x → W x=0)
    (J) (hJ : J≠0) (hw : W ((J.absNorm : ℝ)/D)≠0) :
    J∈fourierSet U := by
  apply mem_idealsUpTo.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hJ),?_⟩
  have hn : J.absNorm≤16*U := by
    have hh := (div_lt_iff₀ hD).mp (show (J.absNorm : ℝ)/D<2 by grind)
    linarith
  exact_mod_cast hn.trans (Nat.le_ceil (16*U))

lemma scales_le_eight_terminal (j k)
    (hprod : 2 ^j* 2 ^k<8*U) :
    2 ^j≤8*U ∧ 2 ^k≤8*U := by
  have hj : 1≤(2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hk : 1≤(2 : ℝ)^k := one_le_pow₀ (by norm_num)
  constructor
  · nlinarith
  nlinarith
