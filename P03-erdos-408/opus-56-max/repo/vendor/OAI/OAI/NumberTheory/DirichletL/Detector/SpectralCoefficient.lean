module

public import OAI.NumberTheory.DirichletL.Detector.CoefficientDirect
public import OAI.NumberTheory.DirichletL.Detector.SpectralSeparation

public section

namespace OAI.SevenEighths.ProbePhysical

open ActualEisensteinCubic CanonicalQuadraticSieve CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

lemma rayMask_supported (a : O) (ha : Supported (Ideal.span {a})) : RayFourExpansion.rayMask a=1 := by
  let : (Ideal.span {(2:O)}).IsMaximal := by
    simpa only [cubicTwoIdeal,Ideal.span_singleton_neg] using cubicTwoIdeal_isMaximal
  let : Field (O⧸Ideal.span {(2:O)}) := Ideal.Quotient.field _
  exact ite_eq_left ((isUnit_quotient_span_iff 4 a).mpr (by simpa only [show (2:O)^2=4 by norm_num] using ((show IsCoprime (2:O) a by
      apply (isUnit_quotient_span_iff _ _).mp
      apply isUnit_iff_ne_zero.mpr
      intro hz
      exact ((supported_span_iff a).mp ha).2
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))).pow_left : IsCoprime ((2:O)^2) a)))
