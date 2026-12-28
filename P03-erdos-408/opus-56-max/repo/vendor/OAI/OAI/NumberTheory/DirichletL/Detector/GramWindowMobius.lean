module

public import OAI.NumberTheory.DirichletL.Detector.GramMobiusPool
public import OAI.NumberTheory.DirichletL.Detector.GramMobiusLattice
public import OAI.NumberTheory.DirichletL.Detector.GramShell

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

lemma primary_norm (I : SupportedIdeal) :
    ‖eisEmbedding (primaryGenerator I.val)‖^2=(Ideal.absNorm I.val:ℝ) := by
  rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,
    (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).1]

lemma shell_dilated_column (D I) (N) :
    Ideal.absNorm (supportedIdealProduct D I).val /N=
      ‖eisEmbedding (primaryGenerator I.val)‖^2/(N/Ideal.absNorm D.val) := by
  rw [primary_norm,supported_dilation_norm,Nat.cast_mul]
  grind

lemma shell_window_support (W) (hW : HasCompactSupport W) (N) (hN : 0<N)
    (U) (v T) (I J : SupportedIdeal)
    (h : I∉lowGaussColumns W hW N hN ∨ J∉lowGaussColumns W hW N hN) :
    shellProfile W v U T (Ideal.absNorm I.val /N) (Ideal.absNorm J.val /N)=0 := by
  rcases h with h|h
  · apply shellProfile_zero_left
    simpa only [lowGaussColumns_mem,not_not] using h
  · apply shellProfile_zero_right
    simpa only [lowGaussColumns_mem,not_not] using h
