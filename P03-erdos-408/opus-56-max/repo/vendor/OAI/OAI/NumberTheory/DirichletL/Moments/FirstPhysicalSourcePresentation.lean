module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceWindowEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource

open ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CenteredMomentSecondHeightFamily CenteredMomentCanonicalFirst

local notation "O"=>ActualEisensteinCubic.O

def fixedPresentationCost :=
  (Ideal.absNorm (Ideal.span {fixedBadMask}):ℝ)*Ideal.absNorm (Ideal.span {(72:O)})

theorem fixedPresentationCost_pos : 0<fixedPresentationCost:=by
  apply mul_pos
  · exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa  using fixedBadMask_ne_zero))
  simp

theorem fixed_presentation_norm (η τ:Character)(C D)(E)
    (hM:τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span {(72:O)}*
      Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D}):
    (τ.modulus.absNorm:ℝ)=fixedPresentationCost* η.modulus.absNorm *
      ‖eisEmbedding (primeSubsetGenerator (fun P =>P.val) E)‖^2*
      ‖eisEmbedding (activeConductor C D)‖^2 :=by
  rw [hM,←Ideal.span_singleton_mul_span_singleton]
  simp only [map_mul,Nat.cast_mul,eisEmbedding_norm_sq_eq_absNorm_span,fixedPresentationCost]
  ring
