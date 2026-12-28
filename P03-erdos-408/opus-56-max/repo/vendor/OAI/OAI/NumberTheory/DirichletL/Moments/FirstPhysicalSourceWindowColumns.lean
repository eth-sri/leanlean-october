module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceCanonicalData
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceWindow
public import OAI.NumberTheory.DirichletL.Moments.ConjugateWindow

public section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource

open ActualEisensteinCubic ConcreteTraceCRT

lemma element_norm (Q C)(hC:C≠0)(S)(I):
    ‖eisEmbedding (element Q C hC S I)‖^2= Ideal.absNorm (I:Ideal O) :=by
  rw [eisEmbedding_norm_sq_eq_absNorm_span,element_span]
