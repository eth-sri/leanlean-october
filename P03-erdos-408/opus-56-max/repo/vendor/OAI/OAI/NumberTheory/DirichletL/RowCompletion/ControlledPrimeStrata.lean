module

public import OAI.NumberTheory.DirichletL.Eisenstein.ReflectionFibers

public section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace CubicEisenstein

lemma theta_lifted_phase (c:Eis) (hc:c≠0) (lift n:Eis) :
    ShortDraftTrace.breveE (-cuspFrequency n*(eisLam^2*eisEmbedding lift/eisEmbedding c))=
      quotientTrace c hc (Ideal.Quotient.mk _ lift*Ideal.Quotient.mk _ n) := by
  rw [←map_mul]
  simp only [quotientTrace,eisTraceModChar,IdealGaussCRT.traceModChar_mk]
  congr 1
  unfold cuspFrequency
  rw [map_mul]
  have hc0:=eisEmbedding_ne_zero hc
  have hl:=eisLam_ne_zero
  field_simp
  linear_combination -(eisEmbedding n*eisEmbedding lift)*TraceLambdaPhase.eisLam_sq

variable {ι : Type*}

lemma breveE_finset_sum (s) (z:ι→ℂ) :
    ShortDraftTrace.breveE (∑i∈s,z i)=∏i∈s,ShortDraftTrace.breveE (z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

lemma ControlledStratumArithmetic.datum_fourier_phase [Fintype ι]
    {p:ι→Eis} {N a0 c0 } {mode }
    (D:ControlledStratumArithmetic p N a0 c0 mode)
    (hN: 9 *c0∣N) (hr:lambda^2∣ ∏i,p i -1)
    (hbase:if mode then lambda^2∣a0-1 else lambda^2∣c0-1)
    (s)
    (hp:∀i,p i≠0) (hc0:c0≠0) (v:∀i,(Eis⧸Ideal.span {p i})ˣ) (n:Eis) :
    ShortDraftTrace.breveE (-cuspFrequency n*(D.datum hN hr hbase s hp hc0 v).point)=
      ShortDraftTrace.breveE (-cuspFrequency n*(eisEmbedding a0/eisEmbedding c0))*
        ∏i,quotientTrace (p i) (hp i) ((v i:Eis⧸Ideal.span {p i})*Ideal.Quotient.mk _ n) := by
  rw [D.datum_point, show -cuspFrequency n*(eisEmbedding a0/eisEmbedding c0+ eisLam^2*∑i,eisEmbedding (D.lift v i)/eisEmbedding (p i))= -cuspFrequency n*(eisEmbedding a0/eisEmbedding c0)+ ∑i,-cuspFrequency n*(eisLam^2*eisEmbedding (D.lift v i)/eisEmbedding (p i)) by
      simp only [Finset.mul_sum,neg_mul,mul_add]
      ring,AddChar.map_add_eq_mul,breveE_finset_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [theta_lifted_phase,D.lift_residue]
