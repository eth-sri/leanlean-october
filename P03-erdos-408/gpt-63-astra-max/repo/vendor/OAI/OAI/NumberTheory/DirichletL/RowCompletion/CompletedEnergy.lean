module

public import OAI.NumberTheory.DirichletL.Eisenstein.UnitNormalization

@[expose] public noncomputable section

namespace OAI
open MulChar
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CompletedGauss

section

lemma embedding_lambda_ne_zero : eisEmbedding lambda≠0 :=
  by
    intro hz
    apply PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero
    apply ConcreteTraceCRT.eisEmbedding_injective
    simpa using hz

end

def paperLambda : ActualEisensteinCubic.O := 1+2*omega

def paperLambdaUnit : ActualEisensteinCubic.Oˣ where
  val := -omega
  inv := -omega^2
  val_inv := by
    calc
      (-omega)*(-omega^2)=omega^3:=by ring
      _=1:=omega_primitive.pow_eq_one
  inv_val := by
    calc
      (-omega^2)*(-omega)=omega^3:=by ring
      _=1:=omega_primitive.pow_eq_one

lemma paperLambda_eq : paperLambda=paperLambdaUnit.val*lambda := by
  change (1+2*omega:ActualEisensteinCubic.O)=(-omega)*(omega-1)
  have hw:=omega_primitive.geom_sum_eq_zero (by decide : 1<(3:ℕ))
  norm_num [Finset.sum_range_succ] at hw
  linear_combination hw

end CompletedGauss

namespace QuadraticAllOddCRT
open FiniteGaussPhase hiding O

def character (P : EisIdeal) [P.IsMaximal] : MulChar (ActualEisensteinCubic.O⧸P) ℂ := by
  letI : Field <| ActualEisensteinCubic.O⧸P:=Ideal.Quotient.field P
  letI : Fintype <| ActualEisensteinCubic.O⧸P:=Fintype.ofFinite _
  exact quadraticChar (ActualEisensteinCubic.O⧸P) |>.ringHomComp <| Int.castRingHom ℂ

theorem normalized_prime_eq_square_sum (p : ActualEisensteinCubic.O) (hp : p≠0)
    [⟮p⟯.IsMaximal] (hc : ringChar (ActualEisensteinCubic.O⧸⟮p⟯)≠2) :
    ConcreteBreveE.normalizedTraceGauss p hp (character ⟮p⟯)=
      quadraticGammaO p hp := by
  let : Field <| ActualEisensteinCubic.O⧸⟮p⟯:=Ideal.Quotient.field _
  let : Fintype <| ActualEisensteinCubic.O⧸⟮p⟯:=Fintype.ofFinite _
  let ψ:=eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates p hp
  have hψ:ψ≠1:=by
    simpa only [AddChar.mulShift_one] using GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp (a:=1) one_ne_zero
  change gaussSum (character ⟮p⟯) ψ/(‖eisEmbedding p‖:ℂ)=
    (∑x:ActualEisensteinCubic.O⧸⟮p⟯,ψ (x^2))/(‖eisEmbedding p‖:ℂ)
  congr 1
  exact ShortDraftQuadraticGauss.quadratic_gauss_as_square_phase ψ hc hψ

variable {ι : Type*} [Fintype ι] (p : ι→ActualEisensteinCubic.O) (hp : ∀i,p i≠0)
  [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hc : ∀i,ringChar (ActualEisensteinCubic.O⧸⟮p i⟯)≠2)
include hcop hc

theorem normalized_product_eq_square_sum :
    normalizedProductTraceGauss p hp hcop (fun i=>character ⟮p i⟯)=
      quadraticGammaO (∏i,p i) (Finset.prod_ne_zero_iff.mpr fun i _=>hp i) := by
  let c:=∏i,p i
  have hc0:c≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hp i
  let :=finite_quotient_span hc0
  let : Fintype <| ActualEisensteinCubic.O⧸⟮c⟯:=Fintype.ofFinite _
  let (i:ι) : Fintype <| ActualEisensteinCubic.O⧸⟮p i⟯:=Fintype.ofFinite _
  let (i:ι) : Field <| ActualEisensteinCubic.O⧸⟮p i⟯:=Ideal.Quotient.field _
  let e:=productElementCRT p hcop
  let ψ:=eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc0
  change (∑x:ActualEisensteinCubic.O⧸⟮c⟯,(∏i,character ⟮p i⟯ (e x i))*ψ x)/(‖eisEmbedding c‖:ℂ)=
    (∑x:ActualEisensteinCubic.O⧸⟮c⟯,ψ (x^2))/(‖eisEmbedding c‖:ℂ)
  congr 1
  exact IdealGaussCRT.quadratic_gauss_finite_crt_eq_square_sum
    (ActualEisensteinCubic.O⧸⟮p ·⟯) e ψ (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc0) hc

theorem quadraticGamma_product :
    quadraticGammaO (∏i,p i) (Finset.prod_ne_zero_iff.mpr fun i _=>hp i)=
      ∏i,character ⟮p i⟯ (Ideal.Quotient.mk ⟮p i⟯ <| cofactor p i)*
        quadraticGammaO (p i) (hp i) := by
  rw [←normalized_product_eq_square_sum p hp hcop hc,normalizedProductTraceGauss_crt]
  apply Finset.prod_congr rfl
  intro i hi
  rw [normalized_prime_eq_square_sum _ _ <| hc i]

end QuadraticAllOddCRT

end OAI
