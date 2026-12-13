module

public import OAI.NumberTheory.DirichletL.Moments.CommonPairedSource
public import OAI.NumberTheory.DirichletL.Moments.CommonLiveHeight

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonWindowColumn
open scoped Classical ContDiff
open HeckeFamily CanonicalQuadraticSieve CenteredMomentCommonRadialData
open CenteredMomentCommonHeightEnvelope CenteredMomentCommonPairedSource
open CenteredMomentCommonLinearSource CenteredMomentExceptionalAmplitudePair
open CenteredMomentSourceRow CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentFirstSectors CenteredMomentRowNorm CenteredMomentHeckeColumnWindow
open CenteredMomentExceptionalWholeWindow CenteredMomentSmooth

local instance {ι:Type*} : DecidableEq (ι⊕Fin 2) := Classical.decEq _

variable {ι:Type*}[Fintype ι][DecidableEq ι]

section
variable (s:Input ι) (C:HeckeIdeal) (hC:Supported C)

def columns :HeckeIdeals:=
  residualPool C hC.1 <| finiteColumns <| Fintype.piFinset s.pools

variable (R seed L:HeckeIdeal)

def coefficient (I:supportedColumns <| columns s C hC):ℂ:=
  (Real.sqrt <| volume s.toData:ℂ)⁻¹*
    (if IsCoprime C (I:HeckeIdeal) ∧ L∣(I:HeckeIdeal) then
      finiteColumnCoefficient (Fintype.piFinset s.pools)
        (profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed) <| C*I else 0)

def windowColumn (η:Character)(t θ X:ℝ)(V:ℝ→ℂ)(z:HeckeO):ℂ:=
  rowPolynomial Finset.univ (sourceGenerator <| columns s C hC)
    (fun I=>coefficient s C hC R seed L I*heightCoeff η t I*
      columnPhase V (Real.log <| 𝒩 (I:HeckeIdeal)/X) θ) z

omit [DecidableEq ι] in
theorem coefficient_polynomial (η:Character)(t:ℝ)(z:HeckeO):
    rowPolynomial Finset.univ (sourceGenerator <| columns s C hC)
      (fun I=>coefficient s C hC R seed L I*heightCoeff η t I) z=
      normalizedColumn (withHeight s η t) C hC R seed L z:=by
  unfold normalizedColumn sourceColumn
  simp only [coefficient,mul_assoc,rowPolynomial_factor,Input.pools,columns]
  rfl

end

theorem sourceGenerator_span (S:HeckeIdeals)(I:supportedColumns S):
    ⟮sourceGenerator S I⟯=(I:HeckeIdeal):=
  primary_span_supported I (Finset.mem_filter.mp I.property).2

omit [DecidableEq ι] in
theorem whole_window_pair (s v:Input ι)(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (R seed:HeckeIdeal)(Ds:HeckeIdeals)(μ:HeckeIdeal→ℂ)(rows:Finset HeckeO)
    (η τ:Character)(t₁ t₂ θ₁ θ₂ X Y:ℝ)(hX:0<X)(hY:0<Y)
    (V₁ V₂:ℝ→ℂ)(hc₁:HasCompactSupport V₁)(hc₂:HasCompactSupport V₂)
    (hs₁:ContDiff ℝ ∞ V₁)(hs₂:ContDiff ℝ ∞ V₂)(J₁ J₂:ℕ)(E:ℝ)(hE:0≤E)
    (hpair:∀u w:ℝ,(∑L∈Ds,‖μ L‖*∑z∈rows,
      ‖normalizedColumn (withHeight s η <| t₁+2*Real.pi*(u-θ₁)) C hC R seed L z‖*
      ‖normalizedColumn (withHeight v τ <| t₂+2*Real.pi*(w-θ₂)) D hD R seed L z‖)≤
        E*(1+‖u‖)^J₁*(1+‖w‖)^J₂):
    (∑L∈Ds,‖μ L‖*∑z∈rows,
      ‖windowColumn s C hC R seed L η t₁ θ₁ X V₁ z‖*
      ‖windowColumn v D hD R seed L τ t₂ θ₂ Y V₂ z‖)≤
      E*(∫u:ℝ,(1+‖u‖)^J₁*‖columnDensity V₁ hc₁ hs₁ u‖)*
        (∫w:ℝ,(1+‖w‖)^J₂*‖columnDensity V₂ hc₂ hs₂ w‖):=by
  have hh:=whole_plain_window_pair Ds μ rows Finset.univ Finset.univ
    (sourceGenerator <| columns s C hC) (sourceGenerator <| columns v D hD)
    (sourceGenerator_supported _) (sourceGenerator_supported _)
    (coefficient s C hC R seed) (coefficient v D hD R seed) η τ t₁ t₂ θ₁ θ₂ X Y hX hY
    V₁ V₂ hc₁ hc₂ hs₁ hs₂ J₁ J₂ E hE ?_
  · simpa only [sourceGenerator_span,windowColumn] using hh
  · intro u w
    simpa only [sourceGenerator_span,coefficient_polynomial] using hpair u w

end OAI.SevenEighths.CenteredMomentCommonWindowColumn
