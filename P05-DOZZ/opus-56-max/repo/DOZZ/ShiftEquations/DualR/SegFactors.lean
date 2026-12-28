module

public import DOZZ.ShiftEquations.DualR.ShiftGood
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- A complexified real segment of charge triples. -/
def segT (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (t : ℂ) : Fin 3 → ℂ :=
  ![segC a₀ a₁ t, segC b₀ b₁ t, segC c₀ c₁ t]

variable {Ω : Type*} {R : ℂ → ℂ} [MeasurableSpace Ω] {V : Set (Fin 3 → ℂ)} {h : ℝ} {P : Measure Ω}
  (hV : IsOpen V) {M : Ω → Measure ℂ} {γ : ℝ} {f : (Fin 3 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f V)
  {a₀ μ : ℝ} (hμ : 0 < μ) {a₁ : ℝ}
  (hfeq : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → f (complexifyNCharges α) = (unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) : ℂ))
  {b₀ b₁ c₀ c₁ t : ℝ}

theorem differentiable_segT :
    Differentiable ℂ (segT a₀ a₁ b₀ b₁ c₀ c₁) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_segC a₀ a₁
  · exact differentiable_segC b₀ b₁
  · exact differentiable_segC c₀ c₁

theorem vec3_ofReal (a b c : ℝ) :
    (![(a : ℂ), (b : ℂ), (c : ℂ)] : Fin 3 → ℂ) = complexifyNCharges ![a, b, c] := by
  funext i
  fin_cases i <;> simp [complexifyNCharges]

theorem segT_ofReal :
    segT a₀ a₁ b₀ b₁ c₀ c₁ t =
      complexifyNCharges ![a₀ + t * (a₁ - a₀), b₀ + t * (b₁ - b₀), c₀ + t * (c₁ - c₀)] := by
  unfold segT
  grind [segC_ofReal, vec3_ofReal]

theorem segT_one :
    segT a₀ a₁ b₀ b₁ c₀ c₁ 1 = complexifyNCharges ![a₁, b₁, c₁] := by
  unfold segT
  simp [segC_one, vec3_ofReal]

/-- Real points of a segment between two extended Seiberg triples lie in any open set containing
the complexified extended Seiberg domain. -/
theorem segT_mem (hγ : 0 < γ) (hVmem : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V) (h₀ : ExtendedSeiberg3 γ a₀ b₀ c₀) (h₁ : ExtendedSeiberg3 γ a₁ b₁ c₁) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segT a₀ a₁ b₀ b₁ c₀ c₁ t ∈ V := by
  rw [segT_ofReal]
  exact hVmem _ (extendedSeiberg3_segment hγ h₀ h₁ ht0 ht1)

include hμ hfeq

/-- The continued structure constant at a real point of a segment. -/
theorem segH_ofReal (h : ExtendedSeiberg3 γ (a₀ + t * (a₁ - a₀)) (b₀ + t * (b₁ - b₀)) (c₀ + t * (c₁ - c₀))) :
    structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ t) =
       structureConstant P M γ μ (a₀ + t * (a₁ - a₀)) (b₀ + t * (b₁ - b₀))
        (c₀ + t * (c₁ - c₀))  := by
  rw [segT_ofReal]
  exact structureConstantH_complexify hμ (hfeq _ h)

/-- The continued structure constant at the end of a segment. -/
theorem segH_one (h : ExtendedSeiberg3 γ a₁ b₁ c₁) :
    structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ 1) =
       structureConstant P M γ μ a₁ b₁ c₁  := by
  rw [segT_one]
  exact structureConstantH_complexify hμ (hfeq _ h)

omit hfeq

include hV hf

/-- The continued structure constant is meromorphic along a segment, on the preimage of the
holomorphy domain. -/
theorem segH_meromorphicOn :
    MeromorphicOn (fun t => structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ t))
      (segT a₀ a₁ b₀ b₁ c₀ c₁ ⁻¹' V) :=
  meromorphicOn_structureConstantH_comp hV hf hμ  differentiable_segT 

/-- The continued structure constant is analytic at the end of a segment when `Γ` is analytic at
the `s`-parameter of the endpoint. -/
theorem segH_analyticAt_one (hmem : complexifyNCharges ![a₁, b₁, c₁] ∈ V) (hs : AnalyticAt ℂ Complex.Gamma (sExp γ a₁ b₁ c₁)) :
    AnalyticAt ℂ (fun t => structureConstantH f γ μ (segT a₀ a₁ b₀ b₁ c₀ c₁ t)) 1 := by
  refine analyticAt_structureConstantH_comp' _ hV hf hμ  differentiable_segT  (by rw [segT_one]; assumption) ?_
  rw [segT_one, sExpC_complexify]
  assumption

omit hμ hV hf

/-- A strip-meromorphic function along a real segment. -/
theorem segR_meromorphicOn (hR : MeromorphicOn R (horizontalStrip h)) :
    MeromorphicOn (fun t => R (segC a₀ a₁ t)) (segC a₀ a₁ ⁻¹' horizontalStrip h) :=
  fun t ht => (hR _ ht).comp_analyticAt  (analyticAt_segC a₀ a₁ t)

/-- A function analytic at the endpoint is analytic along the segment at `t = 1`. -/
theorem segR_analyticAt_one (hR : AnalyticAt ℂ R a₁) :
    AnalyticAt ℂ (fun t => R (segC a₀ a₁ t)) 1 :=
  AnalyticAt.comp_of_eq   hR (analyticAt_segC a₀ a₁ 1) (segC_one a₀ a₁)

/-- Real parameters of a segment map into a strip. -/
theorem segC_mem_horizontalStrip (hh : 0 < h) :
    segC a₀ a₁ t ∈ horizontalStrip h := by
  grind [segC_ofReal, ofReal_mem_horizontalStrip]

end DOZZ.Proofs
