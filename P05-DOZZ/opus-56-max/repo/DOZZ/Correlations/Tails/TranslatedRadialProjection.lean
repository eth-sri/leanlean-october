module

public import DOZZ.Correlations.Tails.TranslatedField
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xc : Ω → ℂ → ℝ → ℝ}
  (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
  (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (z : ℂ)

include hm in
theorem translated_circle_jointMeasurable :
    Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 (z+p.2.1) p.2.2 - Xc p.1 z 0  :=
  (hm.comp (measurable_fst.prodMk
    ((measurable_const.add measurable_snd.fst).prodMk measurable_snd.snd))).sub
      (hm.comp (measurable_fst.prodMk (measurable_const (a := (z,(0 : ℝ))))))

include hcont

theorem translated_circle_continuous :
    ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω (z+p.1) p.2 - Xc ω z 0  := by
  filter_upwards [hcont] with ω hω
  fun_prop

include hm

/-- The literal off-center radial path and the projected translated chaos form a genuine
source projection. In particular the complete radial path is independent of the lateral chaos. -/
theorem translated_radial_sourceProjection {X : Ω → Distr} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {N : Ω → Measure ℂ} (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
    IsSourceLateralProjection P (translatedField X Xc z) γ N
      (fun ω => lateralProjectedGMC γ (originRadialPath Uc ω) (N ω)) ∧
       ∀ᵐ ω ∂P, ∀ s , originRadialPath Uc ω s = Xc ω z s - Xc ω z 0  := by
  let Uc ω x r := Xc ω (z+x) r - Xc ω z 0
  have hU := translated_field_isEquatorGFF hX hc z
  have hcU := translated_field_circleAverage hX hc z
  have hcontU := translated_circle_continuous hcont z
  have hA := originRadialPath_aemeasurable hcU hcontU
  have hB := originRadialPath_isBrownian hU hcU hcontU
  constructor
  · refine ⟨hU, hN, originRadialPath Uc, ⟨Uc, hcU, ?_⟩, hA,
      originRadialPath_zero_ae hcU hcontU, hB.1, hB.2,
      originRadialPath_halves_indep hU hcU hcontU, lateralProjectedGMC_aemeasurable  hA (equatorGFF_GMC_aemeasurable hU hγ hγ2 hN) hN.1, lateralProjectedGMC_indep hU hcU γ (by fun_prop) hcontU hγ hγ2 hN,
      ae_of_all P fun _ => rfl⟩
    intro s
    exact (originRadialPath_eval_ae  hcontU).mono fun ω hω => hω s
  · filter_upwards [originRadialPath_eval_ae (Xc := Uc) hcontU] with ω hω s
    grind [add_zero]

end DOZZ.Proofs
