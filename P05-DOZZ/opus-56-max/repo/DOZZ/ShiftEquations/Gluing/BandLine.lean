module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import Mathlib.Analysis.Meromorphic.Complex
import DOZZ.ShiftEquations.Residual.Calibration
import Mathlib.Analysis.Complex.CauchyIntegral
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- The `s`-parameter of a complex charge triple. -/
def sExpC (γ : ℝ) (w : Fin 3 → ℂ) : ℂ := (w 0 + w 1 + w 2 - 2 * Q γ) / γ

/-- The full structure constant built from a holomorphic extension `f` of the unit-volume one. -/
def structureConstantH (f : (Fin 3 → ℂ) → ℂ) (γ μ : ℝ) (w : Fin 3 → ℂ) : ℂ :=
  (μ : ℂ) ^ (-sExpC γ w) * Complex.Gamma (sExpC γ w) * f w

variable {V : Set (Fin 3 → ℂ)} {f : (Fin 3 → ℂ) → ℂ} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V)
  {γ μ : ℝ} (hμ : 0 < μ) {a : Fin 3 → ℝ} {ℓ : ℂ → Fin 3 → ℂ} (hℓ : Differentiable ℂ ℓ)

theorem sExpC_complexify :
    sExpC γ (complexifyNCharges a) =  sExp γ (a 0) (a 1) (a 2)  := by
  unfold sExpC sExp complexifyNCharges
  simp

include hμ

/-- **The continued structure constant at real triples.** -/
theorem structureConstantH_complexify {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ} (hf : f (complexifyNCharges a) =  unitVolumeStructureConstant P M γ (a 0) (a 1) (a 2) ) :
    structureConstantH f γ μ (complexifyNCharges a) =
       structureConstant P M γ μ (a 0) (a 1) (a 2)  := by
  unfold structureConstantH
  simp [sExpC_complexify, hf, residue_structureConstant_eq_unitVolume, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hμ.le, Complex.Gamma_ofReal]

include hV hf hℓ

/-- **The continued structure constant is meromorphic along analytic charge curves** staying in
the open domain of holomorphy of `f`. -/
theorem meromorphicOn_structureConstantH_comp :
    MeromorphicOn (fun t => structureConstantH f γ μ (ℓ t)) (ℓ ⁻¹' V) := by
  intro t ht
  have hs : AnalyticAt ℂ (fun t => sExpC γ (ℓ t)) t := by
    unfold sExpC
    have h0 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 0).analyticAt t
    have h1 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 1).analyticAt t
    have h2 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 2).analyticAt t
    fun_prop
  exact ((analyticAt_const.cpow hs.neg (Complex.ofReal_mem_slitPlane.mpr hμ)).meromorphicAt.mul ((Meromorphic.Gamma _).comp_analyticAt  hs)).mul ((hf.comp hℓ.differentiableOn fun _ hx => hx).analyticAt ((hV.preimage hℓ.continuous).mem_nhds ht)).meromorphicAt

/-- **The continued structure constant is analytic** along analytic charge curves at points
where `s ∉ -ℕ`. -/
theorem analyticAt_structureConstantH_comp {t : ℂ} (ht : ℓ t ∈ V) (hs : ∀ n : ℕ, sExpC γ (ℓ t) ≠ -n) :
    AnalyticAt ℂ (fun t => structureConstantH f γ μ (ℓ t)) t := by
  have hsa : AnalyticAt ℂ (fun t => sExpC γ (ℓ t)) t := by
    unfold sExpC
    have h0 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 0).analyticAt t
    have h1 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 1).analyticAt t
    have h2 : AnalyticAt ℂ _ t :=
      ((differentiable_pi.mp hℓ) 2).analyticAt t
    fun_prop
  exact ((analyticAt_const.cpow hsa.neg (Complex.ofReal_mem_slitPlane.mpr hμ)).mul (AnalyticAt.comp_of_eq (by
      have h2 := (Complex.differentiable_one_div_Gamma.analyticAt _).inv (inv_ne_zero (Complex.Gamma_ne_zero hs))
      rwa [show (fun u => (Complex.Gamma u)⁻¹)⁻¹ = Complex.Gamma by
          funext u
          simp] at h2) hsa rfl)).mul ((hf.comp hℓ.differentiableOn fun _ hx => hx).analyticAt ((hV.preimage hℓ.continuous).mem_nhds ht))

end DOZZ.Proofs
