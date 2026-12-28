module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Distributions NNReal

namespace DOZZ.Proofs

/-- The Wick-normalized finite chaos mass along the independent Gaussian interpolation path. -/
def kahaneInterpolatedMass
    {ΩX ΩY ι : Type*} [Fintype ι]
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (vX vY a : ι → ℝ) (γ t : ℝ) (ω : ΩX × ΩY) : ℝ :=
  ∑ i, a i * Real.exp
    (γ * (Real.sqrt t * X ω.1 i + Real.sqrt (1 - t) * Y ω.2 i) -
      γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i))

/-- One Wick weight and the full finite chaos sum as deterministic functions of a field vector. -/
def finiteChaosVectorWeight {ι : Type*}
    (a v : ι → ℝ) (γ : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  a i * Real.exp (γ * x i - γ ^ 2 / 2 * v i)

def finiteChaosVectorMass {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (γ : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, finiteChaosVectorWeight a v γ x i

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {X : Ω → ι → ℝ}
  (hX : DOZZ.IsCenteredJointlyGaussian P X)

include hX

/-- Adding one independent centered Gaussian coordinate to every entry of a centered jointly
Gaussian family preserves joint Gaussianity. The common-coordinate dependence is retained. -/
theorem isCenteredJointlyGaussian_add_independent_scalar {Λ : Type*} [MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q] {W : Λ → ℝ} {σ : ℝ≥0} (hW : HasLaw W (gaussianReal 0 σ) Q) :
    DOZZ.IsCenteredJointlyGaussian (P.prod Q)
       fun p i => X p.1 i + W p.2  := by
  classical
  let  := hX.1
  refine ⟨inferInstance, ?_, ?_⟩
  · intro i
    have hXi : AEMeasurable (fun p : Ω × Λ => X p.1 i) (P.prod Q) := by
      have hm : AEMeasurable (fun ω => X ω i) (Measure.map Prod.fst (P.prod Q)) := by
        rw [measurePreserving_fst.map_eq]
        exact hX.2.1 i
      fun_prop
    exact hXi.add (by fun_prop)
  · intro a
    obtain ⟨hUm, ⟨vU, hUmap⟩⟩ := hX.2.2 a
    let U (ω : Ω) := ∑ i, a i * X ω i
    let S  := ∑ i, a i
    let V (ω : Λ) := S * W ω
    let vV  := NNReal.mk (S ^ 2) (sq_nonneg S) * σ
    have hUlaw : HasLaw U _ P := ⟨hUm.aemeasurable, hUmap⟩
    have hVlaw : HasLaw V (gaussianReal 0 vV) Q := by
      simpa using gaussianReal_const_mul hW S
    have hSumLaw : HasLaw (fun p : Ω × Λ => U p.1 + V p.2)
        (gaussianReal 0 (vU + vV)) (P.prod Q) := by
      refine ⟨?_, ?_⟩
      · fun_prop
      · convert gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod₀ hUm.aemeasurable hVlaw.aemeasurable) (hUlaw.comp measurePreserving_fst.hasLaw) (hVlaw.comp measurePreserving_snd.hasLaw) using 1; simp
    have hsum : (fun p : Ω × Λ => ∑ i, a i * (X p.1 i + W p.2)) =
        fun p => U p.1 + V p.2 := by
      funext p
      calc
        _ =
            ∑ i, (a i * X p.1 i + a i * W p.2) := by
          field_simp
        _ = _ := Finset.sum_add_distrib.trans (by
              simp [U, V, S, Finset.sum_mul])
    refine ⟨by
        rw [hsum]
        exact hSumLaw.memLp (ProbabilityTheory.memLp_id_gaussianReal 2), ⟨vU + vV, ?_⟩⟩
    rw [hsum]
    exact hSumLaw.map_eq

/-- Centered jointly Gaussian finite families with the same covariance matrix have the same
law. The result is stated on the ordinary function space, which is the interface used by the
finite-dimensional chaos-law transfer lemma. -/
theorem map_eq_of_centeredJointlyGaussian_of_covariance_eq {Ω' : Type*} [MeasurableSpace Ω'] [DecidableEq ι] {P' : Measure Ω'} {Y : Ω' → ι → ℝ} (hY : DOZZ.IsCenteredJointlyGaussian P' Y) (hcov : ∀ i j, DOZZ.gaussianCovariance P (fun ω => X ω i) (fun ω => X ω j) =
      DOZZ.gaussianCovariance P' (fun ω => Y ω i) (fun ω => Y ω j)) :
    Measure.map X P = Measure.map Y P' := by
  classical
  obtain ⟨SX, hSX, hXLaw, hXEntry⟩ := represent hX
  obtain ⟨SY, hSY, hYLaw, hYEntry⟩ := represent hY
  have hS : SX = SY := by
    ext i j
    simp_all
  let Xe (ω : Ω) := WithLp.toLp 2 (X ω)
  let Ye (ω : Ω') := WithLp.toLp 2 (Y ω)
  have hXmeas : AEMeasurable Xe P := (WithLp.measurable_toLp ..).aemeasurable.comp_aemeasurable
                                 (by apply AEMeasurable.of_eval; intro i; exact hX.2.1 i)
  have hYmeas : AEMeasurable Ye P' := (WithLp.measurable_toLp ..).aemeasurable.comp_aemeasurable
                                  (by apply AEMeasurable.of_eval; intro i; exact hY.2.1 i)
  have hXraw : Measure.map X P = (Measure.map Xe P).map  fun z  => z.ofLp  := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (by fun_prop) hXmeas]
    rfl
  have hYraw : Measure.map Y P' = (Measure.map Ye P').map  fun z  => z.ofLp  := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (by fun_prop) hYmeas]
    rfl
  grind

end DOZZ.Proofs
