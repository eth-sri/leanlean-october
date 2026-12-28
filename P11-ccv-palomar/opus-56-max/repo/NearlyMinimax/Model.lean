module

public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NearlyMinimax

abbrev Covariate (d) := Fin d → ℝ

abbrev Observation (d) := Covariate d × ℝ

def unitCube (d) : Set (Covariate d) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The Euclidean norm, independently of the sup norm on the function type. -/
def euclideanNorm (x : Covariate d) :=
  Real.sqrt (∑ i, x i ^ 2)

def coordinatePartial (i : Fin d) (F : Covariate d → ℝ) :
    Covariate d → ℝ := fun x => fderiv ℝ F x (Pi.single i 1)

/-- Ordered mixed partials; `ContDiffOn` on an open set supplies their usual meaning. -/
def multiPartial (F : Covariate d → ℝ) (γ : Fin d → ℕ) :=
  ((List.finRange d).flatMap fun i => List.replicate (γ i) i).foldl
    (fun G i => coordinatePartial i G) F

def derivativeSup (U : Set (Covariate d)) (G : Covariate d → ℝ) :=
  ⨆ x : U, ENNReal.ofReal |G x|

def holderSeminorm (U : Set (Covariate d)) (G : Covariate d → ℝ)
    (α : ℝ) :=
  ⨆ x : U, ⨆ y : U, if (x : Covariate d) = y then 0 else
    ENNReal.ofReal (|G x - G y| / euclideanNorm (x.val - y.val) ^ α)

/-- Sum over distinct multi-indices, plus the maximum top-order seminorm. -/
def holderNorm (U) (F : Covariate d → ℝ)
    (ℓ α) :=
  (∑ γ : Fin d → Fin (ℓ + 1),
    if ∑ i, (γ i).val ≤ ℓ then
      derivativeSup U (multiPartial F fun i => (γ i).val) else 0) +
  ⨆ γ : Fin d → Fin (ℓ + 1),
    if ∑ i, (γ i).val = ℓ then
      holderSeminorm U (multiPartial F fun i => (γ i).val) α else 0

/-- The open extension domain and all fixed model constants. -/
structure ModelConstants (d : ℕ) where
  dimension_pos : 0 < d
  smoothness : ℝ
  order : ℕ
  smoothness_pos : 0 < smoothness
  order_lt : (order : ℝ) < smoothness
  smoothness_le_order_add_one : smoothness ≤ order + 1
  domain : Set (Covariate d)
  domain_open : IsOpen domain
  cube_subset : unitCube d ⊆ domain
  densityLower : ℝ
  densityUpper : ℝ
  densityLower_pos : 0 < densityLower
  densityLower_lt_one : densityLower < 1
  one_lt_densityUpper : 1 < densityUpper
  holderBound : ℝ
  holderBound_pos : 0 < holderBound
  varianceLower : ℝ
  varianceUpper : ℝ
  varianceLower_pos : 0 < varianceLower
  variance_interval : varianceLower < varianceUpper
  fourthBound : ℝ
  fourth_margin : varianceLower ^ 2 < fourthBound

def ModelConstants.alpha (C : ModelConstants d) :=
  C.smoothness - C.order

/-- Kernels are defined on the ambient space; values outside the cube are irrelevant. -/
structure RegressionParameter (d : ℕ) where
  density : Covariate d → ℝ
  regression : Covariate d → ℝ
  variance : ℝ
  errors : Kernel (Covariate d) ℝ
  errors_markov : IsMarkovKernel errors

attribute [instance] RegressionParameter.errors_markov

def cubeVolume (d) : Measure (Covariate d) :=
  volume.restrict (unitCube d)

def designLaw (θ : RegressionParameter d) :=
  (cubeVolume d).withDensity fun x => ENNReal.ofReal (θ.density x)

def observationLaw (θ : RegressionParameter d) : Measure (Observation d) :=
  ((designLaw θ).compProd θ.errors).map
    fun z => (z.1, θ.regression z.1 + z.2)

def sampleLaw {d : ℕ} (θ : RegressionParameter d) (n : ℕ) :
    Measure (Fin n → Observation d) := Measure.pi (fun _ => observationLaw θ)

/-- The fourth-moment and integrability constraints are on the error kernel,
not on a common error distribution independent of the covariate. -/
def Admissible (C : ModelConstants d) (θ) :=
  Measurable θ.density ∧ Measurable θ.regression ∧
  (∀ᵐ x ∂cubeVolume d, C.densityLower ≤ θ.density x ∧ θ.density x ≤ C.densityUpper) ∧
  ∫⁻ x, ENNReal.ofReal (θ.density x) ∂cubeVolume d = 1 ∧
  (∃ F,
    (∀ x ∈ unitCube d, F x = θ.regression x) ∧
    ContDiffOn ℝ C.order F C.domain ∧
    holderNorm C.domain F C.order C.alpha ≤ ENNReal.ofReal C.holderBound) ∧
  C.varianceLower ≤ θ.variance ∧ θ.variance ≤ C.varianceUpper ∧
  ∀ᵐ x ∂designLaw θ,
    Integrable (fun u => u) (θ.errors x) ∧
    Integrable (fun u => u ^ 2) (θ.errors x) ∧
    Integrable (fun u => u ^ 4) (θ.errors x) ∧
    ∫ u : ℝ, u ∂θ.errors x = 0 ∧
    ∫ u : ℝ, u ^ 2 ∂θ.errors x = θ.variance ∧
    ∫ u : ℝ, u ^ 4 ∂θ.errors x ≤ C.fourthBound

abbrev Estimator (d n) :=
  {T : (Fin n → Observation d) → ℝ // Measurable T}

def meanSquaredRisk (T : Estimator d n) (θ) :=
  ∫⁻ z, ENNReal.ofReal ((T.val z - θ.variance) ^ 2) ∂sampleLaw θ n

def worstCaseRisk (C) (T : Estimator d n) :=
  ⨆ θ : {θ // Admissible C θ}, meanSquaredRisk T θ.val

def minimaxRisk (C : ModelConstants d) (n) :=
  ⨅ T : Estimator d n, worstCaseRisk C T

def minimaxRMS (C : ModelConstants d) (n) :=
  minimaxRisk C n ^ (1 / 2 : ℝ)

end NearlyMinimax
