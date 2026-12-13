module

public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Geometry.AxisBox

@[expose] public section
noncomputable section
namespace PDE
open MeasureTheory

section
open scoped ENNReal
private theorem eLpNorm_abs_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (p : ℝ≥0∞) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => |f x|) p μ = eLpNorm f p μ := by
  simpa using!
    eLpNorm_norm f (p := p) (μ := μ) hf

private theorem aestronglyMeasurable_vecEuclideanNorm_of_coord'
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {F : α → Vec d}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) :
    AEStronglyMeasurable (fun x => vecEuclideanNorm (F x)) μ := by
  have hsquare (i : Fin d) := (hF i).pow 2
  have hsum : AEStronglyMeasurable (fun x => ∑ i : Fin d, (F x i) ^ 2) μ := by
    convert Finset.aestronglyMeasurable_sum Finset.univ
      (fun i _ => hsquare i) using 1
    ext x
    simp
  exact Real.continuous_sqrt.comp_aestronglyMeasurable (by
    simpa only [vecEuclideanNorm, vecNormSq_eq_sum_sq] using hsum)

/-- Coordinatewise `L^p` convergence of native vector fields implies
`L^p` convergence of their explicit Euclidean difference. -/
theorem tendsto_eLpNorm_vecEuclideanNorm_sub_zero_of_coordinate
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {p : ℝ≥0∞}
    {F : ℕ → α → Vec d} {G : α → Vec d}
    (hp : 1 ≤ p)
    (hMeas :
      ∀ n i,
        AEStronglyMeasurable
          (fun x => F n x i - G x i) μ)
    (hCoordinate :
      ∀ i,
        Filter.Tendsto
          (fun n =>
            eLpNorm (fun x => F n x i - G x i) p μ)
          Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n =>
        eLpNorm
          (fun x => vecEuclideanNorm (F n x - G x))
          p μ)
      Filter.atTop (nhds 0) := by
  have hCoordinateAbs :
      ∀ i,
        Filter.Tendsto
          (fun n =>
            eLpNorm (fun x => |F n x i - G x i|) p μ)
          Filter.atTop (nhds 0) := by
    intro i
    have hFunctions :
        (fun n =>
          eLpNorm (fun x => |F n x i - G x i|) p μ) =
        fun n =>
          eLpNorm (fun x => F n x i - G x i) p μ := by
      funext n
      exact
        eLpNorm_abs_eq
          (fun x => F n x i - G x i) p (hMeas n i)
    rw [hFunctions]
    exact hCoordinate i
  have hSum :
      Filter.Tendsto
        (fun n =>
          ∑ i : Fin d,
            eLpNorm (fun x => |F n x i - G x i|) p μ)
        Filter.atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ
        (fun i _hi => hCoordinateAbs i)
  have hBound :
      ∀ n,
        eLpNorm
            (fun x => vecEuclideanNorm (F n x - G x))
            p μ ≤
          ∑ i : Fin d,
            eLpNorm
              (fun x => |F n x i - G x i|)
              p μ := by
    intro n
    calc
      eLpNorm
          (fun x => vecEuclideanNorm (F n x - G x))
          p μ ≤
        eLpNorm
          (fun x =>
            ∑ i : Fin d, |F n x i - G x i|)
          p μ := by
        apply eLpNorm_mono_ae
          (aestronglyMeasurable_vecEuclideanNorm_of_coord'
            (F := fun x => F n x - G x) (hMeas n))
        filter_upwards with x
        have hsumNonneg :
            0 ≤ ∑ i : Fin d, |F n x i - G x i| :=
          Finset.sum_nonneg fun i _hi =>
            abs_nonneg (F n x i - G x i)
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (vecEuclideanNorm_nonneg _),
          abs_of_nonneg hsumNonneg, Pi.sub_apply] using
            vecEuclideanNorm_le_sum_abs (F n x - G x)
      _ ≤
          ∑ i : Fin d,
            eLpNorm
              (fun x => |F n x i - G x i|)
              p μ := by
        rw [← Finset.sum_fn]
        exact
          eLpNorm_sum_le
            (s := Finset.univ)
            (f := fun i x =>
              |F n x i - G x i|)
            (μ := μ) (p := p)
            hp
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hSum
      (fun _ => zero_le) hBound
end

section
open Set
/-- Jensen's inequality for the `p`th absolute moment on a probability space.

Here `^ p` is real exponentiation (`Real.rpow`). The assumption that `f` is
integrable supplies the first-moment input, while integrability of
`x ↦ |f x| ^ p` makes the right-hand Bochner integral meaningful.
-/
theorem abs_integral_rpow_le_integral_abs_rpow
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : Integrable f μ)
    (hfp : Integrable (fun x => |f x| ^ p) μ) :
    |∫ x, f x ∂μ| ^ p ≤ ∫ x, |f x| ^ p ∂μ := by
  have hpNonneg :=
    zero_le_one.trans hp
  have hJensen :
      (∫ x, |f x| ∂μ) ^ p ≤
        ∫ x, |f x| ^ p ∂μ := by
    simpa using
      (convexOn_rpow hp).map_integral_le
        (Real.continuous_rpow_const hpNonneg).continuousOn
        isClosed_Ici
        (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
        hf.abs hfp
  exact
    (Real.rpow_le_rpow (abs_nonneg _)
      MeasureTheory.abs_integral_le_integral_abs hpNonneg).trans
        hJensen
end

section
open Filter
open scoped ENNReal Topology
/-- A family pointwise dominated in norm by one `L^p` function is uniformly
integrable at every finite exponent `p ≥ 1`. -/
theorem unifIntegrable_of_ae_norm_le
    {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    {F : ι → α → E} {bound : α → E}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hboundMem : MemLp bound p μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖bound x‖) :
    UnifIntegrable F p μ := by
  rw [unifIntegrable_iff']
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    hboundMem.eLpNorm_indicator_le hp hpTop hε
  refine ⟨δ, hδ, fun i s hs hμs => ?_⟩
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  refine (eLpNorm_mono_ae ((hF i).indicator hs) ?_).trans (hsmall s hs hμs)
  filter_upwards [hbound i] with x hx
  by_cases hxs : x ∈ s
  · simp only [Set.indicator_of_mem hxs]
    exact hx
  · simp only [Set.indicator_of_notMem hxs, norm_zero]
    exact le_rfl

/-- Dominated almost-everywhere convergence implies convergence in
finite-exponent `L^p` on a finite measure space. -/
theorem tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    {F : ℕ → α → E} {f bound : α → E}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hf : MemLp f p μ) (hboundMem : MemLp bound p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖bound x‖)
    (hFf :
      ∀ᵐ x ∂μ,
        Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto
      (fun n => eLpNorm (F n - f) p μ)
      atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae
    hp hpTop hF hf
    (unifIntegrable_of_ae_norm_le hp hpTop hF hboundMem hbound)
    hFf

/-- For a positive finite real exponent, the real value of `eLpNorm` is the
usual integral-power expression. -/
theorem toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal =
      (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p : ℝ) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := fun hzero =>
    (not_le_of_gt hp) (ENNReal.ofReal_eq_zero.mp hzero)
  have hpReal :=
    ENNReal.toReal_ofReal hp.le
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top]
  have hnonneg :
      0 ≤
        (∫ x, ‖f x‖ ^ (ENNReal.ofReal p).toReal ∂μ) ^
          ((ENNReal.ofReal p).toReal)⁻¹ := by
    positivity
  rw [ENNReal.toReal_ofReal hnonneg, hpReal]
  simp only [one_div]

/-- Raising the real `L^p` norm to the exponent recovers the integral of the
`p`th power. -/
theorem toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p =
      ∫ x, ‖f x‖ ^ p ∂μ := by
  rw [toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv hp hf]
  have hintegralNonneg :
      0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg_of_ae <|
      Filter.Eventually.of_forall fun x =>
        Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hintegralNonneg]
  have hpNe :=
    hp.ne'
  rw [show (1 / p : ℝ) * p = 1 by field_simp [hpNe]]
  simp

/-- The extended-real `L^p` seminorm is continuous along `L^p`-convergent
families when `p ≥ 1` and the limiting seminorm is finite. -/
theorem tendsto_eLpNorm_of_tendsto_sub
    {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : ι → α → E} {f : α → E} {l : Filter ι}
    (_hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (_hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f p μ ≠ ∞)
    (h :
      Tendsto
        (fun i => eLpNorm (F i - f) p μ)
        l (𝓝 0)) :
    Tendsto
      (fun i => eLpNorm (F i) p μ)
      l (𝓝 (eLpNorm f p μ)) := by
  have hupper :
      ∀ i,
        eLpNorm (F i) p μ ≤
          eLpNorm f p μ + eLpNorm (F i - f) p μ := by
    intro i
    have heq : F i = f + (F i - f) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    calc
      eLpNorm (F i) p μ =
          eLpNorm (f + (F i - f)) p μ :=
        congrArg (fun g => eLpNorm g p μ) heq
      _ ≤
          eLpNorm f p μ + eLpNorm (F i - f) p μ :=
        eLpNorm_add_le hp
  have hlower :
      ∀ i,
        eLpNorm f p μ - eLpNorm (F i - f) p μ ≤
          eLpNorm (F i) p μ := by
    intro i
    rw [tsub_le_iff_right]
    calc
      eLpNorm f p μ =
          eLpNorm (F i + (f - F i)) p μ := by
        congr 1
        funext x
        simp only [Pi.add_apply, Pi.sub_apply]
        abel
      _ ≤
          eLpNorm (F i) p μ +
            eLpNorm (f - F i) p μ :=
        eLpNorm_add_le hp
      _ =
          eLpNorm (F i) p μ +
            eLpNorm (F i - f) p μ := by
        rw [eLpNorm_sub_comm]
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun i =>
        eLpNorm f p μ - eLpNorm (F i - f) p μ)
      (h := fun i =>
        eLpNorm f p μ + eLpNorm (F i - f) p μ)
      ?_ ?_ hlower hupper
  · have hlowerTendsto :=
      ENNReal.Tendsto.sub
        (tendsto_const_nhds :
          Tendsto (fun _ : ι => eLpNorm f p μ)
            l (𝓝 (eLpNorm f p μ)))
        h (Or.inl hfin)
    simpa using hlowerTendsto
  · have hupperTendsto :=
      Tendsto.const_add (eLpNorm f p μ) h
    simpa only [add_zero] using hupperTendsto
end

section
open Set
/-- The sole-coordinate measurable equivalence from native `Vec 1` to
scalars. -/
def vecOneEquivReal : Vec 1 ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

/-- The scalar coordinate of a native one-coordinate vector. -/
def vecOneCoordinate (x : Vec 1) : ℝ := x 0

/-- The native one-coordinate lift of a scalar. -/
def scalarToVecOne (t : ℝ) : Vec 1 := fun _ => t

/-- The native one-coordinate realization of a scalar open interval. -/
def oneDimensionalAxisBox (a b : ℝ) : Set (Vec 1) :=
  axisBox (fun _ => a) (fun _ => b)

/-- The native coordinate equivalence preserves the project's volume measure
exactly. -/
theorem volumePreserving_vecOneEquivReal :
    MeasurePreserving vecOneEquivReal
      (volume : Measure (Vec 1)) (volume : Measure ℝ) := by
  simpa using!
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- Membership in a native one-coordinate interval is precisely membership
of the scalar coordinate in the corresponding open interval. -/
@[simp] theorem mem_oneDimensionalAxisBox_iff {a b : ℝ} {x : Vec 1} :
    x ∈ oneDimensionalAxisBox a b ↔ vecOneCoordinate x ∈ Ioo a b := by
  change x ∈ axisBox (fun _ => a) (fun _ => b) ↔ _
  constructor
  · intro hx
    exact hx 0 (Set.mem_univ 0)
  · intro hx i _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hx

end

end PDE
