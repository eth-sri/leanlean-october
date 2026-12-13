/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.TorusH2CoefficientCLM
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public noncomputable section

namespace DOZZ

open Filter MeasureTheory
open scoped ENNReal Topology

/-!
# DOZZ.GFF.CommonSubsequence

Diagonal extraction for countably many scalar limits in measure. This is the probabilistic
bookkeeping needed to put all local Fourier-mode limits on one full-measure event.
-/

private structure GFFSubsequenceStage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ) (m : ℕ) where
  seq : ℕ → ℕ
  strict : StrictMono seq
  converges : ∀ i, i < m → ∀ᵐ ω ∂μ,
    Tendsto (fun n => F (seq n) i ω) atTop (𝓝 (g i ω))
  next : ℕ → ℕ
  next_strict : StrictMono next
  next_converges : ∀ᵐ ω ∂μ,
    Tendsto (fun n => F (seq (next n)) m ω) atTop (𝓝 (g m ω))

private def gffSubsequenceStageZero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hF : ∀ i, TendstoInMeasure μ (fun n ω => F n i ω) atTop (g i)) :
      GFFSubsequenceStage μ F g 0 := by
  classical
  let hseq := (hF 0).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := Classical.choose hseq
  have hψ : StrictMono ψ := (Classical.choose_spec hseq).1
  have hψae := (Classical.choose_spec hseq).2
  exact ⟨id, strictMono_id, fun i hi => by omega, ψ, hψ, hψae⟩

private def gffSubsequenceStageSucc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hF : ∀ i, TendstoInMeasure μ (fun n ω => F n i ω) atTop (g i))
    (m : ℕ) (d : GFFSubsequenceStage μ F g m) :
      GFFSubsequenceStage μ F g (m + 1) := by
  classical
  let φ : ℕ → ℕ := d.seq ∘ d.next
  have hφ : StrictMono φ := d.strict.comp d.next_strict
  let hnew := (hF (m + 1)).comp hφ.tendsto_atTop
  let hseq := hnew.exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := Classical.choose hseq
  have hψ : StrictMono ψ := (Classical.choose_spec hseq).1
  have hψae := (Classical.choose_spec hseq).2
  refine ⟨φ, hφ, ?_, ψ, hψ, hψae⟩
  intro i hi
  by_cases him : i = m
  · subst i
    exact d.next_converges
  · have him : i < m := by omega
    filter_upwards [d.converges i him] with ω hω
    exact hω.comp d.next_strict.tendsto_atTop

private def gffSubsequenceStages {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hF : ∀ i, TendstoInMeasure μ (fun n ω => F n i ω) atTop (g i)) :
      ∀ m, GFFSubsequenceStage μ F g m := by
  classical
  refine Nat.rec ?_ ?_
  · exact gffSubsequenceStageZero μ F g hF
  · intro m d
    exact gffSubsequenceStageSucc μ F g hF m d

private theorem gffSubsequenceStages_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hF : ∀ i, TendstoInMeasure μ (fun n => F n i) atTop (g i)) (m : ℕ) :
      (gffSubsequenceStages μ F g hF (m + 1)).seq =
        (gffSubsequenceStages μ F g hF m).seq ∘
          (gffSubsequenceStages μ F g hF m).next := by
  rfl

private theorem strictMono_nat_le_self {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (n : ℕ) :
    n ≤ ψ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      have hs : ψ n < ψ (n + 1) := hψ (by omega)
      bound

/-- From countably many scalar convergences in measure, extract one increasing subsequence along
which every coordinate converges almost everywhere. The diagonal sequence uses nested subsequences,
so the limit event is a countable intersection rather than a family of unrelated testwise events. -/
theorem exists_common_subseq_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → ℕ → Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hF : ∀ i, TendstoInMeasure μ (fun n => F n i) atTop (g i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun n => F (ns n) i ω) atTop (𝓝 (g i ω)) := by
  classical
  let stages := gffSubsequenceStages μ F g hF
  let diag : ℕ → ℕ := fun n => (stages n).seq n
  have hdiag : StrictMono diag := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hidx : n < (stages n).next (n + 1) := by
      have := strictMono_nat_le_self (stages n).next_strict (n + 1)
      omega
    exact (stages n).strict hidx
  have hconv (i : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n => F (diag n) i ω) atTop (𝓝 (g i ω)) := by
    let φ := (stages (i + 1)).seq
    have hφ := (stages (i + 1)).strict
    have hmem (n : ℕ) (hn : i < n) : diag n ∈ Set.range φ := by
      have gffSubsequenceStages_range_le :
          ∀ i m, i ≤ m →
            Set.range (gffSubsequenceStages μ F g hF m).seq ⊆
              Set.range (gffSubsequenceStages μ F g hF i).seq := by
        intro i m him
        induction m with
        | zero =>
            grind
        | succ m ih =>
            by_cases h : i ≤ m
            · have gffSubsequenceStages_range_mono :
                  Set.range (gffSubsequenceStages μ F g hF (m + 1)).seq ⊆
                    Set.range (gffSubsequenceStages μ F g hF m).seq := by
                intro x hx
                rcases hx with ⟨n, rfl⟩
                simp [gffSubsequenceStages_succ]
              exact (gffSubsequenceStages_range_mono).trans (ih h)
            · have : i = m + 1 := by omega
              subst i
              exact Set.Subset.rfl
      exact gffSubsequenceStages_range_le (i + 1) n (by omega) ⟨n, rfl⟩
    let idx : ℕ → ℕ := fun n =>
      if hn : i < n then Classical.choose (hmem n hn) else 0
    have hidx_eq : ∀ᶠ n in atTop, φ (idx n) = diag n := by
      filter_upwards [Filter.eventually_gt_atTop i] with n hn
      simp [idx, hn, Classical.choose_spec (hmem n hn)]
    filter_upwards [((stages (i + 1)).converges i (by omega))] with ω hω
    have hEq : (fun n => F (φ (idx n)) i ω) =ᶠ[atTop]
        (fun n => F (diag n) i ω) := by
      filter_upwards [hidx_eq] with n hn
      rw [hn]
    refine (hω.comp ?_).congr' hEq
    rw [Filter.tendsto_atTop]
    intro b
    have hlarge :=
      hdiag.tendsto_atTop.eventually_ge_atTop (φ b)
    filter_upwards [hlarge, hidx_eq] with n hlarge heq
    by_contra hidx
    have hlt : idx n < b := by omega
    have hphi : φ (idx n) < φ b := hφ hlt
    omega
  have hae := ae_all_iff.mpr hconv
  grind

/-!
# DOZZ.GFF.AELpSquareSummability

Finite total second moment of a countable family implies almost-sure square summability.
-/

/-- The L¹ size of the square of a scalar function is the square of its L² size. -/
theorem eLpNorm_sq_eq_eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun ω => f ω ^ 2) 1 μ = eLpNorm f 2 μ ^ 2 := by
  simpa using eLpNorm_norm_rpow (p := 1) f hf (by norm_num : 0 < (2 : ℝ))

/-- If the sum of the L¹ norms of the squared coordinates is finite, then the coordinates are
square summable almost everywhere. -/
theorem ae_summable_sq_of_tsum_eLpNorm_sq_ne_top {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} (f : ι → Ω → ℝ)
    (hfinite : ∑' i, eLpNorm (fun ω => f i ω ^ 2) 1 μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Summable (fun i => f i ω ^ 2) := by
  filter_upwards [(MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top
    (μ := μ) (p := (1 : ℝ≥0∞)) (by norm_num)
    (f := fun i ω => (f i ω) ^ 2) hfinite)] with ω hω
  exact hω.congr fun i => abs_of_nonneg (sq_nonneg _)

end DOZZ

namespace DOZZ

open Filter MeasureTheory
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-!
# DOZZ.GFF.HaarDistributionPartial

Finite Haar-coordinate truncations of the G4 field are continuous linear functionals on tests.
Their evaluations converge in `L²` to the accepted G4 evaluations.
-/

/-- The Haar basis used by the scale-space white noise underlying the equator field. -/
abbrev equatorHaarBasis :=
  GaussianFields.scalarWhiteNoiseHilbertBasis 3

/-- The `i`th Haar coordinate functional of the deterministic kernel map. -/
def equatorHaarCoordinateCLM
    (i : GaussianFields.HaarBasisIndex 3) : Distr :=
  (innerSL ℝ (equatorHaarBasis i)).comp equatorKernelLimitMapCLM

/-- The finite Haar expansion of the samplewise equator distribution. -/
def equatorHaarPartialDistribution
    (s : Finset (GaussianFields.HaarBasisIndex 3))
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : Distr :=
  ∑ i ∈ s, (ω i) • equatorHaarCoordinateCLM i

@[simp]
theorem equatorHaarCoordinateCLM_apply
    (i : GaussianFields.HaarBasisIndex 3) (f : TestFn) :
    equatorHaarCoordinateCLM i f =
      ⟪equatorHaarBasis i, equatorKernelLimitMap f⟫_ℝ := by
  rfl

theorem equatorHaarPartialDistribution_apply
    (s : Finset (GaussianFields.HaarBasisIndex 3))
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) :
    equatorHaarPartialDistribution s ω f =
      ∑ i ∈ s, ω i * ⟪equatorHaarBasis i, equatorKernelLimitMap f⟫_ℝ := by
  simp [equatorHaarPartialDistribution, equatorHaarCoordinateCLM_apply, smul_eq_mul]

/-- The finite sample evaluation is the corresponding concrete Gaussian-coordinate sum. -/
theorem equatorHaarPartialDistribution_apply_eq_gaussianLinearCombination
    (s : Finset (GaussianFields.HaarBasisIndex 3))
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) :
    equatorHaarPartialDistribution s ω f =
      GaussianFields.gaussianLinearCombination s
        (equatorHaarBasis.repr (equatorKernelLimitMap f)) ω := by
  simp [equatorHaarPartialDistribution_apply, GaussianFields.gaussianLinearCombination_apply, equatorHaarBasis.repr_apply_apply, GaussianFields.gaussianCoordinate, mul_comm]

/-- Every finite Haar partial evaluation is measurable on the product sample space. -/
theorem measurable_equatorHaarPartialDistribution_apply
    (s : Finset (GaussianFields.HaarBasisIndex 3)) (f : TestFn) :
    Measurable (equatorHaarPartialDistribution s · f) := by
  have hfun : (equatorHaarPartialDistribution s · f) =
      GaussianFields.gaussianLinearCombination s
        (equatorHaarBasis.repr (equatorKernelLimitMap f)) := by
    funext ω
    exact equatorHaarPartialDistribution_apply_eq_gaussianLinearCombination s ω f
  measurability

/-- Haar partial sums of each fixed test converge in `L²` to the G4 evaluation. -/
theorem equatorHaarPartialEvaluation_tendsto_Lp (f : TestFn) :
    Tendsto
      (GaussianFields.gaussianPartialSumLp ·
          (equatorHaarBasis.repr (equatorKernelLimitMap f)))
      atTop (𝓝 (equatorFieldL2 f)) := by
  exact GaussianFields.tendsto_gaussianPartialSumLp
    _

/-- The concrete Haar evaluations converge in measure to the G4 evaluation. This uniform
convergence-in-measure statement is the input for the countable common-subsequence extraction. -/
theorem equatorHaarPartialEvaluation_tendstoInMeasure (f : TestFn) :
    TendstoInMeasure
      (GaussianFields.gaussianSequenceMeasure (GaussianFields.HaarBasisIndex 3))
      (fun n ω => equatorHaarPartialDistribution
        (GaussianFields.gaussianIndexTruncation
          (GaussianFields.HaarBasisIndex 3) n) ω f) atTop
      (GaussianFields.scalarWhiteNoiseL2 3 (equatorKernelLimitMap f)) := by
  let μ := GaussianFields.gaussianSequenceMeasure
    (GaussianFields.HaarBasisIndex 3)
  let c := equatorHaarBasis.repr (equatorKernelLimitMap f)
  let F : ℕ → Lp ℝ 2 μ := fun n =>
    GaussianFields.gaussianPartialSumLp
      (GaussianFields.gaussianIndexTruncation
        _ n) c
  have hpartial : ∀ n,
      (equatorHaarPartialDistribution
        (GaussianFields.gaussianIndexTruncation
          (GaussianFields.HaarBasisIndex 3) n) · f) =ᵐ[μ] ⇑(F n) := by
    intro n
    filter_upwards [(GaussianFields.gaussianPartialSumLp_coeFn
      _ c)] with ω hω
    rw [equatorHaarPartialDistribution_apply_eq_gaussianLinearCombination]
    exact hω.symm
  exact (tendstoInMeasure_of_tendsto_Lp ((equatorHaarPartialEvaluation_tendsto_Lp f).comp
    (GaussianFields.tendsto_gaussianIndexTruncation
      _))).congr_left fun n => (hpartial n).symm

/-!
# DOZZ.GFF.LocalModeSubsequence

One deterministic subsequence of finite Haar distributions converges almost everywhere on every
mode in the countable family of local torus-box H² coordinates.
-/

/-- A local mode is a radius together with a real cosine or sine frequency. -/
abbrev GFFLocalModeIndex := ℕ × Sum (Fin 2 → ℤ) (Fin 2 → ℤ)

/-- The positive physical radius assigned to a natural-number local chart. -/
def gffLocalModeRadius (R : ℕ) : ℝ := (R : ℝ) + 1

/-- The physical side length of the torus box assigned to a local chart. -/
def gffLocalModeBoxSide (R : ℕ) : ℝ := 2 * gffLocalModeRadius R + 4

theorem gffLocalModeRadius_pos (R : ℕ) : 0 < gffLocalModeRadius R := by
  unfold gffLocalModeRadius
  positivity

/-- The normalized cosine coordinate of a local Fourier chart as a compactly supported test. -/
def gffLocalCosSobolevModeTest (R : ℕ) (k : Fin 2 → ℤ) : TestFn := by
  exact (torusSobolevWeight k)⁻¹ • localTorusCosTest (gffLocalModeRadius R)
    (gffLocalModeBoxSide R) (gffLocalModeRadius_pos R) k

/-- The normalized sine coordinate of a local Fourier chart as a compactly supported test. -/
def gffLocalSinSobolevModeTest (R : ℕ) (k : Fin 2 → ℤ) : TestFn := by
  exact (torusSobolevWeight k)⁻¹ • localTorusSinTest (gffLocalModeRadius R)
    (gffLocalModeBoxSide R) (gffLocalModeRadius_pos R) k

/-- The H²-normalized compactly supported real trigonometric mode for an index. -/
def gffLocalSobolevModeTest (i : GFFLocalModeIndex) : TestFn := by
  cases i.2 with
  | inl k => exact gffLocalCosSobolevModeTest i.1 k
  | inr k => exact gffLocalSinSobolevModeTest i.1 k

private def gffLocalModeIndexOfNat (n : ℕ) : GFFLocalModeIndex :=
  (Encodable.decode n).getD default

private theorem gffLocalModeIndexOfNat_encode (i : GFFLocalModeIndex) :
    gffLocalModeIndexOfNat (Encodable.encode i) = i := by
  simp [gffLocalModeIndexOfNat]

/-- A summable deterministic energy family gives almost-sure square summability of its white-noise
evaluations. -/
theorem ae_summable_equatorWhiteNoiseSq_of_summable_energy {ι : Type*} [Countable ι]
    (t : ι → TestFn)
    (henergy : Summable fun i => ‖equatorKernelLimitMap (t i)‖ ^ 2) :
    ∀ᵐ ω ∂GaussianFields.scalarWhiteNoiseMeasure 3,
      Summable fun i =>
        GaussianFields.scalarWhiteNoiseL2 3 (equatorKernelLimitMap (t i)) ω ^ 2 := by
  let μ := GaussianFields.scalarWhiteNoiseMeasure 3
  let W : ι → Lp ℝ 2 μ := fun i =>
    GaussianFields.scalarWhiteNoiseL2 3 (equatorKernelLimitMap (t i))
  let eNN : ι → ℝ≥0 := fun i => ‖equatorKernelLimitMap (t i)‖₊ ^ 2
  have hNN : Summable eNN := by
    apply NNReal.summable_coe.1
    convert henergy using 1
    ext i
    simp [eNN]
  have hnorm (i : ι) : eLpNorm (W i) 2 μ = ENNReal.ofReal
      ‖equatorKernelLimitMap (t i)‖ := by
    trans ENNReal.ofReal ‖W i‖
    · symm
      exact ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)
    simp [W]
  have hmoment (i : ι) :
    eLpNorm (fun ω => W i ω ^ 2) 1 μ = eNN i := by
    rw [eLpNorm_sq_eq_eLpNorm_two_sq _
      (Lp.aestronglyMeasurable _), hnorm]
    simp [eNN, enorm_eq_nnnorm]
  have hae := ae_summable_sq_of_tsum_eLpNorm_sq_ne_top
    (fun i ω => W i ω) (by
      rw [show (∑' i, eLpNorm (fun ω => (W i ω) ^ 2) 1 μ) =
        ∑' i, (eNN i : ℝ≥0∞) from tsum_congr hmoment]
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr (NNReal.summable_coe.2 hNN))
  assumption

/-- The local cosine-mode white-noise coefficients are square summable almost everywhere. -/
theorem ae_summable_gffLocalCosSobolevModeEvaluation (R : ℕ) :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      Summable fun k =>
        (GaussianFields.scalarWhiteNoiseL2 3
          (equatorKernelLimitMap (gffLocalCosSobolevModeTest R k)) ω) ^ 2 := by
  have h := ae_summable_equatorWhiteNoiseSq_of_summable_energy
    (gffLocalCosSobolevModeTest R)
    (summable_localTorusCosHSEnergy (gffLocalModeRadius R)
      (gffLocalModeBoxSide R) (gffLocalModeRadius_pos R))
  assumption

/-- The local sine-mode white-noise coefficients are square summable almost everywhere. -/
theorem ae_summable_gffLocalSinSobolevModeEvaluation (R : ℕ) :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      Summable fun k =>
        (GaussianFields.scalarWhiteNoiseL2 3
          (equatorKernelLimitMap (gffLocalSinSobolevModeTest R k)) ω) ^ 2 := by
  have h := ae_summable_equatorWhiteNoiseSq_of_summable_energy
    (gffLocalSinSobolevModeTest R)
    (summable_localTorusSinHSEnergy (gffLocalModeRadius R)
      (gffLocalModeBoxSide R) (gffLocalModeRadius_pos R))
  assumption

/-- The finite Haar truncations have a common almost-surely convergent subsequence on all local
H² modes. The index is countable (`ℕ × Sum (ℤ²) (ℤ²)`), and each coordinate converges in measure by
the G4 isometry. -/
theorem equatorHaarPartial_exists_common_localMode_subseq :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
        ∀ i : GFFLocalModeIndex,
          Tendsto
            (fun n => equatorHaarPartialDistribution
              (GaussianFields.gaussianIndexTruncation
                (GaussianFields.HaarBasisIndex 3) (ns n))
              ω (gffLocalSobolevModeTest i))
            atTop
            (𝓝 (GaussianFields.scalarWhiteNoiseL2 3
              (equatorKernelLimitMap (gffLocalSobolevModeTest i)) ω)) := by
  let μ := GaussianFields.gaussianSequenceMeasure
    (GaussianFields.HaarBasisIndex 3)
  let F : ℕ → ℕ → GaussianFields.ScaleSpaceWhiteNoiseSpace 2 → ℝ := fun n j ω =>
    equatorHaarPartialDistribution
      (GaussianFields.gaussianIndexTruncation
        _ n)
      ω (gffLocalSobolevModeTest (gffLocalModeIndexOfNat j))
  let g : ℕ → GaussianFields.ScaleSpaceWhiteNoiseSpace 2 → ℝ := fun j => GaussianFields.scalarWhiteNoiseL2 3
      (equatorKernelLimitMap (gffLocalSobolevModeTest (gffLocalModeIndexOfNat j)))
  obtain ⟨ns, hns, hae⟩ := exists_common_subseq_tendsto_ae μ F g (by
    intro j
    simpa [F, g, μ] using
      equatorHaarPartialEvaluation_tendstoInMeasure
        (gffLocalSobolevModeTest (gffLocalModeIndexOfNat j)))
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω
  intro i
  simpa [F, g, gffLocalModeIndexOfNat_encode] using hω (Encodable.encode i)

/-!
# DOZZ.GFF.HaarCommonLimit

The common subsequence of finite Haar distributions has measurable coordinate limits on every
local torus Fourier mode. These limits represent the accepted G4 evaluations almost everywhere.
-/

/-- The fixed subsequence selected by the common local-mode convergence theorem. -/
def equatorHaarCommonSubsequence : ℕ → ℕ :=
  Classical.choose equatorHaarPartial_exists_common_localMode_subseq

theorem ae_tendsto_equatorHaarCommonSubsequence_localModes :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      ∀ i : GFFLocalModeIndex,
        Tendsto
          (fun n => equatorHaarPartialDistribution
            (GaussianFields.gaussianIndexTruncation
              (GaussianFields.HaarBasisIndex 3) (equatorHaarCommonSubsequence n))
            ω (gffLocalSobolevModeTest i))
          atTop
          (𝓝 (GaussianFields.scalarWhiteNoiseL2 3
            (equatorKernelLimitMap (gffLocalSobolevModeTest i)) ω)) :=
  (Classical.choose_spec equatorHaarPartial_exists_common_localMode_subseq).2

/-- The `n`th finite Haar evaluation along the common subsequence. -/
def equatorHaarCommonPartialEval (f : TestFn) (n : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : ℝ :=
  equatorHaarPartialDistribution
    (GaussianFields.gaussianIndexTruncation
      (GaussianFields.HaarBasisIndex 3) (equatorHaarCommonSubsequence n)) ω f

/-- The everywhere-defined limit of the common-subsequence scalar evaluations. -/
def equatorHaarCommonEval (f : TestFn)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : ℝ :=
  limUnder atTop (fun n => equatorHaarCommonPartialEval f n ω)

theorem measurable_equatorHaarCommonPartialEval (f : TestFn) (n : ℕ) :
    Measurable (equatorHaarCommonPartialEval f n) := measurable_equatorHaarPartialDistribution_apply _ f

theorem measurable_equatorHaarCommonEval (f : TestFn) :
    Measurable (equatorHaarCommonEval f) := by
  exact (StronglyMeasurable.limUnder (fun n => (measurable_equatorHaarCommonPartialEval f n).stronglyMeasurable)).measurable

/-- Every local mode limit agrees almost everywhere with its G4 isonormal evaluation. -/
theorem ae_equatorHaarCommonEval_localMode (i : GFFLocalModeIndex) :
    equatorHaarCommonEval (gffLocalSobolevModeTest i) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      GaussianFields.scalarWhiteNoiseL2 3
        (equatorKernelLimitMap (gffLocalSobolevModeTest i)) := by
  filter_upwards [ae_tendsto_equatorHaarCommonSubsequence_localModes] with ω hω
  change limUnder atTop (fun n => equatorHaarPartialDistribution
      (GaussianFields.gaussianIndexTruncation
        _ (equatorHaarCommonSubsequence n))
      ω (gffLocalSobolevModeTest i)) = _
  rw [(hω i).limUnder_eq]

/-- The cosine-coordinate limits are square summable almost everywhere on each local chart. -/
theorem ae_summable_equatorHaarCommonCosEval (R : ℕ) :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      Summable fun k : Fin 2 → ℤ =>
        (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω) ^ 2 := by
  filter_upwards [(ae_summable_gffLocalCosSobolevModeEvaluation R),
    ae_all_iff.mpr (fun k => ae_equatorHaarCommonEval_localMode (R, Sum.inl k))]
    with ω hω heq
  have heq' (k : Fin 2 → ℤ) :
      equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω =
        GaussianFields.scalarWhiteNoiseL2 3
          (equatorKernelLimitMap (gffLocalCosSobolevModeTest R k)) ω := heq k
  apply hω.congr
  intro k
  rw [← heq' k]

/-- The sine-coordinate limits are square summable almost everywhere on each local chart. -/
theorem ae_summable_equatorHaarCommonSinEval (R : ℕ) :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      Summable fun k : Fin 2 → ℤ =>
        (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) ^ 2 := by
  filter_upwards [(ae_summable_gffLocalSinSobolevModeEvaluation R),
    ae_all_iff.mpr (fun k => ae_equatorHaarCommonEval_localMode (R, Sum.inr k))]
    with ω hω heq
  have heq' (k : Fin 2 → ℤ) :
      equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω =
        GaussianFields.scalarWhiteNoiseL2 3
          (equatorKernelLimitMap (gffLocalSinSobolevModeTest R k)) ω := heq k
  apply hω.congr
  intro k
  rw [← heq' k]

end DOZZ

namespace DOZZ

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology lp

/-!
# DOZZ.GFF.TorusLocalDistribution

On each concrete torus chart, square-summable random Fourier coordinates define a continuous
linear functional. The scalar evaluation is also defined as a measurable limit of finite Fourier
sums, so it remains measurable before restricting to the full-measure square-summability event.
-/

/-- A square-summable complex sequence as an element of complex `ℓ²`. -/
def gffComplexLpOfSummableNormSquares {ι : Type*} (f : ι → ℂ)
    (h : Summable fun i => ‖f i‖ ^ 2) : lp (fun _ : ι => ℂ) (2 : ℝ≥0∞) := by
  have hmem : Memℓp f (2 : ℝ≥0∞) := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa using h
  exact ⟨f, hmem⟩

/-- The complex local random mode vector. Its coordinates are the normalized cosine evaluation
minus `i` times the normalized sine evaluation. -/
def equatorHaarCommonComplexEvalLp (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hcos : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω) ^ 2)
    (hsin : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) ^ 2) :
    lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) := by
  let b : (Fin 2 → ℤ) → ℂ := fun k =>
    (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω : ℂ) -
      Complex.I * (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω : ℂ)
  have hpoint (k : Fin 2 → ℤ) : ‖b k‖ ^ 2 =
      (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω) ^ 2 +
        (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [b, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hb : Summable fun k : Fin 2 → ℤ => ‖b k‖ ^ 2 := by
    refine (hcos.add hsin).congr fun k => ?_
    rw [hpoint]
  exact gffComplexLpOfSummableNormSquares b hb

/-- Pair a local complex Fourier coefficient vector with the sample's complex mode vector and
take the real component. -/
def equatorLocalFourierPairingCLM (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hcos : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω) ^ 2)
    (hsin : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) ^ 2) :
    lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (innerSL ℂ (equatorHaarCommonComplexEvalLp R ω hcos hsin)))

@[simp]
theorem equatorLocalFourierPairingCLM_apply (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hcos : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω) ^ 2)
    (hsin : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) ^ 2)
    (c : lp (fun _ : Fin 2 → ℤ => ℂ) (2 : ℝ≥0∞)) :
    equatorLocalFourierPairingCLM R ω hcos hsin c =
      (⟪equatorHaarCommonComplexEvalLp R ω hcos hsin, c⟫_ℂ).re := rfl

/-- The local chart distribution obtained by pairing the sample mode vector with the weighted
Fourier coefficient map. -/
def equatorLocalFourierDistributionCLM (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hcos : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω) ^ 2)
    (hsin : Summable fun k : Fin 2 → ℤ =>
      (equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) ^ 2) :
    TestFn →L[ℝ] ℝ :=
  (equatorLocalFourierPairingCLM R ω hcos hsin).comp
    (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R))

/-- A finite Fourier sum for one test, written in real cosine and sine coordinates. -/
def equatorLocalFourierPartialEval (R : ℕ) (f : TestFn)
    (s : Finset (Fin 2 → ℤ))
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : ℝ :=
  s.sum fun k =>
    (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
        equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
        (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
          equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω

theorem equatorLocalFourierPartialEval_insert (R : ℕ) (f : TestFn)
    (s : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) (hk : k ∉ s)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) :
    equatorLocalFourierPartialEval R f (insert k s) ω =
      ((torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
          equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
        (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
          equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) +
    equatorLocalFourierPartialEval R f s ω := by
  simp [equatorLocalFourierPartialEval, Finset.sum_insert hk]

/-- The measurable scalar Fourier limit on a local chart, defined for every sample by a filter
limit of finite sums. -/
def equatorLocalFourierEval (R : ℕ) (f : TestFn)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : ℝ :=
  limUnder atTop (equatorLocalFourierPartialEval R f · ω)

theorem measurable_equatorLocalFourierPartialEval (R : ℕ) (f : TestFn)
    (s : Finset (Fin 2 → ℤ)) :
    Measurable (equatorLocalFourierPartialEval R f s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact measurable_const
  | @insert k s hk ih =>
      have hm : Measurable (fun ω =>
          (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
              equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
            (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
            equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω) := (measurable_const.mul
        (measurable_equatorHaarCommonEval _)).sub
        (measurable_const.mul (measurable_equatorHaarCommonEval _))
      have heq : equatorLocalFourierPartialEval R f (insert k s) = fun ω =>
          (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
              equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
            (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
              equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω +
            equatorLocalFourierPartialEval R f s ω := by
        funext ω
        exact equatorLocalFourierPartialEval_insert R f s k hk ω
      measurability

theorem measurable_equatorLocalFourierEval (R : ℕ) (f : TestFn) :
    Measurable (equatorLocalFourierEval R f) := by
  exact (StronglyMeasurable.limUnder (fun s => (measurable_equatorLocalFourierPartialEval R f s).stronglyMeasurable)).measurable

/-- The finite real Fourier pairing is the real part of the complex `ℓ²` inner product. -/
theorem hasSum_equatorLocalFourierPartialEval (R : ℕ) (f : TestFn)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hcos : Summable fun k =>
      equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω ^ 2)
    (hsin : Summable fun k =>
      equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω ^ 2) :
    HasSum (fun k =>
      (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
          equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
        (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
          equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω)
      (equatorLocalFourierPairingCLM R ω hcos hsin
        (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f)) := by
  let b := equatorHaarCommonComplexEvalLp R ω hcos hsin
  let c := torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f
  have hreal := (lp.hasSum_inner b c).mapL Complex.reCLM
  have hterms (k : Fin 2 → ℤ) : (⟪b k, c k⟫_ℂ).re =
      (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
          equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
    (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
          equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω := by
    rw [RCLike.inner_apply]
    change (c k * star
      (equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
        Complex.I * equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω)).re = _
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hsum : HasSum (fun k =>
      (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).re *
          equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω -
        (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f k).im *
          equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω)
      (Complex.re ⟪b, c⟫_ℂ) := by
    change HasSum (fun k => (⟪b k, c k⟫_ℂ).re)
      (⟪b, c⟫_ℂ).re at hreal
    simpa only [hterms] using hreal
  assumption

/-- On the square-summability event, the measurable local scalar limit equals the continuous
Fourier-pairing functional. -/
theorem equatorLocalFourierEval_eq_distributionCLM_apply (R : ℕ) (f : TestFn)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hcos : Summable fun k =>
      equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω ^ 2)
    (hsin : Summable fun k =>
      equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω ^ 2) :
    equatorLocalFourierEval R f ω =
      equatorLocalFourierDistributionCLM R ω hcos hsin f := by
  have hsum := hasSum_equatorLocalFourierPartialEval R f ω hcos hsin
  have hlim : Tendsto (equatorLocalFourierPartialEval R f · ω) atTop
      (𝓝 ((equatorLocalFourierPairingCLM R ω hcos hsin)
        (torusH2WeightedFourierCoeffCLM (gffLocalModeBoxSide R) f))) := hsum
  conv_lhs => unfold DOZZ.equatorLocalFourierEval
  rw [hlim.limUnder_eq]
  rfl

/-- The nonnegative extended-real square sum of the local cosine coordinates. -/
def equatorHaarCommonCosEnergyTsum (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℤ,
    ENNReal.ofReal ((equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω : ℝ) ^ 2)

/-- The nonnegative extended-real square sum of the local sine coordinates. -/
def equatorHaarCommonSinEnergyTsum (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℤ,
    ENNReal.ofReal ((equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω : ℝ) ^ 2)

/-- The common full-measure event on which every local cosine and sine coordinate sequence is in
`ℓ²`. The definition by extended-real sums makes the event measurable. -/
def equatorHaarCommonGood (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : Prop :=
  ∀ R : ℕ, equatorHaarCommonCosEnergyTsum R ω ≠ ∞ ∧
    equatorHaarCommonSinEnergyTsum R ω ≠ ∞

theorem measurable_equatorHaarCommonCosEnergyTsum (R : ℕ) :
    Measurable (equatorHaarCommonCosEnergyTsum R) := by
  apply Measurable.tsum
  intro k
  exact ENNReal.measurable_ofReal.comp
    ((measurable_equatorHaarCommonEval _).pow_const 2)

theorem measurable_equatorHaarCommonSinEnergyTsum (R : ℕ) :
    Measurable (equatorHaarCommonSinEnergyTsum R) := by
  apply Measurable.tsum
  intro k
  exact ENNReal.measurable_ofReal.comp
    ((measurable_equatorHaarCommonEval _).pow_const 2)

theorem measurableSet_equatorHaarCommonGood :
    MeasurableSet {ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2 |
      equatorHaarCommonGood ω} := by
  erw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun (R : ℕ) => ?_
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.preimage (MeasurableSet.compl (measurableSet_singleton ∞))
      (measurable_equatorHaarCommonCosEnergyTsum R)
  · exact MeasurableSet.preimage (MeasurableSet.compl (measurableSet_singleton ∞))
      (measurable_equatorHaarCommonSinEnergyTsum R)

theorem equatorHaarCommonCosEnergyTsum_ne_top_of_summable (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (h : Summable fun k =>
      equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω ^ 2) :
    equatorHaarCommonCosEnergyTsum R ω ≠ ∞ := by
  exact h.tsum_ofReal_ne_top

theorem equatorHaarCommonSinEnergyTsum_ne_top_of_summable (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (h : Summable fun k =>
      equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω ^ 2) :
    equatorHaarCommonSinEnergyTsum R ω ≠ ∞ := by
  exact h.tsum_ofReal_ne_top

theorem ae_equatorHaarCommonGood :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      equatorHaarCommonGood ω := by
  have hcos :=
    ae_all_iff.mpr ae_summable_equatorHaarCommonCosEval
  have hsin :=
    ae_all_iff.mpr ae_summable_equatorHaarCommonSinEval
  filter_upwards [hcos, hsin] with ω hcos hsin
  intro R
  constructor
  · exact equatorHaarCommonCosEnergyTsum_ne_top_of_summable R ω (hcos R)
  · exact equatorHaarCommonSinEnergyTsum_ne_top_of_summable R ω (hsin R)

theorem equatorHaarCommonCosEval_summable_of_good (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) :
    Summable fun k =>
      equatorHaarCommonEval (gffLocalCosSobolevModeTest R k) ω ^ 2 := by
  unfold DOZZ.equatorHaarCommonGood at hω
  simpa [equatorHaarCommonCosEnergyTsum, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (hω R).1

theorem equatorHaarCommonSinEval_summable_of_good (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) :
    Summable fun k =>
      equatorHaarCommonEval (gffLocalSinSobolevModeTest R k) ω ^ 2 := by
  unfold DOZZ.equatorHaarCommonGood at hω
  simpa [equatorHaarCommonSinEnergyTsum, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (hω R).2

end DOZZ

section

/-!
# DOZZ.GFF.TorusFourierTestApprox

Cutoff Fourier partial sums for a compactly supported test on one of the concrete torus boxes.
These approximants are used to identify the samplewise local Fourier functional with the G4
isonormal evaluation.
-/

noncomputable section

open MeasureTheory
open Filter
open Set Metric
open scoped ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by
  infer_instance

/-- The real `L²` Fourier term for one coefficient of a periodized test. -/
def torusRealFourierTerm (L : ℝ) (f : TestFn) (k : Fin 2 → ℤ) :
    Lp ℝ 2 (volume : Measure GFFUnitTorus2) :=
  torusFourierRealPartCLM
    (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k •
      UnitAddTorus.mFourierLp 2 k)

/-- A finite real Fourier sum in the normalized torus `L²` space. -/
def torusRealFourierPartialSum (L : ℝ) (f : TestFn)
    (s : Finset (Fin 2 → ℤ)) : Lp ℝ 2 (volume : Measure GFFUnitTorus2) :=
  s.sum fun k => torusRealFourierTerm L f k

/-- The real Fourier partial sums converge in `L²` to the real part of the periodized test. -/
theorem torusRealFourierPartialSum_tendsto (L : ℝ) (f : TestFn) :
    Tendsto (torusRealFourierPartialSum L f) atTop
      (𝓝 (torusFourierRealPartCLM (torusPeriodizationLp L f))) := hasSum_torusPeriodization_realFourier L f

/-- The compactly supported test obtained by multiplying the finite real Fourier sum by the
chosen smooth cutoff. -/
def equatorLocalFourierPartialTest (R L : ℝ) (hR : 0 < R)
    (f : TestFn) (s : Finset (Fin 2 → ℤ)) : TestFn :=
  s.sum fun k =>
    (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re •
        localTorusCosTest R L hR k -
      (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im •
        localTorusSinTest R L hR k

theorem equatorLocalFourierPartialTest_apply (R L : ℝ) (hR : 0 < R)
    (f : TestFn) (s : Finset (Fin 2 → ℤ)) (z : ℂ) :
    equatorLocalFourierPartialTest R L hR f s z =
      s.sum fun k =>
        (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re *
            localTorusCosTest R L hR k z -
          (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im *
            localTorusSinTest R L hR k z := by
  simp [equatorLocalFourierPartialTest, smul_eq_mul]

/-- The common Haar mode limit agrees almost everywhere with the G4 evaluation of the
unnormalized cutoff cosine mode, after undoing the Sobolev weight. -/
theorem ae_equatorHaarCommonEval_cosScale (r : ℕ) (k : Fin 2 → ℤ) :
    (equatorHaarCommonEval (gffLocalCosSobolevModeTest r k)) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      ((torusSobolevWeight k)⁻¹ *
        equatorFieldL2 (localTorusCosTest (gffLocalModeRadius r)
          (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k) ·) := by
  have hcoe : (equatorFieldL2 (gffLocalCosSobolevModeTest r k)) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (fun ω => (torusSobolevWeight k)⁻¹ * equatorFieldL2
        (localTorusCosTest (gffLocalModeRadius r)
          (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k) ω) := by
    simp [gffLocalCosSobolevModeTest, map_smul]
    filter_upwards [Lp.coeFn_smul (torusSobolevWeight k)⁻¹
      (equatorFieldL2 (localTorusCosTest (gffLocalModeRadius r)
        (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k))] with ω hω
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using hω
  exact (ae_equatorHaarCommonEval_localMode (r, Sum.inl k)).trans hcoe

/-- The sine version of `ae_equatorHaarCommonEval_cosScale`. -/
theorem ae_equatorHaarCommonEval_sinScale (r : ℕ) (k : Fin 2 → ℤ) :
    (equatorHaarCommonEval (gffLocalSinSobolevModeTest r k)) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      ((torusSobolevWeight k)⁻¹ *
        equatorFieldL2 (localTorusSinTest (gffLocalModeRadius r)
          (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k) ·) := by
  have hcoe : (equatorFieldL2 (gffLocalSinSobolevModeTest r k)) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (fun ω => (torusSobolevWeight k)⁻¹ * equatorFieldL2
        (localTorusSinTest (gffLocalModeRadius r)
          (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k) ω) := by
    simp [gffLocalSinSobolevModeTest, map_smul]
    filter_upwards [Lp.coeFn_smul (torusSobolevWeight k)⁻¹
      (equatorFieldL2 (localTorusSinTest (gffLocalModeRadius r)
        (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k))] with ω hω
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using hω
  exact (ae_equatorHaarCommonEval_localMode (r, Sum.inr k)).trans hcoe

/-- A finite local Fourier evaluation is almost everywhere the G4 evaluation of the corresponding
cutoff Fourier test. -/
theorem ae_equatorLocalFourierPartialEval_eq_equatorFieldL2
    (r : ℕ) (f : TestFn) (s : Finset (Fin 2 → ℤ))
    (hsupp : Function.support f ⊆
      ball 0 (gffLocalModeRadius r - 1)) :
    (equatorLocalFourierPartialEval r f s) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (equatorFieldL2
        (equatorLocalFourierPartialTest (gffLocalModeRadius r)
          (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) f s)) := by
  classical
  let R := gffLocalModeRadius r
  let L := gffLocalModeBoxSide r
  have hRbox : gffLocalModeRadius r - 1 + 2 < gffLocalModeBoxSide r / 2 := by
    dsimp [gffLocalModeRadius, gffLocalModeBoxSide]
    ring_nf
    linarith
  have hcoords : ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      ∀ k : Fin 2 → ℤ,
        equatorHaarCommonEval (gffLocalCosSobolevModeTest r k) ω =
          (torusSobolevWeight k)⁻¹ * equatorFieldL2
            (localTorusCosTest _
              (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k) ω ∧
        equatorHaarCommonEval (gffLocalSinSobolevModeTest r k) ω =
          (torusSobolevWeight k)⁻¹ * equatorFieldL2
            (localTorusSinTest _
              (gffLocalModeBoxSide r) (gffLocalModeRadius_pos r) k) ω := by
    filter_upwards [ae_all_iff.mpr (ae_equatorHaarCommonEval_cosScale r),
      ae_all_iff.mpr (ae_equatorHaarCommonEval_sinScale r)] with ω hcos hsin
    intro k
    constructor
    · exact hcos k
    · exact hsin k
  let term : (Fin 2 → ℤ) → TestFn := fun k =>
    (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re •
        localTorusCosTest R L (gffLocalModeRadius_pos r) k -
      (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im •
        localTorusSinTest R L (gffLocalModeRadius_pos r) k
  have hsumLp : equatorFieldL2 (s.sum term) = s.sum (fun k => equatorFieldL2 (term k)) := by
    simp
  have hsumAE : (equatorFieldL2 (s.sum term)) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (fun ω => s.sum fun k => equatorFieldL2 (term k) ω) := by
    filter_upwards [Lp.coeFn_finsetSum s (fun k => equatorFieldL2 (term k))] with ω hω
    simpa only [hsumLp, Finset.sum_apply] using hω
  have htermAE (k : Fin 2 → ℤ) :
      (equatorFieldL2 (term k)) =ᵐ[
        GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (fun ω => (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re *
          equatorFieldL2 (localTorusCosTest R L (gffLocalModeRadius_pos r) k) ω -
        (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im *
          equatorFieldL2 (localTorusSinTest R L (gffLocalModeRadius_pos r) k) ω) := by
    let a := (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re
    let b := (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im
    conv => arg 2; rhs; rhs; simp [term, a, b, map_sub, map_smul]
    filter_upwards [Lp.coeFn_sub
        _
        (b • equatorFieldL2 (localTorusSinTest R L (gffLocalModeRadius_pos r) k)),
      Lp.coeFn_smul a
        (equatorFieldL2 (localTorusCosTest R L (gffLocalModeRadius_pos r) k)),
      Lp.coeFn_smul b
        (equatorFieldL2 (localTorusSinTest R L (gffLocalModeRadius_pos r) k))] with ω hsub hcos hsin
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using
      hsub.trans (congrArg₂ (fun x y : ℝ => x - y) hcos hsin)
  filter_upwards [hcoords, hsumAE,
    ae_all_iff.mpr htermAE] with ω hω hsum hterm
  change s.sum (fun k =>
    (torusH2WeightedFourierCoeffCLM L f k).re *
        equatorHaarCommonEval (gffLocalCosSobolevModeTest r k) ω -
      (torusH2WeightedFourierCoeffCLM L f k).im *
        equatorHaarCommonEval (gffLocalSinSobolevModeTest r k) ω) =
    equatorFieldL2 (s.sum term) ω
  rw [hsum]
  apply Finset.sum_congr rfl
  intro k hk
  have hwpos : 0 < torusSobolevWeight k := by
    dsimp [torusSobolevWeight]
    positivity
  rw [torusH2WeightedFourierCoeffCLM_apply L
    (gffLocalModeRadius r - 1) (by
      dsimp [L, gffLocalModeBoxSide, gffLocalModeRadius]
      positivity) hRbox f hsupp k]
  rw [hω k |>.1, hω k |>.2, hterm k, Complex.real_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp; ring

end DOZZ

end

end

section

/-!
# DOZZ.GFF.TorusBoxL2

The local chart identifies the compactly supported plane `L²` norm with the unit-torus norm after
rescaling by the physical box side.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by
  infer_instance

private def centeredUnitBox : Set (Fin 2 → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)}

private theorem measurableSet_centeredUnitBox : MeasurableSet centeredUnitBox := by
  have hEq : centeredUnitBox =
      ⋂ i : Fin 2, {x : Fin 2 → ℝ |
        x i ∈ Set.Ioc (-1 / 2) ((-1 / 2) + 1)} := by
    ext x
    norm_num [centeredUnitBox]
  measurability

private theorem torusBoxPoint_rep (L : ℝ)
    (x : {x : Fin 2 → ℝ //
      ∀ i, x i ∈ Set.Ioc (-1 / 2) ((-1 / 2) + 1)}) :
    torusBoxPoint L (fun i => (x.1 i : UnitAddCircle)) =
      L • Complex.measurableEquivPi.symm x.1 := by
  let e := UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 2 => (-1 / 2 : ℝ))
  have he : e (fun i => x.1 i) = x := by
    exact e.apply_symm_apply x
  apply Complex.ext
  · simp [torusBoxPoint, e, he, Complex.measurableEquivPi_symm_apply,
      Complex.real_smul]
  · simp [torusBoxPoint, e, he, Complex.measurableEquivPi_symm_apply,
      Complex.real_smul]

/-- A function supported strictly inside the fundamental box has its plane square integral equal
to the torus square integral times the box area. -/
theorem integral_sq_eq_torusBox (L : ℝ) (hL : 0 < L) (g : ℂ → ℝ)
    (hsupp : Function.support g ⊆ ball (0 : ℂ) (L / 2)) :
    (∫ z : ℂ, g z ^ 2) = L ^ 2 *
      ∫ t : GFFUnitTorus2, g (torusBoxPoint L t) ^ 2 := by
  let H := (g · ^ 2)
  let Hpi : (Fin 2 → ℝ) → ℝ := fun x =>
    g (L • Complex.measurableEquivPi.symm x) ^ 2
  have hsuppPi : Function.support Hpi ⊆ centeredUnitBox := by
    intro x hx
    by_contra hxbox
    change ¬ ∀ i, x i ∈ Set.Ioc (-1 / 2) ((-1 / 2) + 1) at hxbox
    push Not at hxbox
    obtain ⟨i, hi⟩ := hxbox
    let z := L • Complex.measurableEquivPi.symm x
    have hcoord : L / 2 ≤ ‖z‖ := by
      have hi' : x i ≤ -1 / 2 ∨ 1 / 2 < x i := by
        by_cases hlo : x i ≤ -1 / 2
        · exact Or.inl hlo
        · have hnotUpper : ¬ x i ≤ (-1 / 2) + 1 := by
            intro hu
            exact hi ⟨lt_of_not_ge hlo, hu⟩
          conv at hnotUpper => rhs; rhs; norm_num
          exact Or.inr (lt_of_not_ge hnotUpper)
      have hcoordAbs : L / 2 ≤ |z.re| ∨ L / 2 ≤ |z.im| := by
        fin_cases i
        · have hi0 : x 0 ≤ -1 / 2 ∨ 1 / 2 < x 0 := hi'
          conv_lhs => rhs; rhs; simp [z, Complex.measurableEquivPi_symm_apply, Complex.real_smul]
          rcases hi0 with hleft | hright
          · left
            rw [abs_of_nonpos (by nlinarith)]
            nlinarith
          · left
            rw [abs_of_pos (by nlinarith)]
            nlinarith
        · have hi1 : x 1 ≤ -1 / 2 ∨ 1 / 2 < x 1 := hi'
          conv_rhs => rhs; rhs; simp [z, Complex.measurableEquivPi_symm_apply, Complex.real_smul]
          rcases hi1 with hleft | hright
          · right
            rw [abs_of_nonpos (by nlinarith)]
            nlinarith
          · right
            rw [abs_of_pos (by nlinarith)]
            nlinarith
      rcases hcoordAbs with h | h
      · exact h.trans (Complex.abs_re_le_norm z)
      · exact h.trans (Complex.abs_im_le_norm z)
    have hnot : z ∉ ball 0 (L / 2) := by
      simpa using hcoord
    have hg_ne : g (L • Complex.measurableEquivPi.symm x) ≠ 0 := by
      intro hgzero
      apply hx
      unfold Hpi
      rw [hgzero]
      norm_num
    exact hnot (hsupp hg_ne)
  have hchange : (∫ z : ℂ, g (L • z) ^ 2) = ∫ x : Fin 2 → ℝ, Hpi x := by
    refine Eq.trans ?_ ((Complex.volume_preserving_equiv_pi).integral_comp' Hpi)
    apply integral_congr_ae
    filter_upwards [] with z
    unfold Hpi
    simp
  have hpre := UnitAddTorus.integral_preimage
    (fun t : GFFUnitTorus2 => g (torusBoxPoint L t) ^ 2)
    (fun _ : Fin 2 => (-1 / 2 : ℝ))
  trans L ^ 2 * ∫ z : ℂ, g (L • z) ^ 2
  · trans L ^ 2 * (L ^ 2)⁻¹ * ∫ z : ℂ, g z ^ 2
    · field_simp
    rw [show (∫ z : ℂ, g (L • z) ^ 2) =
      (L ^ 2)⁻¹ * ∫ z : ℂ, g z ^ 2 by
      simpa [Complex.finrank_real_complex, abs_of_pos,
        smul_eq_mul] using MeasureTheory.Measure.integral_comp_smul
          (μ := volume) (g · ^ 2) L]; ring
  rw [hchange, show (∫ x, Hpi x ∂volume) = ∫ x in centeredUnitBox, Hpi x ∂volume by
    rw [← integral_indicator measurableSet_centeredUnitBox]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ centeredUnitBox
    · simp [hx]
    · have hzero : Hpi x = 0 := by
        by_contra hn
        exact hx (hsuppPi hn)
      simp [hx, hzero]]
  congr 1
  symm
  trans ∫ (x : Fin 2 → ℝ) in centeredUnitBox,
    g (torusBoxPoint L (fun i => x i)) ^ 2
  · assumption
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_centeredUnitBox] with x hx
  simp [Hpi, torusBoxPoint_rep L ⟨x, (by assumption)⟩]

end DOZZ

end

end

section

/-!
# DOZZ.GFF.TorusFourierTestPullback

The compactly supported cosine and sine modes are the real and imaginary parts of the complex
Fourier characters on the chosen torus box.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by
  infer_instance

private theorem mFourier_realBox_eq_exp (k : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier k (fun i => x i) =
      Complex.exp (2 * Real.pi * Complex.I *
        (k 0 * x 0 + k 1 * x 1)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A torus character evaluated at the scaled representative point has the phase used by the
local trigonometric tests. -/
theorem mFourier_torusBoxPoint_eq_exp (L : ℝ) (hL : 0 < L)
    (k : Fin 2 → ℤ) (t : GFFUnitTorus2) :
    UnitAddTorus.mFourier k t =
      Complex.exp (Complex.I * torusModePhase L k (torusBoxPoint L t)) := by
  let e := UnitAddTorus.measurableEquivPiIoc
    (fun _ : Fin 2 => (-1 / 2 : ℝ))
  let x := (e t).1
  have ht : t = fun i => (x i : UnitAddCircle) := (e.symm_apply_apply t).symm
  have hbox : torusBoxPoint L t = ⟨L * x 0, L * x 1⟩ := rfl
  rw [ht, mFourier_realBox_eq_exp, ← ht, hbox, torusModePhase]
  congr 1
  push_cast
  field_simp [ne_of_gt hL]

theorem torusBox_cos_eq_mFourier_re (L : ℝ) (hL : 0 < L)
    (k : Fin 2 → ℤ) (t : GFFUnitTorus2) :
    Real.cos (torusModePhase L k (torusBoxPoint L t)) =
      (UnitAddTorus.mFourier k t).re := by
  rw [mFourier_torusBoxPoint_eq_exp L hL k t]
  conv_rhs => arg 1; arg 1; equals torusModePhase L k (torusBoxPoint L t) * Complex.I => ring
  exact (Complex.exp_ofReal_mul_I_re _).symm

theorem torusBox_sin_eq_mFourier_im (L : ℝ) (hL : 0 < L)
    (k : Fin 2 → ℤ) (t : GFFUnitTorus2) :
    Real.sin (torusModePhase L k (torusBoxPoint L t)) =
      (UnitAddTorus.mFourier k t).im := by
  rw [mFourier_torusBoxPoint_eq_exp L hL k t]
  conv_rhs => arg 1; arg 1; equals torusModePhase L k (torusBoxPoint L t) * Complex.I => ring
  exact (Complex.exp_ofReal_mul_I_im _).symm

theorem localTorusCosTest_torusBoxPoint (R L : ℝ) (hR : 0 < R)
    (hL : 0 < L) (k : Fin 2 → ℤ) (t : GFFUnitTorus2) :
    localTorusCosTest R L hR k (torusBoxPoint L t) =
      localTorusCutoff R hR (torusBoxPoint L t) *
        (UnitAddTorus.mFourier k t).re := by
  rw [localTorusCosTest_apply, torusBox_cos_eq_mFourier_re L hL k t]

theorem localTorusSinTest_torusBoxPoint (R L : ℝ) (hR : 0 < R)
    (hL : 0 < L) (k : Fin 2 → ℤ) (t : GFFUnitTorus2) :
    localTorusSinTest R L hR k (torusBoxPoint L t) =
      localTorusCutoff R hR (torusBoxPoint L t) *
        (UnitAddTorus.mFourier k t).im := by
  rw [localTorusSinTest_apply, torusBox_sin_eq_mFourier_im L hL k t]

end DOZZ

end

end

section

/-!
# DOZZ.GFF.TorusFourierTestL2

The cutoff Fourier tests converge in the local `L²` topology. The comparison uses the concrete
unit-torus Fourier partial sums and the square-integrable covariance kernel bound.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by
  infer_instance

/-- A real Fourier term is represented by the real part of its coefficient times its character. -/
theorem ae_torusRealFourierTerm_apply (L : ℝ) (f : TestFn) (k : Fin 2 → ℤ) :
    (torusRealFourierTerm L f k) =ᵐ[
      volume]
      (fun t =>
        (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re *
            (UnitAddTorus.mFourier k t).re -
          (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im *
            (UnitAddTorus.mFourier k t).im) := by
  let c := UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k
  filter_upwards [Complex.reCLM.coeFn_compLpL
      (c • UnitAddTorus.mFourierLp 2 k),
    Lp.coeFn_smul c (UnitAddTorus.mFourierLp 2 k),
    UnitAddTorus.coeFn_mFourierLp 2 k] with t hreal hsmul hchar
  calc
    torusFourierRealPartCLM (c • UnitAddTorus.mFourierLp 2 k) t =
        Complex.reCLM ((c • UnitAddTorus.mFourierLp 2 k) t) := hreal
    _ = c.re * (UnitAddTorus.mFourier k t).re -
        c.im * (UnitAddTorus.mFourier k t).im := by
      simp_all

/-- The finite real Fourier sum is represented by the corresponding finite sum of real characters. -/
theorem ae_torusRealFourierPartialSum_apply (L : ℝ) (f : TestFn)
    (s : Finset (Fin 2 → ℤ)) :
    (torusRealFourierPartialSum L f s) =ᵐ[
      volume]
      (fun t => s.sum fun k =>
        (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re *
            (UnitAddTorus.mFourier k t).re -
          (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im *
            (UnitAddTorus.mFourier k t).im) := by
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun k => torusRealFourierTerm L f k),
    ae_all_iff.mpr (ae_torusRealFourierTerm_apply L f)] with t hsum hterm
  exact hsum.trans (by
    apply Finset.sum_congr rfl
    intro k hk
    exact hterm k)

/-- The real part of the periodized test agrees with the original test on the representative
physical box. -/
theorem ae_torusFourierRealPart_periodization (L : ℝ) (f : TestFn) :
    (fun t : GFFUnitTorus2 =>
      torusFourierRealPartCLM (torusPeriodizationLp L f) t) =ᵐ[
        (volume : Measure GFFUnitTorus2)]
      (fun t => f (torusBoxPoint L t)) := by
  filter_upwards [Complex.reCLM.coeFn_compLpL (torusPeriodizationLp L f),
    (memLp_torusPeriodizationFunction L f).coeFn_toLp] with t hreal hperiod
  change torusFourierRealPartCLM _ t = _ at hreal
  change torusPeriodizationLp L f t = _ at hperiod
  rw [hreal, hperiod]
  rfl

/-- The local cutoff Fourier test pulls back to the cutoff times the real Fourier partial sum. -/
theorem equatorLocalFourierPartialTest_torusBoxPoint (R L : ℝ) (hR : 0 < R)
    (hL : 0 < L) (f : TestFn) (s : Finset (Fin 2 → ℤ)) (t : GFFUnitTorus2) :
    equatorLocalFourierPartialTest R L hR f s (torusBoxPoint L t) =
      localTorusCutoff R hR (torusBoxPoint L t) *
        s.sum fun k =>
          (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).re *
              (UnitAddTorus.mFourier k t).re -
            (UnitAddTorus.mFourierCoeff (torusPeriodizationLp L f) k).im *
              (UnitAddTorus.mFourier k t).im := by
  rw [equatorLocalFourierPartialTest_apply]
  simp_rw [localTorusCosTest_torusBoxPoint R L hR hL,
    localTorusSinTest_torusBoxPoint R L hR hL]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The local cutoff acts as the identity on a test supported in its inner ball. -/
theorem localTorusCutoff_mul_eq_of_support (R : ℝ) (hR : 0 < R) (f : TestFn)
    (hsupp : Function.support f ⊆ ball 0 (R - 1)) (z : ℂ) :
    localTorusCutoff R hR z * f z = f z := by
  by_cases hz : f z = 0
  · simp [hz]
  · have hnorm : ‖z‖ < R - 1 := by
      simpa using hsupp (Function.mem_support.mpr hz)
    have hzclosed : z ∈ closedBall 0 (R + 1) := by
      simpa [mem_closedBall, dist_eq_norm] using
        (le_of_lt (show ‖z‖ < R + 1 by linarith))
    rw [localTorusCutoff_eq_one R hR hzclosed]
    ring

/-- In `L²`, the squared norm is the integral of the square of the real representative. -/
theorem integral_sq_eq_Lp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) :
    (∫ x, u x ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  trans ⟪u, u⟫_ℝ
  · refine Eq.trans ?_ (MeasureTheory.L2.inner_def u u).symm
    simp
  simp

/-- The difference between a cutoff Fourier test and its target has the support of the cutoff. -/
theorem equatorLocalFourierPartialTest_sub_support_subset (R L : ℝ)
    (hR : 0 < R) (f : TestFn) (s : Finset (Fin 2 → ℤ))
    (hsupp : Function.support f ⊆ ball 0 (R - 1)) :
    Function.support (equatorLocalFourierPartialTest R L hR f s - f) ⊆
      ball 0 (R + 2) := by
  apply Function.support_subset_iff'.2
  intro z hz
  have hcut : localTorusCutoff R hR z = 0 := by
    apply (localTorusCutoff R hR).zero_of_le_dist
    simpa [localTorusCutoff] using hz
  have hpartial : equatorLocalFourierPartialTest R L hR f s z = 0 := by
    simp [equatorLocalFourierPartialTest_apply, localTorusCosTest_apply,
      localTorusSinTest_apply, hcut]
  have hinner : z ∉ ball 0 (R - 1) := by
    intro hin
    exact hz (ball_subset_ball (by linarith) hin)
  have hfz : f z = 0 := by
    by_contra hne
    exact hinner (hsupp (Function.mem_support.mpr hne))
  simp [hpartial, hfz]

/-- The `L²` error of the cutoff Fourier test is bounded by the torus Fourier error. -/
theorem integral_sq_equatorLocalFourierPartialTest_sub_le (R L : ℝ)
    (hR : 0 < R) (hL : 0 < L) (hbox : L / 2 = R + 2)
    (f : TestFn) (s : Finset (Fin 2 → ℤ))
    (hsupp : Function.support f ⊆ ball 0 (R - 1)) :
    (∫ z : ℂ,
      (equatorLocalFourierPartialTest R L hR f s z - f z) ^ 2) ≤
      L ^ 2 *
        ‖torusRealFourierPartialSum L f s -
          torusFourierRealPartCLM (torusPeriodizationLp L f)‖ ^ 2 := by
  let g : TestFn := equatorLocalFourierPartialTest R L hR f s - f
  have hgsupp : Function.support g ⊆ ball 0 (R + 2) := by
    exact equatorLocalFourierPartialTest_sub_support_subset R L hR f s hsupp
  have hgsuppBox : Function.support g ⊆ ball 0 (L / 2) := by
    simpa [hbox] using hgsupp
  have hplane := integral_sq_eq_torusBox L hL g hgsuppBox
  let u : Lp ℝ 2 (volume : Measure GFFUnitTorus2) :=
    torusRealFourierPartialSum L f s -
      torusFourierRealPartCLM (torusPeriodizationLp L f)
  have hpull : (fun t => g (torusBoxPoint L t)) =ᵐ[
      volume]
      (fun t => localTorusCutoff R hR (torusBoxPoint L t) * u t) := by
    filter_upwards [ae_torusRealFourierPartialSum_apply L f s,
      ae_torusFourierRealPart_periodization L f,
      Lp.coeFn_sub (torusRealFourierPartialSum L f s)
        _] with
      t hsum htarget hsub
    change equatorLocalFourierPartialTest R L hR f s (torusBoxPoint L t) -
      f (torusBoxPoint L t) = _
    rw [equatorLocalFourierPartialTest_torusBoxPoint R L hR hL f s t, ← hsum,
      ← localTorusCutoff_mul_eq_of_support R hR f hsupp (torusBoxPoint L t), ← htarget, hsub]
    simp only [Pi.sub_apply]
    ring_nf
  have hleftMeas : Measurable (fun t => g (torusBoxPoint L t)) :=
    g.continuous.measurable.comp (measurable_torusBoxPoint L)
  have hleftMem : MemLp (fun t => g (torusBoxPoint L t)) 2
      volume :=
    MemLp.of_bound hleftMeas.aestronglyMeasurable _
      (ae_of_all _ (by
        intro t
        exact (g : ℂ →ᵇ ℝ).norm_coe_le_norm _))
  have herrMem : MemLp u 2
      volume := Lp.memLp u
  have herrInt : Integrable (u · ^ 2)
      volume := by
    exact herrMem.integrable_sq
  have hpoint : ∀ᵐ t ∂volume,
      g (torusBoxPoint L t) ^ 2 ≤ u t ^ 2 := by
    filter_upwards [hpull] with t ht
    have hχ0 : 0 ≤ localTorusCutoff R hR (torusBoxPoint L t) :=
      (localTorusCutoff R hR).nonneg
    have hχ1 : localTorusCutoff R hR (torusBoxPoint L t) ≤ 1 :=
      (localTorusCutoff R hR).le_one
    have hχsq : localTorusCutoff R hR (torusBoxPoint L t) ^ 2 ≤ 1 := by
      nlinarith
    rw [ht]
    nlinarith
  refine le_of_eq_of_le hplane ?_
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (le_of_le_of_eq (integral_mono_ae hleftMem.integrable_sq herrInt hpoint) (integral_sq_eq_Lp_norm_sq u)) (sq_nonneg L)) rfl

/-- Applying the G4 field to the cutoff Fourier tests converges in `L²` to its value on the
original supported test. -/
theorem tendsto_equatorFieldL2_localFourierPartialTest (R L : ℝ)
    (hR : 0 < R) (hL : 0 < L) (hbox : L / 2 = R + 2)
    (f : TestFn) (hsupp : Function.support f ⊆ ball 0 (R - 1)) :
    Tendsto
      (fun s =>
        equatorFieldL2 (equatorLocalFourierPartialTest R L hR f s))
      atTop (𝓝 (equatorFieldL2 f)) := by
  let target := torusFourierRealPartCLM (torusPeriodizationLp L f)
  let err : Finset (Fin 2 → ℤ) → Lp ℝ 2 (volume : Measure GFFUnitTorus2) :=
    (torusRealFourierPartialSum L f · - target)
  let F : Finset (Fin 2 → ℤ) → Lp ℝ 2
      (GaussianFields.scaleSpaceWhiteNoiseMeasure 2) :=
    fun s => equatorFieldL2 (equatorLocalFourierPartialTest R L hR f s) -
      equatorFieldL2 f
  have herrNorm : Tendsto (‖err ·‖) atTop (𝓝 0) := by
    convert (continuous_norm.tendsto (0 : Lp ℝ 2
      (volume : Measure GFFUnitTorus2))).comp (by
        simpa [err, target] using
          (torusRealFourierPartialSum_tendsto L f).sub_const target) using 1
    · rfl
    · simp
  let Q : ℝ :=
    (∫ p : ℂ × ℂ in ball 0 (R + 2) ×ˢ ball 0 (R + 2),
      ‖gffKernel p.1 p.2‖ ^ 2) ^ (1 / 2 : ℝ)
  have hQ : 0 ≤ Q := by positivity
  let K : ℝ := Q * L ^ 2
  have hK : 0 ≤ K := by positivity
  have hnormWhite (g : TestFn) :
      ‖equatorFieldL2 g‖ = ‖equatorKernelLimitMap g‖ := by
    exact (GaussianFields.scaleSpaceWhiteNoiseL2 2).norm_map _
  have hbound : ∀ s : Finset (Fin 2 → ℤ),
      ‖F s‖ ≤ Real.sqrt K * ‖err s‖ := by
    intro s
    let g : TestFn := equatorLocalFourierPartialTest R L hR f s - f
    have hgsupp : Function.support g ⊆ ball 0 (R + 2) := by
      exact equatorLocalFourierPartialTest_sub_support_subset R L hR f s hsupp
    have hboxSupp : Function.support g ⊆ ball 0 (L / 2) := by
      simpa [hbox] using hgsupp
    have hplane := integral_sq_eq_torusBox L hL g hboxSupp
    have hlocalEnergy := norm_sq_equatorKernelLimitMap_le_localL2
      _ g hgsupp
    have htestL2 := integral_sq_equatorLocalFourierPartialTest_sub_le
      R L hR hL hbox f s hsupp
    have hkernelSq : ‖equatorKernelLimitMap g‖ ^ 2 ≤
        K * ‖err s‖ ^ 2 := by
      trans Q * (∫ z : ℂ, g z ^ 2)
      · conv_rhs => arg 2; equals ∫ z in ball 0 (R + 2), g z ^ 2 =>
          refine Eq.trans ?_ (integral_indicator measurableSet_ball)
          apply integral_congr_ae
          filter_upwards [] with z
          by_cases hz : z ∈ ball 0 (R + 2)
          · simp [hz]
          · have hzero : g z = 0 := by
              by_contra hne
              exact hz (hgsupp (Function.mem_support.mpr hne))
            simp [hz, hzero]
        simpa [Q, Real.norm_eq_abs, sq_abs] using hlocalEnergy
      rw [hplane]
      refine le_of_le_of_eq (b := Q * (L ^ 2 * ‖err s‖ ^ 2)) ?_ ?_
      · have htestL2' : L ^ 2 * ∫ t : GFFUnitTorus2,
            g (torusBoxPoint L t) ^ 2 ≤ L ^ 2 * ‖err s‖ ^ 2 := by
          rw [← hplane]
          simpa [g, err, target] using htestL2
        gcongr
      ring
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg _))).1
    rw [show ‖F s‖ = ‖equatorKernelLimitMap g‖ by
      unfold F
      rw [← equatorFieldL2.map_sub]
      exact hnormWhite g]
    refine le_of_le_of_eq hkernelSq ?_
    rw [mul_pow, Real.sq_sqrt hK]
  have hFNorm :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using tendsto_const_nhds.mul herrNorm)
      (fun s => norm_nonneg _) hbound
  rwa [tendsto_iff_norm_sub_tendsto_zero]

end DOZZ

end

end

section

/-!
# DOZZ.GFF.TorusFourierEvalIdentification

The measurable local Fourier limit agrees almost everywhere with the accepted G4 evaluation.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Topology lp

namespace DOZZ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure GFFUnitTorus2) := by
  infer_instance

/-- The scalar Fourier partial sums converge pointwise on the common square-summability event. -/
theorem ae_tendsto_equatorLocalFourierPartialEval (r : ℕ) (f : TestFn) :
    ∀ᵐ ω ∂GaussianFields.scaleSpaceWhiteNoiseMeasure 2,
      Tendsto (equatorLocalFourierPartialEval r f · ω) atTop
        (𝓝 (equatorLocalFourierEval r f ω)) := by
  filter_upwards [ae_equatorHaarCommonGood] with ω hω
  have hcos := equatorHaarCommonCosEval_summable_of_good r ω hω
  have hsin := equatorHaarCommonSinEval_summable_of_good r ω hω
  have hsum := hasSum_equatorLocalFourierPartialEval r f ω hcos hsin
  rwa [equatorLocalFourierEval_eq_distributionCLM_apply r f ω hcos hsin]

/-- On tests supported in the inner part of a local chart, the local Fourier distribution
evaluation is almost everywhere the G4 isonormal evaluation. -/
theorem ae_equatorLocalFourierEval_eq_equatorFieldL2 (r : ℕ) (f : TestFn)
    (hsupp : Function.support f ⊆
      ball 0 (gffLocalModeRadius r - 1)) :
    (equatorLocalFourierEval r f) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (equatorFieldL2 f) := by
  classical
  let R := gffLocalModeRadius r
  let L := gffLocalModeBoxSide r
  have hR := gffLocalModeRadius_pos r
  let partialTest := equatorLocalFourierPartialTest R L hR f
  have hScalarInMeasure : TendstoInMeasure
      (GaussianFields.scaleSpaceWhiteNoiseMeasure 2)
      (fun s ω => equatorLocalFourierPartialEval r f s ω)
      atTop (equatorFieldL2 f) := by
    apply (tendstoInMeasure_of_tendsto_Lp (tendsto_equatorFieldL2_localFourierPartialTest R L hR (by
      dsimp [L, gffLocalModeBoxSide, gffLocalModeRadius]
      positivity) (by
      dsimp [L, R, gffLocalModeBoxSide, gffLocalModeRadius]
      ring) f hsupp)).congr_left
    intro s
    simpa [partialTest, R, L] using
      (ae_equatorLocalFourierPartialEval_eq_equatorFieldL2 r f s hsupp).symm
  have hScalarAestrong : ∀ s : Finset (Fin 2 → ℤ),
      AEStronglyMeasurable (equatorLocalFourierPartialEval r f s)
        (GaussianFields.scaleSpaceWhiteNoiseMeasure 2) := by
    intro s
    exact (measurable_equatorLocalFourierPartialEval r f s).aestronglyMeasurable
  obtain ⟨ns, hns, hScalarSeqInMeasure⟩ :=
    hScalarInMeasure.exists_seq_tendstoInMeasure_atTop
  have hScalarSeqToEval :=
    tendstoInMeasure_of_tendsto_ae (by
      intro n
      exact hScalarAestrong (ns n)) (by
      filter_upwards [(ae_tendsto_equatorLocalFourierPartialEval r f)] with ω hω
      exact hω.comp hns)
  exact (tendstoInMeasure_ae_unique
   
   
   
    hScalarSeqInMeasure hScalarSeqToEval).symm

end DOZZ

end

end

namespace DOZZ

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

/-!
# DOZZ.GFF.EquatorDistribution

The local Fourier charts are assembled with a smooth locally finite partition into compactly
supported pieces. This avoids any choice of incompatible radius chart for a single test.
-/

/-- A nested cutoff which is one on the ball of radius `n + 2`. -/
def equatorGlobalCutoff (n : ℕ) : ℂ → ℝ :=
  localTorusCutoff ((n : ℝ) + 1) (by positivity)

theorem equatorGlobalCutoff_contDiff (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (equatorGlobalCutoff n) := by
  simpa [equatorGlobalCutoff] using
    (localTorusCutoff _ (by positivity)).contDiff

theorem equatorGlobalCutoff_eq_one (n : ℕ) {z : ℂ}
    (hz : z ∈ closedBall 0 (n + 2)) : equatorGlobalCutoff n z = 1 := by
  conv at hz => lhs; rhs; equals (n + 1) + 1 => ring
  exact localTorusCutoff_eq_one _ (by positivity)
    hz

theorem equatorGlobalCutoff_eq_zero_of_not_mem (n : ℕ) {z : ℂ}
    (hz : z ∉ closedBall 0 (n + 3)) : equatorGlobalCutoff n z = 0 := by
  conv at hz => rhs; lhs; rhs; equals (n + 1) + 2 => ring
  have hnotsupp : z ∉ tsupport (equatorGlobalCutoff n) := by
    simpa [equatorGlobalCutoff, localTorusCutoff_tsupport] using hz
  by_contra hne
  exact (fun hs =>
    hnotsupp (subset_tsupport _ hs)) (Function.mem_support.mpr hne)

/-- The `n`th member of a telescoping smooth partition: the first cutoff, followed by successive
differences. -/
def equatorPartitionFunction (n : ℕ) : ℂ → ℝ :=
  if n = 0 then equatorGlobalCutoff 0
  else equatorGlobalCutoff n - equatorGlobalCutoff (n - 1)

@[simp]
theorem equatorPartitionFunction_zero : equatorPartitionFunction 0 = equatorGlobalCutoff 0 := by
  rfl

theorem equatorPartitionFunction_succ (n : ℕ) :
    equatorPartitionFunction (n + 1) = equatorGlobalCutoff (n + 1) - equatorGlobalCutoff n := by
  rfl

theorem equatorPartitionFunction_contDiff (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (equatorPartitionFunction n) := by
  unfold equatorPartitionFunction
  split_ifs
  · simpa [equatorGlobalCutoff] using
      (localTorusCutoff _ (by norm_num)).contDiff
  · exact (equatorGlobalCutoff_contDiff n).sub (equatorGlobalCutoff_contDiff _)

theorem equatorPartitionFunction_eq_zero_of_not_mem (n : ℕ) {z : ℂ}
    (hz : z ∉ closedBall 0 (n + 3)) : equatorPartitionFunction n z = 0 := by
  by_cases hn : n = 0
  · subst n
    exact equatorGlobalCutoff_eq_zero_of_not_mem 0 hz
  · rw [equatorPartitionFunction, ite_eq_right hn]
    have hprev : equatorGlobalCutoff (n - 1) z = 0 := by
      apply equatorGlobalCutoff_eq_zero_of_not_mem
      intro hzprev
      apply hz
      exact closedBall_subset_closedBall (by
        have hn' : ((n - 1 : ℕ) : ℝ) ≤ n := by
          norm_num
        linarith) hzprev
    simp [equatorGlobalCutoff_eq_zero_of_not_mem n hz, hprev]

/-- The finite telescoping identity for the smooth partition. -/
theorem sum_equatorPartitionFunction_range (N : ℕ) (z : ℂ) :
    (∑ n ∈ Finset.range (N + 1), equatorPartitionFunction n z) =
      equatorGlobalCutoff N z := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp [Finset.sum_range_succ, equatorPartitionFunction_succ, ih, Pi.sub_apply]

/-- Multiplication by one member of the smooth partition, as a continuous map on tests. -/
def equatorPartitionCLM (n : ℕ) : TestFn →L[ℝ] TestFn :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (equatorPartitionFunction_contDiff n)

@[simp]
theorem equatorPartitionCLM_apply (n : ℕ) (f : TestFn) :
    equatorPartitionCLM n f = fun z => f z * equatorPartitionFunction n z := by
  rfl

theorem exists_nat_equatorPartition_tail_zero (f : TestFn) :
    ∃ N : ℕ, ∀ n ≥ N + 1, equatorPartitionCLM n f = 0 := by
  obtain ⟨R, hR, hball⟩ :=
    f.hasCompactSupport.isBounded.subset_ball_lt 0 0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R + 1 < N := exists_nat_gt _
  refine ⟨N, fun n hn => ?_⟩
  have hnN : N ≤ n := by omega
  have hnReal : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hprevNat : N ≤ n - 1 := by omega
  have hprevReal : N ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hprevNat
  ext z
  rw [equatorPartitionCLM_apply]
  by_cases hz : z ∈ tsupport f
  · have hnorm : ‖z‖ < R := by simpa using hball hz
    have hbase : z ∈ closedBall 0 (N + 2) := by
      have hnormle : ‖z‖ ≤ N + 2 := by linarith
      simpa [mem_closedBall, dist_eq_norm] using hnormle
    have hcur := equatorGlobalCutoff_eq_one n (closedBall_subset_closedBall (by linarith) hbase)
    have hprev : equatorGlobalCutoff (n - 1) z = 1 := by
      apply equatorGlobalCutoff_eq_one _
      exact closedBall_subset_closedBall (by linarith) hbase
    change _ * _ = 0
    rw [equatorPartitionFunction, ite_eq_right (by omega : n ≠ 0)]
    simp_all
  · have hfz : f z = 0 := by
      by_contra hne
      exact hz (Function.mem_support.mpr hne |> subset_tsupport f)
    simp [hfz]

theorem exists_nat_equatorPartition_zero_on_compact
    (K : TopologicalSpace.Compacts ℂ) :
    ∃ N : ℕ, ∀ n ≥ N + 1, ∀ z ∈ K,
      equatorPartitionFunction n z = 0 := by
  obtain ⟨R, hR, hball⟩ :=
    K.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R + 1 < N := exists_nat_gt _
  refine ⟨N, fun n hn z hz => ?_⟩
  have hnReal : (N : ℝ) ≤ n := by exact_mod_cast by omega
  have hprevReal : N ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast by omega
  have hnorm : ‖z‖ < R := by simpa using hball hz
  have hbase : z ∈ closedBall 0 (N + 2) := by
    have hnormle : ‖z‖ ≤ N + 2 := by linarith
    simpa [mem_closedBall, dist_eq_norm] using hnormle
  rw [equatorPartitionFunction, ite_eq_right (by omega), Pi.sub_apply, show equatorGlobalCutoff n z = 1 by
    apply equatorGlobalCutoff_eq_one n
    exact closedBall_subset_closedBall (by linarith) hbase]
  conv_lhs => rhs; equals 1 =>
    apply equatorGlobalCutoff_eq_one _
    exact closedBall_subset_closedBall (by linarith) hbase
  simp

/-- The local continuous distribution selected for a sample in the full-measure event. -/
def equatorLocalChartCLM (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) : TestFn →L[ℝ] ℝ :=
  equatorLocalFourierDistributionCLM R ω
    (equatorHaarCommonCosEval_summable_of_good R ω hω)
    (equatorHaarCommonSinEval_summable_of_good R ω hω)

/-- The `n`th compactly supported local Fourier chart applied to the `n`th partition piece. -/
def equatorDistributionTerm (n : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) : TestFn →L[ℝ] ℝ :=
  (equatorLocalChartCLM (n + 5) ω hω).comp (equatorPartitionCLM n)

/-- A local Fourier evaluation of the zero test is zero. -/
@[simp]
theorem equatorLocalFourierEval_zero (R : ℕ)
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) :
    equatorLocalFourierEval R 0 ω = 0 := by
  unfold equatorLocalFourierEval
  have hzero : (fun s => equatorLocalFourierPartialEval R 0 s ω) = fun _ => 0 := by
    funext s
    simp [equatorLocalFourierPartialEval]
  rw [hzero]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

/-- Finite partial sums of the partitioned local chart evaluations. -/
def equatorDistributionPartialSum
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    equatorLocalFourierEval (n + 5) (equatorPartitionCLM n f) ω

/-- The scalar limit of the partitioned local evaluations. On the good event the series is
eventually constant for each test. -/
def equatorDistributionSeriesEval
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) : ℝ :=
  limUnder atTop (equatorDistributionPartialSum ω f)

/-- The global test evaluation, set to zero on the exceptional null set. -/
def equatorDistributionEval
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) : ℝ :=
  by classical
    exact if equatorHaarCommonGood ω then equatorDistributionSeriesEval ω f else 0

theorem measurable_equatorDistributionPartialSum
    (f : TestFn) (N : ℕ) :
    Measurable (equatorDistributionPartialSum · f N) := by
  apply Finset.measurable_fun_sum
  intro n hn
  exact measurable_equatorLocalFourierEval _ _

theorem measurable_equatorDistributionSeriesEval (f : TestFn) :
    Measurable (equatorDistributionSeriesEval · f) := by
  exact (StronglyMeasurable.limUnder (fun N => (measurable_equatorDistributionPartialSum f N).stronglyMeasurable)).measurable

theorem measurable_equatorDistributionEval (f : TestFn) :
    Measurable (equatorDistributionEval · f) := by
  classical
  exact Measurable.ite measurableSet_equatorHaarCommonGood
    (measurable_equatorDistributionSeriesEval f) measurable_const

theorem equatorDistributionPartialSum_eventually_const_of_tail_zero
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) (N : ℕ)
    (hN : ∀ n ≥ N + 1, equatorPartitionCLM n f = 0) :
    ∀ᶠ m in atTop,
      equatorDistributionPartialSum ω f m =
        equatorDistributionPartialSum ω f (N + 1) := by
  apply Filter.eventually_atTop.2
  refine ⟨N + 1, fun m hm => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have htail : ∀ d : ℕ,
      equatorDistributionPartialSum ω f ((N + 1) + d) =
        equatorDistributionPartialSum ω f (N + 1) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        conv_lhs => arg 3; equals ((N + 1) + d) + 1 => omega
        unfold equatorDistributionPartialSum at *
        simp [Finset.sum_range_succ, ih, hN ((N + 1) + d) (by omega)]
  exact htail d

theorem equatorDistributionPartialSum_eventually_const
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) :
    ∃ N : ℕ, ∀ᶠ m in atTop,
      equatorDistributionPartialSum ω f m =
        equatorDistributionPartialSum ω f (N + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_equatorPartition_tail_zero f
  exact ⟨N, equatorDistributionPartialSum_eventually_const_of_tail_zero ω f N hN⟩

theorem equatorDistributionPartialSum_tendsto
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) :
    Tendsto (equatorDistributionPartialSum ω f) atTop
      (𝓝 (equatorDistributionSeriesEval ω f)) := by
  obtain ⟨N, hconst⟩ := equatorDistributionPartialSum_eventually_const ω f
  have htendsto :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  conv => arg 3; rhs; unfold DOZZ.equatorDistributionSeriesEval
  exact htendsto.limUnder_eq ▸ htendsto

theorem equatorDistributionSeriesEval_eq_partialSum_of_tail_zero
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) (f : TestFn) (N : ℕ)
    (hN : ∀ n ≥ N + 1, equatorPartitionCLM n f = 0) :
    equatorDistributionSeriesEval ω f =
      equatorDistributionPartialSum ω f (N + 1) := by
  exact (tendsto_const_nhds.congr' ((equatorDistributionPartialSum_eventually_const_of_tail_zero ω f N hN).mono fun _ h => h.symm)).limUnder_eq

theorem equatorLocalFourierEval_eq_equatorLocalChartCLM
    (R : ℕ) (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) (f : TestFn) :
    equatorLocalFourierEval R f ω = equatorLocalChartCLM R ω hω f := by
  exact equatorLocalFourierEval_eq_distributionCLM_apply R f ω
    _
    _

theorem equatorDistributionPartialSum_add
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) (f g : TestFn) (N : ℕ) :
    equatorDistributionPartialSum ω (f + g) N =
      equatorDistributionPartialSum ω f N + equatorDistributionPartialSum ω g N := by
  unfold equatorDistributionPartialSum
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ rfl
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = equatorLocalChartCLM (n + 5) ω hω
        (equatorPartitionCLM n (f + g)) :=
      equatorLocalFourierEval_eq_equatorLocalChartCLM _ ω hω _
    _ = equatorLocalChartCLM (n + 5) ω hω
        (equatorPartitionCLM n f + equatorPartitionCLM n g) := by
      simp
    _ = equatorLocalChartCLM (n + 5) ω hω (equatorPartitionCLM n f) +
        equatorLocalChartCLM (n + 5) ω hω (equatorPartitionCLM n g) := by
      simp
    _ = _ := by
      rw [← equatorLocalFourierEval_eq_equatorLocalChartCLM,
        ← equatorLocalFourierEval_eq_equatorLocalChartCLM (n + 5) ω hω _]

theorem equatorDistributionPartialSum_smul
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (hω : equatorHaarCommonGood ω) (c : ℝ) (f : TestFn) (N : ℕ) :
    equatorDistributionPartialSum ω (c • f) N =
      c • equatorDistributionPartialSum ω f N := by
  unfold equatorDistributionPartialSum
  calc
    _ = ∑ n ∈ Finset.range N,
        c • equatorLocalFourierEval (n + 5) (equatorPartitionCLM n f) ω := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [equatorLocalFourierEval_eq_equatorLocalChartCLM (n + 5) ω hω _]
      simp
      simp [equatorLocalFourierEval_eq_equatorLocalChartCLM (n + 5) ω hω _]
    _ = _ := by rw [Finset.smul_sum]

theorem equatorDistributionEval_add
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (f g : TestFn) :
    equatorDistributionEval ω (f + g) =
      equatorDistributionEval ω f + equatorDistributionEval ω g := by
  classical
  by_cases hω : equatorHaarCommonGood ω
  · have hfg := equatorDistributionPartialSum_tendsto ω (f + g)
    have hlim := (equatorDistributionPartialSum_tendsto ω f).add (equatorDistributionPartialSum_tendsto ω g)
    have hcongr : (equatorDistributionPartialSum ω (f + g)) =ᶠ[atTop]
        fun N => equatorDistributionPartialSum ω f N +
          equatorDistributionPartialSum ω g N :=
      Filter.Eventually.of_forall (equatorDistributionPartialSum_add ω hω f g)
    simpa [equatorDistributionEval, hω] using tendsto_nhds_unique hfg (hlim.congr' hcongr.symm)
  · simp [equatorDistributionEval, hω]

theorem equatorDistributionEval_smul
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2)
    (c : ℝ) (f : TestFn) :
    equatorDistributionEval ω (c • f) =
      c • equatorDistributionEval ω f := by
  classical
  by_cases hω : equatorHaarCommonGood ω
  · have hf := equatorDistributionPartialSum_tendsto ω f
    have hcongr : (equatorDistributionPartialSum ω (c • f)) =ᶠ[atTop]
        (c • equatorDistributionPartialSum ω f ·) :=
      Filter.Eventually.of_forall (equatorDistributionPartialSum_smul ω hω c f)
    simpa [equatorDistributionEval, hω] using tendsto_nhds_unique (equatorDistributionPartialSum_tendsto ω (c • f)) ((hf.const_smul c).congr' hcongr.symm)
  · simp [equatorDistributionEval, hω]

theorem equatorPartitionCLM_zero_of_supportedIn
    (K : TopologicalSpace.Compacts ℂ) (hK : (K : Set ℂ) ⊆ Set.univ)
    (f : GFFLocalTest K) (n : ℕ)
    (hcut : ∀ z ∈ K, equatorPartitionFunction n z = 0) :
    equatorPartitionCLM n (TestFunction.ofSupportedIn hK f) = 0 := by
  ext z
  rw [equatorPartitionCLM_apply]
  by_cases hz : z ∈ K
  · simp [hcut z hz]
  · simp [f.zero_on_compl hz]

/-- The global random distribution on the common full-measure event. -/
def equatorDistributionCLM
    (ω : GaussianFields.ScaleSpaceWhiteNoiseSpace 2) : Distr := by
  classical
  refine TestFunction.mkCLM ℝ (equatorDistributionEval ω) ?_ ?_ ?_
  · exact equatorDistributionEval_add ω
  · exact equatorDistributionEval_smul ω
  · intro K hK
    by_cases hω : equatorHaarCommonGood ω
    · obtain ⟨N, hcut⟩ := exists_nat_equatorPartition_zero_on_compact K
      have hfinite (f : GFFLocalTest K) :
          equatorDistributionEval ω (TestFunction.ofSupportedIn hK f) =
            ∑ n ∈ Finset.range (N + 1),
              equatorDistributionTerm n ω hω (TestFunction.ofSupportedIn hK f) := by
        have htail (n : ℕ) (hn : N + 1 ≤ n) :
            equatorPartitionCLM n (TestFunction.ofSupportedIn hK f) = 0 :=
          equatorPartitionCLM_zero_of_supportedIn K hK f n (hcut n hn)
        have hseries := equatorDistributionSeriesEval_eq_partialSum_of_tail_zero
          ω (TestFunction.ofSupportedIn hK f) N htail
        simp only [equatorDistributionEval, ite_eq_left hω]
        rw [hseries]
        unfold equatorDistributionPartialSum
        apply Finset.sum_congr rfl
        intro n hn
        calc
          _ = equatorLocalChartCLM (n + 5) ω hω
              (equatorPartitionCLM n (TestFunction.ofSupportedIn hK f)) :=
            equatorLocalFourierEval_eq_equatorLocalChartCLM (n + 5) ω hω _
          _ = equatorDistributionTerm n ω hω (TestFunction.ofSupportedIn hK f) := rfl
      have hfun :
          (fun f : GFFLocalTest K =>
              equatorDistributionEval ω (TestFunction.ofSupportedIn hK f)) =
            fun f => ∑ n ∈ Finset.range (N + 1),
              equatorDistributionTerm n ω hω (TestFunction.ofSupportedIn hK f) := by
        funext f
        exact hfinite f
      change Continuous (fun f : GFFLocalTest K =>
        equatorDistributionEval ω (TestFunction.ofSupportedIn hK f))
      rw [hfun]
      exact continuous_finsetSum _ fun n hn =>
        ((equatorDistributionTerm n ω hω).comp
          (TestFunction.ofSupportedInCLM ℝ hK)).continuous
    · have hzero : (fun f : GFFLocalTest K =>
          equatorDistributionEval ω (TestFunction.ofSupportedIn hK f)) = fun _ => 0 := by
        funext f
        simp [equatorDistributionEval, hω]
      change Continuous (fun f : GFFLocalTest K =>
        equatorDistributionEval ω (TestFunction.ofSupportedIn hK f))
      rw [hzero]
      exact continuous_const

/-- The samplewise distribution-valued equator field. -/
def equatorGFFDistribution :
    GaussianFields.ScaleSpaceWhiteNoiseSpace 2 → Distr :=
  equatorDistributionCLM

theorem measurable_equatorGFFDistribution_apply (f : TestFn) :
    Measurable (equatorGFFDistribution · f) := measurable_equatorDistributionEval f

end DOZZ

namespace DOZZ

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology lp

/-!
# DOZZ.GFF.EquatorDistributionBridge

The locally defined Fourier charts assemble to a measurable random distribution whose test
evaluations agree almost everywhere with the accepted G4 field.
-/

theorem equatorPartitionCLM_support_subset (n : ℕ) (f : TestFn) :
    Function.support (equatorPartitionCLM n f) ⊆ closedBall 0 (n + 3) := by
  apply Function.support_subset_iff'.2
  intro z hz
  simp [equatorPartitionFunction_eq_zero_of_not_mem n hz]

theorem equatorPartitionCLM_support_subset_localBall (n : ℕ) (f : TestFn) :
    Function.support (equatorPartitionCLM n f) ⊆
      ball 0 (gffLocalModeRadius (n + 5) - 1) := by
  intro z hz
  have hstrict : n + 3 < gffLocalModeRadius (n + 5) - 1 := by
    conv_rhs => equals n + 5 => simp [gffLocalModeRadius]
    linarith
  simpa using lt_of_le_of_lt (equatorPartitionCLM_support_subset n f hz) hstrict

theorem exists_nat_equatorPartition_reconstruction_radius (f : TestFn) :
    ∃ N : ℕ, ∀ z ∈ tsupport f, z ∈ closedBall 0 (N + 2) := by
  obtain ⟨R, hR, hball⟩ :=
    f.hasCompactSupport.isBounded.subset_ball_lt 0 0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R + 1 < N := exists_nat_gt _
  refine ⟨N, fun z hz => ?_⟩
  have hnorm : ‖z‖ < R := by
    simpa using hball hz
  have hbound : ‖z‖ ≤ N + 2 := by linarith
  simpa using hbound

theorem sum_equatorPartitionCLM_range_eq_self_of_cutoff_eq_one
    (N : ℕ) (f : TestFn)
    (hcut : ∀ z ∈ tsupport f, equatorGlobalCutoff N z = 1) :
    (∑ n ∈ Finset.range (N + 1), equatorPartitionCLM n f) = f := by
  ext z
  simp [← Finset.mul_sum, sum_equatorPartitionFunction_range]
  by_cases hz : z ∈ tsupport f
  · simp [hcut z hz]
  · have hfz : f z = 0 := by
      by_contra hne
      exact (fun hs => hz (subset_tsupport f hs)) (Function.mem_support.mpr hne)
    simp [hfz]

/-- Every global test evaluation of the measurable distribution is almost everywhere the G4
isonormal evaluation on the same test. -/
theorem ae_equatorDistributionEval_eq_equatorFieldL2 (f : TestFn) :
    (equatorDistributionEval · f) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (equatorFieldL2 f) := by
  classical
  obtain ⟨Ntail, htail⟩ := exists_nat_equatorPartition_tail_zero f
  obtain ⟨Ncut, hcutSupport⟩ := exists_nat_equatorPartition_reconstruction_radius f
  let N := max Ntail Ncut
  have hlocal (n : ℕ) := ae_equatorLocalFourierEval_eq_equatorFieldL2 _
      _ (equatorPartitionCLM_support_subset_localBall n f)
  let s := Finset.range (N + 1)
  have hsumLp' : equatorFieldL2 f =
      s.sum fun n => equatorFieldL2 (equatorPartitionCLM n f) := by
    trans equatorFieldL2 (s.sum (equatorPartitionCLM · f))
    · refine (congrArg equatorFieldL2 (sum_equatorPartitionCLM_range_eq_self_of_cutoff_eq_one N f ?_)).symm
      intro z hz
      apply equatorGlobalCutoff_eq_one N
      exact closedBall_subset_closedBall (by
        have hNle : (Ncut : ℝ) ≤ N := by
          exact_mod_cast Nat.le_max_right Ntail Ncut
        linarith) (hcutSupport z hz)
    simp
  filter_upwards [ae_equatorHaarCommonGood, (ae_all_iff.mpr hlocal), (hsumLp' ▸ Lp.coeFn_fun_finsetSum s _)] with ω hgood hlocalω hsumω
  rw [equatorDistributionEval, ite_eq_left hgood,
    equatorDistributionSeriesEval_eq_partialSum_of_tail_zero ω f N (by
      intro n hn
      apply htail n
      omega)]
  unfold equatorDistributionPartialSum
  refine Eq.trans ?_ hsumω.symm
  apply Finset.sum_congr rfl
  intro n hn
  exact hlocalω n

theorem ae_equatorGFFDistribution_apply_eq_equatorFieldL2 (f : TestFn) :
    (equatorGFFDistribution · f) =ᵐ[
      GaussianFields.scaleSpaceWhiteNoiseMeasure 2]
      (equatorFieldL2 f) :=
  ae_equatorDistributionEval_eq_equatorFieldL2 f

end DOZZ

namespace DOZZ.Proofs

open MeasureTheory ProbabilityTheory
open scoped Distributions

/-!
# DOZZ.GFF.Assembly

The samplewise distribution constructed from the concrete torus-box Fourier charts satisfies
the equator-GFF specification `DOZZ.IsEquatorGFF`.
-/

/-- The white-noise probability space carries a measurable, distribution-valued equator GFF. Each
test evaluation has the centered Gaussian law with variance prescribed by the covariance
`DOZZ.gffCov`. -/
theorem isEquatorGFF_equatorGFFDistribution :
    DOZZ.IsEquatorGFF (GaussianFields.scaleSpaceWhiteNoiseMeasure 2)
      DOZZ.equatorGFFDistribution := by
  refine ⟨inferInstance, fun f => ?_⟩
  refine ⟨DOZZ.measurable_equatorGFFDistribution_apply f, ?_⟩
  refine ⟨Real.toNNReal (DOZZ.gffCov f f), ?_, ?_⟩
  · exact Real.coe_toNNReal _ (DOZZ.gffCov_self_nonneg f)
  · exact Measure.map_congr (DOZZ.ae_equatorGFFDistribution_apply_eq_equatorFieldL2 f) ▸ DOZZ.map_equatorFieldL2_eq_gaussianReal f

end DOZZ.Proofs
