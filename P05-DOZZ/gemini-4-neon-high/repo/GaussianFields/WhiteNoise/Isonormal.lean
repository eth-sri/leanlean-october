/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import GaussianFields.Ambient.Euclidean
public import GaussianFields.WhiteNoise.GaussianSequence
public import GaussianFields.WhiteNoise.HaarBasis

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory lp Topology

namespace GaussianFields

instance instFact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

theorem inner_toLp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  simp [hfω, hgω, mul_comm]

section GaussianL2

variable {ι : Type*}

@[expose]
noncomputable def gaussianCoordinateLp (i : ι) :
    Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (memLp_gaussianCoordinate i).toLp (gaussianCoordinate i)

private theorem orthonormal_gaussianCoordinateLp [DecidableEq ι] :
    Orthonormal ℝ (fun i : ι => gaussianCoordinateLp i) :=
  orthonormal_iff_ite.2 fun i j => by
    rw [gaussianCoordinateLp, gaussianCoordinateLp, inner_toLp_real]
    have hcov := covariance_gaussianCoordinate (ι := ι) i j
    rw [covariance_eq_sub (memLp_gaussianCoordinate i) (memLp_gaussianCoordinate j)] at hcov
    simpa [integral_gaussianCoordinate] using hcov

@[expose]
noncomputable def gaussianL2Isometry [DecidableEq ι] :
    ℓ²(ι, ℝ) →ₗᵢ[ℝ] Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (orthonormal_iff_ite.2 fun i j => by
    rw [gaussianCoordinateLp, gaussianCoordinateLp, inner_toLp_real]
    have hcov := covariance_gaussianCoordinate (ι := ι) i j
    rw [covariance_eq_sub (memLp_gaussianCoordinate i) (memLp_gaussianCoordinate j)] at hcov
    simpa [integral_gaussianCoordinate] using hcov :
      Orthonormal ℝ (fun i : ι => gaussianCoordinateLp i)).orthogonalFamily.linearIsometry

@[expose]
noncomputable def gaussianIndexTruncation (ι : Type*) [Encodable ι] [DecidableEq ι]
    (n : ℕ) : Finset ι :=
  (Finset.range n).preimage (Encodable.encode : ι → ℕ) fun _ _ _ _ hij => Encodable.encode_injective hij

theorem tendsto_gaussianIndexTruncation (ι : Type*) [Encodable ι] [DecidableEq ι] :
    Tendsto (gaussianIndexTruncation ι) atTop (atTop : Filter (Finset ι)) :=
  (Filter.tendsto_finset_preimage_atTop_atTop
    (f := (Encodable.encode : ι → ℕ)) Encodable.encode_injective).comp Filter.tendsto_finset_range

@[expose]
noncomputable def gaussianPartialSumLp [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) : Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  ∑ i ∈ s, c i • gaussianCoordinateLp i

theorem gaussianPartialSumLp_coeFn [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) :
    ⇑(gaussianPartialSumLp s c) =ᵐ[gaussianSequenceMeasure ι]
      gaussianLinearCombination s (fun i => c i) := by
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (gaussianSequenceMeasure ι)] with ω hω
      simp [gaussianPartialSumLp, gaussianLinearCombination] at hω ⊢
  | insert i s hi ih =>
      rw [show gaussianPartialSumLp (insert i s) c = c i • gaussianCoordinateLp i + gaussianPartialSumLp s c by
        simp [gaussianPartialSumLp, Finset.sum_insert, hi]]
      filter_upwards [Lp.coeFn_add (c i • gaussianCoordinateLp i) (gaussianPartialSumLp s c),
        Lp.coeFn_smul (c i) (gaussianCoordinateLp i), (memLp_gaussianCoordinate i).coeFn_toLp, ih]
        with ω hadd hsmul hcoord hih
      rw [hadd]
      change ((c i • gaussianCoordinateLp i : Lp ℝ 2 (gaussianSequenceMeasure ι)) ω +
          (gaussianPartialSumLp s c) ω) = gaussianLinearCombination (insert i s) (fun i => c i) ω
      rw [hsmul, hih]; simp only [Pi.smul_apply, smul_eq_mul]; unfold gaussianCoordinateLp; rw [hcoord]
      simp [gaussianLinearCombination, Finset.sum_insert, hi]

theorem tendsto_gaussianPartialSumLp [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Tendsto (fun s : Finset ι => gaussianPartialSumLp s c) atTop
      (𝓝 (gaussianL2Isometry (ι := ι) c)) := by
  have h : HasSum (fun i : ι => c i • gaussianCoordinateLp i) (gaussianL2Isometry (ι := ι) c) := by
    rw [gaussianL2Isometry]
    simpa [LinearIsometry.toSpanSingleton_apply] using
      (orthonormal_gaussianCoordinateLp (ι := ι)).orthogonalFamily.hasSum_linearIsometry c
  simpa [HasSum, gaussianPartialSumLp] using h

end GaussianL2

section ScalarWhiteNoise

noncomputable abbrev ScalarWhiteNoiseHilbert (d : Nat) :=
  Lp ℝ 2 (volume : Measure (Vec d))

@[expose]
noncomputable def scalarWhiteNoiseHilbertBasis (d : Nat) :
    HilbertBasis (HaarBasisIndex d) ℝ (ScalarWhiteNoiseHilbert d) :=
  haarHilbertBasis d

abbrev ScalarWhiteNoiseSpace (d : Nat) :=
  GaussianSequenceSpace (HaarBasisIndex d)

@[expose]
noncomputable def scalarWhiteNoiseMeasure (d : Nat) : Measure (ScalarWhiteNoiseSpace d) :=
  gaussianSequenceMeasure (HaarBasisIndex d)

instance instIsProbabilityMeasure_scalarWhiteNoiseMeasure (d : Nat) :
    IsProbabilityMeasure (scalarWhiteNoiseMeasure d) := by
  rw [scalarWhiteNoiseMeasure]; infer_instance

@[expose]
noncomputable def scalarWhiteNoiseL2 (d : Nat) :
    ScalarWhiteNoiseHilbert d →ₗᵢ[ℝ] Lp ℝ 2 (scalarWhiteNoiseMeasure d) :=
  (gaussianL2Isometry (ι := HaarBasisIndex d)).comp
    (scalarWhiteNoiseHilbertBasis d).repr.toLinearIsometry

theorem map_scalarWhiteNoiseL2_eq_gaussianReal {d : Nat}
    (f : ScalarWhiteNoiseHilbert d) :
    Measure.map (scalarWhiteNoiseL2 d f) (scalarWhiteNoiseMeasure d) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖f‖ ^ (2 : Nat))) := by
  let c : ℓ²(HaarBasisIndex d, ℝ) := (scalarWhiteNoiseHilbertBasis d).repr.toLinearIsometry f
  have hnorm : ‖c‖ = ‖f‖ := ((scalarWhiteNoiseHilbertBasis d).repr.toLinearIsometry).norm_map f
  rw [← hnorm]
  change Measure.map (gaussianL2Isometry (ι := HaarBasisIndex d) c) (gaussianSequenceMeasure _) = _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  let Xn := fun n => gaussianPartialSumLp (gaussianIndexTruncation (HaarBasisIndex d) n) c
  have hDist := (tendstoInMeasure_of_tendsto_Lp (p := (2 : ℝ≥0∞))
    ((tendsto_gaussianPartialSumLp c).comp (tendsto_gaussianIndexTruncation _))).tendstoInDistribution
    fun n => (Lp.aestronglyMeasurable (Xn n)).aemeasurable
  have hCharLimit : Tendsto (fun n => charFun (Measure.map (Xn n) (gaussianSequenceMeasure _)) t)
      atTop (𝓝 (charFun (Measure.map (gaussianL2Isometry (ι := HaarBasisIndex d) c)
        (gaussianSequenceMeasure _)) t)) := by
    simpa [charFun_eq_integral_innerProbChar] using
      ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := ℝ) ℂ).mp hDist.tendsto)
        (BoundedContinuousFunction.innerProbChar (t : ℝ))
  have hVar : Tendsto (fun n => (gaussianLinearCombinationVariance (gaussianIndexTruncation _ n) fun i => c i : ℝ))
      atTop (𝓝 (‖c‖ ^ (2 : Nat))) := by
    have hcoeff : Tendsto (fun n => ‖∑ i ∈ gaussianIndexTruncation _ n,
        lp.single (E := fun _ : HaarBasisIndex d => ℝ) 2 i (c i)‖ ^ (2 : Nat)) atTop (𝓝 (‖c‖ ^ (2 : Nat))) :=
      ((continuous_norm.tendsto _).comp
        ((lp.hasSum_single (E := fun _ : HaarBasisIndex d => ℝ) (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top c).comp
          (tendsto_gaussianIndexTruncation _))).pow 2
    refine hcoeff.congr fun n => ?_
    have h := lp.norm_sum_single (E := fun _ : HaarBasisIndex d => ℝ) (p := (2 : ℝ≥0∞))
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fun i => c i) (gaussianIndexTruncation _ n)
    norm_num at h
    rw [coe_gaussianLinearCombinationVariance]
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hArg := (tendsto_const_nhds (x := (t : ℂ) * (0 : ℂ) * Complex.I)).sub
    ((((Complex.continuous_ofReal.tendsto _).comp hVar).mul (tendsto_const_nhds (x := (t : ℂ) ^ (2 : Nat)))).div
      tendsto_const_nhds (by norm_num : (2 : ℂ) ≠ 0))
  have hFin : Tendsto (fun n => charFun (Measure.map (Xn n) (gaussianSequenceMeasure _)) t)
      atTop (𝓝 (charFun (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat)))) t)) := by
    have hExp' : Tendsto (fun n => charFun (ProbabilityTheory.gaussianReal 0
        (gaussianLinearCombinationVariance (gaussianIndexTruncation (HaarBasisIndex d) n) c)) t)
        atTop (𝓝 (charFun (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat)))) t)) := by
      simpa [Function.comp_def, ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg ‖c‖)] using
        (Complex.continuous_exp.tendsto _).comp hArg
    refine hExp'.congr fun n => ?_
    rw [Measure.map_congr (gaussianPartialSumLp_coeFn _ c), map_gaussianLinearCombination_eq_gaussianReal]
  exact tendsto_nhds_unique hCharLimit hFin

theorem covariance_scalarWhiteNoiseL2 {d : Nat}
    (f g : ScalarWhiteNoiseHilbert d) :
    cov[scalarWhiteNoiseL2 d f, scalarWhiteNoiseL2 d g; scalarWhiteNoiseMeasure d] =
      ⟪f, g⟫_ℝ := by
  have hint : ∀ h : ScalarWhiteNoiseHilbert d, ∫ ω, scalarWhiteNoiseL2 d h ω ∂scalarWhiteNoiseMeasure d = 0 := fun h => by
    have hLaw : HasLaw (scalarWhiteNoiseL2 d h)
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖h‖ ^ (2 : Nat)))) (scalarWhiteNoiseMeasure d) :=
      ⟨(Lp.aestronglyMeasurable _).aemeasurable, map_scalarWhiteNoiseL2_eq_gaussianReal h⟩
    rw [hLaw.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  rw [ProbabilityTheory.covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hint f, hint g, mul_zero, sub_zero]
  rw [← (scalarWhiteNoiseL2 d).inner_map_map f g, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [mul_comm])

end ScalarWhiteNoise

end GaussianFields

end
