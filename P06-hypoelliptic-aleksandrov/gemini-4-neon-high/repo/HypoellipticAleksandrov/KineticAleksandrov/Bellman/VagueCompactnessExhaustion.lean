module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Tactic
import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Filter MeasureTheory Set Topology

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Integration on a compact carrier is a continuous linear functional. -/
def bellmanCompactIntegral (mu : Measure X) [IsFiniteMeasure mu] : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({
      toFun := fun f => ∫ x, f x ∂mu
      map_add' := fun f g => integral_add
        ((BoundedContinuousFunction.mkOfCompact f).integrable mu)
        ((BoundedContinuousFunction.mkOfCompact g).integrable mu)
      map_smul' := fun c f => integral_smul c f } : C(X, ℝ) →ₗ[ℝ] ℝ)
    (mu.real univ) (fun f => by
      have hb := (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm mu
      rw [BoundedContinuousFunction.norm_mkOfCompact] at hb
      convert! hb using 1)

/-- Local mass bounds give the corresponding dual norm bounds. -/
theorem bellmanCompactIntegral_norm_le (mu : Measure X) [IsFiniteMeasure mu]
    (C : ℝ) (hC : 0 ≤ C) (hm : mu.real univ ≤ C) :
    ‖bellmanCompactIntegral mu‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  change ‖∫ x, f x ∂mu‖ ≤ C * ‖f‖
  have hb := (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm mu
  simp at hb
  convert! hb.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) using 1

/-- One common subsequence for every compact-exhaustion coordinate and every measure lane. -/
theorem bellman_compact_functionals_subsequence {iota : Type*} [Countable iota]
    (Y : iota → Type*) [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, MeasurableSpace (Y i)]
    [∀ i, BorelSpace (Y i)] (mu : ℕ → ∀ i, Measure (Y i))
    [∀ n i, IsFiniteMeasure (mu n i)]
    (C : iota → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hm : ∀ n i, (mu n i).real univ ≤ C i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ i, ∃ ell : C(Y i, ℝ) →L[ℝ] ℝ,
        ∀ f : C(Y i, ℝ), Tendsto (fun n => ∫ x, f x ∂mu (k n) i) atTop (𝓝 (ell f)) := by
  let B (i : iota) : Set (WeakDual ℝ C(Y i, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (C i)
  have hb (i : iota) : IsCompact (B i) := WeakDual.isCompact_closedBall 0 (C i)
  let (i : iota) : CompactSpace (B i) := isCompact_iff_compactSpace.mp (hb i)
  let (i : iota) : TopologicalSpace.MetrizableSpace (B i) :=
    WeakDual.metrizable_of_isCompact ℝ C(Y i, ℝ) (B i) (hb i)
  let u (n : ℕ) : ∀ i, B i := fun i =>
    ⟨StrongDual.toWeakDual (bellmanCompactIntegral (mu n i)), by
      change dist (bellmanCompactIntegral (mu n i)) 0 ≤ C i
      have he : dist (bellmanCompactIntegral (mu n i)) 0 =
          ‖bellmanCompactIntegral (mu n i)‖ := by
        convert! dist_zero_right (bellmanCompactIntegral (mu n i)) using 1
      rw [he]
      exact bellmanCompactIntegral_norm_le _ _ (hC i) (hm n i)⟩
  obtain ⟨ell, k, hk, ht⟩ := CompactSpace.tendsto_subseq u
  refine ⟨k, hk, ?_⟩
  intro i
  refine ⟨WeakDual.toStrongDual (ell i).val, ?_⟩
  intro f
  have hi := (continuous_apply i).tendsto ell |>.comp ht
  have hv := continuous_subtype_val.tendsto (ell i) |>.comp hi
  convert! (WeakDual.eval_continuous f).tendsto (ell i).val |>.comp hv using 1
end

section
open scoped CompactlySupported
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Actual limits of compact tests reconstruct a positive Radon measure. -/
theorem bellman_riesz_of_test_limits (mu : ℕ → Measure X)
    [∀ n, IsFiniteMeasureOnCompacts (mu n)]
    (ht : ∀ f : C_c(X, ℝ), ∃ a : ℝ,
      Tendsto (fun n => ∫ x, f x ∂mu n) atTop (𝓝 a)) :
    ∃ nu : Measure X, IsFiniteMeasureOnCompacts nu ∧ Measure.InnerRegular nu ∧
      ∀ f : C_c(X, ℝ),
        Tendsto (fun n => ∫ x, f x ∂mu n) atTop (𝓝 (∫ x, f x ∂nu)) := by
  choose L hL using ht
  have hi (n : ℕ) (f : C_c(X, ℝ)) : Integrable f (mu n) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let ell : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        apply tendsto_nhds_unique (hL (f + g))
        convert! (hL f).add (hL g) using 1
        ext n
        exact integral_add (hi n f) (hi n g)
      map_smul' := fun c f => by
        apply tendsto_nhds_unique (hL (c • f))
        convert! (hL f).const_smul c using 1
        ext n
        exact integral_smul c f
      monotone' := fun f g hfg =>
        le_of_tendsto_of_tendsto' (hL f) (hL g) (fun n => integral_mono (hi n f) (hi n g) hfg) }
  let nu := RealRMK.rieszMeasure ell
  refine ⟨nu, inferInstance, ?_, ?_⟩
  · infer_instance
  · intro f
    rw [RealRMK.integral_rieszMeasure ell f]
    exact hL f
end

section
open scoped ENNReal NNReal CompactlySupported
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Restriction to a compact subtype has exactly the original compact mass. -/
theorem bellman_compact_comap_mass (K : Set X) (hK : IsCompact K) (mu : Measure X) :
    (Measure.comap (Subtype.val : K → X) mu) univ = mu K := by
  rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply]
  simp

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- A test supported in a compact set has the same integral on its compact carrier. -/
theorem bellman_compact_test_integral (K : Set X) (hK : IsCompact K)
    (mu : Measure X) (f : C_c(X, ℝ)) (hf : tsupport f ⊆ K) :
    (∫ x : K, f x.val ∂Measure.comap Subtype.val mu) = ∫ x, f x ∂mu := by
  rw [integral_subtype_comap hK.measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))

/-- Countably many locally bounded Radon sequences have one simultaneous vague subsequence. -/
theorem bellman_radon_family_subsequence {iota : Type*} [Countable iota]
    (mu : iota → ℕ → Measure X) [∀ i n, IsFiniteMeasureOnCompacts (mu i n)]
    (hb : ∀ i, ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0, ∀ n, mu i n K ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, ∃ nu : Measure X,
      IsFiniteMeasureOnCompacts nu ∧ Measure.InnerRegular nu ∧
      ∀ f : C_c(X, ℝ), Tendsto (fun n => ∫ x, f x ∂mu i (k n)) atTop
        (𝓝 (∫ x, f x ∂nu)) := by
  let K := CompactExhaustion.choice X
  let Y (w : iota × ℕ) := {x : X // x ∈ K w.2}
  let (w : iota × ℕ) : CompactSpace (Y w) :=
    isCompact_iff_compactSpace.mp (K.isCompact w.2)
  let m (n : ℕ) (w : iota × ℕ) : Measure (Y w) := Measure.comap Subtype.val (mu w.1 n)
  have hm (n : ℕ) (w : iota × ℕ) : m n w univ = mu w.1 n (K w.2) :=
    bellman_compact_comap_mass _ (K.isCompact _) _
  let (n : ℕ) (w : iota × ℕ) : IsFiniteMeasure (m n w) :=
    ⟨by rw [hm]; exact (K.isCompact w.2).measure_lt_top⟩
  have hbound (w : iota × ℕ) := hb w.1 (K w.2) (K.isCompact w.2)
  choose C hC using hbound
  have hmreal (n : ℕ) (w : iota × ℕ) : (m n w).real univ ≤ (C w : ℝ) := by
    rw [measureReal_def, hm]
    have h := ENNReal.toReal_mono (by simp : (C w : ℝ≥0∞) ≠ ∞) (hC w n)
    simpa using h
  obtain ⟨k, hk, ht⟩ := bellman_compact_functionals_subsequence Y m
    (fun w => (C w : ℝ)) (fun w => (C w).property) hmreal
  refine ⟨k, hk, ?_⟩
  intro i
  apply bellman_riesz_of_test_limits (fun n => mu i (k n))
  intro f
  obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  obtain ⟨ell, hell⟩ := ht (i, j)
  let fc : C(Y (i, j), ℝ) := ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
  refine ⟨ell fc, ?_⟩
  have he (n : ℕ) : (∫ x, fc x ∂m (k n) (i, j)) = ∫ x, f x ∂mu i (k n) :=
    bellman_compact_test_integral _ (K.isCompact j) _ f hj
  simpa only [he] using hell fc
end

end HypoellipticAleksandrov.KineticAleksandrov
