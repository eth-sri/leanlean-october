module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.ExponentWellDefined
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLiftJets
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Maps.Proper.Basic

/-! # Countable simultaneous extraction of locally bounded integral functionals

This is compact exhaustion and diagonal extraction in weak dual balls, rather than
compactness of globally finite measures. The resulting functionals are reconstructed
as Radon measures in the subsequent Riesz step.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter Topology
namespace HypoellipticAleksandrov.KineticAleksandrov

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
        ∀ f, Tendsto (fun n => ∫ x, f x ∂mu (k n) i) atTop (𝓝 (ell f)) := by
  let B i : Set (WeakDual ℝ C(Y i, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (C i)
  have hb i : IsCompact (B i) := WeakDual.isCompact_closedBall 0 (C i)
  let (i : iota) : CompactSpace (B i) := isCompact_iff_compactSpace.mp (hb i)
  let (i : iota) : TopologicalSpace.MetrizableSpace (B i) :=
    WeakDual.metrizable_of_isCompact ℝ C(Y i, ℝ) (B i) (hb i)
  let u n : ∀ i, B i := fun i =>
    ⟨StrongDual.toWeakDual (bellmanCompactIntegral (mu n i)), by
      change dist (bellmanCompactIntegral (mu n i)) 0 ≤ C i
      have he : dist (bellmanCompactIntegral (mu n i)) 0 =
          ‖bellmanCompactIntegral (mu n i)‖ := by
        convert! dist_zero_right (bellmanCompactIntegral (mu n i)) using 1
      rw [he]
      apply ContinuousLinearMap.opNorm_le_bound _ (hC i)
      intro f
      have hb := (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm (mu n i)
      simp only [BoundedContinuousFunction.norm_mkOfCompact] at hb
      convert! hb.trans (mul_le_mul_of_nonneg_right (hm n i) (norm_nonneg _)) using 1⟩
  obtain ⟨ell, k, hk, ht⟩ := CompactSpace.tendsto_subseq u
  refine ⟨k, hk, ?_⟩
  intro i
  refine ⟨WeakDual.toStrongDual (ell i).val, ?_⟩
  intro f
  have hv := continuous_subtype_val.tendsto (ell i) |>.comp ((continuous_apply i).tendsto ell |>.comp ht)
  convert! (WeakDual.eval_continuous f).tendsto (ell i).val |>.comp hv using 1

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Riesz reconstruction from limits of all compactly supported tests -/

open Set MeasureTheory Filter Topology
open scoped CompactlySupported

/-! # Compact exhaustion and simultaneous Radon reconstruction -/

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported
namespace HypoellipticAleksandrov.KineticAleksandrov

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Restriction to a compact subtype has exactly the original compact mass. -/
theorem bellman_compact_comap_mass (K : Set X) (hK : IsCompact K) (mu : Measure X) :
    (Measure.comap (Subtype.val : K → X) mu) univ = mu K := by
  rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply]
  simp only [image_univ, Subtype.range_coe]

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
    (hb : ∀ i, ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ n, mu i n K ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, ∃ nu,
      IsFiniteMeasureOnCompacts nu ∧ Measure.InnerRegular nu ∧
      ∀ f : C_c(X, ℝ), Tendsto (fun n => ∫ x, f x ∂mu i (k n)) atTop
        (𝓝 (∫ x, f x ∂nu)) := by
  let K := CompactExhaustion.choice X
  let Y (w : iota × ℕ) := {x : X // x ∈ K w.2}
  let (w : iota × ℕ) : CompactSpace (Y w) :=
    isCompact_iff_compactSpace.mp (K.isCompact w.2)
  let m n w : Measure (Y w) := Measure.comap Subtype.val (mu w.1 n)
  have hm n w : m n w univ = mu w.1 n (K w.2) :=
    bellman_compact_comap_mass _ (K.isCompact _) _
  let (n : ℕ) (w : iota × ℕ) : IsFiniteMeasure (m n w) :=
    ⟨by rw [hm]; exact (K.isCompact w.2).measure_lt_top⟩
  have hbound (w : iota × ℕ) := hb w.1 (K w.2) (K.isCompact w.2)
  choose C hC using hbound
  obtain ⟨k, hk, ht⟩ := bellman_compact_functionals_subsequence Y m
    (fun w => (C w)) (fun w => (C w).property) (fun n w => by
      rw [measureReal_def, hm]
      have h := ENNReal.toReal_mono (by simp : (C w) ≠ ∞) (hC w n)
      exact h)
  refine ⟨k, hk, ?_⟩
  intro i
  suffices ht : ∀ f : C_c(X, ℝ), ∃ a, Tendsto (fun n => ∫ x, f x ∂(fun n => mu i (k n)) n) atTop (𝓝 a) by
    choose L hL using ht
    have hi n (f : C_c(X, ℝ)) : Integrable f ((fun n => mu i (k n)) n) :=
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
    refine ⟨RealRMK.rieszMeasure ell, inferInstance, ?_, ?_⟩
    · infer_instance
    · intro f
      rw [RealRMK.integral_rieszMeasure]
      exact hL f
  intro f
  obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  obtain ⟨ell, hell⟩ := ht (i, j)
  let fc : C(Y (i, j), ℝ) := ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
  refine ⟨ell fc, ?_⟩
  have he n : (∫ x, fc x ∂m (k n) (i, j)) = ∫ x, f x ∂mu i (k n) :=
    bellman_compact_test_integral _ (K.isCompact j) _ f hj
  simpa [he] using hell fc

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal NNReal

/-! # Simultaneous vague subsequences for globally infinite homogeneous Radon pairs -/

/-- Vague convergence tests every continuous function of compact support on the actual carrier. -/
def IsBellmanVagueLimit (mu : ℕ → Measure BellmanPuncturedPlane)
    (nu : Measure BellmanPuncturedPlane) : Prop :=
  ∀ f : BellmanPuncturedPlane → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ q, f q ∂mu n) atTop (𝓝 (∫ q, f q ∂nu))

/-- Bounded-degree homogeneous pairs have annular normalization and a simultaneous Radon limit. -/
theorem homogeneous_pairs_subsequence R (hR : 1 ≤ R)
    (beta : ℕ → ℝ) (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (hp : ∀ n, IsBellmanAdjointPair 1 R (beta n) (mu n) (eta n))
    (hb : ∃ a b, ∀ n, a ≤ beta n ∧ beta n ≤ b) :
    ∃ chi, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
      (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
      (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
      (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) ∧
      ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
        (∀ n, ∫ q, chi q.val ∂(ENNReal.ofReal (c n) • mu n) = 1) ∧
        ∃ k, StrictMono k ∧ ∃ muinf etainf,
          IsBellmanRadon muinf ∧ IsBellmanRadon etainf ∧
          IsBellmanVagueLimit (fun n => ENNReal.ofReal (c (k n)) • mu (k n)) muinf ∧
          IsBellmanVagueLimit (fun n => ENNReal.ofReal (c (k n)) • eta (k n)) etainf := by
  obtain ⟨chi, hchi, hc, hs, hr, hone, hrad⟩ :
    ∃ chi, ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
    tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
    (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
    (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
    (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) := by
    obtain ⟨psi, hp, _hpc, hps, hpr, hp1⟩ := SectionTwo.exists_smooth_cutoff
      (C := Icc (1 : ℝ) 64) (V := Ioo (1 / 64 : ℝ) 4096) isCompact_Icc isOpen_Ioo
      (by intro x hx; constructor <;> linarith only [hx.1, hx.2])
    let chi := psi ∘ bellmanGaugePower
    have hs : tsupport chi ⊆ bellmanGaugePower ⁻¹' tsupport psi :=
      fun _ hq => tsupport_comp_subset_preimage psi bellmanGaugePower_continuous hq
    refine ⟨chi, hp.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 6)),
      (bellmanGaugePower_sublevel_isCompact 4096 (by norm_num)).of_isClosed_subset
        (isClosed_tsupport chi) (fun q hq => (hps (hs hq)).2.le), ?_,
      fun q => hpr _, ?_, ?_⟩
    · intro q hq
      have hn := hps (hs hq)
      have he := bellmanGauge_pow_six q
      constructor
      · by_contra h
        have hx := pow_le_pow_left₀ (bellmanGauge_nonneg q) (le_of_not_gt h) 6
        rw [he] at hx
        norm_num at hx
        linarith only [hn.1, hx]
      · exact lt_of_pow_lt_pow_left₀ 6 (by norm_num : (0 : ℝ) ≤ 4) (by
          rw [he]
          norm_num
          exact hn.2)
    · intro q hq1 hq2
      apply hp1
      have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hq1 6
      have hu := pow_le_pow_left₀ (bellmanGauge_nonneg q) hq2 6
      rw [bellmanGauge_pow_six] at hl hu
      norm_num at hl hu
      exact ⟨hl, hu⟩
    · exact ⟨fun r => psi (r ^ 6), fun q => by
        change psi (bellmanGaugePower q) = psi (bellmanGauge q ^ 6)
        rw [bellmanGauge_pow_six]⟩
  have hpos (n : ℕ) : 0 < ∫ q, chi q.val ∂mu n := by
    let := (hp n).1.1
    apply (integral_pos_iff_support_of_nonneg
      (fun q : BellmanPuncturedPlane => (fun q => (hr q).1) q.val)
        ((hchi.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
          (bellman_annular_test_compact chi hc hs))).mpr
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr (by
        intro hzero
        refine (hp n).left_ne_zero (Measure.measure_univ_eq_zero.mp ?_)
        rw [← bellmanDyadicAnnulus_iUnion]
        refine measure_iUnion_null ?_
        intro j
        rw [bellmanDyadicAnnulus,
          (hp n).2.2.2.2.2.2.1 _ _ _ bellmanUnitAnnulus_isCompact.measurableSet, hzero, mul_zero])) (measure_mono ?_)
    intro q hq
    exact Function.mem_support.mpr (by rw [hone _ hq.1 hq.2]; norm_num)
  have hn n : ∃ c, 0 < c ∧ ∫ q, chi q.val ∂(ENNReal.ofReal c • mu n) = 1 := by
    refine ⟨(∫ q, chi q.val ∂mu n)⁻¹, inv_pos.mpr (hpos n), ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos n).le), smul_eq_mul,
      inv_mul_cancel₀ (hpos n).ne']
  choose c hcp hcn using hn
  let nu n := ENNReal.ofReal (c n) • mu n
  have hradnu n : IsBellmanRadon (nu n) :=
    (hp n).1.smul _ ENNReal.ofReal_ne_top
  let (n : ℕ) : IsFiniteMeasureOnCompacts (nu n) := (hradnu n).1
  have hdeg n : HasBellmanDensityDegree (beta n) (nu n) :=
    (hp n).2.2.2.2.2.2.1.smul _
  have hunit (n : ℕ) : nu n bellmanUnitAnnulus ≤ 1 := by
    have hi : Integrable (chi ·.val) (nu n) :=
      (hchi.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (bellman_annular_test_compact chi hc hs)
    have h := hi.measure_le_integral (Filter.Eventually.of_forall
      (fun q => (hr q.val).1))
      (s := bellmanUnitAnnulus) (fun q hq => by rw [hone _ hq.1 hq.2])
    rw [hcn n, ENNReal.ofReal_one] at h
    exact h
  have hbound : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ n, (ENNReal.ofReal (c n) • mu n) K ≤ C ∧ (ENNReal.ofReal (c n) • eta n) K ≤ C := by
    intro K hK
    obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ n, nu n K ≤ C := by
      obtain ⟨a, b, hb⟩ := hb
      have hf j := bellman_degree_factor_bounded (2 ^ j)
        (zpow_pos (by norm_num) j) a b
      choose C hC using hf
      have hclosed n j : nu n (bellmanDyadicAnnulus j) ≤ C j := by
        rw [bellmanDyadicAnnulus, hdeg n _ _ _ bellmanUnitAnnulus_isCompact.measurableSet]
        calc ENNReal.ofReal ((2 ^ j) ^ (4 - beta n)) * nu n bellmanUnitAnnulus
            ≤ ENNReal.ofReal ((2 ^ j) ^ (4 - beta n)) * 1 := mul_le_mul_right (hunit n) _
          _ ≤ C j := by simp [*]
      have hopen n j :=
        (measure_mono (bellmanOpenDyadicAnnulus_subset j)).trans
          ((measure_union_le _ _).trans (add_le_add (hclosed n j) (hclosed n (j + 1))))
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover bellmanOpenDyadicAnnulus
        bellmanOpenDyadicAnnulus_isOpen (by rw [bellmanOpenDyadicAnnulus_iUnion]; exact subset_univ K)
      refine ⟨∑ j ∈ s, (C j + C (j + 1)), ?_⟩
      intro n
      calc nu n K ≤ nu n (⋃ j ∈ s, bellmanOpenDyadicAnnulus j) := measure_mono hs
        _ ≤ ∑ j ∈ s, nu n (bellmanOpenDyadicAnnulus j) := measure_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ s, ((C j : ℝ≥0∞) + C (j + 1)) := Finset.sum_le_sum (fun j _ => hopen n j)
        _ = _ := by simp
    let M : ℝ≥0 := ⟨R, zero_le_one.trans hR⟩
    refine ⟨C + M * C, ?_⟩
    intro n
    have hm : nu n K ≤ (C : ℝ≥0∞) + M * C :=
      (hC n).trans (le_add_right le_rfl)
    have he : ENNReal.ofReal (c n) • eta n ≤ ENNReal.ofReal R • nu n := by
      simpa [nu, smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal (c n)) (hp n).2.2.2.2.1
    have heK := Measure.le_iff.mp he K hK.measurableSet
    rw [Measure.smul_apply, smul_eq_mul] at heK
    rw [ENNReal.ofReal_eq_coe_nnreal (zero_le_one.trans hR)] at heK
    constructor
    · exact hm
    · calc (ENNReal.ofReal (c n) • eta n) K ≤ M * nu n K := heK
        _ ≤ (M : ℝ≥0∞) * C := mul_le_mul_right (hC n) _
        _ ≤ (C : ℝ≥0∞) + M * C := le_add_left le_rfl
        _ = _ := rfl
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let m (b : Bool) n := if b then (fun n => ENNReal.ofReal (c n) • eta n) n else (fun n => ENNReal.ofReal (c n) • mu n) n
  let (b : Bool) (n : ℕ) : IsFiniteMeasureOnCompacts (m b n) := by
    cases b
    · exact ((fun n => (hp n).1.smul _ ENNReal.ofReal_ne_top) n).1
    · exact ((fun n => (hp n).2.1.smul _ ENNReal.ofReal_ne_top) n).1
  obtain ⟨k, hk, ht⟩ := bellman_radon_family_subsequence m
    (fun b K hK => by
      obtain ⟨C, hC⟩ := hbound K hK
      refine ⟨C, ?_⟩
      intro n
      cases b
      · exact (hC n).1
      · exact (hC n).2)
  obtain ⟨muinf, hmf, hmr, hmt⟩ := ht false
  obtain ⟨etainf, hef, her, het⟩ := ht true
  have hmf : IsBellmanRadon muinf := ⟨hmf, hmr⟩
  have hef : IsBellmanRadon etainf := ⟨hef, her⟩
  have hmt : IsBellmanVagueLimit (fun n => (fun n => ENNReal.ofReal (c n) • mu n) (k n)) muinf := by
    intro f hf hfc
    exact hmt ⟨⟨f, hf⟩, hfc⟩
  refine ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, k, hk,
    muinf, etainf, hmf, hef, hmt, ?_⟩
  intro f hf hfc
  exact het ⟨⟨f, hf⟩, hfc⟩

/-! # The stationary weak equation survives vague convergence -/

/-- The actual stationary identity passes to the common vague limit. -/
theorem bellman_vague_limit_stationary mu eta
    muInf etaInf
    (hstat : ∀ n, IsBellmanStationaryAdjointPair (mu n) (eta n))
    (hmv : IsBellmanVagueLimit mu muInf) (hev : IsBellmanVagueLimit eta etaInf) :
    IsBellmanStationaryAdjointPair muInf etaInf := by
  intro phi hphi hc hs
  obtain ⟨⟨hl, hlc⟩, ⟨hr, hrc⟩⟩ :
    (Continuous (fun q : BellmanPuncturedPlane =>
      q.val.2 * fderiv ℝ phi q.val (1, 0)) ∧
      HasCompactSupport (fun q : BellmanPuncturedPlane =>
        q.val.2 * fderiv ℝ phi q.val (1, 0))) ∧
    (Continuous (fun q : BellmanPuncturedPlane =>
      fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1)) ∧
      HasCompactSupport (fun q : BellmanPuncturedPlane =>
        fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1))) := by
    have hl := bellman_contDiff_direction hphi (1, 0)
    have hr := bellman_contDiff_direction (bellman_contDiff_direction hphi (0, 1)) (0, 1)
    have hls : tsupport (fun q => q.2 * fderiv ℝ phi q (1, 0)) ⊆ tsupport phi :=
      tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (1, 0))
    have hrs : tsupport (fun q =>
        fderiv ℝ (fderiv ℝ phi · (0, 1)) q (0, 1)) ⊆ tsupport phi :=
      (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
        (tsupport_fderiv_apply_subset ℝ (0, 1))
    exact ⟨⟨(continuous_snd.mul hl.continuous).comp continuous_subtype_val,
        bellman_test_compact_subtype (hc.of_isClosed_subset (isClosed_tsupport _) hls)
          (hls.trans hs)⟩,
      ⟨hr.continuous.comp continuous_subtype_val,
        bellman_test_compact_subtype (hc.of_isClosed_subset (isClosed_tsupport _) hrs)
          (hrs.trans hs)⟩⟩
  have ht := (hmv _ hl hlc).add (hev _ hr hrc)
  rw [(funext (hstat · phi hphi hc hs))] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Positive compact tests determine the order of Radon measures -/

open Set MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal NNReal
namespace HypoellipticAleksandrov.KineticAleksandrov

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

section
variable (mu nu : Measure X) [IsFiniteMeasureOnCompacts mu] [IsFiniteMeasureOnCompacts nu]

/-- Inner regularity upgrades positive compact-test order to actual measure order. -/
theorem bellman_measure_le_of_positive_tests
    [mu.InnerRegular] [nu.OuterRegular]
    (ht : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂mu ≤ ∫ x, f x ∂nu) :
    mu ≤ nu := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [hE.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKE => iSup_le fun hK => ?_
  have bellman_compact_measure_le_of_positive_tests : mu K ≤ nu K := by
    refine ENNReal.le_of_forall_pos_le_add fun eps heps hnu => ?_
    have hmuK : mu K ≠ ⊤ := hK.measure_lt_top.ne
    obtain ⟨V, hKV, hV, hmass⟩ :=
      exists_isOpen_le_add K nu (ne_of_gt (ENNReal.coe_lt_coe.mpr heps))
    suffices mu.real K ≤ nu.real K + eps by
      rwa [← ENNReal.toReal_le_toReal, ENNReal.toReal_add, ENNReal.coe_toReal]
      all_goals finiteness
    have hVfinite := hmass.trans_lt (by finiteness)
    obtain ⟨f, hfone, hfc, hfs, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
    let g : C_c(X, ℝ) := ⟨f, hfc⟩
    have hgK x : K.indicator 1 x ≤ g x := by
      by_cases hx : x ∈ K
      · simp [indicator_of_mem hx, Pi.one_apply]
        change 1 ≤ f x
        have he := hfone hx
        change f x = 1 at he
        rw [he]
      · simp only [indicator_of_notMem hx]; exact (hf01 x).1
    have hgV x : g x ≤ V.indicator 1 x := by
      by_cases hx : x ∈ tsupport g
      · simp [indicator_of_mem (hfs hx), Pi.one_apply]; exact (hf01 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact indicator_nonneg (fun _ _ => zero_le_one) x
    calc mu.real K = ∫ x, K.indicator 1 x ∂mu :=
          (integral_indicator_one hK.measurableSet).symm
      _ ≤ ∫ x, g x ∂mu := integral_mono
        ((continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet)
        g.integrable hgK
      _ ≤ ∫ x, g x ∂nu := ht g (fun x => (hf01 x).1)
      _ ≤ ∫ x, V.indicator 1 x ∂nu := integral_mono g.integrable
        (IntegrableOn.integrable_indicator integrableOn_const hV.measurableSet) hgV
      _ ≤ nu.real K + eps := by
        rw [integral_indicator_one hV.measurableSet]
        have hh := ENNReal.toReal_mono (by finiteness : nu K + eps ≠ ∞) hmass
        rw [ENNReal.toReal_add hnu.ne ENNReal.coe_ne_top, ENNReal.coe_toReal] at hh
        exact hh
  exact (bellman_compact_measure_le_of_positive_tests).trans (measure_mono hKE)

end

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory Filter Topology
open scoped CompactlySupported

/-! # Homogeneity passes through a common vague limit -/

/-- Vague limits of boundedly homogeneous measures retain the limiting density degree. -/
theorem bellman_vague_limit_degree beta betaInf
    mu muInf
    (hbeta : Tendsto beta atTop (𝓝 betaInf))
    (hd : ∀ n, HasBellmanDensityDegree (beta n) (mu n))
    (hrad : IsBellmanRadon muInf) (hv : IsBellmanVagueLimit mu muInf) :
    HasBellmanDensityDegree betaInf muInf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let := hrad.1
  apply bellman_densityDegree_of_map_dilation
  intro r hr
  let D := bellmanDilationHomeomorph r hr
  let c := ENNReal.ofReal (r ^ (betaInf - 4))
  let : Measure.Regular (Measure.map D muInf) := Measure.Regular.map D
  let : IsFiniteMeasureOnCompacts (c • muInf) :=
    IsFiniteMeasureOnCompacts.smul muInf ENNReal.ofReal_ne_top
  change Measure.map D muInf = _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [D.measurableEmbedding.integral_map, integral_smul_measure]
  have hcoef :=
    (Real.continuous_const_rpow hr.ne').continuousAt.tendsto.comp
      (hbeta.sub_const 4)
  have he n : (∫ q, f (D q) ∂mu n) = r ^ (beta n - 4) * ∫ q, f q ∂mu n := by
    have hm := (hd n).map_dilation r hr
    change Measure.map D (mu n) = _ at hm
    rw [← D.measurableEmbedding.integral_map, hm, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
  rw [show c.toReal = r ^ (betaInf - 4) from
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
  exact tendsto_nhds_unique (hv (fun q => f (D q)) (f.continuous.comp D.continuous)
    (f.hasCompactSupport.comp_homeomorph D)) (by simpa [he] using
      (hcoef.mul (hv f f.continuous f.hasCompactSupport)))

/-! # Literal radial measures of a probability on the Bellman sphere and coefficient interval -/

section
variable {lam Lam : ℝ}

/-- Positive radial dilation of a unit-gauge point stays away from the origin. -/
theorem sphereRadialPoint_ne_zero
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    bellmanPlaneDilation w.1.val w.2.1.val ≠ (0, 0) :=
  bellmanPlaneDilation_ne_zero w.1.val w.1.property w.2.1.val w.2.1.ne_zero

/-- The radial projection uses the source's anisotropic dilation. -/
def sphereRadialPoint
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    BellmanPuncturedPlane :=
  ⟨bellmanPlaneDilation w.1.val w.2.1.val, sphereRadialPoint_ne_zero w⟩

end

/-- The radial weight has exponent one minus the homogeneous function degree. -/
def bellmanRadiusWeight (alpha : ℝ) : BellmanPositiveTime → ENNReal :=
  fun r => ENNReal.ofReal (r.val ^ (1 - alpha))

/-- The source's weighted positive radial volume. -/
def bellmanRadiusMeasure (alpha : ℝ) : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (bellmanRadiusWeight alpha)

section
variable {lam Lam : ℝ}

/-- The first radial adjoint measure is the actual radial pushforward. -/
def radialMu (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) :
    Measure BellmanPuncturedPlane :=
  Measure.map sphereRadialPoint ((bellmanRadiusMeasure alpha).prod pi)

/-- The second radial adjoint measure includes the actual diffusion coefficient density. -/
def radialEta (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) :
    Measure BellmanPuncturedPlane :=
  Measure.map sphereRadialPoint (((bellmanRadiusMeasure alpha).prod pi).withDensity
    (fun w => ENNReal.ofReal w.2.2.val))

end

/-- The radial projection is continuous on its actual product carrier. -/
theorem continuous_sphereRadialPoint lam Lam :
    Continuous (sphereRadialPoint (lam := lam) (Lam := Lam)) := by
  apply Continuous.subtype_mk
  unfold bellmanPlaneDilation
  fun_prop

/-- The radius coordinate is exactly the gauge of the projected point. -/
theorem sphereRadialPoint_gauge {lam Lam}
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    bellmanGauge (sphereRadialPoint w).val = w.1.val := by
  rw [sphereRadialPoint, bellmanGauge_dilation _ w.1.property, w.2.1.property, mul_one]

/-- The radial weight is a measurable function on strictly positive radii. -/
theorem measurable_bellmanRadiusWeight alpha :
    Measurable (bellmanRadiusWeight alpha) := (ENNReal.continuous_ofReal.comp
    (continuous_subtype_val.rpow_const (Or.inl ·.property.ne'))).measurable

/-- Continuous radial weights are finite on every compact subset of positive radii. -/
instance bellmanRadiusMeasure_finiteOnCompacts (alpha : ℝ) :
    IsFiniteMeasureOnCompacts (bellmanRadiusMeasure alpha) := by
  have hf : Continuous (fun r : BellmanPositiveTime => r.val ^ (1 - alpha)) :=
    continuous_subtype_val.rpow_const (fun r => Or.inl r.property.ne')
  exact bellman_withDensity_finiteOnCompacts bellmanPositiveTimeVolume _ hf

/-- Positive radial weighted volume is sigma finite on the open radius carrier. -/
instance bellmanRadiusMeasure_sigmaFinite (alpha : ℝ) :
    SigmaFinite (bellmanRadiusMeasure alpha) := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-! # Absolute integrability for the sphere-probability radial Fubini calculation -/

/-- Compact radial support proves integrability, including any continuous coefficient weight. -/
theorem bellman_radial_test_integrable {lam Lam : ℝ} (alpha : ℝ)
    pi [IsFiniteMeasure pi]
    g (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ bellmanPuncturedSet)
    weight (hw : Continuous weight) :
    Integrable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) =>
      w.1.val ^ (1 - alpha) * (weight w.2 * g (sphereRadialPoint w).val))
      (bellmanPositiveTimeVolume.prod pi) := by
  exact (((continuous_subtype_val.comp continuous_fst).rpow_const
    (fun w => Or.inl w.1.property.ne')).mul ((hw.comp continuous_snd).mul (hg.comp
    (continuous_subtype_val.comp (continuous_sphereRadialPoint lam Lam))))).integrable_of_hasCompactSupport
    (by
      obtain ⟨a, b, ha, _, hbounds⟩ := bellman_compact_test_gauge_bounds g hc hs
      have hK := (bellmanRadiusWindow_isCompact a b ha).prod
        (isCompact_univ : IsCompact (univ : Set (BellmanSphere × BellmanCoefficient lam Lam)))
      apply hK.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal
      · intro w hw
        have hg : g (sphereRadialPoint w).val ≠ 0 := by
          simp_all
        have hb := hbounds _ (subset_tsupport g hg)
        rw [sphereRadialPoint_gauge] at hb
        exact ⟨hb, trivial⟩
      · exact hK.isClosed)

/-! # Exact transformation of weighted radial volume -/

/-- Inverse radius scaling gives the exact inverse homogeneous weight. -/
theorem bellmanRadiusWeight_inverse_scale alpha r hr
    s :
    bellmanRadiusWeight alpha ((bellmanRadialScale r hr).symm s) =
      ENNReal.ofReal (r ^ (alpha - 1)) * bellmanRadiusWeight alpha s := by
  change ENNReal.ofReal ((r⁻¹ * s.val) ^ (1 - alpha)) = _
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) s.property.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)]
  have he : (r⁻¹) ^ (1 - alpha) = r ^ (alpha - 1) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [he]
  rfl

/-- The radial pushforward factor is the degree-two-plus-alpha adjoint factor. -/
theorem map_bellmanRadiusMeasure_radialScale alpha r hr :
    Measure.map (bellmanRadialScale r hr) (bellmanRadiusMeasure alpha) =
      ENNReal.ofReal (r ^ (alpha - 2)) • bellmanRadiusMeasure alpha := by
  unfold bellmanRadiusMeasure
  rw [bellman_map_withDensity _ _ _ (measurable_bellmanRadiusWeight alpha),
    map_bellmanPositiveTimeVolume_radialScale]
  have he : (fun s => bellmanRadiusWeight alpha ((bellmanRadialScale r hr).symm s)) =
      ENNReal.ofReal (r ^ (alpha - 1)) • bellmanRadiusWeight alpha :=
    funext (bellmanRadiusWeight_inverse_scale alpha r hr)
  rw [he, withDensity_smul_measure, withDensity_smul _
    (measurable_bellmanRadiusWeight alpha), smul_smul]
  congr 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  have hi : r⁻¹ = r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  rw [hi, ← Real.rpow_add hr]
  congr 2
  ring

/-! # The radial constructions have the exact adjoint density degree two plus alpha -/

section
variable {lam Lam : ℝ}

/-- Scaling only the radius transforms the product by its literal radial factor. -/
theorem bellman_radial_product_scale alpha r hr
    pi [IsFiniteMeasure pi] :
    Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl
      (BellmanSphere × BellmanCoefficient lam Lam)))
      ((bellmanRadiusMeasure alpha).prod pi) =
      ENNReal.ofReal (r ^ (alpha - 2)) • ((bellmanRadiusMeasure alpha).prod pi) := by
  change Measure.map (Prod.map (bellmanRadialScale r hr) id) _ = _
  rw [← Measure.map_prod_map _ _ (bellmanRadialScale r hr).measurable measurable_id,
    Measure.map_id, map_bellmanRadiusMeasure_radialScale, Measure.prod_smul_left]

/-- Dilation of the projected point equals scaling its radius before projection. -/
theorem bellman_radial_projection_commute r hr :
    bellmanDilation r hr ∘ (sphereRadialPoint) =
      sphereRadialPoint ∘ ((bellmanRadialScale r hr).prodCongr
        (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))) := by
  funext w
  apply Subtype.ext
  exact bellmanPlaneDilation_comp r w.1.val w.2.1.val

end

/-! # Proper radial projection and local finiteness of the literal adjoint measures -/

/-- On the punctured plane the gauge is a continuous positive radius coordinate. -/
def bellmanGaugeRadius (q : BellmanPuncturedPlane) : BellmanPositiveTime :=
  ⟨bellmanGauge q.val, bellmanGauge_pos q.val q.property⟩

/-- The positive gauge radius is continuous. -/
theorem continuous_bellmanGaugeRadius : Continuous bellmanGaugeRadius :=
  (bellmanGauge_continuous.comp continuous_subtype_val).subtype_mk _

/-- The source radial projection is proper because its radius is recovered by the gauge. -/
theorem isProperMap_sphereRadialPoint lam Lam :
    IsProperMap (sphereRadialPoint (lam := lam) (Lam := Lam)) := by
  apply isProperMap_of_comp_of_t2 (continuous_sphereRadialPoint lam Lam)
    continuous_bellmanGaugeRadius
  have he : bellmanGaugeRadius ∘ sphereRadialPoint (lam := lam) (Lam := Lam) =
      Prod.fst := by
    funext w
    exact Subtype.ext (sphereRadialPoint_gauge w)
  rw [he]
  exact isProperMap_fst_of_compactSpace

/-- A proper continuous map preserves finite mass on compact subsets. -/
theorem bellman_proper_map_finiteOnCompacts {A B}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [BorelSpace A] [BorelSpace B] [T2Space B]
    (f : A → B) (hf : IsProperMap f) mu
    [IsFiniteMeasureOnCompacts mu] : IsFiniteMeasureOnCompacts (Measure.map f mu) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

/-- The first radial measure is finite on compact subsets of the punctured plane. -/
instance radialMu_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (radialMu alpha pi) :=
  bellman_proper_map_finiteOnCompacts _ (isProperMap_sphereRadialPoint lam Lam) _

/-- The coefficient-weighted product is finite on compact subsets before projection. -/
theorem bellmanRadialEtaProduct_finiteOnCompacts {lam Lam} alpha
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (((bellmanRadiusMeasure alpha).prod pi).withDensity
      (fun w => ENNReal.ofReal w.2.2.val)) := bellman_withDensity_finiteOnCompacts ((bellmanRadiusMeasure alpha).prod pi) _ (by fun_prop)

/-- The second radial measure is finite on compact subsets of the punctured plane. -/
instance radialEta_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (radialEta alpha pi) := by
  let := bellmanRadialEtaProduct_finiteOnCompacts alpha pi
  exact bellman_proper_map_finiteOnCompacts _ (isProperMap_sphereRadialPoint lam Lam) _

/-! # Nonvanishing of radial measures constructed from a probability -/

/-- Positive subtype volume is nonzero, as witnessed by its real pushforward. -/
theorem bellmanPositiveTimeVolume_ne_zero : bellmanPositiveTimeVolume ≠ 0 := by
  intro hz
  have hm := map_bellmanPositiveTimeVolume_coe
  rw [hz, Measure.map_zero] at hm
  have he := congrArg (· (Icc 1 2)) hm
  have hi : Icc (1 : ℝ) 2 ∩ Ioi 0 = Icc 1 2 :=
    inter_eq_left.mpr (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  norm_num [Measure.restrict_apply measurableSet_Icc, hi] at he

/-- The strictly positive radial density cannot annihilate positive radial volume. -/
theorem bellmanRadiusMeasure_ne_zero alpha : bellmanRadiusMeasure alpha ≠ 0 := by
  intro hz
  have hf : ∀ r, bellmanRadiusWeight alpha r ≠ 0 := by
    intro r
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos r.property _))
  exact bellmanPositiveTimeVolume_ne_zero (by
    apply MeasureTheory.ae_eq_bot.mp
    refine Filter.empty_mem_iff_bot.mp ?_
    filter_upwards [(withDensity_eq_zero_iff
      (measurable_bellmanRadiusWeight alpha).aemeasurable).mp hz] with r hr
    exact (hf r hr).elim)

/-! # Elliptic comparison of the literal radial measure pair -/

/-! # Radon, comparison, nontriviality, and degree properties of the literal radial pair -/

/-! # Absolute integrability of the compact radial test integrands -/

/-- Compact radial support and continuity prove absolute integrability of the lift integrand. -/
theorem bellman_lift_integrand_integrable (alpha : ℝ) zeta
    (hz : Continuous zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    q (hq : q ∈ bellmanPuncturedSet) :
    Integrable (fun r => r.val ^ (-1 - alpha) *
      zeta (bellmanPlaneDilation r.val q)) bellmanPositiveTimeVolume :=
        ((continuous_subtype_val.rpow_const
          (Or.inl ·.property.ne')).mul (hz.comp (by
            unfold bellmanPlaneDilation
            fun_prop))).integrable_of_hasCompactSupport
          (by
            obtain ⟨U, _, hqU, _, a, b, ha, _, hwindow⟩ :=
              bellman_compact_test_local_radius_window zeta hc hs q hq
            have hK := bellmanRadiusWindow_isCompact a b ha
            apply hK.of_isClosed_subset (isClosed_tsupport _)
            apply closure_minimal
            · intro r hr
              refine hwindow q hqU r (subset_tsupport zeta ?_)
              intro he
              exact hr (by simp [he])
            · exact hK.isClosed)

/-! # Compact smooth stationary tests and their radial lift identities -/

/-- The transport and diffusion tests preserve compact support away from the origin. -/
theorem bellman_radial_stationary_test_properties zeta
    (hz : ContDiff ℝ (⊤ : ℕ∞) zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) :
    (Continuous (fun q => q.2 * bellmanDx zeta q) ∧
      HasCompactSupport (fun q => q.2 * bellmanDx zeta q) ∧
      tsupport (fun q => q.2 * bellmanDx zeta q) ⊆ bellmanPuncturedSet) ∧
    (Continuous (bellmanDvv zeta) ∧ HasCompactSupport (bellmanDvv zeta) ∧
      tsupport (bellmanDvv zeta) ⊆ bellmanPuncturedSet) := by
  have hts : tsupport (fun q => q.2 * bellmanDx zeta q) ⊆ tsupport zeta :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (1, 0))
  have hrs : tsupport (bellmanDvv zeta) ⊆ tsupport zeta :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans (tsupport_fderiv_apply_subset ℝ (0, 1))
  exact ⟨⟨continuous_snd.mul (bellman_contDiff_direction hz (1, 0)).continuous,
    hc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hs⟩,
    ⟨(bellman_contDiff_direction (bellman_contDiff_direction hz (0, 1)) (0, 1)).continuous, hc.of_isClosed_subset (isClosed_tsupport _) hrs, hrs.trans hs⟩⟩

/-- Integrating the two dilated stationary tests gives exactly the operator of the lifted test. -/
theorem bellman_lift_operator_integral alpha zeta
    (hz : ContDiff ℝ (⊤ : ℕ∞) zeta) (hc : HasCompactSupport zeta)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) q
    (hq : q ∈ bellmanPuncturedSet) b :
    bellmanOperator b (lift alpha zeta) q =
      ∫ r : BellmanPositiveTime,
        (r.val ^ (1 - alpha) *
          ((bellmanPlaneDilation r.val q).2 * bellmanDx zeta
            (bellmanPlaneDilation r.val q))) +
        (r.val ^ (1 - alpha) * (b * bellmanDvv zeta (bellmanPlaneDilation r.val q)))
        ∂bellmanPositiveTimeVolume := by
  obtain ⟨⟨ht, htc, hts⟩, ⟨hv, hvc, hvs⟩⟩ :=
    bellman_radial_stationary_test_properties zeta hz hc hs
  have hiT := bellman_lift_integrand_integrable (alpha - 2)
    (fun q => q.2 * bellmanDx zeta q) ht htc hts q hq
  have hiV := (bellman_lift_integrand_integrable (alpha - 2)
    (bellmanDvv zeta) hv hvc hvs q hq).const_mul b
  have he : -1 - (alpha - 2) = 1 - alpha := by ring
  rw [he] at hiT hiV
  have bellman_lift_dvv : bellmanDvv (lift alpha zeta) q = lift (alpha - 2) (bellmanDvv zeta) q := by
    have hz₀ : ContDiffOn ℝ 2 zeta bellmanPuncturedSet := (hz.of_le (by norm_num)).contDiffOn
    have he : bellmanDv (lift alpha zeta) =ᶠ[𝓝 q] lift (alpha - 1) (bellmanDv zeta) := by
      filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with x hx
      exact bellman_lift_dv alpha zeta (hz₀.of_le (by norm_num)) hc hs x hx
    change fderiv ℝ (bellmanDv (lift alpha zeta)) q (0, 1) = _
    rw [he.fderiv_eq]
    change bellmanDv (lift (alpha - 1) (bellmanDv zeta)) q = _
    rw [bellman_lift_dv (alpha - 1) (bellmanDv zeta)
      ((hz₀.fderiv_of_isOpen bellmanPuncturedSet_isOpen (m := 1) (by norm_num)).clm_apply
        contDiffOn_const) (hc.fderiv_apply ℝ (0, 1))
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hs) q hq]
    have heq : alpha - 1 - 1 = alpha - 2 := by ring
    rw [heq]
    rfl
  rw [integral_add hiT (hiV.congr (ae_of_all _ (fun r => by ring))), bellmanOperator,
    bellman_lift_dx alpha zeta (hz.of_le (by norm_num)).contDiffOn hc hs q hq,
    bellman_lift_dvv]
  unfold lift
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    apply ae_of_all
    intro r
    dsimp only [bellmanPlaneDilation]
    have hp : r.val ^ (-1 - (alpha - 3)) = r.val ^ (1 - alpha) * r.val := by
      calc
        r.val ^ (-1 - (alpha - 3)) = r.val ^ (1 - alpha + 1) := by congr 1; ring
        _ = r.val ^ (1 - alpha) * r.val ^ (1 : ℝ) := Real.rpow_add r.property _ _
        _ = r.val ^ (1 - alpha) * r.val := by simp
    rw [hp]
    ring
  ring

/-! # Literal integral formulas for the two radial adjoint measures -/

/-- Integrating the first radial measure integrates the actual radial density before projection. -/
theorem integral_radialMu {lam Lam} alpha
    pi [IsFiniteMeasure pi]
    f (hf : Continuous f) :
    (∫ q, f q ∂radialMu alpha pi) =
      ∫ w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam),
        w.1.val ^ (1 - alpha) * f (sphereRadialPoint w)
        ∂bellmanPositiveTimeVolume.prod pi := by
  unfold radialMu
  rw [integral_map (continuous_sphereRadialPoint lam Lam).measurable.aemeasurable
    hf.aestronglyMeasurable]
  have hweight : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => bellmanRadiusWeight alpha w.1) :=
    (measurable_bellmanRadiusWeight alpha).comp measurable_fst
  unfold bellmanRadiusMeasure
  rw [prod_withDensity_left (measurable_bellmanRadiusWeight alpha),
    integral_withDensity_eq_integral_toReal_smul
      hweight
      (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  simp [bellmanRadiusWeight, ENNReal.toReal_ofReal (Real.rpow_nonneg w.1.property.le _),
    smul_eq_mul]

/-- Integrating the second radial measure also retains the literal coefficient weight. -/
theorem integral_radialEta {lam Lam} alpha
    pi [IsFiniteMeasure pi]
    f (hf : Continuous f) (hlam : 0 ≤ lam) :
    (∫ q, f q ∂radialEta alpha pi) =
      ∫ w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam),
        w.1.val ^ (1 - alpha) * (w.2.2.val * f (sphereRadialPoint w))
        ∂bellmanPositiveTimeVolume.prod pi := by
  unfold radialEta
  rw [integral_map (continuous_sphereRadialPoint lam Lam).measurable.aemeasurable
    hf.aestronglyMeasurable]
  have hcoeff : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => ENNReal.ofReal w.2.2.val) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hcoeff
    (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))]
  have hweight : Measurable (fun w : BellmanPositiveTime ×
      (BellmanSphere × BellmanCoefficient lam Lam) => bellmanRadiusWeight alpha w.1) :=
    (measurable_bellmanRadiusWeight alpha).comp measurable_fst
  unfold bellmanRadiusMeasure
  rw [prod_withDensity_left (measurable_bellmanRadiusWeight alpha),
    integral_withDensity_eq_integral_toReal_smul
      hweight
      (ae_of_all _ (fun w => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  simp [bellmanRadiusWeight, ENNReal.toReal_ofReal (Real.rpow_nonneg w.1.property.le _),
    ENNReal.toReal_ofReal (hlam.trans w.2.2.property.1), smul_eq_mul]

/-! # Annihilation of homogeneous images gives the literal stationary radial adjoint pair -/

/-- An annihilating sphere probability makes the actual radial measures stationary. -/
theorem radial_bellman_pair_stationary lam Lam alpha (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (ha : 0 < alpha) (ha1 : alpha < 1)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsProbabilityMeasure pi]
    (hann : ∀ phi, IsBellmanHomogeneous alpha phi →
      (∫ w, bellmanOperator w.2.val phi w.1.val ∂pi) = 0) :
    IsBellmanAdjointPair lam Lam (2 + alpha) (radialMu alpha pi) (radialEta alpha pi) := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  have hm : IsBellmanRadon (radialMu alpha pi) := ⟨inferInstance, inferInstance⟩
  have he : IsBellmanRadon (radialEta alpha pi) := ⟨inferInstance, inferInstance⟩
  let mu := (bellmanRadiusMeasure alpha).prod pi
  have hlo' : ENNReal.ofReal lam • mu ≤
      mu.withDensity (fun w => ENNReal.ofReal w.2.2.val) := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall
      (fun w => ENNReal.ofReal_le_ofReal w.2.2.property.1))
  have hhi' : mu.withDensity (fun w => ENNReal.ofReal w.2.2.val) ≤
      ENNReal.ofReal Lam • mu := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall
      (fun w => ENNReal.ofReal_le_ofReal w.2.2.property.2))
  have hf := (continuous_sphereRadialPoint lam Lam).measurable
  have hlo := Measure.map_mono hlo' hf
  have hhi := Measure.map_mono hhi' hf
  rw [Measure.map_smul _ hf.aemeasurable] at hlo hhi
  have hn : radialMu alpha pi ≠ 0 ∨ radialEta alpha pi ≠ 0 := Or.inl (by
    intro hz
    have hm :
      Measure.map bellmanGaugeRadius (radialMu alpha pi) = bellmanRadiusMeasure alpha := by
      unfold radialMu
      rw [Measure.map_map continuous_bellmanGaugeRadius.measurable
        (continuous_sphereRadialPoint lam Lam).measurable]
      have he : bellmanGaugeRadius ∘ (sphereRadialPoint (lam := lam) (Lam := Lam)) =
          Prod.fst := by
        funext w
        exact Subtype.ext (sphereRadialPoint_gauge w)
      rw [he, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hz, Measure.map_zero] at hm
    exact bellmanRadiusMeasure_ne_zero alpha hm.symm)
  have hde : HasBellmanDensityDegree (2 + alpha) (radialEta alpha pi) := by
    apply bellman_densityDegree_of_map_dilation
    intro r hr
    unfold radialEta
    have hf := (continuous_sphereRadialPoint lam Lam).measurable
    have hd := (bellmanDilationHomeomorph r hr).measurable
    change Measurable (bellmanDilation r hr) at hd
    rw [Measure.map_map hd hf,
      bellman_radial_projection_commute,
      ← Measure.map_map hf ((bellmanRadialScale r hr).prodCongr
        (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))).measurable,
      (show Measure.map ((bellmanRadialScale r hr).prodCongr (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))) (((bellmanRadiusMeasure alpha).prod pi).withDensity (fun w => ENNReal.ofReal w.2.2.val)) = ENNReal.ofReal (r ^ (alpha - 2)) • ((bellmanRadiusMeasure alpha).prod pi).withDensity (fun w => ENNReal.ofReal w.2.2.val) from by
          have hf : Measurable (fun w : BellmanPositiveTime ×
              (BellmanSphere × BellmanCoefficient lam Lam) => ENNReal.ofReal w.2.2.val) := by
            fun_prop
          rw [bellman_map_withDensity _ _ _ hf, bellman_radial_product_scale,
            withDensity_smul_measure]
          rfl), Measure.map_smul _ hf.aemeasurable]
    ring
  refine ⟨hm, he, hn, hlo, hhi, ?_, (by
    apply bellman_densityDegree_of_map_dilation
    intro r hr
    unfold radialMu
    have hf := (continuous_sphereRadialPoint lam Lam).measurable
    have hd := (bellmanDilationHomeomorph r hr).measurable
    change Measurable (bellmanDilation r hr) at hd
    rw [Measure.map_map hd hf,
      bellman_radial_projection_commute,
      ← Measure.map_map hf ((bellmanRadialScale r hr).prodCongr
        (Homeomorph.refl (BellmanSphere × BellmanCoefficient lam Lam))).measurable,
      bellman_radial_product_scale, Measure.map_smul _ hf.aemeasurable]
    ring), hde⟩
  intro zeta hz hc hs
  obtain ⟨⟨ht, htc, hts⟩, ⟨hv, hvc, hvs⟩⟩ :=
    bellman_radial_stationary_test_properties zeta hz hc hs
  let FT : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam) → ℝ :=
    fun w => w.1.val ^ (1 - alpha) *
      ((sphereRadialPoint w).val.2 * bellmanDx zeta (sphereRadialPoint w).val)
  let FV : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam) → ℝ :=
    fun w => w.1.val ^ (1 - alpha) *
      (w.2.2.val * bellmanDvv zeta (sphereRadialPoint w).val)
  have hFT := by
    simpa using bellman_radial_test_integrable alpha pi
      (fun q => q.2 * bellmanDx zeta q) ht htc hts (fun _ => 1) continuous_const
  have hFV :=
    bellman_radial_test_integrable alpha pi (bellmanDvv zeta) hv hvc hvs
      (fun w => w.2.val) (continuous_subtype_val.comp continuous_snd)
  have hMT : (∫ q, q.val.2 * fderiv ℝ zeta q.val (1, 0) ∂radialMu alpha pi) =
      ∫ w, FT w ∂bellmanPositiveTimeVolume.prod pi :=
    integral_radialMu alpha pi (fun q => q.val.2 * bellmanDx zeta q.val)
      (ht.comp continuous_subtype_val)
  have hMV : (∫ q, fderiv ℝ (fun z => fderiv ℝ zeta z (0, 1)) q.val (0, 1)
      ∂radialEta alpha pi) = ∫ w, FV w ∂bellmanPositiveTimeVolume.prod pi :=
    integral_radialEta alpha pi (fun q => bellmanDvv zeta q.val)
      (hv.comp continuous_subtype_val) hlam.le
  rw [hMT, hMV, ← integral_add hFT hFV,
    integral_prod_symm (fun w => FT w + FV w) (hFT.add hFV)]
  have bellman_test_lift :
    IsBellmanHomogeneous alpha (lift alpha zeta) ∧
    ∀ r, 0 < r → ∀ q ∈ bellmanPuncturedSet, ∀ b,
      bellmanOperator b (fun z => zeta (bellmanPlaneDilation r z)) q =
        r ^ 2 * bellmanOperator b zeta (bellmanPlaneDilation r q) := by
    have hz₀ : ContDiffOn ℝ 2 zeta bellmanPuncturedSet := (hz.of_le (by norm_num)).contDiffOn
    refine ⟨⟨by
        intro q hq
        obtain ⟨U, hU, hqU, _, a, b, ha, _, hwindow⟩ :=
          bellman_compact_test_local_radius_window zeta hc hs q hq
        let K : Set BellmanPositiveTime := {r | r.val ∈ Icc a b}
        have hK := bellmanRadiusWindow_isCompact a b ha
        let : CompactSpace K := isCompact_iff_compactSpace.mp hK
        let mu : Measure K := Measure.comap Subtype.val bellmanPositiveTimeVolume
        let : IsFiniteMeasure mu := bellman_radius_window_volume_finite K hK
        exact ((((bellman_joint_contDiff_integral mu hU (fun r => r.val.val) (continuous_subtype_val.comp continuous_subtype_val) (fun r => r.val.property)
          (bellmanLiftIntegrand alpha zeta) ((bellmanLiftIntegrand_contDiffOn alpha zeta (bellman_compact_test_contDiff_order 2 zeta hz₀ hs)).mono (prod_mono (subset_univ U) Subset.rfl))) q hqU).contDiffAt (hU.mem_nhds hqU)).congr_of_eventuallyEq (by
          filter_upwards [hU.mem_nhds hqU] with x hx
          apply bellman_integral_compact_radius_subtype K hK
          intro r hrK
          have hzero : zeta (bellmanPlaneDilation r.val x) = 0 := by
            by_contra hn
            exact hrK (hwindow x hx r (subset_tsupport zeta hn))
          simp [hzero])).contDiffWithinAt, ?_⟩, ?_⟩
    · intro r hr q _
      exact bellman_lift_scaling alpha zeta r hr q
    · intro r hr q hq b
      exact bellmanOperator_comp_dilation r hr zeta hz₀ q hq b
  have hLift :=
    (bellman_test_lift).1
  calc
    (∫ w, ∫ r, FT (r, w) + FV (r, w) ∂bellmanPositiveTimeVolume ∂pi) =
        ∫ w, bellmanOperator w.2.val (lift alpha zeta) w.1.val ∂pi := by
      apply integral_congr_ae
      apply ae_of_all
      intro w
      exact (bellman_lift_operator_integral alpha zeta hz hc hs w.1.val w.1.ne_zero
        w.2.val).symm
    _ = 0 := hann (lift alpha zeta) hLift

end HypoellipticAleksandrov.KineticAleksandrov
