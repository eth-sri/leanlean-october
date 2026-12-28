module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import Mathlib.Tactic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic
public import HypoellipticAleksandrov.Foundation.BellmanMeasureTriangleSwap
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import HypoellipticAleksandrov.Evolution.GaussianBarrierOverlapCompare
public import HypoellipticAleksandrov.Holder.IsSmoothNearSlices

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped CompactlySupported ENNReal NNReal Topology MatrixOrder

namespace KineticAleksandrovChallenge

/-- Scalar multiplication preserves every density degree. -/
theorem HasBellmanDensityDegree.smul {β : ℝ} {μ : Measure BellmanPuncturedPlane}
    (hμ : HasBellmanDensityDegree β μ) (c : ENNReal) :
    HasBellmanDensityDegree β (c • μ) := by
  intro r hr E hE
  simp [Measure.smul_apply, smul_eq_mul, hμ r hr E hE]
  ring

/-- The gauge is nonnegative everywhere. -/
theorem bellmanGauge_nonneg (q : ℝ × ℝ) : 0 ≤ bellmanGauge q :=
  Real.rpow_nonneg (bellmanGaugePower_nonneg q) _

theorem abs_le_of_even_pow_bound (x C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (hn : n ≠ 0) (he : Even n) (hx : x ^ n ≤ C) : |x| ≤ C + 1 := by
  rcases le_or_gt |x| 1 with h | h
  · linarith
  · have hp := le_self_pow₀ h.le hn
    rw [he.pow_abs] at hp
    linarith

/-- Polynomial sublevel sets are compact in the literal ambient product plane. -/
theorem bellmanGaugePower_sublevel_isCompact (C : ℝ) (hC : 0 ≤ C) :
    IsCompact {q | bellmanGaugePower q ≤ C} := by
  apply ((isCompact_Icc : IsCompact (Icc (-C - 1) (C + 1))).prod
    (isCompact_Icc : IsCompact (Icc (-C - 1) (C + 1)))).of_isClosed_subset (isClosed_le bellmanGaugePower_continuous continuous_const)
  intro q hq
  have hx : q.1 ^ 2 ≤ C := by
    have hv := Even.pow_nonneg (by decide : Even 6) q.2
    change q.1 ^ 2 + q.2 ^ 6 ≤ C at hq
    linarith
  have hv : q.2 ^ 6 ≤ C := by
    change q.1 ^ 2 + q.2 ^ 6 ≤ C at hq
    nlinarith
  have hx' := abs_le_of_even_pow_bound q.1 C hC 2 (by decide) (by decide) hx
  have hv' := abs_le_of_even_pow_bound q.2 C hC 6 (by decide) (by decide) hv
  grind

/-- A dyadic annulus is the literal dilation image of the unit annulus. -/
def bellmanDyadicAnnulus (j : ℤ) : Set BellmanPuncturedPlane :=
  bellmanDilation (2 ^ j) (zpow_pos (by norm_num) j) '' bellmanUnitAnnulus

/-- Closed positive-radius shells are compact on the punctured carrier. -/
theorem bellman_shell_punctured_isCompact (a b : ℝ) (ha : 0 < a) :
    IsCompact {q : BellmanPuncturedPlane | a ≤ bellmanGauge q.val ∧
      bellmanGauge q.val ≤ b} := by
  -- The closed anisotropic shell is compact in the ambient plane.
  have bellmanGauge_shell_isCompact : IsCompact {q | a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b} := by
    apply IsCompact.of_isClosed_subset
      (bellmanGaugePower_sublevel_isCompact (max 0 (b ^ 6)) (le_max_left _ _)) ((isClosed_le continuous_const bellmanGauge_continuous).inter
        (isClosed_le bellmanGauge_continuous continuous_const))
    intro q hq
    change bellmanGaugePower q ≤ max 0 (b ^ 6)
    rw [← bellmanGauge_pow_six]
    exact (pow_le_pow_left₀ (bellmanGauge_nonneg q) hq.2 6).trans (le_max_right _ _)
  apply Topology.IsInducing.subtypeVal.isCompact_preimage'
    (bellmanGauge_shell_isCompact)
  intro q hq
  refine ⟨⟨q, ?_⟩, rfl⟩
  intro he
  have hn := hq.1
  rw [he] at hn
  norm_num [bellmanGauge, bellmanGaugePower] at hn
  grind

/-- The closed unit annulus is compact. -/
theorem bellmanUnitAnnulus_isCompact : IsCompact bellmanUnitAnnulus :=
  bellman_shell_punctured_isCompact 1 2 (by norm_num)

/-- A positive gauge is equivalent to being off the origin. -/
theorem bellmanGauge_pos (q : ℝ × ℝ) (hq : q ≠ (0, 0)) : 0 < bellmanGauge q := by
  -- The gauge polynomial vanishes precisely at the origin.
  have bellmanGaugePower_eq_zero_iff : bellmanGaugePower q = 0 ↔ q = (0, 0) := by
    constructor
    · intro h
      change q.1 ^ 2 + q.2 ^ 6 = 0 at h
      have hx := le_antisymm
        (by nlinarith only [h, Even.pow_nonneg (by decide : Even 6) q.2]) (sq_nonneg q.1)
      aesop
    · rintro rfl
      norm_num [bellmanGaugePower]
  exact Real.rpow_pos_of_pos
      (lt_of_le_of_ne (bellmanGaugePower_nonneg q)
        (Ne.symm ((bellmanGaugePower_eq_zero_iff).not.mpr hq))) _

/-- The gauge polynomial scales with degree six. -/
theorem bellmanGaugePower_dilation (r : ℝ) (q : ℝ × ℝ) :
    bellmanGaugePower (bellmanPlaneDilation r q) = r ^ 6 * bellmanGaugePower q := by
  dsimp [bellmanGaugePower, bellmanPlaneDilation]
  ring

/-- The gauge has degree one under positive kinetic dilation. -/
theorem bellmanGauge_dilation (r : ℝ) (hr : 0 < r) (q : ℝ × ℝ) :
    bellmanGauge (bellmanPlaneDilation r q) = r * bellmanGauge q := by
  rw [bellmanGauge, bellmanGaugePower_dilation,
    Real.mul_rpow (pow_nonneg hr.le 6) (bellmanGaugePower_nonneg q)]
  have h : (r ^ 6) ^ (1 / 6 : ℝ) = r := by
    convert Real.pow_rpow_inv_natCast hr.le (by decide : (6 : ℕ) ≠ 0) using 1
    norm_num
  rw [h]
  rfl

/-- Membership in a dyadic annulus is the corresponding gauge interval. -/
theorem mem_bellmanDyadicAnnulus_iff (j : ℤ) (q : BellmanPuncturedPlane) :
    q ∈ bellmanDyadicAnnulus j ↔
      2 ^ j ≤ bellmanGauge q.val ∧ bellmanGauge q.val ≤ 2 * 2 ^ j := by
  let r : ℝ := 2 ^ j
  have hr : 0 < r := zpow_pos (by norm_num) _
  constructor
  · rintro ⟨p, hp, rfl⟩
    change r ≤ bellmanGauge (bellmanPlaneDilation r p.val) ∧
      bellmanGauge (bellmanPlaneDilation r p.val) ≤ 2 * r
    rw [bellmanGauge_dilation r hr]
    exact ⟨by nlinarith only [hp.1, hr], by nlinarith only [hp.2, hr]⟩
  · intro hq
    let T := bellmanDilationHomeomorph r hr
    refine ⟨T.symm q, ?_, T.apply_symm_apply q⟩
    have he : bellmanGauge q.val = r * bellmanGauge (T.symm q).val := by
      have h := bellmanGauge_dilation r hr (T.symm q).val
      change bellmanGauge (T (T.symm q)).val = _ at h
      simp_all
    constructor <;> nlinarith only [hq.1, hq.2, he, hr]

/-- Every punctured point belongs to some dyadic annulus. -/
theorem bellmanDyadicAnnulus_iUnion : (⋃ j , bellmanDyadicAnnulus j) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (bellmanGauge_pos q.val q.property)
    (by norm_num : (1 : ℝ) < 2)
  apply mem_iUnion.mpr
  refine ⟨j, (mem_bellmanDyadicAnnulus_iff j q).mpr ⟨hj.1, ?_⟩⟩
  simpa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] using hj.2.le

/-- The common cutoff has a finite strictly positive normalizing integral. -/
theorem bellman_annular_integral_pos (beta : ℝ) (mu : Measure BellmanPuncturedPlane)
    (hmu : IsBellmanRadon mu) (hn : mu ≠ 0) (hd : HasBellmanDensityDegree beta mu)
    (chi : (ℝ × ℝ) → ℝ) (hc : Continuous chi) (hcompact : HasCompactSupport chi)
    (hs : tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4})
    (hpos : ∀ q, 0 ≤ chi q) (hone : ∀ q, 1 ≤ bellmanGauge q →
      bellmanGauge q ≤ 2 → chi q = 1) :
    0 < ∫ q, chi q.val ∂mu := by
  let := hmu.1
  apply (integral_pos_iff_support_of_nonneg
    (fun q : BellmanPuncturedPlane => hpos q.val) ((hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (bellman_annular_test_compact chi hcompact hs))).mpr
  -- Nonzero homogeneous Radon measures have positive mass on the closed unit annulus.
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (by
      intro hzero
      have hj : ∀ j , mu (bellmanDyadicAnnulus j) = 0 := by
        intro j
        rw [bellmanDyadicAnnulus,
          hd _ _ _ bellmanUnitAnnulus_isCompact.measurableSet, hzero, mul_zero]
      have hz : mu univ = 0 := by
        rw [← bellmanDyadicAnnulus_iUnion]
        exact measure_iUnion_null hj
      simp_all)) (measure_mono (fun q hq => Function.mem_support.mpr (by rw [hone _ hq.1 hq.2]; norm_num)))

/-- Dividing by the proved positive annular mass gives integral one. -/
theorem bellman_annular_normalize (mu : Measure BellmanPuncturedPlane)
    (chi : (ℝ × ℝ) → ℝ) (hp : 0 < ∫ q, chi q.val ∂mu) :
    ∃ c , 0 < c ∧ ∫ q, chi q.val ∂(ENNReal.ofReal c • mu) = 1 := by
  refine ⟨(∫ q, chi q.val ∂mu)⁻¹, inv_pos.mpr hp, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), smul_eq_mul,
    inv_mul_cancel₀ hp.ne']

/-- Open thick dyadic annuli supply the finite compact-cover argument. -/
def bellmanOpenDyadicAnnulus (j : ℤ) : Set BellmanPuncturedPlane :=
  {q | 2 ^ j < bellmanGauge q.val ∧ bellmanGauge q.val < 4 * 2 ^ j}

/-- Every open thick annulus is open in the punctured topology. -/
theorem bellmanOpenDyadicAnnulus_isOpen (j : ℤ) : IsOpen (bellmanOpenDyadicAnnulus j) :=
  (isOpen_lt continuous_const (bellmanGauge_continuous.comp continuous_subtype_val)).inter
    (isOpen_lt (bellmanGauge_continuous.comp continuous_subtype_val) continuous_const)

/-- Adjacent dyadic radii differ by exactly two. -/
theorem bellman_dyadic_succ (j : ℤ) : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]

/-- Thick dyadic annuli cover the punctured plane by open sets. -/
theorem bellmanOpenDyadicAnnulus_iUnion :
    (⋃ j , bellmanOpenDyadicAnnulus j) = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow (bellmanGauge_pos q.val q.property)
    (by norm_num : (1 : ℝ) < 2)
  have he : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
    convert bellman_dyadic_succ (j - 1) using 1
    congr 1
    omega
  refine mem_iUnion.mpr ⟨j - 1, ?_⟩
  rw [bellman_dyadic_succ] at hj
  constructor <;> nlinarith only [he, hj.1, hj.2]

/-- Each thick annulus is covered by two adjacent closed source annuli. -/
theorem bellmanOpenDyadicAnnulus_subset (j : ℤ) :
    bellmanOpenDyadicAnnulus j ⊆ bellmanDyadicAnnulus j ∪ bellmanDyadicAnnulus (j + 1) := by
  intro q hq
  rcases le_or_gt (bellmanGauge q.val) (2 * 2 ^ j) with h | h
  · exact Or.inl ((mem_bellmanDyadicAnnulus_iff j q).mpr ⟨hq.1.le, h⟩)
  · apply Or.inr
    apply (mem_bellmanDyadicAnnulus_iff (j + 1) q).mpr
    rw [bellman_dyadic_succ]
    exact ⟨h.le, by linarith only [hq.2]⟩

/-- Fixed positive dilation factors are uniformly bounded over a bounded degree interval. -/
theorem bellman_degree_factor_bounded (r : ℝ) (hr : 0 < r) (a b : ℝ) :
    ∃ C : ℝ≥0, ∀ beta ∈ Icc a b, ENNReal.ofReal (r ^ (4 - beta)) ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((Real.continuous_const_rpow hr.ne').comp (continuous_const.sub continuous_id)).continuousOn
  refine ⟨⟨max 0 M, le_max_left _ _⟩, ?_⟩
  intro beta hbeta
  have hb : r ^ (4 - beta) ≤ max 0 M :=
    (hM (mem_image_of_mem _ hbeta)).trans (le_max_right _ _)
  have h := ENNReal.ofReal_le_ofReal hb
  exact h.trans_eq (ENNReal.ofReal_eq_coe_nnreal (le_max_left 0 M))

/-- Actual limits of compact tests reconstruct a positive Radon measure. -/
theorem bellman_riesz_of_test_limits {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (mu : ℕ → Measure X)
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

/-- Integration on a compact carrier is a continuous linear functional. -/
def bellmanCompactIntegral {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (mu : Measure X) [IsFiniteMeasure mu] : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({
      toFun := fun f => ∫ x, f x ∂mu
      map_add' := fun f g => integral_add
        ((BoundedContinuousFunction.mkOfCompact f).integrable mu)
        ((BoundedContinuousFunction.mkOfCompact g).integrable mu)
      map_smul' := fun c f => integral_smul c f } : C(X, ℝ) →ₗ[ℝ] ℝ)
    (mu.real univ) (fun f => by
      have hb := (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm mu
      simp_all)

/-- A test supported in a compact set has the same integral on its compact carrier. -/
theorem bellman_compact_test_integral {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (K : Set X) (hK : IsCompact K)
    (mu : Measure X) (f : C_c(X, ℝ)) (hf : tsupport f ⊆ K) :
    (∫ x : K, f x.val ∂Measure.comap Subtype.val mu) = ∫ x, f x ∂mu := by
  rw [integral_subtype_comap hK.measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))

/-- Countably many locally bounded Radon sequences have one simultaneous vague subsequence. -/
theorem bellman_radon_family_subsequence {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {iota : Type*} [Countable iota]
    (mu : iota → ℕ → Measure X) [∀ i n, IsFiniteMeasureOnCompacts (mu i n)]
    (hb : ∀ i, ∀ K , IsCompact K → ∃ C : ℝ≥0, ∀ n, mu i n K ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, ∃ nu ,
      IsFiniteMeasureOnCompacts nu ∧ Measure.InnerRegular nu ∧
      ∀ f : C_c(X, ℝ), Tendsto (fun n => ∫ x, f x ∂mu i (k n)) atTop
        (𝓝 (∫ x, f x ∂nu)) := by
  let K := CompactExhaustion.choice X
  let Y (w : iota × ℕ) := {x // x ∈ K w.2}
  let (w : iota × ℕ) :=
    isCompact_iff_compactSpace.mp (K.isCompact w.2)
  let m (n : ℕ) (w : iota × ℕ) : Measure (Y w) := Measure.comap Subtype.val (mu w.1 n)
  -- Restriction to a compact subtype has exactly the original compact mass.
  have hm (n : ℕ) (w : iota × ℕ) : m n w univ = mu w.1 n (K w.2) :=
    by
      rw [(MeasurableEmbedding.subtype_coe (CompactExhaustion.isCompact K w.2).measurableSet).comap_apply]
      simp only [image_univ, Subtype.range_coe]
  let (n : ℕ) (w : iota × ℕ) : IsFiniteMeasure (m n w) :=
    ⟨by rw [hm]; exact (K.isCompact w.2).measure_lt_top⟩
  have hbound (w : iota × ℕ) := hb w.1 (K w.2) (K.isCompact w.2)
  choose C hC using hbound
  have hmreal (n : ℕ) (w : iota × ℕ) : (m n w).real univ ≤ (C w) := by
    rw [measureReal_def, hm]
    simpa using ENNReal.toReal_mono (by simp) (hC w n)
  -- One common subsequence for every compact-exhaustion coordinate and every measure lane.
  obtain ⟨k, hk, ht⟩ : ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ i, ∃ ell : C(Y i, ℝ) →L[ℝ] ℝ,
          ∀ f , Tendsto (fun n => ∫ x, f x ∂m (k n) i) atTop (𝓝 (ell f)) := by
    let B (i : (iota × ℕ)) : Set (WeakDual ℝ C(Y i, ℝ)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((fun w => (C w)) i)
    have hb (i : (iota × ℕ)) : IsCompact (B i) := WeakDual.isCompact_closedBall 0 ((fun w => (C w)) i)
    let (i : (iota × ℕ)) := isCompact_iff_compactSpace.mp (hb i)
    let (i : (iota × ℕ)) :=
      WeakDual.metrizable_of_isCompact ℝ C(Y i, ℝ) (B i) (hb i)
    let u (n : ℕ) : ∀ i, B i := fun i =>
      ⟨StrongDual.toWeakDual (bellmanCompactIntegral (m n i)), by
        change dist (bellmanCompactIntegral (m n i)) 0 ≤ (fun w => (C w)) i
        have he : dist (bellmanCompactIntegral (m n i)) 0 =
            ‖bellmanCompactIntegral (m n i)‖ := by
          convert! dist_zero_right (bellmanCompactIntegral (m n i)) using 1
        rw [he]
        -- Local mass bounds give the corresponding dual norm bounds.
        apply ContinuousLinearMap.opNorm_le_bound _ ((fun w => (C w).property) i)
        intro f
        have hb := (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_mul_norm (m n i)
        simp at hb
        convert! hb.trans (mul_le_mul_of_nonneg_right (hmreal n i) (norm_nonneg _)) using 1⟩
    obtain ⟨ell, k, hk, ht⟩ := CompactSpace.tendsto_subseq u
    refine ⟨k, hk, ?_⟩
    intro i
    refine ⟨WeakDual.toStrongDual (ell i).val, ?_⟩
    intro f
    convert! (WeakDual.eval_continuous f).tendsto (ell i).val |>.comp (continuous_subtype_val.tendsto (ell i) |>.comp ((continuous_apply i).tendsto ell |>.comp ht)) using 1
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
  grind

/-- Multiplying both measures preserves the literal weak equation. -/
theorem IsBellmanStationaryAdjointPair.smul {mu eta : Measure BellmanPuncturedPlane}
    (h : IsBellmanStationaryAdjointPair mu eta) (c : ENNReal) :
    IsBellmanStationaryAdjointPair (c • mu) (c • eta) := by
  intro phi hphi hc hs
  rw [integral_smul_measure, integral_smul_measure, ← smul_add, h phi hphi hc hs, smul_zero]

/-- Positive finite common scaling preserves every source condition of an admissible pair. -/
theorem IsBellmanAdjointPair.smul {lam Lam beta : ℝ}
    {mu eta : Measure BellmanPuncturedPlane} (h : IsBellmanAdjointPair lam Lam beta mu eta)
    (c : ℝ) (hc : 0 < c) :
    IsBellmanAdjointPair lam Lam beta (ENNReal.ofReal c • mu) (ENNReal.ofReal c • eta) := by
  rcases h with ⟨hm, he, hn, hlo, hhi, hstat, hdm, hde⟩
  refine ⟨hm.smul _ ENNReal.ofReal_ne_top, he.smul _ ENNReal.ofReal_ne_top, ?_, ?_, ?_,
    hstat.smul _, hdm.smul _, hde.smul _⟩
  · have hcn : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
    rcases hn with hn | hn
    · exact Or.inl (fun hz => hn ((Measure.ennreal_smul_eq_zero.mp hz).resolve_left hcn))
    · exact Or.inr (fun hz => hn ((Measure.ennreal_smul_eq_zero.mp hz).resolve_left hcn))
  · simpa only [smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal c) hlo
  · simpa only [smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal c) hhi

/-- Constant scalar multiplication preserves vague convergence. -/
theorem IsBellmanVagueLimit.smul {mu : ℕ → Measure BellmanPuncturedPlane}
    {nu : Measure BellmanPuncturedPlane} (h : IsBellmanVagueLimit mu nu) (c : ENNReal) :
    IsBellmanVagueLimit (fun n => c • mu n) (c • nu) := by
  intro f hf hfc
  simp only [integral_smul_measure]
  exact (h f hf hfc).const_smul c.toReal

/-- Inner regularity upgrades positive compact-test order to actual measure order. -/
theorem bellman_measure_le_of_positive_tests {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] (mu nu : Measure X)
    [IsFiniteMeasureOnCompacts mu] [IsFiniteMeasureOnCompacts nu]
    [mu.InnerRegular] [nu.OuterRegular]
    (ht : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂mu ≤ ∫ x, f x ∂nu) :
    mu ≤ nu := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [hE.measure_eq_iSup_isCompact mu]
  -- Nonnegative compact tests control the mass of every compact subset.
  exact iSup_le fun K => iSup_le fun hKE => iSup_le fun hK => ((by
      refine ENNReal.le_of_forall_pos_le_add fun eps heps hnu => ?_
      have hmuK : mu K ≠ ⊤ := hK.measure_lt_top.ne
      obtain ⟨V, hKV, hV, hmass⟩ :=
        exists_isOpen_le_add K nu (ne_of_gt (ENNReal.coe_lt_coe.mpr heps))
      suffices mu.real K ≤ nu.real K + eps by
        rwa [← ENNReal.toReal_le_toReal, ENNReal.toReal_add]
        all_goals finiteness
      have hVfinite := hmass.trans_lt (by finiteness)
      obtain ⟨f, hfone, hfc, hfs, hf01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
      let g : C_c(X, ℝ) := ⟨f, hfc⟩
      have hgK (x : X) : K.indicator 1 x ≤ g x := by
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, Pi.one_apply]
          change 1 ≤ f x
          have he := hfone hx
          simp_all
        · simp [indicator_of_notMem hx]; exact (hf01 x).1
      have hgV (x : X) : g x ≤ V.indicator 1 x := by
        by_cases hx : x ∈ tsupport g
        · simp [indicator_of_mem (hfs hx), Pi.one_apply]; exact (hf01 x).2
        · rw [image_eq_zero_of_notMem_tsupport hx]
          exact indicator_nonneg (fun _ _ => zero_le_one) x
      calc mu.real K = ∫ x, K.indicator 1 x ∂mu :=
            (integral_indicator_one hK.measurableSet).symm
        _ ≤ _ := integral_mono
          ((continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet)
          g.integrable hgK
        _ ≤ _ := ht g (fun x => (hf01 x).1)
        _ ≤ ∫ x, V.indicator 1 x ∂nu := integral_mono g.integrable
          (IntegrableOn.integrable_indicator integrableOn_const hV.measurableSet) hgV
        _ ≤ nu.real K + eps := by
          rw [integral_indicator_one hV.measurableSet]
          have hh := ENNReal.toReal_mono (by finiteness) hmass
          rwa [ENNReal.toReal_add hnu.ne ENNReal.coe_ne_top, ENNReal.coe_toReal] at hh : mu K ≤ nu K)).trans (measure_mono hKE)

/-- Positive compact tests transfer an ordered sequence to ordered Radon limits. -/
theorem bellman_vague_limit_le (mu eta : ℕ → Measure BellmanPuncturedPlane)
    (muInf etaInf : Measure BellmanPuncturedPlane)
    (he : ∀ n, IsFiniteMeasureOnCompacts (eta n))
    (hmInf : IsBellmanRadon muInf) (heInf : IsBellmanRadon etaInf)
    (hmv : IsBellmanVagueLimit mu muInf) (hev : IsBellmanVagueLimit eta etaInf)
    (hle : ∀ n, mu n ≤ eta n) : muInf ≤ etaInf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let := hmInf.1
  let := hmInf.2
  let := heInf.1
  let (n : ℕ) : IsFiniteMeasureOnCompacts (eta n) := he n
  apply bellman_measure_le_of_positive_tests
  intro f hf
  exact le_of_tendsto_of_tendsto' (hmv f f.continuous f.hasCompactSupport)
    (hev f f.continuous f.hasCompactSupport) (fun n => integral_mono_measure (hle n)
      (Eventually.of_forall hf) f.integrable)

/-- The pushforward characterization recovers the exact density-degree formula. -/
theorem bellman_degree_of_map_dilation (beta : ℝ) (mu : Measure BellmanPuncturedPlane)
    (hm : ∀ r , ∀ hr ,
      Measure.map (bellmanDilation r hr) mu = ENNReal.ofReal (r ^ (beta - 4)) • mu) :
    HasBellmanDensityDegree beta mu := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have h := congrArg (fun nu => nu (D '' E)) (hm r hr)
  change (Measure.map D mu) (D '' E) = _ at h
  rw [Measure.map_apply D.measurable (D.measurableEmbedding.measurableSet_image.mpr hE),
    D.injective.preimage_image, Measure.smul_apply, smul_eq_mul] at h
  have hc : ENNReal.ofReal (r ^ (4 - beta)) * ENNReal.ofReal (r ^ (beta - 4)) = 1 := by
    rw [mul_comm]
    exact bellmanRadial_degreeFactors_cancel beta r hr
  calc mu (bellmanDilation r hr '' E) = 1 * mu (D '' E) := (one_mul _).symm
    _ = ENNReal.ofReal (r ^ (4 - beta)) *
        (ENNReal.ofReal (r ^ (beta - 4)) * mu (D '' E)) := by rw [← mul_assoc, hc]
    _ = ENNReal.ofReal (r ^ (4 - beta)) * mu E := by grind

/-- Vague limits of boundedly homogeneous measures retain the limiting density degree. -/
theorem bellman_vague_limit_degree (beta : ℕ → ℝ) (betaInf : ℝ)
    (mu : ℕ → Measure BellmanPuncturedPlane) (muInf : Measure BellmanPuncturedPlane)
    (hbeta : Tendsto beta atTop (𝓝 betaInf))
    (hd : ∀ n, HasBellmanDensityDegree (beta n) (mu n))
    (hrad : IsBellmanRadon muInf) (hv : IsBellmanVagueLimit mu muInf) :
    HasBellmanDensityDegree betaInf muInf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let := hrad.1
  apply bellman_degree_of_map_dilation
  intro r hr
  let D := bellmanDilationHomeomorph r hr
  let c := ENNReal.ofReal (r ^ (betaInf - 4))
  let : Measure.Regular (Measure.map D muInf) := Measure.Regular.map D
  let : IsFiniteMeasureOnCompacts (c • muInf) :=
    IsFiniteMeasureOnCompacts.smul muInf ENNReal.ofReal_ne_top
  change Measure.map D muInf = c • muInf
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [D.measurableEmbedding.integral_map, integral_smul_measure]
  have hright := ((Real.continuous_const_rpow hr.ne').continuousAt.tendsto.comp
      (hbeta.sub_const 4)).mul (hv f f.continuous f.hasCompactSupport)
  have he (n : ℕ) : (∫ q, f (D q) ∂mu n) = r ^ (beta n - 4) * ∫ q, f q ∂mu n := by
    have hm := (hd n).map_dilation r hr
    change Measure.map D (mu n) = ENNReal.ofReal (r ^ (beta n - 4)) • mu n at hm
    rw [← D.measurableEmbedding.integral_map, hm, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
  exact tendsto_nhds_unique (hv (fun q => f (D q)) (f.continuous.comp D.continuous)
    (f.hasCompactSupport.comp_homeomorph D)) (by grind)

/-- A fixed compact normalization survives the limit and prevents a zero adjoint pair. -/
theorem bellman_vague_limit_pair (R betaInf : ℝ) (beta : ℕ → ℝ) (mu eta : ℕ → Measure BellmanPuncturedPlane) (muInf etaInf : Measure BellmanPuncturedPlane) (hbeta : Tendsto beta atTop (𝓝 betaInf)) (hp : ∀ n, IsBellmanAdjointPair 1 R (beta n) (mu n) (eta n)) (hmInf : IsBellmanRadon muInf) (heInf : IsBellmanRadon etaInf) (hmv : IsBellmanVagueLimit mu muInf) (hev : IsBellmanVagueLimit eta etaInf) (chi : (ℝ × ℝ) → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ {q | q ≠ (0, 0)}) (hone : ∀ n, ∫ q, chi q.val ∂mu n = 1):
    IsBellmanAdjointPair 1 R betaInf muInf etaInf := by
  have ht := hmv (fun q => chi q.val) (hchi.comp continuous_subtype_val)
    (bellman_test_compact_subtype hc hs)
  have hn : (∫ q, chi q.val ∂muInf) = 1 := by
    simp_all
  have hnonzero : muInf ≠ 0 := by
    aesop
  have hlo := bellman_vague_limit_le mu eta muInf etaInf
    (fun n => (hp n).2.1.1) hmInf heInf hmv hev
    (fun n => by simpa using (hp n).2.2.2.1)
  -- The actual stationary identity passes to the common vague limit.
  have bellman_vague_limit_stationary : IsBellmanStationaryAdjointPair muInf etaInf := by
    intro phi hphi hc hs
    -- The source transport and diffusion tests are continuous and compact on the carrier.
    obtain ⟨⟨hl, hlc⟩, ⟨hr, hrc⟩⟩ : (Continuous (fun q : BellmanPuncturedPlane =>
          q.val.2 * fderiv ℝ phi q.val (1, 0)) ∧
          HasCompactSupport (fun q : BellmanPuncturedPlane =>
            q.val.2 * fderiv ℝ phi q.val (1, 0))) ∧
        (Continuous (fun q : BellmanPuncturedPlane =>
          fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1)) ∧
          HasCompactSupport (fun q : BellmanPuncturedPlane =>
            fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q.val (0, 1))) := by
      have hl := bellman_contDiff_direction hphi (1, 0)
      have hv := bellman_contDiff_direction hphi (0, 1)
      have hr := bellman_contDiff_direction hv (0, 1)
      have hls : tsupport (fun q : ℝ × ℝ => q.2 * fderiv ℝ phi q (1, 0)) ⊆ tsupport phi :=
        tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ (1, 0))
      have hrs : tsupport (fun q : ℝ × ℝ =>
          fderiv ℝ (fun z => fderiv ℝ phi z (0, 1)) q (0, 1)) ⊆ tsupport phi :=
        (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
          (tsupport_fderiv_apply_subset ℝ (0, 1))
      exact ⟨⟨(continuous_snd.mul hl.continuous).comp continuous_subtype_val,
          bellman_test_compact_subtype (hc.of_isClosed_subset (isClosed_tsupport _) hls)
            (hls.trans hs)⟩,
        ⟨hr.continuous.comp continuous_subtype_val,
          bellman_test_compact_subtype (hc.of_isClosed_subset (isClosed_tsupport _) hrs)
            (hrs.trans hs)⟩⟩
    have ht := (hmv _ hl hlc).add (hev _ hr hrc)
    rw [funext (fun n => (fun n => (hp n).2.2.2.2.2.1) n phi hphi hc hs)] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  exact ⟨hmInf, heInf, Or.inl hnonzero, by
    simp_all, bellman_vague_limit_le eta
    (fun n => ENNReal.ofReal R • mu n) etaInf (ENNReal.ofReal R • muInf)
    (fun n => ((hp n).1.smul _ ENNReal.ofReal_ne_top).1)
    heInf (hmInf.smul _ ENNReal.ofReal_ne_top) hev (hmv.smul _) (fun n => (hp n).2.2.2.2.1), bellman_vague_limit_stationary, bellman_vague_limit_degree beta betaInf mu muInf hbeta
    (fun n => (hp n).2.2.2.2.2.2.1) hmInf hmv, bellman_vague_limit_degree beta betaInf eta etaInf hbeta
    (fun n => (hp n).2.2.2.2.2.2.2) heInf hev⟩

/-- The normalized homogeneous adjoint exponent lies in the source's half-open interval. -/
theorem bellmanAdjointExponent_range (R : ℝ) (hR : 1 ≤ R) :
    2 ≤ bellmanAdjointExponent R ∧ bellmanAdjointExponent R < 3 :=
  ⟨bellmanAdjointExponent_two_le R hR, (by
      have hlu := (bellmanAdjointExponent_characterization R hR).1
      by_contra hlt
      have hex (n : ℕ) : ∃ b ∈ bellmanAdmissibleDegrees R,
          3 - 1 / (n + 1) < b ∧ b ≤ 3 := by
        have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
        simpa only [(le_antisymm (hlu.2 (fun b hb => (admissible_degree_lt_three R hR b hb).le)) (le_of_not_gt hlt))] using hlu.exists_between (by linarith)
      choose beta hb hlo hhi using hex
      have hpairs (n : ℕ) :=
        (mem_bellmanAdmissibleDegrees_iff R (beta n)).mp (hb n)
      choose mu eta hp using hpairs
      have hbeta : Tendsto beta atTop (𝓝 3) := by
        have ht : Tendsto (fun n : ℕ => 3 - 1 / ((n : ℝ) + 1)) atTop (𝓝 3) := by
          simpa using (tendsto_const_nhds ).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
          (fun n => (hlo n).le) hhi
      have hbounded : ∃ a b , ∀ n, a ≤ beta n ∧ beta n ≤ b := by
        refine ⟨2, 3, fun n => ⟨?_, hhi n⟩⟩
        have hd : 1 ≤ (n : ℝ) + 1 := by linarith
        have hi := (div_le_one (by positivity)).mpr hd
        grind
      -- Bounded-degree homogeneous pairs have annular normalization and a simultaneous Radon limit.
      obtain ⟨chi, hchi, hc, hs, _, _, _, c, hcp, hcn, k, hk,
        muInf, etaInf, hmInf, heInf, hmv, hev⟩ : ∃ chi , ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
              tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
              (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
              (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
              (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) ∧
              ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
                (∀ n, ∫ q, chi q.val ∂(ENNReal.ofReal (c n) • mu n) = 1) ∧
                ∃ k , StrictMono k ∧ ∃ muinf etainf ,
                  IsBellmanRadon muinf ∧ IsBellmanRadon etainf ∧
                  IsBellmanVagueLimit (fun n => ENNReal.ofReal (c (k n)) • mu (k n)) muinf ∧
                  IsBellmanVagueLimit (fun n => ENNReal.ofReal (c (k n)) • eta (k n)) etainf := by
          -- A fixed radial cutoff normalizes every pair and uniformly controls every compact.
          obtain ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, hbound⟩ : ∃ chi , ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
                  tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
                  (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
                  (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
                  (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) ∧
                  ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
                    (∀ n, ∫ q, chi q.val ∂(ENNReal.ofReal (c n) • mu n) = 1) ∧
                    ∀ K : Set BellmanPuncturedPlane, IsCompact K → ∃ C : ℝ≥0,
                      ∀ n, (ENNReal.ofReal (c n) • mu n) K ≤ C ∧
                        (ENNReal.ofReal (c n) • eta n) K ≤ C := by
              -- One smooth radial cutoff equals one on the unit annulus and avoids the origin.
              obtain ⟨chi, hchi, hc, hs, hr, hone, hrad⟩ : ∃ chi , ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧
                    tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4} ∧
                    (∀ q, 0 ≤ chi q ∧ chi q ≤ 1) ∧
                    (∀ q, 1 ≤ bellmanGauge q → bellmanGauge q ≤ 2 → chi q = 1) ∧
                    (∃ chi0 : ℝ → ℝ, ∀ q, chi q = chi0 (bellmanGauge q)) := by
                obtain ⟨psi, hp, _hpc, hps, hpr, hp1⟩ := exists_smooth_cutoff
                  (C := Icc (1 : ℝ) 64) (V := Ioo (1 / 64 : ℝ) 4096) isCompact_Icc isOpen_Ioo
                  (by grind)
                let chi := psi ∘ bellmanGaugePower
                have hs : tsupport chi ⊆ bellmanGaugePower ⁻¹' tsupport psi :=
                  fun _ hq => tsupport_comp_subset_preimage psi bellmanGaugePower_continuous hq
                have hbounded : tsupport chi ⊆ {q | bellmanGaugePower q ≤ 4096} := by
                  grind
                -- The polynomial gauge is smooth on the whole ambient plane.
                refine ⟨chi, hp.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 6)), (bellmanGaugePower_sublevel_isCompact 4096 (by norm_num)).of_isClosed_subset
                    (isClosed_tsupport chi) hbounded, ?_,
                  fun q => hpr _, ?_, ?_⟩
                · intro q hq
                  have he := bellmanGauge_pow_six q
                  constructor
                  · by_contra h
                    have hx := pow_le_pow_left₀ (bellmanGauge_nonneg q) (le_of_not_gt h) 6
                    grind
                  · exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) (by
                      grind)
                · intro q hq1 hq2
                  apply hp1
                  have hl := pow_le_pow_left₀ (by norm_num) hq1 6
                  have hu := pow_le_pow_left₀ (bellmanGauge_nonneg q) hq2 6
                  rw [bellmanGauge_pow_six] at hl hu
                  grind
                · exact ⟨fun r => psi (r ^ 6), fun q => by
                    change psi (bellmanGaugePower q) = psi (bellmanGauge q ^ 6)
                    rw [bellmanGauge_pow_six]⟩
              have hpos (n : ℕ) :=
                bellman_annular_integral_pos _ _ (hp n).1 (hp n).left_ne_zero
                  (hp n).2.2.2.2.2.2.1 chi hchi.continuous hc hs (fun q => (hr q).1) hone
              have hn (n : ℕ) := bellman_annular_normalize (mu n) chi (hpos n)
              choose c hcp hcn using hn
              let nu (n : ℕ) := ENNReal.ofReal (c n) • mu n
              have hradnu (n : ℕ) : IsBellmanRadon (nu n) :=
                (hp n).1.smul _ ENNReal.ofReal_ne_top
              let (n : ℕ) := (hradnu n).1
              have hdeg (n : ℕ) : HasBellmanDensityDegree (beta n) (nu n) :=
                (hp n).2.2.2.2.2.2.1.smul _
              have hunit (n : ℕ) : nu n bellmanUnitAnnulus ≤ 1 := by
                have hi : Integrable (fun q : BellmanPuncturedPlane => chi q.val) (nu n) :=
                  (hchi.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
                    (bellman_annular_test_compact chi hc hs)
                have h := hi.measure_le_integral (Filter.Eventually.of_forall
                  (fun q : BellmanPuncturedPlane => (hr q.val).1))
                  (s := bellmanUnitAnnulus) (fun q hq => by rw [hone _ hq.1 hq.2])
                rw [hcn n, ENNReal.ofReal_one] at h
                exact h
              refine ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, ?_⟩
              intro K hK
              -- Bounded homogeneous degrees and a common annular mass bound control every compact.
              obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ n, nu n K ≤ C := by
                obtain ⟨a, b, hbounded⟩ := hbounded
                have hf (j : ℤ) := bellman_degree_factor_bounded (2 ^ j)
                  (zpow_pos (by norm_num) j) a b
                choose C hC using hf
                have hclosed (n : ℕ) (j : ℤ) : nu n (bellmanDyadicAnnulus j) ≤ C j := by
                  rw [bellmanDyadicAnnulus, hdeg n _ _ _ bellmanUnitAnnulus_isCompact.measurableSet]
                  calc ENNReal.ofReal ((2 ^ j) ^ (4 - beta n)) * nu n bellmanUnitAnnulus
                      ≤ ENNReal.ofReal ((2 ^ j) ^ (4 - beta n)) * 1 := mul_le_mul_right (hunit n) _
                    _ ≤ C j := by grind
                have hopen (n : ℕ) (j : ℤ) :=
                  (measure_mono (bellmanOpenDyadicAnnulus_subset j)).trans
                    ((measure_union_le _ _).trans (add_le_add (hclosed n j) (hclosed n (j + 1))))
                obtain ⟨s, hs⟩ := hK.elim_finite_subcover bellmanOpenDyadicAnnulus
                  bellmanOpenDyadicAnnulus_isOpen (by rw [bellmanOpenDyadicAnnulus_iUnion]; exact subset_univ K)
                refine ⟨∑ j ∈ s, (C j + C (j + 1)), ?_⟩
                intro n
                calc nu n K ≤ nu n (⋃ j ∈ s, bellmanOpenDyadicAnnulus j) := measure_mono hs
                  _ ≤ _ := measure_biUnion_finset_le _ _
                  _ ≤ _ := Finset.sum_le_sum (fun j _ => hopen n j)
                  _ = _ := by simp
              let M : ℝ≥0 := ⟨R, zero_le_one.trans hR⟩
              refine ⟨C + M * C, ?_⟩
              intro n
              have hm : nu n K ≤ (C : ℝ≥0∞) + M * C :=
                (hC n).trans (le_add_right le_rfl)
              have hh := smul_le_smul_left (ENNReal.ofReal (c n)) (hp n).2.2.2.2.1
              have he : (ENNReal.ofReal (c n) • eta n) ≤ ENNReal.ofReal R • nu n := by
                simpa only [nu, smul_smul, mul_comm] using hh
              have heK := Measure.le_iff.mp he K hK.measurableSet
              rw [Measure.smul_apply, smul_eq_mul] at heK
              have heM :=
                ENNReal.ofReal_eq_coe_nnreal (zero_le_one.trans hR)
              rw [heM] at heK
              constructor
              · simpa only [ENNReal.coe_add, ENNReal.coe_mul] using hm
              · calc (ENNReal.ofReal (c n) • eta n) K ≤ M * nu n K := heK
                  _ ≤ M * C := mul_le_mul_right (hC n) _
                  _ ≤ C + M * C := le_add_left le_rfl
                  _ = _ := by simp
          -- Uniform bounds on each compact give one common Radon subsequence for two measure lanes.
          obtain ⟨k, hk, muinf, etainf, hmf, hef, hmt, het⟩ : ∃ k , StrictMono k ∧ ∃ muinf etainf ,
                  IsBellmanRadon muinf ∧ IsBellmanRadon etainf ∧
                  IsBellmanVagueLimit (fun n => (fun n => ENNReal.ofReal (c n) • mu n) (k n)) muinf ∧
                  IsBellmanVagueLimit (fun n => (fun n => ENNReal.ofReal (c n) • eta n) (k n)) etainf := by
              let : LocallyCompactSpace BellmanPuncturedPlane :=
                isOpen_compl_singleton.locallyCompactSpace
              let m (b : Bool) (n : ℕ) := if b then (fun n => ENNReal.ofReal (c n) • eta n) n else (fun n => ENNReal.ofReal (c n) • mu n) n
              let (b : Bool) (n : ℕ) : IsFiniteMeasureOnCompacts (m b n) := by
                cases b
                · exact ((fun n => IsBellmanRadon.smul (hp n).left (ENNReal.ofReal (c n)) ENNReal.ofReal_ne_top) n).1
                · exact ((fun n => IsBellmanRadon.smul (hp n).right.left (ENNReal.ofReal (c n)) ENNReal.ofReal_ne_top) n).1
              have hbound (b : Bool) (K : Set BellmanPuncturedPlane) (hK : IsCompact K) :
                  ∃ C : ℝ≥0, ∀ n, m b n K ≤ C := by
                obtain ⟨C, hC⟩ := hbound K hK
                refine ⟨C, ?_⟩
                grind
              obtain ⟨k, hk, ht⟩ := bellman_radon_family_subsequence m hbound
              obtain ⟨muinf, hmf, hmr, hmt⟩ := ht false
              obtain ⟨etainf, hef, her, het⟩ := ht true
              refine ⟨k, hk, muinf, etainf, ⟨hmf, hmr⟩, ⟨hef, her⟩, ?_, ?_⟩
              · intro f hf hfc
                exact hmt ⟨⟨f, hf⟩, hfc⟩
              · intro f hf hfc
                exact het ⟨⟨f, hf⟩, hfc⟩
          exact ⟨chi, hchi, hc, hs, hr, hone, hrad, c, hcp, hcn, k, hk,
            muinf, etainf, hmf, hef, hmt, het⟩
      have hs0 : tsupport chi ⊆ {q | q ≠ (0, 0)} := by
        intro q hq hz
        have hg := (hs hq).1
        rw [hz] at hg
        norm_num [bellmanGauge, bellmanGaugePower] at hg
      exact (lt_irrefl 3) (admissible_degree_lt_three R hR 3 ((mem_bellmanAdmissibleDegrees_iff R 3).mpr ⟨muInf, etaInf, (bellman_vague_limit_pair R 3 (fun n => beta (k n))
        (fun n => ENNReal.ofReal (c (k n)) • mu (k n))
        (fun n => ENNReal.ofReal (c (k n)) • eta (k n)) muInf etaInf
        (hbeta.comp hk.tendsto_atTop)
        (fun n => (hp (k n)).smul (c (k n)) (hcp (k n)))
        hmInf heInf hmv hev chi hchi.continuous hc hs0 (fun n => hcn (k n)))⟩)))⟩

end KineticAleksandrovChallenge
