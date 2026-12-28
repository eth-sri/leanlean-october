module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Foundation.BellmanMeasureTriangleSwap
public import HypoellipticAleksandrov.Bellman.AutonomousOperatorAdd
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import HypoellipticAleksandrov.Bellman.BellmanLogRadialHaar
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators CompactlySupported NNReal

namespace KineticAleksandrovChallenge

/-- The continuous operator image is a linear map from the actual homogeneous space. -/
def bellmanImageLinearMap (alpha lam Lam : ℝ) :
    bellmanHomogeneousSpace alpha →ₗ[ℝ] C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) where
  toFun phi := bellmanImage lam Lam phi.val phi.property
  map_add' phi psi := by
    ext w
    change bellmanOperator w.2.val (phi.val + psi.val) w.1.val =
      bellmanOperator w.2.val phi.val w.1.val + bellmanOperator w.2.val psi.val w.1.val
    unfold bellmanOperator bellmanDx
    -- The second velocity derivative respects addition on the punctured carrier.
    have bellmanDvv_add : bellmanDvv ((↑phi) + (↑psi)) (↑w.1) = bellmanDvv (↑phi) (↑w.1) + bellmanDvv (↑psi) (↑w.1) := by
      have he : bellmanDv ((↑phi) + (↑psi)) =ᶠ[𝓝 (↑w.1)] bellmanDv (↑phi) + bellmanDv (↑psi) := by
        filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds w.1.ne_zero] with z hz
        exact bellman_directional_add phi.property psi.property z hz (0, 1)
      have hfq := ((phi.property.directional_contDiffOn (0, 1)).contDiffAt
        (bellmanPuncturedSet_isOpen.mem_nhds w.1.ne_zero)).differentiableAt (by norm_num)
      have hgq := ((psi.property.directional_contDiffOn (0, 1)).contDiffAt
        (bellmanPuncturedSet_isOpen.mem_nhds w.1.ne_zero)).differentiableAt (by norm_num)
      change DifferentiableAt ℝ (bellmanDv (↑phi)) (↑w.1) at hfq
      change DifferentiableAt ℝ (bellmanDv (↑psi)) (↑w.1) at hgq
      unfold bellmanDvv
      rw [he.fderiv_eq, fderiv_add hfq hgq, add_apply]
    rw [bellman_directional_add phi.property psi.property _ w.1.ne_zero,
      bellmanDvv_add]
    ring
  map_smul' c phi := by
    ext w
    change bellmanOperator w.2.val (c • phi.val) w.1.val =
      c * bellmanOperator w.2.val phi.val w.1.val
    unfold bellmanOperator bellmanDx
    rw [fderiv_const_smul_field, bellmanDvv_smul]
    simp
    ring

/-- The literal image subspace in the source's uniform function space. -/
def bellmanImageSpace (alpha lam Lam : ℝ) :
    Submodule ℝ C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) :=
  (bellmanImageLinearMap alpha lam Lam).range

/-- Strict positivity is open in the uniform topology on a compact domain. -/
theorem bellmanPositiveCone_isOpen {X : Type*} [TopologicalSpace X] [CompactSpace X] : IsOpen (bellmanPositiveCone (X := X)) := by
  simpa [bellmanPositiveCone, mapsTo_univ_iff] using
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi

/-- A continuous subspace avoiding strict positivity has an annihilating probability. -/
theorem exists_bellman_subspace_probability {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (S : Submodule ℝ C(X, ℝ))
    (hno : Disjoint (bellmanPositiveCone (X := X)) S) :
    ∃ mu : Measure X, IsProbabilityMeasure mu ∧
      ∀ f ∈ S, ∫ x, f x ∂mu = 0 := by
  -- A subspace avoiding strict positivity has a normalized positive continuous separator.
  obtain ⟨L, h1, hpos, hS⟩ : ∃ L : C(X, ℝ) →L[ℝ] ℝ,
        L 1 = 1 ∧ (∀ f , (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧
        ∀ f ∈ S, L f = 0 := by
    have hd :=
      hno.closure_right bellmanPositiveCone_isOpen
    -- The strictly positive cone is convex.
    obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_open (by
        intro f hf g hg a b ha hb hab x
        change 0 < a * f x + b * g x
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith only [hab]
          simpa only [zero_mul, zero_add, hb', one_mul] using hg x
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hf x)) (mul_nonneg hb (hg x).le))
      bellmanPositiveCone_isOpen S.topologicalClosure.convex hd
    have hu0 : u ≤ 0 := by simpa using hu 0 S.topologicalClosure.zero_mem
    have hz : ∀ f ∈ S.topologicalClosure, l f = 0 := by
      intro f hf
      by_contra hn
      have hc := hu (((u - 1) / l f) • f) (S.topologicalClosure.smul_mem _ hf)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hc
      linarith only [hc]
    let g := -l
    have hgp : ∀ f ∈ bellmanPositiveCone, 0 < g f := by
      intro f hf
      change 0 < -l f
      linarith only [hl f hf, hu0]
    have hg1 := hgp 1 (fun _ => zero_lt_one)
    have hgn : ∀ f , (∀ x, 0 ≤ f x) → 0 ≤ g f := by
      intro f hf
      by_contra hn
      have hneg := lt_of_not_ge hn
      let c := (g 1 + 1) / (-g f)
      have hc : 0 < c := div_pos (by linarith only [hg1]) (neg_pos.mpr hneg)
      have hp : 1 + c • f ∈ bellmanPositiveCone := by
        intro x
        exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (hf x))
      have h := hgp (1 + c • f) hp
      rw [map_add, map_smul, smul_eq_mul] at h
      have he : c * g f = -(g 1 + 1) := by
        dsimp [c]
        field_simp [hneg.ne]
      rw [he] at h
      linarith only [h]
    refine ⟨(g 1)⁻¹ • g, ?_, ?_, ?_⟩
    · simp only [smul_apply, smul_eq_mul, inv_mul_cancel₀ hg1.ne']
    · intro f hf
      exact mul_nonneg (inv_nonneg.mpr hg1.le) (hgn f hf)
    · intro f hf
      have he := hz f (S.le_topologicalClosure hf)
      simp only [smul_apply, smul_eq_mul, g, neg_apply, he, neg_zero, mul_zero]
  -- A normalized positive continuous functional has a probability representing it.
  obtain ⟨mu, hmu, ht⟩ : ∃ mu : Measure X, IsProbabilityMeasure mu ∧
        ∀ f , ∫ x, f x ∂mu = L f := by
    let ell : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f => L f.toContinuousMap
        map_add' := fun f g => map_add L _ _
        map_smul' := fun c f => map_smul L _ _
        monotone' := fun f g hfg => by
          have hp := hpos (g.toContinuousMap - f.toContinuousMap)
            (fun x => sub_nonneg.mpr (hfg x))
          simp_all }
    let mu := RealRMK.rieszMeasure ell
    have ht (f : C(X, ℝ)) : ∫ x, f x ∂mu = L f := by
      let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
      exact RealRMK.integral_rieszMeasure ell fc
    have hmass : mu.real univ = 1 := by
      simpa using (ht 1).trans h1
    exact ⟨mu, isProbabilityMeasure_iff_real.mpr hmass, ht⟩
  grind

/-- Membership in the image means exactly that a C² homogeneous witness produces it. -/
theorem mem_bellmanImageSpace_iff (alpha lam Lam : ℝ)
    (f : C(BellmanSphere × BellmanCoefficient lam Lam, ℝ)) :
    f ∈ bellmanImageSpace alpha lam Lam ↔
      ∃ phi , ∃ h : IsBellmanHomogeneous alpha phi,
        bellmanImage lam Lam phi h = f := by
  constructor
  · rintro ⟨phi, hphi⟩
    aesop
  tauto

/-- Failure of a strictly positive homogeneous image gives one annihilating probability. -/
theorem exists_annihilating_bellman_probability (lam Lam alpha : ℝ) (hno : ¬ ∃ phi : (ℝ × ℝ) → ℝ, IsBellmanHomogeneous alpha phi ∧
      ∀ z : BellmanSphere, ∀ b : BellmanCoefficient lam Lam,
        0 < bellmanOperator b.val phi z.val):
    ∃ pi : Measure (BellmanSphere × BellmanCoefficient lam Lam),
      IsProbabilityMeasure pi ∧
      ∀ phi : (ℝ × ℝ) → ℝ, IsBellmanHomogeneous alpha phi →
        (∫ w, bellmanOperator w.2.val phi w.1.val ∂pi) = 0 := by
  have hd : Disjoint bellmanPositiveCone
      (bellmanImageSpace alpha lam Lam : Set C(BellmanSphere × BellmanCoefficient lam Lam, ℝ)) := by
    refine disjoint_left.mpr ?_
    intro f hf hS
    obtain ⟨phi, hphi, he⟩ := (mem_bellmanImageSpace_iff alpha lam Lam f).mp hS
    apply hno
    refine ⟨phi, hphi, ?_⟩
    intro z b
    have h := hf (z, b)
    rw [← he] at h
    exact h
  obtain ⟨pi, hpi, ht⟩ := exists_bellman_subspace_probability
    (bellmanImageSpace alpha lam Lam) hd
  refine ⟨pi, hpi, ?_⟩
  intro phi hphi
  exact ht (bellmanImage lam Lam phi hphi)
    ((mem_bellmanImageSpace_iff alpha lam Lam _).mpr ⟨phi, hphi, rfl⟩)

/-- Position rescaling as an actual continuous linear equivalence of the product plane. -/
def bellmanPositionEquiv (s : ℝ) (hs : 0 < s) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun q := (s * q.1, q.2)
  invFun q := (s⁻¹ * q.1, q.2)
  map_add' q z := by ext <;> simp [mul_add]
  map_smul' c q := by ext <;> simp [mul_left_comm]
  left_inv q := by ext <;> simp [hs.ne']
  right_inv q := by ext <;> simp [hs.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Position rescaling preserves the punctured plane. -/
theorem bellmanPositionEquiv_ne_zero (s : ℝ) (hs : 0 < s) (q : BellmanPuncturedPlane) :
    bellmanPositionEquiv s hs q.val ≠ (0, 0) := by
  intro h
  apply q.property
  have hv := congrArg Prod.snd h
  exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hs.ne') hv

/-- The position rescaling is a homeomorphism of the literal punctured carrier. -/
def bellmanPositionHomeomorph (s : ℝ) (hs : 0 < s) :
    BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun q := ⟨bellmanPositionEquiv s hs q.val, bellmanPositionEquiv_ne_zero s hs q⟩
  invFun q := ⟨bellmanPositionEquiv s⁻¹ (inv_pos.mpr hs) q.val,
    bellmanPositionEquiv_ne_zero s⁻¹ (inv_pos.mpr hs) q⟩
  left_inv q := by
    apply Subtype.ext
    change (s⁻¹ * (s * q.val.1), q.val.2) = q.val
    simp [hs.ne']
  right_inv q := by
    apply Subtype.ext
    change (s * (s⁻¹ * q.val.1), q.val.2) = q.val
    simp [hs.ne']
  continuous_toFun := by
    exact ((bellmanPositionEquiv s hs).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((bellmanPositionEquiv s⁻¹ (inv_pos.mpr hs)).continuous.comp
      continuous_subtype_val).subtype_mk _

/-- A homeomorphism preserves the literal Radon conditions used for Bellman pairs. -/
theorem IsBellmanRadon.map_homeomorph {μ : Measure BellmanPuncturedPlane}
    (hμ : IsBellmanRadon μ) (T : BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane) :
    IsBellmanRadon (Measure.map T μ) := by
  let := hμ.1
  let := hμ.2
  refine ⟨?_, Measure.InnerRegular.map T⟩
  constructor
  intro K hK
  rw [Measure.map_apply T.measurable hK.measurableSet]
  have he : T ⁻¹' K = T.symm '' K := by
    ext q
    constructor
    · intro hq
      exact ⟨T q, hq, T.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      simp_all
  rw [he]
  exact (hK.image T.symm.continuous).measure_lt_top

/-- Position rescaling preserves every density degree without changing its exponent. -/
theorem HasBellmanDensityDegree.map_position {β : ℝ}
    {μ : Measure BellmanPuncturedPlane} (hμ : HasBellmanDensityDegree β μ)
    (s : ℝ) (hs : 0 < s) :
    HasBellmanDensityDegree β (Measure.map (bellmanPositionHomeomorph s hs) μ) := by
  intro r hr E hE
  let T := bellmanPositionHomeomorph s hs
  let D := bellmanDilationHomeomorph r hr
  -- Position rescaling commutes with every kinetic dilation.
  have hcomm (q : BellmanPuncturedPlane) : T (D q) = D (T q) :=
    by
      apply Subtype.ext
      change (s * (r ^ 3 * q.val.1), r * q.val.2) =
        (r ^ 3 * (s * q.val.1), r * q.val.2)
      ext <;> ring
  have hset : T ⁻¹' (D '' E) = D '' (T ⁻¹' E) := by
    ext q
    constructor
    · rintro ⟨z, hz, he⟩
      refine ⟨T.symm z, by simpa using hz, ?_⟩
      apply T.injective
      rw [hcomm, T.apply_symm_apply]
      exact he
    · rintro ⟨z, hz, rfl⟩
      exact ⟨T z, hz, (hcomm z).symm⟩
  change μ.map T (D '' E) = ENNReal.ofReal (r ^ (4 - β)) * μ.map T E
  rw [Measure.map_apply T.measurable (D.measurableEmbedding.measurableSet_image.mpr hE),
    hset, Measure.map_apply T.measurable hE]
  exact hμ r hr (T ⁻¹' E) (T.measurable hE)

/-- The position derivative acquires exactly the position-rescaling factor. -/
theorem bellmanPositionEquiv_fderiv_position (s : ℝ) (hs : 0 < s)
    (φ : ℝ × ℝ → ℝ) (hφ : Differentiable ℝ φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => φ (bellmanPositionEquiv s hs z)) q (1, 0) =
      s * fderiv ℝ φ (bellmanPositionEquiv s hs q) (1, 0) := by
  let T := bellmanPositionEquiv s hs
  change fderiv ℝ (φ ∘ T) q (1, 0) = _
  rw [((hφ (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have he : T (1, 0) = s • (1, 0) := by
    change (s * 1, 0) = (s * 1, s * 0)
    simp
  change fderiv ℝ φ (T q) (T (1, 0)) = _
  rw [he, map_smul, smul_eq_mul]

/-- Velocity differentiation is unchanged by position rescaling. -/
theorem bellmanPositionEquiv_fderiv_velocity (s : ℝ) (hs : 0 < s)
    (φ : ℝ × ℝ → ℝ) (hφ : Differentiable ℝ φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => φ (bellmanPositionEquiv s hs z)) q (0, 1) =
      fderiv ℝ φ (bellmanPositionEquiv s hs q) (0, 1) := by
  let T := bellmanPositionEquiv s hs
  change fderiv ℝ (φ ∘ T) q (0, 1) = _
  rw [((hφ (T q)).hasFDerivAt.comp q T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (T q) (s * 0, 1) = _
  simp
  rfl

/-- The second velocity derivative is unchanged by position rescaling. -/
theorem bellmanPositionEquiv_fderiv_velocity_twice (s : ℝ) (hs : 0 < s)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => φ (bellmanPositionEquiv s hs w)) z (0, 1))
      q (0, 1) =
    fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (bellmanPositionEquiv s hs q) (0, 1) := by
  simp [bellmanPositionEquiv_fderiv_velocity s hs φ (hφ.differentiable (by simp))]
  exact bellmanPositionEquiv_fderiv_velocity s hs _
    ((bellman_contDiff_direction hφ (0, 1)).differentiable (by simp)) q

/-- The adjoint identity is preserved by the literal normalization of both measures. -/
theorem IsBellmanStationaryAdjointPair.map_position {μ η : Measure BellmanPuncturedPlane}
    (hp : IsBellmanStationaryAdjointPair μ η) (s : ℝ) (hs : 0 < s) :
    IsBellmanStationaryAdjointPair (Measure.map (bellmanPositionHomeomorph s hs) μ)
      (ENNReal.ofReal s⁻¹ • Measure.map (bellmanPositionHomeomorph s hs) η) := by
  intro φ hφ hc haway
  let T := bellmanPositionEquiv s hs
  let H := bellmanPositionHomeomorph s hs
  have hscomp : tsupport (fun q => φ (T q)) ⊆ {q | q ≠ (0, 0)} := by
    intro q hq hzero
    apply (haway (tsupport_comp_subset_preimage φ T.continuous hq))
    rw [hzero]
    exact T.map_zero
  have h := hp (fun q => φ (T q)) (hφ.comp T.contDiff) (hc.comp_homeomorph T.toHomeomorph) hscomp
  dsimp only [T] at h
  simp [bellmanPositionEquiv_fderiv_position s hs φ (hφ.differentiable (by simp)),
    bellmanPositionEquiv_fderiv_velocity_twice s hs φ hφ] at h
  have hfactor : (∫ q ,
      q.val.2 * (s * fderiv ℝ φ (T q.val) (1, 0)) ∂μ) =
      s * ∫ q , q.val.2 * fderiv ℝ φ (T q.val) (1, 0) ∂μ := by
    rw [← integral_const_mul]
    grind
  rw [hfactor] at h
  rw [H.measurableEmbedding.integral_map,
    integral_smul_measure, H.measurableEmbedding.integral_map,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
  change (∫ q , q.val.2 * fderiv ℝ φ (T q.val) (1, 0) ∂μ) +
    s⁻¹ * (∫ q ,
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (T q.val) (0, 1) ∂η) = 0
  grind

/-- Division by a positive position scale gives the literal finite measure multiplier. -/
theorem bellman_ofReal_div (a s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal (a / s) = ENNReal.ofReal s⁻¹ * ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  ring

/-- Literal position rescaling transports unnormalized adjoint pairs with both bounds divided. -/
theorem IsBellmanAdjointPair.rescale_position {lam Lam β : ℝ}
    {μ η : Measure BellmanPuncturedPlane} (hp : IsBellmanAdjointPair lam Lam β μ η)
    (s : ℝ) (hs : 0 < s) :
    IsBellmanAdjointPair (lam / s) (Lam / s) β
      (Measure.map (bellmanPositionHomeomorph s hs) μ)
      (ENNReal.ofReal s⁻¹ • Measure.map (bellmanPositionHomeomorph s hs) η) := by
  let H := bellmanPositionHomeomorph s hs
  rcases hp with ⟨hμ, hη, hne, hlo, hhi, hstat, hdμ, hdη⟩
  refine ⟨hμ.map_homeomorph H,
    (hη.map_homeomorph H).smul _ ENNReal.ofReal_ne_top,
    Or.inl ((Measure.map_ne_zero_iff H.measurable.aemeasurable).mpr (IsBellmanAdjointPair.left_ne_zero ⟨hμ, hη, hne, hlo, hhi, hstat, hdμ, hdη⟩)), ?_, ?_,
    hstat.map_position s hs, hdμ.map_position s hs, (hdη.map_position s hs).smul _⟩
  · rw [bellman_ofReal_div lam s hs, ← smul_smul]
    apply _root_.smul_le_smul_left
    have h := Measure.map_mono hlo H.measurable
    rwa [Measure.map_smul _ H.measurable.aemeasurable] at h
  · rw [bellman_ofReal_div Lam s hs, ← smul_smul]
    apply _root_.smul_le_smul_left
    have h := Measure.map_mono hhi H.measurable
    rwa [Measure.map_smul _ H.measurable.aemeasurable] at h

/-- The full admissible-degree set depends only on the ellipticity ratio. -/
theorem bellman_degrees_normalize (lam Lam : ℝ) (hlam : 0 < lam):
    bellmanDegrees lam Lam = bellmanAdmissibleDegrees (Lam / lam) := by
  ext β
  rw [mem_bellmanAdmissibleDegrees_iff]
  constructor
  · rintro ⟨μ, η, hp⟩
    refine ⟨Measure.map (bellmanPositionHomeomorph lam hlam) μ,
      ENNReal.ofReal lam⁻¹ • Measure.map (bellmanPositionHomeomorph lam hlam) η, ?_⟩
    simpa [div_self hlam.ne'] using hp.rescale_position lam hlam
  · rintro ⟨μ, η, hp⟩
    refine ⟨Measure.map (bellmanPositionHomeomorph lam⁻¹ (inv_pos.mpr hlam)) μ,
      ENNReal.ofReal (lam⁻¹)⁻¹ •
        Measure.map (bellmanPositionHomeomorph lam⁻¹ (inv_pos.mpr hlam)) η, ?_⟩
    have hlow : 1 / lam⁻¹ = lam := by simp
    have hhigh : (Lam / lam) / lam⁻¹ = Lam := by
      grind
    simpa [hlow, hhigh] using hp.rescale_position lam⁻¹ (inv_pos.mpr hlam)

/-- The test lift is the actual positive-radius integral with degree minus one minus alpha. -/
def homogeneousLift (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ r : BellmanPositiveTime, r.val ^ (-1 - alpha) *
    zeta (bellmanPlaneDilation r.val q) ∂bellmanPositiveTimeVolume

/-- The transport and diffusion tests preserve compact support away from the origin. -/
theorem bellman_radial_stationary_test_properties (zeta : (ℝ × ℝ) → ℝ)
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

/-- The anisotropic dilation is a genuine continuous linear map of the plane. -/
def bellmanDilationLinear (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r ^ 3 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The position chain rule has the anisotropic cubic factor. -/
theorem bellmanDx_comp_dilation (r : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ)
    (hphi : DifferentiableAt ℝ phi (bellmanPlaneDilation r q)) :
    bellmanDx (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 3 * bellmanDx phi (bellmanPlaneDilation r q) := by
  have hf := hphi.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt
  change HasFDerivAt (fun z => phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDx, hf.fderiv]
  simp [bellmanDilationLinear,
    mul_zero]
  have he : (r ^ 3, (0 : ℝ)) = r ^ 3 • (1, 0) := by simp
  rw [he, map_smul]
  rfl

/-- The velocity chain rule has the linear radial factor. -/
theorem bellmanDv_comp_dilation (r : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ)
    (hphi : DifferentiableAt ℝ phi (bellmanPlaneDilation r q)) :
    bellmanDv (fun z => phi (bellmanPlaneDilation r z)) q =
      r * bellmanDv phi (bellmanPlaneDilation r q) := by
  have hf := hphi.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt
  change HasFDerivAt (fun z => phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDv, hf.fderiv]
  simp [bellmanDilationLinear,
    mul_zero]
  have he : ((0 : ℝ), r) = r • (0, 1) := by simp
  rw [he, map_smul]
  rfl

/-- The second velocity chain rule has the quadratic radial factor. -/
theorem bellmanDvv_comp_dilation (r : ℝ) (hr : 0 < r)
    (phi : (ℝ × ℝ) → ℝ) (hp : ContDiffOn ℝ 2 phi bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 2 * bellmanDvv phi (bellmanPlaneDilation r q) := by
  have hmap (z : ℝ × ℝ) (hz : z ∈ bellmanPuncturedSet) :=
    bellmanPlaneDilation_ne_zero r hr z hz
  have hd (z : ℝ × ℝ) (hz : z ∈ bellmanPuncturedSet) :=
    ((hp _ (hmap z hz)).contDiffAt
      (bellmanPuncturedSet_isOpen.mem_nhds (hmap z hz))).differentiableAt (by norm_num)
  have hv : ContDiffOn ℝ 1 (bellmanDv phi) bellmanPuncturedSet :=
    (hp.fderiv_of_isOpen bellmanPuncturedSet_isOpen (by norm_num)).clm_apply
      contDiffOn_const
  have hvd :=
    ((hv _ (hmap q hq)).contDiffAt
      (bellmanPuncturedSet_isOpen.mem_nhds (hmap q hq))).differentiableAt (by norm_num)
  have he : bellmanDv (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      fun z => r * bellmanDv phi (bellmanPlaneDilation r z) := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    exact bellmanDv_comp_dilation r phi z (hd z hz)
  have hf := (hvd.hasFDerivAt.comp q (bellmanDilationLinear r).hasFDerivAt).const_mul r
  change HasFDerivAt (fun z => r * bellmanDv phi (bellmanPlaneDilation r z)) _ q at hf
  rw [bellmanDvv, he.fderiv_eq, hf.fderiv]
  simp [bellmanDilationLinear,
    mul_zero]
  have he0 : ((0 : ℝ), r) = r • (0, 1) := by simp
  rw [he0, map_smul]
  change r * (r * bellmanDvv phi (bellmanPlaneDilation r q)) = _
  ring

/-- Both terms in the Bellman operator acquire the same quadratic factor under dilation. -/
theorem bellmanOperator_comp_dilation (r : ℝ) (hr : 0 < r)
    (phi : (ℝ × ℝ) → ℝ) (hp : ContDiffOn ℝ 2 phi bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) (b : ℝ) :
    bellmanOperator b (fun z => phi (bellmanPlaneDilation r z)) q =
      r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r q) := by
  have hmap := bellmanPlaneDilation_ne_zero r hr q hq
  rw [bellmanOperator, bellmanDx_comp_dilation r phi q (((hp _ hmap).contDiffAt
    (bellmanPuncturedSet_isOpen.mem_nhds hmap)).differentiableAt (by norm_num)),
    bellmanDvv_comp_dilation r hr phi hp q hq, bellmanOperator]
  simp [bellmanPlaneDilation]
  ring

/-- Radial substitution gives the required function degree of the actual test integral. -/
theorem bellman_lift_scaling (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s) (q : ℝ × ℝ) :
    homogeneousLift alpha zeta (bellmanPlaneDilation s q) = s ^ alpha * homogeneousLift alpha zeta q := by
  let F : BellmanPositiveTime → ℝ := fun r =>
    r.val ^ (-1 - alpha) * zeta (bellmanPlaneDilation r.val q)
  have he (r : BellmanPositiveTime) :
      F (bellmanRadialScale s hs r) = s ^ (-1 - alpha) *
        (r.val ^ (-1 - alpha) *
          zeta (bellmanPlaneDilation r.val (bellmanPlaneDilation s q))) := by
    dsimp [F, bellmanRadialScale]
    rw [Real.mul_rpow hs.le r.property.le, bellmanPlaneDilation_comp]
    rw [mul_comm r.val s]
    ring
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs (-1 - alpha)).ne'
  calc
    s ^ (-1 - alpha) * homogeneousLift alpha zeta (bellmanPlaneDilation s q) =
        ∫ r, F (bellmanRadialScale s hs r) ∂bellmanPositiveTimeVolume := by
      simp_rw [he]
      rw [integral_const_mul]
      rfl
    _ = s⁻¹ * homogeneousLift alpha zeta q := by
      rw [← (bellmanRadialScale s hs).measurableEmbedding.integral_map,
        map_bellmanPositiveTimeVolume_radialScale, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
      rfl
    _ = s ^ (-1 - alpha) * (s ^ alpha * homogeneousLift alpha zeta q) := by
      rw [← mul_assoc, ← Real.rpow_add hs]
      have ha : -1 - alpha + alpha = (-1 : ℝ) := by ring
      rw [ha, Real.rpow_neg_one]

/-- A compact test away from zero has a positive lower and finite upper gauge bound. -/
theorem bellman_compact_test_gauge_bounds (zeta : (ℝ × ℝ) → ℝ)
    (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet) :
    ∃ a b , 0 < a ∧ ∀ q ∈ tsupport zeta,
      a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b := by
  by_cases hn : (tsupport zeta).Nonempty
  · obtain ⟨q0, hq0, hlo⟩ := hc.exists_isMinOn hn bellmanGauge_continuous.continuousOn
    obtain ⟨q1, hq1, hhi⟩ := hc.exists_isMaxOn hn bellmanGauge_continuous.continuousOn
    exact ⟨bellmanGauge q0, bellmanGauge q1, bellmanGauge_pos q0 (hs hq0), fun q hq => ⟨hlo hq, hhi hq⟩⟩
  · exact ⟨1, 1, by norm_num, fun q hq => (hn ⟨q, hq⟩).elim⟩

/-- Each punctured spatial point has a neighborhood sharing one compact positive radial window. -/
theorem bellman_compact_test_local_radius_window (zeta : (ℝ × ℝ) → ℝ)
    (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) :
    ∃ U , IsOpen U ∧ q ∈ U ∧ ∃ a b , 0 < a ∧ ∀ x ∈ U, ∀ r : BellmanPositiveTime,
          bellmanPlaneDilation r.val x ∈ tsupport zeta → r.val ∈ Icc a b := by
  obtain ⟨a0, b0, ha0, hbounds⟩ := bellman_compact_test_gauge_bounds zeta hc hs
  have hg := bellmanGauge_pos q hq
  let U := {x | bellmanGauge q / 2 < bellmanGauge x ∧
    bellmanGauge x < 2 * bellmanGauge q}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const bellmanGauge_continuous).inter
      (isOpen_lt bellmanGauge_continuous continuous_const)
  have hqU : q ∈ U := ⟨half_lt_self hg, by linarith⟩
  have hsub : U ⊆ bellmanPuncturedSet := by
    intro x hx hz
    have hh := hx.1
    have hzero : bellmanGauge (0, 0) = 0 := by
      norm_num [bellmanGauge, bellmanGaugePower]
    rw [hz, hzero] at hh
    linarith
  refine ⟨U, hU, hqU, a0 / (2 * bellmanGauge q),
    2 * b0 / bellmanGauge q, div_pos ha0 (by positivity), ?_⟩
  · intro x hx r hr
    obtain ⟨hlo, hhi⟩ := hbounds _ hr
    rw [bellmanGauge_dilation _ r.property] at hlo hhi
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_pos r.property (sub_pos.mpr hx.2)]
    · apply (le_div_iff₀ hg).mpr
      nlinarith [mul_pos r.property (sub_pos.mpr hx.1)]

/-- A closed interval of positive radii is compact on the source radial subtype. -/
theorem bellmanRadiusWindow_isCompact (a b : ℝ) (ha : 0 < a) :
    IsCompact {r : BellmanPositiveTime | r.val ∈ Icc a b} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : BellmanPositiveTime → ℝ) '' {r | r.val ∈ Icc a b} =
      Icc a b := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hr
      exact ⟨⟨r, lt_of_lt_of_le ha hr.1⟩, hr, rfl⟩
  rw [he]
  exact isCompact_Icc

/-- Restricting a test to a compact radial window is exactly a subtype integral. -/
theorem bellman_integral_compact_radius_subtype {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : Set BellmanPositiveTime) (hK : IsCompact K)
    (f : BellmanPositiveTime → F) (hf : ∀ r, r ∉ K → f r = 0) :
    (∫ r, f r ∂bellmanPositiveTimeVolume) =
      ∫ r : K, f r.val ∂Measure.comap Subtype.val bellmanPositiveTimeVolume := by
  rw [← (MeasurableEmbedding.subtype_coe hK.measurableSet).integral_map,
    map_comap_subtype_coe hK.measurableSet]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

/-- Pullback radial volume is finite on a compact radius window. -/
theorem bellman_radius_window_volume_finite (K : Set BellmanPositiveTime)
    (hK : IsCompact K) :
    IsFiniteMeasure (Measure.comap (Subtype.val : K → BellmanPositiveTime)
      bellmanPositiveTimeVolume) := by
  have hm : IsFiniteMeasure (bellmanPositiveTimeVolume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let := hm
  have he : Measure.comap (Subtype.val : K → BellmanPositiveTime)
      bellmanPositiveTimeVolume = Measure.comap Subtype.val
      (bellmanPositiveTimeVolume.restrict K) := by
    apply (MeasurableEmbedding.subtype_coe hK.measurableSet).map_injective
    rw [map_comap_subtype_coe hK.measurableSet,
      map_comap_subtype_coe hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_self]
  rw [he]
  infer_instance

/-- The joint lift integrand on the ambient plane and positive real radius. -/
def bellmanLiftIntegrand (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × ℝ) : ℝ :=
  w.2 ^ (-1 - alpha) * zeta (bellmanPlaneDilation w.2 w.1)

/-- Regularity extends across the zero neighborhood of any test supported away from zero. -/
theorem bellman_compact_test_contDiff_order (n : WithTop ℕ∞) (zeta : (ℝ × ℝ) → ℝ)
    (hz : ContDiffOn ℝ n zeta bellmanPuncturedSet)
    (hs : tsupport zeta ⊆ bellmanPuncturedSet) : ContDiff ℝ n zeta := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ bellmanPuncturedSet
  · exact (hz q hq).contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)
  · have hn : q ∉ tsupport zeta := fun ht => hq (hs ht)
    have he : zeta =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport zeta).isOpen_compl.mem_nhds hn] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact contDiffAt_const.congr_of_eventuallyEq he

open Metric in
/-- A jointly continuous function has integrable parameter slices on a compact finite carrier. -/
theorem bellman_compact_parameter_integrable {E F A : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} {f : E → A → F} (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    {q : E} (hq : q ∈ U) : Integrable (f q) mu := by
  have hc : Continuous (f q) := continuousOn_univ.mp
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun a _ => ⟨hq, trivial⟩))
  simpa only [IntegrableOn, Measure.restrict_univ] using
    ContinuousOn.integrableOn_compact' (μ := mu) isCompact_univ
      MeasurableSet.univ hc.continuousOn

open Metric in
/-- Compactness bounds the parameter uniformly on a spatial neighborhood. -/
theorem bellman_compact_parameter_bound {E F A : Type*} [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F] [TopologicalSpace A] [CompactSpace A] {U : Set E} (hU : IsOpen U)
    {f : E → A → F} (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    {q : E} (hq : q ∈ U) : ∃ s ∈ 𝓝 q, s ⊆ U ∧ ∃ C : ℝ,
      ∀ x ∈ s, ∀ a : A, ‖f x a‖ ≤ C := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU q hq
  have hp : 0 < r / 2 := half_pos hr
  have hsmall : closedBall q (r / 2) ⊆ U := by
    intro x hx
    apply hsub
    exact lt_of_le_of_lt hx (half_lt_self hr)
  have hc := (isCompact_closedBall q (r / 2)).prod (isCompact_univ : IsCompact (univ : Set A))
  obtain ⟨C, hC⟩ := hc.bddAbove_image (hf.mono (Set.prod_mono hsmall Subset.rfl)).norm
  exact ⟨closedBall q (r / 2), closedBall_mem_nhds q hp, hsmall, C,
    fun x hx a => hC ⟨(x, a), ⟨hx, trivial⟩, rfl⟩⟩

open Metric in
/-- On an open spatial set a compact parameter integral has its expected first derivative. -/
theorem bellman_compact_parameter_hasFDerivAt {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} (hU : IsOpen U) (f : E → A → F) (f' : E → A → E →L[ℝ] F)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (hf' : ContinuousOn (Function.uncurry f') (U ×ˢ univ))
    (hd : ∀ q ∈ U, ∀ a, HasFDerivAt (fun x => f x a) (f' q a) q)
    {q : E} (hq : q ∈ U) :
    HasFDerivAt (fun x => ∫ a, f x a ∂mu) (∫ a, f' q a ∂mu) q := by
  obtain ⟨s, hs, hsub, C, hC⟩ := bellman_compact_parameter_bound hU hf' hq
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le hs
  · filter_upwards [hU.mem_nhds hq] with x hx
    exact (bellman_compact_parameter_integrable mu hf hx).aestronglyMeasurable
  · exact bellman_compact_parameter_integrable mu hf hq
  · exact (bellman_compact_parameter_integrable mu hf' hq).aestronglyMeasurable
  · exact ae_of_all _ (fun a x hx => hC x hx a)
  · exact integrable_const C
  · exact ae_of_all _ (fun a x hx => hd x (hsub hx) a)

open Metric in
/-- Joint continuity on a compact parameter gives continuity of the parameter integral. -/
theorem bellman_compact_parameter_continuousAt {E F A : Type*} [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] (mu : Measure A) [IsFiniteMeasure mu]
    {U : Set E} (hU : IsOpen U) (f : E → A → F)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    {q : E} (hq : q ∈ U) : ContinuousAt (fun x => ∫ a, f x a ∂mu) q := by
  obtain ⟨s, hs, hsub, C, hC⟩ := bellman_compact_parameter_bound hU hf hq
  apply continuousAt_of_dominated
  · filter_upwards [hU.mem_nhds hq] with x hx
    exact (bellman_compact_parameter_integrable mu hf hx).aestronglyMeasurable
  · filter_upwards [hs] with x hx
    exact ae_of_all _ (fun a => hC x hx a)
  · exact integrable_const C
  · apply ae_of_all
    intro a
    have hc : ContinuousOn (fun x => f x a) U :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, trivial⟩)
    exact hc.continuousAt (hU.mem_nhds hq)

/-- Joint C² regularity gives spatial C² regularity after compact radius integration. -/
theorem bellman_joint_contDiff_integral {E F A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (mu : Measure A) [IsFiniteMeasure mu] {U : Set E} (hU : IsOpen U)
    (radius : A → ℝ) (hr : Continuous radius) (hrp : ∀ a, 0 < radius a)
    (f : E × ℝ → F) (hf : ContDiffOn ℝ 2 f (U ×ˢ Ioi 0)) :
    ContDiffOn ℝ 2 (fun q => ∫ a, f (q, radius a) ∂mu) U := by
  let L : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  let J :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip L
  let g := fun w => J (fderiv ℝ f w)
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hg :=
    J.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hopen (m := 1) (by norm_num))
  -- Pin the first-derivative carrier before elaborating the second derivative.
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let J' :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) (E →L[ℝ] F)).flip L
  let g' := fun w => J' (fderiv ℝ g w)
  have hg' :=
    (J'.contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen hopen (m := 0) (by norm_num))).continuousOn
  have hmap : MapsTo (fun w : E × A => (w.1, radius w.2))
      (U ×ˢ univ) (U ×ˢ Ioi 0) := fun w hw => ⟨hw.1, hrp w.2⟩
  have hcm : Continuous (fun w : E × A => (w.1, radius w.2)) :=
    continuous_fst.prodMk (hr.comp continuous_snd)
  have hc0 := hf.continuousOn.comp hcm.continuousOn hmap
  have hc1 := hg.continuousOn.comp hcm.continuousOn hmap
  have hc2 := hg'.comp hcm.continuousOn hmap
  have hd0 : ∀ q ∈ U, ∀ a ,
      HasFDerivAt (fun x => f (x, radius a)) (g (q, radius a)) q := by
    intro q hq a
    have hd := ((hf (q, radius a) ⟨hq, hrp a⟩).contDiffAt
      (hopen.mem_nhds ⟨hq, hrp a⟩)).differentiableAt (by norm_num)
    have hc : HasFDerivAt (fun q : E => (q, radius a)) L q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (radius a) q)
    exact hd.hasFDerivAt.comp q hc
  have hd1 : ∀ q ∈ U, ∀ a ,
      HasFDerivAt (fun x => g (x, radius a)) (g' (q, radius a)) q := by
    intro q hq a
    have hd := ((hg (q, radius a) ⟨hq, hrp a⟩).contDiffAt
      (hopen.mem_nhds ⟨hq, hrp a⟩)).differentiableAt (by norm_num)
    have hc : HasFDerivAt (fun q : E => (q, radius a)) L q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (radius a) q)
    exact hd.hasFDerivAt.comp q hc
  have hc : ContinuousOn (fun x => ∫ a, (fun q a => g' (q, radius a)) x a ∂mu) U := by
    intro q hq
    exact (bellman_compact_parameter_continuousAt mu hU (fun q a => g' (q, radius a)) hc2 hq).continuousWithinAt
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨fun x => ∫ a, (fun q a => g (q, radius a)) x a ∂mu, ⟨U, hU.mem_nhds hq, ?_⟩, ?_⟩
  · intro x hx
    exact bellman_compact_parameter_hasFDerivAt mu hU (fun q a => f (q, radius a)) (fun q a => g (q, radius a)) hc0 hc1 hd0 hx
  · apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => ∫ a, (fun q a => g' (q, radius a)) x a ∂mu, ⟨U, hU.mem_nhds hq, ?_⟩, ?_⟩
    · intro x hx
      exact bellman_compact_parameter_hasFDerivAt mu hU (fun q a => g (q, radius a)) (fun q a => g' (q, radius a)) hc1 hc2 hd1 hx
    · exact contDiffAt_zero.mpr ⟨U, hU.mem_nhds hq, hc⟩

/-- The test gives joint regularity of the same order wherever the radius is positive. -/
theorem bellmanLiftIntegrand_contDiffOn_order (n : WithTop ℕ∞)
    (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (hz : ContDiff ℝ n zeta) :
    ContDiffOn ℝ n (bellmanLiftIntegrand alpha zeta) (univ ×ˢ Ioi 0) := (contDiffOn_snd.rpow_const_of_ne (fun w hw => ne_of_gt hw.2)).mul
    (hz.comp (((contDiff_snd.pow 3).mul (contDiff_fst.fst)).prodMk
      (contDiff_snd.mul (contDiff_fst.snd)))).contDiffOn

/-- The actual radial integral is C² homogeneous with the required operator scaling. -/
theorem bellman_test_lift (alpha : ℝ) (zeta : (ℝ × ℝ) → ℝ) (hz : ContDiffOn ℝ 2 zeta bellmanPuncturedSet) (hc : HasCompactSupport zeta) (hs : tsupport zeta ⊆ bellmanPuncturedSet):
    IsBellmanHomogeneous alpha (homogeneousLift alpha zeta) := by
  -- Compact support makes the radial integral C² on the entire punctured plane.
  refine ⟨(by
      intro q hq
      obtain ⟨U, hU, hqU, a, b, ha, hwindow⟩ :=
        bellman_compact_test_local_radius_window zeta hc hs q hq
      let K : Set BellmanPositiveTime := {r | r.val ∈ Icc a b}
      have hK := bellmanRadiusWindow_isCompact a b ha
      let := isCompact_iff_compactSpace.mp hK
      let mu : Measure K := Measure.comap Subtype.val bellmanPositiveTimeVolume
      let := bellman_radius_window_volume_finite K hK
      let radius : K → ℝ := fun r => r.val.val
      have he : homogeneousLift alpha zeta =ᶠ[𝓝 q]
          fun x => ∫ r , bellmanLiftIntegrand alpha zeta (x, radius r) ∂mu := by
        filter_upwards [hU.mem_nhds hqU] with x hx
        apply bellman_integral_compact_radius_subtype K hK
        intro r hrK
        have hzero : zeta (bellmanPlaneDilation r.val x) = 0 := by
          by_contra hn
          exact hrK (hwindow x hx r (subset_tsupport zeta hn))
        grind
      -- The compact test gives joint C² regularity wherever the radial variable is positive.
      -- A compact test supported away from zero is globally C², including its zero neighborhood.
      exact ((((bellman_joint_contDiff_integral mu hU radius (continuous_subtype_val.comp continuous_subtype_val) (fun r => r.val.property)
          (bellmanLiftIntegrand alpha zeta) ((bellmanLiftIntegrand_contDiffOn_order 2 alpha zeta (bellman_compact_test_contDiff_order 2 zeta hz hs)).mono (Set.prod_mono (subset_univ U) Subset.rfl))) q hqU).contDiffAt (hU.mem_nhds hqU)).congr_of_eventuallyEq he).contDiffWithinAt), ?_⟩
  · intro r hr q _
    exact bellman_lift_scaling alpha zeta r hr q

/-- Both radial measures have the required Radon regularity on the actual punctured carrier. -/
theorem radial_bellman_measures_radon {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsBellmanRadon (radialMu alpha pi) ∧ IsBellmanRadon (radialEta alpha pi) := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

/-- The coefficient interval bounds the two radial measures with the same ellipticity constants. -/
theorem radial_bellman_measures_comparison {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) :
    ENNReal.ofReal lam • radialMu alpha pi ≤ radialEta alpha pi ∧
      radialEta alpha pi ≤ ENNReal.ofReal Lam • radialMu alpha pi := by
  let mu := (bellmanRadiusMeasure alpha).prod pi
  have hlo : ENNReal.ofReal lam • mu ≤
      mu.withDensity (fun w => ENNReal.ofReal w.2.2.val) := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall
      (fun w => ENNReal.ofReal_le_ofReal w.2.2.property.1))
  have hhi : mu.withDensity (fun w => ENNReal.ofReal w.2.2.val) ≤
      ENNReal.ofReal Lam • mu := by
    rw [← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall
      (fun w => ENNReal.ofReal_le_ofReal w.2.2.property.2))
  have hf := (continuous_sphereRadialPoint lam Lam).measurable
  have hl := Measure.map_mono hlo hf
  have hh := Measure.map_mono hhi hf
  rw [Measure.map_smul _ hf.aemeasurable] at hl hh
  exact ⟨hl, hh⟩

/-- The radial weight is a measurable function on strictly positive radii. -/
theorem measurable_bellmanRadiusWeight (alpha : ℝ) :
    Measurable (bellmanRadiusWeight alpha) := (ENNReal.continuous_ofReal.comp
    (continuous_subtype_val.rpow_const (fun r => Or.inl r.property.ne'))).measurable

/-- Positive subtype volume is nonzero, as witnessed by its real pushforward. -/
theorem bellmanPositiveTimeVolume_ne_zero : bellmanPositiveTimeVolume ≠ 0 := by
  intro hz
  have hm := map_bellmanPositiveTimeVolume_coe
  rw [hz, Measure.map_zero] at hm
  have he := congrArg (fun mu : Measure ℝ => mu (Icc 1 2)) hm
  have hi : Icc (1 : ℝ) 2 ∩ Ioi 0 = Icc 1 2 :=
    inter_eq_left.mpr (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  norm_num [Measure.restrict_apply measurableSet_Icc, hi] at he

/-- The strictly positive radial density cannot annihilate positive radial volume. -/
theorem bellmanRadiusMeasure_ne_zero (alpha : ℝ) : bellmanRadiusMeasure alpha ≠ 0 := by
  intro hz
  have hae := (withDensity_eq_zero_iff
    (measurable_bellmanRadiusWeight alpha).aemeasurable).mp hz
  have hf : ∀ r : BellmanPositiveTime, bellmanRadiusWeight alpha r ≠ 0 := by
    intro r
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos r.property _))
  have hempty : (∅ : Set BellmanPositiveTime) ∈ ae bellmanPositiveTimeVolume := by
    filter_upwards [hae] with r hr
    exact (hf r hr).elim
  exact bellmanPositiveTimeVolume_ne_zero (by
    apply MeasureTheory.ae_eq_bot.mp
    exact Filter.empty_mem_iff_bot.mp hempty)

/-- A probability on the sphere produces a genuinely nonzero first adjoint measure. -/
theorem radialMu_ne_zero {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsProbabilityMeasure pi] :
    radialMu alpha pi ≠ 0 := by
  intro hz
  -- The radius marginal of the first projected measure is the original weighted radial volume.
  have radialMu_radius_marginal : Measure.map bellmanGaugeRadius (radialMu alpha pi) = bellmanRadiusMeasure alpha := by
    unfold radialMu
    rw [Measure.map_map continuous_bellmanGaugeRadius.measurable
      (continuous_sphereRadialPoint lam Lam).measurable]
    have he : bellmanGaugeRadius ∘ (sphereRadialPoint (lam := lam) (Lam := Lam)) =
        Prod.fst := by
      funext w
      exact Subtype.ext (sphereRadialPoint_gauge w)
    rw [he, Measure.map_fst_prod, measure_univ, one_smul]
  have hm := radialMu_radius_marginal
  rw [hz, Measure.map_zero] at hm
  exact bellmanRadiusMeasure_ne_zero alpha hm.symm

end KineticAleksandrovChallenge
