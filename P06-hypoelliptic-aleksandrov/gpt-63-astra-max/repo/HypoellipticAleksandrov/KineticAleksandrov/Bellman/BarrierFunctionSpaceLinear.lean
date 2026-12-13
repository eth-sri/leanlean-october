module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Admissible degrees of the homogeneous adjoint exponent

Source: companion paper, Appendix B.
The coefficient bounds are normalized to 1 and ratio. The invertible
position rescaling of Appendix B justifies that normalization.
These are the literal definitions; the exponent itself is defined
only after its well-definedness is proved.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory

/-- The real position-velocity plane with its origin removed. No time coordinate is present. -/
abbrev BellmanPuncturedPlane := {q : ℝ × ℝ // q ≠ (0, 0)}

/-- The source's kinetic dilation, defined only for strictly positive scales. -/
def bellmanDilation (r : ℝ) (hr : 0 < r) :
    BellmanPuncturedPlane → BellmanPuncturedPlane := fun q =>
  ⟨(r ^ 3 * q.1.1, r * q.1.2), by
    intro h
    have hx : r ^ 3 * q.1.1 = 0 := congrArg Prod.fst h
    have hv : r * q.1.2 = 0 := congrArg Prod.snd h
    apply q.2
    apply Prod.ext
    · exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 3 hr.ne')
    · exact (mul_eq_zero.mp hv).resolve_left hr.ne'⟩

/-- Literal measure-scaling meaning of density degree; no density is assumed to exist. -/
def HasBellmanDensityDegree (β : ℝ) (μ : Measure BellmanPuncturedPlane) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (E : Set BellmanPuncturedPlane), MeasurableSet E →
    μ (bellmanDilation r hr '' E) = ENNReal.ofReal (r ^ (4 - β)) * μ E

/-- The stationary adjoint equation on the punctured plane, tested against smooth
compactly supported functions whose support avoids the origin. Both signs are positive
in the weak identity, corresponding to -∂X(vμ) + ∂vvη = 0. -/
def IsBellmanStationaryAdjointPair
    (μ η : Measure BellmanPuncturedPlane) : Prop :=
  ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ {q : ℝ × ℝ | q ≠ (0, 0)} →
      (∫ q, q.1.2 * fderiv ℝ φ q.1 (1, 0) ∂μ) +
        (∫ q, fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q.1 (0, 1) ∂η) = 0

/-- The exact admissible degrees after normalizing the ellipticity interval to [1, ratio].
Positive Radon measures mean nonnegative Borel measures, inner regular and finite on
compact sets, on the actual punctured plane. The pair, not its density, is nonzero. -/
def bellmanAdmissibleDegrees (ratio : ℝ) : Set ℝ :=
  {β | ∃ μ η : Measure BellmanPuncturedPlane,
    IsFiniteMeasureOnCompacts μ ∧ Measure.InnerRegular μ ∧
    IsFiniteMeasureOnCompacts η ∧ Measure.InnerRegular η ∧
    (μ ≠ 0 ∨ η ≠ 0) ∧ μ ≤ η ∧ η ≤ ENNReal.ofReal ratio • μ ∧
    IsBellmanStationaryAdjointPair μ η ∧
    HasBellmanDensityDegree β μ ∧ HasBellmanDensityDegree β η}

/-! # Unnormalized admissible stationary homogeneous Radon pairs -/

/-- Positive Radon measure on the actual punctured plane. -/
def IsBellmanRadon (μ : Measure BellmanPuncturedPlane) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ Measure.InnerRegular μ

/-- The source's unnormalized homogeneous adjoint pair, without a density assumption. -/
def IsBellmanAdjointPair (lam Lam β : ℝ) (μ η : Measure BellmanPuncturedPlane) : Prop :=
  IsBellmanRadon μ ∧ IsBellmanRadon η ∧ (μ ≠ 0 ∨ η ≠ 0) ∧
    ENNReal.ofReal lam • μ ≤ η ∧ η ≤ ENNReal.ofReal Lam • μ ∧
    IsBellmanStationaryAdjointPair μ η ∧
    HasBellmanDensityDegree β μ ∧ HasBellmanDensityDegree β η

/-- Admissible degrees for the source's unnormalized ellipticity interval. -/
def bellmanDegrees (lam Lam : ℝ) : Set ℝ :=
  {β | ∃ μ η : Measure BellmanPuncturedPlane, IsBellmanAdjointPair lam Lam β μ η}

/-- The normalized pair condition is exactly membership in the degree set. -/
theorem mem_bellmanAdmissibleDegrees_iff ratio β :
    β ∈ bellmanAdmissibleDegrees ratio ↔
      ∃ μ η, IsBellmanAdjointPair 1 ratio β μ η := by
  simp [bellmanAdmissibleDegrees, Set.mem_ofPred_eq, IsBellmanAdjointPair, IsBellmanRadon,
    ENNReal.ofReal_one, one_smul, and_assoc]

/-- Nontriviality of a compared pair forces its first measure to be nonzero. -/
theorem IsBellmanAdjointPair.left_ne_zero {lam Lam β}
    {μ η} (h : IsBellmanAdjointPair lam Lam β μ η) :
    μ ≠ 0 := by
  intro hμ
  have hη : η = 0 := le_antisymm (by simpa [hμ] using h.2.2.2.2.1)
    bot_le
  rcases h.2.2.1 with h | h
  · exact h hμ
  · exact h hη

/-! # Literal plane geometry for the homogeneous Bellman problem -/

/-- The anisotropic position-velocity dilation on the ambient plane. -/
def bellmanPlaneDilation (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (r ^ 3 * q.1, r * q.2)

/-- The polynomial whose sixth root is the source gauge. -/
def bellmanGaugePower (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 6

/-- The source gauge, with homogeneous dimension four. -/
def bellmanGauge (q : ℝ × ℝ) : ℝ := bellmanGaugePower q ^ (1 / 6 : ℝ)

/-- The gauge polynomial is nonnegative. -/
theorem bellmanGaugePower_nonneg q : 0 ≤ bellmanGaugePower q := add_nonneg (sq_nonneg q.1) (Even.pow_nonneg (by decide : Even 6) q.2)

/-- The gauge polynomial vanishes precisely at the origin. -/
theorem bellmanGaugePower_eq_zero_iff q :
    bellmanGaugePower q = 0 ↔ q = (0, 0) := by
  constructor
  · intro h
    change q.1 ^ 2 + q.2 ^ 6 = 0 at h
    have hx := le_antisymm
      (by nlinarith only [h, Even.pow_nonneg (by decide : Even 6) q.2]) (sq_nonneg q.1)
    refine Prod.ext ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hx)
      ((pow_eq_zero_iff (by decide : 6 ≠ 0)).mp ?_)
    grind
  · rintro rfl
    norm_num [bellmanGaugePower]

/-- The gauge polynomial scales with degree six. -/
theorem bellmanGaugePower_dilation r q :
    bellmanGaugePower (bellmanPlaneDilation r q) = r ^ 6 * bellmanGaugePower q := by
  dsimp [bellmanGaugePower, bellmanPlaneDilation]
  ring

section
variable (r : ℝ) (hr : 0 < r)
include hr

/-- The gauge has degree one under positive kinetic dilation. -/
theorem bellmanGauge_dilation q :
    bellmanGauge (bellmanPlaneDilation r q) = r * bellmanGauge q := by
  rw [bellmanGauge, bellmanGaugePower_dilation,
    Real.mul_rpow (pow_nonneg hr.le 6) (bellmanGaugePower_nonneg q)]
  have h : (r ^ 6) ^ (1 / 6 : ℝ) = r := by
    convert Real.pow_rpow_inv_natCast hr.le (by decide : 6 ≠ 0) using 1
    norm_num
  rw [h]
  rfl

/-- Positive dilation preserves the punctured plane. -/
theorem bellmanPlaneDilation_ne_zero q
    (hq : q ≠ (0, 0)) : bellmanPlaneDilation r q ≠ (0, 0) := by
  intro h
  apply hq
  exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (pow_ne_zero 3 hr.ne'))
    ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hr.ne')

/-- Ambient and punctured dilation are the same literal map. -/
theorem bellmanDilation_val q :
    (bellmanDilation r hr q).val = bellmanPlaneDilation r q.val := rfl

end

/-- Kinetic dilations compose multiplicatively. -/
theorem bellmanPlaneDilation_comp r s q :
    bellmanPlaneDilation r (bellmanPlaneDilation s q) = bellmanPlaneDilation (r * s) q := by
  apply Prod.ext <;> dsimp [bellmanPlaneDilation] <;> ring

/-! # The literal anisotropic sphere and diffusion interval -/

/-- The unit sphere of the source gauge. -/
abbrev BellmanSphere := {q : ℝ × ℝ // bellmanGauge q = 1}

/-- The closed source diffusion interval. -/
abbrev BellmanCoefficient (lam Lam : ℝ) := {b : ℝ // b ∈ Icc lam Lam}

/-- The gauge polynomial is continuous. -/
theorem bellmanGaugePower_continuous : Continuous bellmanGaugePower := (continuous_fst.pow 2).add (continuous_snd.pow 6)

/-- The source gauge is continuous, including at the origin. -/
theorem bellmanGauge_continuous : Continuous bellmanGauge :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 6 : ℝ))).comp
    bellmanGaugePower_continuous

/-- Raising the gauge to the sixth power recovers its polynomial. -/
theorem bellmanGauge_pow_six q :
    bellmanGauge q ^ 6 = bellmanGaugePower q := by
  simpa [bellmanGauge] using
    Real.rpow_inv_natCast_pow (bellmanGaugePower_nonneg q) (by decide : 6 ≠ 0)

/-- A point on the anisotropic sphere is away from the origin. -/
theorem BellmanSphere.ne_zero (z : BellmanSphere) : z.val ≠ (0, 0) := by
  intro hz
  have h := z.property
  rw [hz] at h
  norm_num [bellmanGauge, bellmanGaugePower] at h

/-- The source sphere is a compact subset of the literal product plane. -/
theorem bellmanSphere_isCompact : IsCompact {q : ℝ × ℝ | bellmanGauge q = 1} := by
  apply ((isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).of_isClosed_subset
      (isClosed_eq bellmanGauge_continuous continuous_const)
  intro q hq
  have hp := by
    have h := bellmanGauge_pow_six q
    rw [hq] at h
    simpa [bellmanGaugePower] using h.symm
  have hx : q.1 ^ 2 ≤ 1 := by
    nlinarith only [hp, Even.pow_nonneg (by decide : Even 6) q.2]
  have hv : q.2 ^ 6 ≤ 1 := by nlinarith only [hp, sq_nonneg q.1]
  have hv2 : q.2 ^ 2 ≤ 1 := by
    by_contra h
    have ht : 1 < (q.2 ^ 2) ^ 3 := one_lt_pow₀ (lt_of_not_ge h) (by decide)
    nlinarith only [hv, ht]
  exact ⟨⟨by nlinarith only [hx], by nlinarith only [hx]⟩,
    ⟨by nlinarith only [hv2], by nlinarith only [hv2]⟩⟩

/-- The anisotropic unit sphere carries its proved compact topology. -/
instance : CompactSpace BellmanSphere :=
  isCompact_iff_compactSpace.mp bellmanSphere_isCompact

/-- The source coefficient interval is a compact carrier. -/
instance (lam Lam : ℝ) : CompactSpace (BellmanCoefficient lam Lam) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The source sphere is nonempty, independently of the coefficient interval. -/
instance : Nonempty BellmanSphere := by
  refine ⟨⟨(1, 0), ?_⟩⟩
  norm_num [bellmanGauge, bellmanGaugePower]

open Filter Topology

/-! # C² homogeneous functions and their continuous Bellman images -/

/-- The open punctured product plane. -/
def bellmanPuncturedSet : Set (ℝ × ℝ) := {q | q ≠ (0, 0)}

/-- The literal C² homogeneity property used in the source separation argument. -/
def IsBellmanHomogeneous (alpha : ℝ) (phi : (ℝ × ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 phi bellmanPuncturedSet ∧
    ∀ r : ℝ, 0 < r → ∀ q ∈ bellmanPuncturedSet,
      phi (bellmanPlaneDilation r q) = r ^ alpha * phi q

/-- The position directional derivative. -/
def bellmanDx (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ phi q (1, 0)

/-- The velocity directional derivative. -/
def bellmanDv (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ phi q (0, 1)

/-- The second velocity derivative. -/
def bellmanDvv (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ (bellmanDv phi) q (0, 1)

/-- The constant-diffusion operator in the source sign convention. -/
def bellmanOperator (b : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 * bellmanDx phi q + b * bellmanDvv phi q

/-- The punctured carrier is open. -/
theorem bellmanPuncturedSet_isOpen : IsOpen bellmanPuncturedSet := isOpen_ne_fun
  continuous_id continuous_const

section
variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi)
include h

/-- C² homogeneity gives a C¹ directional derivative on the punctured plane. -/
theorem IsBellmanHomogeneous.directional_contDiffOn e :
    ContDiffOn ℝ 1 (fun q => fderiv ℝ phi q e) bellmanPuncturedSet :=
      (h.1.fderiv_of_isOpen bellmanPuncturedSet_isOpen (by norm_num)).clm_apply
        contDiffOn_const

/-- Each first jet is continuous on the source carrier. -/
theorem IsBellmanHomogeneous.dx_continuousOn :
    ContinuousOn (bellmanDx phi) bellmanPuncturedSet :=
  (h.directional_contDiffOn (1, 0)).continuousOn

/-- The second velocity jet is continuous on the source carrier. -/
theorem IsBellmanHomogeneous.dvv_continuousOn :
    ContinuousOn (bellmanDvv phi) bellmanPuncturedSet :=
      ((h.directional_contDiffOn (0, 1)).fderiv_of_isOpen
        bellmanPuncturedSet_isOpen (m := 0) (by norm_num)).continuousOn.clm_apply
        continuousOn_const

end

/-- The Bellman expression is continuous on the sphere and coefficient interval. -/
theorem IsBellmanHomogeneous.image_continuous {alpha lam Lam}
    {phi} (h : IsBellmanHomogeneous alpha phi) :
    Continuous (fun w : BellmanSphere × BellmanCoefficient lam Lam =>
      bellmanOperator w.2.val phi w.1.val) := by
  have hz : Continuous (fun w : BellmanSphere × BellmanCoefficient lam Lam => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hm : MapsTo (fun w : BellmanSphere × BellmanCoefficient lam Lam => w.1.val)
      univ bellmanPuncturedSet := fun w _ => w.1.ne_zero
  exact ((continuous_snd.comp hz).mul (continuousOn_univ.mp (h.dx_continuousOn.comp hz.continuousOn hm))).add
    ((continuous_subtype_val.comp continuous_snd).mul (continuousOn_univ.mp
      (h.dvv_continuousOn.comp hz.continuousOn hm)))

/-- The continuous image of one C² homogeneous function. -/
def bellmanImage {alpha : ℝ} (lam Lam : ℝ) (phi : (ℝ × ℝ) → ℝ)
    (h : IsBellmanHomogeneous alpha phi) : C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) :=
  ⟨fun w => bellmanOperator w.2.val phi w.1.val, h.image_continuous⟩

/-- C² homogeneous functions form a genuine linear subspace of ambient functions. -/
def bellmanHomogeneousSpace (alpha : ℝ) : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {phi | IsBellmanHomogeneous alpha phi}
  zero_mem' := by
    refine ⟨contDiffOn_const, ?_⟩
    intro r hr q hq
    simp only [Pi.zero_apply, mul_zero]
  add_mem' := by
    intro phi psi hphi hpsi
    refine ⟨hphi.1.add hpsi.1, ?_⟩
    intro r hr q hq
    simp only [Pi.add_apply, hphi.2 r hr q hq, hpsi.2 r hr q hq, mul_add]
  smul_mem' := by
    intro c phi hphi
    refine ⟨contDiffOn_const.smul hphi.1, ?_⟩
    intro r hr q hq
    simp only [Pi.smul_apply, smul_eq_mul, hphi.2 r hr q hq]
    ring

/-! # Linearity of the C² homogeneous Bellman image -/

section
variable {alpha : ℝ} {phi psi : (ℝ × ℝ) → ℝ} (hf : IsBellmanHomogeneous alpha phi)
  (hg : IsBellmanHomogeneous alpha psi) (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet)
include hf hg hq

/-- The first directional derivative respects addition on the punctured carrier. -/
theorem bellman_directional_add e :
    fderiv ℝ (phi + psi) q e = fderiv ℝ phi q e + fderiv ℝ psi q e := by
  rw [fderiv_add ((hf.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)) ((hg.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)), add_apply]

/-- The second velocity derivative respects addition on the punctured carrier. -/
theorem bellmanDvv_add :
    bellmanDvv (phi + psi) q = bellmanDvv phi q + bellmanDvv psi q := by
  have he : bellmanDv (phi + psi) =ᶠ[𝓝 q] bellmanDv phi + bellmanDv psi := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    exact bellman_directional_add hf hg z hz (0, 1)
  have hfq := ((hf.directional_contDiffOn (0, 1)).contDiffAt
    (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt (by norm_num)
  have hgq := ((hg.directional_contDiffOn (0, 1)).contDiffAt
    (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt (by norm_num)
  change DifferentiableAt ℝ (bellmanDv phi) q at hfq
  change DifferentiableAt ℝ (bellmanDv psi) q at hgq
  unfold bellmanDvv
  rw [he.fderiv_eq, fderiv_add hfq hgq, add_apply]

end

/-- Scalar multiplication commutes with the second velocity derivative. -/
theorem bellmanDvv_smul c phi q :
    bellmanDvv (c • phi) q = c * bellmanDvv phi q := by
  have he : bellmanDv (c • phi) = c • bellmanDv phi := by
    funext z
    simp [bellmanDv, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  simp [bellmanDvv, he, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- The continuous operator image is a linear map from the actual homogeneous space. -/
def bellmanImageLinearMap (alpha lam Lam : ℝ) :
    bellmanHomogeneousSpace alpha →ₗ[ℝ] C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) where
  toFun phi := bellmanImage lam Lam phi.val phi.property
  map_add' phi psi := by
    ext w
    change bellmanOperator w.2.val (phi.val + psi.val) w.1.val =
      bellmanOperator w.2.val phi.val w.1.val + bellmanOperator w.2.val psi.val w.1.val
    unfold bellmanOperator bellmanDx
    rw [bellman_directional_add phi.property psi.property _ w.1.ne_zero,
      bellmanDvv_add phi.property psi.property _ w.1.ne_zero]
    ring
  map_smul' c phi := by
    ext w
    change bellmanOperator w.2.val (c • phi.val) w.1.val =
      c * bellmanOperator w.2.val phi.val w.1.val
    unfold bellmanOperator bellmanDx
    rw [fderiv_const_smul_field, bellmanDvv_smul]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
    ring

/-- The literal image subspace in the source's uniform function space. -/
def bellmanImageSpace (alpha lam Lam : ℝ) :
    Submodule ℝ C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) :=
  (bellmanImageLinearMap alpha lam Lam).range

/-- Membership in the image means exactly that a C² homogeneous witness produces it. -/
theorem mem_bellmanImageSpace_iff alpha lam Lam
    f :
    f ∈ bellmanImageSpace alpha lam Lam ↔
      ∃ phi, ∃ h : IsBellmanHomogeneous alpha phi,
        bellmanImage lam Lam phi h = f := by
  constructor
  · rintro ⟨phi, hphi⟩
    exact ⟨phi.val, phi.property, hphi⟩
  · rintro ⟨phi, hphi, he⟩
    exact ⟨⟨phi, hphi⟩, he⟩

end HypoellipticAleksandrov.KineticAleksandrov
