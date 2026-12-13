module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

section
open Set
/-- The unit sphere of the source gauge. -/
abbrev BellmanSphere := {q : ℝ × ℝ // bellmanGauge q = 1}

/-- The closed source diffusion interval. -/
abbrev BellmanCoefficient (lam Lam : ℝ) := {b : ℝ // b ∈ Icc lam Lam}

/-- The gauge polynomial is continuous. -/
theorem bellmanGaugePower_continuous : Continuous bellmanGaugePower :=
  (continuous_fst.pow 2).add (continuous_snd.pow 6)

/-- The source gauge is continuous, including at the origin. -/
theorem bellmanGauge_continuous : Continuous bellmanGauge :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 6 : ℝ))).comp
    bellmanGaugePower_continuous

/-- Raising the gauge to the sixth power recovers its polynomial. -/
theorem bellmanGauge_pow_six (q : ℝ × ℝ) :
    bellmanGauge q ^ 6 = bellmanGaugePower q := by
  simpa only [bellmanGauge, one_div, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (bellmanGaugePower_nonneg q) (by decide : (6 : ℕ) ≠ 0)

/-- A point on the anisotropic sphere is away from the origin. -/
theorem BellmanSphere.ne_zero (z : BellmanSphere) : z.val ≠ (0, 0) := by
  intro hz
  have h := z.property
  rw [hz] at h
  norm_num [bellmanGauge, bellmanGaugePower] at h

/-- The source sphere is a compact subset of the literal product plane. -/
theorem bellmanSphere_isCompact : IsCompact {q : ℝ × ℝ | bellmanGauge q = 1} := by
  have hc : IsClosed {q : ℝ × ℝ | bellmanGauge q = 1} :=
    isClosed_eq bellmanGauge_continuous continuous_const
  apply ((isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).of_isClosed_subset hc
  intro q hq
  have hp : q.1 ^ 2 + q.2 ^ 6 = 1 := by
    have h := bellmanGauge_pow_six q
    rw [hq] at h
    simpa only [one_pow, bellmanGaugePower] using h.symm
  have hx : q.1 ^ 2 ≤ 1 := by
    nlinarith only [hp, Even.pow_nonneg (by decide : Even 6) q.2]
  have hv : q.2 ^ 6 ≤ 1 := by nlinarith only [hp, sq_nonneg q.1]
  have hv2 : q.2 ^ 2 ≤ 1 := by
    by_contra h
    have hs := lt_of_not_ge h
    have ht : 1 < (q.2 ^ 2) ^ 3 := one_lt_pow₀ hs (by decide)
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

/-- An ordered coefficient interval contains its left endpoint. -/
theorem bellmanCoefficient_nonempty (lam Lam : ℝ) (h : lam ≤ Lam) :
    Nonempty (BellmanCoefficient lam Lam) := ⟨⟨lam, le_rfl, h⟩⟩

/-- A positive gauge is equivalent to being off the origin. -/
theorem bellmanGauge_pos (q : ℝ × ℝ) (hq : q ≠ (0, 0)) : 0 < bellmanGauge q :=
  Real.rpow_pos_of_pos
    (lt_of_le_of_ne (bellmanGaugePower_nonneg q)
      (Ne.symm ((bellmanGaugePower_eq_zero_iff q).not.mpr hq))) _

/-- The gauge is nonnegative everywhere. -/
theorem bellmanGauge_nonneg (q : ℝ × ℝ) : 0 ≤ bellmanGauge q :=
  Real.rpow_nonneg (bellmanGaugePower_nonneg q) _

private theorem abs_le_of_even_pow_bound (x C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (hn : n ≠ 0) (he : Even n) (hx : x ^ n ≤ C) : |x| ≤ C + 1 := by
  rcases le_or_gt |x| 1 with h | h
  · exact h.trans (by linarith only [hC])
  · have hp := le_self_pow₀ h.le hn
    rw [he.pow_abs] at hp
    exact hp.trans (hx.trans (by linarith))

/-- Polynomial sublevel sets are compact in the literal ambient product plane. -/
theorem bellmanGaugePower_sublevel_isCompact (C : ℝ) (hC : 0 ≤ C) :
    IsCompact {q : ℝ × ℝ | bellmanGaugePower q ≤ C} := by
  have hc : IsClosed {q : ℝ × ℝ | bellmanGaugePower q ≤ C} :=
    isClosed_le bellmanGaugePower_continuous continuous_const
  apply ((isCompact_Icc : IsCompact (Icc (-C - 1) (C + 1))).prod
    (isCompact_Icc : IsCompact (Icc (-C - 1) (C + 1)))).of_isClosed_subset hc
  intro q hq
  have hx : q.1 ^ 2 ≤ C := by
    have hv := Even.pow_nonneg (by decide : Even 6) q.2
    change q.1 ^ 2 + q.2 ^ 6 ≤ C at hq
    linarith only [hq, hv]
  have hv : q.2 ^ 6 ≤ C := by
    change q.1 ^ 2 + q.2 ^ 6 ≤ C at hq
    linarith only [hq, sq_nonneg q.1]
  have hx' := abs_le_of_even_pow_bound q.1 C hC 2 (by decide) (by decide) hx
  have hv' := abs_le_of_even_pow_bound q.2 C hC 6 (by decide) (by decide) hv
  rcases abs_le.mp hx' with ⟨hxl, hxu⟩
  rcases abs_le.mp hv' with ⟨hvl, hvu⟩
  exact ⟨⟨by linarith only [hxl], hxu⟩, ⟨by linarith only [hvl], hvu⟩⟩

/-- The closed anisotropic shell is compact in the ambient plane. -/
theorem bellmanGauge_shell_isCompact (a b : ℝ) :
    IsCompact {q : ℝ × ℝ | a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b} := by
  have hc : IsClosed {q : ℝ × ℝ | a ≤ bellmanGauge q ∧ bellmanGauge q ≤ b} :=
    (isClosed_le continuous_const bellmanGauge_continuous).inter
      (isClosed_le bellmanGauge_continuous continuous_const)
  apply IsCompact.of_isClosed_subset
    (bellmanGaugePower_sublevel_isCompact (max 0 (b ^ 6)) (le_max_left _ _)) hc
  intro q hq
  change bellmanGaugePower q ≤ max 0 (b ^ 6)
  rw [← bellmanGauge_pow_six]
  exact (pow_le_pow_left₀ (bellmanGauge_nonneg q) hq.2 6).trans (le_max_right _ _)

/-- The polynomial gauge is smooth on the whole ambient plane. -/
theorem bellmanGaugePower_contDiff : ContDiff ℝ (⊤ : ℕ∞) bellmanGaugePower :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 6)
end

section
open Set Filter Topology
/-- The open punctured product plane. -/
def bellmanPuncturedSet : Set (ℝ × ℝ) := {q | q ≠ (0, 0)}

/-- The literal C² homogeneity property used in the source separation argument. -/
def IsBellmanHomogeneous (alpha : ℝ) (phi : (ℝ × ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 phi bellmanPuncturedSet ∧
    ∀ r : ℝ, 0 < r → ∀ q ∈ bellmanPuncturedSet,
      phi (bellmanPlaneDilation r q) = r ^ alpha * phi q

section
variable (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ)
include phi q

/-- The position directional derivative. -/
def bellmanDx : ℝ :=
  fderiv ℝ phi q (1, 0)

/-- The velocity directional derivative. -/
def bellmanDv : ℝ :=
  fderiv ℝ phi q (0, 1)

/-- The second velocity derivative. -/
def bellmanDvv : ℝ :=
  fderiv ℝ (bellmanDv phi) q (0, 1)

end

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
theorem IsBellmanHomogeneous.directional_contDiffOn (e : ℝ × ℝ) :
    ContDiffOn ℝ 1 (fun q => fderiv ℝ phi q e) bellmanPuncturedSet := by
  exact (h.1.fderiv_of_isOpen bellmanPuncturedSet_isOpen (by norm_num)).clm_apply
    contDiffOn_const

/-- Each first jet is continuous on the source carrier. -/
theorem IsBellmanHomogeneous.dx_continuousOn :
    ContinuousOn (bellmanDx phi) bellmanPuncturedSet :=
  (h.directional_contDiffOn (1, 0)).continuousOn

/-- The second velocity jet is continuous on the source carrier. -/
theorem IsBellmanHomogeneous.dvv_continuousOn :
    ContinuousOn (bellmanDvv phi) bellmanPuncturedSet := by
  exact ((h.directional_contDiffOn (0, 1)).fderiv_of_isOpen
    bellmanPuncturedSet_isOpen (m := 0) (by norm_num)).continuousOn.clm_apply
    continuousOn_const

end

/-- The Bellman expression is continuous on the sphere and coefficient interval. -/
theorem IsBellmanHomogeneous.image_continuous {alpha lam Lam : ℝ}
    {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) :
    Continuous (fun w : BellmanSphere × BellmanCoefficient lam Lam =>
      bellmanOperator w.2.val phi w.1.val) := by
  have hz : Continuous (fun w : BellmanSphere × BellmanCoefficient lam Lam => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hm : MapsTo (fun w : BellmanSphere × BellmanCoefficient lam Lam => w.1.val)
      univ bellmanPuncturedSet := fun w _ => w.1.ne_zero
  have hx := h.dx_continuousOn.comp hz.continuousOn hm
  have hv := h.dvv_continuousOn.comp hz.continuousOn hm
  exact ((continuous_snd.comp hz).mul (continuousOn_univ.mp hx)).add
    ((continuous_subtype_val.comp continuous_snd).mul (continuousOn_univ.mp hv))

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

section
variable {alpha : ℝ} {phi psi : (ℝ × ℝ) → ℝ} (hf : IsBellmanHomogeneous alpha phi) (hg : IsBellmanHomogeneous alpha psi) (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet)
include hf hg hq

/-- The first directional derivative respects addition on the punctured carrier. -/
theorem bellman_directional_add (e : ℝ × ℝ) :
    fderiv ℝ (phi + psi) q e = fderiv ℝ phi q e + fderiv ℝ psi q e := by
  have hfq := (hf.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)
  have hgq := (hg.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)
  rw [fderiv_add hfq hgq, add_apply]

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
theorem bellmanDvv_smul (c : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) :
    bellmanDvv (c • phi) q = c * bellmanDvv phi q := by
  have he : bellmanDv (c • phi) = c • bellmanDv phi := by
    funext z
    simp only [bellmanDv, fderiv_const_smul_field, Pi.smul_apply,
      smul_apply, smul_eq_mul]
  simp only [bellmanDvv, he, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_eq_mul]

section
variable (alpha lam Lam : ℝ)
include alpha lam Lam

/-- The continuous operator image is a linear map from the actual homogeneous space. -/
def bellmanImageLinearMap :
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
    simp
    ring

/-- The literal image subspace in the source's uniform function space. -/
def bellmanImageSpace :
    Submodule ℝ C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) :=
  (bellmanImageLinearMap alpha lam Lam).range

/-- Membership in the image means exactly that a C² homogeneous witness produces it. -/
theorem mem_bellmanImageSpace_iff
    (f : C(BellmanSphere × BellmanCoefficient lam Lam, ℝ)) :
    f ∈ bellmanImageSpace alpha lam Lam ↔
      ∃ phi : (ℝ × ℝ) → ℝ, ∃ h : IsBellmanHomogeneous alpha phi,
        bellmanImage lam Lam phi h = f := by
  constructor
  · rintro ⟨phi, hphi⟩
    exact ⟨phi.val, phi.property, hphi⟩
  · rintro ⟨phi, hphi, he⟩
    exact ⟨⟨phi, hphi⟩, he⟩
end

end

section
open Set MeasureTheory
/-- Failure of a strictly positive homogeneous image gives one annihilating probability. -/
theorem exists_annihilating_bellman_probability (lam Lam alpha : ℝ)
    (_hlam : 0 < lam) (_hLam : lam ≤ Lam) (_ha : 0 < alpha) (_ha1 : alpha < 1)
    (hno : ¬ ∃ phi : (ℝ × ℝ) → ℝ, IsBellmanHomogeneous alpha phi ∧
      ∀ z : BellmanSphere, ∀ b : BellmanCoefficient lam Lam,
        0 < bellmanOperator b.val phi z.val) :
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
end

/-- The Gaussian is defined only at strictly positive times. -/
abbrev BellmanPositiveTime := {t : ℝ // 0 < t}

variable (t : BellmanPositiveTime) (X v : ℝ)

/-- The exponent of the diffusivity-one joint position-velocity kernel. -/
def bellmanGaussianExponent (t : BellmanPositiveTime) (q : ℝ × ℝ) : ℝ :=
  -3 * q.1 ^ 2 / t.val ^ 3 + 3 * q.1 * q.2 / t.val ^ 2 - q.2 ^ 2 / t.val

/-- The covariance-normalized diffusivity-one Kolmogorov kernel. -/
def bellmanGaussianKernel (t : BellmanPositiveTime) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) * Real.exp (bellmanGaussianExponent t q)

/-- Completion of the square identifies the Gaussian decay. -/
theorem bellmanGaussianExponent_eq (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianExponent t q =
      -3 / t.val ^ 3 * (q.1 - t.val * q.2 / 2) ^ 2 - q.2 ^ 2 / (4 * t.val) := by
  dsimp [bellmanGaussianExponent]
  field_simp [ne_of_gt t.property]
  ring

/-- The exponent is nonpositive. -/
theorem bellmanGaussianExponent_nonpos (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianExponent t q ≤ 0 := by
  rw [bellmanGaussianExponent_eq]
  have h₁ : 0 ≤ 3 / t.val ^ 3 :=
    div_nonneg (by norm_num) (pow_nonneg t.property.le 3)
  have h₂ : 0 ≤ q.2 ^ 2 / (4 * t.val) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) t.property.le)
  rw [neg_div, neg_mul]
  exact sub_nonpos.mpr ((neg_nonpos.mpr
    (mul_nonneg h₁ (sq_nonneg _))).trans h₂)

/-- The kernel is strictly positive. -/
theorem bellmanGaussianKernel_pos (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    0 < bellmanGaussianKernel t q := by
  unfold bellmanGaussianKernel
  exact mul_pos (div_pos (Real.sqrt_pos.2 (by norm_num))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos t.property 2)))
    (Real.exp_pos _)

/-- The kernel is bounded by its Gaussian prefactor. -/
theorem bellmanGaussianKernel_le (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianKernel t q ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) := by
  unfold bellmanGaussianKernel
  have hc : 0 ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) := by positivity
  calc
    _ ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (bellmanGaussianExponent_nonpos t q)) hc
    _ = _ := mul_one _

/-- Parabolic rescaling of positive time. -/
def bellmanScaledTime (r : ℝ) (hr : 0 < r) (t : BellmanPositiveTime) :
    BellmanPositiveTime := ⟨r ^ 2 * t.val, mul_pos (pow_pos hr 2) t.property⟩

/-- The exponent is invariant under the joint time and kinetic dilation. -/
theorem bellmanGaussianExponent_scaling (r : ℝ) (hr : 0 < r)
    (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianExponent (bellmanScaledTime r hr t) (bellmanPlaneDilation r q) =
      bellmanGaussianExponent t q := by
  dsimp [bellmanGaussianExponent, bellmanScaledTime, bellmanPlaneDilation]
  field_simp [ne_of_gt t.property, ne_of_gt hr]

/-- The explicit kernel scales with the position-velocity homogeneous dimension four. -/
theorem bellmanGaussianKernel_scaling (r : ℝ) (hr : 0 < r)
    (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianKernel (bellmanScaledTime r hr t) (bellmanPlaneDilation r q) =
      r⁻¹ ^ 4 * bellmanGaussianKernel t q := by
  simp only [bellmanGaussianKernel, bellmanGaussianExponent_scaling]
  dsimp [bellmanScaledTime]
  field_simp [ne_of_gt t.property, ne_of_gt hr]

/-- The exponent's position derivative. -/
theorem hasDerivAt_bellmanGaussianExponent_position :
    HasDerivAt (fun x => bellmanGaussianExponent t (x, v))
      (-6 * X / t.val ^ 3 + 3 * v / t.val ^ 2) X := by
  convert ((((hasDerivAt_id X).pow 2).const_mul (-3)).div_const (t.val ^ 3)).add
    ((((hasDerivAt_id X).const_mul 3).mul_const v).div_const (t.val ^ 2)) |>.sub
      (hasDerivAt_const X (v ^ 2 / t.val)) using 1
  · funext x
    rfl
  · dsimp
    ring

/-- The exponent's velocity derivative. -/
theorem hasDerivAt_bellmanGaussianExponent_velocity :
    HasDerivAt (fun y => bellmanGaussianExponent t (X, y))
      (3 * X / t.val ^ 2 - 2 * v / t.val) v := by
  convert ((hasDerivAt_const v (-3 * X ^ 2 / t.val ^ 3)).add
    (((hasDerivAt_id v).const_mul (3 * X)).div_const (t.val ^ 2))).sub
      (((hasDerivAt_id v).pow 2).div_const t.val) using 1
  · funext x
    rfl
  · dsimp
    ring

/-- The kernel's position derivative with the explicit transport sign. -/
theorem hasDerivAt_bellmanGaussianKernel_position :
    HasDerivAt (fun x => bellmanGaussianKernel t (x, v))
      ((-6 * X / t.val ^ 3 + 3 * v / t.val ^ 2) *
        bellmanGaussianKernel t (X, v)) X := by
  convert (hasDerivAt_bellmanGaussianExponent_position t X v).exp.const_mul
    (Real.sqrt 3 / (2 * Real.pi * t.val ^ 2)) using 1
  all_goals simp only [bellmanGaussianKernel]
  ring

/-- The kernel's velocity derivative. -/
theorem hasDerivAt_bellmanGaussianKernel_velocity :
    HasDerivAt (fun y => bellmanGaussianKernel t (X, y))
      ((3 * X / t.val ^ 2 - 2 * v / t.val) * bellmanGaussianKernel t (X, v)) v := by
  convert (hasDerivAt_bellmanGaussianExponent_velocity t X v).exp.const_mul
    (Real.sqrt 3 / (2 * Real.pi * t.val ^ 2)) using 1
  all_goals simp only [bellmanGaussianKernel]
  ring

/-- The pointwise first velocity derivative, as a function identity. -/
theorem deriv_bellmanGaussianKernel_velocity :
    deriv (fun y => bellmanGaussianKernel t (X, y)) v =
      (3 * X / t.val ^ 2 - 2 * v / t.val) * bellmanGaussianKernel t (X, v) :=
  (hasDerivAt_bellmanGaussianKernel_velocity t X v).deriv

/-- The kernel's second velocity derivative. -/
theorem hasDerivAt_deriv_bellmanGaussianKernel_velocity :
    HasDerivAt (fun y => deriv (fun z => bellmanGaussianKernel t (X, z)) y)
      (((3 * X / t.val ^ 2 - 2 * v / t.val) ^ 2 - 2 / t.val) *
        bellmanGaussianKernel t (X, v)) v := by
  have hcoeff : HasDerivAt (fun y : ℝ => 3 * X / t.val ^ 2 - 2 * y / t.val)
      (-2 / t.val) v := by
    convert (hasDerivAt_const v (3 * X / t.val ^ 2)).sub
      (((hasDerivAt_id v).const_mul 2).div_const t.val) using 1
    · funext y
      rfl
    · ring
  simp only [deriv_bellmanGaussianKernel_velocity]
  convert hcoeff.mul (hasDerivAt_bellmanGaussianKernel_velocity t X v) using 1
  ring

/-- The explicit Gaussian is smooth in the spatial variables. -/
theorem contDiff_bellmanGaussianKernel (t : BellmanPositiveTime) :
    ContDiff ℝ (⊤ : ℕ∞) (bellmanGaussianKernel t) := by
  unfold bellmanGaussianKernel bellmanGaussianExponent
  fun_prop

/-- The time derivative of the exponent, computed at a strictly positive time. -/
theorem hasDerivAt_bellmanGaussianExponent_time :
    HasDerivAt (fun s : ℝ => -3 * X ^ 2 / s ^ 3 + 3 * X * v / s ^ 2 - v ^ 2 / s)
      (9 * X ^ 2 / t.val ^ 4 - 6 * X * v / t.val ^ 3 + v ^ 2 / t.val ^ 2) t.val := by
  have ht := ne_of_gt t.property
  convert (((hasDerivAt_const t.val (-3 * X ^ 2)).div
    ((hasDerivAt_id t.val).pow 3) (pow_ne_zero 3 ht)).add
      ((hasDerivAt_const t.val (3 * X * v)).div
        ((hasDerivAt_id t.val).pow 2) (pow_ne_zero 2 ht))).sub
          ((hasDerivAt_const t.val (v ^ 2)).div (hasDerivAt_id t.val) ht) using 1
  · rfl
  · dsimp
    field_simp
    ring

/-- The positive-time Gaussian solves the forward Kolmogorov equation. -/
theorem hasDerivAt_bellmanGaussianKernel_time :
    HasDerivAt (fun s : ℝ => Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
      Real.exp (-3 * X ^ 2 / s ^ 3 + 3 * X * v / s ^ 2 - v ^ 2 / s))
      (-v * deriv (fun x => bellmanGaussianKernel t (x, v)) X +
        deriv (fun y => deriv (fun z => bellmanGaussianKernel t (X, z)) y) v) t.val := by
  have ht := ne_of_gt t.property
  have hpref := (hasDerivAt_const t.val (Real.sqrt 3)).div
    (((hasDerivAt_id t.val).pow 2).const_mul (2 * Real.pi))
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 ht))
  have h := hpref.mul (hasDerivAt_bellmanGaussianExponent_time t X v).exp
  convert h using 1
  · rfl
  · rw [(hasDerivAt_bellmanGaussianKernel_position t X v).deriv,
      (hasDerivAt_deriv_bellmanGaussianKernel_velocity t X v).deriv]
    simp only [bellmanGaussianKernel, bellmanGaussianExponent]
    dsimp
    field_simp
    ring

section
open MeasureTheory Set
/-- Lebesgue measure restricted to positive time, on its actual subtype. -/
def bellmanPositiveTimeVolume : Measure BellmanPositiveTime :=
  Measure.comap Subtype.val (volume.restrict (Ioi (0 : ℝ)))

/-- The positive-time measure is finite on compact subsets. -/
instance bellmanPositiveTimeVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanPositiveTimeVolume := by
  exact IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- The positive-time measure is sigma finite. -/
instance bellmanPositiveTimeVolume_sigmaFinite : SigmaFinite bellmanPositiveTimeVolume := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- Lebesgue measure on the actual punctured position-velocity plane. -/
def bellmanPuncturedVolume : Measure BellmanPuncturedPlane :=
  Measure.comap Subtype.val (volume : Measure (ℝ × ℝ))

/-- The source's nonnegative time-integrated Gaussian density, without a finiteness premise. -/
def bellmanFundamentalDensity (q : BellmanPuncturedPlane) : ENNReal :=
  ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel t q.val) ∂bellmanPositiveTimeVolume

/-- The literal constant-diffusion fundamental measure on the punctured plane. -/
def bellmanFundamentalMeasure : Measure BellmanPuncturedPlane :=
  bellmanPuncturedVolume.withDensity bellmanFundamentalDensity

/-- Joint continuity of the kernel in strictly positive time and spatial position. -/
theorem continuous_bellmanGaussianKernel :
    Continuous (fun w : BellmanPositiveTime × (ℝ × ℝ) =>
      bellmanGaussianKernel w.1 w.2) := by
  have ht : ∀ w : BellmanPositiveTime × (ℝ × ℝ), w.1.val ≠ 0 :=
    fun w => ne_of_gt w.1.property
  unfold bellmanGaussianKernel bellmanGaussianExponent
  fun_prop (disch := aesop)

/-- Measurability of the time-integrated density follows from Tonelli measurability. -/
theorem measurable_bellmanFundamentalDensity : Measurable bellmanFundamentalDensity := by
  have h : Measurable (fun w : BellmanPuncturedPlane × BellmanPositiveTime =>
      ENNReal.ofReal (bellmanGaussianKernel w.2 w.1.val)) := by
    apply ENNReal.measurable_ofReal.comp
    exact continuous_bellmanGaussianKernel.measurable.comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))
  exact h.lintegral_prod_right'
end

section
open MeasureTheory
/-- A fixed directional derivative of a smooth function is smooth. -/
theorem bellman_contDiff_direction {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℝ × ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ f q v) := by fun_prop

section
variable (t : BellmanPositiveTime) (q : ℝ × ℝ)

/-- The Fréchet position derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_position :
    fderiv ℝ (bellmanGaussianKernel t) q (1, 0) =
      (-6 * q.1 / t.val ^ 3 + 3 * q.2 / t.val ^ 2) *
        bellmanGaussianKernel t q := by
  have hf := (contDiff_bellmanGaussianKernel t).differentiable (by simp)
  have h := (hf q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h.unique (hasDerivAt_bellmanGaussianKernel_position t q.1 q.2)

/-- The Fréchet velocity derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_velocity :
    fderiv ℝ (bellmanGaussianKernel t) q (0, 1) =
      (3 * q.1 / t.val ^ 2 - 2 * q.2 / t.val) * bellmanGaussianKernel t q := by
  have hf := (contDiff_bellmanGaussianKernel t).differentiable (by simp)
  have h := (hf q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  exact h.unique (hasDerivAt_bellmanGaussianKernel_velocity t q.1 q.2)

/-- The second Fréchet velocity derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_velocity_twice :
    fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1) =
      ((3 * q.1 / t.val ^ 2 - 2 * q.2 / t.val) ^ 2 - 2 / t.val) *
        bellmanGaussianKernel t q := by
  have hf := (bellman_contDiff_direction (contDiff_bellmanGaussianKernel t) (0, 1))
    |>.differentiable (by simp)
  have h := (hf q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have he : (fun y => fderiv ℝ (bellmanGaussianKernel t) (q.1, y) (0, 1)) =
      (fun y => deriv (fun z => bellmanGaussianKernel t (q.1, z)) y) := by
    funext y
    rw [bellmanGaussianKernel_fderiv_velocity, deriv_bellmanGaussianKernel_velocity]
  change HasDerivAt (fun y => fderiv ℝ (bellmanGaussianKernel t) (q.1, y) (0, 1)) _ _ at h
  rw [he] at h
  exact h.unique (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2)
end

end

section
variable (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
include hg

/-- Multiplication by position has the literal product-rule jet. -/
theorem bellman_position_mul_fderiv (q e : ℝ × ℝ) :
    fderiv ℝ (fun z => z.1 * g z) q e = q.1 * fderiv ℝ g q e + e.1 * g q := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul
    (hg.differentiable (by simp) q).hasFDerivAt
  change HasFDerivAt (fun z => z.1 * g z) _ q at hd
  rw [hd.fderiv]
  change q.1 * fderiv ℝ g q e + e.1 * g q = _
  rfl

/-- The second velocity jet retains the normal position factor. -/
theorem bellman_position_mul_second_velocity (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1)) q (0, 1) =
      q.1 * fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) q (0, 1) := by
  have he : (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1)) =
      (fun z => z.1 * fderiv ℝ g z (0, 1)) := by
    funext z
    rw [bellman_position_mul_fderiv g hg z (0, 1)]
    simp
  rw [he, bellman_position_mul_fderiv _ (bellman_contDiff_direction hg (0, 1))]
  simp

end

end HypoellipticAleksandrov.KineticAleksandrov
