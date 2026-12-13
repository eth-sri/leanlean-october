module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Rademacher
public import RequestProject.Picard
public import RequestProject.Defs

/-! # Lipschitz calculus on the parameter interval -/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
noncomputable section
namespace PolyaNeumann
local notation "L" => (2 * π)
local notation "J" => Icc (0 : ℝ) L

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s t : ℝ} {K : NNReal} {f : ℝ → E}

omit [CompleteSpace E] in
lemma lip_primitive {M : ℝ} (hi : IntervalIntegrable f volume s t)
    (h : ∀ x ∈ uIcc s t, ‖f x‖ ≤ M) :
    ∃ K, LipschitzOnWith K (fun x => ∫ y in s..x, f y) (uIcc s t) := by
  have hi' {x} (hx : x ∈ uIcc s t) := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  refine ⟨⟨_,(norm_nonneg _).trans (h _ left_mem_uIcc)⟩,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hi' hx) (hi' hy),Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun z hz =>
    h z (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc hz))

lemma int_deriv (hf : LipschitzOnWith K f (uIcc s t)) : IntervalIntegrable (deriv f) volume s t := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := K) (by simp)
    (stronglyMeasurable_deriv f).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Ioo_ae_eq_Icc (μ := volume) (a := min s t) (b := max s t)).symm]
    with x hx he
  have h := he.mp (uIoc_subset_uIcc hx)
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds h.1 h.2) hf

/-- Reduce the vector-valued FTC to the real one by duality. -/
lemma lip_ftc (hf : LipschitzOnWith K f (uIcc s t))
    (hd : ∀ᵐ x, x ∈ uIcc s t → DifferentiableAt ℝ f x) :
    ∫ x in s..t, deriv f x = f t - f s := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro l
  have h := (l.lipschitzWith.comp_lipschitzOnWith hf).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [map_sub,← l.intervalIntegral_comp_comm (int_deriv hf)]
  refine Eq.trans ?_ h
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with x hx ht
  exact (l.hasFDerivAt.comp_hasDerivAt x (hx (uIoc_subset_uIcc ht)).hasDerivAt).deriv.symm

end

variable {E : Type*} [NormedAddCommGroup E]

def Lip (f : ℝ → E) : Prop := ∃ K, LipschitzOnWith K f J

lemma Lip.cont {f : ℝ → E} (h : Lip f) : ContinuousOn f J := h.choose_spec.continuousOn
lemma Lip.int {f : ℝ → E} (h : Lip f) : IntervalIntegrable f volume 0 L :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le Real.two_pi_pos.le]; exact h.cont)
lemma Lip.sub {f g : ℝ → E} (hf : Lip f) (hg : Lip g) : Lip (fun t => f t - g t) :=
  ⟨_,hf.choose_spec.sub hg.choose_spec⟩

lemma Lip.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} (hf : Lip f) (hg : Lip g) : Lip (fun t => f t * g t) := by
  have h : ContDiff ℝ 1 (fun p : A × A => p.1 * p.2) := by fun_prop
  obtain ⟨_,hm⟩ := h.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn (hf.cont.prodMk hg.cont))
  exact ⟨_,hm.comp (hf.choose_spec.prodMk hg.choose_spec) (mapsTo_image _ _)⟩

lemma Lip.star [StarAddMonoid E] [NormedStarGroup E] {f : ℝ → E} (hf : Lip f) :
    Lip (fun t => star (f t)) := by
  refine ⟨hf.choose,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, ← star_sub,norm_star,← dist_eq_norm]
  exact hf.choose_spec.dist_le_mul x hx y hy

lemma ae_Ioo : ∀ᵐ t : ℝ, t ∈ J → t ∈ Ioo 0 L :=
  (Ioo_ae_eq_Icc (μ := volume)).symm.mono fun _ h => h.mp

variable [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}

lemma Lip.int_deriv (hf : Lip f) : IntervalIntegrable (deriv f) volume 0 L :=
  PolyaNeumann.int_deriv (by rw [uIcc_of_le Real.two_pi_pos.le]; exact hf.choose_spec :
    LipschitzOnWith hf.choose f (uIcc 0 L))

lemma Lip.ftc_ae (hf : Lip f) {g : ℝ → E} (hd : ∀ᵐ t, t ∈ J → HasDerivAt f (g t) t)
    {s t} (hs : s ∈ J) (ht : t ∈ J) : ∫ x in s..t, g x = f t - f s := by
  have h := uIcc_subset_Icc hs ht
  rw [← lip_ftc (hf.choose_spec.mono h) (hd.mono fun _ hx h' => (hx (h h')).differentiableAt)]
  exact intervalIntegral.integral_congr_ae
    (hd.mono fun x hx hm => (hx (h (uIoc_subset_uIcc hm))).deriv.symm)

lemma Lip.differentiable {f : ℝ → ℂ} (hf : Lip f) : ∀ᵐ x, x ∈ J → DifferentiableAt ℝ f x := by
  filter_upwards [ae_Ioo, (ae_restrict_iff' measurableSet_Icc).mp
    (hf.choose_spec.ae_differentiableWithinAt measurableSet_Icc)] with x hi hx h
  exact (hx h).differentiableAt (Icc_mem_nhds (hi h).1 (hi h).2)

lemma Lip.ftc {f : ℝ → ℂ} (hf : Lip f) {s t} (hs : s ∈ J) (ht : t ∈ J) :
    ∫ x in s..t, deriv f x = f t - f s :=
  hf.ftc_ae (hf.differentiable.mono fun _ h ht => (h ht).hasDerivAt) hs ht

end PolyaNeumann
