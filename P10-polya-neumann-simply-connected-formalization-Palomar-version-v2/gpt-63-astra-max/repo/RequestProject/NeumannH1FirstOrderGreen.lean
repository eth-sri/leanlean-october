module
public import RequestProject.TraceH1

/-!
# Green identities on the form domain

Split the complex Green identity into coordinate identities (the test
function may be complex). Extend by density once, then test against the
two first derivatives to recover the conormal formula.
-/
@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace ComplexConjugate

local notation "J" => Ioc (0:ℝ) (2*π)
variable {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
  {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {φ : ℂ → ℂ}
local notation "Tr" => h1BoundaryTrace hb hL hγ

private def n (i : Fin 2) (z : ℂ) : ℝ := if i = 0 then z.im else -z.re

private lemma n_vel (z : ℂ) : Complex.I * n 0 z - n 1 z = z := by
  simp [n, mul_comm Complex.I, add_comm]

include hγ in
private lemma bmem (hφ : TestFunction univ φ) (i : Fin 2) :
    MemLp (fun t => φ (γ t) * n i (deriv γ t)) 2 (volume.restrict J) := by
  obtain ⟨K,hK⟩ := hγ.lipschitz
  obtain ⟨C,hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hm : Continuous (n i) := by unfold n; split <;> fun_prop
  refine MemLp.of_bound (((hφ.1.continuous.comp hK.continuous).measurable.mul
    (Complex.measurable_ofReal.comp (hm.measurable.comp (measurable_deriv γ)))).aestronglyMeasurable)
    (C*K) (Eventually.of_forall fun t => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul (hC _) (le_trans ?_ (norm_deriv_le_of_lipschitzWith hK t)) (by positivity)
    ((norm_nonneg _).trans (hC 0))
  unfold n; split
  · exact Complex.abs_im_le_norm _
  rw [abs_neg]; exact Complex.abs_re_le_norm _

include hb hL hγ in
private lemma smooth_coord (hφ : TestFunction univ φ) (i : Fin 2) :
    (∫ z in Ω, dirD φ (coordDir i) z) = ∫ t in J, φ (γ t) * n i (deriv γ t) := by
  have key {p} (hp : TestFunction univ p) :
      Complex.I * (∫ z in Ω, dirD p 1 z) - (∫ z in Ω, dirD p Complex.I z) =
      Complex.I * (∫ t in J, p (γ t) * n 0 (deriv γ t)) - ∫ t in J, p (γ t) * n 1 (deriv γ t) := by
    have hi v : IntegrableOn (dirD p v) Ω := memLp_one_iff_integrable.mp ((hp.dirD v).memLp' 1)
    have h := integral_boundary_eq_dbar hL hγ hp
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    have hb i := (bmem hγ hp i).integrable one_le_two
    rw [← integral_const_mul,← integral_sub ((hi 1).const_mul _) (hi _),
      ← integral_const_mul,← integral_sub ((hb 0).const_mul _) (hb 1)]
    refine Eq.trans ?_ (h.symm.trans ?_)
    · rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      unfold dbar dirD; ring_nf; simp only [Complex.I_sq]; ring
    exact integral_congr_ae (Eventually.of_forall fun t => by
      dsimp only; nth_rw 1 [← n_vel (deriv γ t)]; ring)
  have h₁ := key hφ
  have h₂ := congrArg (conj : ℂ → ℂ) (key hφ.conj)
  simp only [map_sub,map_mul,Complex.conj_I,← integral_conj,dirD_conj (hφ.1.of_le (by simp)),
    Complex.conj_conj, Complex.conj_ofReal] at h₂
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · apply mul_left_cancel₀ Complex.I_ne_zero
    change Complex.I * (∫ z in Ω, dirD φ 1 z) = _
    linear_combination h₁ / 2 - h₂ / 2
  · change (∫ z in Ω, dirD φ Complex.I z) = _
    linear_combination -h₁ / 2 - h₂ / 2

lemma inner_star_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) (v : Lp ℂ 2 μ) :
    ⟪hf.star.toLp _, v⟫_ℂ = ∫ t, v t * f t ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (hf.star.coeFn_toLp.mono fun t ht => ?_)
  simp [RCLike.inner_apply, ht]

include hb hL hγ in
private theorem green_coord (hφ : TestFunction univ φ) (i : Fin 2) (u : NeumannH1 Ω) :
    (∫ z in Ω, h1Gradient Ω i u z * φ z) + (∫ z in Ω, h1Value Ω u z * dirD φ (coordDir i) z) =
      ∫ t in J, Tr u t * (φ (γ t) * n i (deriv γ t)) := by
  have hm := bmem hγ hφ i
  rw [← inner_conj_test_toLp hφ,← inner_conj_test_toLp (hφ.dirD _),← inner_star_Lp hm]
  refine (dense_smooth Ω).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  rw [inner_conj_test_toLp hφ,inner_conj_test_toLp (hφ.dirD _),inner_star_Lp hm,
    ← integral_add (integrable_mul_test (Lp.memLp _) hφ) (integrable_mul_test (Lp.memLp _) (hφ.dirD _))]
  refine Eq.trans ?_ ((smooth_coord hb hL hγ (f.property.mul hφ) i).trans ?_)
  · rw [h1Value_smoothTraceH1,h1Gradient_smoothTraceH1]
    apply integral_congr_ae
    filter_upwards [(smoothTraceTests_memLp Ω f).coeFn_toLp,
      (smoothTraceTests_memLp_deriv Ω f i).coeFn_toLp] with z hv hd
    rw [hv,hd,dirD,dirD,fderiv_fun_mul (f.property.1.differentiable (by simp) z)
      (hφ.1.differentiable (by simp) z)]
    simp [mul_comm,add_comm]
  · apply integral_congr_ae
    filter_upwards [h1BoundaryTrace_smooth_ae hb hL hγ f] with t ht
    rw [ht,mul_assoc]

private lemma bint (hφ : TestFunction univ φ) (i : Fin 2) (u : NeumannH1 Ω) :
    IntegrableOn (fun t => Tr u t * (φ (γ t) * n i (deriv γ t))) J :=
  (Lp.memLp (Tr u)).integrable_mul (bmem hγ hφ i)

theorem h1_firstOrder_green (hφ : TestFunction univ φ) (u : NeumannH1 Ω) :
    Complex.I * ((∫ z in Ω, h1Gradient Ω 0 u z * φ z) + ∫ z in Ω, h1Value Ω u z * dirD φ (coordDir 0) z) -
      ((∫ z in Ω, h1Gradient Ω 1 u z * φ z) + ∫ z in Ω, h1Value Ω u z * dirD φ (coordDir 1) z) =
      ∫ t in J, Tr u t * (φ (γ t) * deriv γ t) := by
  rw [green_coord hb hL hγ hφ, green_coord hb hL hγ hφ,← integral_const_mul,
    ← integral_sub ((bint hb hL hγ hφ 0 u).const_mul _) (bint hb hL hγ hφ 1 u)]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only; nth_rw 3 [← n_vel (deriv γ t)]; ring)

theorem h1_doubleLayer_green (hφ : TestFunction univ φ) (u : NeumannH1 Ω) :
    (∫ z in Ω, h1Value Ω u z * lap φ z) +
      (∑ i : Fin 2, ∫ z in Ω, h1Gradient Ω i u z * dirD φ (coordDir i) z) =
        ∫ t in J, Tr u t * fderiv ℝ φ (γ t) (-(Complex.I * deriv γ t)) := by
  have hi v := integrable_mul_test (Lp.memLp (h1Value Ω u)) ((hφ.dirD v).dirD v)
  simp only [lap, mul_add, integral_add (hi _) (hi _), Fin.sum_univ_two]
  rw [add_comm,add_add_add_comm]
  erw [green_coord hb hL hγ (hφ.dirD _) 0,green_coord hb hL hγ (hφ.dirD _) 1,
    ← integral_add (bint hb hL hγ (hφ.dirD _) _ _) (bint hb hL hγ (hφ.dirD _) _ _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hn (z : ℂ) : -(Complex.I * z) = n 0 z • (1:ℂ) + n 1 z • Complex.I := by
    apply Complex.ext <;> simp [n,Complex.real_smul]
  dsimp only
  rw [hn, map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  simp [dirD,coordDir]; ring

end PolyaNeumann
end
