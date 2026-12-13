module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Radial uniqueness

Write Bessel's equation in the variables `m, d = r m'`. Its energy
`W = |d|² + (E r² - c)|m|²` has derivative `2 E r |m|²`. It thus has a
finite limit for a square integrable mode. A positive limit would imply
logarithmic growth of `W + Re(⟨m,d⟩)`, impossible since this is at most
`2W` for large r.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {a b E c : ℝ} {m m' : ℝ → ℂ}

def Bessel (E c : ℝ) (m m' : ℝ → ℂ) (r : ℝ) : Prop :=
  HasDerivAt m (m' r) r ∧ HasDerivAt m' (-(m' r / r) - ((E - c / r ^ 2 : ℝ) : ℂ) * m r) r

private lemma system {r} (h : Bessel E c m m' r) (hr : 0 < r) :
    HasDerivAt m (r⁻¹ • (r • m' r)) r ∧
    HasDerivAt (fun t => t • m' t) (-((E*r^2-c)/r) • m r) r := by
  rw [inv_smul_smul₀ hr.ne']
  refine ⟨h.1, ?_⟩
  convert (hasDerivAt_id' r).fun_smul h.2 using 1
  simp only [Complex.real_smul]; push_cast
  have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp; ring

theorem bessel_unique (ha : 0 < a) (hm : ∀ r ∈ Ioo a b, Bessel E c m m' r)
    {s} (hs : s ∈ Ioo a b) (h0 : m s = 0) (h1 : m' s = 0) : ∀ r ∈ Ioo a b, m r = 0 := by
  let A := ContinuousLinearMap.fst ℝ ℂ ℂ
  let B := ContinuousLinearMap.snd ℝ ℂ ℂ
  let V r := r⁻¹ • B.prod 0 + (-((E*r^2-c)/r)) • (0 : ℂ × ℂ →L[ℝ] ℂ).prod A
  have hc : ContinuousOn V (Icc a b) := by
    have hn : ∀ r ∈ Icc a b, r ≠ 0 := fun r hr => (ha.trans_le hr.1).ne'
    unfold V; fun_prop (disch := exact hn)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hu := ODE_solution_unique_of_mem_Ioo (f := fun r => (m r, r • m' r))
    (g := fun _ => (0:ℂ × ℂ)) (s := fun _ => univ) (v := fun r => V r) (K := K.toNNReal)
    (fun r hr => ((V r).lipschitz.weaken (NNReal.coe_le_coe.mp <|
      (hK r (Ioo_subset_Icc_self hr)).trans (Real.le_coe_toNNReal _))).lipschitzOnWith)
    hs (fun r hr => ⟨by
      obtain ⟨h,h'⟩ := system (hm r hr) (ha.trans hr.1)
      simpa [V,A,B] using h.prodMk h', mem_univ _⟩)
    (fun r _ => ⟨by rw [map_zero]; exact hasDerivAt_const _ _, mem_univ _⟩) (by simp [h0,h1])
  exact fun r hr => congrArg Prod.fst (hu hr)

private lemma increasing {s : ℝ} {f : ℝ → ℝ}
    (h : ∀ r ∈ Ici s, ∃ d, HasDerivAt f d r ∧ 0 ≤ d) : MonotoneOn f (Ici s) :=
  monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun r hr => (h r hr).choose_spec.1.continuousAt.continuousWithinAt)
    (fun r hr => (h r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt)
    fun r hr => by obtain ⟨_,hd,hn⟩ := h r (interior_subset hr); rwa [hd.deriv]

theorem bessel_rellich (hE : 0 < E) (hc : 0 ≤ c) (ha : 0 < a)
    (hm : ∀ r ∈ Ioi a, Bessel E c m m' r)
    (hint : IntegrableOn (fun r => r * ‖m r‖ ^ 2) (Ioi a)) : ∀ r ∈ Ioi a, m r = 0 := by
  let d r := r • m' r
  let Q (r : ℝ) := E*r^2-c
  let W r := ‖d r‖^2 + Q r * ‖m r‖^2
  let P r := ⟪m r,d r⟫_ℝ
  let f r := 2*E * (r * ‖m r‖^2)
  have hi : IntegrableOn f (Ioi a) := hint.const_mul _
  have ht : Tendsto Q atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hE)
  obtain ⟨s,hs,hq⟩ := ((eventually_gt_atTop a).and (ht.eventually (eventually_ge_atTop 1))).exists
  have hs0 := ha.trans hs
  have hw r (hr : s ≤ r) : HasDerivAt W (f r) r := by
    have h := hs0.trans_le hr
    obtain ⟨h1,h2⟩ := system (hm r (hs.trans_le hr)) h
    have h3 := ((hasDerivAt_pow 2 r).const_mul E).sub_const c
    convert h2.norm_sq.add (h3.mul h1.norm_sq) using 1
    simp only [real_inner_smul_right, real_inner_comm (r • m' r) (m r), f]
    field_simp; ring
  have hp r (hr : s ≤ r) : HasDerivAt P ((W r - 2*Q r*‖m r‖^2)/r) r := by
    have h := hs0.trans_le hr
    obtain ⟨h1,h2⟩ := system (hm r (hs.trans_le hr)) h
    convert h1.inner ℝ h2 using 1
    simp only [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,W,Q,d,norm_smul,Real.norm_of_nonneg h.le]
    field_simp; ring
  have hn r (hr : s ≤ r) : 0 ≤ f r := by have := hs0.trans_le hr; unfold f; positivity
  have hmono := increasing (s := s) (fun r hr => ⟨_,hw r hr,hn r hr⟩)
  have hz : W s ≤ 0 := by
    by_contra! hpos
    let F r := W r + P r - W s * Real.log r
    have hf : MonotoneOn F (Ici s) := by
      apply increasing
      intro r hr
      have h := hs0.trans_le hr
      refine ⟨_, ((hw r hr).add (hp r hr)).sub ((Real.hasDerivAt_log h.ne').const_mul (W s)), ?_⟩
      unfold f Q
      field_simp
      nlinarith [hmono le_rfl hr hr, mul_nonneg hc (sq_nonneg ‖m r‖)]
    obtain ⟨r,hr,hrq,hl⟩ := ((eventually_ge_atTop s).and ((ht.eventually (eventually_ge_atTop 1)).and
      ((Real.tendsto_log_atTop.const_mul_atTop hpos).eventually
        (eventually_gt_atTop (2 * (W s + ∫ x in Ioi a, f x) - F s))))).exists
    have hsub : Ioc s r ⊆ Ioi a := fun x hx => hs.trans hx.1
    have hw' : W r - W s ≤ ∫ x in Ioi a, f x := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hw x ((uIcc_of_le hr ▸ hx : x ∈ Icc s r).1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (hi.mono_set hsub)),
        intervalIntegral.integral_of_le hr]
      apply setIntegral_mono_set hi _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have := ha.trans hx; unfold f; positivity
    have hb : P r ≤ W r := by
      unfold W P
      nlinarith [real_inner_le_norm (m r) (d r), sq_nonneg (‖d r‖-‖m r‖),
        mul_le_mul_of_nonneg_right hrq (sq_nonneg ‖m r‖)]
    have := hf le_rfl hr hr
    change F s ≤ W r + P r - _ at this
    linarith
  have h0 : ‖d s‖^2 + Q s * ‖m s‖^2 ≤ 0 := hz
  have hm0 : m s = 0 := by
    by_contra h; exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).not_ge h0
  have hm1 : m' s = 0 := by simpa [hm0, d, hs0.ne'] using h0
  intro r hr
  exact bessel_unique (b := max r s + 1) ha (fun t h => hm t h.1)
    ⟨hs, by linarith [le_max_right r s]⟩ hm0 hm1 r ⟨hr, by linarith [le_max_left r s]⟩

end PolyaNeumann
