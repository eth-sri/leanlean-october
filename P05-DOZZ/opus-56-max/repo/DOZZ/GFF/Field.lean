module

public import DOZZ.GFF.Energy
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.GFFStructure.CircleVersion
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- An isonormal Gaussian process on a real Hilbert space. -/
theorem exists_isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (W : H →ₗᵢ[ℝ] Lp ℝ 2 P),
      ∀ h, HasGaussianLaw (W h) P ∧ ∫ ω, W h ω ∂P = 0 := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let P : Measure (w → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  have hp (i : w) : MeasurePreserving (fun ω : w → ℝ => ω i) P (gaussianReal 0 1) := measurePreserving_eval_infinitePi _ i
  have hm (i : w) : MemLp (fun ω : w → ℝ => ω i) 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving (hp i)
  let ξ (i : w) : Lp ℝ 2 P := (hm i).toLp
  have hi : iIndepFun (fun (i : w) (ω : w → ℝ) => ω i) P := iIndepFun_infinitePi fun _ => measurable_id
  have hl (i : w) : HasLaw (fun ω : w → ℝ => ω i) (gaussianReal 0 1) P := (hp i).hasLaw
  have h0 (i : w) : ∫ ω, ω i ∂P = 0 := by rw [(hl i).integral_eq, integral_id_gaussianReal]
  have ho : Orthonormal ℝ ξ := orthonormal_iff_ite.2 fun i j => by
    rw [L2.inner_def, integral_congr_ae (((hm i).coeFn_toLp.prodMk (hm j).coeFn_toLp).mono fun ω h => show _ = ω j * ω i by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h; exact congrArg₂ (· * ·) h2 h1)]
    split_ifs with h
    · subst h
      have := (hl i).variance_eq
      rw [variance_of_integral_eq_zero (hl i).aemeasurable (h0 i), variance_id_gaussianReal] at this
      simpa [pow_two] using this
    · rw [(hi.indepFun fun e => h e.symm : IndepFun (fun ω : w → ℝ => ω j) (fun ω => ω i) P).integral_fun_mul_eq_mul_integral
        (hl j).aemeasurable.aestronglyMeasurable (hl i).aemeasurable.aestronglyMeasurable, h0, zero_mul]
  let W := ho.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hW {K : Submodule ℝ (Lp ℝ 2 P)} (hK : IsClosed (K : Set (Lp ℝ 2 P))) (h : ∀ i, ξ i ∈ K) (x : H) : W x ∈ K :=
    hK.mem_of_tendsto (ho.orthogonalFamily.hasSum_linearIsometry (b.repr x)) (.of_forall fun s =>
      Submodule.sum_mem _ fun i _ => by simpa [LinearIsometry.toSpanSingleton_apply] using K.smul_mem _ (h i))
  have hG : IsGaussianProcess (fun i => ⇑(ξ i)) P := (show IsGaussianProcess (fun (i : w) (ω : w → ℝ) => ω i) P from
    ⟨fun I => iIndepFun.hasGaussianLaw (X := fun (i : I) (ω : w → ℝ) => ω i) (fun i => (hl i).hasGaussianLaw)
      (hi.precomp Subtype.val_injective)⟩).congr fun i => (hm i).coeFn_toLp.symm
  refine ⟨_, _, P, inferInstance, W, fun x => ⟨(isGaussianProcess_of_mem_gaussianHilbertSpan hG (fun _ : Unit => W x) fun _ =>
    hW (Submodule.isClosed_topologicalClosure _) (mem_gaussianHilbertSpan ξ) x).hasGaussianLaw_eval (), ?_⟩⟩
  let v : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) 1
  have := hW (Submodule.isClosed_orthogonal (Submodule.span ℝ {v})) (fun i => Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ, integral_congr_ae (hm i).coeFn_toLp, h0])) x
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_indicatorConstLp_one, setIntegral_univ] at this

/-- Signed indicator of the interval between `0` and `a`. -/
def signedStep (a b : ℝ) : ℝ := (Ioi b).indicator 1 a - (Ioi b).indicator 1 0

/-- Signed indicator of the rectangle spanned by `0` and `x`. -/
def rect (x u : ℂ) : ℝ := signedStep x.re u.re * signedStep x.im u.im

theorem measurable_signedStep : Measurable fun p : ℝ × ℝ => signedStep p.1 p.2 := by
  have h {f : ℝ × ℝ → ℝ} (hf : Measurable f) : Measurable fun p : ℝ × ℝ => (Ioi p.2).indicator (1 : ℝ → ℝ) (f p) :=
    Measurable.ite (measurableSet_lt measurable_snd hf) measurable_const measurable_const
  exact (h measurable_fst).sub (h measurable_const)

theorem abs_signedStep_le (a b : ℝ) : |signedStep a b| ≤ 1 := by
  simp only [signedStep, indicator, mem_Ioi, Pi.one_apply]
  split_ifs <;> norm_num

theorem signedStep_eq_zero {a b : ℝ} (h : |a| < |b|) : signedStep a b = 0 := by
  simp only [signedStep, indicator, mem_Ioi, Pi.one_apply]
  grind

/-- Integration by parts against the signed step. -/
theorem integral_deriv_mul_signedStep {ψ : ℝ → ℝ} (h : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (b : ℝ) :
    ∫ a, deriv ψ a * signedStep a b = -ψ b := by
  have hi : Integrable (deriv ψ) := (h.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  have h0 : ∫ a, deriv ψ a = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn (b := b), hs.integral_Iic_deriv_eq h, hs.integral_Ioi_deriv_eq h, add_neg_cancel]
  have h1 a : deriv ψ a * signedStep a b = (Ioi b).indicator (deriv ψ) a - deriv ψ a * (Ioi b).indicator 1 0 := by
    simp only [signedStep, indicator, Pi.one_apply]
    split_ifs <;> ring
  simp only [h1]
  rw [integral_sub (hi.indicator measurableSet_Ioi) (hi.mul_const _), integral_mul_const, h0, integral_indicator measurableSet_Ioi,
    hs.integral_Ioi_deriv_eq h, zero_mul, sub_zero]

theorem measurable_rect : Measurable fun p : ℂ × ℂ => rect p.1 p.2 :=
  (measurable_signedStep.comp ((Complex.measurable_re.comp measurable_fst).prodMk (Complex.measurable_re.comp measurable_snd))).mul
    (measurable_signedStep.comp ((Complex.measurable_im.comp measurable_fst).prodMk (Complex.measurable_im.comp measurable_snd)))

theorem abs_rect_le (x u : ℂ) : |rect x u| ≤ 1 := by
  rw [rect, abs_mul]
  exact (mul_le_mul (abs_signedStep_le _ _) (abs_signedStep_le _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem rect_eq_zero {x u : ℂ} (h : ‖x‖ < ‖u‖) : rect x u = 0 := by
  by_contra hn
  have h1 := le_of_not_gt fun h => hn (by rw [rect, signedStep_eq_zero h, zero_mul] : rect x u = 0)
  have h2 := le_of_not_gt fun h => hn (mul_eq_zero_of_right _ (signedStep_eq_zero (a := x.im) (b := u.im) h) : rect x u = 0)
  have h3 := Complex.sq_norm x
  have h4 := Complex.sq_norm u
  rw [Complex.normSq_apply] at h3 h4
  nlinarith [sq_le_sq.2 h1, sq_le_sq.2 h2, norm_nonneg x, norm_nonneg u]

theorem integral_abs_signedStep_sub (a a' : ℝ) : Integrable (fun b => |signedStep a b - signedStep a' b|) ∧
    ∫ b, |signedStep a b - signedStep a' b| = |a - a'| := by
  have h : (fun b => |signedStep a b - signedStep a' b|) = (Ico (min a a') (max a a')).indicator 1 := by
    ext b
    simp only [signedStep, indicator, mem_Ioi, mem_Ico, Pi.one_apply]
    grind
  rw [h]
  exact ⟨(integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp)), by
    simp [integral_indicator_one, max_sub_min_eq_abs']⟩

theorem integral_complex_prod {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun u : ℂ => f u.re * g u.im) ∧ ∫ u : ℂ, f u.re * g u.im = (∫ a, f a) * ∫ b, g b :=
  ⟨(Complex.volume_preserving_equiv_real_prod.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).2 (hf.mul_prod hg),
    (Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
      fun p : ℝ × ℝ => f p.1 * g p.2).trans (integral_prod_mul f g)⟩

/-- The rectangle indicators are Lipschitz in `L¹` on bounded sets. -/
theorem integral_abs_rect_sub_le {R : ℝ} {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ∫ u, |rect x u - rect y u| ≤ 4 * R * ‖x - y‖ := by
  have hR := (norm_nonneg x).trans hx
  let J : ℝ → ℝ := (Icc (-R) R).indicator 1
  have hJ : Integrable J := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hJ2 : ∫ b, J b = 2 * R := by simp [J, integral_indicator_one, two_mul, hR]
  have hs {a b : ℝ} (ha : |a| ≤ R) : |signedStep a b| ≤ J b := by
    by_cases hb : b ∈ Icc (-R) R
    · simpa [J, hb] using abs_signedStep_le a b
    · rw [signedStep_eq_zero (ha.trans_lt (not_le.1 fun h => hb (abs_le.1 h)))]
      simp [J, hb]
  obtain ⟨h1, h2⟩ := integral_abs_signedStep_sub x.re y.re
  obtain ⟨h3, h4⟩ := integral_abs_signedStep_sub x.im y.im
  obtain ⟨h5, h6⟩ := integral_complex_prod h1 hJ
  obtain ⟨h7, h8⟩ := integral_complex_prod hJ h3
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h5.add h7) (ae_of_all _ fun u => ?_)).trans ?_
  · have := hs (b := u.im) ((Complex.abs_im_le_norm x).trans hx)
    have := hs (b := u.re) ((Complex.abs_re_le_norm y).trans hy)
    calc |rect x u - rect y u| = |(signedStep x.re u.re - signedStep y.re u.re) * signedStep x.im u.im +
          signedStep y.re u.re * (signedStep x.im u.im - signedStep y.im u.im)| := by unfold rect; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left ‹_› (abs_nonneg _)) (mul_le_mul_of_nonneg_right ‹_› (abs_nonneg _)))
  · rw [integral_add' h5 h7, h6, h8, h2, h4, hJ2]
    have := Complex.abs_re_le_norm (x - y)
    have := Complex.abs_im_le_norm (x - y)
    simp only [Complex.sub_re, Complex.sub_im] at *
    nlinarith

/-- The mixed second derivative of a test function. -/
def mixedDeriv (f : TestFn) : TestFn :=
  TestFunction.lineDerivCLM ℝ (1 : ℂ) (TestFunction.lineDerivCLM ℝ Complex.I f : TestFn)

/-- A test function is recovered from its mixed derivative by pairing with rectangles. -/
theorem integral_mixedDeriv_mul_rect (f : TestFn) (u : ℂ) : ∫ x, mixedDeriv f x * rect x u = f u := by
  have hd (g : TestFn) (v z : ℂ) (t : ℝ) : (TestFunction.lineDerivCLM ℝ v g : TestFn) (z + t • v) = deriv (fun s : ℝ => g (z + s • v)) t := by
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, lineDeriv]
    simp only [add_assoc, ← add_smul]
    exact (deriv_comp_const_add (f := fun s : ℝ => g (z + s • v)) t 0).trans (by rw [add_zero])
  have hc (g : TestFn) (z v : ℂ) (hv : v ≠ 0) : ContDiff ℝ 1 (fun s : ℝ => g (z + s • v)) ∧ HasCompactSupport fun s : ℝ => g (z + s • v) :=
    ⟨(g.contDiff.of_le (by exact_mod_cast le_top)).comp (by fun_prop), g.hasCompactSupport.comp_isClosedEmbedding
      ((Homeomorph.addLeft z).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv))⟩
  have h1 (g : TestFn) (z v : ℂ) (hv : v ≠ 0) (b : ℝ) :
      ∫ a : ℝ, (TestFunction.lineDerivCLM ℝ v g : TestFn) (z + a • v) * signedStep a b = -g (z + b • v) := by
    simp only [hd]
    exact integral_deriv_mul_signedStep (hc g z v hv).1 (hc g z v hv).2 b
  have hi : Integrable fun x => mixedDeriv f x * rect x u :=
    ((mixedDeriv f).contDiff.continuous.integrable_of_hasCompactSupport (mixedDeriv f).hasCompactSupport).mul_bdd (c := 1)
      (measurable_rect.comp measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun x => abs_rect_le x u)
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← hp.integral_comp he, Measure.volume_eq_prod, integral_prod_symm (fun p : ℝ × ℝ => mixedDeriv f (Complex.measurableEquivRealProd.symm p) *
    rect (Complex.measurableEquivRealProd.symm p) u) ((hp.integrable_comp_emb he).2 hi)]
  have h2 (b : ℝ) : ∫ a : ℝ, mixedDeriv f (Complex.measurableEquivRealProd.symm (a, b)) * rect (Complex.measurableEquivRealProd.symm (a, b)) u =
      -((TestFunction.lineDerivCLM ℝ Complex.I f : TestFn) (u.re • (1 : ℂ) + b • Complex.I) * signedStep b u.im) := by
    have h3 (a : ℝ) : Complex.measurableEquivRealProd.symm (a, b) = b • Complex.I + a • (1 : ℂ) := by
      apply Complex.ext <;> simp
    have h4 (a : ℝ) : rect (Complex.measurableEquivRealProd.symm (a, b)) u = signedStep a u.re * signedStep b u.im := by simp [rect]
    simp only [h4, ← mul_assoc, integral_mul_const]
    simp only [h3, mixedDeriv, h1 _ _ _ one_ne_zero]
    rw [add_comm, neg_mul]
  simp only [h2, integral_neg, h1 f _ _ Complex.I_ne_zero, neg_neg]
  congr 1
  apply Complex.ext <;> simp

/-- A probability space carrying the Gaussian free field pinned on the equator. The field is the mixed second
derivative of a continuous Gaussian field indexed by rectangles. -/
theorem exists_equatorGFF :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Distr), IsEquatorGFF P X := by
  obtain ⟨Ω, _, P, _, W, hW⟩ := exists_isonormal (Lp ℝ 2 scaleMeasure)
  let h (x : ℂ) := equatorVec (rect x)
  have hb {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) : IsBoundedDensity R 1 (rect x) :=
    ⟨measurable_rect.comp measurable_prodMk_left, abs_rect_le x, fun u hu => rect_eq_zero (hx.trans_lt hu)⟩
  have hLip {R : ℝ} (hR : 1 ≤ R) : ∃ K, 0 ≤ K ∧ ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖h x - h y‖ ^ 2 ≤ K * ‖x - y‖ := by
    obtain ⟨K, hK⟩ := exists_energy_bound hR 2
    refine ⟨|K| * (4 * R), by positivity, fun x y hx hy => ?_⟩
    have hd : IsBoundedDensity R 2 (fun u => rect x u + -1 * rect y u) := ⟨(hb hx).1.add ((hb hy).1.const_mul _), fun u => by
      have := abs_le.1 (abs_rect_le x u); have := abs_le.1 (abs_rect_le y u); exact abs_le.2 (by constructor <;> linarith),
      fun u hu => by simp [(hb hx).2.2 u hu, (hb hy).2.2 u hu]⟩
    have e : h x - h y = equatorVec (fun u => rect x u + -1 * rect y u) := by
      rw [equatorVec_add_mul hR (hb hx) (hb hy), neg_one_smul, sub_eq_add_neg]
    rw [e, ← real_inner_self_eq_norm_sq, inner_equatorVec hR hd hd]
    refine (le_abs_self _).trans ((hK _ hd).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (integral_nonneg fun _ => abs_nonneg _)).trans ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    simpa [neg_one_mul, ← sub_eq_add_neg] using integral_abs_rect_sub_le hx hy
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨K, -, hK⟩ := hLip (by linarith [norm_nonneg x] : 1 ≤ ‖x‖ + 1)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      ((by fun_prop : Continuous fun y => √(K * ‖y - x‖)).tendsto' x 0 (by simp)))
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    exact Real.le_sqrt_of_sq_le (hK y x (by linarith [norm_le_norm_add_norm_sub' y x, mem_ball_iff_norm.1 hy]) (by linarith))
  have hvar v : ∫ ω, W v ω ^ 2 ∂P = ‖v‖ ^ 2 := by
    rw [← W.norm_map v, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [pow_two]
  obtain ⟨U, hUm, hUc, hU⟩ := exists_continuous_gaussian_modification (P := P) (X := fun t => ⇑(W (h t.1)))
    (fun t => (Lp.stronglyMeasurable _).measurable) isOpen_univ fun t _ => by
      obtain ⟨K, hK0, hK⟩ := hLip (by linarith [norm_nonneg t.1] : 1 ≤ ‖t.1‖ + 1)
      refine ⟨Metric.ball t 1, Metric.ball_mem_nhds t one_pos, K, fun s hs s' hs' => ?_⟩
      have e : (fun ω => W (h s.1) ω - W (h s'.1) ω) =ᵐ[P] W (h s.1 - h s'.1) := by
        rw [map_sub]; exact (Lp.coeFn_sub _ _).symm
      have hn {s : ℂ × ℝ} (hs : s ∈ Metric.ball t 1) : ‖s.1‖ ≤ ‖t.1‖ + 1 := by
        have := (le_max_left _ _).trans_lt (Metric.mem_ball.1 hs)
        rw [dist_eq_norm] at this
        linarith [norm_le_norm_add_norm_sub' s.1 t.1]
      refine ⟨(hW _).1.congr e.symm, (integral_congr_ae e).trans (hW _).2, ?_⟩
      rw [variance_congr e, variance_of_integral_eq_zero (Lp.aestronglyMeasurable _).aemeasurable (hW _).2, hvar]
      exact (hK _ _ (hn hs) (hn hs')).trans (mul_le_mul_of_nonneg_left ((dist_eq_norm s.1 s'.1).ge.trans (le_max_left _ _)) hK0)
  let u (x : ℂ) (ω : Ω) := U (x, 0) ω
  have huc ω : Continuous (u · ω) := (continuousOn_univ.1 (hUc ω)).comp (by fun_prop)
  have hum : Measurable fun p : ℂ × Ω => u p.1 p.2 := hUm.comp (by fun_prop : Measurable fun p : ℂ × Ω => (p.2, (p.1, (0 : ℝ))))
  let X (ω : Ω) : Distr := Distribution.lineDerivCLM Complex.I (Distribution.lineDerivCLM (1 : ℂ) (Distribution.ofFun ⊤ (u · ω) volume ⊤ : Distr) : Distr)
  have hX ω (f : TestFn) : X ω f = ∫ x, mixedDeriv f x * u x ω := by
    simp only [X, Distribution.lineDerivCLM_apply, neg_neg]
    exact Distribution.ofFun_apply ((huc ω).locallyIntegrable.locallyIntegrableOn _)
  refine ⟨Ω, _, P, X, inferInstance, fun f => ?_⟩
  let D := mixedDeriv f
  have hDc : Continuous D := D.contDiff.continuous
  have hVi : Integrable fun x => D x • h x := (hDc.smul hc).integrable_of_hasCompactSupport D.hasCompactSupport.smul_right
  let V := ∫ x, D x • h x
  have hXV : (fun ω => X ω f) =ᵐ[P] W V := by
    have h1 := L2_integral_ae_eq_integral volume (fun x => W (D x • h x)) (W.toContinuousLinearMap.integrable_comp hVi)
      (fun x ω => D x * u x ω) ((hDc.measurable.comp measurable_fst).mul hum).aestronglyMeasurable fun x => by
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (D x) (W (h x)), hU (x, 0) trivial] with ω h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, show u x ω = _ from h2]
    have h2 := W.toContinuousLinearMap.integral_comp_comm hVi
    simp only [LinearIsometry.coe_toContinuousLinearMap] at h2
    rw [h2] at h1
    simpa only [hX] using h1.symm
  have hV : ‖V‖ ^ 2 = gffCov f f := by
    obtain ⟨R₁, hR₁, hf⟩ := exists_isBoundedDensity f
    obtain ⟨R₂, -, hD⟩ := exists_isBoundedDensity D
    let R := max R₁ R₂
    have hR : 1 ≤ R := hR₁.trans (le_max_left _ _)
    obtain ⟨_, hf⟩ := hf R (le_max_left _ _)
    obtain ⟨_, hD⟩ := hD R (le_max_right _ _)
    have hVv v : inner ℝ V v = ∫ x, D x * inner ℝ (h x) v := by
      rw [real_inner_comm, ← integral_inner hVi]
      simp only [real_inner_smul_right, real_inner_comm]
    have key {g : ℂ → ℝ} {C : ℝ} (hg : IsBoundedDensity R C g) : inner ℝ V (equatorVec g) = inner ℝ (equatorVec f) (equatorVec g) := by
      obtain ⟨ham, hai, haE⟩ := pinnedPotential_spec hR hg
      let a := (Metric.closedBall 0 R).indicator (pinnedPotential R g)
      have : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall 0 R)) :=
        isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_ne_top
      have ha : Integrable a := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (hai ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => by simpa using hx))
      have ha1 {φ : ℂ → ℝ} (hφ : ∀ y, R < ‖y‖ → φ y = 0) y : ∫ z, φ y * gffKernel y z * g z = φ y * a y := by
        by_cases hy : ‖y‖ ≤ R
        · simp only [a, indicator_of_mem (mem_closedBall_zero_iff.2 hy), haE y hy, ← integral_const_mul, mul_assoc]
        · simp [hφ y (not_le.1 hy)]
      have h1 x : D x * inner ℝ (h x) (equatorVec g) = ∫ y, D x * (rect x y * a y) := by
        by_cases hx : ‖x‖ ≤ R
        · rw [inner_equatorVec hR (hb hx) hg, integral_const_mul]
          simp only [ha1 (hb hx).2.2]
        · simp [hD.2.2 x (not_le.1 hx)]
      have hint : Integrable (Function.uncurry fun x y => D x * (rect x y * a y)) (volume.prod volume) :=
        ((hD.integrable.mul_prod ha).mul_bdd (c := 1) measurable_rect.aestronglyMeasurable (ae_of_all _ fun p => abs_rect_le p.1 p.2)).congr
          (ae_of_all _ fun p => by simp only [Function.uncurry]; ring)
      rw [hVv, inner_equatorVec hR hf hg]
      simp only [h1, ha1 hf.2.2]
      rw [integral_integral_swap hint]
      simp only [← mul_assoc, integral_mul_const, D, integral_mixedDeriv_mul_rect]
    calc ‖V‖ ^ 2 = ∫ x, D x * inner ℝ (h x) V := by rw [← real_inner_self_eq_norm_sq, hVv]
      _ = ∫ x, D x * inner ℝ (h x) (equatorVec f) := integral_congr_ae (ae_of_all _ fun x => by
        by_cases hx : ‖x‖ ≤ R
        · simp only [real_inner_comm _ (h x), h, key (hb hx)]
        · simp [hD.2.2 x (not_le.1 hx)])
      _ = _ := by rw [← hVv, key hf]; exact inner_equatorKernelLimitMap_eq_gffCov f f
  have hm : Measurable fun ω => X ω f := by
    simp only [hX]
    exact (((hDc.measurable.comp measurable_fst).mul hum).stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
  refine ⟨hm, (‖V‖ ^ 2).toNNReal, by rw [Real.coe_toNNReal _ (sq_nonneg _), hV], ?_⟩
  rw [Measure.map_congr hXV, (hW V).1.map_eq_gaussianReal, (hW V).2, variance_of_integral_eq_zero (Lp.aestronglyMeasurable _).aemeasurable (hW V).2, hvar]

end DOZZ.Proofs
