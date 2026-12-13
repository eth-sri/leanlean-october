module
public import RequestProject.BoundaryChart

/-! Local sectors of admissible translations. -/
@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate

lemma sector {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) (p : ℂ) (hp : p ∈ closure Ω) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ ε > 0, ∃ B : Set ℂ, IsOpen B ∧ B.Nonempty ∧
      B ⊆ ball 0 ε ∧ ∀ z ∈ B, ∀ x ∈ V ∩ Ω, ∀ t ∈ Icc (0:ℝ) 1, x + t • z ∈ Ω := by
  have step {U} (hu : U ∈ 𝓝 p) : ∃ r > 0, ∀ x ∈ ball p r, ∀ z ∈ ball (0:ℂ) r,
      ∀ t ∈ Icc (0:ℝ) 1, x + t • z ∈ U := by
    obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨d/2,half_pos hd, fun x hx z hz t ht => h ?_⟩
    rw [mem_ball,dist_zero_right] at hz
    refine (dist_triangle _ x _).trans_lt ?_
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    linarith [mem_ball.mp hx,mul_le_of_le_one_left (norm_nonneg z) ht.2]
  by_cases h : p ∈ Ω
  · obtain ⟨r,hr,hs⟩ := step (hL.1.1.mem_nhds h)
    exact ⟨ball p r,ball_mem_nhds _ hr,isOpen_ball,fun ε he =>
      ⟨ball 0 (min r ε),isOpen_ball,⟨0,mem_ball_self (lt_min hr he)⟩,ball_subset_ball (min_le_right _ _),
        fun z hz x hx => hs x hx.1 z (ball_subset_ball (min_le_left _ _) hz)⟩⟩
  obtain ⟨c,a,b,K,f,hc,ha,hb,hf,-,-,hΩ⟩ := hL.exists_chart
    (show p ∈ frontier Ω from ⟨hp,fun hi => h (interior_subset hi)⟩)
  obtain ⟨r,hr,hs⟩ := step ((isOpen_chartBox p c a b).mem_nhds ⟨by simp [ha],by simp [hb]⟩)
  refine ⟨ball p r,ball_mem_nhds _ hr,isOpen_ball,fun ε he => ?_⟩
  let B := ball (0:ℂ) (min r ε) ∩ {z | K * |(c*z).re| < (c*z).im}
  refine ⟨B,isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop)),?_,
    inter_subset_left.trans (ball_subset_ball (min_le_right _ _)),fun z hz x hx t ht => ?_⟩
  · obtain ⟨s,h0,h1⟩ := exists_between (lt_min hr he)
    refine ⟨conj c * Complex.I * s,?_,?_⟩
    · simpa [mem_ball,norm_mul,hc,abs_of_pos h0] using h1
    · simp only [mem_setOf_eq,← mul_assoc,Complex.mul_conj',hc]
      simp [h0]
  have hw := hs x hx.1 z (ball_subset_ball (min_le_left _ _) hz.1) t ht
  have hu := hs x hx.1 0 (mem_ball_self hr) 0 (left_mem_Icc.mpr zero_le_one)
  simp only [smul_zero,add_zero] at hu
  have h := (hΩ x hu.1 hu.2).mp hx.2
  rw [hΩ _ hw.1 hw.2, add_sub_right_comm, mul_add, Complex.real_smul, mul_left_comm c (t:ℂ),
    Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  have h' := hf.dist_le_mul ((c*(x-p)).re + t*(c*z).re) (c*(x-p)).re
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1] at h'
  linarith [(le_abs_self _).trans h', mul_le_mul_of_nonneg_left hz.2.le ht.1]

end PolyaNeumann
end
