module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing

@[expose] public noncomputable section

namespace OAI.SevenEighths.CompactProfileFamily
open scoped Classical FourierTransform ContDiff Topology
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (F : E → ℝ → ℂ) (hF : ContDiff ℝ ∞ <| Function.uncurry F)
include hF

theorem section_deriv_smooth :
    ContDiff ℝ ∞ fun p : E × ℝ => deriv (F p.1) p.2 := by
  have hFp : ContDiff ℝ ∞
      <| Function.uncurry fun p : E × ℝ => F p.1 :=
    hF.comp <| contDiff_fst.fst.prodMk contDiff_snd
  have hd := hFp.fderiv contDiff_snd (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  exact hd.clm_apply <| contDiff_const (c := (1 : ℝ))

theorem section_iteratedDeriv_smooth (j : ℕ) :
    ContDiff ℝ ∞ fun p : E × ℝ => iteratedDeriv j (F p.1) p.2 := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      section_deriv_smooth (fun σ => iteratedDeriv j <| F σ) ih

end

theorem tsupport_iteratedDeriv_subset (f : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

variable (F : E → ℝ → ℂ) (hF : ContDiff ℝ ∞ <| Function.uncurry F) (K : Set ℝ) (hK : IsCompact K)
  (hsupp : ∀ σ, Function.support (F σ) ⊆ K)
include hF hK hsupp

theorem compact_family_deriv_integrable (σ : E) (j : ℕ) :
    Integrable <| iteratedDeriv j <| F σ := by
  exact hF.comp (contDiff_const.prodMk contDiff_id) |>.continuous_iteratedDeriv j (by simp) |>.integrable_of_hasCompactSupport <| by
    apply HasCompactSupport.of_support_subset_isCompact hK
    exact subset_tsupport _ |>.trans <| tsupport_iteratedDeriv_subset (F σ) j |>.trans
      <| closure_minimal (hsupp σ) hK.isClosed

variable (J : Set E) (hJ : IsCompact J) (j : ℕ)
include hJ

theorem compact_family_deriv_L1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, (∫ u : ℝ, ‖iteratedDeriv j (F σ) u‖) ≤ C := by
  obtain ⟨M, hM⟩ := (hJ.prod hK).bddAbove_image (section_iteratedDeriv_smooth F hF j).continuous.norm.continuousOn
  let C := (|M| + 1) * (volume.real K + 1)
  refine ⟨C, by positivity, ?_⟩
  intro σ hσ
  have hbound : ∀ u ∈ K, ‖iteratedDeriv j (F σ) u‖ ≤ |M| + 1 := fun u hu => (hM (Set.mem_image_of_mem _ <| show (σ, u) ∈ J ×ˢ K from ⟨hσ, hu⟩)).trans <| by linarith [le_abs_self M]
  have hzero : ∀ u, u ∉ K → ‖iteratedDeriv j (F σ) u‖ = 0 := by
    intro u hu
    have hz : iteratedDeriv j (F σ) u = 0 := by
      by_contra hn
      exact hu <| ((subset_tsupport _).trans <| (tsupport_iteratedDeriv_subset (F σ) j).trans
          <| closure_minimal (hsupp σ) hK.isClosed) hn
    simp [hz]
  have hi := norm_setIntegral_le_of_norm_le_const («μ» := volume) (f := fun u => ‖iteratedDeriv j (F σ) u‖)
    hK.measure_lt_top (C := |M| + 1) fun u hu => by simpa using hbound u hu
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Real.norm_of_nonneg <| integral_nonneg fun u => norm_nonneg _] at hi
  grind

theorem compact_family_fourier_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∀ w : ℝ,
      |w| ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := compact_family_deriv_L1_bound F hF K hK hsupp J hJ j
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, ?_⟩
  intro σ hσ w
  have hs : ContDiff ℝ ∞ <| F σ := hF.comp <| contDiff_const.prodMk contDiff_id
  have hid : (2 * Real.pi) ^ j * (|w| ^ j * ‖𝓕 (F σ) w‖) =
      ‖𝓕 (iteratedDeriv j <| F σ) w‖ := by
    rw [Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hs
      (fun k _ => compact_family_deriv_integrable F hF K hK hsupp σ k)
      (by simp : (j : ℕ∞) ≤ ⊤)]
    simp only [norm_smul, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    ring
  have hn : ‖𝓕 (iteratedDeriv j <| F σ) w‖ ≤ C := by
    apply VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv j <| F σ) w |>.trans
    exact hb σ hσ
  apply le_div_iff₀ (by positivity : 0 < (2 * Real.pi) ^ j) |>.mpr
  linarith

theorem compact_family_fourier_weighted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∀ w : ℝ,
      (1 + |w|) ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ 0
  obtain ⟨Cj, hCj, hj⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ j
  refine ⟨2 ^ j * (C₀ + Cj), by positivity, ?_⟩
  intro σ hσ w
  have hbase : ‖𝓕 (F σ) w‖ ≤ C₀ := by simpa using h0 σ hσ w
  by_cases hw : |w| ≤ 1
  · bound
  · have hw' := le_of_lt <| lt_of_not_ge hw
    calc
      _ ≤ (2 * |w|) ^ j * ‖𝓕 (F σ) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) <| norm_nonneg _
      _ ≤ 2 ^ j * Cj :=
        le_of_eq_of_le (by rw [mul_pow, mul_assoc]) <| mul_le_mul_of_nonneg_left (hj σ hσ w) <| by positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) <| by positivity

end OAI.SevenEighths.CompactProfileFamily

namespace OAI.SevenEighths.PrimeLogProfile
open scoped Classical ContDiff Topology FourierTransform
open Set

def safeInverse (x : ℝ) : ℂ :=
  (1-QuadraticInitialBound.sieveCutoff (4*x))/(x : ℂ)

theorem safeInverse_eq (x : ℝ) (hx : 1/2≤|x|) : safeInverse x=(x : ℂ)⁻¹ := by
  simp [safeInverse, QuadraticInitialBound.sieveCutoff_apply, show QuadraticInitialBound.sieveBump (4*x)=0 by
    apply QuadraticInitialBound.sieveBump.zero_of_le_dist
    change 2≤dist (4*x) 0
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
    norm_num
    linarith]

theorem safeInverse_smooth : ContDiff ℝ ∞ safeInverse := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    have he : safeInverse =ᶠ[nhds (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ)<1/4)] with y hy
      have hy' : |y|<1/4 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy
      simp [safeInverse, QuadraticInitialBound.sieveCutoff_apply, show QuadraticInitialBound.sieveBump (4*y)=1 by
        apply QuadraticInitialBound.sieveBump.one_of_mem_closedBall
        change dist (4*y) 0≤1
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
        norm_num
        linarith]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hnum : ContDiff ℝ ∞ fun y : ℝ => (1 : ℂ)-QuadraticInitialBound.sieveCutoff (4*y) :=
      contDiff_const.sub <| QuadraticInitialBound.sieveCutoff.smooth ⊤ |>.comp
        <| contDiff_const.mul contDiff_id
    change ContDiffAt ℝ ∞ (fun y => (1-QuadraticInitialBound.sieveCutoff (4*y))/(y : ℂ)) x
    exact hnum.contDiffAt.mul
      <| Complex.ofRealCLM.contDiff.contDiffAt.inv <| Complex.ofReal_ne_zero.mpr hx

variable (W : ℝ→ℂ)

def profile (A y : ℝ) : ℂ :=
  W y * (A : ℂ) * safeInverse (1+A*Real.log y)

theorem profile_support (A : ℝ) :
    Function.support (profile W A) ⊆ Function.support W := fun y hy hW => hy <| by simp [profile,hW]

theorem profile_smooth (a b : ℝ) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (A : ℝ) :
    ContDiff ℝ ∞ <| profile W A := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y=0
  · subst y
    have he : profile W A =ᶠ[nhds (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [(isOpen_Iio.mem_nhds ha)] with y hy
      simp [profile,show W y=0 by
        by_contra hh
        exact not_le_of_gt hy (hWs hh).1]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (hW.contDiffAt.mul contDiffAt_const |>.mul
      <| safeInverse_smooth.contDiffAt.comp y
        <| contDiffAt_const.add <| contDiffAt_const.mul <| Real.contDiffAt_log.mpr hy)

def logFamily (p : ℝ×ℝ) (u : ℝ) : ℂ :=
  Real.exp (-p.2*u) • (W (Real.exp <| -u) * (p.1 : ℂ) * safeInverse (1-p.1*u))

theorem logFamily_smooth (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ <| Function.uncurry <| logFamily W := by
  change ContDiff ℝ ∞ fun p : (ℝ×ℝ)×ℝ =>
    Real.exp (-p.1.2*p.2) • (W (Real.exp <| -p.2) * (p.1.1 : ℂ) * safeInverse (1-p.1.1*p.2))
  exact Real.contDiff_exp.comp (contDiff_fst.snd.neg.mul contDiff_snd) |>.smul
    <| hW.comp (Real.contDiff_exp.comp contDiff_snd.neg) |>.mul
      (Complex.ofRealCLM.contDiff.comp contDiff_fst.fst) |>.mul
      <| safeInverse_smooth.comp <| contDiff_const.sub <| contDiff_fst.fst.mul contDiff_snd

theorem logFamily_eq (A σ u : ℝ) :
    logFamily W (A,σ) u = CubicReflectionKernel.mellinLogFamily (profile W A) σ u := by
  simp only [logFamily, CubicReflectionKernel.mellinLogFamily, profile, Real.log_exp]
  congr 3
  ring

section
variable (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b)
include ha hWs

theorem logFamily_support (p : ℝ×ℝ) :
    Function.support (logFamily W p) ⊆ Icc (-Real.log b) (-Real.log a) := by
  rw [show logFamily W p = CubicReflectionKernel.mellinLogFamily (profile W p.1) p.2 by
    funext u
    exact logFamily_eq W p.1 p.2 u]
  exact CubicReflectionKernel.mellinLogFamily_support _ a b ha (profile_support W p.1 |>.trans hWs) _

theorem uniform_mellin_decay (hW : ContDiff ℝ ∞ W)
    (lo hi : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ A ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc lo hi, ∀ t : ℝ,
      (1+|t|)^j*‖mellin (profile W A) <| (σ : ℂ)+t*Complex.I‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactProfileFamily.compact_family_fourier_weighted_bound
    (logFamily W) (logFamily_smooth W hW)
    (Icc (-Real.log b) <| -Real.log a) isCompact_Icc
    (logFamily_support W a b ha hWs)
    ((Icc (0 : ℝ) 1) ×ˢ (Icc lo hi)) (isCompact_Icc.prod isCompact_Icc) j
  refine ⟨(1+2*Real.pi)^j*C,by positivity,?_⟩
  intro A hA σ hσ t
  rw [CubicReflectionKernel.mellin_eq_logFamily_fourier]
  rw [show CubicReflectionKernel.mellinLogFamily (profile W A) σ = logFamily W (A,σ) by
    funext u
    exact logFamily_eq W A σ u |>.symm]
  have hbase : 1+|t|≤(1+2*Real.pi)*(1+|t/(2*Real.pi)|) := by
    rw [show |t|=2*Real.pi*|t/(2*Real.pi)| by
      rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
      field_simp]
    nlinarith [Real.pi_pos,abs_nonneg (t/(2*Real.pi))]
  exact le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase j) <| norm_nonneg _)
    <| le_of_eq_of_le
      (by rw [mul_pow,mul_assoc])
      <| mul_le_mul_of_nonneg_left (hb (A,σ) ⟨hA,hσ⟩ _) <| by positivity

end

theorem profile_eq_log_division (a b P : ℝ) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hP : 0<P)
    (hlarge : 2*(|Real.log a|+|Real.log b|)+1≤Real.log P) :
    profile W (1/Real.log P) = fun y => W y / (Real.log <| P*y : ℂ) := by
  funext y
  by_cases hy : W y=0
  · simp [profile,hy]
  have hs := hWs hy
  have hyp := ha.trans_le hs.1
  have hlogs : |Real.log y|≤|Real.log a|+|Real.log b| := by
    apply abs_le.mpr
    constructor
    · have h := Real.log_le_log ha hs.1
      linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log b)]
    · have h := Real.log_le_log hyp hs.2
      linarith [le_abs_self (Real.log b),abs_nonneg (Real.log a)]
  have hp : 0<Real.log P := by linarith [abs_nonneg (Real.log a),abs_nonneg (Real.log b)]
  have hhalf : 1/2≤1+1/Real.log P*Real.log y := by
    rw [show 1+1/Real.log P*Real.log y = (Real.log P+Real.log y)/Real.log P by field_simp]
    apply le_div_iff₀ hp |>.mpr
    linarith [(abs_le.mp hlogs).1]
  rw [profile,safeInverse_eq (1+1/Real.log P*Real.log y)
    <| hhalf.trans <| le_abs_self _,Real.log_mul (ne_of_gt hP) <| ne_of_gt hyp]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp

end OAI.SevenEighths.PrimeLogProfile
