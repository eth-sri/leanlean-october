module

public import Erdos821.P5.LocalEnergyTask
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public noncomputable section

open MeasureTheory

open scoped ContDiff FourierTransform SchwartzMap

namespace Erdos821.P5Energy

open Blueprint.Analytic P5Core

noncomputable def unitKernelBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / (16 * Real.pi), 1 / (8 * Real.pi), by positivity, by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.pi_pos]⟩

noncomputable def localKernel  := unitKernelBump.normed volume

theorem localKernel_nonneg (x) : 0 ≤ localKernel x :=
  unitKernelBump.nonneg_normed x

theorem localKernel_integral : ∫ x : ℝ, localKernel x = 1 :=
  unitKernelBump.integral_normed

theorem localKernel_integrable : Integrable localKernel :=
  unitKernelBump.integrable_normed

theorem localKernel_contDiff : ContDiff ℝ ∞ localKernel :=
  unitKernelBump.contDiff_normed

theorem localKernel_hasCompactSupport : HasCompactSupport localKernel :=
  unitKernelBump.hasCompactSupport_normed

noncomputable def complexKernelSchwartz : 𝓢(ℝ, ℂ) :=
  (localKernel_hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.contDiff.comp localKernel_contDiff))

section
variable (ξ : ℝ)

noncomputable def localKernelFourier  :=
  𝓕 complexKernelSchwartz ξ

theorem localKernelFourier_eq_integral :
    localKernelFourier ξ = ∫ x : ℝ, e (-(x * ξ)) * localKernel x := by
  rw [localKernelFourier, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, e]
  congr 1
  funext x
  congr 1
  · push_cast
    ring_nf

end

theorem localKernel_fourier_inversion (x) :
    localKernel x = ∫ ξ : ℝ, e (x * ξ) * localKernelFourier ξ := by
  have hinvx := congrFun (complexKernelSchwartz.continuous.fourierInv_fourier_eq
        complexKernelSchwartz.integrable (𝓕 complexKernelSchwartz).integrable) x
  rw [Real.fourierInv_eq'] at hinvx
  simpa [localKernelFourier, complexKernelSchwartz, SchwartzMap.fourier_coe,
    e, Circle.smul_def, mul_comm, mul_left_comm, mul_assoc] using hinvx.symm

theorem localKernelFourier_iterated_decay (r N) :
    ∃ C, 0 < C ∧ ∀ ξ,
      ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 complexKernelSchwartz
  let C₀ : ℝ := 2 ^ N * (Finset.Iic (N, r)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨C₀ + 1, by positivity, ?_⟩
  intro ξ
  have hdec : (1 + |ξ|) ^ N * ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ := by
    rw [show localKernelFourier = 𝓕 complexKernelSchwartz by rfl]
    simpa [C₀, G, Real.norm_eq_abs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] using SchwartzMap.one_add_le_sup_seminorm_apply
            (𝕜 := ℝ) (E := ℝ) (F := ℂ)
            (m := (N, r)) (k := N) (n := r) le_rfl le_rfl G ξ
  have hpos : 0 < (1 + |ξ|) ^ N := by positivity
  have h₀ : ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ / (1 + |ξ|) ^ N :=
    (le_div_iff₀ hpos).2 (by linarith)
  exact h₀.trans ((div_le_div_iff₀ hpos hpos).2 (by linarith))

noncomputable def logCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

section
variable (u : ℝ)

def logCutoff  := logCutoffBump u

theorem logCutoff_eq_one (hu : |u| ≤ 1) : logCutoff u = 1 := by
  apply logCutoffBump.one_of_mem_closedBall
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq] using hu

theorem logCutoff_eq_zero (hu : 2 ≤ |u|) : logCutoff u = 0 := by
  apply logCutoffBump.zero_of_le_dist
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq,
    dist_zero_right] using hu

end

theorem logCutoff_contDiff : ContDiff ℝ ∞ logCutoff := logCutoffBump.contDiff

def logCompactWeight (u)  :=
  logCutoff u * Complex.exp (-u : ℝ)

theorem logCompactWeight_contDiff : ContDiff ℝ ∞ logCompactWeight := by
  exact (Complex.ofRealCLM.contDiff.comp logCutoff_contDiff).mul (by
      exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp (contDiff_neg.comp contDiff_id)))

theorem logCompactWeight_support_subset :
    Function.support logCompactWeight ⊆ Set.Icc (-2) 2 := by
  intro u hu
  by_contra hnot
  have hout : u < -2 ∨ 2 < u := by
    grind
  exact hu (by simp [logCompactWeight, logCutoff_eq_zero u (by grind)])

theorem logCompactWeight_hasCompactSupport : HasCompactSupport logCompactWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc logCompactWeight_support_subset

noncomputable def logCompactWeightSchwartz  :=
  logCompactWeight_hasCompactSupport.toSchwartzMap logCompactWeight_contDiff

theorem logCompactWeight_deriv_bound (r) (u) :
    ‖iteratedDeriv r logCompactWeight u‖ ≤
      SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz := by
  change ‖iteratedDeriv r logCompactWeightSchwartz u‖ ≤
    SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ logCompactWeightSchwartz r u

theorem localKernelFourier_contDiff : ContDiff ℝ ∞ localKernelFourier := by
  simpa [localKernelFourier] using (𝓕 complexKernelSchwartz).smooth ⊤

theorem e_add (x y) : e (x + y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add, show 2 * Real.pi * (x + y) * Complex.I =
      2 * Real.pi * x * Complex.I +
        2 * Real.pi * y * Complex.I by ring,
    Complex.exp_add]

def localLogConvolutionTerm (n : ℕ) (c) (H v)  :=
  c * (localKernel (v * Real.log (n / v) / H) : ℂ)

def localLogConvolution (s) (a : ℕ → ℂ) (H v)  :=
  ∑ n ∈ s, localLogConvolutionTerm n (a n) H v

theorem localLogConvolutionTerm_fourier (n : ℕ) (c : ℂ) (H v : ℝ)
    (hH : 0 < H) (hv : 0 < v) (hn : 0 < (n : ℝ)) :
    localLogConvolutionTerm n c H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * (c * mellin n t) := by
  let q : ℝ := H / (2 * Real.pi * v)
  have hq : 0 < q := by
    positivity
  have hqne : q ≠ 0 := hq.ne'
  have hscale : q * (v / H) = 1 / (2 * Real.pi) := by
    grind
  have hphase (t : ℝ) :
      e (q * t * (v / H * Real.log ((n : ℝ) / v))) = mellin v (-t) * mellin n t := by
    rw [Real.log_div hn.ne' hv.ne']
    rw [show q * t * (v / H * (Real.log (n : ℝ) - Real.log v)) =
      t / (2 * Real.pi) * (Real.log (n : ℝ) - Real.log v) by
        grind, show t / (2 * Real.pi) * (Real.log (n : ℝ) - Real.log v) =
      t * Real.log (n : ℝ) / (2 * Real.pi) +
        -(t * Real.log v / (2 * Real.pi)) by ring, e_add]
    have hmn : e (t * Real.log (n : ℝ) / (2 * Real.pi)) = mellin n t := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    have hmv : e (-(t * Real.log v / (2 * Real.pi))) = mellin v (-t) := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    grind
  let F : ℝ → ℂ := fun ξ =>
    e (ξ * (v / H * Real.log ((n : ℝ) / v))) * localKernelFourier ξ
  rw [show localLogConvolutionTerm n c H v = c * ∫ ξ : ℝ, F ξ by
      rw [localLogConvolutionTerm, localKernel_fourier_inversion (v * Real.log ((n : ℝ) / v) / H)]
      congr 1
      rw [show (fun ξ : ℝ => e (v * Real.log ((n : ℝ) / v) / H * ξ) *
          localKernelFourier ξ) = F by
        grind], show ∫ ξ : ℝ, F ξ = (q : ℂ) * ∫ t : ℝ, F (q * t) by
            calc
              _ = _ := (show ∫ ξ : ℝ, (fun t : ℝ => F (q * t)) (ξ / q) = ∫ ξ : ℝ, F ξ by
                  apply integral_congr_ae
                  filter_upwards with ξ
                  grind).symm
              _ = _ := MeasureTheory.Measure.integral_comp_div
                    (fun t => F (q * t)) q
              _ = (q : ℂ) * ∫ t : ℝ, F (q * t) := by
                rw [abs_of_pos hq]
                simp]
  calc
    _ =
        (q : ℂ) * ∫ t : ℝ, c * F (q * t) := by
      rw [integral_const_mul]
      ring
    _ = (q : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) *
            mellin v (-t) * (c * mellin n t) := by
      grind

theorem localLogConvolution_fourier (s : Finset ℕ) (a : ℕ → ℂ)
    (H v : ℝ) (hH : 0 < H) (hv : 0 < v)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) :
    localLogConvolution s a H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * dp s a t := by
  let q : ℝ := H / (2 * Real.pi * v)
  have hq : 0 < q := by positivity
  have hnormMellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
    simp [Blueprint.Analytic.mellin, Complex.norm_exp]
  have htermInt (n : ℕ) : Integrable (fun t : ℝ =>
      localKernelFourier (q * t) * mellin v (-t) * (a n * mellin n t)) := by
    have hmul := (show Integrable (fun t : ℝ => localKernelFourier (q * t)) by
        simpa [q, localKernelFourier] using
          (𝓕 complexKernelSchwartz).integrable.comp_mul_left' hq.ne').bdd_mul (c := ‖a n‖) (show Continuous (fun t : ℝ => mellin v (-t) * (a n * mellin n t)) by
        unfold Blueprint.Analytic.mellin
        fun_prop).aestronglyMeasurable
      (Filter.Eventually.of_forall (show ∀ t : ℝ, ‖mellin v (-t) * (a n * mellin n t)‖ ≤ ‖a n‖ by
          intro t
          rw [norm_mul, hnormMellin, norm_mul, hnormMellin]
          simp))
    grind
  have hsumInt : Integrable (fun t : ℝ =>
      ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
        (a n * mellin n t)) :=
    by fun_prop
  calc
    _ =
        ∑ n ∈ s, (H / (2 * Real.pi * v) : ℝ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t) := by
      unfold localLogConvolution
      apply Finset.sum_congr rfl
      grind [localLogConvolutionTerm_fourier]
    _ = _ := show ∑ n ∈ s, (H / (2 * Real.pi * v) : ℝ) * ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) * (a n * mellin n t) = (H / (2 * Real.pi * v) : ℝ) * ∫ t : ℝ, ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) * (a n * mellin n t) by
        calc
          _ = _ := by rw [← Finset.mul_sum]
          _ = _ := by rw [integral_finsetSum s (fun n hn => htermInt n)]
    _ = (H / (2 * Real.pi * v) : ℝ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) * dp s a t := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [Blueprint.Analytic.dp, Finset.mul_sum]

theorem localKernel_eq_zero_of_radius (x)
    (hx : 1 / (8 * Real.pi) ≤ |x|) : localKernel x = 0 := by
  by_contra hne
  have hmem := Function.mem_support.mpr hne
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hxsmall : |x| < 1 / (8 * Real.pi) := by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  linarith

theorem localKernel_phase_bound (x ξ) (hξ : |ξ| ≤ 1)
    (hx : |x| < 1 / (8 * Real.pi)) :
    ‖e (-(x * ξ)) - 1‖ ≤ 1 / 2 := by
  let z : ℂ := (2 * Real.pi * -(x * ξ) : ℝ) * Complex.I
  have hz : ‖z‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity), abs_neg]
    simp only [mul_one]
    calc
      2 * Real.pi * |x * ξ| ≤ _ :=
        mul_le_mul_of_nonneg_left (show |x * ξ| ≤ 1 / (8 * Real.pi) by
            rw [abs_mul]
            calc
              _ ≤ _ := mul_le_mul_of_nonneg_left hξ (abs_nonneg x)
              _ ≤ _ := by linarith) (by positivity)
      _ = 1 / 4 := by grind
  have h := Complex.norm_exp_sub_one_le (by linarith)
  have he : e (-(x * ξ)) = Complex.exp z := by
    simp [e, z]
  grind

theorem localKernel_phase_sub_one_mul_bound (ξ) (hξ : |ξ| ≤ 1) (x) :
    ‖(e (-(x * ξ)) - 1) * (localKernel x)‖ ≤ 1 / 2 * localKernel x := by
  by_cases hk : localKernel x = 0
  · simp [hk]
  have hmem := Function.mem_support.mpr hk
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (localKernel_nonneg x)]
  exact mul_le_mul_of_nonneg_right (localKernel_phase_bound x ξ hξ (by simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem)) (localKernel_nonneg x)

theorem localKernel_complex_integrable :
    Integrable (fun x => (localKernel x : ℂ)) := complexKernelSchwartz.integrable

theorem localKernel_phase_integrable (ξ) :
    Integrable (fun x => e (-(x * ξ)) * localKernel x) := localKernel_complex_integrable.bdd_mul (c := 1) (show Continuous (fun x => e (-(x * ξ))) by
      unfold e
      fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [e, Complex.norm_exp])

theorem localKernel_complex_integral :
    ∫ x : ℝ, (localKernel x : ℂ) = 1 := by
  rw [integral_complex_ofReal, localKernel_integral]
  norm_num

section
variable (ξ : ℝ) (hξ : |ξ| ≤ 1)
include hξ

theorem localKernelFourier_close_one :
    ‖localKernelFourier ξ - 1‖ ≤ 1 / 2 := by
  have hk := localKernel_complex_integrable
  have hp := localKernel_phase_integrable ξ
  have hsub : Integrable (fun x =>
      e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ)) := hp.sub hk
  have hbound : Integrable (fun x => 1 / 2 * localKernel x) := by
    simpa [mul_comm] using localKernel_integrable.const_mul (1 / 2)
  rw [show localKernelFourier ξ - 1 = ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) by
      rw [localKernelFourier_eq_integral, ← localKernel_complex_integral,
        ← integral_sub hp hk]]
  calc
    _ ≤
        _ :=
      norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono hsub.norm hbound
      intro x
      have h := localKernel_phase_sub_one_mul_bound ξ hξ x
      have he : e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) =
          (e (-(x * ξ)) - 1) * (localKernel x : ℂ) := by ring
      grind
    _ = _ := by rw [integral_const_mul, localKernel_integral]; norm_num

theorem localKernelFourier_norm_lower :
    1 / 2 ≤ ‖localKernelFourier ξ‖ := by
  have ht := norm_sub_le (localKernelFourier ξ) (localKernelFourier ξ - 1)
  rw [show localKernelFourier ξ - (localKernelFourier ξ - 1) = 1 by ring, norm_one] at ht
  linarith [localKernelFourier_close_one ξ hξ]

end

def localConvolutionTerm (n : ℕ) (c) (H v)  :=
  c * (localKernel ((n - v) / H) : ℂ)

section
variable (s : Finset ℕ) (a : ℕ → ℂ) (H : ℝ)

def localConvolution (v)  :=
  ∑ n ∈ s, localConvolutionTerm n (a n) H v

theorem localConvolution_support_subset (hH : 0 < H) :
    Function.support (localConvolution s a H) ⊆
      Set.Icc (-(1 / (8 * Real.pi)) * H)
        (s.sup id + 1 / (8 * Real.pi) * H) := by
  intro v hv
  by_contra hvin
  have hzero : localConvolution s a H v = 0 := by
    unfold localConvolution
    apply Finset.sum_eq_zero
    intro n hn
    have hnle := Finset.le_sup (f := id) hn
    have hrH : 0 < 1 / (8 * Real.pi) * H := by positivity
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ (show 1 / (8 * Real.pi) ≤ |(n - v) / H| by
        rw [abs_div, abs_of_pos hH]
        exact (le_div_iff₀ hH).2 (by
            rcases show v < -(1 / (8 * Real.pi)) * H ∨ ((s.sup id : ℕ) : ℝ) + 1 / (8 * Real.pi) * H < v by grind with hleft | hright
            · grind
            · have hnle' : n ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast hnle
              grind))]
  exact hv hzero

theorem localConvolution_contDiff :
    ContDiff ℝ ∞ (localConvolution s a H) := by
  unfold localConvolution
  apply ContDiff.sum
  intro n hn
  simpa [localConvolutionTerm] using contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (localKernel_contDiff.comp (by fun_prop)))

end

section
variable (n : ℕ) (c : ℂ) (H : ℝ)

theorem localConvolutionTerm_support_subset
    (hH : 0 < H) :
    Function.support (localConvolutionTerm n c H) ⊆
      Set.Icc (n - 1 / (8 * Real.pi) * H)
        (n + 1 / (8 * Real.pi) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < n - 1 / (8 * Real.pi) * H ∨
      n + 1 / (8 * Real.pi) * H < v := by
    grind
  exact hv (by simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ (show 1 / (8 * Real.pi) ≤ |(n - v) / H| by
      have hrH : 0 < 1 / (8 * Real.pi) * H := by positivity
      rw [abs_div, abs_of_pos hH]
      exact (le_div_iff₀ hH).2 (by grind))])

theorem localConvolutionTerm_contDiff :
    ContDiff ℝ ∞ (localConvolutionTerm n c H) := by
  unfold localConvolutionTerm
  have harg : ContDiff ℝ ∞ (fun v => (n - v) / H) := by fun_prop
  have hKc : ContDiff ℝ ∞ (fun v => (localKernel ((n - v) / H) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (localKernel_contDiff.comp harg)
  fun_prop

theorem localConvolutionTerm_integrable
    (hH : 0 < H) : Integrable (localConvolutionTerm n c H) := (localConvolutionTerm_contDiff n c H).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (localConvolutionTerm_support_subset n c H hH))

section
variable (θ : ℝ) (hH : 0 < H)
include hH

theorem localConvolutionTerm_phase_integrable :
    Integrable (fun v => e (-(v * θ)) * localConvolutionTerm n c H v) := (localConvolutionTerm_integrable n c H hH).bdd_mul (c := 1) (show Continuous (fun v => e (-(v * θ))) by
      unfold e
      fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simp [e, Complex.norm_exp])

theorem localConvolutionTerm_fourier :
    ∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v =
      c * e (-(n * θ)) * H * localKernelFourier (-(H * θ)) := by
  let g : ℝ → ℂ := fun u => e (u * (H * θ)) * localKernel u
  have hphase (v : ℝ) :
      e (-(v * θ)) * localConvolutionTerm n c H v =
        c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
    unfold localConvolutionTerm g
    rw [show -(v * θ) = -((n : ℝ) * θ) + ((n : ℝ) - v) / H * (H * θ) by grind, e_add]
    ring
  have htermIntegral :
      ∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v =
        c * e (-((n : ℝ) * θ)) * ∫ v : ℝ, g (((n : ℝ) - v) / H) := by
    calc
      _ = ∫ v : ℝ, c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
        grind
      _ = _ := by rw [integral_const_mul]
  have hsubst : ∫ v : ℝ, g ((n - v) / H) =
      H * ∫ u : ℝ, g u := by
    calc
      _ = ∫ v : ℝ, g (-(v - (n : ℝ)) / H) := by
        simp
      _ = _ := by
          simpa [sub_eq_add_neg] using
            MeasureTheory.integral_add_right_eq_self
              (fun v => g (-v / H)) (-(n : ℝ))
      _ = _ := by
          rw [show (fun v => g _) = fun v => g (-1 / H * v) by grind, MeasureTheory.Measure.integral_comp_mul_left]
      _ = _ := by
        rw [show (-1 / H)⁻¹ = -H by field_simp, abs_neg, abs_of_pos hH]
        simp
  grind [localKernelFourier_eq_integral]

end

end

noncomputable def localConvolutionSchwartz (s) (a)
    (H : ℝ) (hH : 0 < H)  :=
  (HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc
      (localConvolution_support_subset s a H hH)).toSchwartzMap
    (localConvolution_contDiff s a H)

theorem fourierSchwartz_eq_e_integral (f : 𝓢(ℝ, ℂ)) (θ) :
    (𝓕 f) θ = ∫ v : ℝ, e (-(v * θ)) * f v := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  congr 1
  funext v
  simp only [e]
  congr 1
  push_cast
  ring_nf

theorem localConvolutionFourier_eq (s) (a)
    (H θ) (hH : 0 < H) :
    (𝓕 (localConvolutionSchwartz s a H hH)) θ =
      H * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
  rw [fourierSchwartz_eq_e_integral]
  calc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      change e (-(v * θ)) *
          ∑ n ∈ s, localConvolutionTerm n (a n) H v =
        ∑ n ∈ s, e (-(v * θ)) * localConvolutionTerm n (a n) H v
      rw [Finset.mul_sum]
    _ = _ :=
      integral_finsetSum s (fun n hn => localConvolutionTerm_phase_integrable n _ H θ hH)
    _ = ∑ n ∈ s,
        a n * e (-(n * θ)) * H * localKernelFourier (-(H * θ)) := by
      grind [localConvolutionTerm_fourier]
    _ = _ := by
      rw [localAdditivePolynomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring

@[simp] theorem norm_mellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

theorem continuous_localAdditivePolynomial (s) (a) :
    Continuous (localAdditivePolynomial s a) := by
  unfold localAdditivePolynomial
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by
    unfold e
    fun_prop))

theorem integrable_norm_sq_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => ‖f x‖ ^ 2) := by
  have hnorm : Integrable (fun x => ‖f x‖) := f.integrable.norm
  have hbound (x : ℝ) : ‖‖f x‖‖ ≤ (SchwartzMap.seminorm ℝ 0 0) f := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact SchwartzMap.norm_le_seminorm ℝ f x
  have hsq := hnorm.bdd_mul f.continuous.norm.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  grind

variable (s : Finset ℕ) (a : ℕ → ℂ)

set_option maxHeartbeats 1000000 in
theorem localConvolution_energy_bound
    (H) (hH : 0 < H) :
    ∫ θ in (-1 / H).. 1 / H, ‖localAdditivePolynomial s a θ‖ ^ 2 ≤
      4 / H ^ 2 * ∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2 := by
  let lo : ℝ := -1 / H
  let hi : ℝ := 1 / H
  let F : 𝓢(ℝ, ℂ) := localConvolutionSchwartz s a H hH
  have hlohi : lo ≤ hi := by
    have hp : 0 < 1 / H := one_div_pos.mpr hH
    grind
  have hθBound (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) : |H * θ| ≤ 1 := by
    have hθabs : |θ| ≤ 1 / H := by
      grind
    rw [abs_mul, abs_of_pos hH]
    calc
      H * |θ| ≤ H * (1 / H) := mul_le_mul_of_nonneg_left hθabs hH.le
      _ = 1 := by grind
  have hpoint (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) :
      ‖localAdditivePolynomial s a (-θ)‖ ^ 2 ≤
        4 / H ^ 2 * ‖(𝓕 F) θ‖ ^ 2 := by
    have hlow := localKernelFourier_norm_lower (-(H * θ)) (by
      simpa  using hθBound θ hmem)
    have hFEq : (𝓕 F) θ =
        H * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
      exact localConvolutionFourier_eq s a H θ hH
    have hnorm : ‖(𝓕 F) θ‖ = H *
        ‖localKernelFourier (-(H * θ))‖ *
        ‖localAdditivePolynomial s a (-θ)‖ := by
      rw [hFEq, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH]
    have hlin : ‖localAdditivePolynomial s a (-θ)‖ ≤
        2 / H * ‖(𝓕 F) θ‖ := by
      rw [hnorm]
      have hK : 1 ≤ 2 * ‖localKernelFourier (-(H * θ))‖ := by linarith
      calc
        ‖localAdditivePolynomial s a (-θ)‖ = 1 * ‖localAdditivePolynomial s a (-θ)‖ := by ring
        _ ≤ 2 * ‖localKernelFourier (-(H * θ))‖ *
            ‖localAdditivePolynomial s a (-θ)‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
        _ = 2 / H *
            (H * ‖localKernelFourier (-(H * θ))‖ *
              ‖localAdditivePolynomial s a (-θ)‖) := by
          grind
    have hsq : ‖localAdditivePolynomial s a (-θ)‖ ^ 2 ≤
        (2 / H * ‖(𝓕 F) θ‖) ^ 2 :=
      by gcongr
    have hcoef : (2 / H) ^ 2 = 4 / H ^ 2 := by ring
    nlinarith
  let A : ℝ → ℝ := fun θ => ‖localAdditivePolynomial s a (-θ)‖ ^ 2
  let B : ℝ → ℝ := fun θ => 4 / H ^ 2 * ‖(𝓕 F) θ‖ ^ 2
  have hleftCont : Continuous A := by
    dsimp [A]
    exact ((continuous_localAdditivePolynomial s a).comp continuous_neg).norm.pow 2
  have hFourierCont : Continuous
      (fun θ : ℝ => (𝓕 F) θ) := by fun_prop
  have hrightCont : Continuous B := by
    fun_prop
  have hpoint' : ∀ θ ∈ Set.Icc lo hi, A θ ≤ B θ := by
    grind
  have hintervalCore : ∫ θ in lo..hi, A θ ≤ ∫ θ in lo..hi, B θ := by
    exact intervalIntegral.integral_mono_on hlohi
      (hleftCont.intervalIntegrable lo hi) (hrightCont.intervalIntegrable lo hi) hpoint'
  have hFint : Integrable (fun θ => ‖(𝓕 F) θ‖ ^ 2) := integrable_norm_sq_schwartz _
  calc
    _ = _ := by
      ring
    _ = _ := by
        let G : ℝ → ℝ := fun θ => ‖localAdditivePolynomial s a θ‖ ^ 2
        change ∫ θ in lo..hi, G θ = ∫ θ in lo..hi, G (-θ)
        have hstart : -hi = lo := by ring
        have hend : -lo = hi := by ring
        have hcomp := intervalIntegral.integral_comp_neg (f := G) (a := lo) (b := hi)
        grind
    _ ≤ _ := by omega
    _ ≤ _ := show ∫ θ in lo..hi, B θ ≤ ∫ θ : ℝ, B θ by
        rw [intervalIntegral.integral_of_le hlohi]
        exact setIntegral_le_integral (show Integrable B by fun_prop) (Filter.Eventually.of_forall fun θ => by positivity)
    _ = _ := by
        rw [integral_const_mul]
    _ = 4 / H ^ 2 * ∫ v : ℝ, ‖F v‖ ^ 2 := by
      rw [SchwartzMap.integral_norm_sq_fourier]

theorem norm_dp_le (t) :
    ‖dp s a t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  unfold dp
  calc
    _ ≤ _ := norm_sum_le _ _
    _ = _ := by simp
