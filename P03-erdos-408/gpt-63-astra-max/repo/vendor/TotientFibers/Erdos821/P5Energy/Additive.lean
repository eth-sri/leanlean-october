module

public import Erdos821.P5.MomentNumerics
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public noncomputable section

namespace Erdos821.P5Energy
open scoped ContDiff FourierTransform SchwartzMap
open MeasureTheory Blueprint.Analytic P5Core

noncomputable def unitKernelBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / (16 * Real.pi), 1 / (8 * Real.pi), by positivity, by
    apply div_lt_div_iff₀ (by positivity) (by positivity) |>.2
    nlinarith [Real.pi_pos]⟩

noncomputable def localKernel : ℝ → ℝ := unitKernelBump.normed volume

theorem localKernel_nonneg (x : ℝ) : 0 ≤ localKernel x :=
  unitKernelBump.nonneg_normed x

theorem localKernel_integral : (∫ x : ℝ, localKernel x) = 1 :=
  unitKernelBump.integral_normed

theorem localKernel_integrable : Integrable localKernel :=
  unitKernelBump.integrable_normed

theorem localKernel_contDiff : ContDiff ℝ ∞ localKernel :=
  unitKernelBump.contDiff_normed

theorem localKernel_hasCompactSupport : HasCompactSupport localKernel :=
  unitKernelBump.hasCompactSupport_normed

noncomputable def complexKernelSchwartz : 𝓢(ℝ, ℂ) :=
  localKernel_hasCompactSupport.comp_left (map_zero Complex.ofRealCLM) |>.toSchwartzMap
    <| by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.contDiff.comp localKernel_contDiff)

noncomputable def localKernelFourier (ξ : ℝ) : ℂ :=
  𝓕 complexKernelSchwartz ξ

theorem localKernelFourier_eq_integral (ξ : ℝ) :
    localKernelFourier ξ = ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) := by
  rw [localKernelFourier, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, e]
  congr 1
  funext x
  congr 1
  · push_cast
    ring_nf

theorem localKernel_fourier_inversion (x : ℝ) :
    (localKernel x : ℂ) = ∫ ξ : ℝ, e (x * ξ) * localKernelFourier ξ := by
  have hinvx := congrFun (complexKernelSchwartz.continuous.fourierInv_fourier_eq
    complexKernelSchwartz.integrable (𝓕 complexKernelSchwartz).integrable) x
  rw [Real.fourierInv_eq'] at hinvx
  simpa [localKernelFourier, complexKernelSchwartz, SchwartzMap.fourier_coe,
    e, Circle.smul_def, mul_comm, mul_left_comm, mul_assoc] using hinvx.symm

theorem localKernelFourier_iterated_decay (r N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  let G := 𝓕 complexKernelSchwartz
  let C₀ := 2 ^ N * (Finset.Iic (N, r)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) G
  refine ⟨C₀ + 1, by positivity, ?_⟩
  intro ξ
  have hdec : (1 + |ξ|) ^ N * ‖iteratedDeriv r localKernelFourier ξ‖ ≤ C₀ := by
    rw [show localKernelFourier = 𝓕 complexKernelSchwartz by rfl]
    simpa [C₀, G, Real.norm_eq_abs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] using (SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (E := ℝ) (F := ℂ)
        (m := (N, r)) (k := N) (n := r) le_rfl le_rfl G ξ)
  have hpos : 0 < (1 + |ξ|) ^ N := pow_pos (by positivity) _
  have hnorm : ‖iteratedDeriv r localKernelFourier ξ‖ * (1 + |ξ|) ^ N ≤ C₀ := by
    nlinarith [hdec]
  have h₀ :=
    le_div_iff₀ hpos |>.2 hnorm
  exact h₀.trans <| div_le_div_iff₀ hpos hpos |>.2 <| by linarith

noncomputable def logCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

section
variable (u : ℝ)

def logCutoff : ℝ := logCutoffBump u

theorem logCutoff_eq_one (hu : |u| ≤ 1) : logCutoff u = 1 := by
  apply logCutoffBump.one_of_mem_closedBall
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq] using hu

theorem logCutoff_eq_zero (hu : 2 ≤ |u|) : logCutoff u = 0 := by
  apply logCutoffBump.zero_of_le_dist
  simpa [logCutoff, logCutoffBump, Metric.mem_closedBall, Real.dist_eq,
    dist_zero_right] using hu

end

theorem logCutoff_contDiff : ContDiff ℝ ∞ logCutoff := logCutoffBump.contDiff

def logCompactWeight (u : ℝ) : ℂ :=
  (logCutoff u : ℂ) * Complex.exp ((-u : ℝ) : ℂ)

theorem logCompactWeight_contDiff : ContDiff ℝ ∞ logCompactWeight := by
  have hcut :=
    Complex.ofRealCLM.contDiff.comp logCutoff_contDiff
  have hexp : ContDiff ℝ ∞ fun u : ℝ => Complex.exp ((-u : ℝ) : ℂ) := by
    have hneg : ContDiff ℝ ∞ fun u : ℝ => -u := contDiff_neg.comp contDiff_id
    exact Complex.contDiff_exp.comp <| Complex.ofRealCLM.contDiff.comp hneg
  exact hcut.mul hexp

theorem logCompactWeight_support_subset :
    Function.support logCompactWeight ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro u hu
  by_contra hnot
  have hout : u < -2 ∨ 2 < u := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
  have hrad : 2 ≤ |u| := by
    rcases hout with hleft | hright
    · grind
    · grind
  have hzero : logCompactWeight u = 0 := by simp [logCompactWeight, logCutoff_eq_zero u hrad]
  exact hu hzero

theorem logCompactWeight_hasCompactSupport : HasCompactSupport logCompactWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc logCompactWeight_support_subset

noncomputable def logCompactWeightSchwartz : 𝓢(ℝ, ℂ) :=
  logCompactWeight_hasCompactSupport.toSchwartzMap logCompactWeight_contDiff

theorem logCompactWeight_deriv_bound (r : ℕ) (u : ℝ) :
    ‖iteratedDeriv r logCompactWeight u‖ ≤
      SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz := by
  change ‖iteratedDeriv r (logCompactWeightSchwartz : ℝ → ℂ) u‖ ≤
    SchwartzMap.seminorm ℝ 0 r logCompactWeightSchwartz
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ logCompactWeightSchwartz r u

theorem localKernelFourier_contDiff : ContDiff ℝ ∞ localKernelFourier := 𝓕 complexKernelSchwartz |>.smooth ⊤

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add,
    show 2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I by ring,
    Complex.exp_add]

def localLogConvolutionTerm (n : ℕ) (c : ℂ) (H v : ℝ) : ℂ :=
  c * (localKernel <| v * Real.log ((n : ℝ) / v) / H : ℂ)

def localLogConvolution (s : Finset ℕ) (a : ℕ → ℂ) (H v : ℝ) : ℂ :=
  ∑ n ∈ s, localLogConvolutionTerm n (a n) H v

theorem localLogConvolutionTerm_fourier (n : ℕ) (c : ℂ) (H v : ℝ)
    (hH : 0 < H) (hv : 0 < v) (hn : 0 < (n : ℝ)) :
    localLogConvolutionTerm n c H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * (c * mellin n t) := by
  let q := H / (2 * Real.pi * v)
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hH <| mul_pos (by positivity) hv
  have hqne := hq.ne'
  have hphase (t : ℝ) :
      e (q * t * (v / H * Real.log ((n : ℝ) / v))) = mellin v (-t) * mellin n t := by
    rw [Real.log_div hn.ne' hv.ne']
    have hqv : q * t * (v / H) = t / (2 * Real.pi) := by
      trans q * (v / H) * t
      · ring
      · rw [show q * (v / H) = 1 / (2 * Real.pi) by
          dsimp [q]
          field_simp [hH.ne', hv.ne', Real.pi_ne_zero]]; ring
    rw [show q * t * (v / H * (Real.log (n : ℝ) - Real.log v)) =
      t / (2 * Real.pi) * (Real.log (n : ℝ) - Real.log v) by
        grind,
      show t / (2 * Real.pi) * (Real.log (n : ℝ) - Real.log v) =
      t * Real.log (n : ℝ) / (2 * Real.pi) +
        (-(t * Real.log v / (2 * Real.pi))) by ring, e_add]
    have hmn : e (t * Real.log (n : ℝ) / (2 * Real.pi)) = mellin n t := by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    rw [hmn, show e (-(t * Real.log v / (2 * Real.pi))) = mellin v (-t) by
      simp only [Blueprint.Analytic.mellin, e]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]]
    ring
  let F := fun ξ =>
    e (ξ * (v / H * Real.log ((n : ℝ) / v))) * localKernelFourier ξ
  have hEcont : Continuous fun ξ : ℝ => e <| ξ * (v / H * Real.log ((n : ℝ) / v)) := by
    unfold e
    fun_prop
  have hscaleInt : (∫ ξ : ℝ, F ξ) =
      (q : ℂ) * ∫ t : ℝ, F (q * t) := by
    have hcomp := MeasureTheory.Measure.integral_comp_div
      (fun t => F <| q * t) q
    have hcomp' : (∫ ξ : ℝ, (fun t : ℝ => F <| q * t) (ξ / q)) =
        ∫ ξ : ℝ, F ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      congr 1
      field_simp [hqne]
    exact Eq.trans hcomp'.symm <| Eq.trans hcomp <| by
        rw [abs_of_pos hq]
        rfl
  have hinv := localKernel_fourier_inversion <| v * Real.log ((n : ℝ) / v) / H
  have harg (ξ : ℝ) :
      v * Real.log ((n : ℝ) / v) / H * ξ =
        ξ * (v / H * Real.log ((n : ℝ) / v)) := by ring
  have hleft : localLogConvolutionTerm n c H v = c * ∫ ξ : ℝ, F ξ := by
    rw [localLogConvolutionTerm, hinv]
    congr 1
    rw [show (fun ξ => e (v * Real.log ((n : ℝ) / v) / H * ξ) *
        localKernelFourier ξ) = F by
      grind]
  rw [hleft, hscaleInt]
  change c * ((q : ℂ) * ∫ t : ℝ, F (q * t)) =
    (q : ℂ) * ∫ t : ℝ, localKernelFourier (q * t) *
      mellin v (-t) * (c * mellin n t)
  calc
    _ =
        (q : ℂ) * ∫ t : ℝ, c * F (q * t) := by
      rw [integral_const_mul]
      ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F]
      rw [hphase]
      ring

theorem localLogConvolution_fourier (s : Finset ℕ) (a : ℕ → ℂ)
    (H v : ℝ) (hH : 0 < H) (hv : 0 < v)
    (hns : ∀ n ∈ s, 0 < (n : ℝ)) :
    localLogConvolution s a H v =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (H / (2 * Real.pi * v) * t) *
          mellin v (-t) * dp s a t := by
  let q := H / (2 * Real.pi * v)
  have hq : 0 < q := div_pos hH <| mul_pos (by positivity) hv
  have hnormMellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
    simp [Blueprint.Analytic.mellin, Complex.norm_exp]
  have hKint : Integrable fun t : ℝ => localKernelFourier <| q * t := by
    simpa [q, localKernelFourier] using
      𝓕 complexKernelSchwartz |>.integrable.comp_mul_left' hq.ne'
  have htermInt (n : ℕ) : Integrable fun t : ℝ =>
      localKernelFourier (q * t) * mellin v (-t) * (a n * mellin n t) := by
    have hcont : Continuous fun t : ℝ => mellin v (-t) * (a n * mellin n t) := by
      unfold Blueprint.Analytic.mellin
      fun_prop
    have hmul := hKint.bdd_mul (c := ‖a n‖) hcont.aestronglyMeasurable
      <| Filter.Eventually.of_forall <| by
        intro t
        rw [norm_mul, hnormMellin, norm_mul, hnormMellin]
        simp
    exact hmul.congr <| Filter.Eventually.of_forall fun t => by ring
  have hsum : (∑ n ∈ s,
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
          (a n * mellin n t)) =
      ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑ n ∈ s, localKernelFourier (q * t) * mellin v (-t) *
          (a n * mellin n t) := by
    trans ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∑ n ∈ s, ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) *
            (a n * mellin n t)
    · rw [← Finset.mul_sum]
    · rw [integral_finsetSum s fun n hn => htermInt n]
  calc
    _ =
        _ := by
      unfold localLogConvolution
      apply Finset.sum_congr rfl
      intro n hn
      exact localLogConvolutionTerm_fourier n (a n) H v hH hv <| hns n hn
    _ = ((H / (2 * Real.pi * v) : ℝ) : ℂ) *
          ∫ t : ℝ, localKernelFourier (q * t) * mellin v (-t) * dp s a t :=
      Eq.trans hsum <| by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [Blueprint.Analytic.dp, Finset.mul_sum]

theorem localKernel_eq_zero_of_radius (x : ℝ)
    (hx : 1 / (8 * Real.pi) ≤ |x|) : localKernel x = 0 := by
  by_contra hne
  have hmem := Function.mem_support.mpr hne
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hxsmall : |x| < 1 / (8 * Real.pi) := by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  linarith

theorem localKernel_phase_bound (x ξ : ℝ) (hξ : |ξ| ≤ 1)
    (hx : |x| < 1 / (8 * Real.pi)) :
    ‖e (-(x * ξ)) - 1‖ ≤ 1 / 2 := by
  let z := ((2 * Real.pi * (-(x * ξ)) : ℝ) : ℂ) * Complex.I
  have hprod : |x * ξ| ≤ 1 / (8 * Real.pi) := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hξ <| abs_nonneg x) <| by simpa using le_of_lt hx
  have hz : ‖z‖ ≤ 1 / 4 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_neg]
    simp only [mul_one]
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hprod <| by positivity) <| by field_simp [Real.pi_ne_zero]; norm_num
  have h := Complex.norm_exp_sub_one_le <| hz.trans <| by norm_num
  have he : e (-(x * ξ)) = Complex.exp z := by
    simp [e, z]
  grind

theorem localKernel_phase_sub_one_mul_bound (ξ : ℝ) (hξ : |ξ| ≤ 1) (x : ℝ) :
    ‖(e (-(x * ξ)) - 1) * (localKernel x : ℂ)‖ ≤ 1 / 2 * localKernel x := by
  by_cases hk : localKernel x = 0
  · simp [hk]
  have hmem := Function.mem_support.mpr hk
  change x ∈ Function.support (unitKernelBump.normed volume) at hmem
  rw [unitKernelBump.support_normed_eq] at hmem
  have hphase := localKernel_phase_bound x ξ hξ <| by
    simpa [Metric.mem_ball, Real.dist_eq, unitKernelBump] using hmem
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| localKernel_nonneg x]
  exact mul_le_mul_of_nonneg_right hphase <| localKernel_nonneg x

theorem localKernel_complex_integrable :
    Integrable fun x : ℝ => (localKernel x : ℂ) := complexKernelSchwartz.integrable

theorem localKernel_phase_integrable (ξ : ℝ) :
    Integrable fun x : ℝ => e (-(x * ξ)) * (localKernel x : ℂ) := by
  have hk := localKernel_complex_integrable
  have hecont : Continuous fun x : ℝ => e <| -(x * ξ) := by
    unfold e
    fun_prop
  exact hk.bdd_mul (c := 1) hecont.aestronglyMeasurable
    <| Filter.Eventually.of_forall fun x => by simp [e, Complex.norm_exp]

theorem localKernel_complex_integral :
    (∫ x : ℝ, (localKernel x : ℂ)) = 1 := by
  rw [integral_complex_ofReal, localKernel_integral]
  norm_num

section
variable (ξ : ℝ) (hξ : |ξ| ≤ 1)
include hξ

theorem localKernelFourier_close_one :
    ‖localKernelFourier ξ - 1‖ ≤ 1 / 2 := by
  have hk := localKernel_complex_integrable
  have hp := localKernel_phase_integrable ξ
  have hsub := hp.sub hk
  have hbound : Integrable (1 / 2 * localKernel ·) := by
    simpa [mul_comm] using localKernel_integrable.const_mul <| 1 / 2
  rw [show localKernelFourier ξ - 1 =
      ∫ x : ℝ, e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) by
    rw [localKernelFourier_eq_integral, ← localKernel_complex_integral,
      ← integral_sub hp hk]]
  calc
    _ ≤ ∫ x : ℝ, 1 / 2 * localKernel x :=
      le_trans (norm_integral_le_integral_norm _) <| by
      apply integral_mono hsub.norm hbound
      intro x
      have h := localKernel_phase_sub_one_mul_bound ξ hξ x
      have he : e (-(x * ξ)) * (localKernel x : ℂ) - (localKernel x : ℂ) =
          (e (-(x * ξ)) - 1) * (localKernel x : ℂ) := by ring
      exact le_of_eq_of_le (congrArg norm he)
        h
    _ = _ := by rw [integral_const_mul, localKernel_integral]; norm_num

theorem localKernelFourier_norm_lower :
    1 / 2 ≤ ‖localKernelFourier ξ‖ := by
  have h := localKernelFourier_close_one ξ hξ
  have ht := norm_sub_le (localKernelFourier ξ) <| localKernelFourier ξ - 1
  rw [show localKernelFourier ξ - (localKernelFourier ξ - 1) = 1 by ring, norm_one] at ht
  linarith

end

def localConvolutionTerm (n : ℕ) (c : ℂ) (H v : ℝ) : ℂ :=
  c * (localKernel <| ((n : ℝ) - v) / H : ℂ)

section
variable (s : Finset ℕ) (a : ℕ → ℂ)

def localConvolution (H v : ℝ) : ℂ :=
  ∑ n ∈ s, localConvolutionTerm n (a n) H v

theorem localConvolution_support_subset (H : ℝ) (hH : 0 < H) :
    Function.support (localConvolution s a H) ⊆
      Set.Icc (-(1 / (8 * Real.pi)) * H)
        (((s.sup id : ℕ) : ℝ) + 1 / (8 * Real.pi) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < -(1 / (8 * Real.pi)) * H ∨
      ((s.sup id : ℕ) : ℝ) + 1 / (8 * Real.pi) * H < v := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hvin
  have hzero : localConvolution s a H v = 0 := by
    unfold localConvolution
    apply Finset.sum_eq_zero
    intro n hn
    have hnle : n ≤ s.sup id := Finset.le_sup (f := id) hn
    have hrH : 0 < 1 / (8 * Real.pi) * H := mul_pos (by positivity) hH
    have hrad : 1 / (8 * Real.pi) ≤ |((n : ℝ) - v) / H| := by
      have hdiff : 1 / (8 * Real.pi) * H ≤ |(n : ℝ) - v| := by
        rcases hvout with hleft | hright
        · grind
        · have hnle' : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by exact_mod_cast hnle
          have hsum : (n : ℝ) + 1 / (8 * Real.pi) * H ≤
              ((s.sup id : ℕ) : ℝ) + 1 / (8 * Real.pi) * H := by linarith
          grind
      rw [abs_div, abs_of_pos hH]
      exact le_div_iff₀ hH |>.2 hdiff
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ hrad]
  exact hv hzero

theorem localConvolution_contDiff (H : ℝ) :
    ContDiff ℝ ∞ <| localConvolution s a H := by
  unfold localConvolution
  apply ContDiff.sum
  intro n hn
  have harg : ContDiff ℝ ∞ fun v : ℝ => ((n : ℝ) - v) / H := by fun_prop
  have hKc :=
    Complex.ofRealCLM.contDiff.comp <| localKernel_contDiff.comp harg
  exact contDiff_const.mul hKc

end

section
variable (n : ℕ) (c : ℂ)

section
variable (H : ℝ)

theorem localConvolutionTerm_support_subset (hH : 0 < H) :
    Function.support (localConvolutionTerm n c H) ⊆
      Set.Icc ((n : ℝ) - 1 / (8 * Real.pi) * H)
        ((n : ℝ) + 1 / (8 * Real.pi) * H) := by
  intro v hv
  by_contra hvin
  have hvout : v < (n : ℝ) - 1 / (8 * Real.pi) * H ∨
      (n : ℝ) + 1 / (8 * Real.pi) * H < v := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hvin
  have hrad : 1 / (8 * Real.pi) ≤ |((n : ℝ) - v) / H| := by
    have hrH : 0 < 1 / (8 * Real.pi) * H := mul_pos (by positivity) hH
    have hdiff : 1 / (8 * Real.pi) * H ≤ |(n : ℝ) - v| := by
      rcases hvout with hleft | hright
      · grind
      · grind
    rw [abs_div, abs_of_pos hH]
    exact le_div_iff₀ hH |>.2 hdiff
  exact hv <| by
    simp [localConvolutionTerm, localKernel_eq_zero_of_radius _ hrad]

theorem localConvolutionTerm_contDiff :
    ContDiff ℝ ∞ <| localConvolutionTerm n c H := by
  unfold localConvolutionTerm
  have harg : ContDiff ℝ ∞ fun v : ℝ => ((n : ℝ) - v) / H := by fun_prop
  have hKc :=
    Complex.ofRealCLM.contDiff.comp <| localKernel_contDiff.comp harg
  exact contDiff_const.mul hKc

theorem localConvolutionTerm_integrable
    (hH : 0 < H) : Integrable <| localConvolutionTerm n c H := by
  exact localConvolutionTerm_contDiff n c H |>.continuous.integrable_of_hasCompactSupport <| HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      <| localConvolutionTerm_support_subset n c H hH

end

variable (H θ : ℝ) (hH : 0 < H)
include hH

theorem localConvolutionTerm_phase_integrable :
    Integrable fun v : ℝ => e (-(v * θ)) * localConvolutionTerm n c H v := by
  have hterm := localConvolutionTerm_integrable n c H hH
  have hecont : Continuous fun v : ℝ => e <| -(v * θ) := by
    unfold e
    fun_prop
  exact hterm.bdd_mul (c := 1) hecont.aestronglyMeasurable
    <| Filter.Eventually.of_forall fun v => by simp [e, Complex.norm_exp]

theorem localConvolutionTerm_fourier :
    (∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v) =
      c * e (-((n : ℝ) * θ)) * (H : ℂ) * localKernelFourier (-(H * θ)) := by
  let g := fun u => e (u * (H * θ)) * (localKernel u : ℂ)
  have hphase (v : ℝ) :
      e (-(v * θ)) * localConvolutionTerm n c H v =
        c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H) := by
    have harg : -(v * θ) = -((n : ℝ) * θ) +
        ((n : ℝ) - v) / H * (H * θ) := by
      field_simp [hH.ne']
      ring
    unfold localConvolutionTerm g
    rw [harg, e_add]
    ring
  have htermIntegral :
      (∫ v : ℝ, e (-(v * θ)) * localConvolutionTerm n c H v) =
        c * e (-((n : ℝ) * θ)) * (∫ v : ℝ, g (((n : ℝ) - v) / H)) := by
    trans ∫ v : ℝ, c * e (-((n : ℝ) * θ)) * g (((n : ℝ) - v) / H)
    · grind
    · rw [integral_const_mul]
  have hsubst : (∫ v : ℝ, g (((n : ℝ) - v) / H)) =
      (H : ℂ) * (∫ u : ℝ, g u) := by
    have hshift : (∫ v : ℝ, g (-(v - (n : ℝ)) / H)) =
        ∫ v : ℝ, g (-v / H) := by
      simpa [sub_eq_add_neg] using
        (MeasureTheory.integral_add_right_eq_self
          (fun v => g <| -v / H) <| -(n : ℝ))
    have hscale : (∫ v : ℝ, g (-v / H)) =
        |(-1 / H : ℝ)⁻¹| • (∫ u : ℝ, g u) := by
      rw [show (fun v : ℝ => g <| -v / H) = fun v => g <| -1 / H * v by
        funext v
        congr 1
        ring, MeasureTheory.Measure.integral_comp_mul_left]
    calc
      _ = ∫ v : ℝ, g (-v / H) :=
        Eq.trans (by
        simp) hshift
      _ = (H : ℂ) * (∫ u : ℝ, g u) :=
        Eq.trans hscale <| by
        rw [show (-1 / H : ℝ)⁻¹ = -H by field_simp, abs_neg, abs_of_pos hH]
        simp
  have hg : (∫ u : ℝ, g u) = localKernelFourier (-(H * θ)) := by
    rw [localKernelFourier_eq_integral]
    apply integral_congr_ae
    filter_upwards with u
    change e (u * (H * θ)) * (localKernel u : ℂ) =
      e (-(u * (-(H * θ)))) * (localKernel u : ℂ)
    congr 1
    congr 1
    ring
  rw [htermIntegral, hsubst, hg]
  ring

end

noncomputable def localConvolutionSchwartz (s : Finset ℕ) (a : ℕ → ℂ)
    (H : ℝ) (hH : 0 < H) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc
      (localConvolution_support_subset s a H hH) |>.toSchwartzMap
    <| localConvolution_contDiff s a H

theorem fourierSchwartz_eq_e_integral (f : 𝓢(ℝ, ℂ)) (θ : ℝ) :
    𝓕 f θ = ∫ v : ℝ, e (-(v * θ)) * f v := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  congr 1
  funext v
  simp only [e]
  congr 1
  push_cast
  ring_nf

theorem localConvolutionFourier_eq (s : Finset ℕ) (a : ℕ → ℂ)
    (H θ : ℝ) (hH : 0 < H) :
    (𝓕 <| localConvolutionSchwartz s a H hH) θ =
      (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
  rw [fourierSchwartz_eq_e_integral]
  calc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      change e (-(v * θ)) *
          (∑ n ∈ s, localConvolutionTerm n (a n) H v) =
        ∑ n ∈ s, e (-(v * θ)) * localConvolutionTerm n (a n) H v
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s,
        a n * e (-((n : ℝ) * θ)) * (H : ℂ) * localKernelFourier (-(H * θ)) :=
      Eq.trans (integral_finsetSum s fun n hn => localConvolutionTerm_phase_integrable n (a n) H θ hH) <| by
      apply Finset.sum_congr rfl
      intro n hn
      apply localConvolutionTerm_fourier <;> assumption
    _ = _ := by
      rw [localAdditivePolynomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring

@[simp] theorem norm_mellin (x t : ℝ) : ‖mellin x t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]

theorem continuous_localAdditivePolynomial (s : Finset ℕ) (a : ℕ → ℂ) :
    Continuous <| localAdditivePolynomial s a := by
  exact continuous_finsetSum _ fun n _ => continuous_const.mul <| by
    unfold e
    fun_prop

theorem integrable_norm_sq_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (‖f ·‖ ^ 2) := by
  have hnorm : Integrable (‖f ·‖) := f.integrable.norm
  have hbound (x : ℝ) : ‖‖f x‖‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := by
    rw [Real.norm_eq_abs, abs_of_nonneg <| norm_nonneg _]
    exact SchwartzMap.norm_le_seminorm ℝ f x
  simpa [pow_two] using (hnorm.bdd_mul f.continuous.norm.aestronglyMeasurable
    <| Filter.Eventually.of_forall hbound)

variable (s : Finset ℕ) (a : ℕ → ℂ)

set_option maxHeartbeats 1000000 in
theorem localConvolution_energy_bound (H : ℝ) (hH : 0 < H) :
    (∫ θ in (-1 / H)..(1 / H), ‖localAdditivePolynomial s a θ‖ ^ 2) ≤
      4 / H ^ 2 * (∫ v : ℝ, ‖localConvolution s a H v‖ ^ 2) := by
  let lo : ℝ := -1 / H
  let hi : ℝ := 1 / H
  let F : 𝓢(ℝ, ℂ) := localConvolutionSchwartz s a H hH
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    have hp : 0 < 1 / H := one_div_pos.mpr hH
    have hstrict : -(1 / H) < 1 / H := by linarith [hp]
    simpa only [neg_div] using hstrict.le
  have hθBound (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) : |H * θ| ≤ 1 := by
    have hθabs : |θ| ≤ 1 / H := by
      have hθ' := hmem.1
      have hθ'' := hmem.2
      dsimp [lo, hi] at hθ' hθ''
      have hlow : -(1 / H) ≤ θ := by simpa only [neg_div] using hθ'
      exact abs_le.mpr ⟨hlow, hθ''⟩
    rw [abs_mul, abs_of_pos hH]
    calc
      H * |θ| ≤ H * (1 / H) := mul_le_mul_of_nonneg_left hθabs hH.le
      _ = 1 := by field_simp [hH.ne']
  have hpoint (θ : ℝ) (hmem : θ ∈ Set.Icc lo hi) :
      ‖localAdditivePolynomial s a <| -θ‖ ^ 2 ≤
        4 / H ^ 2 * ‖𝓕 F θ‖ ^ 2 := by
    have hlow := localKernelFourier_norm_lower (-(H * θ)) <| by
      simpa only [abs_neg] using hθBound θ hmem
    have hFEq : 𝓕 F θ =
        (H : ℂ) * localKernelFourier (-(H * θ)) * localAdditivePolynomial s a (-θ) := by
      dsimp [F]
      exact localConvolutionFourier_eq s a H θ hH
    have hnorm : ‖𝓕 F θ‖ = H *
        ‖localKernelFourier <| -(H * θ)‖ *
        ‖localAdditivePolynomial s a <| -θ‖ := by
      rw [hFEq, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH]
    have hlin : ‖localAdditivePolynomial s a <| -θ‖ ≤
        2 / H * ‖𝓕 F θ‖ := by
      rw [hnorm]
      have hK : 1 ≤ 2 * ‖localKernelFourier <| -(H * θ)‖ := by linarith
      calc
        ‖localAdditivePolynomial s a <| -θ‖ = 1 * ‖localAdditivePolynomial s a <| -θ‖ := by ring
        _ ≤ 2 * ‖localKernelFourier <| -(H * θ)‖ *
            ‖localAdditivePolynomial s a <| -θ‖ :=
          mul_le_mul_of_nonneg_right hK <| norm_nonneg _
        _ = 2 / H *
            (H * ‖localKernelFourier <| -(H * θ)‖ *
              ‖localAdditivePolynomial s a <| -θ‖) := by
          field_simp [hH.ne']
    have hsq : ‖localAdditivePolynomial s a <| -θ‖ ^ 2 ≤
        (2 / H * ‖𝓕 F θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hcoef : (2 / H) ^ 2 = 4 / H ^ 2 := by field_simp [hH.ne']; ring
    rw [mul_pow] at hsq
    rw [hcoef] at hsq
    exact hsq
  let A : ℝ → ℝ := fun θ => ‖localAdditivePolynomial s a <| -θ‖ ^ 2
  let B : ℝ → ℝ := fun θ => 4 / H ^ 2 * ‖𝓕 F θ‖ ^ 2
  have hleftCont : Continuous A := by
    dsimp [A]
    exact continuous_localAdditivePolynomial s a |>.comp continuous_neg |>.norm.pow 2
  have hFourierCont : Continuous
      fun θ : ℝ => 𝓕 F θ := by fun_prop
  have hrightCont : Continuous B := by
    dsimp [B]
    exact continuous_const.mul <| hFourierCont.norm.pow 2
  have hpoint' : ∀ θ ∈ Set.Icc lo hi, A θ ≤ B θ := by
    intro θ hθ
    exact hpoint θ hθ
  have hintervalCore : (∫ θ in lo..hi, A θ) ≤ ∫ θ in lo..hi, B θ := by
    apply intervalIntegral.integral_mono_on hlohi
      (hleftCont.intervalIntegrable lo hi) <| hrightCont.intervalIntegrable lo hi
    exact hpoint'
  have hinterval :
      (∫ θ in lo..hi, ‖localAdditivePolynomial s a <| -θ‖ ^ 2) ≤
        ∫ θ in lo..hi, B θ := by
    have hA : (∫ θ in lo..hi, ‖localAdditivePolynomial s a <| -θ‖ ^ 2) =
        ∫ θ in lo..hi, A θ := rfl
    rw [hA]
    exact hintervalCore
  have hsym :
      (∫ θ in lo..hi, ‖localAdditivePolynomial s a θ‖ ^ 2) =
        (∫ θ in lo..hi, ‖localAdditivePolynomial s a <| -θ‖ ^ 2) := by
    let G : ℝ → ℝ := fun θ => ‖localAdditivePolynomial s a θ‖ ^ 2
    change (∫ θ in lo..hi, G θ) = ∫ θ in lo..hi, G (-θ)
    have hstart : -hi = lo := by simp [lo, hi, neg_div]
    have hend : -lo = hi := by simp [lo, hi, neg_div]
    have hcomp := intervalIntegral.integral_comp_neg (f := G) (a := lo) (b := hi)
    have hcomp' : (∫ θ in lo..hi, G (-θ)) = ∫ θ in lo..hi, G θ := by
      simpa only [hstart, hend] using hcomp
    exact hcomp'.symm
  have hFint : Integrable fun θ : ℝ => ‖𝓕 F θ‖ ^ 2 := by
    exact integrable_norm_sq_schwartz <| 𝓕 F
  have hBint : Integrable B := by
    dsimp [B]
    simpa [mul_comm] using hFint.const_mul <| 4 / H ^ 2
  have hBset : (∫ θ in Set.Ioc lo hi, B θ) ≤ ∫ θ : ℝ, B θ :=
    setIntegral_le_integral hBint <| Filter.Eventually.of_forall fun θ => by positivity
  have hBinterval : (∫ θ in lo..hi, B θ) ≤ ∫ θ : ℝ, B θ := by
    rw [intervalIntegral.integral_of_le hlohi]
    exact hBset
  have hBfull : (∫ θ : ℝ, B θ) =
      4 / H ^ 2 * (∫ θ : ℝ, ‖𝓕 F θ‖ ^ 2) := by
    dsimp [B]
    rw [integral_const_mul]
  calc
    _ = ∫ θ in lo..hi, ‖localAdditivePolynomial s a θ‖ ^ 2 := by
      dsimp [lo, hi]
    _ = ∫ θ in lo..hi, ‖localAdditivePolynomial s a <| -θ‖ ^ 2 := hsym
    _ ≤ ∫ θ in lo..hi, B θ := hinterval
    _ ≤ ∫ θ : ℝ, B θ := hBinterval
    _ = 4 / H ^ 2 * (∫ θ : ℝ, ‖𝓕 F θ‖ ^ 2) := hBfull
    _ = 4 / H ^ 2 * (∫ v : ℝ, ‖F v‖ ^ 2) := by
      rw [SchwartzMap.integral_norm_sq_fourier]

theorem norm_dp_le (t : ℝ) :
    ‖dp s a t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
  unfold dp
  exact le_of_le_of_eq (norm_sum_le _ _) <| by simp

end Erdos821.P5Energy
