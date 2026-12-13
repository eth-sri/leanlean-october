module

public import Erdos821.P5Energy.Additive
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Derivative bounds for the dilated Fourier amplitude and the resulting decay of the
`u`-Fourier transform of the compact Mellin amplitude product. -/

@[expose] public noncomputable section

namespace Erdos821.P5Energy

section
open scoped ContDiff FourierTransform Nat
open MeasureTheory

/-- The dilated amplitude `u ↦ K̂(c e^{-u})`. -/
def amp (c u : ℝ) : ℂ := localKernelFourier <| c * Real.exp (-u)

theorem amp_contDiff (c : ℝ) : ContDiff ℝ ∞ <| amp c := by
  exact localKernelFourier_contDiff.comp <| by fun_prop

theorem localKernelFourier_iter_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ 2, ∀ ξ : ℝ,
    ‖iteratedFDeriv ℝ i localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  obtain ⟨C0, hC0, h0⟩ := localKernelFourier_iterated_decay 0 N
  obtain ⟨C1, hC1, h1⟩ := localKernelFourier_iterated_decay 1 N
  obtain ⟨C2, hC2, h2⟩ := localKernelFourier_iterated_decay 2 N
  refine ⟨C0 + C1 + C2, by positivity, ?_⟩
  intro i hi ξ
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hp : 0 < (1 + |ξ|) ^ N := by positivity
  interval_cases i
  · exact h0 ξ |>.trans <| div_le_div_of_nonneg_right (by linarith) hp.le
  · exact h1 ξ |>.trans <| div_le_div_of_nonneg_right (by linarith) hp.le
  · exact h2 ξ |>.trans <| div_le_div_of_nonneg_right (by linarith) hp.le

theorem iteratedDeriv_scaled_exp (c : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun u : ℝ => c * Real.exp (-u)) u = c * ((-1) ^ k * Real.exp (-u)) := by
  rw [show (fun u : ℝ => c * Real.exp (-u)) = fun u => c * Real.exp ((-1) * u) by
    funext x; congr 2; ring, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  ring_nf

theorem amp_iter_bound (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u : ℝ,
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c * Real.exp (-u)|) ^ N := by
  obtain ⟨C, hC, hbound⟩ := localKernelFourier_iter_bound <| N + 2
  refine ⟨2 * C, by positivity, ?_⟩
  intro i hi c u
  set x : ℝ := c * Real.exp (-u) with hx
  set D : ℝ := 1 + |x| with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [abs_nonneg x]
  have hDpos : 0 < D := by linarith
  have hcomp := norm_iteratedFDeriv_comp_le (g := localKernelFourier)
    (f := fun u : ℝ => c * Real.exp (-u)) (n := i) localKernelFourier_contDiff (by fun_prop)
    (by exact_mod_cast le_top) u (C := C / D ^ (N + 2)) (D := D)
    (fun k hk => hbound k (hk.trans hi) x)
    fun k hk1 hk2 => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_scaled_exp]
      rw [show ‖c * ((-1) ^ k * Real.exp (-u))‖ = |x| by
        rw [hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_mul, abs_of_pos <| Real.exp_pos _]]
      exact le_trans (by linarith) <| le_self_pow₀ hD1 <| by omega
  have hamp : amp c = localKernelFourier ∘ (fun u : ℝ => c * Real.exp (-u)) := rfl
  rw [hamp]
  refine hcomp.trans ?_
  have hfact : (i ! : ℝ) ≤ 2 := by
    interval_cases i <;> norm_num [Nat.factorial]
  calc _ ≤ 2 * (C / D ^ (N + 2)) * D ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfact <| by positivity) (pow_le_pow_right₀ hD1 hi)
          (by positivity) <| by positivity
    _ = _ := by
        rw [pow_add D N 2]; field_simp

/-- On `u ≤ 2` the dilation `e^{-u}` is bounded below, giving decay in the scale `c`. -/
theorem amp_iter_bound_le_two (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u : ℝ, u ≤ 2 →
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c|) ^ N := by
  obtain ⟨B, hB, hbound⟩ := amp_iter_bound N
  refine ⟨B * Real.exp 2 ^ N, by positivity, ?_⟩
  intro i hi c u hu
  refine hbound i hi c u |>.trans ?_
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have he1 : 1 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2; linarith
  have hcx : 1 + |c| ≤ Real.exp 2 * (1 + |c * Real.exp (-u)|) := by
    rw [show |c| = |c * Real.exp (-u)| * Real.exp u by
      rw [abs_mul, abs_of_pos <| Real.exp_pos _, mul_assoc, he, mul_one]]
    have h0 : 0 ≤ |c * Real.exp (-u)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) h0]
  have hpow : (1 + |c|) ^ N ≤ Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcx N
  rw [div_le_div_iff₀ (by positivity) <| by positivity]
  nlinarith

/-- Binomial bookkeeping for second-order Leibniz bounds. -/
theorem choose_sum_bound {n : ℕ} (hn : n ≤ 2) (a b : ℕ → ℝ) (A B : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ i ≤ n, a i ≤ A) (hb : ∀ i ≤ n, b i ≤ B) :
    ∑ i ∈ Finset.range <| n + 1, (n.choose i : ℝ) * a i * b (n - i) ≤ 4 * A * B := by
  have hA := ha0 0 |>.trans <| ha 0 <| Nat.zero_le _
  have hB := hb0 0 |>.trans <| hb 0 <| Nat.zero_le _
  calc _
      ≤ ∑ i ∈ Finset.range <| n + 1, (n.choose i : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul (mul_le_mul_of_nonneg_left (ha i <| Nat.lt_succ_iff.mp <| Finset.mem_range.mp hi) <| by positivity)
          (hb (n - i) <| Nat.sub_le n i) (hb0 _) <| by positivity
    _ = (2 : ℝ) ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast (Nat.sum_range_choose n)
    _ ≤ _ := by
        have : (2 : ℝ) ^ n ≤ 4 := le_of_le_of_eq (pow_le_pow_right₀ (by norm_num) hn) <| by norm_num
        gcongr

theorem mul_iter_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : ℝ)
    {A B : ℝ} (hA : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hB : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g u‖ ≤ B) :
    ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun y => f y * g y) u‖ ≤ 4 * A * B := by
  intro n hn
  refine norm_iteratedFDeriv_mul_le hf hg u (by exact_mod_cast le_top) |>.trans ?_
  exact choose_sum_bound hn (‖iteratedFDeriv ℝ · f u‖)
    (‖iteratedFDeriv ℝ · g u‖) A B (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i hi => hA i <| hi.trans hn) fun i hi => hB i <| hi.trans hn

section
variable {g : ℝ → ℂ} (hsupp : Function.support g ⊆ Set.Icc (-2) 2) (i : ℕ) {u : ℝ}
  (hu : u ∉ Set.Icc (-2 : ℝ) 2)
include hsupp hu

/-- Iterated derivatives vanish off a closed interval containing the support. -/
theorem iteratedFDeriv_eq_zero_of_notMem :
    iteratedFDeriv ℝ i g u = 0 := by
  by_contra hne
  exact hu <| closure_minimal hsupp isClosed_Icc <| support_iteratedFDeriv_subset i <| Function.mem_support.mpr hne

theorem iteratedDeriv_eq_zero_of_notMem :
    iteratedDeriv i g u = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_eq_zero_of_notMem hsupp i hu, norm_zero]

end

/-- The Fourier transform of a function supported in `[-2,2]` and bounded by `A`. -/
theorem norm_fourier_le_of_support {f : ℝ → ℂ} (hsupp : ∀ u ∉ Set.Icc (-2 : ℝ) 2, f u = 0)
    {A : ℝ} (hA : ∀ u, ‖f u‖ ≤ A) (η : ℝ) : ‖𝓕 f η‖ ≤ 4 * A := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2 : ℝ) 2)
    fun u hu => by simp [hsupp u hu]]
  refine norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Icc]) (C := A) (fun u _ => ?_) |>.trans ?_
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hA u
  · rw [show volume.real (Set.Icc (-2 : ℝ) 2) = 4 by
        simp [Measure.real, Real.volume_Icc]; norm_num]; linarith

/-- Two integrations by parts: decay of the Fourier transform of a compactly supported `C²`
function, quantified by sup bounds of its derivatives of order at most two. -/
theorem fourier_decay_of_compact {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) {A : ℝ}
    (hA : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i g u‖ ≤ A) (η : ℝ) :
    (1 + (2 * Real.pi * η) ^ 2) * ‖𝓕 g η‖ ≤ 8 * A := by
  have hzero : ∀ n : ℕ, ∀ u ∉ Set.Icc (-2 : ℝ) 2, iteratedDeriv n g u = 0 :=
    fun n u hu => iteratedDeriv_eq_zero_of_notMem hsupp n hu
  have hbd : ∀ n ≤ 2, ∀ u, ‖iteratedDeriv n g u‖ ≤ A := by
    intro n hn u
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hA n hn u
  have hint : ∀ n : ℕ, Integrable <| iteratedDeriv n g := by
    intro n
    apply Continuous.integrable_of_hasCompactSupport
    · exact hg.continuous_iteratedDeriv n <| by exact_mod_cast le_top
    · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro u hu
      by_contra hnot
      exact hu <| hzero n u hnot
  have h0 : ‖𝓕 g η‖ ≤ 4 * A := by
    simpa using (norm_fourier_le_of_support (f := iteratedDeriv 0 g) (hzero 0) (hbd 0 <| by norm_num) η)
  have h2 :=
    norm_fourier_le_of_support (hzero 2) (hbd 2 le_rfl) η
  rw [Real.fourier_iteratedDeriv (f := g) (N := 2) (n := 2) (hg.of_le <| by exact_mod_cast le_top)
    (fun n _ => hint n) le_rfl] at h2
  have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) ^ 2 • 𝓕 g η‖ =
      (2 * Real.pi * η) ^ 2 * ‖𝓕 g η‖ := by
    rw [norm_smul, norm_pow]
    congr 1
    rw [show ‖2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)‖ = |2 * Real.pi * η| by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      simp, sq_abs]
  nlinarith

/-- The compact amplitude product whose `u`-Fourier transform is the Mellin kernel. -/
def gfun (c c' u : ℝ) : ℂ := logCompactWeight u * (amp c u * starRingEnd ℂ (amp c' u))

theorem conj_amp_eq (c : ℝ) :
    (fun u => starRingEnd ℂ <| amp c u) = (Complex.conjLIE : ℂ → ℂ) ∘ amp c := rfl

theorem conj_amp_contDiff (c : ℝ) : ContDiff ℝ ∞ fun u => starRingEnd ℂ <| amp c u := by
  exact Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp <| amp_contDiff c

theorem gfun_contDiff (c c' : ℝ) : ContDiff ℝ ∞ <| gfun c c' :=
  logCompactWeight_contDiff.mul <| amp_contDiff c |>.mul <| conj_amp_contDiff c'

theorem gfun_support (c c' : ℝ) : Function.support (gfun c c') ⊆ Set.Icc (-2) 2 := by
  intro u hu
  apply logCompactWeight_support_subset
  intro hz
  apply hu
  simp [gfun, hz]

theorem gfun_iter_bound (N : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ c c' : ℝ, ∀ i ≤ 2, ∀ u : ℝ,
    ‖iteratedFDeriv ℝ i (gfun c c') u‖ ≤ A / ((1 + |c|) ^ N * (1 + |c'|) ^ N) := by
  obtain ⟨B, hB, hamp⟩ := amp_iter_bound_le_two N
  let W := SchwartzMap.seminorm ℝ 0 0 logCompactWeightSchwartz +
    SchwartzMap.seminorm ℝ 0 1 logCompactWeightSchwartz +
    SchwartzMap.seminorm ℝ 0 2 logCompactWeightSchwartz
  refine ⟨16 * (W + 1) * B ^ 2, by positivity, ?_⟩
  intro c c' i hi u
  by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
  · have hu2 := hu.2
    have hw : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k logCompactWeight u‖ ≤ W := by
      intro k hk
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine logCompactWeight_deriv_bound k u |>.trans ?_
      have h0 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) logCompactWeightSchwartz
      have h1 := apply_nonneg (SchwartzMap.seminorm ℝ 0 1) logCompactWeightSchwartz
      have h2 := apply_nonneg (SchwartzMap.seminorm ℝ 0 2) logCompactWeightSchwartz
      interval_cases k <;> simp only [W] <;> linarith
    have hprod := mul_iter_bound (amp_contDiff c) (conj_amp_contDiff c') u
      (fun k hk => hamp k hk c u hu2) <| by
        intro k hk
        rw [conj_amp_eq, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
        exact hamp k hk c' u hu2
    refine mul_iter_bound logCompactWeight_contDiff
      (amp_contDiff c |>.mul <| conj_amp_contDiff c') u hw hprod i hi |>.trans ?_
    rw [le_div_iff₀ <| by positivity]
    have hexp : 4 * W * (4 * (B / (1 + |c|) ^ N) * (B / (1 + |c'|) ^ N)) *
        ((1 + |c|) ^ N * (1 + |c'|) ^ N) = 16 * W * B ^ 2 := by
      field_simp
      ring
    rw [hexp]
    nlinarith [sq_nonneg B]
  · rw [iteratedFDeriv_eq_zero_of_notMem (gfun_support c c') i hu, norm_zero]
    positivity

end

/-! The Mellin kernel `M(t,t')`, its decay, and the Schur bound for the weighted
`u`-energy of the log-coordinate amplitude transform. -/

section
open scoped ContDiff FourierTransform
open MeasureTheory

/-- `e^{i x}`. -/
def phase (x : ℝ) : ℂ := Complex.exp <| (x : ℂ) * Complex.I

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase : Continuous phase := by
  unfold phase; fun_prop

/-- The amplitude with its oscillation, in log coordinates. -/
def ampE (h t u : ℝ) : ℂ := amp (h * t / (2 * Real.pi)) u * phase (-(t * u))

/-- Polynomial decay weight. -/
def omega (h : ℝ) (N : ℕ) (t : ℝ) : ℝ := ((1 + |h * t|) ^ N)⁻¹

/-- Schur kernel. -/
def kern (ξ : ℝ) : ℝ := (1 + ξ ^ 2)⁻¹

section
variable (h : ℝ) (N : ℕ)

theorem omega_nonneg (t : ℝ) : 0 ≤ omega h N t := by
  unfold omega; positivity

theorem omega_le_one (t : ℝ) : omega h N t ≤ 1 := by
  unfold omega
  bound

theorem continuous_omega : Continuous <| omega h N := by
  unfold omega
  apply Continuous.inv₀ <| by fun_prop
  intro t; positivity

end

theorem integrable_omega {h : ℝ} (hh : h ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    Integrable <| omega h N := by
  refine integrable_inv_one_add_sq.comp_mul_left' hh |>.mono' (continuous_omega h N).aestronglyMeasurable
    <| Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg <| omega_nonneg h N t]
  unfold omega
  apply inv_anti₀ <| by positivity
  exact le_trans (by
        nlinarith [sq_abs (h * t), abs_nonneg (h * t)])
    <| pow_le_pow_right₀ (by linarith [abs_nonneg (h * t)]) hN

theorem kern_nonneg (ξ : ℝ) : 0 ≤ kern ξ := by unfold kern; positivity

theorem continuous_kern : Continuous kern := by
  unfold kern
  apply Continuous.inv₀ <| by fun_prop
  intro t; positivity

theorem integrable_kern : Integrable kern := integrable_inv_one_add_sq

theorem integral_kern_sub (t : ℝ) : ∫ t' : ℝ, kern (t - t') = Real.pi := by
  rw [integral_sub_left_eq_self kern volume t]
  exact integral_univ_inv_one_add_sq

section
variable (h t t' : ℝ)

/-- The Mellin kernel. -/
def Mker : ℂ :=
  ∫ u : ℝ, logCompactWeight u * (ampE h t u * starRingEnd ℂ (ampE h t' u))

theorem Mker_eq_fourier :
    Mker h t t' = 𝓕 (gfun (h * t / (2 * Real.pi)) <| h * t' / (2 * Real.pi))
      ((t - t') / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Mker]
  congr 1
  funext u
  have he : phase (-(t * u)) * starRingEnd ℂ (phase <| -(t' * u)) =
      Complex.exp (((-2 * Real.pi * u * ((t - t') / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) := by
    unfold phase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [smul_eq_mul, ← he]
  unfold ampE gfun
  rw [map_mul]
  ring

end

theorem Mker_bound (N : ℕ) : ∃ Cm : ℝ, 0 < Cm ∧ ∀ h t t' : ℝ,
    ‖Mker h t t'‖ ≤ Cm * (omega h N t * omega h N t') * kern (t - t') := by
  obtain ⟨A, hA, hg⟩ := gfun_iter_bound N
  refine ⟨8 * A * (2 * Real.pi) ^ N * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro h t t'
  set c := h * t / (2 * Real.pi) with hc
  set c' := h * t' / (2 * Real.pi) with hc'
  have hdec := fourier_decay_of_compact (gfun_contDiff c c') (gfun_support c c')
    (A := A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) (hg c c')
    <| (t - t') / (2 * Real.pi)
  rw [show 2 * Real.pi * ((t - t') / (2 * Real.pi)) = t - t' by
    field_simp, ← Mker_eq_fourier] at hdec
  -- compare the scales `c` and `h t`
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : ∀ x : ℝ, (1 + |h * x|) ^ N ≤
      (2 * Real.pi) ^ N * (1 + |h * x / (2 * Real.pi)|) ^ N := by
    intro x
    rw [← mul_pow]
    apply pow_le_pow_left₀ <| by positivity
    rw [show |h * x| = 2 * Real.pi * |h * x / (2 * Real.pi)| by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      field_simp]
    nlinarith [abs_nonneg (h * x / (2 * Real.pi))]
  have hw : ∀ x : ℝ, ((1 + |h * x / (2 * Real.pi)|) ^ N)⁻¹ ≤
      (2 * Real.pi) ^ N * omega h N x := by
    intro x
    unfold omega
    have hp1 : 0 < (1 + |h * x|) ^ N := by positivity
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ <| by positivity, div_mul_eq_mul_div, le_div_iff₀ hp1]
    linarith [hscale x]
  have hM : ‖Mker h t t'‖ ≤ 8 * (A / ((1 + |c|) ^ N * (1 + |c'|) ^ N)) * kern (t - t') := by
    unfold kern
    rw [← div_eq_mul_inv, le_div_iff₀ <| by positivity]
    linarith
  refine hM.trans ?_
  have hwc := hw t
  have hwc' := hw t'
  rw [← hc] at hwc
  rw [← hc'] at hwc'
  have hprod : A / ((1 + |c|) ^ N * (1 + |c'|) ^ N) ≤
      A * ((2 * Real.pi) ^ N * omega h N t) * ((2 * Real.pi) ^ N * omega h N t') := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hwc hwc' (by positivity) <| mul_nonneg (by positivity) <| omega_nonneg _ _ _) hA.le
  have hk0 := kern_nonneg <| t - t'
  calc _ ≤
      8 * (A * ((2 * Real.pi) ^ N * omega h N t) * ((2 * Real.pi) ^ N * omega h N t')) *
        kern (t - t') := by gcongr
    _ = _ := by ring

end

/-! Schur bound for the weighted `u`-energy of the log-coordinate amplitude transform:
expanding the square, Fubini, the Mellin kernel decay and AM–GM. No Plancherel or
Minkowski inequality in `u` is needed. -/

open scoped ContDiff ComplexConjugate
open MeasureTheory

theorem inv_scale_le_omega (h : ℝ) (N : ℕ) (x : ℝ) :
    ((1 + |h * x / (2 * Real.pi)|) ^ N)⁻¹ ≤ (2 * Real.pi) ^ N * omega h N x := by
  have hpi1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale : (1 + |h * x|) ^ N ≤ (2 * Real.pi) ^ N * (1 + |h * x / (2 * Real.pi)|) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ <| by positivity
    rw [show |h * x| = 2 * Real.pi * |h * x / (2 * Real.pi)| by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      field_simp]
    nlinarith [abs_nonneg (h * x / (2 * Real.pi))]
  unfold omega
  have hp1 : 0 < (1 + |h * x|) ^ N := by positivity
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ <| by positivity, div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith

theorem ampE_le_omega (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ h t u : ℝ, u ≤ 2 →
    ‖ampE h t u‖ ≤ B * omega h N t := by
  obtain ⟨B, hB, hamp⟩ := amp_iter_bound_le_two N
  refine ⟨B * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro h t u hu
  have h0 := hamp 0 (by norm_num) (h * t / (2 * Real.pi)) u hu
  rw [norm_iteratedFDeriv_zero] at h0
  rw [ampE, norm_mul, norm_phase, mul_one]
  refine h0.trans ?_
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_scale_le_omega h N t) hB.le

theorem logCompactWeight_integrable : Integrable logCompactWeight :=
  logCompactWeight_contDiff.continuous.integrable_of_hasCompactSupport
    logCompactWeight_hasCompactSupport

theorem logCutoff_nonneg (u : ℝ) : 0 ≤ logCutoff u := logCutoffBump.nonneg

section
variable (h : ℝ) (N : ℕ) (P : ℝ → ℂ)

/-- Integrand of the log-coordinate amplitude transform. -/
def EE (u t : ℝ) : ℂ := ampE h t u * P t

/-- Weighted density in the Schur bound. -/
def FF (t : ℝ) : ℝ := omega h N t ^ 2 * ‖P t‖ ^ 2

end

/-- The weighted energy bound in log coordinates. -/
theorem weighted_energy_bound (N : ℕ) (hN : 2 ≤ N) : ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℝ), 0 < h → ∀ (P : ℝ → ℂ) (S : ℝ), Continuous P → (∀ t, ‖P t‖ ≤ S) →
      (∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖∫ t : ℝ, ampE h t u * P t‖ ^ 2) ≤
        C * ∫ t : ℝ, omega h N t * ‖P t‖ ^ 2 := by
  obtain ⟨Cm, hCm, hM⟩ := Mker_bound N
  obtain ⟨B, hB, hamp⟩ := ampE_le_omega N
  refine ⟨Cm * Real.pi, by positivity, ?_⟩
  intro h hh P S hP hS
  have hS0 := (norm_nonneg _).trans (hS 0)
  set w := logCompactWeight with hw_def
  set E : ℝ → ℝ → ℂ := EE h P with hE_def
  set I : ℝ → ℂ := fun u => ∫ t, E u t with hI_def
  set F : ℝ → ℝ := FF h N P with hF_def
  have homega := integrable_omega hh.ne' hN
  -- continuity facts
  have hKc := localKernelFourier_contDiff.continuous
  have hwc := logCompactWeight_contDiff.continuous
  have hEc : Continuous (fun q : ℝ × ℝ => E q.1 q.2) := by
    simp only [E, EE, ampE, amp, phase]
    fun_prop
  have hFc : Continuous F := by
    simp only [F]
    exact ((continuous_omega h N).pow 2).mul (hP.norm.pow 2)
  -- pointwise bound on E on the support of the weight
  have hEb : ∀ u t, w u ≠ 0 → ‖E u t‖ ≤ B * omega h N t * S := by
    intro u t hu
    have hu2 : u ≤ 2 := (logCompactWeight_support_subset (Function.mem_support.mpr hu)).2
    simp only [E, EE, norm_mul]
    exact mul_le_mul (hamp h t u hu2) (hS t) (norm_nonneg _)
      (mul_nonneg hB.le (omega_nonneg _ _ _))
  -- Step 1: the real energy as a complex integral
  have hkey : ∀ u, ((logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2 : ℝ) : ℂ) =
      w u * (I u * conj (I u)) := by
    intro u
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [w, logCompactWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  -- Step 2: the square as a double integral
  have hsq : ∀ u, I u * conj (I u) = ∫ p : ℝ × ℝ, E u p.1 * conj (E u p.2) := by
    intro u
    simp only [I]
    rw [← integral_conj, Measure.volume_eq_prod]
    exact (integral_prod_mul (E u) (fun t => conj (E u t))).symm
  -- Step 3: Fubini
  let f3 : ℝ → ℝ × ℝ → ℂ := fun u p => w u * (E u p.1 * conj (E u p.2))
  have hint3 : Integrable (Function.uncurry f3) (volume.prod volume) := by
    have hmaj : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        ‖w q.1‖ * ((B * S) ^ 2 * (omega h N q.2.1 * omega h N q.2.2))) (volume.prod volume) := by
      refine logCompactWeight_integrable.norm.mul_prod
        (g := fun p : ℝ × ℝ => (B * S) ^ 2 * (omega h N p.1 * omega h N p.2)) ?_
      rw [Measure.volume_eq_prod]
      exact (homega.mul_prod homega).const_mul _
    refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · simp only [Function.uncurry, f3, norm_mul, Complex.norm_conj]
      by_cases hw0 : w q.1 = 0
      · rw [hw0, norm_zero, zero_mul, zero_mul]
      · have e1 := hEb q.1 q.2.1 hw0
        have : ‖E q.1 q.2.1‖ * ‖E q.1 q.2.2‖ ≤
            (B * S) ^ 2 * (omega h N q.2.1 * omega h N q.2.2) := le_of_le_of_eq (mul_le_mul e1 (hEb q.1 q.2.2 hw0) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hB.le (omega_nonneg _ _ _)) hS0)) (by ring)
        gcongr
  -- Step 4: the inner integral is the Mellin kernel
  have hinner : ∀ p : ℝ × ℝ, ∫ u, f3 u p = P p.1 * conj (P p.2) * Mker h p.1 p.2 := by
    intro p
    rw [Mker, ← integral_const_mul]
    congr 1
    funext u
    simp only [f3, E, EE, map_mul]
    ring
  have hJ : ((∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, P p.1 * conj (P p.2) * Mker h p.1 p.2 := by
    rw [← integral_complex_ofReal]
    simp_rw [hkey, hsq]
    calc _ = ∫ u, ∫ p, f3 u p := by
          congr 1; funext u; rw [← integral_const_mul]
      _ = ∫ p, ∫ u, f3 u p := integral_integral_swap hint3
    congr 1; funext p; exact hinner p
  -- Step 5: Schur majorant
  have hFint : Integrable F := by
    refine (homega.const_mul (S ^ 2)).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [F, FF]
    have ho := omega_nonneg h N t
    have ho1 := omega_le_one h N t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ omega h N t * S ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (hS t) 2) (by positivity) ho
          nlinarith
      _ = _ := by ring
  let G1 : ℝ × ℝ → ℝ := fun p => F p.1 * kern (p.1 - p.2)
  let G2 : ℝ × ℝ → ℝ := fun p => F p.2 * kern (p.1 - p.2)
  have hG1int : Integrable G1 (volume.prod volume) := by
    rw [integrable_prod_iff]
    · constructor
      · exact Filter.Eventually.of_forall fun t =>
          (integrable_kern.comp_sub_left t).const_mul (F t)
      · have : (fun t => ∫ t', ‖G1 (t, t')‖) = fun t => F t * Real.pi := by
          funext t
          simp only [G1]
          have hF0 : 0 ≤ F t := by simp only [F, FF]; positivity
          simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hF0 (kern_nonneg _))]
          rw [integral_const_mul, integral_kern_sub]
        rw [this]
        exact hFint.mul_const _
    · exact (hFc.comp continuous_fst |>.mul (continuous_kern.comp (by fun_prop))).aestronglyMeasurable
  have hG2eq : G2 = G1 ∘ Prod.swap := by
    funext p
    simp only [G1, G2, Function.comp, Prod.fst_swap, Prod.snd_swap, kern]
    congr 2
    ring
  have hG2int : Integrable G2 (volume.prod volume) := by
    rw [hG2eq]; exact hG1int.swap
  have hG1 : ∫ p, G1 p ∂(volume.prod volume) = Real.pi * ∫ t, F t := by
    rw [integral_prod G1 hG1int]
    simp only [G1]
    simp_rw [integral_const_mul, integral_kern_sub]
    rw [integral_mul_const]; ring
  have hG2 : ∫ p, G2 p ∂(volume.prod volume) = Real.pi * ∫ t, F t := by
    rw [hG2eq, ← hG1]
    exact integral_prod_swap G1
  have hpt : ∀ p : ℝ × ℝ, ‖P p.1 * conj (P p.2) * Mker h p.1 p.2‖ ≤
      Cm / 2 * (G1 p + G2 p) := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hMp := hM h p.1 p.2
    have hk := kern_nonneg (p.1 - p.2)
    have ha := mul_nonneg (norm_nonneg (P p.1)) (omega_nonneg h N p.1)
    have hb := mul_nonneg (norm_nonneg (P p.2)) (omega_nonneg h N p.2)
    have hamgm : (‖P p.1‖ * omega h N p.1) * (‖P p.2‖ * omega h N p.2) ≤
        ((‖P p.1‖ * omega h N p.1) ^ 2 + (‖P p.2‖ * omega h N p.2) ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P p.1‖ * omega h N p.1 - ‖P p.2‖ * omega h N p.2)]
    calc _ ≤ Cm * kern (p.1 - p.2) *
          ((‖P p.1‖ * omega h N p.1) * (‖P p.2‖ * omega h N p.2)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left hMp (by positivity)) (by ring)
      _ ≤ _ :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = _ := by simp only [G1, G2, F, FF]; ring
  have hnorm : ‖∫ p : ℝ × ℝ, P p.1 * conj (P p.2) * Mker h p.1 p.2‖ ≤
      Cm * Real.pi * ∫ t, F t := by
    rw [Measure.volume_eq_prod]
    refine (norm_integral_le_of_norm_le ((hG1int.add hG2int).const_mul (Cm / 2))
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul]
    change Cm / 2 * ∫ a, (G1 a + G2 a) ∂(volume.prod volume) = _
    rw [integral_add hG1int hG2int, hG1, hG2]
    ring
  -- Step 6: conclude
  have hJle : (∫ u : ℝ, logCutoff u * Real.exp (-u) * ‖I u‖ ^ 2) ≤ Cm * Real.pi * ∫ t, F t := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hJ]
    exact hnorm
  have hFle : ∫ t, F t ≤ ∫ t, omega h N t * ‖P t‖ ^ 2 := by
    apply integral_mono hFint
    · refine (homega.const_mul (S ^ 2)).mono'
        ((continuous_omega h N).mul (hP.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      have ho := omega_nonneg h N t
      have hPt := pow_le_pow_left₀ (norm_nonneg _) (hS t) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith
    · intro t
      simp only [F, FF]
      have ho := omega_nonneg h N t
      have ho1 := omega_le_one h N t
      have : omega h N t ^ 2 ≤ omega h N t := by nlinarith
      gcongr
  exact hJle.trans (mul_le_mul_of_nonneg_left hFle (by positivity))

end Erdos821.P5Energy
