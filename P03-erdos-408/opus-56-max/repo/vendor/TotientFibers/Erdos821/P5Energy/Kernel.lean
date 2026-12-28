module

public import Erdos821.P5Energy.Additive
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative bounds for the dilated Fourier amplitude and the resulting decay of the
`u`-Fourier transform of the compact Mellin amplitude product. -/

@[expose] public noncomputable section

open MeasureTheory

open scoped ContDiff FourierTransform Nat

namespace Erdos821.P5Energy

/-- The dilated amplitude `u ↦ K̂(c e^{-u})`. -/
def amp (c u)  := localKernelFourier (c * Real.exp (-u))

theorem amp_contDiff (c) : ContDiff ℝ ∞ (amp c) := by
  unfold amp
  exact localKernelFourier_contDiff.comp (by fun_prop)

theorem localKernelFourier_iter_bound (N) : ∃ C, 0 < C ∧ ∀ i ≤ 2, ∀ ξ,
    ‖iteratedFDeriv ℝ i localKernelFourier ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  obtain ⟨C0, hC0, h0⟩ := localKernelFourier_iterated_decay 0 N
  obtain ⟨C1, hC1, h1⟩ := localKernelFourier_iterated_decay 1 N
  obtain ⟨C2, hC2, h2⟩ := localKernelFourier_iterated_decay 2 N
  refine ⟨C0 + C1 + C2, by positivity, ?_⟩
  intro i hi ξ
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hp : 0 < (1 + |ξ|) ^ N := by positivity
  interval_cases i
  · exact (h0 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  · exact (h1 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  · exact (h2 ξ).trans (div_le_div_of_nonneg_right (by linarith) hp.le)

theorem iteratedDeriv_scaled_exp (c) (k) (u) :
    iteratedDeriv k (fun u => c * Real.exp (-u)) u = c * ((-1) ^ k * Real.exp (-u)) := by
  rw [show (fun u => c * Real.exp (-u)) = fun u => c * Real.exp (-1 * u) by simp, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  ring_nf

/-- On `u ≤ 2` the dilation `e^{-u}` is bounded below, giving decay in the scale `c`. -/
theorem amp_iter_bound_le_two (N) : ∃ B, 0 < B ∧ ∀ i ≤ 2, ∀ c u, u ≤ 2 →
    ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c|) ^ N := by
  obtain ⟨B, hB, hbound⟩ := show ∃ B : ℝ, 0 < B ∧ ∀ i ≤ 2, ∀ c u : ℝ, ‖iteratedFDeriv ℝ i (amp c) u‖ ≤ B / (1 + |c * Real.exp (-u)|) ^ N by
      obtain ⟨C, hC, hbound⟩ := localKernelFourier_iter_bound (N + 2)
      refine ⟨2 * C, by positivity, ?_⟩
      intro i hi c u
      set x : ℝ := c * Real.exp (-u) with hx
      set D : ℝ := 1 + |x| with hD
      have hD1 : 1 ≤ D := by grind
      have hDpos : 0 < D := by linarith
      have hf : ContDiff ℝ ∞ (fun u : ℝ => c * Real.exp (-u)) := by fun_prop
      have hcomp := norm_iteratedFDeriv_comp_le (g := localKernelFourier)
        (f := fun u : ℝ => c * Real.exp (-u)) (n := i) localKernelFourier_contDiff hf
        (by exact_mod_cast le_top) u (C := C / D ^ (N + 2)) (D := D)
        (fun k hk => by grind)
        (fun k hk1 hk2 => by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_scaled_exp, show ‖c * ((-1) ^ k * Real.exp (-u))‖ = |x| by
              rw [hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_mul, abs_of_pos (Real.exp_pos _)]]
          calc _ ≤ D := by linarith
            _ ≤ _ := le_self_pow₀ hD1 (by omega))
      rw [show amp c = localKernelFourier ∘ fun u => c * Real.exp (-u) from rfl]
      refine hcomp.trans ?_
      calc _ ≤ _ := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (show (i ! : ℝ) ≤ 2 by interval_cases i <;> norm_num [Nat.factorial]) (by positivity)) (pow_le_pow_right₀ hD1 hi)
              (by positivity) (by positivity)
        _ = 2 * C / D ^ N := by
            rw [pow_add D N 2]; field_simp
  refine ⟨B * Real.exp 2 ^ N, by positivity, ?_⟩
  intro i hi c u hu
  refine (hbound i hi c u).trans ?_
  have heu : Real.exp u ≤ Real.exp 2 := Real.exp_le_exp.mpr hu
  have he1 : 1 ≤ Real.exp 2 := by
    simp
  have hcx : 1 + |c| ≤ Real.exp 2 * (1 + |c * Real.exp (-u)|) := by
    rw [show |c| = |c * Real.exp (-u)| * Real.exp u by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, show Real.exp (-u) * Real.exp u = 1 by
            rw [← Real.exp_add]
            simp, mul_one]]
    have h0 : 0 ≤ |c * Real.exp (-u)| := abs_nonneg _
    nlinarith
  have hpow : (1 + |c|) ^ N ≤ Real.exp 2 ^ N * (1 + |c * Real.exp (-u)|) ^ N := by
    rw [← mul_pow]; gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Binomial bookkeeping for second-order Leibniz bounds. -/
theorem choose_sum_bound {n } (hn : n ≤ 2) (a b : ℕ → ℝ) (A B)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ i ≤ n, a i ≤ A) (hb : ∀ i ≤ n, b i ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 4 * A * B := by
  have hA : 0 ≤ A := (ha0 0).trans (ha 0 (Nat.zero_le _))
  have hB : 0 ≤ B := (hb0 0).trans (hb 0 (Nat.zero_le _))
  calc _
      ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := by grind
        apply mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (by positivity))
          (hb (n - i) (Nat.sub_le n i)) (hb0 _) (by positivity)
    _ = (2 : ℝ) ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        have := Nat.sum_range_choose n
        exact_mod_cast this
    _ ≤ 4 * A * B := by
        have : (2 : ℝ) ^ n ≤ 4 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
            _ = 4 := by norm_num
        gcongr

theorem mul_iter_bound {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u)
    {A B } (hA : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hB : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g u‖ ≤ B) :
    ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun y => f y * g y) u‖ ≤ 4 * A * B := by
  intro n hn
  refine (norm_iteratedFDeriv_mul_le hf hg u (by exact_mod_cast le_top)).trans ?_
  exact choose_sum_bound hn (fun i => ‖iteratedFDeriv ℝ i f u‖)
    _ A B (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i hi => hA i (hi.trans hn)) (fun i hi => hB i (hi.trans hn))

/-- Iterated derivatives vanish off a closed interval containing the support. -/
theorem iteratedFDeriv_eq_zero_of_notMem {g : ℝ → ℂ}
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) (i : ℕ) {u } (hu : u ∉ Set.Icc (-2) 2) :
    iteratedFDeriv ℝ i g u = 0 := by
  by_contra hne
  exact hu ((show tsupport g ⊆ Set.Icc (-2) 2 from closure_minimal hsupp isClosed_Icc) (support_iteratedFDeriv_subset i (Function.mem_support.mpr hne)))

/-- The Fourier transform of a function supported in `[-2,2]` and bounded by `A`. -/
theorem norm_fourier_le_of_support {f : ℝ → ℂ} (hsupp : ∀ u ∉ Set.Icc (-2 : ℝ) 2, f u = 0)
    {A } (hA : ∀ u, ‖f u‖ ≤ A) (η) : ‖𝓕 f η‖ ≤ 4 * A := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2) 2)
    (fun u hu => by simp [hsupp u hu])]
  refine (norm_setIntegral_le_of_norm_le_const (by simp) (C := A) (fun u _ => ?_)).trans ?_
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hA u
  · have : volume.real (Set.Icc (-2 : ℝ) 2) = 4 := by
      norm_num
    rw [this]; linarith

/-- Two integrations by parts: decay of the Fourier transform of a compactly supported `C²`
function, quantified by sup bounds of its derivatives of order at most two. -/
theorem fourier_decay_of_compact {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆ Set.Icc (-2) 2) {A : ℝ}
    (hA : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i g u‖ ≤ A) (η : ℝ) :
    (1 + (2 * Real.pi * η) ^ 2) * ‖𝓕 g η‖ ≤ 8 * A := by
  have hzero : ∀ n : ℕ, ∀ u ∉ Set.Icc (-2) 2, iteratedDeriv n g u = 0 :=
    fun n u hu => by
        rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedFDeriv_eq_zero_of_notMem hsupp n hu, norm_zero]
  have hbd : ∀ n ≤ 2, ∀ u, ‖iteratedDeriv n g u‖ ≤ A := by
    intro n hn u
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; grind
  have h0 : ‖𝓕 g η‖ ≤ 4 * A := by
    have := norm_fourier_le_of_support  (hzero 0) (hbd 0 (by norm_num)) η
    simpa using this
  have h2 : ‖𝓕 (iteratedDeriv 2 g) η‖ ≤ 4 * A :=
    norm_fourier_le_of_support (hzero 2) (hbd 2 le_rfl) η
  rw [Real.fourier_iteratedDeriv (f := g) (N := 2) (n := 2) (hg.of_le (by exact_mod_cast le_top))
        (fun n _ => (show ∀ n : ℕ, Integrable (iteratedDeriv n g) by
            intro n
            apply Continuous.integrable_of_hasCompactSupport
            · exact hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)
            · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
              intro u hu
              by_contra hnot
              exact hu (hzero n u hnot)) n) le_rfl] at h2
  have hnorm : ‖(2 * Real.pi * Complex.I * η) ^ 2 • 𝓕 g η‖ =
      (2 * Real.pi * η) ^ 2 * ‖𝓕 g η‖ := by
    rw [norm_smul, norm_pow]
    congr 1
    have : ‖2 * Real.pi * Complex.I * η‖ = |2 * Real.pi * η| := by
      simp
    grind
  linarith

variable (c : ℝ)

/-- The compact amplitude product whose `u`-Fourier transform is the Mellin kernel. -/
def gfun (c' u)  := logCompactWeight u * (amp c u * (starRingEnd ℂ) (amp c' u))

theorem conj_amp_eq :
    (fun u => (starRingEnd ℂ) (amp c u)) = Complex.conjLIE ∘ amp c := by
  funext u; simp

theorem conj_amp_contDiff : ContDiff ℝ ∞ (fun u => (starRingEnd ℂ) (amp c u)) := by
  rw [conj_amp_eq]
  exact Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp (amp_contDiff c)

variable (c' : ℝ)

theorem gfun_contDiff : ContDiff ℝ ∞ (gfun c c') :=
  logCompactWeight_contDiff.mul ((amp_contDiff c).mul (conj_amp_contDiff c'))

theorem gfun_support : Function.support (gfun c c') ⊆ Set.Icc (-2) 2 := by
  intro u hu
  apply logCompactWeight_support_subset
  intro hz
  apply hu
  simp [gfun, hz]
