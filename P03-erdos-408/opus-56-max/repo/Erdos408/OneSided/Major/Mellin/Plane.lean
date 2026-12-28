module

public import Erdos408.OneSided.Major.Mellin.Smooth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Fourier transform on the plane

The iterated transform `ft2 F v s = ∫∫ e(-ζ v - z s) F(ζ, z) dζ dz` of a smooth function `F`
supported in the ball `‖(ζ, z)‖ ≤ R` (sup norm), built from the 1-D transform `ft`.

* `ft2_swap`: the two integrations commute.
* `norm_ft2_mul_le`: if `‖D^n F‖ ≤ M` for `n ≤ 4`, then
  `(1 + |v|)² (1 + |s|)² |ft2 F v s| ≤ 64 R² M`.
* `continuous_ft2`: `ft2 F` is jointly continuous.
* `ft2_inversion`: `F(ζ, z) = ∫ e(ζ v) ∫ e(z s) ft2 F v s ds dv`.
-/

@[expose] public section

namespace Erdos408.OneSided.Mellin

open MeasureTheory ContDiff Real

/-- The iterated transform `ft2 F v s = ∫ e(-z s) ∫ e(-ζ v) F(ζ, z) dζ dz`. -/
noncomputable def ft2 (F : ℝ × ℝ → ℂ) (v s)  :=
  ft (fun z => ft (fun ζ => F (ζ, z)) v) s

/-! ### One-dimensional inputs -/

/-- Differentiating `k` times multiplies the transform by `(2πiξ)^k`. -/
theorem ft_iteratedDeriv {f : ℝ → ℂ} {k : ℕ} (hf : ContDiff ℝ k f) {R }
    (hsupp : ∀ x, R < |x| → f x = 0) (ξ : ℝ) :
    ft (iteratedDeriv k f) ξ = (2 * π * Complex.I * ξ) ^ k * ft f ξ := by
  -- the derivatives are continuous with compact support, hence integrable
  rw [ft_eq_fourier, ft_eq_fourier, congrFun (Real.fourier_iteratedDeriv (N := k) hf (fun n hn =>
            (hf.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
              (hasCompactSupport_of_lt_abs (iteratedDeriv_eq_zero_of_lt_abs hsupp n))) le_rfl) ξ, smul_eq_mul]

/-- The scaled trivial bound: `c |ft g ξ| ≤ 2 R M` when `c |g| ≤ M` and `g` vanishes outside
`[-R, R]`. -/
theorem mul_norm_ft_le {g } {R M c } (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hsupp : ∀ x, R < |x| → g x = 0) (hM : ∀ x, c * ‖g x‖ ≤ M) (ξ) :
    c * ‖ft g ξ‖ ≤ 2 * R * M := by
  rcases hc.eq_or_lt with rfl | hc
  · have := (mul_nonneg hc (norm_nonneg (g 0))).trans (hM 0)
    nlinarith
  · have h := norm_ft_le hR hsupp (fun x => (le_div_iff₀' hc).2 (hM x)) ξ
    rw [mul_div_assoc', le_div_iff₀' hc] at h
    linarith

/-- A transform with continuous dependence on a parameter is jointly continuous. -/
theorem continuous_ft_param {f } (hf : Continuous (Function.uncurry f)) {R }
    (hsupp : ∀ t x, R < |x| → f t x = 0) :
    Continuous fun q : ℝ × ℝ => ft (f q.1) q.2 := by
  -- restrict the integral to `[-R, R]`
  rw [show (fun q : ℝ × ℝ => ft (f q.1) q.2) = fun q => ∫ x in Set.Icc (-R) R, Complex.exp (-(2 * π * Complex.I * x * q.2)) * f q.1 x by
      funext q
      rw [ft, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
      grind]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  fun_prop

variable {F : ℝ × ℝ → ℂ} {R M : ℝ}

/-! ### Slices -/

/-- A function vanishing outside the ball of radius `R` has vanishing directional
derivatives there. -/
theorem fderiv_apply_eq_zero (hsupp : ∀ p, R < ‖p‖ → F p = 0) (d) :
    ∀ p, R < ‖p‖ → fderiv ℝ F p d = 0 := by
  intro p hp
  have h : F =ᶠ[nhds p] fun _ => 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hp)
      fun q hq => hsupp q hq
  rw [h.fderiv_eq, fderiv_const_apply, zero_apply]

section
variable {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hsupp : ∀ p : ℝ × ℝ, R < ‖p‖ → F p = 0)
include hF hsupp

/-- The bounds on a horizontal slice `ζ ↦ F(ζ, z)`. -/
theorem slice_fst (z) :
    ContDiff ℝ 2 (fun ζ => F (ζ, z)) ∧ (∀ ζ, R < |ζ| → F (ζ, z) = 0) ∧
      ∀ ζ, ‖iteratedDeriv 2 (fun ζ => F (ζ, z)) ζ‖ ≤ ‖iteratedFDeriv ℝ 2 F (ζ, z)‖ := by
  refine ⟨(hF.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
    fun ζ hζ => hsupp _ (hζ.trans_le (le_max_left _ _)), fun ζ => ?_⟩
  rw [show (fun ζ => F (ζ, z)) = fun ζ => F ((0, z) + ζ • (1, 0)) by
      funext ζ
      simp, iteratedDeriv_two_comp_line hF]
  have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (1, 0)) (1, 0) 0
    ((0, z) + ζ • (1, 0))
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (1, 0) 1 ((0, z) + ζ • (1, 0))
  simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one,
    one_mul] at h1 h2
  convert h1.trans h2 using 3
  simp

/-- The bounds on a vertical slice `z ↦ F(ζ, z)`. -/
theorem slice_snd (ζ) :
    ContDiff ℝ 2 (fun z => F (ζ, z)) ∧ (∀ z, R < |z| → F (ζ, z) = 0) ∧
      ∀ z, ‖iteratedDeriv 2 (fun z => F (ζ, z)) z‖ ≤ ‖iteratedFDeriv ℝ 2 F (ζ, z)‖ := by
  refine ⟨(hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
    fun z hz => hsupp _ (hz.trans_le (le_max_right _ _)), fun z => ?_⟩
  rw [show (fun z => F (ζ, z)) = fun z => F ((ζ, 0) + z • (0, 1)) by
      funext z
      simp, iteratedDeriv_two_comp_line hF]
  have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (0, 1)) (0, 1) 0
    ((ζ, 0) + z • (0, 1))
  have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (0, 1) 1 ((ζ, 0) + z • (0, 1))
  simp only [norm_iteratedFDeriv_zero, Prod.norm_def, norm_one, norm_zero, max_eq_right zero_le_one,
    one_mul] at h1 h2
  convert h1.trans h2 using 3
  simp

end

/-- A slice of a function vanishing outside the ball of radius `R` has vanishing transform
outside `[-R, R]`. -/
theorem ft_slice_eq_zero (hsupp : ∀ p, R < ‖p‖ → F p = 0) (v z) (hz : R < |z|) :
    ft (fun ζ => F (ζ, z)) v = 0 := by
  simp [ft, show ∀ ζ, F (ζ, z) = 0 from fun ζ => hsupp _ (hz.trans_le (le_max_right _ _))]

/-! ### The plane transform -/

/-- The two integrations in `ft2` commute. -/
theorem ft2_swap (hF : Continuous F) (hsupp : ∀ p, R < ‖p‖ → F p = 0) (v s) :
    ft2 F v s = ft (fun ζ => ft (fun z => F (ζ, z)) s) v := by
  -- the integrand on the plane is continuous with compact support
  simp only [ft2, ft, ← integral_const_mul]
  rw [integral_integral_swap (by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · fun_prop
      · refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun p hp => ?_
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hp
        have hp' : R < ‖(p.2, p.1)‖ := by
          rwa [Prod.norm_def, max_comm, ← Prod.norm_def]
        grind)]
  grind

/-- The basic bounds on `ft2 F`, from two derivatives in each variable separately. -/
theorem norm_ft2_le (hF : ContDiff ℝ ∞ F) (hR : 0 ≤ R) (hsupp : ∀ p, R < ‖p‖ → F p = 0)
    (hM : ∀ n ≤ 2, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M) (v s) :
    ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M ∧ (2 * π * |v|) ^ 2 * ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M ∧
      (2 * π * |s|) ^ 2 * ‖ft2 F v s‖ ≤ 4 * R ^ 2 * M := by
  have hM₀ : ∀ p, ‖F p‖ ≤ M := fun p => by
    simpa using hM 0 (Nat.zero_le _) p
  -- the inner transforms in `ζ`
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_ft_le hR (ft_slice_eq_zero hsupp v) (fun z =>
        norm_ft_le hR (slice_fst hF hsupp z).2.1 (fun ζ => hM₀ _) v) s).trans (le_of_eq ?_)
    ring
  · refine (mul_norm_ft_le hR (by positivity) (ft_slice_eq_zero hsupp v) (fun z =>
        norm_ft_mul_le (slice_fst hF hsupp z).1 hR (slice_fst hF hsupp z).2.1
          (fun ζ => ((slice_fst hF hsupp z).2.2 ζ).trans (hM 2 le_rfl _)) v) s).trans
      (le_of_eq ?_)
    ring
  · rw [ft2_swap hF.continuous hsupp]
    refine (mul_norm_ft_le hR (by positivity) (fun ζ hζ => by
          simp [ft, show ∀ z, F (ζ, z) = 0 from fun z => hsupp _ (hζ.trans_le (le_max_left _ _))]) (fun ζ =>
          norm_ft_mul_le (slice_snd hF hsupp ζ).1 hR (slice_snd hF hsupp ζ).2.1
            (fun z => ((slice_snd hF hsupp ζ).2.2 z).trans (hM 2 le_rfl _)) s) v).trans (le_of_eq ?_)
    ring

/-- The second derivative of a horizontal slice is `∂₁∂₁F`. -/
theorem iteratedDeriv_slice_fst {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (ζ z : ℝ) :
    iteratedDeriv 2 (fun ζ => F (ζ, z)) ζ =
      fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) (ζ, z) (1, 0) := by
  rw [show (fun ζ => F (ζ, z)) = fun ζ => F ((0, z) + ζ • (1, 0)) by
      funext ζ
      simp, iteratedDeriv_two_comp_line hF]
  simp

/-- Order-two decay in both variables: `(1 + |v|)² (1 + |s|)² |ft2 F v s| ≤ 64 R² M` when
`‖D^n F‖ ≤ M` for `n ≤ 4`. -/
theorem norm_ft2_mul_le (hF : ContDiff ℝ ∞ F) (hR : 0 ≤ R)
    (hsupp : ∀ p, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (v s) : (1 + |v|) ^ 2 * (1 + |s|) ^ 2 * ‖ft2 F v s‖ ≤ 64 * R ^ 2 * M := by
  -- the mixed term comes from `Ψ = ∂₁∂₁F`
  set Ψ : ℝ × ℝ → ℂ := fun p => fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) with hΨ
  have hmix := (norm_ft2_le (show ContDiff ℝ ∞ Ψ by fun_prop) hR (fderiv_apply_eq_zero (fderiv_apply_eq_zero hsupp _) _) (show ∀ n ≤ 2, ∀ p, ‖iteratedFDeriv ℝ n Ψ p‖ ≤ M by
      intro n hn p
      have h1 := norm_iteratedFDeriv_fderiv_apply_le (contDiff_fderiv_apply hF (1, 0)) (1, 0) n p
      have h2 := norm_iteratedFDeriv_fderiv_apply_le hF (1, 0) (n + 1) p
      simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] at h1 h2
      grind) v s).2.2
  rw [show ‖ft2 Ψ v s‖ = (2 * π * |v|) ^ 2 * ‖ft2 F v s‖ by
      rw [show ft2 Ψ v s = (2 * π * Complex.I * v) ^ 2 * ft2 F v s by
          simp only [ft2, show ∀ z, ft (fun ζ => Ψ (ζ, z)) v = (2 * π * Complex.I * v) ^ 2 * ft (fun ζ => F (ζ, z)) v from fun z => by
            rw [← ft_iteratedDeriv (slice_fst hF hsupp z).1 (slice_fst hF hsupp z).2.1]
            congr 1 with ζ
            rw [iteratedDeriv_slice_fst hF]]
          rw [ft, ft, ← integral_const_mul]
          grind, norm_mul, norm_pow]
      simp] at hmix
  obtain ⟨h0, hv, hs⟩ := norm_ft2_le hF hR hsupp (fun n hn => hM n (by omega)) v s
  -- combine the four bounds
  set N := ‖ft2 F v s‖
  have hpi : 1 ≤ (2 * π) ^ 2 := by nlinarith [two_le_pi]
  have hv' : (1 + |v|) ^ 2 ≤ 2 * (1 + (2 * π * |v|) ^ 2) := by
    nlinarith [sq_nonneg (1 - |v|)]
  have hs' : (1 + |s|) ^ 2 ≤ 2 * (1 + (2 * π * |s|) ^ 2) := by
    nlinarith [sq_nonneg (1 - |s|)]
  have hN : 0 ≤ N := norm_nonneg _
  calc (1 + |v|) ^ 2 * (1 + |s|) ^ 2 * N
      ≤ 2 * (1 + (2 * π * |v|) ^ 2) * (2 * (1 + (2 * π * |s|) ^ 2)) * N := by gcongr
    _ = 4 * (N + (2 * π * |v|) ^ 2 * N + (2 * π * |s|) ^ 2 * N +
        (2 * π * |s|) ^ 2 * ((2 * π * |v|) ^ 2 * N)) := by ring
    _ ≤ 4 * (4 * R ^ 2 * M + 4 * R ^ 2 * M + 4 * R ^ 2 * M + 4 * R ^ 2 * M) := by gcongr
    _ = 64 * R ^ 2 * M := by ring

/-- `ft2 F` is jointly continuous. -/
theorem continuous_ft2 (hF : Continuous F) (hsupp : ∀ p, R < ‖p‖ → F p = 0) :
    Continuous fun q : ℝ × ℝ => ft2 F q.1 q.2 := continuous_ft_param (f := fun v z => ft (fun ζ => F (ζ, z)) v) ((continuous_ft_param (f := fun z ζ => F (ζ, z)) (hF.comp continuous_swap)
        fun z ζ hζ => hsupp _ (hζ.trans_le (le_max_left _ _))).comp continuous_swap)
    fun v z hz => ft_slice_eq_zero hsupp v z hz

/-- Inversion on the plane: `F(ζ, z) = ∫ e(ζ v) ∫ e(z s) ft2 F v s ds dv`. -/
theorem ft2_inversion (hF : ContDiff ℝ ∞ F) (hR : 0 ≤ R)
    (hsupp : ∀ p, R < ‖p‖ → F p = 0) (hM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n F p‖ ≤ M)
    (ζ z : ℝ) :
    ∫ v : ℝ, Complex.exp (2 * π * Complex.I * (ζ : ℂ) * (v : ℂ)) *
      ∫ s : ℝ, Complex.exp (2 * π * Complex.I * (z : ℂ) * (s : ℂ)) * ft2 F v s = F (ζ, z) := by
  -- invert in `ζ`
  conv_rhs => rw [← ft_inversion (slice_fst hF hsupp z).1 (slice_fst hF hsupp z).2.1 ζ]
  congr 1 with v
  congr 1
  -- then invert `H(z) = ft (F(·, z)) v` in `z`
  set H : ℝ → ℂ := fun z => ft (fun ζ => F (ζ, z)) v with hH
  have hc : Continuous H := (continuous_ft_param (f := fun z ζ => F (ζ, z))
    (hF.continuous.comp continuous_swap) fun z ζ hζ =>
      hsupp _ (hζ.trans_le (le_max_left _ _))).comp (continuous_id.prodMk continuous_const)
  have hFc : Continuous (ft H) :=
    (continuous_ft2 hF.continuous hsupp).comp (continuous_const.prodMk continuous_id)
  have hFi := (integrable_inv_one_add_sq.const_mul _).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s => by
            have h1 : 1 ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
            have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            calc _ = _ := mul_comm _ _
              _ ≤ _ :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
              _ ≤ _ := norm_ft2_mul_le hF hR hsupp hM v s))
  rw [ft_eq_fourier] at hFi
  have hinv := congrFun (hc.fourierInv_fourier_eq (hc.integrable_of_hasCompactSupport (hasCompactSupport_of_lt_abs (ft_slice_eq_zero hsupp v))) hFi) z
  rwa [fourierInv_eq_integral, ← ft_eq_fourier] at hinv
