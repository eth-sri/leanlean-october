module

public import OAI.NumberTheory.DirichletL.Foundation

public section

namespace OAI

open MeasureTheory Set

open scoped FourierTransform ContDiff

namespace SevenEighths.CompactProfileFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (F : E → ℝ → ℂ) (hF : ContDiff ℝ ∞ (Function.uncurry F))
include hF

theorem section_iteratedDeriv_smooth (j) :
    ContDiff ℝ ∞ (fun p : E × ℝ => iteratedDeriv j (F p.1) p.2) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hF
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      by
          have hFp : ContDiff ℝ ∞
              (Function.uncurry (fun p : E × ℝ => (fun σ => iteratedDeriv j (F σ)) p.1)) :=
            ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
          simpa  using (hFp.fderiv contDiff_snd (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiff_const (c := 1))

variable (K : Set ℝ) (hK : IsCompact K) (hsupp : ∀ σ, Function.support (F σ) ⊆ K) (J : Set E) (hJ : IsCompact J) (j : ℕ)
include K hK hsupp hJ

theorem compact_family_fourier_power_bound :
    ∃ C, 0 < C ∧ ∀ σ ∈ J, ∀ w,
      |w| ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ J, ∫ u : ℝ, ‖iteratedDeriv j (F σ) u‖ ≤ C by
      obtain ⟨M, hM⟩ := (hJ.prod hK).bddAbove_image ((section_iteratedDeriv_smooth F hF j).continuous.norm).continuousOn
      let C : ℝ := (|M| + 1) * (volume.real K + 1)
      refine ⟨C, by positivity, ?_⟩
      intro σ hσ
      have hi := norm_setIntegral_le_of_norm_le_const («μ» := volume) (f := fun u => ‖iteratedDeriv j (F σ) u‖)
        hK.measure_lt_top (C := |M| + 1) (fun u hu => by simpa using (show ∀ u ∈ K, ‖iteratedDeriv j (F σ) u‖ ≤ |M| + 1 by
            intro u hu
            exact (hM (Set.mem_image_of_mem _ (show (σ, u) ∈ J ×ˢ K from ⟨hσ, hu⟩))).trans (by grind)) u hu)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro u hu
          simp [show iteratedDeriv j (F σ) u = 0 by
              by_contra hn
              exact hu (((subset_tsupport _).trans ((OAI.CubicReflectionKernel.tsupport_iteratedDeriv_subset _ j).trans
                    (closure_minimal (hsupp σ) hK.isClosed))) hn)]), Real.norm_of_nonneg (integral_nonneg (fun u => norm_nonneg _))] at hi
      grind
  refine ⟨C / (2 * Real.pi) ^ j, by positivity, ?_⟩
  intro σ hσ w
  have hs : ContDiff ℝ ∞ (F σ) := by fun_prop
  have hid : (2 * Real.pi) ^ j * (|w| ^ j * ‖𝓕 (F σ) w‖) =
      ‖𝓕 (iteratedDeriv j (F σ)) w‖ := by
    rw [Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) hs
          (fun k _ => ((show ContDiff ℝ ∞ (F σ) by fun_prop).continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport (by
                apply HasCompactSupport.of_support_subset_isCompact hK
                exact (subset_tsupport _).trans ((OAI.CubicReflectionKernel.tsupport_iteratedDeriv_subset _ k).trans
                  (closure_minimal (hsupp σ) hK.isClosed))))
          (by simp : (j : ℕ∞) ≤ ⊤)]
    norm_num
    ring
  have hn : ‖𝓕 (iteratedDeriv j (F σ)) w‖ ≤ C := by
    apply (VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv j (F σ)) w).trans
    grind
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem compact_family_fourier_weighted_bound :
    ∃ C, 0 < C ∧ ∀ σ ∈ J, ∀ w,
      (1 + |w|) ^ j * ‖𝓕 (F σ) w‖ ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ 0
  obtain ⟨Cj, hCj, hj⟩ := compact_family_fourier_power_bound F hF K hK hsupp J hJ j
  refine ⟨2 ^ j * (C₀ + Cj), by positivity, ?_⟩
  intro σ hσ w
  by_cases hw : |w| ≤ 1
  · calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (show ‖𝓕 (F σ) w‖ ≤ C₀ by grind) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hw' : 1 ≤ |w| := by linarith
    calc
      _ ≤ (2 * |w|) ^ j * ‖𝓕 (F σ) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) j) (norm_nonneg _)
      _ = 2 ^ j * (|w| ^ j * ‖𝓕 (F σ) w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hj σ hσ w) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
