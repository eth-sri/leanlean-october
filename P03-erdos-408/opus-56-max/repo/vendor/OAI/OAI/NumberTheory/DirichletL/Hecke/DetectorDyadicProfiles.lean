module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicSupport

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set

open scoped FourierTransform ContDiff

namespace SevenEighths.HeckeDetectorDyadicProfiles

open CubicReflectionKernel

section
variable (F : (ℝ × ℝ) → ℝ → ℂ) (hF : ContDiff ℝ ∞ (Function.uncurry F))
include hF

theorem section_iteratedDeriv_smooth (j) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv j (F p.1) p.2) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hF
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using
      by
          have hFp : ContDiff ℝ ∞
              (Function.uncurry (fun p : (ℝ × ℝ) × ℝ => (fun σ => iteratedDeriv j (F σ)) p.1)) :=
            ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
          simpa  using (hFp.fderiv contDiff_snd (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiff_const (c := 1))

section
variable (K : Set ℝ) (hK : IsCompact K) (hsupp : ∀ σ, Function.support (F σ) ⊆ K) (J : Set (ℝ × ℝ)) (hJ : IsCompact J) (j : ℕ)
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
              exact hu (((subset_tsupport _).trans ((tsupport_iteratedDeriv_subset (F σ) j).trans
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
                exact (subset_tsupport _).trans ((tsupport_iteratedDeriv_subset (F σ) k).trans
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

end

end

variable (V W : ℝ→ℂ)

def ratioProfile (R x)  := V (R*x)*W x

def logFamily (p : ℝ×ℝ) (y)  :=
  Real.exp (-p.2*y) • ratioProfile V W p.1 (Real.exp (-y))

lemma ratioProfile_support (R) :
    Function.support (ratioProfile V W R)⊆Function.support W := by
  intro x hx
  exact (mul_ne_zero_iff.mp hx).2

theorem ratioProfile_mellin_bound
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (a b) (ha : 0<a) (hWs : Function.support W⊆Icc a b)
    (Rmax lo hi : ℝ) (j) :
    ∃ C : ℝ, 0<C ∧ ∀ R∈Icc 0 Rmax, ∀ σ∈Icc lo hi, ∀ t : ℝ,
      (1+|t|)^j*‖mellin (ratioProfile V W R) ((σ : ℂ)+t*Complex.I)‖≤C := by
  obtain ⟨C,hC,hb⟩ := compact_family_fourier_weighted_bound
    (logFamily V W) (by
        unfold Function.uncurry logFamily ratioProfile
        fun_prop)
    _ isCompact_Icc
    (fun p => mellinLogFamily_support (ratioProfile V W p.1) a b ha
        ((ratioProfile_support V W p.1).trans hWs) p.2)
    _ (isCompact_Icc.prod isCompact_Icc) j
  refine ⟨(1+2*Real.pi)^j*C,by positivity,?_⟩
  intro R hR σ hσ t
  rw [mellin_eq_logFamily_fourier]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show 1+|t|≤(1+2*Real.pi)*(1+|t/(2*Real.pi)|) by
          rw [show |t|= 2*Real.pi *|t/(2*Real.pi)| by
              rw [abs_div, abs_of_pos (by positivity : 0<2*Real.pi)]
              field_simp]
          nlinarith [Real.pi_pos, abs_nonneg (t/(2*Real.pi))]) j) (norm_nonneg _)
    _ = (1+2*Real.pi)^j * ((1+|t/(2*Real.pi)|)^j *
        ‖𝓕 (logFamily V W (R,σ)) (t/(2*Real.pi))‖) := by rw [mul_pow, mul_assoc]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ ⟨hR,hσ⟩ _) (by positivity)

lemma inverseProfile_eq_ratio (Dstar D) :
    HeckeDetectorDyadicBridge.inverseProfile V W Dstar D=ratioProfile V W (D/Dstar) := by
  funext x
  unfold HeckeDetectorDyadicBridge.inverseProfile ratioProfile
  congr 2
  ring

theorem exists_profile_bounds (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (a b) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (lo hi : ℝ) :
    ∃ C : ℕ→ℝ, (∀ j, 0<C j) ∧
      (∀ j : ℕ, ∀ σ∈Icc lo hi, ∀ t : ℝ,
        (1+|t|)^j*‖mellin W ((σ : ℂ)+t*Complex.I)‖≤C j) ∧
      ∀ j : ℕ, ∀ Dstar D : ℝ, 0<Dstar → 0≤D → D≤4*Dstar →
        ∀ σ∈Icc lo hi, ∀ t : ℝ,
        (1+|t|)^j*‖mellin (HeckeDetectorDyadicBridge.inverseProfile V W Dstar D)
          ((σ : ℂ)+t*Complex.I)‖≤C j := by
  choose Cp hCp hbP using compact_source_mellin_strip_decay W a b ha hWs hW lo hi
  choose Ci hCi hbI using ratioProfile_mellin_bound V W hV hW a b ha hWs 4 lo hi
  refine ⟨fun j => Cp j+Ci j,fun j => add_pos (hCp j) (hCi j),?_,?_⟩
  · intro j σ hσ t
    exact (hbP j σ hσ t).trans (le_add_of_nonneg_right (hCi j).le)
  · intro j Dstar D hDs hD hratio σ hσ t
    rw [inverseProfile_eq_ratio]
    exact (hbI j _ ⟨div_nonneg hD hDs.le,(div_le_iff₀ hDs).mpr hratio⟩ σ hσ t).trans
      (le_add_of_nonneg_left (hCp j).le)
