module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Detector.GramLatticeDecay
public import OAI.NumberTheory.DirichletL.Detector.GramAnnularLattice
public import OAI.NumberTheory.DirichletL.Detector.GramJointConstruction

@[expose] public noncomputable section

namespace OAI

open Set FourierBridge

open scoped Classical SchwartzMap ContDiff

namespace ProbeGramJointProfile

open ProbeGramLatticeDecay EisensteinSchwartzPoisson

section
variable (B n : ℕ) (g : 𝓢(ℝ, ℂ))

def rayControl  :=
  (Finset.Iic (2*B+n,n)).sup (schwartzSeminormFamily ℝ ℝ ℂ) g

lemma rayControl_nonneg :
    0 ≤ rayControl B n g := apply_nonneg _ _

end

lemma mul_derivative_bound {f g : Joint → ℂ} (n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x)
    {C D } (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2^n*C*D := by
  calc
    _ ≤ _ :=
      norm_iteratedFDeriv_mul_le hf hg x (by simp)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hfb i (Finset.mem_range_succ_iff.mp hi)) (by positivity))
        (hgb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast

lemma compact_derivatives {F } [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Joint} (hK : IsCompact K) {f : Joint → F}
    (hf : ContDiff ℝ ∞ f) (n) :
    ∃ D, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
  have hb (i : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
    obtain ⟨D, hD⟩ := hK.bddAbove_image
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
    exact ⟨D, fun x hx => hD (Set.mem_image_of_mem _ hx)⟩
  choose D hD using hb
  refine ⟨1 + ∑ i ∈ Finset.range (n+1), |D i|, by
    have hn : 0 ≤ ∑ i ∈ Finset.range (n+1), |D i| := by positivity
    linarith, ?_⟩
  intro i hi x hx
  have hs : |D i| ≤ ∑ j ∈ Finset.range (n+1), |D j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (D j)) (Finset.mem_range.mpr (by omega))
  grind

lemma scaled_argument_derivative {h : Joint → ℝ} (hh : ContDiff ℝ ∞ h)
    {D R } (hD : 1 ≤ D) (hR : 0 ≤ R) (i) (hi : 1 ≤ i)
    (x) (hb : ‖iteratedFDeriv ℝ i h x‖ ≤ D) :
    ‖iteratedFDeriv ℝ i (fun y => R*h y) x‖ ≤ (D^2*(1+R))^i := by
  rw [show iteratedFDeriv ℝ i (fun y => R*h y) x = R • iteratedFDeriv ℝ i h x by
      simpa only [smul_eq_mul] using
     iteratedFDeriv_const_smul_apply' (a := R) (i := i) (x := x)
       ((hh.of_le (by exact_mod_cast le_top)).contDiffAt), norm_smul, Real.norm_of_nonneg hR]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hR
    _ ≤ _ := mul_le_mul (by
        calc R ≤ 1+R := by linarith
             _ = (1+R)^1 := by simp
             _ ≤ (1+R)^i := pow_le_pow_right₀ (by linarith) hi) (by
        calc D = _ := by simp
             _ ≤ _ := pow_le_pow_right₀ hD hi) (by linarith) (by positivity)
    _ ≤ _ := by
      rw [mul_pow, pow_two, mul_pow]
      have hhD : 1 ≤ D^i := one_le_pow₀ hD
      nlinarith [mul_nonneg (show 0 ≤ (1+R)^i by positivity)
        (show 0 ≤ (D^i)^2-D^i by nlinarith)]

lemma normalized_phase_derivative (v x) (i) :
    ‖iteratedFDeriv ℝ i (logPhase (v/(2*Real.pi))) x‖ = |v|^i := by
  rw [JointLogSeparation.logPhase_iteratedFDeriv_norm, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi), Real.norm_eq_abs]
  congr 1
  field_simp

lemma kernel_derivative_bound {h : Joint → ℝ} (hh : ContDiff ℝ ∞ h)
    {D m R } (hD : 1 ≤ D) (hm : 0 < m) (hm1 : m ≤ 1) (hR : 0 ≤ R)
    (B n j) (hj : j ≤ n) (x)
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i h x‖ ≤ D) (hl : m ≤ h x)
    (g) :
    ‖iteratedFDeriv ℝ j (fun y => g (R*h y)) x‖ ≤
      n.factorial *2^(2*B+n)*(D^2)^n/m^(2*B+n) *rayControl B n g /
        (1+R)^(2*B) := by
  have hu : 0 ≤ R*h x := by nlinarith
  have hbound : m^(2*B+n)*(1+R)^(2*B)*
      ‖iteratedFDeriv ℝ j (fun y => g (R*h y)) x‖ ≤
      n.factorial*(2^(2*B+n)*rayControl B n g)*(D^2)^n := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
                apply norm_iteratedFDeriv_comp_le (g.smooth ⊤) (contDiff_const.mul hh) (by simp) x
                · intro i hi
                  apply (le_div_iff₀ (by positivity)).mpr
                  have hd := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
                    (m := (2*B+n,n)) (k := 2*B+n) (n := i) le_rfl (hi.trans hj) g (R*h x)
                  change (1+‖R*h x‖)^(2*B+n) * ‖iteratedFDeriv ℝ i g (R*h x)‖ ≤
                    2^(2*B+n)*rayControl B n g at hd
                  rw [Real.norm_of_nonneg hu] at hd
                  linarith
                grind [scaled_argument_derivative]) (by positivity)
      _ ≤ _ := FourierBridge.derivative_scale_absorption R (R*h x) m D
            (2^(2*B+n)*rayControl B n g) (2*B) n j hR hm (by linarith)
            (mul_nonneg (by positivity) (rayControl_nonneg _ _ _)) hu (by nlinarith) hj
      _ ≤ _ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
            (mul_nonneg (by positivity) (rayControl_nonneg _ _ _)))
          (pow_le_pow_right₀ (one_le_pow₀ hD) hj) (by positivity)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (rayControl_nonneg _ _ _)))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

section
variable (n : ℕ) (A : 𝓢(Joint, ℂ))

def amplitudeControl  :=
  (Finset.Iic (0,n)).sup (schwartzSeminormFamily ℝ Joint ℂ) A

lemma amplitudeControl_nonneg :
    0 ≤ amplitudeControl n A := apply_nonneg _ _

end

def heightOrder (H : Finset (ℕ × ℕ))  := H.sup Prod.snd

theorem compact_fourier_profile_finite
    {K } (hK : IsCompact K) {φ h }
    (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    (hhpos : ∀ x ∈ K, 0 < h x) (B) (H) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (A : 𝓢(Joint, ℂ)), tsupport A ⊆ K →
      ∀ (U : 𝓢(ℝ, ℂ)) (v T : ℝ), 0 ≤ T →
      ∀ (F : 𝓢(Joint, ℂ)),
      (∀ x, F x = A x * logPhase (v/(2*Real.pi)) (φ x) *
        paperFourierRayCLM U (Real.sqrt T*h x)) →
      sourceControl H F ≤ C*amplitudeControl (heightOrder H) A*
        S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^ heightOrder H /(1+T)^B := by
  obtain ⟨D, hD, hbound⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (A : 𝓢(Joint, ℂ)), tsupport (A : Joint → ℂ) ⊆ K → ∀ (g : 𝓢(ℝ, ℂ)) (v R : ℝ), 0 ≤ R → ∀ (F : 𝓢(Joint, ℂ)), (∀ x, F x = A x * logPhase (v/(2*Real.pi)) (φ x) * g (R*h x)) → sourceControl H F ≤ C*amplitudeControl (heightOrder H) A*rayControl B (heightOrder H) g* (1+|v|)^ heightOrder H /(1+R)^(2*B) by
      have hc (p : ℕ × ℕ) := show ∃ C : ℝ, 0 < C ∧ ∀ (A : 𝓢(Joint, ℂ)), tsupport (A : Joint → ℂ) ⊆ K → ∀ (g : 𝓢(ℝ, ℂ)) (v R : ℝ), 0 ≤ R → ∀ (F : 𝓢(Joint, ℂ)), (∀ x, F x = A x * logPhase (v/(2*Real.pi)) (φ x) * g (R*h x)) → SchwartzMap.seminorm ℝ p.1 p.2 F ≤ C*amplitudeControl p.2 A*rayControl B p.2 g*(1+|v|)^p.2/(1+R)^(2*B) by
          obtain ⟨Dφ, hDφ, hbφ⟩ := compact_derivatives hK hφ p.2
          obtain ⟨Dh, hDh, hbh⟩ := compact_derivatives hK hh p.2
          obtain ⟨m, hm, hm1, hml⟩ := show ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x ∈ K, m ≤ h x by
              by_cases hne : K.Nonempty
              · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hh.continuous.continuousOn
                exact ⟨min 1 (h x), lt_min zero_lt_one (hhpos x hx), min_le_left _ _,
                  fun y hy => (min_le_right _ _).trans (hm hy)⟩
              · exact ⟨1, zero_lt_one, le_rfl, fun x hx => False.elim (hne ⟨x,hx⟩)⟩
          obtain ⟨L0, hL0⟩ := hK.bddAbove_image continuous_norm.continuousOn
          let D := max Dφ Dh
          let L := max 1 L0
          have hD : 1 ≤ D := by grind
          let Cg : ℝ := p.2.factorial*2^(2*B+p.2)*(D^2)^p.2/m^(2*B+p.2)
          let Cp : ℝ := p.2.factorial*D^p.2
          have hCp : 0 < Cp := by positivity
          refine ⟨L^p.1*2^p.2*2^p.2*Cp*Cg, by positivity, ?_⟩
          intro A hA g v R hR F hF
          have hp : ContDiff ℝ ∞ (fun y => logPhase (v/(2*Real.pi)) (φ y)) :=
            (JointLogSeparation.logPhase_temperate _).1.comp hφ
          have hFfun := funext hF
          have hAn := amplitudeControl_nonneg p.2 A
          have hgn := rayControl_nonneg B p.2 g
          apply SchwartzMap.seminorm_le_bound ℝ p.1 p.2 F (by positivity)
          intro x
          by_cases hx : x ∈ K
          · have hpbd (j : ℕ) (hj : j ≤ p.2) :
                ‖iteratedFDeriv ℝ j (fun y => logPhase (v/(2*Real.pi)) (φ y)) x‖ ≤
                  Cp*(1+|v|)^p.2 :=
              by
                  calc
                    _ ≤ _ := (norm_iteratedFDeriv_comp_le (JointLogSeparation.logPhase_temperate (v/(2*Real.pi))).1
                          hφ (n := j) (by simp) x (C := (1+|v|)^p.2) (D := D)) (by
                        intro i hi
                        rw [normalized_phase_derivative]
                        exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) i).trans
                          (pow_le_pow_right₀ (by simp) (hi.trans hj))) (by
                        intro i hi hij
                        exact ((fun i hi => (hbφ i hi x hx).trans (le_max_left _ _)) i (hij.trans hj)).trans (by
                          calc D = _ := by simp
                               _ ≤ _ := pow_le_pow_right₀ hD hi))
                    _ ≤ p.2.factorial*(1+|v|)^p.2*D^p.2 := by
                      exact mul_le_mul
                        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) (by positivity))
                        (pow_le_pow_right₀ hD hj) (by positivity) (by positivity)
                    _ = _ := by ring
            have hgbd (j : ℕ) (hj : j ≤ p.2) :
                ‖iteratedFDeriv ℝ j (fun y => g _) x‖ ≤
                  Cg*rayControl B p.2 g/(1+R)^(2*B) :=
              kernel_derivative_bound hh hD hm hm1 hR B p.2 j hj x
                (fun i hi => (hbh i hi x hx).trans (le_max_right _ _)) (hml x hx) g
            have hap (j : ℕ) (hj : j ≤ p.2) :
                ‖iteratedFDeriv ℝ j (fun y => A y * logPhase (v/(2*Real.pi)) (φ y)) x‖ ≤
                  2^p.2*amplitudeControl p.2 A*(Cp*(1+|v|)^p.2) := by
              calc
                _ ≤ _ :=
                  mul_derivative_bound j (A.smooth ⊤) hp x hAn (by positivity)
                    (fun i hi => (show ‖iteratedFDeriv ℝ i A x‖ ≤ SchwartzMap.seminorm ℝ 0 i A by simpa using SchwartzMap.le_seminorm ℝ 0 i A x).trans (Seminorm.le_def.mp (show schwartzSeminormFamily ℝ Joint ℂ (0, i) ≤ (Finset.Iic (0,p.2)).sup (schwartzSeminormFamily ℝ Joint ℂ) from Finset.le_sup (Finset.mem_Iic.mpr ⟨le_rfl, hi.trans hj⟩)) A))
                    (fun i hi => hpbd i (hi.trans hj))
                _ ≤ _ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hAn) (by positivity)
            rw [hFfun]
            calc
              _ ≤ _ :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (show ‖x‖ ≤ L from (hL0 (mem_image_of_mem _ hx)).trans (le_max_right _ _)) _) (mul_derivative_bound p.2 ((A.smooth ⊤).mul hp) (by fun_prop) x

                       (by positivity) (by positivity) hap hgbd) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          · rw [show iteratedFDeriv ℝ p.2 F x = 0 by
                apply Function.notMem_support.mp
                intro hx'
                exact hx ((show tsupport F ⊆ K by
                    rw [hFfun]
                    exact (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hA) ((support_iteratedFDeriv_subset p.2) hx')), norm_zero, mul_zero]
            positivity
      choose C hC hbound using hc
      let D : ℝ := 1+∑ p ∈ H, C p
      have hD : 0 < D := by
        have hs : 0 ≤ ∑ p ∈ H, C p := Finset.sum_nonneg (fun p _ => (hC p).le)
        positivity
      refine ⟨D, hD, ?_⟩
      intro A hA g v R hR F hF
      have hAn := amplitudeControl_nonneg (heightOrder H) A
      have hgn := rayControl_nonneg B (heightOrder H) g
      apply Seminorm.finset_sup_apply_le (by positivity)
      intro p hp
      have hn : p.2 ≤ heightOrder H := Finset.le_sup hp
      exact (hbound p A hA g v R hR F hF).trans (by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul
        · exact mul_le_mul
            (mul_le_mul (by
                linarith [Finset.single_le_sum (fun p _ => (hC p).le) hp]) (Seminorm.le_def.mp (Finset.sup_mono (by
                    intro p hp
                    exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hp) ⟨le_rfl, hn⟩))) A)
              (amplitudeControl_nonneg _ _) hD.le)
            (Seminorm.le_def.mp (Finset.sup_mono (by
                intro p hp
                exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hp) ⟨by omega, hn⟩))) g) (rayControl_nonneg _ _ _) (by positivity)
        · exact pow_le_pow_right₀ (by simp) hn
        · positivity
        · positivity)
  obtain ⟨S, E, hE, hEbound⟩ := schwartzCLM_finite_seminorm_control
    paperFourierRayCLM (Finset.Iic (2*B+heightOrder H,heightOrder H))
  refine ⟨S, D*E, by positivity, ?_⟩
  intro A hA U v T hT F hF
  have hAn := amplitudeControl_nonneg (heightOrder H) A
  have hg := hEbound U
  change rayControl B (heightOrder H) (paperFourierRayCLM U) ≤
    E*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U at hg
  calc
    _ ≤ _ :=
      hbound A hA _ v _ (Real.sqrt_nonneg _) F hF
    _ ≤ _ := by
      gcongr
    _ ≤ D*amplitudeControl (heightOrder H) A*
        (E*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)*
        (1+|v|)^ heightOrder H /(1+T)^B :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          calc
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (show 1+T ≤ (1+Real.sqrt T)^2 by nlinarith [Real.sq_sqrt hT, Real.sqrt_nonneg T]) B
            _ = _ := by rw [pow_mul])
    _ = _ := by ring

open ProbeGramJointConstruction

theorem jointProfile_uniform_degree (a b) (ha : 0 < a) (hab : a < b)
    (B) (H) :
    ∃ (J : ℕ) (S : Finset (ℕ × ℕ)),
      ∀ (W : ℝ → ℂ) (hs : Function.support W ⊆ Icc a b) (hW : ContDiff ℝ ∞ W),
      ∃ C : ℝ, 0 < C ∧ ∀ (U : 𝓢(ℝ, ℂ)) (v T : ℝ) (hT : 0 ≤ T),
        sourceControl H (jointProfile W U a b ha hab hs hW v T hT) ≤
          C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J/(1+T)^B := by
  obtain ⟨S, C, hC, hb⟩ := show ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ (W : ℝ → ℂ) (hs : Function.support W ⊆ Icc a b) (hW : ContDiff ℝ ∞ W) (U : 𝓢(ℝ, ℂ)) (v T : ℝ) (hT : 0 ≤ T), sourceControl H (jointProfile W U a b ha hab hs hW v T hT) ≤ C*amplitudeControl (heightOrder H) (amplitudeSchwartz W a b ha hab hs hW)* S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U* (1+|v|)^ heightOrder H /(1+T)^B by
      obtain ⟨S, C, hC, hb⟩ := compact_fourier_profile_finite
        (sourceCompact_isCompact b) (phase_smooth a b ha) (rootScale_smooth a b ha)
        (fun z _ => Real.exp_pos _) B H
      refine ⟨S, C, hC, ?_⟩
      intro W hs hW U v T hT
      exact hb _
        (closure_minimal ((support_amplitude W a b ha hs).trans
            (annulus_subset_sourceCompact a b ha hab)) Metric.isClosed_closedBall) U v T hT
        _
        (fun z => rawProfile_eq_patchedProfile W U a b ha hs v T hT z)
  refine ⟨heightOrder H, S, ?_⟩
  intro W hs hW
  let A := amplitudeControl (heightOrder H) (amplitudeSchwartz W a b ha hab hs hW)
  have hA : 0 ≤ A := amplitudeControl_nonneg _ _
  refine ⟨C*(1+A), by positivity, ?_⟩
  intro U v T hT
  have hU : 0 ≤ S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U := apply_nonneg _ _
  exact (hb W hs hW U v T hT).trans (by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith)
