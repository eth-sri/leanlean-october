module

public import OAI.NumberTheory.DirichletL.Hecke.Logarithmic
public import OAI.NumberTheory.DirichletL.Hecke.EulerLog
public import OAI.NumberTheory.DirichletL.Hecke.DeletionReciprocal

@[expose] public noncomputable section

namespace OAI

open Set Metric

open scoped Classical

namespace SevenEighths.HeckeLogarithmicActual

open HeckeFamily HeckeLogarithmicInput HeckeLogarithmic

def eulerLog (η)  :=
  if η.residue = 1 then HeckeEulerLog.principalEulerLog (idealCoeff η)
  else HeckeEulerLog.eulerLog (idealCoeff η)

def innerBound  := 3+HeckeEulerLog.eulerLogBound

theorem disk_control (e ε : ℝ) (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ D B : ℝ, 0<D ∧ 0≤B ∧ ∀ (η : Character),
      FiniteFourier.IsPrimitiveOnIdeals η.residue → ∀ a t : ℝ,
      1/2≤a → a≤1 →
      (∀ z ∈ ball (2 +t*Complex.I) (2-a-2*e), regular η z ≠ 0) →
      (∀ z ∈ closedBall (2 +t*Complex.I) (2-a-6*e),
        ‖regular η z‖ + ‖(regular η z)⁻¹‖ ≤ D* complexity η t ^ε) ∧
      ∀ z ∈ closedBall (2 +t*Complex.I) (2-a-8*e),
        ‖deriv (regular η) z / regular η z‖ ≤ B*Real.log (complexity η t) := by
  obtain ⟨D,B,hD,hB,hb⟩ := show ∃ D B : ℝ, 0 < D ∧ 0 ≤ B ∧ ∀ (η : Character), FiniteFourier.IsPrimitiveOnIdeals η.residue → ∀ (a t : ℝ) (E : ℂ → ℂ), 1/2 ≤ a → a ≤ 1 → (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e), regular η z ≠ 0) → DifferentiableOn ℂ E (ball ((2 : ℂ)+t*Complex.I) (1/2)) → EqOn (Complex.exp ∘ E) (regular η) (ball ((2 : ℂ)+t*Complex.I) (1/2)) → (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (49/100), ‖E z‖ ≤ innerBound) → (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (2-a-6*e), ‖regular η z‖ + ‖(regular η z)⁻¹‖ ≤ D* complexity η t ^ε) ∧ ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (2-a-8*e), ‖deriv (regular η) z / regular η z‖ ≤ B*Real.log (complexity η t) by
      have hA := show 1 ≤ innerBound by
          unfold innerBound
          linarith [HeckeEulerLog.eulerLogBound_ge_one]
      obtain ⟨M,hM,hpoly⟩ := show ∃ M : ℝ, 1 ≤ M ∧ ∀ (η : Character), FiniteFourier.IsPrimitiveOnIdeals η.residue → ∀ a e t : ℝ, 1/2 ≤ a → 0 < e → ∀ z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-3*e), ‖regular η z‖ ≤ complexity η t ^M by
          obtain ⟨M, hM, hb⟩ := LogarithmicControl.absorb_polynomial_constant
            (K := 2*uniformConstant) (p := 1) (by norm_num)
          refine ⟨M, hM, ?_⟩
          intro η hp a e t ha he z hz
          have hQ : (η.modulus.absNorm : ℝ)^(3/5 : ℝ) ≤ (η.modulus.absNorm : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le (modulus_norm_ge_one η)
              (show 3/5 ≤1 by norm_num)
          apply (show ‖regular η z‖ ≤ 4*uniformConstant * (η.modulus.absNorm : ℝ)^(3/5 : ℝ) * (3+|t|)^2 by
              have hn : ‖z-((2 : ℂ)+t*Complex.I)‖ ≤ 2-a-2*e := by
                simpa only [Metric.mem_closedBall, dist_eq_norm] using ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz
              have hr := Complex.abs_re_le_norm (z-(2+t*Complex.I))
              have hi := Complex.abs_im_le_norm (z-(2+t*Complex.I))
              norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re,
                Complex.sub_im, Complex.add_im, Complex.mul_im] at hr hi
              apply (regular_right_growth η hp (by grind)).trans
              calc
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (show (3+|z.im|)^2 ≤ 4*(3+|t|)^2 by
                      have h := (sq_le_sq₀ (by positivity : 0 ≤ 3+|z.im|)
                        (by positivity : 0 ≤ 2*(3+|t|))).mpr (by grind)
                      nlinarith) (mul_nonneg uniformConstant_nonneg (Real.rpow_nonneg (by positivity) _))
                _ = _ := by ring).trans
          calc
            _ ≤ 4*uniformConstant *(η.modulus.absNorm : ℝ)*(3+|t|)^2 := by
              gcongr
              exact mul_nonneg (by norm_num) uniformConstant_nonneg
            _ = 2*uniformConstant *complexity η t := by unfold complexity; ring
            _ ≤ _ := by simpa  using hb _ (complexity_ge_exp η t)
      obtain ⟨D,hD,hb⟩ := show ∃ D : ℝ, 0 < D ∧ ∀ (a C : ℝ) (L E : ℂ → ℂ) (c : ℂ), 1 / 2 ≤ a → a ≤ 1 → Real.exp 1 ≤ C → DifferentiableOn ℂ L (ball c (2 - a - 2 * e)) → (∀ z ∈ ball c (2 - a - 2 * e), L z ≠ 0) → (∀ z ∈ ball c (2 - a - 3 * e), ‖L z‖ ≤ C ^ M) → DifferentiableOn ℂ E (ball c (1 / 2)) → EqOn (Complex.exp ∘ E) L (ball c (1 / 2)) → (∀ z ∈ closedBall c (49 / 100), ‖E z‖ ≤ innerBound) → (∀ z ∈ closedBall c (2 - a - 6 * e), ‖L z‖ + ‖(L z)⁻¹‖ ≤ D * C ^ ε) ∧ ∀ z ∈ closedBall c (2 - a - 8 * e), ‖deriv L z / L z‖ ≤ OAI.SevenEighths.LogarithmicControl.outerConstant e innerBound M / (2 * e) * Real.log C by
          have hθ := show 0 < OAI.SevenEighths.LogarithmicControl.uniformTheta e ∧ OAI.SevenEighths.LogarithmicControl.uniformTheta e < 1 by
              have hD : 0 < Real.log (200 / 49) := by positivity
              unfold OAI.SevenEighths.LogarithmicControl.uniformTheta
              constructor
              · linarith [(div_lt_one hD).mpr (show Real.log (1 + e) < Real.log (200 / 49) from Real.log_lt_log (by linarith) (by linarith))]
              · linarith [div_pos (show 0 < Real.log (1 + e) from Real.log_pos (by linarith)) hD]
          have hB := OAI.SevenEighths.LogarithmicControl.outerConstant_ge_one he he' hA hM
          have hK : 0 ≤ innerBound * OAI.SevenEighths.LogarithmicControl.outerConstant e innerBound M := by positivity
          obtain ⟨D, hD, hDb⟩ := OAI.SevenEighths.LogarithmicControl.exp_sublinear_le hθ.1.le hθ.2 hK hε
          refine ⟨2 * D, by positivity, ?_⟩
          intro a C L E c ha ha' hC hL h0 hpoly hE hEL hEb
          have hCp : 0 < C := (Real.exp_pos 1).trans_le hC
          have hT : 1 ≤ Real.log C := by simpa using Real.log_le_log (Real.exp_pos 1) hC
          obtain ⟨g, hg, hge, hgin, hgRe⟩ :=
            show ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c (2 - a - 2 * e)) ∧ EqOn (Complex.exp ∘ g) L (ball c (2 - a - 2 * e)) ∧ (∀ z ∈ closedBall c (49 / 100), ‖g z‖ ≤ innerBound) ∧ ∀ z ∈ ball c (2 - a - 3 * e), (g z).re ≤ M * Real.log C by
                have hR : (1 / 2 : ℝ) < 2 - a - 2 * e := by linarith
                obtain ⟨g, hg, hge, hgc⟩ := OAI.SevenEighths.LogarithmicControl.exists_holomorphic_log_normalized
                  (by linarith : 0 < 2 - a - 2 * e) hL h0
                  (hEL (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
                have hgE : EqOn g E (ball c (1 / 2)) := OAI.SevenEighths.LogarithmicControl.log_eqOn_of_eq_center (by norm_num)
                  (hg.mono (ball_subset_ball hR.le)) hE
                  (fun z hz ↦ (hge (ball_subset_ball hR.le hz)).trans (hEL hz).symm) hgc
                refine ⟨g, hg, hge, ?_, ?_⟩
                · intro z hz
                  rw [hgE (closedBall_subset_ball (by norm_num : (49 / 100 : ℝ) < 1 / 2) hz)]
                  grind
                · intro z hz
                  have hp := hpoly z hz
                  rw [← show Complex.exp (g z) = L z from hge (ball_subset_ball (by linarith) hz), Complex.norm_exp, Real.rpow_def_of_pos hCp] at hp
                  simpa [mul_comm] using Real.exp_le_exp.mp hp
          constructor
          · intro z hz
            have hz' : z ∈ ball c (2 - a - 2 * e) :=
              closedBall_subset_ball (by linarith) hz
            have hez : Complex.exp (g z) = L z := hge hz'
            have hb := by
                have hB := OAI.SevenEighths.LogarithmicControl.outerConstant_ge_one he he' hA hM
                exact (OAI.SevenEighths.LogarithmicControl.three_circles_power_bound (by norm_num : (0 : ℝ) < 49 / 100)
                      (by linarith)
                      (by linarith : 2 - a - 6 * e < 2 - a - 4 * e)
                      (by linarith : 2 - a - 4 * e < 2 - a - 2 * e)
                      hA hB hT hg hgin (fun w hw ↦ OAI.SevenEighths.LogarithmicControl.outer_log_bound ha ha' he he' hA hM hT hg hgRe
                            (hgin c (mem_closedBall_self (by norm_num))) hw) hz).trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hT (by
                      have hr : (0 : ℝ) < 49 / 100 := by norm_num
                      have h4 : 49 / 100 < 2 - a - 4 * e := by linarith
                      have h6p := hr.trans (show 49 / 100 < 2 - a - 6 * e by linarith)
                      have h4p := hr.trans h4
                      have hep : 0 < 1 + e := by linarith
                      have hD : 0 < Real.log (2 - a - 4 * e) - Real.log (49 / 100) :=
                        sub_pos.mpr (Real.log_lt_log hr h4)
                      have hDU : Real.log (2 - a - 4 * e) - Real.log (49 / 100) ≤
                          Real.log (200 / 49) := by
                        rw [← Real.log_div h4p.ne' hr.ne']
                        apply Real.log_le_log (div_pos h4p hr)
                        grind
                      have hdiff : Real.log (1 + e) ≤ Real.log (2 - a - 4 * e) -
                          Real.log (2 - a - 6 * e) := by
                        have h := Real.log_le_log (mul_pos h6p hep) (show (2 - a - 6 * e) * (1 + e) ≤ 2 - a - 4 * e by nlinarith)
                        rw [Real.log_mul h6p.ne' hep.ne'] at h
                        linarith
                      calc
                        _ = 1 - (Real.log (2 - a - 4 * e) - Real.log (2 - a - 6 * e)) /
                            (Real.log (2 - a - 4 * e) - Real.log (49 / 100)) := by
                          grind
                        _ ≤ OAI.SevenEighths.LogarithmicControl.uniformTheta e := sub_le_sub_left (show Real.log (1 + e) / Real.log (200 / 49) ≤ (Real.log (2 - a - 4 * e) - Real.log (2 - a - 6 * e)) / (Real.log (2 - a - 4 * e) - Real.log (49 / 100)) by
                            gcongr
                            exact (Real.log_pos (by linarith : 1 < 1 + e)).le.trans hdiff) 1))
                  (by positivity))
            have hp : Real.exp (innerBound * OAI.SevenEighths.LogarithmicControl.outerConstant e innerBound M * Real.log C ^ OAI.SevenEighths.LogarithmicControl.uniformTheta e) ≤
                D * C ^ ε := by
              convert hDb (Real.log C) hT using 1
              rw [Real.rpow_def_of_pos hCp, mul_comm ε]
            have hu : ‖L z‖ ≤ D * C ^ ε := by
              rw [← hez, Complex.norm_exp]
              exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hb)).trans hp
            have hl : ‖(L z)⁻¹‖ ≤ D * C ^ ε := by
              rw [← hez, ← Complex.exp_neg, Complex.norm_exp, Complex.neg_re]
              have hre : -(g z).re ≤ ‖g z‖ :=
                (neg_le_abs _).trans (Complex.abs_re_le_norm _)
              exact (Real.exp_le_exp.mpr (hre.trans hb)).trans hp
            nlinarith
          · intro z hz
            rw [OAI.SevenEighths.LogarithmicControl.logarithmic_derivative_eq isOpen_ball hg hge
              (closedBall_subset_ball (by linarith) hz)]
            have hzn : dist z c ≤ 2 - a - 8 * e := hz
            have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < 2 * e)
              (hg.diffContOnCl_ball (by
                  intro w hw
                  have hw' : dist w z ≤ 2 * e := hw
                  have hdist := dist_triangle w z c
                  change dist w c < _
                  linarith)) (C := OAI.SevenEighths.LogarithmicControl.outerConstant e innerBound M * Real.log C) ?_
            · grind
            · intro w hw
              apply OAI.SevenEighths.LogarithmicControl.outer_log_bound ha ha' he he' hA hM hT hg hgRe (hgin c (mem_closedBall_self (by norm_num)))
              have hw' : dist w z = 2 * e := hw
              have hdist := dist_triangle w z c
              change dist w c ≤ _
              linarith
      refine ⟨D, LogarithmicControl.outerConstant e innerBound M/(2*e), hD, ?_, ?_⟩
      · have hB := LogarithmicControl.outerConstant_ge_one he he' hA hM
        positivity
      grind [complexity_ge_exp, regular_disk_differentiable]
  refine ⟨D,B,hD,hB,?_⟩
  intro η hp a t ha ha' hzero
  obtain ⟨hE,hEL,hEb⟩ := show DifferentiableOn ℂ (eulerLog η) (ball ((2 : ℂ)+t*Complex.I) (1/2)) ∧ EqOn (Complex.exp ∘ eulerLog η) (regular η) (ball ((2 : ℂ)+t*Complex.I) (1/2)) ∧ ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (49/100), ‖eulerLog η z‖ ≤ innerBound by
      by_cases hη : η.residue = 1
      · have hright (s : ℂ) (hs : 1<s.re) : regular η s =
            (s-1)/(s+1) *IdealEuler.series (idealCoeff η) s := by
          have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
          have h1 : s ≠ 1 := by intro h; norm_num [h] at hs
          simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized]
          rw [HeckeOrigin.poleRemoved_eq η h0 h1, LFunction_eq_series η hs]
          ring
        simpa only [eulerLog, ite_eq_left hη, innerBound] using
          by
              have ha := (idealCoeff_norm_le_one η)
              have hsub : ball (2 + t * Complex.I) (1 / 2) ⊆ {s : ℂ | 1 < s.re} := by
                intro s hs
                have := OAI.SevenEighths.HeckeEulerLog.inner_disk_re (ball_subset_closedBall hs)
                grind
              refine ⟨(OAI.SevenEighths.HeckeEulerLog.principalLog_differentiableOn.add (OAI.SevenEighths.HeckeEulerLog.eulerLog_differentiableOn (idealCoeff η) ha)).mono hsub, ?_, ?_⟩
              · intro s hs
                grind [OAI.SevenEighths.HeckeEulerLog.exp_principalEulerLog]
              · intro s hs
                exact OAI.SevenEighths.HeckeEulerLog.principalEulerLog_norm_le (idealCoeff η) ha
                  (OAI.SevenEighths.HeckeEulerLog.inner_disk_re (closedBall_subset_closedBall (by norm_num) hs))
      · have hright (s : ℂ) (hs : 1<s.re) : regular η s = IdealEuler.series (idealCoeff η) s := by
          rw [regular_eq_nonprincipal η hη]
          exact LFunction_eq_series η hs
        obtain ⟨hd,he,hb⟩ := show DifferentiableOn ℂ (OAI.SevenEighths.HeckeEulerLog.eulerLog (idealCoeff η)) (ball (2 + (t : ℂ) * Complex.I) (1 / 2)) ∧ EqOn (Complex.exp ∘ OAI.SevenEighths.HeckeEulerLog.eulerLog (idealCoeff η)) (regular η) (ball (2 + (t : ℂ) * Complex.I) (1 / 2)) ∧ ∀ s ∈ closedBall (2 + (t : ℂ) * Complex.I) (49 / 100), ‖OAI.SevenEighths.HeckeEulerLog.eulerLog (idealCoeff η) s‖ ≤ OAI.SevenEighths.HeckeEulerLog.eulerLogBound by
            have ha := (idealCoeff_norm_le_one η)
            obtain ⟨hd, he, hb⟩ := show DifferentiableOn ℂ (OAI.SevenEighths.HeckeEulerLog.eulerLog (idealCoeff η)) (ball (2 + (t : ℂ) * Complex.I) (1 / 2)) ∧ EqOn (Complex.exp ∘ OAI.SevenEighths.HeckeEulerLog.eulerLog (idealCoeff η)) (OAI.SevenEighths.IdealEuler.series (idealCoeff η)) (ball (2 + (t : ℂ) * Complex.I) (1 / 2)) ∧ ∀ s ∈ closedBall (2 + (t : ℂ) * Complex.I) (49 / 100), ‖OAI.SevenEighths.HeckeEulerLog.eulerLog (idealCoeff η) s‖ ≤ OAI.SevenEighths.HeckeEulerLog.eulerLogBound by
                have hsub : ball (2 + (t : ℂ) * Complex.I) (1 / 2) ⊆ {s : ℂ | 1 < s.re} := by
                  intro s hs
                  have := OAI.SevenEighths.HeckeEulerLog.inner_disk_re (ball_subset_closedBall hs)
                  grind
                refine ⟨(OAI.SevenEighths.HeckeEulerLog.eulerLog_differentiableOn (idealCoeff η) ha).mono hsub, ?_, ?_⟩
                · intro s hs
                  exact OAI.SevenEighths.HeckeEulerLog.exp_eulerLog_eq_series (idealCoeff η) ha s (hsub hs)
                · intro s hs
                  exact OAI.SevenEighths.HeckeEulerLog.eulerLog_norm_le (idealCoeff η) ha (OAI.SevenEighths.HeckeEulerLog.inner_disk_re (closedBall_subset_closedBall (by norm_num) hs))
            refine ⟨hd, ?_, hb⟩
            intro s hs
            have hr := OAI.SevenEighths.HeckeEulerLog.inner_disk_re (ball_subset_closedBall hs)
            grind
        simp only [eulerLog, ite_eq_right hη]
        refine ⟨hd,he,?_⟩
        intro z hz
        unfold innerBound
        linarith [hb z hz]
  grind
