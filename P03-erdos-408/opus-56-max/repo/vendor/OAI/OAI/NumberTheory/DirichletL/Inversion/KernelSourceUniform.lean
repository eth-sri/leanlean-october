module

public import OAI.NumberTheory.DirichletL.Foundation

@[expose] public section

namespace OAI.SevenEighths.InverseKernelSourceUniform

open MeasureTheory LocalLogFourier

open scoped ContDiff SchwartzMap FourierTransform

noncomputable section

def smallScalar (R : ℝ)  := min 1 (R ^ (1/4 : ℝ))

lemma smallScalar_pos {R } (hR : 0 < R) : 0 < smallScalar R :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos hR _)

def canonicalDensity (U : ℝ → ℂ) (V : 𝓢(ℝ, ℂ)) (R t)  :=
  (smallScalar R : ℂ)⁻¹ *
    (𝓕 (fun s => U s * CubicReflectionKernel.paperKernel V (R * Real.exp s))) t

private theorem localized_source_seminorm
    (V F) (R L CW CF) (n k)
    (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (hR : 0 < R)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hVderiv : ∀ i ≤ n, ∀ s, ‖iteratedFDeriv ℝ i V s‖ ≤ CW)
    (hwindow : ∀ s, (∃ i ≤ n, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) → |s| ≤ L)
    (hEuler : ∀ i ≤ n, ∀ s, |s| ≤ L → ‖eulerDeriv F i (R * Real.exp s)‖ ≤ CF) :
    (SchwartzMap.seminorm ℝ k n) (positiveLogProfile V F R hVc hVs hF hR) ≤
      L ^ k * derivativeConstant n CW CF := by
  let g := positiveLogProfile V F R hVc hVs hF hR
  let G : ℝ → ℂ := fun z => F (R * Real.exp z)
  have hG : ContDiff ℝ ∞ G := by
    apply hF.comp_contDiff (by fun_prop)
    intro z
    exact mul_pos hR (Real.exp_pos _)
  have hgeq : g = fun z => V z * G z := by
    funext z
    exact positiveLogProfile_apply V F R z hVc hVs hF hR
  have hD : 0 ≤ derivativeConstant n CW CF := derivativeConstant_nonneg _ _ _ hCW hCF
  apply SchwartzMap.seminorm_le_bound' ℝ k n g (mul_nonneg (pow_nonneg hL _) hD)
  intro s
  have hprod := norm_iteratedFDeriv_mul_le hVs hG s (n := n) (by simp)
  by_cases hs : ∃ i ≤ n, ‖iteratedFDeriv ℝ i V s‖ ≠ 0
  · have hwindow' := hwindow s hs
    have hraw : ‖iteratedDeriv n g s‖ ≤ derivativeConstant n CW CF := by
      rw [hgeq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      apply hprod.trans
      unfold derivativeConstant
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := by grind
      have hGi : ‖iteratedFDeriv ℝ (n - i) G s‖ ≤ CF := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show (G : ℝ → ℂ) = fun z => F (R * Real.exp z) from rfl,
          iteratedDeriv_log_eq_euler]
        grind
      gcongr
      grind
    gcongr
  · rw [show ‖iteratedDeriv n g s‖ = 0 by
        rw [hgeq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact le_antisymm (hprod.trans_eq (by
            apply Finset.sum_eq_zero
            grind)) (norm_nonneg _), mul_zero]
    positivity

theorem source_uniform_separation {ι } [Fintype ι]
    (a b) (ha : 0 < a)
    (windows : ι → ℝ → ℂ) (slope M : ι → ℝ)
    (hM : ∀ i, 0 ≤ M i) (hwindows : ∀ i y, windows i y ≠ 0 → |y| ≤ M i)
    (J) :
    ∃ (U : ℝ → ℂ) (S : Finset (ℕ × ℕ)) (C : ℝ),
      0 ≤ C ∧ HasCompactSupport U ∧ ContDiff ℝ ∞ U ∧
      ∀ V : 𝓢(ℝ, ℂ), Function.support V ⊆ Set.Icc a b →
      ∀ R : ℝ, 0 < R →
      (∀ y : ι → ℝ,
        (∏ i, windows i (y i)) * CubicReflectionKernel.paperKernel V
          (R * Real.exp (∑ i, slope i * y i)) =
        smallScalar R * ∫ t : ℝ,
          (∏ i, windows i (y i) * FourierBridge.logPhase t (slope i * y i)) *
            canonicalDensity U V R t) ∧
      Integrable (fun t : ℝ => (1 + ‖t‖)^J * ‖canonicalDensity U V R t‖) ∧
      ∫ t : ℝ, (1 + ‖t‖)^J * ‖canonicalDensity U V R t‖ ≤
        C * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V ∧
      ∀ t : ℝ, (1 + ‖t‖)^J * ‖canonicalDensity U V R t‖ ≤
        C * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V := by
  let T := ∑ i, |slope i| * M i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hM i))
  let K := J + (volume : Measure ℝ).integrablePower
  let L := T+1
  have hL : 0 ≤ L := by positivity
  obtain ⟨U, CW, hUc, hUs, hUone, hCW, hUderiv, hwindow⟩ :=
    FourierBridge.exists_complex_smooth_cutoff_with_derivative_bounds T K hT
  obtain ⟨S, CF, hCF, hkernel⟩ := show ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ V : 𝓢(ℝ, ℂ), Function.support (V : ℝ → ℂ) ⊆ Set.Icc a b → ∀ R : ℝ, 0 < R → ∀ j ≤ K, ∀ s : ℝ, |s| ≤ L → ‖eulerDeriv (CubicReflectionKernel.paperKernel V) j (R * Real.exp s)‖ ≤ C * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V * smallScalar R by
      choose orders c hc hb using fun j : Fin (K+1) =>
        CubicReflectionKernel.paperKernel_euler_source_power_decay a b ha 0 j.val
      let S := Finset.univ.biUnion orders
      let D := ∑ j : Fin (K+1), c j + 1
      let E := Real.exp L ^ (1/4 : ℝ)
      have hD : 0 < D := by
        have hh := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hc j).le)
        positivity
      have hcD (j : Fin (K+1)) : c j ≤ D := by
        linarith [Finset.single_le_sum (fun q _ => (hc q).le) (Finset.mem_univ j)]
      refine ⟨S, D*(1+E), by positivity, ?_⟩
      intro V hV R hR j hj s hs
      let Q := S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V
      have hQ : 0 ≤ Q := by positivity
      let q : Fin (K+1) := ⟨j, Nat.lt_succ_iff.mpr hj⟩
      have hsource : c q * (orders q).sup (schwartzSeminormFamily ℝ ℝ ℂ) V ≤ D*Q := mul_le_mul (hcD q) (Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_biUnion_of_mem orders (Finset.mem_univ q))) V)
          (by positivity) hD.le
      have hsmall := (hb q V hV (R*Real.exp s) (mul_pos hR (Real.exp_pos _))).1
      change _ ≤ D*(1+E)*Q * min 1 (R^(1/4 : ℝ))
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
      exact le_min (by
          exact (show ‖eulerDeriv (CubicReflectionKernel.paperKernel V) j (R*Real.exp s)‖ ≤ D*Q by
              apply le_trans ?_ hsource
              simpa  using (hb q V hV (R*Real.exp s) (mul_pos hR (Real.exp_pos _))).2).trans (by nlinarith [mul_nonneg (mul_nonneg hD.le (show 0 < E by positivity).le) hQ])) (by
              rw [Real.mul_rpow hR.le (Real.exp_pos _).le] at hsmall
              calc
                _ ≤ _ := hsmall
                _ ≤ _ := mul_le_mul hsource
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Real.exp_le_exp.mpr ((le_abs_self s).trans hs)) (by norm_num)) (Real.rpow_nonneg hR.le _)) (by positivity) (by positivity)
                _ ≤ _ := by nlinarith [mul_nonneg hQ (Real.rpow_nonneg hR.le (1/4 : ℝ))])
  let P0 := momentConstant K L CW CF
  let B0 := (2 : ℝ)^J * (FourierBridge.coefficientMomentBound 0 P0 +
    FourierBridge.coefficientMomentBound J P0)
  let B1 := FourierBridge.fourierPointBound J P0
  have hP0 : 0 ≤ P0 := momentConstant_nonneg K L CW CF hL hCW hCF.le
  have hB0 : 0 ≤ B0 := mul_nonneg (by positivity) (add_nonneg
    (FourierBridge.coefficientMomentBound_nonneg 0 P0 hP0)
    (FourierBridge.coefficientMomentBound_nonneg J P0 hP0))
  have hB1 : 0 ≤ B1 := FourierBridge.fourierPointBound_nonneg J P0 hP0
  refine ⟨U, S, B0+B1, add_nonneg hB0 hB1, hUc, hUs, ?_⟩
  intro V hV R hR
  let Q := S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V
  have hQ : 0 ≤ Q := by positivity
  let m := smallScalar R
  have hm : 0 < m := smallScalar_pos hR
  have hF := CubicReflectionKernel.paperKernel_compact_source_smooth V a b ha hV (V.smooth ⊤)
  let g := positiveLogProfile U (CubicReflectionKernel.paperKernel V) R hUc hUs hF hR
  let B : 𝓢(ℝ, ℂ) := (m : ℂ)⁻¹ • 𝓕 g
  have hcan (t : ℝ) : B t = canonicalDensity U V R t := by
    rfl
  have hnorm (t : ℝ) : ‖B t‖ = m⁻¹ * ‖(𝓕 g) t‖ := by
    simp only [B, smul_apply, smul_eq_mul, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  have hP : 0 ≤ P0*Q := mul_nonneg hP0 hQ
  have hsource (n : ℕ) (hn : n ≤ K) : m⁻¹ *
      ((SchwartzMap.seminorm ℝ 0 n) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower n) g) ≤ P0*Q := by
    have hsemi (k : ℕ) : (SchwartzMap.seminorm ℝ k n) g ≤
        L^k * derivativeConstant n CW (CF*Q*m) := by
      apply localized_source_seminorm U (CubicReflectionKernel.paperKernel V)
        R L CW (CF*Q*m) n k hUc hUs hF hR hL hCW (by positivity)
      · intro i hi
        exact hUderiv i (hi.trans hn)
      · intro s hs
        exact (hwindow s (by obtain ⟨i, hi, hz⟩ := hs; exact ⟨i, hi.trans hn, hz⟩)).2.2
      · intro i hi s hs
        exact hkernel V hV R hR i (hi.trans hn) s hs
    exact (mul_le_mul_of_nonneg_left (show (SchwartzMap.seminorm ℝ 0 n) g + (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower n) g ≤ P0*Q *m by
        calc
          _ ≤ _ :=
            add_le_add (hsemi 0) (hsemi _)
          _ = _ := by
            rw [show derivativeConstant n CW (CF*Q*m) = derivativeConstant n CW CF * Q * m by
                simp only [derivativeConstant, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro i hi
                ring]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (momentConstant_dominates K n L CW CF hL hCW hCF.le hn) hQ) hm.le) (inv_nonneg.mpr hm.le)).trans_eq (by field_simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    rw [coupled_positive_log_separation windows (CubicReflectionKernel.paperKernel V)
          U R slope y hUc hUs hF hR (FourierBridge.coupled_cutoff_active windows U slope y M hwindows (by simpa [T] using hUone)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [← hcan]
    dsimp only [B]
    simp only [smul_apply, smul_eq_mul]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    change _ = (m : ℂ)*_
    field_simp
    rfl
  · simp_rw [← hcan, hnorm]
    exact AnalyticBridge.schwartz_fourier_one_plus_integrable g J |>.const_mul m⁻¹ |>.congr
      (Filter.Eventually.of_forall (fun t => by ring))
  · simp_rw [← hcan, hnorm]
    have hh := FourierBridge.uniform_fourier_one_plus_moment g J m⁻¹ (P0*Q)
      (inv_nonneg.mpr hm.le) hP hsource
    rw [show (2 : ℝ)^J * (FourierBridge.coefficientMomentBound 0 (P0*Q) + FourierBridge.coefficientMomentBound J (P0*Q)) = B0*Q by
        dsimp only [B0]
        unfold FourierBridge.coefficientMomentBound
        ring] at hh
    have he : ∫ t : ℝ, (1+‖t‖)^J * (m⁻¹ * ‖(𝓕 g) t‖) =
        m⁻¹ * ∫ t : ℝ, (1+‖t‖)^J * ‖(𝓕 g) t‖ := by
      simp_rw [← mul_assoc, mul_comm ((1+‖_‖)^J) m⁻¹, mul_assoc]
      rw [integral_const_mul]
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB1) hQ)
  · intro t
    rw [← hcan, hnorm]
    have hh := FourierBridge.uniform_fourier_pointwise g J m⁻¹ (P0*Q)
      (inv_nonneg.mpr hm.le) hP (fun i hi => hsource i (hi.trans (by omega))) t
    rw [show FourierBridge.fourierPointBound J (P0*Q) = B1*Q by
        dsimp only [B1]
        unfold FourierBridge.fourierPointBound FourierBridge.fourierSeminormBound
        ring] at hh
    have he : (1+‖t‖)^J*(m⁻¹*‖(𝓕 g) t‖) = m⁻¹*(1+‖t‖)^J*‖(𝓕 g) t‖ := by ring
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB0) hQ)

def twistedDensity (U W : ℝ → ℂ) (θ R t)  :=
  (smallScalar R : ℂ)⁻¹ *
    (𝓕 (fun s => U s * CubicReflectionKernel.paperKernel
      (CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ)) (R * Real.exp s))) t

theorem fourier_joint_stronglyMeasurable {α } [MeasurableSpace α]
    (f : α → ℝ → ℂ) (hf : StronglyMeasurable (Function.uncurry f)) :
    StronglyMeasurable (fun p : α × ℝ => (𝓕 (f p.1)) p.2) := by
  simp_rw [Real.fourier_eq']
  apply StronglyMeasurable.integral_prod_right
  fun_prop

theorem twistedDensity_joint_stronglyMeasurable
    (U W) (hU : Measurable U)
    (a b) (ha : 0 < a) (hsupp : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (R) (hR : 0 < R) :
    StronglyMeasurable (fun p : ℝ × ℝ => twistedDensity U W p.1 R p.2) := by
  obtain ⟨G, hlink, hGs, hf⟩ := show ∃ G : ℝ → 𝓢(ℝ, ℂ), (∀ θ, (G θ : ℝ → ℂ) = CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ)) ∧ (∀ θ, Function.support (G θ : ℝ → ℂ) ⊆ Set.Icc a b) ∧ StronglyMeasurable (fun p : ℝ × ℝ => G p.1 (Real.exp p.2)) by
      let V := CompletedGauss.vstarSchwartz W a b ha hsupp hW
      have hV := CompletedGauss.Vstar_support W a b hsupp
      obtain ⟨G, hG, _⟩ := CompletedHeight.normTwistedSource_schwartz V a b ha hV
      have hlink (θ : ℝ) : G θ =
          CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ) := by
        funext x
        rw [hG θ x]
        change FourierBridge.logPhase θ (Real.log x)*(Real.sqrt x *W x) =
          Real.sqrt x *(FourierBridge.logPhase θ (Real.log x)*W x)
        ring
      have hGs (θ : ℝ) : Function.support (G θ) ⊆ Set.Icc a b := by
        intro x hx
        change G θ x ≠ 0 at hx
        rw [hG θ x] at hx
        exact hV (CompletedHeight.normTwistedSource_support V θ hx)
      exact ⟨G, hlink, hGs, by
          simp_rw [hG, CompletedHeight.normTwistedSource, Real.log_exp]
          apply Continuous.stronglyMeasurable
          unfold FourierBridge.logPhase
          fun_prop⟩
  have hkernel := by
      let f : ℝ → ℝ → ℂ := fun θ s => G θ (Real.exp s)
      let g : ℝ → ℝ → ℂ := fun θ u => CubicReflectionKernel.axisMultiplier u * (𝓕 (f θ)) u
      have hfF := fourier_joint_stronglyMeasurable f hf
      have hgF := fourier_joint_stronglyMeasurable g ((CubicReflectionKernel.axisMultiplier_continuous.stronglyMeasurable.comp_measurable
            measurable_snd).mul hfF)
      convert hgF.comp_measurable (show Measurable (fun p : ℝ × Set.Ioi (0 : ℝ) => (p.1, Real.log (CubicReflectionKernel.paperScale * (p.2 : ℝ)))) by fun_prop) using 1
      funext p
      let L := CubicReflectionKernel.logSchwartz (G p.1) a b ha (hGs p.1) ((G p.1).smooth ⊤)
      exact CubicReflectionKernel.paperKernel_eq_logFourier (G p.1) L
        (fun _ => rfl) p.2 p.2.property
  have hcomposed := hkernel.comp_measurable (show Measurable (fun p : ℝ × ℝ => (p.1, ⟨R * Real.exp p.2, mul_pos hR (Real.exp_pos _)⟩)) by fun_prop)
  have hprofile : StronglyMeasurable (fun p : ℝ × ℝ => U p.2 * CubicReflectionKernel.paperKernel (CompletedGauss.Vstar (CompletedHeight.normTwistedSource W p.1)) (R * Real.exp p.2)) := (by
        have hprofileG : StronglyMeasurable (fun p : ℝ × ℝ =>
            U p.2 * CubicReflectionKernel.paperKernel (G p.1) (R * Real.exp p.2)) :=
          by fun_prop
        grind)
  unfold twistedDensity
  exact stronglyMeasurable_const.mul (fourier_joint_stronglyMeasurable
    (fun θ s => U s * CubicReflectionKernel.paperKernel
      (CompletedGauss.Vstar (CompletedHeight.normTwistedSource W θ)) (R * Real.exp s)) hprofile)
