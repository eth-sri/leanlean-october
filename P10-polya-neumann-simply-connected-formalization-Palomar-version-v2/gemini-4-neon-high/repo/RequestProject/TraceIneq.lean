module

public import RequestProject.HerglotzGreen
public import RequestProject.HerglotzPoincare
public import RequestProject.BZField

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

lemma fderiv_conj_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (w : ℂ) :
    fderiv ℝ (fun x => conj (f x)) z w = conj (fderiv ℝ f z w) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f z)).comp z hf.hasFDerivAt
  rw [show (fun x => conj (f x)) = (Complex.conjCLE.toContinuousLinearMap ∘ f) from rfl, h.fderiv]; rfl

private lemma dbar_mul {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dbar (fun x => F x * G x) z = F z * dbar G z + G z * dbar F z := by
  unfold dbar; rw [(hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul]; ring

theorem trace_sq_le (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℂ) (Kf : NNReal), LipschitzWith Kf f → ∀ B : ℝ,
      (∀ z, ‖f z‖ ≤ B) →
      ∫ θ in (0 : ℝ)..(2 * π), ‖f (γ θ)‖ ^ 2 ≤
        C * ((∫ z in Ω, ‖f z‖ ^ 2) + ∫ z in Ω, gradSq f z) := by
  have hΩo : IsOpen Ω := hL.1.1
  have hΩu : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    refine ⟨((|R| + 1 : ℝ) : ℂ), fun h => ?_⟩
    have h1 := hR h
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    linarith [le_abs_self R]
  have hΩfin : volume Ω < ⊤ := hb.measure_lt_top
  obtain ⟨X, LX, M, r₀, τ, κ, hX, hXM, hr₀, hτ, hκ, hflow⟩ := exists_transversalField hb hL hL.1.2.nonempty hΩu
  obtain ⟨c, hc0, hc⟩ := hγ.const_speed
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hXM 0)
  have hd (θ : ℝ) : signedDist Ω (γ θ) = 0 := signedDist_eq_zero_of_frontier hΩo (by
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    have he : γ (toIcoMod Real.two_pi_pos 0 θ) = γ θ := by rw [toIcoMod, hγ.periodic.sub_zsmul_eq]
    rw [← he, ← hγ.image]; exact mem_image_of_mem γ (Ico_subset_Icc_self (by simpa using hm)))
  let g : ℝ → ℝ := fun θ => (conj (X (γ θ)) * deriv γ θ).im
  have hgm : Measurable g := Complex.measurable_im.comp ((Complex.continuous_conj.comp (hX.continuous.comp hKγ.continuous)).measurable.mul (measurable_deriv γ))
  have hgb (θ : ℝ) : |g θ| ≤ M * Kγ := (Complex.abs_im_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hXM _) (norm_deriv_le_of_lipschitz hKγ) (norm_nonneg _) hM0)
  -- 1. `g ≤ 0` a.e. via Green's formula with distance cutoff `v_ε`
  have hneg : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), g θ ≤ 0 := by
    have hint_le (ψ : ℂ → ℝ) (Kψ : NNReal) (hψ : LipschitzWith Kψ ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψ1 : ∀ z, ψ z ≤ 1) :
        ∫ θ in (0 : ℝ)..(2 * π), ψ (γ θ) * g θ ≤ 0 := by
      have hψc : LipschitzWith Kψ (fun z => (ψ z : ℂ)) := (Complex.isometry_ofReal.lipschitzWith.comp hψ).weaken (by simp)
      have hXc : LipschitzWith LX (fun z => conj (X z)) := (Complex.isometry_conj.lipschitzWith.comp hX).weaken (by simp)
      have hψb (z : ℂ) : ‖(ψ z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 z)]; exact hψ1 z
      have hXcb (z : ℂ) : ‖conj (X z)‖ ≤ M := by rw [Complex.norm_conj]; exact hXM z
      obtain ⟨KP, hKP⟩ := lipschitzWith_mul_of_bounded hψc hXc hψb hXcb
      let P : ℂ → ℂ := fun z => (ψ z : ℂ) * conj (X z)
      change LipschitzWith KP P at hKP
      have hPb (z : ℂ) : ‖P z‖ ≤ M := by rw [norm_mul]; nlinarith [hψb z, hXcb z, norm_nonneg (conj (X z)), norm_nonneg ((ψ z : ℂ))]
      have hJ : (∫ θ in (0 : ℝ)..(2 * π), P (γ θ) * deriv γ θ).im = ∫ θ in (0 : ℝ)..(2 * π), ψ (γ θ) * g θ := by
        rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_comp_mul_deriv hKγ hKP.continuous)]
        exact intervalIntegral.integral_congr fun θ _ => by simp only [Complex.imCLM_apply, P, g, mul_assoc, Complex.im_ofReal_mul]
      let dc (ε : ℝ) (z : ℂ) : ℝ := 1 - min 1 (max 0 (signedDist Ω z / ε))
      have hdc0 (ε : ℝ) (z : ℂ) : 0 ≤ dc ε z := by dsimp [dc]; linarith [min_le_left 1 (max 0 (signedDist Ω z / ε))]
      have hdc1 (ε : ℝ) (z : ℂ) : dc ε z ≤ 1 := by dsimp [dc]; linarith [le_min zero_le_one (le_max_left 0 (signedDist Ω z / ε))]
      have hdc_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ε ≤ signedDist Ω z) : dc ε z = 0 := by
        have h1 : 1 ≤ signedDist Ω z / ε := (le_div_iff₀ hε).mpr (by linarith)
        dsimp [dc]; rw [max_eq_right (by linarith), min_eq_left h1, sub_self]
      have hdclip {ε : ℝ} (hε : 0 < ε) : LipschitzWith (Real.toNNReal (2 / ε)) (dc ε) :=
        LipschitzWith.of_dist_le_mul fun z w => by
          rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
          calc |dc ε z - dc ε w| = |min 1 (max 0 (signedDist Ω w / ε)) - min 1 (max 0 (signedDist Ω z / ε))| := by dsimp [dc]; congr 1; ring
            _ ≤ |max 0 (signedDist Ω w / ε) - max 0 (signedDist Ω z / ε)| := (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
            _ ≤ |signedDist Ω w / ε - signedDist Ω z / ε| := (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
            _ = |signedDist Ω w - signedDist Ω z| / ε := by rw [← sub_div, abs_div, abs_of_pos hε]
            _ ≤ 2 * dist w z / ε := by gcongr; simpa [Real.dist_eq] using (lipschitzWith_signedDist Ω).dist_le_mul w z
            _ = 2 / ε * dist z w := by rw [dist_comm]; ring
      have hbound {ε : ℝ} (hε : 0 < ε) (hεr : ε < r₀) :
          ∫ θ in (0 : ℝ)..(2 * π), ψ (γ θ) * g θ ≤ 2 * ∫ z in Ω, dc ε z * KP := by
        have hvlip := hdclip hε
        let V : ℂ → ℂ := fun z => (dc ε z : ℂ)
        have hVlip : LipschitzWith (Real.toNNReal (2 / ε)) V := (Complex.isometry_ofReal.lipschitzWith.comp hvlip).weaken (by simp)
        have hVb (z : ℂ) : ‖V z‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdc0 ε z)]; exact hdc1 ε z
        obtain ⟨KΦ, hKΦ⟩ := lipschitzWith_mul_of_bounded hKP hVlip hPb hVb
        have hG := integral_boundary_eq_dbar_of_bounded hb hL hγ hKΦ fun z => by rw [norm_mul]; exact mul_le_mul (hPb z) (hVb z) (norm_nonneg _) hM0
        simp only [show ∀ θ, P (γ θ) * V (γ θ) * deriv γ θ = P (γ θ) * deriv γ θ from fun θ => by simp [V, dc, hd θ]] at hG
        have hint : IntegrableOn (fun z => dbar (fun x => P x * V x) z) Ω :=
          Measure.integrableOn_of_bounded (M := KΦ) hΩfin.ne (measurable_dbar _).aestronglyMeasurable (Eventually.of_forall (norm_dbar_le hKΦ))
        rw [← hJ, hG, show (2 * Complex.I * ∫ z in Ω, dbar (fun x => P x * V x) z).im = 2 * ∫ z in Ω, (dbar (fun x => P x * V x) z).re by
          rw [show (∫ z in Ω, (dbar (fun x => P x * V x) z).re) = (∫ z in Ω, dbar (fun x => P x * V x) z).re by simpa using Complex.reCLM.integral_comp_comm hint]; simp]
        gcongr 2 * ?_
        refine integral_mono_ae hint.re (Measure.integrableOn_of_bounded (M := KP) hΩfin.ne (hvlip.continuous.mul continuous_const).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdc0 _ _), NNReal.abs_eq]; nlinarith [hdc1 ε z, KP.coe_nonneg])) ?_
        filter_upwards [ae_restrict_mem hΩo.measurableSet, ae_restrict_of_ae (hKP.ae_differentiableAt (μ := volume)),
          ae_restrict_of_ae (hvlip.ae_differentiableAt (μ := volume))] with z hz hPd hvd
        have hVd : DifferentiableAt ℝ V z := Complex.ofRealCLM.differentiableAt.comp z hvd
        rw [dbar_mul hPd hVd, Complex.add_re]
        have hmono : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), -dc ε z ≤ -dc ε (z + (t : ℂ) * X z) := by
          have hdz : 0 < signedDist Ω z := signedDist_pos_of_mem hΩo hΩu hz
          rcases lt_or_ge (signedDist Ω z) r₀ with hlt | hge
          · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
            have hfl := hflow z (by rw [abs_of_pos hdz]; exact hlt) t ht.1.le ht.2.le
            have hle : signedDist Ω z / ε ≤ signedDist Ω (z + t * X z) / ε := div_le_div_of_nonneg_right (by nlinarith [ht.1]) hε.le
            dsimp [dc]; linarith [min_le_min_left 1 (max_le_max_left 0 hle)]
          · have hc' : ContinuousAt (fun t : ℝ => signedDist Ω (z + (t : ℂ) * X z)) 0 :=
              ((continuous_signedDist Ω).comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousAt
            filter_upwards [nhdsWithin_le_nhds (hc'.eventually (lt_mem_nhds (by simpa using hεr.trans_le hge)))] with t ht
            rw [hdc_zero hε ht.le, hdc_zero hε (by linarith)]
        have hD : 0 ≤ -(fderiv ℝ (dc ε) z (X z)) := by
          have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ) * X z) (X z) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (X z) |>.const_add z
          have hs := ((by simpa using hvd.neg.hasFDerivAt : HasFDerivAt _ _ (z + ((0 : ℝ) : ℂ) * X z)).comp_hasDerivAt (0 : ℝ) h1).tendsto_slope_zero_right
          have hge := ge_of_tendsto hs (by
            filter_upwards [hmono, self_mem_nhdsWithin] with t ht htpos
            simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul, Function.comp, Pi.neg_apply]
            exact mul_nonneg (inv_nonneg.mpr htpos.le) (by linarith))
          rwa [fderiv_neg, neg_apply] at hge
        have h1 : (P z * dbar V z).re = ψ z * (fderiv ℝ (dc ε) z (X z) / 2) := by
          have hfd : fderiv ℝ V z = Complex.ofRealCLM.comp (fderiv ℝ (dc ε) z) := ((Complex.ofRealCLM.hasFDerivAt (x := dc ε z)).comp z hvd.hasFDerivAt).fderiv
          have hlin : fderiv ℝ (dc ε) z (X z) = (X z).re * fderiv ℝ (dc ε) z 1 + (X z).im * fderiv ℝ (dc ε) z Complex.I := by
            conv_lhs => rw [show X z = (X z).re • (1 : ℂ) + (X z).im • Complex.I by rw [Complex.real_smul, Complex.real_smul]; simp [(Complex.re_add_im (X z))]]
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          dsimp only [P, dbar]; rw [mul_assoc, Complex.re_ofReal_mul]; congr 1
          rw [hfd, hlin]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        have h2 : (V z * dbar P z).re ≤ dc ε z * KP := by
          dsimp only [V]; rw [Complex.re_ofReal_mul]
          exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_dbar_le hKP z)) (hdc0 _ _)
        linarith [mul_nonpos_of_nonneg_of_nonpos (hψ0 z) (by linarith : fderiv ℝ (dc ε) z (X z) / 2 ≤ 0)]
      have hlim : Tendsto (fun n : ℕ => 2 * ∫ z in Ω, dc (r₀ / (n + 2)) z * KP) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = 2 * ∫ _ in Ω, (0 : ℝ) by simp]
        have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩfin⟩
        refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence (fun _ => (KP : ℝ))
          (fun n => ((hdclip (by positivity)).continuous.mul continuous_const).aestronglyMeasurable) (integrable_const _)
          (fun n => Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdc0 _ _), NNReal.abs_eq]; nlinarith [hdc1 (r₀ / (n + 2)) z, KP.coe_nonneg]) ?_)
        filter_upwards [ae_restrict_mem hΩo.measurableSet] with z hz
        have ht : Tendsto (fun n : ℕ => r₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_add_atTop_iff_nat 2).mpr (tendsto_const_div_atTop_nhds_zero_nat r₀)).congr fun n => by push_cast; ring_nf
        refine tendsto_const_nhds.congr' (by filter_upwards [ht.eventually (gt_mem_nhds (signedDist_pos_of_mem hΩo hΩu hz))] with n hn; rw [hdc_zero (by positivity) hn.le, zero_mul])
      exact ge_of_tendsto' hlim fun n => hbound (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
    -- Deduce `g ≤ 0` a.e. by inner regularity
    let S := {θ | 0 < g θ} ∩ Ioo 0 (2 * π)
    have hS : volume S = 0 := by
      by_contra hS
      obtain ⟨K, hKS, hKc, hKpos⟩ := ((measurableSet_lt measurable_const hgm).inter measurableSet_Ioo).exists_lt_isCompact (pos_iff_ne_zero.mpr hS)
      let T := γ '' K
      have hTc : IsClosed T := (hKc.image hKγ.continuous).isClosed
      have hTne : T.Nonempty := (nonempty_of_measure_ne_zero hKpos.ne').image _
      let ψ : ℕ → ℂ → ℝ := fun n z => max (1 - (n : ℝ) * infDist z T) 0
      have hψlip (n : ℕ) : LipschitzWith (n : NNReal) (ψ n) := LipschitzWith.of_dist_le_mul fun z w => by
        simp only [ψ, Real.dist_eq, NNReal.coe_natCast]
        calc |max (1 - (n : ℝ) * infDist z T) 0 - max (1 - (n : ℝ) * infDist w T) 0|
            ≤ |(1 - (n : ℝ) * infDist z T) - (1 - n * infDist w T)| := abs_max_sub_max_le_abs _ _ _
          _ = n * |infDist z T - infDist w T| := by rw [show 1 - (n : ℝ) * infDist z T - (1 - n * infDist w T) = -(n * (infDist z T - infDist w T)) by ring, abs_neg, abs_mul, Nat.abs_cast]
          _ ≤ n * dist z w := mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (lipschitz_infDist_pt T).dist_le_mul z w) (Nat.cast_nonneg _)
      have hψ1 (n : ℕ) (z : ℂ) : ψ n z ≤ 1 := max_le (by nlinarith [infDist_nonneg (x := z) (s := T), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) zero_le_one
      have hT2 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(2 * π), ψ n (γ θ) * g θ) atTop (𝓝 (∫ θ in Ioc 0 (2 * π), K.indicator g θ)) := by
        simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        refine tendsto_integral_of_dominated_convergence (fun _ => M * Kγ)
          (fun n => (((hψlip n).continuous.comp hKγ.continuous).measurable.mul hgm).aestronglyMeasurable) (integrable_const _)
          (fun n => Eventually.of_forall fun θ => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]; nlinarith [hψ1 n (γ θ), le_max_right (1 - (n : ℝ) * infDist (γ θ) T) 0, hgb θ, abs_nonneg (g θ)])
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => ?_))
        by_cases hθK : θ ∈ K
        · have h0 : infDist (γ θ) T = 0 := infDist_zero_of_mem ⟨θ, hθK, rfl⟩
          simp [ψ, h0, indicator_of_mem hθK]
        · have hnot : γ θ ∉ T := by
            rintro ⟨k, hk, hkθ⟩
            have hkI := (hKS hk).2
            rcases lt_or_eq_of_le hθ.2 with hlt | heq
            · exact hθK (hγ.injOn ⟨hkI.1.le, hkI.2⟩ ⟨hθ.1.le, hlt⟩ hkθ ▸ hk)
            · have := hγ.injOn ⟨hkI.1.le, hkI.2⟩ ⟨le_refl _, by positivity⟩ (by rw [hkθ, heq]; simpa using hγ.periodic 0); linarith [hkI.1]
          have hpos : 0 < infDist (γ θ) T := (hTc.notMem_iff_infDist_pos hTne).mp hnot
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist (γ θ) T)
          rw [indicator_of_notMem hθK]
          refine tendsto_const_nhds.congr' (by
            filter_upwards [eventually_ge_atTop N] with n hn
            have h1 : (1 : ℝ) < n * infDist (γ θ) T := by rw [div_lt_iff₀ hpos] at hN; nlinarith [(Nat.cast_le (α := ℝ)).mpr hn]
            simp [ψ, max_eq_right (by linarith : 1 - (n : ℝ) * infDist (γ θ) T ≤ 0)])
      have hle : ∫ θ in Ioc 0 (2 * π), K.indicator g θ ≤ 0 := le_of_tendsto' hT2 fun n => hint_le (ψ n) n (hψlip n) (fun _ => le_max_right _ _) (hψ1 n)
      rw [integral_indicator hKc.measurableSet, Measure.restrict_restrict hKc.measurableSet, inter_eq_left.mpr (show K ⊆ Ioc 0 (2 * π) from fun _ hk => ⟨(hKS hk).2.1, (hKS hk).2.2.le⟩)] at hle
      have hgi : IntegrableOn g K := Measure.integrableOn_of_bounded (M := M * Kγ) hKc.measure_lt_top.ne hgm.aestronglyMeasurable
        (Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hgb θ)
      have hpos : 0 < ∫ θ in K, g θ := (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' hKc.measurableSet).mpr
        (Eventually.of_forall fun _ hk => (hKS hk).1.le)) hgi).mpr (by
          have : Function.support g ∩ K = K := inter_eq_right.mpr fun _ hk => (hKS hk).1.ne'
          rw [this]; exact hKpos)
      linarith
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS, (by simp [ae_iff, measure_singleton] : ∀ᵐ θ ∂volume, θ ≠ 2 * π)] with θ h1 h2 hθ
    exact le_of_not_gt fun hpos => h1 ⟨hpos, hθ.1, lt_of_le_of_ne hθ.2 h2⟩
  -- 2. `|g θ| ≥ c κ / 2` a.e.
  have hg : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), g θ ≤ -(c * κ / 2) := by
    have habs : ∀ᵐ θ, c * κ / 2 ≤ |g θ| := by
      filter_upwards [hc, hKγ.ae_differentiableAt (μ := volume)] with θ hcθ hγd
      let v := deriv γ θ; let x := X (γ θ); let ga := |g θ|
      have hg' : |(conj v * x).im| = ga := by rw [show conj v * x = conj (conj x * v) by simp [mul_comm], Complex.conj_im, abs_neg]
      by_contra hcon; push Not at hcon
      let η := (c * κ - 2 * ga) / (4 * (‖x‖ + 1))
      have hη : 0 < η := div_pos (by linarith) (by positivity)
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO_nhds_zero.mp hγd.hasDerivAt).def hη)
      have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hcθ]; exact hc0.ne')
      let t := min τ (δ * c / (2 * (‖x‖ + 1)))
      have ht0 : 0 < t := lt_min hτ (by positivity)
      let s := t * (conj v * x).re / c ^ 2
      have hre : |(conj v * x).re| ≤ c * ‖x‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, hcθ])
      have hsabs : |s| ≤ t * ‖x‖ / c := by
        rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < c ^ 2), div_le_div_iff₀ (by positivity) hc0]
        nlinarith [mul_le_mul_of_nonneg_left hre ht0.le]
      have hsδ : |s| < δ := hsabs.trans_lt ((div_lt_iff₀ hc0).mpr (by
        have h1 : t * ‖x‖ ≤ δ * c / (2 * (‖x‖ + 1)) * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        have h2 : δ * c / (2 * (‖x‖ + 1)) * ‖x‖ < δ * c := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg x, mul_pos hδ hc0]
        linarith))
      have hrem := hδb (y := s) (by simpa [Real.dist_eq] using hsδ)
      have hfl := hflow (γ θ) (by rw [hd θ]; simpa using hr₀) t ht0.le (min_le_left _ _); rw [hd θ, zero_add] at hfl
      have hlip := (lipschitzWith_signedDist Ω).dist_le_mul (γ θ + t * x) (γ (θ + s)); rw [hd (θ + s), Real.dist_eq, sub_zero] at hlip
      have hproj : c * ‖(t : ℂ) * x - (s : ℂ) * v‖ = t * ga := by
        have key : conj v * ((t : ℂ) * x - (s : ℂ) * v) = (t * (conj v * x).im : ℝ) * Complex.I := by
          have hvv : conj v * v = ((c ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', hcθ]; push_cast; ring
          have hn : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
          calc conj v * ((t : ℂ) * x - (s : ℂ) * v) = (t : ℂ) * (conj v * x) - (s : ℂ) * (conj v * v) := by ring
            _ = _ := by rw [hvv]; nth_rewrite 1 [← Complex.re_add_im (conj v * x)]; dsimp [s]; push_cast; field_simp; ring
        calc c * ‖(t : ℂ) * x - (s : ℂ) * v‖ = ‖conj v * ((t : ℂ) * x - (s : ℂ) * v)‖ := by rw [norm_mul, Complex.norm_conj, hcθ]
          _ = t * ga := by rw [key, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht0, hg']
      have hnorm : ‖γ θ + t * x - γ (θ + s)‖ ≤ t * ga / c + η * (t * ‖x‖ / c) := by
        rw [show γ θ + t * x - γ (θ + s) = ((t : ℂ) * x - (s : ℂ) * v) - (γ (θ + s) - γ θ - s • v) by rw [Complex.real_smul]; ring]
        exact (norm_sub_le _ _).trans (add_le_add ((le_div_iff₀ hc0).mpr (by linarith)) (hrem.trans (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hsabs) hη.le)))
      have hmain : κ * t ≤ 2 * (t * ga / c + η * (t * ‖x‖ / c)) := by
        have : |signedDist Ω (γ θ + ↑t * x)| ≤ 2 * ‖γ θ + t * x - γ (θ + s)‖ := by simpa [dist_eq_norm] using hlip
        linarith [le_abs_self (signedDist Ω (γ θ + ↑t * x))]
      have hη2 : η * ‖x‖ ≤ (c * κ - 2 * ga) / 4 := by
        rw [show η * ‖x‖ = (c * κ - 2 * ga) * ‖x‖ / (4 * (‖x‖ + 1)) by dsimp [η]; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg x]
      have hmul := mul_le_mul_of_nonneg_left hmain hc0.le; field_simp at hmul; nlinarith
    filter_upwards [hneg, ae_restrict_of_ae habs] with θ h1 h2; rw [abs_of_nonpos h1] at h2; linarith
  -- 3. Apply Green's formula to `|f|² conj(X)`
  refine ⟨4 * (LX + M) / (c * κ), by positivity, fun f Kf hf B hB => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let Y : ℂ → ℂ := fun z => conj (X z)
  have hYL : LipschitzWith LX Y := (Complex.isometry_conj.lipschitzWith.comp hX).weaken (by simp)
  have hYM (z : ℂ) : ‖Y z‖ ≤ M := by rw [Complex.norm_conj]; exact hXM z
  have hcf : LipschitzWith Kf (fun z => conj (f z)) := (Complex.isometry_conj.lipschitzWith.comp hf).weaken (by simp)
  have hcfB (z : ℂ) : ‖conj (f z)‖ ≤ B := by rw [Complex.norm_conj]; exact hB z
  obtain ⟨KN, hKN⟩ := lipschitzWith_mul_of_bounded hf hcf hB hcfB
  have hNB (z : ℂ) : ‖f z * conj (f z)‖ ≤ B * B := by rw [norm_mul]; exact mul_le_mul (hB z) (hcfB z) (norm_nonneg _) hB0
  obtain ⟨KΦ, hKΦ⟩ := lipschitzWith_mul_of_bounded hKN hYL hNB hYM
  have hG := integral_boundary_eq_dbar_of_bounded hb hL hγ hKΦ fun z => by rw [norm_mul]; exact mul_le_mul (hNB z) (hYM z) (norm_nonneg _) (by positivity)
  have hIm : (∫ θ in (0 : ℝ)..(2 * π), f (γ θ) * conj (f (γ θ)) * Y (γ θ) * deriv γ θ).im =
      ∫ θ in (0 : ℝ)..(2 * π), ‖f (γ θ)‖ ^ 2 * g θ := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_comp_mul_deriv hKγ hKΦ.continuous)]
    exact intervalIntegral.integral_congr fun θ _ => by
      simp only [Complex.imCLM_apply, Y, g, Complex.mul_conj', mul_assoc]; rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hdint : IntegrableOn (fun z => dbar (fun x => f x * conj (f x) * Y x) z) Ω :=
    Measure.integrableOn_of_bounded (M := KΦ) hΩfin.ne (measurable_dbar _).aestronglyMeasurable (Eventually.of_forall (norm_dbar_le hKΦ))
  have hre : -(2 * ∫ z in Ω, ‖dbar (fun x => f x * conj (f x) * Y x) z‖) ≤ (2 * Complex.I * ∫ z in Ω, dbar (fun x => f x * conj (f x) * Y x) z).im := by
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict Ω) (fun z => dbar (fun x => f x * conj (f x) * Y x) z)
    have h2 := Complex.abs_re_le_norm (∫ z in Ω, dbar (fun x => f x * conj (f x) * Y x) z)
    rw [show (2 * Complex.I * ∫ z in Ω, dbar (fun x => f x * conj (f x) * Y x) z).im = 2 * (∫ z in Ω, dbar (fun x => f x * conj (f x) * Y x) z).re by simp]
    linarith [neg_abs_le (∫ z in Ω, dbar (fun x => f x * conj (f x) * Y x) z).re]
  have hfsq : IntegrableOn (fun z => ‖f z‖ ^ 2) Ω := Measure.integrableOn_of_bounded (M := B ^ 2) hΩfin.ne (hf.continuous.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2)
  have hgsq : IntegrableOn (gradSq f) Ω := Measure.integrableOn_of_bounded (M := 2 * Kf ^ 2) hΩfin.ne
    (((measurable_fderiv_apply_const ℝ f 1).norm.pow_const 2).add ((measurable_fderiv_apply_const ℝ f Complex.I).norm.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      have hD := norm_fderiv_le_of_lipschitz ℝ hf (x₀ := z)
      have h1 : ‖fderiv ℝ f z 1‖ ≤ Kf := by simpa using (fderiv ℝ f z).le_of_opNorm_le hD 1
      have h2 : ‖fderiv ℝ f z Complex.I‖ ≤ Kf := by simpa using (fderiv ℝ f z).le_of_opNorm_le hD Complex.I
      unfold gradSq; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (fderiv ℝ f z 1), norm_nonneg (fderiv ℝ f z Complex.I)])
  have hmaj : ∫ z in Ω, ‖dbar (fun x => f x * conj (f x) * Y x) z‖ ≤ (LX + M) * ((∫ z in Ω, ‖f z‖ ^ 2) + ∫ z in Ω, gradSq f z) := by
    have hI1 : IntegrableOn (fun z => ‖f z‖ ^ 2 * LX) Ω := hfsq.mul_const _
    have hI3 : IntegrableOn (fun z => ‖f z‖ ^ 2 / 2) Ω := hfsq.div_const 2
    have hI2 : IntegrableOn (fun z => M * (‖f z‖ ^ 2 / 2 + gradSq f z)) Ω := (hI3.add hgsq).const_mul M
    have hle : ∫ z in Ω, ‖dbar (fun x => f x * conj (f x) * Y x) z‖ ≤ ∫ z in Ω, (‖f z‖ ^ 2 * LX + M * (‖f z‖ ^ 2 / 2 + gradSq f z)) := by
      refine integral_mono_ae hdint.norm (hI1.add hI2) ?_
      filter_upwards [ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume)), ae_restrict_of_ae (hYL.ae_differentiableAt (μ := volume))] with z hfz hYz
      have hcfz : DifferentiableAt ℝ (fun x => conj (f x)) z := Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hfz
      rw [dbar_mul (hfz.fun_mul hcfz) hYz, dbar_mul hfz hcfz]
      let a := ‖fderiv ℝ f z 1‖; let b := ‖fderiv ℝ f z Complex.I‖
      have hdb (F : ℂ → ℂ) : ‖dbar F z‖ ≤ (‖fderiv ℝ F z 1‖ + ‖fderiv ℝ F z Complex.I‖) / 2 := by
        unfold dbar; rw [norm_div, Complex.norm_ofNat]; gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      have h1 := hdb f
      have h2 : ‖dbar (fun x => conj (f x)) z‖ ≤ (a + b) / 2 := (hdb _).trans (by rw [fderiv_conj_apply hfz, fderiv_conj_apply hfz, Complex.norm_conj, Complex.norm_conj])
      have h3 := norm_dbar_le hYL z
      have hfn : ‖f z * conj (f z)‖ = ‖f z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj]; ring
      have hb1 : ‖f z * conj (f z) * dbar Y z + Y z * (f z * dbar (fun x => conj (f x)) z + conj (f z) * dbar f z)‖ ≤ ‖f z‖ ^ 2 * LX + M * (‖f z‖ * (a + b)) :=
        (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, hfn]; exact mul_le_mul_of_nonneg_left h3 (by positivity))
          (by rw [norm_mul]; exact mul_le_mul (hYM z) ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (f z)])) (norm_nonneg _) hM0))
      exact hb1.trans (by gcongr; unfold gradSq; nlinarith [sq_nonneg (‖f z‖ - (a + b)), sq_nonneg (a - b)])
    refine hle.trans ?_
    rw [integral_add hI1 hI2, integral_const_mul, integral_add hI3 hgsq, integral_mul_const, integral_div]
    have h0f : 0 ≤ ∫ z in Ω, ‖f z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h0g : 0 ≤ ∫ z in Ω, gradSq f z := integral_nonneg fun _ => by unfold gradSq; positivity
    nlinarith [LX.coe_nonneg]
  have hbd : ∫ θ in (0 : ℝ)..(2 * π), ‖f (γ θ)‖ ^ 2 * g θ ≤ -(c * κ / 2) * ∫ θ in (0 : ℝ)..(2 * π), ‖f (γ θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hcont : Continuous fun θ => ‖f (γ θ)‖ ^ 2 := (hf.continuous.comp hKγ.continuous).norm.pow 2
    refine integral_mono_ae (Measure.integrableOn_of_bounded (M := B ^ 2 * (M * Kγ)) measure_Ioc_lt_top.ne (hcont.measurable.mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB _) 2) (hgb θ) (abs_nonneg _) (by positivity)))
      ((hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
      (by filter_upwards [hg] with θ hθ; linarith [mul_le_mul_of_nonneg_left hθ (sq_nonneg ‖f (γ θ)‖)])
  rw [hG] at hIm; rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc0 hκ)]; nlinarith

end PolyaNeumann

end
