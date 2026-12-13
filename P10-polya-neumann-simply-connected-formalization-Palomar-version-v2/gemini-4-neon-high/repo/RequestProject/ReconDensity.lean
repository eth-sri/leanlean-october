module

public import RequestProject.ReconBasic
public import RequestProject.BallZarnescu

/-!
# Density of smooth functions in `H¹` of a Lipschitz domain
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal ENNReal

noncomputable section

namespace PolyaNeumann

/-- The mollifier sequence with radii `1/(k+1)`. -/
def stdBump (k : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

lemma stdBump_rOut (k : ℕ) : (stdBump k).rOut = 1 / ((k : ℝ) + 1) := rfl

lemma tendsto_stdBump_rOut : Tendsto (fun k => (stdBump k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Smooth compactly supported functions on `ℂ` are dense in `H¹(Ω)` for a bounded Lipschitz
domain `Ω`. -/
theorem exists_testFunction_approx {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {u : L2 Ω} {g : Fin 2 → L2 Ω} (hg : IsWeakGradient Ω u g) :
    ∃ φ : ℕ → ℂ → ℂ, (∀ n, TestFunction univ (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun z => φ n z - u z) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (coordDir i) - g i z) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
  have hΩ : IsOpen Ω := hL.1.1; have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨A⟩ := exists_ballZarnescu hb hL
  -- Collar bound helper: `D n` dominated by `c * 1_{C_n}(P ∘ f_n) + 1_{C_n} P` tends to 0 in L²
  have hcomp_mem (n : ℕ) {P : ℂ → ℂ} (hP : MemLp P 2 (volume.restrict Ω)) : MemLp (fun x => P (A.map n x)) 2 (volume.restrict Ω) :=
    memLp_comp_bilip' hΩ A.lip_pos (A.lipschitzWith n).lipschitzOnWith (A.lipschitzWith_symm n).lipschitzOnWith
      (hP.mono_measure (Measure.restrict_mono (A.subset n) le_rfl))
  have hcollar {P : ℂ → ℂ} (hP : MemLp P 2 (volume.restrict Ω)) (c : ℝ≥0) {D : ℕ → ℂ → ℂ}
      (hDm : ∀ n, AEStronglyMeasurable (D n) (volume.restrict Ω))
      (hD : ∀ n, ∀ x ∈ Ω, ‖D n x‖ ≤ c * ‖(A.collar n).indicator (fun y => P (A.map n y)) x‖ + ‖(A.collar n).indicator P x‖) :
      Tendsto (fun n => eLpNorm (D n) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hind : Tendsto (fun n => eLpNorm ((A.collar n).indicator P) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
      simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hP.aestronglyMeasurable.indicator (A.collar_closed _).measurableSet), ENNReal.toReal_ofNat]
      have hlim : Tendsto (fun n => ∫⁻ x in Ω, ‖(A.collar n).indicator P x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict Ω)
          (F := fun n x => ‖(A.collar n).indicator P x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0) (fun x => ‖P x‖ₑ ^ (2 : ℝ))
          (fun n => (hP.aestronglyMeasurable.indicator (A.collar_closed n).measurableSet).enorm.pow_const _)
          (fun n => Eventually.of_forall fun x => by by_cases hx : x ∈ A.collar n <;> simp [hx])
          (by simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hP).ne)
          (by filter_upwards [ae_restrict_mem hΩm] with x hx
              exact tendsto_const_nhds.congr' (by filter_upwards [A.collar_shrink x hx] with n hn; simp [indicator_of_notMem hn]))
      exact (by simpa [ENNReal.zero_rpow_of_pos] using (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 : Tendsto (fun t : ℝ≥0∞ => t ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0)).comp hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hind (Or.inr (ENNReal.coe_ne_top (r := c * A.lip + 1)))) (fun _ => zero_le) fun n => ?_
    set a := (A.collar n).indicator (fun y => P (A.map n y)); set b := (A.collar n).indicator P
    have hm1 : AEStronglyMeasurable a (volume.restrict Ω) := (hcomp_mem n hP).aestronglyMeasurable.indicator (A.collar_closed n).measurableSet
    have hm2 : AEStronglyMeasurable b (volume.restrict Ω) := hP.aestronglyMeasurable.indicator (A.collar_closed n).measurableSet
    have hcomp_le : eLpNorm a 2 (volume.restrict Ω) ≤ A.lip * eLpNorm b 2 (volume.restrict Ω) :=
      (eLpNorm_mono hm1 fun x => by
        dsimp only [a, b]
        by_cases hx : x ∈ A.collar n
        · have hmx : A.map n x ∈ A.collar n := by by_contra h; exact h (((A.map n).injective (A.eq_self n _ h)).symm ▸ hx)
          rw [indicator_of_mem hx, indicator_of_mem hmx]
        · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _).trans
        ((eLpNorm_comp_bilip_le hΩ A.lip_pos (A.lipschitzWith n).lipschitzOnWith (A.lipschitzWith_symm n).lipschitzOnWith b).trans
          (by gcongr; exact A.subset n))
    calc eLpNorm (D n) 2 (volume.restrict Ω) ≤ eLpNorm (fun x => (c : ℝ) * ‖a x‖ + ‖b x‖) 2 (volume.restrict Ω) :=
          eLpNorm_mono_ae (hDm n) (by filter_upwards [ae_restrict_mem hΩm] with x hx; exact (hD n x hx).trans_eq (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]))
      _ ≤ eLpNorm (fun x => (c : ℝ) * ‖a x‖) 2 (volume.restrict Ω) + eLpNorm (fun x => ‖b x‖) 2 (volume.restrict Ω) := eLpNorm_add_le one_le_two
      _ = c * eLpNorm a 2 (volume.restrict Ω) + eLpNorm b 2 (volume.restrict Ω) := by
          rw [show (fun x => (c : ℝ) * ‖a x‖) = (c : ℝ) • (fun x => ‖a x‖) from rfl, eLpNorm_const_smul, eLpNorm_norm _ hm1, eLpNorm_norm _ hm2]; simp [Real.enorm_eq_ofReal]
      _ ≤ c * (A.lip * eLpNorm b 2 (volume.restrict Ω)) + eLpNorm b 2 (volume.restrict Ω) := by gcongr
      _ = _ := by push_cast; ring
  have hcomp_u : Tendsto (fun n => eLpNorm (fun z => (u : ℂ → ℂ) (A.map n z) - u z) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    hcollar (Lp.memLp u) 1 (fun n => (hcomp_mem n (Lp.memLp u)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable u)) fun n x _ => by
      by_cases hx : x ∈ A.collar n
      · rw [indicator_of_mem hx, indicator_of_mem hx, NNReal.coe_one, one_mul]; exact norm_sub_le _ _
      · rw [A.eq_self n x hx, sub_self, norm_zero]; positivity
  have hcomp_g (i : Fin 2) : Tendsto (fun n => eLpNorm (fun z => chainGrad (A.map n) (fun j => (g j : ℂ → ℂ)) i z - g i z) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    set P : ℂ → ℂ := fun y => ((‖(g 0 : ℂ → ℂ) y‖ + ‖(g 1 : ℂ → ℂ) y‖ : ℝ) : ℂ)
    have hPn (y : ℂ) : ‖P y‖ = ‖(g 0 : ℂ → ℂ) y‖ + ‖(g 1 : ℂ → ℂ) y‖ := by simp only [P, Complex.norm_real, Real.norm_eq_abs]; exact abs_of_nonneg (by positivity)
    refine hcollar (P := P) (((Lp.memLp (g 0)).norm.add (Lp.memLp (g 1)).norm).ofReal) A.lip (fun n =>
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (Complex.measurable_ofReal.comp ((by fin_cases j; exacts [Complex.measurable_re, Complex.measurable_im] : Measurable (coordRe j)).comp
          (measurable_fderiv_apply_const ℝ _ _))).aestronglyMeasurable.mul (hcomp_mem n (Lp.memLp (g j))).aestronglyMeasurable).sub (Lp.aestronglyMeasurable _)) fun n x _ => ?_
    by_cases hx : x ∈ A.collar n
    · rw [indicator_of_mem hx, indicator_of_mem hx, hPn, hPn]
      have hd := norm_fderiv_le_of_lipschitz ℝ (A.lipschitzWith n) (x₀ := x)
      have hc (j : Fin 2) : |coordRe j (fderiv ℝ (A.map n) x (coordDir i))| ≤ A.lip :=
        (abs_coordRe_le j _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_coordDir, mul_one]; exact hd))
      have hcg : ‖chainGrad (A.map n) (fun j => (g j : ℂ → ℂ)) i x‖ ≤ A.lip * (‖(g 0 : ℂ → ℂ) (A.map n x)‖ + ‖(g 1 : ℂ → ℂ) (A.map n x)‖) := by
        simp only [chainGrad, Fin.sum_univ_two]
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_right (hc 0) (norm_nonneg ((g 0 : ℂ → ℂ) (A.map n x))),
          mul_le_mul_of_nonneg_right (hc 1) (norm_nonneg ((g 1 : ℂ → ℂ) (A.map n x)))]
      have hgi : ‖(g i : ℂ → ℂ) x‖ ≤ ‖(g 0 : ℂ → ℂ) x‖ + ‖(g 1 : ℂ → ℂ) x‖ := by fin_cases i <;> simp
      linarith [norm_sub_le (chainGrad (A.map n) (fun j => (g j : ℂ → ℂ)) i x) (g i x)]
    · have hev : (A.map n : ℂ → ℂ) =ᶠ[𝓝 x] id := by filter_upwards [(A.collar_closed n).isOpen_compl.mem_nhds hx] with y hy; exact A.eq_self n y hy
      have hcg : chainGrad (A.map n) (fun j => (g j : ℂ → ℂ)) i x = g i x := by
        simp only [chainGrad, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, A.eq_self n x hx]
        fin_cases i <;> simp [coordRe, coordDir, Fin.sum_univ_two]
      rw [hcg, sub_self, norm_zero]; positivity
  -- Given `ε > 0`, pick `n` and mollify the pullback on `U = f⁻¹(Ω) ⊇ closure Ω`
  have hforall (ε : ℝ) (hε : 0 < ε) : ∃ φ : ℂ → ℂ, TestFunction univ φ ∧
      eLpNorm (fun z => φ z - u z) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ε ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ φ z (coordDir i) - g i z) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
    have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨n, hn1, hn20, hn21⟩ := ((hcomp_u.eventually (eventually_le_nhds hε2)).and
      (((hcomp_g 0).eventually (eventually_le_nhds hε2)).and ((hcomp_g 1).eventually (eventually_le_nhds hε2)))).exists
    set f := A.map n; set U := f ⁻¹' Ω
    have hU : IsOpen U := hΩ.preimage f.continuous
    have hΩU : closure Ω ⊆ U := fun x hx => A.closure_subset n ⟨x, hx, rfl⟩
    have hΩU' : Ω ⊆ U := subset_closure.trans hΩU
    have himg : f '' U = Ω := f.image_preimage Ω
    have hum : MemLp (fun x => (u : ℂ → ℂ) (f x)) 2 (volume.restrict U) :=
      memLp_comp_bilip' hU A.lip_pos (A.lipschitzWith n).lipschitzOnWith (by rw [himg]; exact (A.lipschitzWith_symm n).lipschitzOnWith) (by rw [himg]; exact Lp.memLp u)
    set w : L2 U := hum.toLp _
    obtain ⟨G, hG, hGe⟩ := exists_isWeakGradient_comp_bilip himg hU A.lip_pos (A.lipschitzWith n).lipschitzOnWith (A.lipschitzWith_symm n).lipschitzOnWith hg hum.coeFn_toLp
    -- Approximate `(w, G)` on `Ω` by cutoff mollifications
    obtain ⟨δ, hδ, hδsub⟩ := hb.isCompact_closure.exists_cthickening_subset_open hU hΩU
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    set R' : ℝ := |R| + 1; set χ : ContDiffBump (0 : ℂ) := ⟨R', R' + 1, by positivity, by linarith⟩
    have hΩball : closure Ω ⊆ ball (0 : ℂ) R' := (closure_minimal hR isClosed_closedBall).trans fun z hz => by rw [mem_closedBall] at hz; rw [mem_ball]; linarith [le_abs_self R]
    set V := extZero U w; have hV : MemLp V 2 volume := memLp_extZero hU.measurableSet w
    set ψ : ℕ → ℂ → ℂ := fun k => mollify ((stdBump k).normed volume) V
    set φ : ℕ → ℂ → ℂ := fun k z => ((χ z : ℝ) : ℂ) * ψ k z
    have hloc (k : ℕ) {z : ℂ} (hz : z ∈ Ω) : φ k =ᶠ[𝓝 z] ψ k := by
      filter_upwards [isOpen_ball.mem_nhds (hΩball (subset_closure hz))] with y hy
      simp only [φ, χ.one_of_mem_closedBall (ball_subset_closedBall hy), Complex.ofReal_one, one_mul]
    have hsq {a b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) (hab : ∀ᶠ k in atTop, a k ≤ b k) : Tendsto a atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb (Eventually.of_forall fun _ => zero_le) hab
    have hφ1 : Tendsto (fun k => eLpNorm (fun z => φ k z - V z) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
      hsq (tendsto_mollify_L2 tendsto_stdBump_rOut hV) (Eventually.of_forall fun k =>
        (le_of_eq (eLpNorm_congr_ae (by filter_upwards [ae_restrict_mem hΩm] with z hz; simp only [Pi.sub_apply, (hloc k hz).eq_of_nhds, ψ]))).trans (eLpNorm_mono_measure _ Measure.restrict_le_self))
    have hφ2 (i : Fin 2) : Tendsto (fun k => eLpNorm (fun z => fderiv ℝ (φ k) z (coordDir i) - extZero U (G i) z) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
      hsq (tendsto_mollify_L2 tendsto_stdBump_rOut (memLp_extZero hU.measurableSet (G i))) (by
        filter_upwards [tendsto_stdBump_rOut.eventually (gt_mem_nhds hδ)] with k hk
        refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
        filter_upwards [ae_restrict_mem hΩm] with z hz
        simp only [Pi.sub_apply]
        rw [(hloc k hz).fderiv_eq, fderiv_mollify_extZero hU hG (stdBump k) z ((closedBall_subset_closedBall hk.le).trans ((closedBall_subset_cthickening (subset_closure hz) δ).trans hδsub)) i])
    obtain ⟨k, hk1, hk20, hk21⟩ := ((hφ1.eventually (eventually_le_nhds hε2)).and
      (((hφ2 0).eventually (eventually_le_nhds hε2)).and ((hφ2 1).eventually (eventually_le_nhds hε2)))).exists
    have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    refine ⟨φ k, ⟨(Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (HasCompactSupport.contDiff_convolution_left _ (stdBump k).hasCompactSupport_normed (stdBump k).contDiff_normed (hV.locallyIntegrable one_le_two)),
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right, subset_univ _⟩, ?_, fun i => ?_⟩
    · rw [eLpNorm_congr_ae (show (fun z => φ k z - (u : ℂ → ℂ) z) =ᵐ[volume.restrict Ω] (fun z => φ k z - V z) + fun z => (u : ℂ → ℂ) (f z) - u z by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩU' hum.coeFn_toLp, ae_restrict_mem hΩm] with z hz hzΩ
        simp only [Pi.add_apply, V, extZero, indicator_of_mem (hΩU' hzΩ), w, hz]; ring)]
      exact (eLpNorm_add_le one_le_two).trans ((add_le_add hk1 hn1).trans hsum.le)
    · rw [eLpNorm_congr_ae (show (fun z => fderiv ℝ (φ k) z (coordDir i) - (g i : ℂ → ℂ) z) =ᵐ[volume.restrict Ω]
          (fun z => fderiv ℝ (φ k) z (coordDir i) - extZero U (G i) z) + fun z => chainGrad f (fun j => (g j : ℂ → ℂ)) i z - g i z by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩU' (hGe i), ae_restrict_mem hΩm] with z hz hzΩ
        simp only [Pi.add_apply, extZero, indicator_of_mem (hΩU' hzΩ), hz]; ring)]
      exact (eLpNorm_add_le one_le_two).trans ((add_le_add (by fin_cases i; exacts [hk20, hk21]) (by fin_cases i; exacts [hn20, hn21])).trans hsum.le)
  choose φ hφt hφ1 hφ2 using fun n : ℕ => hforall (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨φ, hφt, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hφ1,
    fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => hφ2 n i⟩

end PolyaNeumann
