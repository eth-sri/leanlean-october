module

public import RequestProject.WeakConstancy

/-!
# Mollifier estimates for `H¹` functions
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped Manifold

noncomputable section

namespace PolyaNeumann

/-- The extension by zero of an element of `L²(Ω)` to a function on `ℂ`. -/
def extZero (Ω : Set ℂ) (u : L2 Ω) : ℂ → ℂ := Ω.indicator (fun z => u z)

/-- Mollification `(ρ ⋆ U)(x) = ∫ ρ(z) U(x - z) dz`. -/
def mollify (ρ : ℂ → ℝ) (U : ℂ → ℂ) : ℂ → ℂ :=
  convolution ρ U (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The `L²(ℂ)` norm of a function, as a real number. -/
def l2norm (f : ℂ → ℂ) : ℝ := (eLpNorm f 2 volume).toReal

lemma memLp_extZero {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (u : L2 Ω) :
    MemLp (extZero Ω u) 2 volume :=
  (memLp_indicator_iff_restrict hΩ).mpr (Lp.memLp u)

private lemma eLpNorm_conj {μ : Measure ℂ} {f : ℂ → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun w => (starRingEnd ℂ) (f w)) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_congr_norm_ae hf.star hf (Eventually.of_forall fun _ => by simp)

private lemma norm_integral_mul_le_eLpNorm {μ : Measure ℂ} {A B : ℂ → ℂ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    ‖∫ w, A w * B w ∂μ‖ ≤ (eLpNorm A 2 μ).toReal * (eLpNorm B 2 μ).toReal := by
  have hA' : MemLp (fun w => (starRingEnd ℂ) (A w)) 2 μ := hA.star
  have key : ∫ w, A w * B w ∂μ = inner ℂ (hA'.toLp _) (hB.toLp _) := by
    rw [L2.inner_def]
    exact integral_congr_ae (by filter_upwards [hA'.coeFn_toLp, hB.coeFn_toLp] with w h1 h2; simp only [h1, h2, RCLike.inner_apply, Complex.conj_conj, mul_comm])
  rw [key]
  exact (norm_inner_le_norm _ _).trans (le_of_eq (by rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_conj hA.aestronglyMeasurable]))

private lemma pairing_translate_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : L2 Ω} {g : Fin 2 → L2 Ω}
    (hg : IsWeakGradient Ω u g) {φ : ℂ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (z : ℂ)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ tsupport φ, t - s • z ∈ Ω) :
    ‖∫ t, extZero Ω u t * (φ (t + z) - φ t)‖ ≤ ‖z‖ * (‖g 0‖ + ‖g 1‖) * l2norm φ := by
  have hU : LocallyIntegrable (extZero Ω u) volume := locallyIntegrable_indicator_L2 hΩ.measurableSet u
  set D : ℂ → ℝ → ℂ := fun t s => fderiv ℝ φ (t + s • z) z
  have hDc : Continuous fun p : ℂ × ℝ => D p.1 p.2 :=
    ((hφ.continuous_fderiv (by simp)).comp (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const
  have hftc (t : ℂ) : φ (t + z) - φ t = ∫ s in (0 : ℝ)..1, D t s := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => φ (t + s • z)) (D t s) s := fun s _ =>
      ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (by simpa using ((hasDerivAt_id s).smul_const z).const_add t)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hDc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
  have hinner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖∫ t, extZero Ω u t * D t s‖ ≤ ‖z‖ * (‖g 0‖ + ‖g 1‖) * l2norm φ := by
    have hψ : TestFunction Ω (fun t => φ (t + s • z)) :=
      ⟨hφ.comp (contDiff_id.add contDiff_const), hφs.comp_homeomorph (Homeomorph.addRight _),
        fun t ht => by simpa using hseg s hs _ (tsupport_comp_subset_preimage φ (continuous_id.add continuous_const) ht)⟩
    have hweak : ∫ t, extZero Ω u t * D t s = -((z.re : ℂ) * (∫ w in Ω, g 0 w * φ (w + s • z)) + (z.im : ℂ) * ∫ w in Ω, g 1 w * φ (w + s • z)) := by
      set A : Fin 2 → ℂ → ℂ := fun i t => extZero Ω u t * fderiv ℝ (fun t => φ (t + s • z)) t (coordDir i)
      have hv : (fun t => extZero Ω u t * D t s) = fun t => (z.re : ℂ) * A 0 t + (z.im : ℂ) * A 1 t := by
        ext t; simp only [D, A, fderiv_comp_add_right]
        have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
        conv_lhs => rw [hz, map_add, map_smul, map_smul]
        simp only [coordDir, Complex.real_smul]; simp; ring
      have hint (i : Fin 2) : Integrable (A i) :=
        hU.integrable_smul_right_of_hasCompactSupport ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
          ((hψ.2.1.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℂ => T (coordDir i)) rfl)
      have hI (i : Fin 2) : ∫ t, A i t = -∫ w in Ω, g i w * φ (w + s • z) := by
        rw [← hg _ hψ i, ← integral_indicator hΩ.measurableSet]
        congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [A, extZero, ht]
      rw [hv, integral_add ((hint 0).const_mul _) ((hint 1).const_mul _), integral_const_mul, integral_const_mul, hI, hI]; ring
    rw [hweak, norm_neg]
    have hmem : MemLp (fun t => φ (t + s • z)) 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
    have hgi (i : Fin 2) : ‖∫ w in Ω, g i w * φ (w + s • z)‖ ≤ ‖g i‖ * l2norm φ := by
      refine (norm_integral_mul_le_eLpNorm (Lp.memLp (g i)) (hmem.restrict Ω)).trans ?_
      rw [← Lp.norm_def]; gcongr
      exact (ENNReal.toReal_mono hmem.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans_eq
        (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hφ.continuous.aestronglyMeasurable (measurePreserving_add_right volume _)))
    have hl : 0 ≤ l2norm φ := ENNReal.toReal_nonneg
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |z.re| * ‖∫ w in Ω, g 0 w * φ (w + s • z)‖ + |z.im| * ‖∫ w in Ω, g 1 w * φ (w + s • z)‖
        ≤ ‖z‖ * (‖g 0‖ * l2norm φ) + ‖z‖ * (‖g 1‖ * l2norm φ) := add_le_add
          (mul_le_mul (Complex.abs_re_le_norm z) (hgi 0) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (Complex.abs_im_le_norm z) (hgi 1) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  set L : Set ℂ := (fun p : ℂ × ℝ => p.1 - p.2 • z) '' (tsupport φ ×ˢ Icc 0 1)
  have hL : IsCompact L := (hφs.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := (hφs.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  have hint : Integrable (fun p : ℂ × ℝ => extZero Ω u p.1 * D p.1 p.2) (volume.prod ν) := by
    have hLU : Integrable (fun t => M * ‖z‖ * ‖L.indicator (extZero Ω u) t‖) :=
      (((integrable_indicator_iff hL.measurableSet).mpr (hU.integrableOn_isCompact hL)).norm.const_mul _)
    refine (hLU.comp_fst ν).mono' ((hU.aestronglyMeasurable.comp_fst (ν := ν)).mul hDc.aestronglyMeasurable) ?_
    have hae : ∀ᵐ p ∂((volume : Measure ℂ).prod ν), p.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [ae_iff, show {p : ℂ × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} = univ ×ˢ (Ioc (0 : ℝ) 1)ᶜ by ext; simp, Measure.prod_prod]; simp [ν]
    filter_upwards [hae] with p hp
    by_cases ht : p.1 ∈ L
    · simp only [ht, indicator_of_mem, norm_mul]
      calc ‖extZero Ω u p.1‖ * ‖D p.1 p.2‖ ≤ ‖extZero Ω u p.1‖ * (M * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    · have hnot : p.1 + p.2 • z ∉ tsupport (fderiv ℝ φ) := fun h =>
        ht ⟨(p.1 + p.2 • z, p.2), ⟨tsupport_fderiv_subset ℝ h, Ioc_subset_Icc_self hp⟩, by simp⟩
      simp only [D]; rw [image_eq_zero_of_notMem_tsupport hnot]; simp [ht]
  have hswap : ∫ t, extZero Ω u t * (φ (t + z) - φ t) = ∫ s in Ioc (0 : ℝ) 1, ∫ t, extZero Ω u t * D t s := by
    simp_rw [hftc, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]; exact integral_integral_swap hint
  rw [hswap]
  simpa using norm_setIntegral_le_of_norm_le_const (by simp : volume (Ioc (0 : ℝ) 1) < ⊤) fun s hs => hinner s (Ioc_subset_Icc_self hs)

private lemma l2norm_le_of_pairing {W : Set ℂ} (hW : IsOpen W) {F : ℂ → ℂ} (hF : MemLp F 2 volume)
    (hFW : ∀ x ∉ W, F x = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ‖∫ x, F x * φ x‖ ≤ C * l2norm φ) :
    l2norm F ≤ C := by
  have hcomp (K : Set ℂ) (hK : IsCompact K) (hKW : K ⊆ W) : l2norm (K.indicator F) ≤ C := by
    obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
    obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, ℂ))
      (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := δ) (E := K)) hK.isClosed (self_subset_thickening hδ K)
    have hχ' : ContDiff ℝ (⊤ : ℕ∞) χ := contMDiff_iff_contDiff.mp hχ
    have hχb (x : ℂ) : ‖(χ x : ℂ)‖ ≤ 1 := by
      have := hχr (mem_range_self x); rw [Complex.norm_real, Real.norm_of_nonneg this.1]; exact this.2
    have hχm : AEStronglyMeasurable (fun x => (χ x : ℂ)) volume := (Complex.continuous_ofReal.comp hχ'.continuous).aestronglyMeasurable
    set FK := K.indicator F; have hFK : MemLp FK 2 volume := hF.indicator hK.measurableSet
    set H : ℂ → ℂ := fun x => (starRingEnd ℂ) (FK x); have hH : MemLp H 2 volume := hFK.star
    set a := l2norm FK
    have hHa : l2norm H = a := congrArg ENNReal.toReal (eLpNorm_conj hFK.aestronglyMeasurable)
    have hkey : ∫ x, F x * ((χ x : ℂ) * H x) = (a ^ 2 : ℝ) := by
      have h1 (x : ℂ) : F x * ((χ x : ℂ) * H x) = (starRingEnd ℂ) (FK x) * FK x := by
        by_cases hx : x ∈ K
        · simp only [H, FK, indicator_of_mem hx, (hχ1 x).mp hx, Complex.ofReal_one, one_mul, mul_comm]
        · simp [H, FK, hx]
      have h2 : ∫ x, (starRingEnd ℂ) (FK x) * FK x = inner ℂ (hFK.toLp _) (hFK.toLp _) := by
        rw [L2.inner_def]
        exact integral_congr_ae (by filter_upwards [hFK.coeFn_toLp] with x hx; simp only [hx, RCLike.inner_apply, mul_comm])
      simp_rw [h1]; rw [h2, inner_self_eq_norm_sq_to_K, Lp.norm_toLp]; push_cast; rfl
    have hmono {f g : ℂ → ℂ} (hg : MemLp g 2 volume) (hf : AEStronglyMeasurable f volume) (hle : ∀ x, ‖f x‖ ≤ ‖g x‖) : l2norm f ≤ l2norm g :=
      ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono hf hle)
    have hineq (ε : ℝ) (hε : 0 < ε) : a ^ 2 ≤ C * (a + ε) + l2norm F * ε := by
      obtain ⟨g, hgc, hgs, hgε⟩ := hH.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
      have hg : MemLp g 2 volume := hgs.continuous.memLp_of_hasCompactSupport hgc
      have hgH : l2norm (g - H) ≤ ε := by
        unfold l2norm; rw [← eLpNorm_neg, neg_sub]; exact ENNReal.toReal_le_of_le_ofReal hε.le hgε
      have hφ : ContDiff ℝ (⊤ : ℕ∞) fun x => (χ x : ℂ) * g x := (Complex.ofRealCLM.contDiff.comp hχ').mul hgs
      have hφW : tsupport (fun x => (χ x : ℂ) * g x) ⊆ W :=
        (tsupport_mul_subset_left (f := fun x => (χ x : ℂ))).trans
          ((closure_mono fun x hx => by simpa using hx).trans ((by rw [tsupport, hχs]; exact closure_thickening_subset_cthickening δ K : tsupport χ ⊆ _).trans hδW))
      have hφn : l2norm (fun x => (χ x : ℂ) * g x) ≤ a + ε := by
        have hadd : l2norm (H + (g - H)) ≤ l2norm H + l2norm (g - H) := by
          unfold l2norm; rw [← ENNReal.toReal_add hH.eLpNorm_ne_top (hg.sub hH).eLpNorm_ne_top]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hH.eLpNorm_ne_top, (hg.sub hH).eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))
        calc l2norm (fun x => (χ x : ℂ) * g x) ≤ l2norm g :=
              hmono hg (hχm.mul hg.aestronglyMeasurable) fun x => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχb x)
          _ = l2norm (H + (g - H)) := by congr 1; abel
          _ ≤ a + ε := hadd.trans (by rw [hHa]; linarith)
      have hm : MemLp (fun x => (χ x : ℂ) * (g - H) x) 2 volume :=
        (hg.sub hH).of_le (hχm.mul (hg.sub hH).aestronglyMeasurable)
          (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχb x))
      have hrest : ‖∫ x, F x * ((χ x : ℂ) * (g - H) x)‖ ≤ l2norm F * ε :=
        (norm_integral_mul_le_eLpNorm hF hm).trans (mul_le_mul_of_nonneg_left
          ((hmono (hg.sub hH) hm.aestronglyMeasurable fun x => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχb x)).trans hgH)
          ENNReal.toReal_nonneg)
      have hsplit : ∫ x, F x * ((χ x : ℂ) * H x) = (∫ x, F x * ((χ x : ℂ) * g x)) - ∫ x, F x * ((χ x : ℂ) * (g - H) x) := by
        have h1 : Integrable fun x => F x * ((χ x : ℂ) * g x) := hF.integrable_mul (q := 2) (hφ.continuous.memLp_of_hasCompactSupport hgc.mul_left)
        have h2 : Integrable fun x => F x * ((χ x : ℂ) * (g - H) x) := hF.integrable_mul hm
        rw [← integral_sub h1 h2]; congr 1; ext x; simp only [Pi.sub_apply]; ring
      have ha2 : a ^ 2 = ‖∫ x, F x * ((χ x : ℂ) * H x)‖ := by rw [hkey, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [ha2, hsplit]
      exact (norm_sub_le _ _).trans ((add_le_add (h _ hφ hgc.mul_left hφW) hrest).trans (by gcongr))
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have ha2 : a ^ 2 ≤ C * a := le_of_forall_pos_lt_add fun ε hε => by
      have hF0 : 0 ≤ l2norm F := ENNReal.toReal_nonneg
      set δ := ε / (2 * (C + l2norm F + 1))
      have h1 := hineq δ (by positivity)
      have h2 : (C + l2norm F) * δ < ε := by rw [show δ = ε / (2 * (C + l2norm F + 1)) from rfl, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      nlinarith
    nlinarith
  obtain ⟨S, hSc, hSW, hSU, hSm⟩ := hW.exists_iUnion_isClosed
  set K : ℕ → Set ℂ := fun n => S n ∩ closedBall 0 n
  have hKc (n : ℕ) : IsCompact (K n) := (isCompact_closedBall 0 (n : ℝ)).inter_left (hSc n)
  have hKU : ⋃ n, K n = W := subset_antisymm (iUnion_subset fun n => inter_subset_left.trans (hSW n)) fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hSU.symm ▸ hx); obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨max n m, hSm (le_max_left n m) hn, by simp only [mem_closedBall, dist_zero_right]; exact hm.trans (by exact_mod_cast le_max_right n m)⟩
  set ν := volume.withDensity fun x => ‖F x‖ₑ ^ (2 : ℝ)
  have hdens {A : Set ℂ} (hA : MeasurableSet A) : eLpNorm (A.indicator F) 2 volume = (ν A) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hF.aestronglyMeasurable.indicator hA), withDensity_apply _ hA, ← lintegral_indicator hA]
    congr 2; ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hW' : ν W ≤ ENNReal.ofReal C ^ (2 : ℝ) := hKU ▸ le_of_tendsto'
    (tendsto_measure_iUnion_atTop fun a b hab => inter_subset_inter (hSm hab) (closedBall_subset_closedBall (by exact_mod_cast hab))) fun n => by
      have h3 : eLpNorm ((K n).indicator F) 2 volume ≤ ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_toReal (hF.indicator (hKc n).measurableSet).eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal (hcomp (K n) (hKc n) (hKU ▸ subset_iUnion K n))
      rw [hdens (hKc n).measurableSet] at h3
      have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h4
  have hFeq : F = W.indicator F := by ext x; by_cases hx : x ∈ W <;> simp [hx, hFW]
  unfold l2norm; rw [hFeq, hdens hW.measurableSet]
  have h5 := ENNReal.rpow_le_rpow hW' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h5
  exact ENNReal.toReal_le_of_le_ofReal hC h5

/-- **Mollifier estimate.** If all segments `t - s z` (`t ∈ W`, `z ∈ supp ρ`, `s ∈ [0,1]`) stay
in `Ω`, then `‖1_W (U - ρ ⋆ U)‖₂ ≤ R (‖g₀‖ + ‖g₁‖)`. -/
theorem l2norm_indicator_sub_mollify_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : L2 Ω}
    {g : Fin 2 → L2 Ω} (hg : IsWeakGradient Ω u g) {W : Set ℂ} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) {ρ : ℂ → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρ0 : ∀ z, 0 ≤ ρ z) (hρ1 : ∫ z, ρ z = 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ tsupport ρ, ‖z‖ ≤ R)
    (hseg : ∀ t ∈ W, ∀ z ∈ tsupport ρ, ∀ s ∈ Icc (0 : ℝ) 1, t - s • z ∈ Ω) :
    MemLp (W.indicator fun x => extZero Ω u x - mollify ρ (extZero Ω u) x) 2 volume ∧
    l2norm (W.indicator fun x => extZero Ω u x - mollify ρ (extZero Ω u) x) ≤
      R * (‖g 0‖ + ‖g 1‖) := by
  set U := extZero Ω u
  have hU : LocallyIntegrable U volume := locallyIntegrable_indicator_L2 hΩ.measurableSet u
  have hmc : Continuous (mollify ρ U) := hρs.continuous_convolution_left _ hρc hU
  have hmem : MemLp (W.indicator fun x => U x - mollify ρ U x) 2 volume := by
    rw [show (fun x => U x - mollify ρ U x) = U - mollify ρ U from rfl, indicator_sub']
    refine ((memLp_extZero hΩ.measurableSet u).indicator hW.measurableSet).sub ?_
    obtain ⟨M, hM⟩ := hWb.isCompact_closure.exists_bound_of_continuousOn hmc.continuousOn
    rw [memLp_indicator_iff_restrict hW.measurableSet]
    haveI : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
    exact MemLp.of_bound hmc.aestronglyMeasurable M (by filter_upwards [ae_restrict_mem hW.measurableSet] with x hx; exact hM x (subset_closure hx))
  refine ⟨hmem, l2norm_le_of_pairing hW hmem (fun x hx => by simp [hx]) (by positivity) fun φ hφ hφs hφW => ?_⟩
  rw [show ∫ x, (W.indicator fun x => U x - mollify ρ U x) x * φ x = ∫ x, (U x - mollify ρ U x) * φ x by
    congr 1; ext x; by_cases hx : x ∈ W
    · simp [hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφW h))]]
  have hUφ : Integrable (fun t => U t * φ t) := hU.integrable_smul_right_of_hasCompactSupport hφ.continuous hφs
  have hmφ : Integrable (fun t => mollify ρ U t * φ t) := (hmc.mul hφ.continuous).integrable_of_hasCompactSupport hφs.mul_left
  have hUφz (z : ℂ) : Integrable (fun t => U t * φ (t + z)) :=
    hU.integrable_smul_right_of_hasCompactSupport (hφ.continuous.comp (continuous_id.add continuous_const)) (hφs.comp_homeomorph (Homeomorph.addRight z))
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  set L' : Set ℂ := (fun p : ℂ × ℂ => p.1 - p.2) '' (tsupport φ ×ˢ tsupport ρ)
  have hL' : IsCompact L' := (hφs.prod hρs).image (by fun_prop)
  set F : ℂ → ℂ → ℂ := fun x z => ρ z • U (x - z) * φ x
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    obtain ⟨Mφ, hMφ⟩ := hφs.exists_bound_of_continuous hφ.continuous
    refine ((Integrable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure ℂ)) (ν := volume) hρi
      ((integrable_indicator_iff hL'.measurableSet).mpr (hU.integrableOn_isCompact hL'))).mul_bdd (c := Mφ) (g := fun p : ℂ × ℂ => φ p.1)
      (hφ.continuous.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hMφ p.1)).congr (Eventually.of_forall fun p => ?_)
    by_cases hz : p.2 ∈ tsupport ρ
    · by_cases hx : p.1 ∈ tsupport φ
      · simp [Function.uncurry, F, show p.1 - p.2 ∈ L' from ⟨(p.1, p.2), ⟨hx, hz⟩, rfl⟩]
      · simp [Function.uncurry, F, image_eq_zero_of_notMem_tsupport hx]
    · simp [Function.uncurry, F, image_eq_zero_of_notMem_tsupport hz]
  have hG (z : ℂ) : ∫ x, F x z = ρ z • ∫ t, U t * φ (t + z) := by
    simp only [F]; simp_rw [smul_mul_assoc]; rw [integral_smul]; congr 1
    simpa using integral_sub_right_eq_self (μ := volume) (fun x => U x * φ (x + z)) z
  have hm : ∫ x, mollify ρ U x * φ x = ∫ z, ρ z • ∫ t, U t * φ (t + z) := by
    simp_rw [show ∀ x, mollify ρ U x * φ x = ∫ z, F x z from fun x => by simp only [mollify, convolution_def, F, ContinuousLinearMap.lsmul_apply]; rw [integral_mul_const]]
    rw [integral_integral_swap hFint]; exact integral_congr_ae (Eventually.of_forall hG)
  have hdiff : ∫ t, (U t - mollify ρ U t) * φ t = -∫ z, ρ z • ∫ t, U t * (φ (t + z) - φ t) := by
    simp_rw [sub_mul]
    rw [integral_sub hUφ hmφ, hm, show ∫ t, U t * φ t = ∫ z, ρ z • ∫ t, U t * φ t by rw [integral_smul_const, hρ1, one_smul],
      ← integral_sub (hρi.smul_const _) (hFint.integral_prod_right.congr (Eventually.of_forall fun z => by simpa [Function.uncurry] using hG z)), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mul_sub]; rw [integral_sub (hUφz z) hUφ]; simp only [smul_sub, neg_sub]
  rw [hdiff, norm_neg]
  calc ‖∫ z, ρ z • ∫ t, U t * (φ (t + z) - φ t)‖
      ≤ ∫ z, ρ z * (R * ((‖g 0‖ + ‖g 1‖) * l2norm φ)) :=
        norm_integral_le_of_norm_le (hρi.mul_const _) (Eventually.of_forall fun z => by
          rw [norm_smul, Real.norm_of_nonneg (hρ0 z)]
          by_cases hz : z ∈ tsupport ρ
          · exact mul_le_mul_of_nonneg_left ((pairing_translate_le hΩ hg hφ hφs z fun s hs t ht => hseg t (hφW ht) z hz s hs).trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hR z hz) (mul_nonneg (by positivity) ENNReal.toReal_nonneg))) (hρ0 z)
          · simp [image_eq_zero_of_notMem_tsupport hz])
    _ = R * (‖g 0‖ + ‖g 1‖) * l2norm φ := by rw [integral_mul_const, hρ1, one_mul, mul_assoc]

end PolyaNeumann

end