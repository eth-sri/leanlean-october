module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace PolyaNeumann.RiemannInterior

open Complex Metric Filter Topology Set

theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {a : ℂ} (ha : a ∈ U) :
    deriv f a ≠ 0 := by
  intro h0
  have hUa := hU.mem_nhds ha
  let g : ℂ → ℂ := fun z => f z - f a
  have hgan : AnalyticAt ℂ g a := (hf.analyticOnNhd hU a ha).sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := fun hev => by
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hev hUa)
    have h1 := hεsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith : a + (ε / 2 : ℝ) ∈ ball a ε)
    have h2 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination hinj h1.2 ha (sub_eq_zero.1 h1.1)
    linarith [show ε / 2 = 0 by exact_mod_cast h2]
  obtain ⟨n, h, hhan, hha, hgeq⟩ := hgan.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  simp only [smul_eq_mul] at hgeq
  have hn2 : 2 ≤ n := by
    by_contra hn; push Not at hn; interval_cases n
    · exact hha (by simpa [g] using hgeq.self_of_nhds.symm)
    · have hd := (show HasDerivAt (fun z => (z - a) ^ 1) 1 a by simpa using (hasDerivAt_id a).sub_const a).mul hhan.differentiableAt.hasDerivAt
      have hder := hd.deriv; simp only [Pi.mul_def] at hder
      rw [← Filter.EventuallyEq.deriv_eq hgeq, show deriv g a = 0 by simp [g, deriv_sub_const, h0]] at hder
      simp at hder; exact hha hder.symm
  have hn0 : n ≠ 0 := by omega
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ n = h a := IsAlgClosed.exists_pow_nat_eq _ (by omega)
  have hc0 : c ≠ 0 := fun h' => hha (by rw [← hc, h', zero_pow hn0])
  let q : ℂ → ℂ := fun z => h z / h a
  have hqan : AnalyticAt ℂ q a := hhan.div analyticAt_const hha
  have hslit : q a ∈ slitPlane := by rw [show q a = 1 from div_self hha]; exact one_mem_slitPlane
  let ψ : ℂ → ℂ := fun z => c * exp (log (q z) / n)
  have hψan : AnalyticAt ℂ ψ a := analyticAt_const.mul ((hqan.clog hslit).div analyticAt_const (by exact_mod_cast hn0)).cexp
  have hψpow : ∀ᶠ z in 𝓝 a, ψ z ^ n = h z :=
    Filter.Eventually.mono (hqan.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hslit)) fun z hz => by
      rw [mul_pow, hc, ← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn0), exp_log (slitPlane_ne_zero hz)]; dsimp [q]; field_simp
  let φ : ℂ → ℂ := fun z => (z - a) * ψ z
  have hφan : AnalyticAt ℂ φ a := (analyticAt_id.sub analyticAt_const).mul hψan
  have hφd : HasDerivAt φ c a := by
    simpa [ψ, q, div_self hha, Pi.mul_def] using ((hasDerivAt_id a).sub_const a).mul hψan.differentiableAt.hasDerivAt
  have hopen : 𝓝 (φ a) ≤ map φ (𝓝 a) :=
    hφan.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hev =>
      hc0 (by have := Filter.EventuallyEq.deriv_eq hev; rw [hφd.deriv] at this; simpa using this)
  have hVmem : {z | z ∈ U ∧ g z = φ z ^ n} ∈ 𝓝 a := by
    filter_upwards [hUa, hgeq, hψpow] with z hz h1 h2; exact ⟨hz, by rw [h1, mul_pow, h2]⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 (by simpa [φ] using hopen (image_mem_map hVmem))
  let ε : ℂ := ((δ / 2 : ℝ) : ℂ); let ζ : ℂ := exp (2 * Real.pi * I / n)
  have hζp := Complex.isPrimitiveRoot_exp n hn0
  have hεn : ‖ε‖ = δ / 2 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨z1, ⟨hz1U, hz1g⟩, hz1⟩ := hδsub (show ε ∈ ball 0 δ by rw [mem_ball_zero_iff, hεn]; linarith)
  obtain ⟨z2, ⟨hz2U, hz2g⟩, hz2⟩ := hδsub (show ε * ζ ∈ ball 0 δ by rw [mem_ball_zero_iff, norm_mul, hεn, hζp.norm'_eq_one hn0]; linarith)
  dsimp only [φ] at hz1 hz2
  have hz12 := hinj hz1U hz2U (by
    have hgz : g z1 = g z2 := by rw [hz1g, hz2g, hz1, hz2, mul_pow, hζp.pow_eq_one, mul_one]
    simpa [g] using hgz)
  rw [hz12, hz2] at hz1
  rcases mul_eq_zero.1 (show ε * (ζ - 1) = 0 by linear_combination hz1) with h | h
  · rw [h, norm_zero] at hεn; linarith
  · exact hζp.ne_one (by omega) (sub_eq_zero.1 h)

lemma isOpen_image_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {s : Set ℂ} (hs : s ⊆ U)
    (hso : IsOpen s) : IsOpen (f '' s) := by
  rcases (hf.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨w, hw⟩ | h
  · rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · exfalso; obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z (hs hz)
      have hmem : z + (ε / 2 : ℝ) ∈ ball z ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
      have h2 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination hinj (hεU hmem) (hs hz) ((hw _ (hεU hmem)).trans (hw z (hs hz)).symm)
      linarith [show ε / 2 = 0 by exact_mod_cast h2]
  · exact h s hs hso

lemma exists_holomorphic_inverse {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hinj : InjOn f D) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' D) ∧ MapsTo g (f '' D) D ∧
      (∀ z ∈ D, g (f z) = z) ∧ ∀ w ∈ f '' D, f (g w) = w := by
  classical
  let g := Function.invFunOn f D
  have hgmem : ∀ w ∈ f '' D, g w ∈ D ∧ f (g w) = w := fun _ hw => Function.invFunOn_pos hw
  have hgf : ∀ z ∈ D, g (f z) = z := fun z hz => hinj (hgmem _ (mem_image_of_mem f hz)).1 hz (hgmem _ (mem_image_of_mem f hz)).2
  have hopen := isOpen_image_of_injOn hD hDc hf hinj subset_rfl hD
  refine ⟨g, fun w hw => ?_, fun w hw => (hgmem w hw).1, hgf, fun w hw => (hgmem w hw).2⟩
  obtain ⟨hgw, hfgw⟩ := hgmem w hw
  have hcont : ContinuousAt g w := by
    rw [ContinuousAt, (nhds_basis_opens (g w)).tendsto_right_iff]
    rintro V ⟨hV, hVo⟩
    filter_upwards [(isOpen_image_of_injOn hD hDc hf hinj inter_subset_right (hVo.inter hD)).mem_nhds ⟨g w, ⟨hV, hgw⟩, hfgw⟩] with y hy
    obtain ⟨z, ⟨hzV, hzD⟩, rfl⟩ := hy; rwa [hgf z hzD]
  exact ((hf.differentiableAt (hD.mem_nhds hgw)).hasDerivAt.of_local_left_inverse hcont
    (deriv_ne_zero_of_injOn hD hf hinj hgw) (Filter.eventually_of_mem (hopen.mem_nhds hw) fun y hy => (hgmem y hy).2)).differentiableAt.differentiableWithinAt

private def mob (a z : ℂ) : ℂ := (z - a) / (1 - (starRingEnd ℂ) a * z)

private lemma mob_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - (starRingEnd ℂ) a * z ≠ 0 := fun h => by
  have h1 : ‖(starRingEnd ℂ) a * z‖ < 1 := by rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  rw [show (starRingEnd ℂ) a * z = 1 by linear_combination -h, norm_one] at h1; linarith

private lemma norm_mob_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_denom_ne_zero ha hz))]
  have hid : normSq (1 - (starRingEnd ℂ) a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]; ring
  simp only [normSq_eq_norm_sq] at hid
  have hlt : ‖z - a‖ ^ 2 < ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a]) (show 0 < 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - (starRingEnd ℂ) a * z)]

private lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by
  have hd := mob_denom_ne_zero ha hz; have hna := mob_denom_ne_zero ha ha
  unfold mob; rw [map_neg]
  have h2 : 1 - -(starRingEnd ℂ) a * ((z - a) / (1 - (starRingEnd ℂ) a * z)) = (1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) := by field_simp; ring
  rw [h2, div_eq_iff (div_ne_zero hna hd)]; generalize (starRingEnd ℂ) a = c at *
  rw [div_sub' hd, mul_div_assoc', div_left_inj' hd]; ring

private lemma mob_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mob a) (ball 0 1) := fun z hz w hw h => by
  rw [mem_ball_zero_iff] at hz hw; rw [← mob_neg_mob ha hz, ← mob_neg_mob ha hw, h]

private lemma hasDerivAt_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2) z := by
  have hd := mob_denom_ne_zero ha hz
  have h := ((hasDerivAt_id z).sub_const a).div (by simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)).const_sub 1) hd
  simp only [Pi.div_def] at h
  convert h using 1
  · rfl
  · simp only [id]; field_simp; ring

private lemma exists_sqrt_of_simplyConnected {Ω : Set ℂ} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hf0 : ∀ z ∈ Ω, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ z ∈ Ω, g z ^ 2 = f z := by
  classical
  have := hΩ.locallyPathConnectedSpace
  obtain ⟨z0⟩ : Nonempty Ω := inferInstance
  obtain ⟨e0, he0⟩ : ∃ e : ℂ, e ^ 2 = f z0 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have he0' : e0 ≠ 0 := fun h => hf0 z0 z0.2 (by simpa [h] using he0.symm)
  let F : C(Ω, {x : ℂ // x ≠ 0}) := ⟨fun z => ⟨f z, hf0 z z.2⟩, hf.continuousOn.domRestrict.subtype_mk _⟩
  obtain ⟨G, ⟨-, hGp⟩, -⟩ := (isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)).existsUnique_continuousMap_lifts F z0 ⟨e0, he0'⟩ (Subtype.ext he0)
  let g : ℂ → ℂ := fun z => if h : z ∈ Ω then (G ⟨z, h⟩ : ℂ) else 0
  have hsq : ∀ z ∈ Ω, g z ^ 2 = f z := fun z hz => by
    simp only [g, hz, dite_true]; exact congrArg Subtype.val (congrFun hGp ⟨z, hz⟩)
  have hcont : ContinuousOn g Ω := continuousOn_iff_continuous_domRestrict.mpr
    (by convert continuous_subtype_val.comp G.continuous using 1; ext z; simp [g, z.2])
  refine ⟨g, fun z hz => ?_, hsq⟩
  have hU := hΩ.mem_nhds hz
  have hgz : g z ≠ 0 := by simp only [g, hz, dite_true]; exact (G ⟨z, hz⟩).2
  have hsum : Tendsto (fun w => g w + g z) (𝓝[≠] z) (𝓝 (2 * g z)) := by
    rw [two_mul]; exact ((hcont.continuousAt hU).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have h2 : 2 * g z ≠ 0 := mul_ne_zero two_ne_zero hgz
  have hd : HasDerivAt g (deriv f z / (2 * g z)) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hf.differentiableAt hU).hasDerivAt.tendsto_slope.div hsum h2).congr' ?_
    filter_upwards [hsum.eventually_ne h2, nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hw1 hw2 hw3
    rw [Pi.div_apply, slope_def_field, slope_def_field, ← hsq w hw2, ← hsq z hz]
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hw3; field_simp; ring
  exact hd.differentiableAt.differentiableWithinAt

private lemma montel {ι : Type*} (l : Ultrafilter ι) {F : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f (l : Filter ι) U := by
  classical
  have hpt : ∀ z, ∃ w, z ∈ U → Tendsto (fun i => F i z) (l : Filter ι) (𝓝 w) := fun z =>
    if hz : z ∈ U then
      let ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (l.map (fun i => F i z))
        (by rw [Ultrafilter.coe_map]; exact tendsto_principal.2 (Eventually.of_forall fun i => mem_closedBall_zero_iff.2 (hb i z hz)))
      ⟨w, fun _ => by rwa [Ultrafilter.coe_map] at hw⟩
    else ⟨0, fun h => (hz h).elim⟩
  choose f hf using hpt
  refine ⟨f, (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK => ?_⟩
  have heq : ∀ K' ∈ ({K} : Set (Set ℂ)), EquicontinuousOn F K' := by
    rintro _ rfl z hz
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z (hKU hz)
    let r := ε / 3; have hr0 : 0 < r := by positivity
    have hsub : ∀ y ∈ ball z r, closedBall y r ⊆ U := fun y hy w hw => hεU (by
      rw [mem_ball] at hy ⊢; rw [mem_closedBall] at hw; dsimp [r] at hy hw; linarith [dist_triangle w y z])
    have hlip (i : ι) (y : ℂ) (hy : y ∈ ball z r) : ‖F i y - F i z‖ ≤ 1 / r * ‖y - z‖ :=
      (convex_ball z r).norm_image_sub_le_of_norm_deriv_le
        (fun y hy => (hF i).differentiableAt (hU.mem_nhds (hsub y hy (mem_closedBall_self hr0.le))))
        (fun y hy => norm_deriv_le_of_forall_mem_sphere_norm_le hr0
          (by apply DifferentiableOn.diffContOnCl; rw [closure_ball y hr0.ne']; exact (hF i).mono (hsub y hy))
          (fun w hw => hb i w (hsub y hy (sphere_subset_closedBall hw)))) (mem_ball_self hr0) hy
    exact (Metric.equicontinuousAt_iff.2 fun e he => ⟨min r (e * r / 2), by positivity, fun y hy i => by
      rw [dist_comm, dist_eq_norm]
      calc ‖F i y - F i z‖ ≤ 1 / r * ‖y - z‖ := hlip i y (mem_ball.2 (lt_of_lt_of_le hy (min_le_left _ _)))
        _ ≤ 1 / r * (e * r / 2) := by gcongr; rw [← dist_eq_norm]; exact (lt_of_lt_of_le hy (min_le_right _ _)).le
        _ = e / 2 := by field_simp
        _ < e := by linarith⟩).equicontinuousWithinAt _
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 <| (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K})
    (by simpa using hK) heq (l : Filter ι) f).2 (tendsto_pi_nhds.2 fun ⟨x, hx⟩ => hf x (hKU (by simpa using hx)))) K rfl

private lemma hurwitz_injOn {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hinj : ∀ i, InjOn (F i) U) (hconv : TendstoLocallyUniformlyOn F f l U) {z0 : ℂ} (hz0 : z0 ∈ U)
    (hd : deriv f z0 ≠ 0) : InjOn f U := by
  intro a ha b hb hab; by_contra hne
  have hfd := hconv.differentiableOn (Eventually.of_forall hF) hU
  let g : ℂ → ℂ := fun z => f z - f b
  have hgan : AnalyticOnNhd ℂ g U := fun z hz => (hfd.analyticOnNhd hU z hz).sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 a, g z = 0 := fun hev => hd (by
    have hEq := hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc ha hev
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds hz0) fun z hz => sub_eq_zero.1 (hEq hz) : f =ᶠ[𝓝 z0] fun _ => f b)]; simp)
  have hev := eventually_nhdsWithin_iff.1 ((hgan a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnz)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hev (hU.mem_nhds ha)) (isOpen_compl_singleton.mem_nhds hne))
  let r := ε / 2; have hr0 : 0 < r := by positivity
  have hcb : closedBall a r ⊆ ball a ε := closedBall_subset_ball (by dsimp [r]; linarith)
  have hcbU : closedBall a r ⊆ U := fun z hz => (hεsub (hcb hz)).1.2
  have hconv' : TendstoUniformlyOn (fun i z => F i z - F i b) g l (closedBall a r) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hcbU (isCompact_closedBall a r)).sub
      ((hconv.tendsto_at hb).tendstoUniformlyOn_const _)
  have hg0 : ∀ z ∈ sphere a r, g z ≠ 0 := fun z hz => (hεsub (hcb (sphere_subset_closedBall hz))).1.1 (by rintro rfl; rw [mem_sphere, dist_self] at hz; exact hr0.ne hz)
  obtain ⟨z1, hz1, hmin⟩ := (isCompact_sphere a r).exists_isMinOn (NormedSpace.sphere_nonempty.2 hr0.le)
    (((hfd.mono hcbU).continuousOn.sub continuousOn_const).mono sphere_subset_closedBall).norm
  have hm0 : 0 < ‖g z1‖ := norm_pos_iff.2 (hg0 z1 hz1)
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.1 hconv' (‖g z1‖ / 2) (by positivity)).exists
  have hFi0 : ∀ z ∈ closedBall a r, F i z - F i b ≠ 0 := fun z hz h => (hεsub (hcb hz)).2 (hinj i (hcbU hz) hb (sub_eq_zero.1 h))
  have hFa := norm_le_of_forall_mem_frontier_norm_le (f := fun z => (F i z - F i b)⁻¹) isBounded_ball
    (by apply DifferentiableOn.diffContOnCl; rw [closure_ball a hr0.ne']; exact (((hF i).mono hcbU).sub_const _).inv hFi0)
    (by rw [frontier_ball a hr0.ne']; intro z hz
        have hmin' : ‖g z1‖ ≤ ‖g z‖ := hmin hz
        have h2 : ‖g z - (F i z - F i b)‖ < ‖g z1‖ / 2 := by rw [← dist_eq_norm]; exact hi z (sphere_subset_closedBall hz)
        have h3 : ‖g z1‖ / 2 ≤ ‖F i z - F i b‖ := by
          have := norm_sub_norm_le (g z) (g z - (F i z - F i b)); simp only [sub_sub_cancel] at this; linarith
        rw [norm_inv]; exact (inv_anti₀ (by positivity) h3).trans_eq (inv_div _ _))
    (subset_closure (mem_ball_self hr0))
  rw [norm_inv, inv_le_comm₀ (norm_pos_iff.2 (hFi0 a (mem_closedBall_self hr0.le))) (by positivity), inv_div] at hFa
  have hga : ‖g a - (F i a - F i b)‖ < ‖g z1‖ / 2 := by rw [← dist_eq_norm]; exact hi a (mem_closedBall_self hr0.le)
  rw [show g a = 0 by simp [g, hab], zero_sub, norm_neg] at hga; linarith

theorem riemann_mapping_theorem (Ω : Set ℂ) (hopen : IsOpen Ω) [SimplyConnectedSpace Ω]
    (hne : Ω ≠ univ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧ G '' ball 0 1 = Ω := by
  have hUc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨⟨z₀, hz₀⟩⟩ : Nonempty Ω := inferInstance
  let Adm (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f Ω ∧ InjOn f Ω ∧ MapsTo f Ω (ball 0 1) ∧ f z₀ = 0
  obtain ⟨f₁, hf₁⟩ : ∃ f, Adm f := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Ω := by by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
    have hza : ∀ z ∈ Ω, z - a ≠ 0 := fun z hz h => ha (sub_eq_zero.1 h ▸ hz)
    obtain ⟨g, hgd, hgsq⟩ := exists_sqrt_of_simplyConnected hopen (f := fun z => z - a) (differentiableOn_id.sub_const a) hza
    have hginj : InjOn g Ω := fun z hz w hw h => by have := hgsq z hz; rw [h, hgsq w hw] at this; linear_combination -this
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (isOpen_image_of_injOn hopen hUc hgd hginj subset_rfl hopen) (g z₀) ⟨z₀, hz₀, rfl⟩
    have hfar : ∀ z ∈ Ω, ρ ≤ ‖g z + g z₀‖ := fun z hz => by
      by_contra hlt; push Not at hlt
      obtain ⟨w, hw, hgw⟩ := hρsub (by rw [mem_ball, dist_eq_norm, ← norm_neg]; convert hlt using 2; ring : -g z ∈ ball (g z₀) ρ)
      have h1 := hgsq w hw; rw [hgw, neg_sq, hgsq z hz] at h1
      have hzw : w = z := by linear_combination -h1
      subst hzw; exact hza w hw (by rw [← hgsq w hw, show g w = 0 by linear_combination hgw / 2]; ring)
    have hne0 : ∀ z ∈ Ω, g z + g z₀ ≠ 0 := fun z hz h => by have := hfar z hz; rw [h, norm_zero] at this; linarith
    refine ⟨fun z => ((ρ / 4 : ℝ) : ℂ) * ((g z + g z₀)⁻¹ - (g z₀ + g z₀)⁻¹),
      fun z hz => (((hgd z hz).add_const _).inv (hne0 z hz)).sub_const _ |>.const_mul _,
      fun z hz w hw h => hginj hz hw (by
        have h1 := mul_left_cancel₀ (by exact_mod_cast (show ρ / 4 ≠ 0 by positivity) : ((ρ / 4 : ℝ) : ℂ) ≠ 0) h
        have h2 : (g z + g z₀)⁻¹ = (g w + g z₀)⁻¹ := by linear_combination h1
        rw [inv_inj] at h2; linear_combination h2),
      fun z hz => by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hi : ∀ u ∈ Ω, ‖(g u + g z₀)⁻¹‖ ≤ 1 / ρ := fun u hu => by rw [norm_inv, one_div]; exact inv_anti₀ hρ (hfar u hu)
        calc ρ / 4 * ‖(g z + g z₀)⁻¹ - (g z₀ + g z₀)⁻¹‖
            ≤ ρ / 4 * (‖(g z + g z₀)⁻¹‖ + ‖(g z₀ + g z₀)⁻¹‖) := by gcongr; exact norm_sub_le _ _
          _ ≤ ρ / 4 * (1 / ρ + 1 / ρ) := by gcongr; exacts [hi z hz, hi z₀ hz₀]
          _ = 1 / 2 := by field_simp; ring
          _ < 1 := by norm_num, by simp⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  let r := ε / 2; have hr : 0 < r := by positivity
  have hrsub : closedBall z₀ r ⊆ Ω := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hεsub
  let S : Set ℝ := {t | ∃ g, Adm g ∧ ‖deriv g z₀‖ = t}
  have hSbdd : BddAbove S := ⟨1 / r, by
    rintro _ ⟨g, hg, rfl⟩
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (by apply DifferentiableOn.diffContOnCl; rw [closure_ball z₀ hr.ne']; exact hg.1.mono hrsub)
      (fun w hw => (mem_ball_zero_iff.1 (hg.2.2.1 (hrsub (sphere_subset_closedBall hw)))).le)⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup (show S.Nonempty from ⟨_, f₁, hf₁, rfl⟩) hSbdd
  choose F hF hFu using huS
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨f, hconv⟩ := montel l hopen (fun n => (hF n).1) (fun n z hz => (mem_ball_zero_iff.1 ((hF n).2.2.1 hz)).le)
  have hfd := hconv.differentiableOn (Eventually.of_forall fun n => (hF n).1) hopen
  have hnorm : ‖deriv f z₀‖ = sSup S := tendsto_nhds_unique
    ((hconv.deriv (Eventually.of_forall fun n => (hF n).1) hopen).tendsto_at hz₀).norm
    (by rw [show (fun x => ‖(deriv ∘ F) x z₀‖) = u from funext hFu]; exact hu.mono_left (Ultrafilter.of_le _))
  have hd0 : deriv f z₀ ≠ 0 := fun h => by
    have h1 := le_csSup hSbdd ⟨f₁, hf₁, rfl⟩
    have h2 : 0 < ‖deriv f₁ z₀‖ := norm_pos_iff.2 (deriv_ne_zero_of_injOn hopen hf₁.1 hf₁.2.1 hz₀)
    rw [h, norm_zero] at hnorm; linarith
  have hfinj := hurwitz_injOn hopen hUc (fun n => (hF n).1) (fun n => (hF n).2.1) hconv hz₀ hd0
  have hfz₀ : f z₀ = 0 := tendsto_nhds_unique (hconv.tendsto_at hz₀)
    (by rw [show (fun n => F n z₀) = fun _ => 0 from funext fun n => (hF n).2.2.2]; exact tendsto_const_nhds)
  have hmaps : MapsTo f Ω (ball 0 1) := by
    have hsub : f '' Ω ⊆ closedBall 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 (le_of_tendsto' (hconv.tendsto_at hz).norm fun n => (mem_ball_zero_iff.1 ((hF n).2.2.1 hz)).le)
    have h1 := (isOpen_image_of_injOn hopen hUc hfd hfinj subset_rfl hopen).subset_interior_iff.2 hsub
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at h1
    exact fun z hz => h1 ⟨z, hz, rfl⟩
  have hsurj : SurjOn f Ω (ball 0 1) := fun w hw => by
    by_contra hnot
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hfn : ∀ z ∈ Ω, ‖f z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hmaps hz)
    let h : ℂ → ℂ := fun z => mob w (f z)
    have hh0 : ∀ z ∈ Ω, h z ≠ 0 := fun z hz h0 => by
      have hd := mob_denom_ne_zero hw1 (hfn z hz); dsimp only [h, mob] at h0
      exact hnot ⟨z, hz, sub_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right hd)⟩
    obtain ⟨s, hsd, hssq⟩ := exists_sqrt_of_simplyConnected hopen (f := h)
      (fun z hz => (hasDerivAt_mob hw1 (hfn z hz)).differentiableAt.comp_differentiableWithinAt z (hfd z hz)) hh0
    have hsn : ∀ z ∈ Ω, ‖s z‖ < 1 := fun z hz => by
      have h1 : ‖s z‖ ^ 2 < 1 := by rw [← norm_pow, hssq z hz]; exact norm_mob_lt_one hw1 (hfn z hz)
      nlinarith [norm_nonneg (s z)]
    have hsinj : InjOn s Ω := fun z hz z' hz' hzz => hfinj hz hz' (mob_injOn hw1 (hmaps hz) (hmaps hz') (by
      change h z = h z'; rw [← hssq z hz, ← hssq z' hz', hzz]))
    let c := s z₀; have hcn : ‖c‖ < 1 := hsn z₀ hz₀
    have hwc : w = -c ^ 2 := by
      have h1 : c ^ 2 = -w := by rw [hssq z₀ hz₀]; simp [h, hfz₀, mob]
      rw [h1, neg_neg]
    let Fc : ℂ → ℂ := fun z => mob c (s z)
    have hFadm : Adm Fc := ⟨fun z hz => (hasDerivAt_mob hcn (hsn z hz)).differentiableAt.comp_differentiableWithinAt z (hsd z hz),
      fun z hz z' hz' hzz => hsinj hz hz' (mob_injOn hcn (mem_ball_zero_iff.2 (hsn z hz)) (mem_ball_zero_iff.2 (hsn z' hz')) hzz),
      fun z hz => mem_ball_zero_iff.2 (norm_mob_lt_one hcn (hsn z hz)), by simp [Fc, c, mob]⟩
    let Ψ : ℂ → ℂ := fun ζ => mob (-(-c ^ 2)) (mob (-c) ζ ^ 2)
    have hΨd : HasDerivAt Ψ (2 * c / (1 + (starRingEnd ℂ) c * c)) 0 := by
      have hc' : ‖-c‖ < 1 := by rwa [norm_neg]
      have hc2 : ‖c ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg c]
      have h1 := (hasDerivAt_mob (a := -(-c ^ 2)) (by rwa [neg_neg]) (z := mob (-c) 0 ^ 2) (by simpa [mob] using hc2)).comp (0 : ℂ)
        ((by simpa using hasDerivAt_pow 2 (mob (-c) 0) : HasDerivAt (fun ζ => ζ ^ 2) _ _).comp (0 : ℂ) (hasDerivAt_mob hc' (z := 0) (by simp)))
      simp only [Function.comp_def] at h1
      convert h1 using 1
      simp only [mob, zero_sub, mul_zero, sub_zero, div_one, neg_neg, map_neg, map_pow]
      have hden : 1 + (starRingEnd ℂ) c * c ≠ 0 := fun h => by
        rw [conj_mul'] at h
        have h' : (1 + ‖c‖ ^ 2 : ℝ) = 0 := by exact_mod_cast (by push_cast; exact h : ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) = 0)
        linarith [sq_nonneg ‖c‖]
      have hden2 := mob_denom_ne_zero hcn hcn
      have hden3 : 1 - (starRingEnd ℂ) c ^ 2 * c ^ 2 ≠ 0 := by
        rw [show 1 - (starRingEnd ℂ) c ^ 2 * c ^ 2 = (1 - (starRingEnd ℂ) c * c) * (1 + (starRingEnd ℂ) c * c) by ring]
        exact mul_ne_zero hden2 hden
      have hden4 : 1 - -(starRingEnd ℂ) c ^ 2 * -c ^ 2 ≠ 0 := by convert hden3 using 1; ring
      generalize (starRingEnd ℂ) c = d at *
      have hden' : 1 + c * d ≠ 0 := by rwa [mul_comm]
      have hden3' : 1 - c ^ 2 * d ^ 2 ≠ 0 := by rwa [mul_comm]
      field_simp; rw [show 1 - c ^ 2 * d ^ 2 = (1 - d * c) * (1 + c * d) by ring]; field_simp
    have hcomp := (hFadm.2.2.2 ▸ hΨd).comp z₀ (hFadm.1.differentiableAt (hopen.mem_nhds hz₀)).hasDerivAt
    have hfeq : f =ᶠ[𝓝 z₀] Ψ ∘ Fc := Filter.eventually_of_mem (hopen.mem_nhds hz₀) fun z hz => by
      simp only [Function.comp_apply, Ψ, Fc]; rw [mob_neg_mob hcn (hsn z hz), hssq z hz, ← hwc, mob_neg_mob hw1 (hfn z hz)]
    have hdf : deriv f z₀ = 2 * c / (1 + (starRingEnd ℂ) c * c) * deriv Fc z₀ := by rw [hfeq.deriv_eq, hcomp.deriv]
    have hFd0 : deriv Fc z₀ ≠ 0 := fun h0 => hd0 (by rw [hdf, h0, mul_zero])
    have hlt1 : ‖2 * c / (1 + (starRingEnd ℂ) c * c)‖ < 1 := by
      rw [conj_mul', show (1 + (‖c‖ : ℂ) ^ 2) = ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity), norm_ofNat]
      nlinarith [sq_nonneg (1 - ‖c‖), norm_nonneg c]
    have hmax := hnorm ▸ le_csSup hSbdd ⟨Fc, hFadm, rfl⟩
    rw [hdf, norm_mul] at hmax; nlinarith [norm_pos_iff.2 hFd0]
  have him : f '' Ω = ball 0 1 := Subset.antisymm (image_subset_iff.2 hmaps) hsurj
  obtain ⟨G, hGd, hGmaps, hGf, hFG⟩ := exists_holomorphic_inverse hopen hUc hfd hfinj
  rw [him] at hGd hGmaps hFG
  exact ⟨G, hGd, fun w hw w' hw' h => by rw [← hFG w hw, ← hFG w' hw', h],
    Subset.antisymm (image_subset_iff.2 hGmaps) fun z hz => ⟨f z, hmaps hz, hGf z hz⟩⟩

end PolyaNeumann.RiemannInterior

namespace PolyaNeumann

open Set Metric

theorem exists_interior_conformal_map (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.InjOn F (Metric.ball 0 1) ∧ F '' Metric.ball 0 1 = Ω :=
  letI := hsc
  RiemannInterior.riemann_mapping_theorem Ω hopen fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)

end PolyaNeumann
