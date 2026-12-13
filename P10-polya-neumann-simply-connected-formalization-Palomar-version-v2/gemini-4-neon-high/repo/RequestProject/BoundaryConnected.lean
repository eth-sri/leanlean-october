module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import RequestProject.BoundaryLoop
public import RequestProject.ExteriorConnected

/-!
# The boundary of a simply connected Lipschitz domain is connected
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- Small charts: every boundary point of a Lipschitz domain has charts with arbitrarily small
boxes. -/
lemma exists_small_chart {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) {p : ℂ} (hp : p ∈ frontier Ω)
    {d : ℝ} (hd : 0 < d) : ∃ (c : ℂ) (r h : ℝ) (K : NNReal) (f : ℝ → ℝ),
      IsChartAt Ω p c r h K f ∧ chartBox p c r h ⊆ ball p d := by
  obtain ⟨c, r, h, K, f, hch⟩ := hL.exists_chart hp
  have hr := hch.2.1; have hh := hch.2.2.1
  set H' := min (h / 2) (d / 2); have hH'0 : 0 < H' := lt_min (by linarith) (by linarith)
  set ρ' := min (r / 2) (H' / (2 * (K + 1))); have hρ'0 : 0 < ρ' := lt_min (by linarith) (by positivity)
  have hKρ : (K : ℝ) * ρ' < H' :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) K.coe_nonneg).trans_lt (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [K.coe_nonneg])
  refine ⟨c, ρ', H', K, _, isChartAt_recenter hL.1.1 hch hp (by simp; linarith) (by simp; linarith) hρ'0 hH'0 (min_le_left _ _) (min_le_left _ _) le_rfl hKρ, fun w hw => ?_⟩
  rw [mem_ball, dist_eq_norm, ← norm_mul_sub hch.1]
  have h1 := Complex.norm_le_abs_re_add_abs_im (c * (w - p))
  have h2 : ρ' ≤ H' / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_left hH'0.le (by norm_num) (by linarith [K.coe_nonneg]))
  linarith [hw.1, hw.2, min_le_right (h / 2) (d / 2)]

/-- In a chart box, the part of `Ω` (the region above the graph) is preconnected. -/
lemma isPreconnected_chart_inter {Ω : Set ℂ} {p c : ℂ} {r h : ℝ} {K : NNReal} {f : ℝ → ℝ}
    (hch : IsChartAt Ω p c r h K f) : IsPreconnected (Ω ∩ chartBox p c r h) := by
  obtain ⟨hc, hr, hh, hf, hf0, hfb, hΩ⟩ := hch
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  set Φ : ℝ × ℝ → ℂ := fun q => p + conj c * ((q.1 : ℂ) + ((f q.1 + q.2 * (h - f q.1) : ℝ) : ℂ) * Complex.I)
  have hcoord (q : ℝ × ℝ) : c * (Φ q - p) = (q.1 : ℂ) + ((f q.1 + q.2 * (h - f q.1) : ℝ) : ℂ) * Complex.I := by
    simp only [Φ, add_sub_cancel_left, ← mul_assoc, hcc, one_mul]
  have hre (q : ℝ × ℝ) : (c * (Φ q - p)).re = q.1 := by rw [hcoord]; simp
  have him (q : ℝ × ℝ) : (c * (Φ q - p)).im = f q.1 + q.2 * (h - f q.1) := by rw [hcoord]; simp
  have hset : Ω ∩ chartBox p c r h = Φ '' (Ioo (-r) r ×ˢ Ioo 0 1) := by
    ext w; constructor
    · rintro ⟨hwΩ, hw1, hw2⟩
      set X := (c * (w - p)).re; set Y := (c * (w - p)).im
      have hpos : 0 < h - f X := by linarith [(abs_lt.mp (hfb X hw1)).2]
      have hlt : f X < Y := (hΩ w hw1 hw2).mp hwΩ
      refine ⟨(X, (Y - f X) / (h - f X)), ⟨abs_lt.mp hw1, div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith [(abs_lt.mp hw2).2])⟩,
        eq_of_re_im_eq (p := p) hc (by rw [hre]) (by rw [him]; simp only; field_simp; ring)⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hfq := abs_lt.mp (hfb q.1 (abs_lt.mpr hq1))
      have h1 : |(c * (Φ q - p)).re| < r := by rw [hre]; exact abs_lt.mpr hq1
      have hpos : 0 < h - f q.1 := by linarith
      have h2 : |(c * (Φ q - p)).im| < h := by rw [him, abs_lt]; constructor <;> nlinarith [hq2.1, hq2.2]
      exact ⟨(hΩ _ h1 h2).mpr (by rw [hre, him]; nlinarith [hq2.1]), h1, h2⟩
  rw [hset]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image Φ (by have := hf.continuous; dsimp [Φ]; fun_prop : Continuous Φ).continuousOn

/-- **External theorem E3, connectedness of the boundary.** The boundary of a bounded simply
connected Lipschitz domain is connected. -/
theorem isPreconnected_frontier_of_simplyConnected {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    IsPreconnected (frontier Ω) := by
  classical
  by_contra hnc
  have hΩo : IsOpen Ω := hL.1.1; have h2pi : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨γ, ⟨K, hK⟩, hper, hinj, hsub, -⟩ := exists_jordanLoop_frontier hb hL
  have hclosed : γ (2 * π) = γ 0 := by simpa using hper 0
  set S := γ '' Icc 0 (2 * π)
  obtain ⟨q, hqf, hqS⟩ : ∃ q ∈ frontier Ω, q ∉ S := by
    by_contra hall; push_neg at hall
    exact hnc (subset_antisymm hsub hall ▸ isPreconnected_Icc.image γ hK.continuous.continuousOn)
  have hfront (θ : ℝ) : γ θ ∈ frontier Ω := hsub <| by
    rw [← hper.sub_zsmul_eq (toIcoDiv h2pi 0 θ)]
    have := toIcoMod_mem_Ico h2pi 0 θ; rw [zero_add] at this; exact mem_image_of_mem γ ⟨this.1, this.2.le⟩
  have hγcl (θ : ℝ) : γ θ ∈ closure Ω := frontier_subset_closure (hfront θ)
  -- Winding numbers vanish outside `closure Ω` via a continuous logarithm on `closure Ω`
  have hzero (z : ℂ) (hz : z ∉ closure Ω) : windingNumber γ z = 0 := by
    have hzΩ : z ∉ Ω := fun h => hz (subset_closure h)
    haveI : LocallyPathConnectedSpace Ω := hΩo.locallyPathConnectedSpace
    obtain ⟨w₀, hw₀⟩ := hL.1.2.nonempty
    have hw₀z : w₀ - z ≠ 0 := sub_ne_zero.mpr fun h => hzΩ (h ▸ hw₀)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨fun w => (w : ℂ) - z, by fun_prop⟩ : C(Ω, ℂ)) (a₀ := ⟨w₀, hw₀⟩) (e₀ := Complex.log (w₀ - z))
      (by simp [Complex.exp_log hw₀z]) (fun a => by simp only [ContinuousMap.coe_mk, mem_compl_iff, mem_singleton_iff]; exact sub_ne_zero.mpr fun h => hzΩ (h ▸ a.2))
    set L₀ : ℂ → ℂ := fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0
    have hL₀exp (w : ℂ) (hw : w ∈ Ω) : Complex.exp (L₀ w) = w - z := by simp only [L₀, dif_pos hw]; exact congrFun hF ⟨w, hw⟩
    have hL₀c : ContinuousOn L₀ Ω := by
      rw [continuousOn_iff_continuous_domRestrict, show Ω.domRestrict L₀ = F from funext fun a => by simp [Set.domRestrict_apply, L₀, a.2]]; exact F.continuous
    have hloc (p : ℂ) (hp : p ∈ frontier Ω) : ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ U ∧ (∀ w ∈ U, Complex.exp (ℓ w) = w - z) ∧ EqOn L₀ ℓ (Ω ∩ U) := by
      have hpz : p - z ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ frontier_subset_closure hp)
      obtain ⟨c, r, h, K', f, hch, hball⟩ := exists_small_chart hL hp (norm_pos_iff.mpr hpz)
      set B := chartBox p c r h; have hBo : IsOpen B := isOpen_chartBox _ _ _ _
      have hslit (w : ℂ) (hw : w ∈ B) : (w - z) / (p - z) ∈ Complex.slitPlane := Or.inl <| by
        rw [show (w - z) / (p - z) = 1 + (w - p) / (p - z) by field_simp; ring, Complex.add_re, Complex.one_re]
        have h1 : ‖(w - p) / (p - z)‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hpz), ← dist_eq_norm]; exact mem_ball.mp (hball hw)
        linarith [neg_abs_le ((w - p) / (p - z)).re, Complex.abs_re_le_norm ((w - p) / (p - z))]
      set ℓ₁ : ℂ → ℂ := fun w => Complex.log ((w - z) / (p - z)) + Complex.log (p - z)
      have hℓ₁c : ContinuousOn ℓ₁ B := (ContinuousOn.clog (by fun_prop) hslit).add continuousOn_const
      have hℓ₁exp (w : ℂ) (hw : w ∈ B) : Complex.exp (ℓ₁ w) = w - z := by
        simp only [ℓ₁, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw)), Complex.exp_log hpz]; field_simp
      obtain ⟨w₁, hw₁B, hw₁Ω⟩ := mem_closure_iff.mp (frontier_subset_closure hp) B hBo hch.center_mem_box
      have hconst (w : ℂ) (hw : w ∈ Ω ∩ B) :
          (L₀ w - ℓ₁ w) / (2 * π * Complex.I) = (L₀ w₁ - ℓ₁ w₁) / (2 * π * Complex.I) :=
        (isPreconnected_chart_inter hch).constant_of_mapsTo (f := fun w => (L₀ w - ℓ₁ w) / (2 * π * Complex.I))
          (T := range ((↑) : ℤ → ℂ)) (isDiscrete_iff_discreteTopology.mpr inferInstance)
          (((hL₀c.mono inter_subset_left).sub (hℓ₁c.mono inter_subset_right)).div_const _) (fun w hw => by
            obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (L₀ w - ℓ₁ w) = 1 by rw [Complex.exp_sub, hL₀exp w hw.1, hℓ₁exp w hw.2]; exact div_self (sub_ne_zero.mpr fun h => hzΩ (h ▸ hw.1)))
            exact ⟨n, by dsimp only; rw [hn]; field_simp⟩) hw ⟨hw₁Ω, hw₁B⟩
      have hw₁z : w₁ - z ≠ 0 := sub_ne_zero.mpr fun h => hzΩ (h ▸ hw₁Ω)
      refine ⟨B, hBo, hch.center_mem_box, fun w => ℓ₁ w + (L₀ w₁ - ℓ₁ w₁), hℓ₁c.add continuousOn_const, fun w hw => by
        rw [Complex.exp_add, hℓ₁exp w hw, Complex.exp_sub, hL₀exp w₁ hw₁Ω, hℓ₁exp w₁ hw₁B, div_self hw₁z, mul_one], fun w hw => ?_⟩
      have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      linear_combination (div_left_inj' h2).mp (hconst w hw)
    choose! U hUo hpU ℓ hℓc hℓexp hℓeq using hloc
    have hfr {w : ℂ} (h1 : w ∈ closure Ω) (h2 : w ∉ Ω) : w ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨h1, h2⟩
    have hcons {p : ℂ} (hp : p ∈ frontier Ω) {w : ℂ} (hw : w ∈ frontier Ω ∩ U p) : ℓ w w = ℓ p w := by
      set S' := Ω ∩ (U w ∩ U p)
      have hUw : U w ∩ U p ∈ 𝓝 w := ((hUo w hw.1).inter (hUo p hp)).mem_nhds ⟨hpU w hw.1, hw.2⟩
      haveI := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_nhds.mpr fun t ht => by
        obtain ⟨x, hxt, hxΩ⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hw.1) _ (Filter.inter_mem ht hUw); exact ⟨x, hxt.1, hxΩ, hxt.2⟩ : w ∈ closure S')
      exact tendsto_nhds_unique (((((hℓc w hw.1).continuousAt ((hUo w hw.1).mem_nhds (hpU w hw.1))).tendsto).mono_left (nhdsWithin_le_nhds (s := S'))).congr'
        (by filter_upwards [self_mem_nhdsWithin (s := S')] with x hx; rw [← hℓeq w hw.1 ⟨hx.1, hx.2.1⟩, hℓeq p hp ⟨hx.1, hx.2.2⟩]))
        ((((hℓc p hp).continuousAt ((hUo p hp).mem_nhds hw.2)).tendsto).mono_left nhdsWithin_le_nhds)
    set L : ℂ → ℂ := fun w => if w ∈ Ω then L₀ w else ℓ w w
    have hLeq {p : ℂ} (hp : p ∈ frontier Ω) : EqOn L (ℓ p) (closure Ω ∩ U p) := fun w hw => by
      by_cases hwΩ : w ∈ Ω
      · simp only [L, if_pos hwΩ]; exact hℓeq p hp ⟨hwΩ, hw.2⟩
      · simp only [L, if_neg hwΩ]; exact hcons hp ⟨hfr hw.1 hwΩ, hw.2⟩
    have hLc : ContinuousOn L (closure Ω) := fun w hw => by
      by_cases hwΩ : w ∈ Ω
      · exact ((hL₀c.continuousAt (hΩo.mem_nhds hwΩ)).congr (by filter_upwards [hΩo.mem_nhds hwΩ] with x hx; simp [L, hx])).continuousWithinAt
      · have hwf := hfr hw hwΩ
        exact (((hℓc w hwf).continuousAt ((hUo w hwf).mem_nhds (hpU w hwf))).continuousWithinAt).congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hUo w hwf).mem_nhds (hpU w hwf))] with x hx1 hx2; exact hLeq hwf ⟨hx1, hx2⟩)
          (hLeq hwf ⟨hw, hpU w hwf⟩)
    have hLexp (w : ℂ) (hw : w ∈ closure Ω) : Complex.exp (L w) = w - z := by
      by_cases hwΩ : w ∈ Ω
      · simp only [L, if_pos hwΩ]; exact hL₀exp w hwΩ
      · simp only [L, if_neg hwΩ]; exact hℓexp w (hfr hw hwΩ) w (hpU w (hfr hw hwΩ))
    -- Lift `G = L ∘ γ` gives `windingNumber γ z = 0`
    have hzγ : ∀ θ ∈ Icc 0 (2 * π), γ θ ≠ z := fun θ _ h => hz (h ▸ hγcl θ)
    set I : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, deriv γ t / (γ t - z)
    have hIc : ContinuousOn I (Icc 0 (2 * π)) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun t => deriv γ t / (γ t - z)) (a := 0) (b := 2 * π)
        (by rw [uIcc_of_le h2pi.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le h2pi.le).mp (intervalIntegrable_deriv_div hK h2pi.le hzγ))
      rwa [uIcc_of_le h2pi.le] at this
    have hconst := isPreconnected_Icc.constant_of_mapsTo (f := fun θ => (L (γ θ) - I θ - L (γ 0)) / (2 * π * Complex.I))
      (T := range ((↑) : ℤ → ℂ)) (isDiscrete_iff_discreteTopology.mpr inferInstance)
      ((((hLc.comp hK.continuous.continuousOn fun θ _ => hγcl θ).sub hIc).sub continuousOn_const).div_const _)
      (fun θ hθ => by
        have hexp1 : Complex.exp (L (γ θ) - I θ - L (γ 0)) = 1 := by
          rw [sub_eq_add_neg (L (γ θ) - I θ), sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.exp_neg (L (γ 0)), hLexp _ (hγcl θ), hLexp _ (hγcl 0)]
          have h0 : γ 0 - z ≠ 0 := sub_ne_zero.mpr (hzγ 0 ⟨le_rfl, h2pi.le⟩)
          have := exp_neg_integral_mul_eq hK h2pi.le hzγ θ hθ
          field_simp; rw [mul_comm] at this; linear_combination this
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1; exact ⟨n, by dsimp only; rw [hn]; field_simp⟩)
      (⟨h2pi.le, le_rfl⟩ : 2 * π ∈ Icc 0 (2 * π)) (⟨le_rfl, h2pi.le⟩ : (0 : ℝ) ∈ Icc 0 (2 * π))
    simp only [I, intervalIntegral.integral_same, sub_zero, sub_self, zero_div, hclosed, div_eq_zero_iff, mul_eq_zero, Complex.I_ne_zero, or_false] at hconst
    have hI2 : (∫ t in (0 : ℝ)..(2 * π), deriv γ t / (γ t - z)) = 0 := by
      rcases hconst with h | h
      · linear_combination -h
      · exfalso; norm_num [Real.pi_ne_zero] at h
    simp [windingNumber, hI2]
  -- Jump across the boundary loop at `γ 0`
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ : ∃ z₁ ∈ Ω, ∃ z₂, z₂ ∉ closure Ω ∧ windingNumber γ z₁ ≠ windingNumber γ z₂ := by
    set p := γ 0; obtain ⟨c, r, h, K', f, hc, hr, hh, hf, hf0, -, hΩc⟩ := hL.2 p (hfront 0)
    have hc0 : c ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, norm_zero] at hc)
    set γ' : ℝ → ℂ := fun θ => c * (γ θ - p)
    have hK' : LipschitzWith K γ' := LipschitzWith.of_dist_le_mul fun x y => by
      simp only [γ', dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul, sub_sub_sub_cancel_right]; rw [← dist_eq_norm]; exact hK.dist_le_mul x y
    have hper' : Function.Periodic γ' (2 * π) := fun θ => by simp only [γ', hper θ]
    set m := min r h; set η := min (π / 2) (m / (2 * (K + 1)))
    have hm0 : 0 < m := lt_min hr hh; have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hsmall {θ : ℝ} (hθ : θ ∈ Icc (-η) η) : ‖γ' θ‖ < m := by
      have h1 : ‖γ' θ‖ ≤ K * |θ| := by simpa [γ', p, dist_zero_right, Real.dist_eq] using hK'.dist_le_mul θ 0
      exact h1.trans_lt (((mul_le_mul_of_nonneg_left ((abs_le.mpr ⟨hθ.1, hθ.2⟩).trans (min_le_right _ _)) K.coe_nonneg)).trans_lt
        (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [K.coe_nonneg]))
    have hbox {θ : ℝ} (hθ : θ ∈ Icc (-η) η) : |(γ' θ).re| < r ∧ |(γ' θ).im| < h :=
      ⟨(Complex.abs_re_le_norm _).trans_lt ((hsmall hθ).trans_le (min_le_left _ _)),
       (Complex.abs_im_le_norm _).trans_lt ((hsmall hθ).trans_le (min_le_right _ _))⟩
    have hinj' : InjOn γ' (Icc (-η) η) := fun θ₁ h₁ θ₂ h₂ he => by
      have he' : γ θ₁ = γ θ₂ := by simpa using mul_left_cancel₀ hc0 he
      have hmod (θ : ℝ) : γ (toIcoMod h2pi 0 θ) = γ θ := hper.sub_zsmul_eq _
      have hmem (θ : ℝ) : toIcoMod h2pi 0 θ ∈ Ico 0 (2 * π) := by have := toIcoMod_mem_Ico h2pi 0 θ; rwa [zero_add] at this
      obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod h2pi).mp (hinj (hmem θ₁) (hmem θ₂) (by rw [hmod, hmod, he']))
      rw [zsmul_eq_mul] at hn
      have hη2 : η ≤ π / 2 := min_le_left _ _
      have hn1 : (n : ℝ) < 1 := by nlinarith [h₁.1, h₂.2, Real.pi_pos]
      have hn2 : (-1 : ℝ) < n := by nlinarith [h₁.2, h₂.1, Real.pi_pos]
      have hn0 : n = 0 := by
        have := Int.cast_lt.mp (show ((n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by simpa using hn1)
        have := Int.cast_lt.mp (show ((-1 : ℤ) : ℝ) < ((n : ℤ) : ℝ) by simpa using hn2); omega
      simp [hn0] at hn; linarith
    obtain ⟨σ', hσ', hlim⟩ := windingNumber_jump hK' hper' hη0 ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
      (by simp [γ', p]) (fun θ hθ => chart_frontier_graph hΩo hf hΩc (hfront θ) (hbox hθ).1 (hbox hθ).2) hinj'
      (fun θ hθ h0 => by
        have hγθ : γ θ = γ 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc0)
        linarith [hinj ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨le_rfl, h2pi⟩ hγθ, hθ.1])
    have hσ0 : σ' ≠ 0 := by rcases hσ' with h1 | h1 <;> simp [h1]
    obtain ⟨s, hsne, hs⟩ := ((hlim.eventually (isOpen_ne.mem_nhds hσ0)).and (Ioo_mem_nhdsGT hh)).exists
    rw [windingNumber_affine γ hc0, windingNumber_affine γ hc0] at hsne
    have hcz (x : ℂ) : c * (p + c⁻¹ * x - p) = x := by field_simp; ring
    exact ⟨_, (hΩc _ (by rw [hcz]; simpa using hr) (by rw [hcz]; simpa [abs_of_pos hs.1] using hs.2)).mpr (by rw [hcz]; simpa [hf0] using hs.1),
      _, chart_notMem_closure hf hΩc (by rw [hcz]; simpa using hr) (by rw [hcz]; simpa [abs_of_pos hs.1] using hs.2) (by rw [hcz]; simpa [hf0] using hs.1), sub_ne_zero.mp hsne⟩
  -- A disc around `q ∉ S` connects `Ω` to `(closure Ω)ᶜ`, contradiction
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isCompact_Icc.image hK.continuous).isClosed.isOpen_compl q hqS
  obtain ⟨a, haΩ, haB⟩ := mem_closure_iff.mp (frontier_subset_closure hqf) ε hε
  obtain ⟨b, hbΩ, hbB⟩ := mem_closure_iff.mp (by obtain ⟨V, B, -, hqV, -, hB, -, hcl⟩ := exists_exterior_box hL hqf; exact closure_mono hB (hcl q ⟨hqf, hqV⟩)) ε hε
  have hab := windingNumber_const_of_isPreconnected hK hclosed (convex_ball q ε).isPreconnected
    (disjoint_left.mpr fun x hx hxS => hball hx hxS) (by rw [mem_ball, dist_comm]; exact haB) (by rw [mem_ball, dist_comm]; exact hbB)
  have ha1 := windingNumber_const_of_isPreconnected hK hclosed hL.1.2.isPreconnected
    (disjoint_left.mpr fun x hx hxS => (hΩo.frontier_eq ▸ hsub hxS).2 hx) hz₁ haΩ
  exact hne (by rw [ha1, hab, hzero b hbΩ, hzero z₂ hz₂])

end PolyaNeumann
