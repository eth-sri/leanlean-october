module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import RequestProject.WindingJump
public import RequestProject.BoundaryLoop
public import Mathlib.Topology.ExtendFrom
public import RequestProject.ExteriorConnected

/-!
# Orientation and coverage of the boundary

The logarithm on the simply connected domain extends locally across each
boundary graph. The boundary loop thus has index zero at every exterior
point. By the jump formula its constant index in the domain is ±1. These
distinct values force the loop to visit the whole frontier.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- Each exterior point gives a continuous logarithm all the way up to the boundary. -/
theorem exists_log_closure {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω)
    {z : ℂ} (hz : z ∉ closure Ω) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closure Ω) ∧ ∀ w ∈ closure Ω, Complex.exp (L w) = w - z := by
  classical
  have hΩo := hL.1.1
  have hzΩ : z ∉ Ω := fun h => hz (subset_closure h)
  obtain ⟨w₀, hw₀⟩ := hL.1.2.nonempty
  have hw₀z : w₀ - z ≠ 0 := sub_ne_zero.mpr fun h => hzΩ (h ▸ hw₀)
  -- a continuous logarithm on `Ω`, by lifting through `exp`
  set fΩ : C(Ω, ℂ) := ⟨fun w => (w : ℂ) - z, by fun_prop⟩ with hfΩ
  have hne : ∀ a : Ω, fΩ a ∈ ({0}ᶜ : Set ℂ) := fun a => by
    simp only [hfΩ, ContinuousMap.coe_mk, mem_compl_iff, mem_singleton_iff]
    exact sub_ne_zero.mpr fun h => hzΩ (h ▸ a.2)
  have : LocallyPathConnectedSpace Ω := hL.1.1.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts fΩ
    (a₀ := ⟨w₀, hw₀⟩) (e₀ := Complex.log (w₀ - z)) (by simp [hfΩ, Complex.exp_log hw₀z]) hne
  set L₀ : ℂ → ℂ := fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0 with hL₀
  have hL₀exp : ∀ w ∈ Ω, Complex.exp (L₀ w) = w - z := fun w hw => by
    simp only [hL₀, dite_eq_left hw]
    exact congrFun hF ⟨w, hw⟩
  have hL₀c : ContinuousOn L₀ Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Ω.domRestrict L₀ = F := funext fun a => by simp [Set.domRestrict_apply, hL₀, a.2]
    rw [this]; exact F.continuous
  have hc : ContinuousOn (extendFrom Ω L₀) (closure Ω) := by
    refine continuousOn_extendFrom Subset.rfl ?_
    intro p hp
    by_cases hw : p ∈ Ω
    · exact ⟨_,hL₀c p hw⟩
    have hn : p - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
    let R w := (w-z)/(p-z)
    have hR : Continuous R := by unfold R; fun_prop
    have hs : R ⁻¹' Complex.slitPlane ∈ 𝓝 p := hR.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by simp [R,div_self hn]))
    obtain ⟨V,hV,hs',hpre,-⟩ := small_box hL ((hΩo.frontier_eq).symm ▸ (show p ∈ closure Ω \ Ω from ⟨hp,hw⟩)) hs
    let G w := Complex.log (R w) + Complex.log (p-z)
    have hG : ContinuousOn G V := (hR.continuousOn.clog (fun _ h => hs' h)).add continuousOn_const
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hp _ hV
    have he w (hw : w ∈ Ω ∩ V) : Complex.exp (L₀ w - G w) = 1 := by
      have hn' : w-z ≠ 0 := sub_ne_zero.mpr fun h => hzΩ (h ▸ hw.1)
      rw [Complex.exp_sub,hL₀exp _ hw.1]
      unfold G R
      rw [Complex.exp_add,Complex.exp_log (div_ne_zero hn' hn),Complex.exp_log hn,
        div_mul_cancel₀ _ hn, div_self hn']
    refine ⟨_,((hG.continuousAt hV).tendsto.mono_left (nhdsWithin_le_nhds (s := Ω))).add_const
      (L₀ q - G q) |>.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hV] with w hw hw'
    have h := constant_exp hpre ((hL₀c.mono inter_subset_left).sub (hG.mono inter_subset_right))
      he ⟨hw,hw'⟩ ⟨hq',hq⟩
    simp only [Pi.sub_apply] at h
    linear_combination -h
  refine ⟨_,hc,?_⟩
  exact Set.EqOn.of_subset_closure (fun w hw => by rw [extendFrom_extends hL₀c _ hw,hL₀exp _ hw])
    (Complex.continuous_exp.comp_continuousOn hc) (continuous_id.sub continuous_const).continuousOn
    subset_closure Subset.rfl

private lemma index_sign {Ω : Set ℂ} (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hper : Function.Periodic γ (2 * π))
    (hinj : InjOn γ (Ico 0 (2 * π))) (hsub : γ '' Icc 0 (2 * π) ⊆ frontier Ω)
    {σ : ℂ} (hin : ∀ z ∈ Ω, windingNumber γ z = σ)
    (hout : ∀ z, z ∉ closure Ω → windingNumber γ z = 0) : σ = 1 ∨ σ = -1 := by
  have hpi : 0 < π := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hΩo : IsOpen Ω := hL.1.1
  have hfront : ∀ θ, γ θ ∈ frontier Ω := fun θ => hsub (mem_image_Icc_of_periodic hper θ)
  set p := γ 0 with hpdef
  obtain ⟨c,r,h,K',f,H⟩ := hL.exists_chart (hfront 0)
  have hc := H.1
  have hc0 := norm_pos_iff.mp (hc.symm ▸ zero_lt_one)
  set γ' : ℝ → ℂ := fun θ => c * (γ θ - p) with hγ'
  have hK' : LipschitzWith K γ' := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [hγ', dist_eq_norm, ← mul_sub, norm_mul, hc, one_mul, sub_sub_sub_cancel_right]
    rw [← dist_eq_norm]
    exact hK.dist_le_mul x y
  have hper' : Function.Periodic γ' (2 * π) := fun θ => by simp only [hγ', hper θ]
  have h0' : γ' 0 = 0 := by simp [hγ', hpdef]
  obtain ⟨η,hη,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
    (hK.continuous.continuousAt.preimage_mem_nhds ((isOpen_chartBox _ _ _ _).mem_nhds H.center))
    (Iio_mem_nhds Real.pi_pos))
  rw [Real.closedBall_eq_Icc,zero_add,zero_sub] at hb
  have hηπ : η < π := (hb (right_mem_Icc.mpr (by linarith))).2
  have hi : InjOn (fun t => (γ' t).re) (Icc (-η) η) := by
    intro s hs t ht he
    exact local_inj hper hinj (by rw [abs_sub_lt_iff]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])
      (eq_of_frontier_of_re_eq hΩo H (hfront s) (hfront t) (hb hs).1 (hb ht).1 he)
  have hfar t (ht : t ∈ Icc η (-η + 2*π)) : γ' t ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc0)
    have := hinj ⟨by linarith [ht.1],by linarith [ht.2]⟩ ⟨le_rfl,h2pi⟩ h
    linarith [ht.1]
  obtain ⟨σ', hσ', hlim⟩ := windingNumber_jump hK' hper' hη hηπ h0' hi hfar
  have hcz : ∀ x : ℂ, c * (p + c⁻¹ * x - p) = x := fun x => by field_simp; ring
  suffices σ' = σ by rwa [←this]
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT H.2.2.1] with s hs
  have hv (x : ℂ) (hx : x.re = 0) (hy : |x.im| < h) :
      p + c⁻¹ * x ∈ chartBox p c r h := by
    unfold chartBox; rw [mem_ofPred,hcz,hx,abs_zero]; exact ⟨H.2.1,hy⟩
  have hpos : p + c⁻¹ * ((s : ℂ) * Complex.I) ∈ Ω := by
    apply (H.inside (hv _ (by simp) (by simpa [abs_of_pos hs.1] using hs.2))).mpr
    change 0 < (c * (_-p)).im - f (c * (_-p)).re
    rw [hcz]; simpa [H.2.2.2.2.1] using hs.1
  have hneg : p + c⁻¹ * (-((s : ℂ) * Complex.I)) ∉ closure Ω := by
    apply (H.outside (hv _ (by simp) (by simpa [abs_of_pos hs.1] using hs.2))).mpr
    change (c * (_-p)).im - f (c * (_-p)).re < 0
    rw [hcz]; simpa [H.2.2.2.2.1] using hs.1
  unfold γ'
  rw [windingNumber_affine γ hc0,windingNumber_affine γ hc0,hin _ hpos,hout _ hneg,sub_zero]

theorem exists_boundaryParam {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hsc : SimplyConnectedSpace Ω) : ∃ g, IsBoundaryParam Ω g := by
  obtain ⟨γ, ⟨K,hK⟩,hp,hi,hsub,hs⟩ := exists_jordanLoop_frontier hb hL
  have hγcl : ∀ θ, γ θ ∈ closure Ω := fun θ =>
    frontier_subset_closure (hsub (mem_image_Icc_of_periodic hp θ))
  have hzero : ∀ z, z ∉ closure Ω → windingNumber γ z = 0 := fun z hz => by
    obtain ⟨G, hc, he⟩ := exists_log_closure hL hsc hz
    rw [windingNumber,integral_log_branch hK Real.two_pi_pos.le (g := G ∘ γ) (z := z)
      (fun θ _ h => hz (h ▸ hγcl θ)) (hc.comp hK.continuous.continuousOn fun θ _ => hγcl θ)
      (fun θ _ => by simp only [Function.comp_apply, Complex.exp_sub,he _ (hγcl _)]),
      Function.comp_apply, hp.eq]; simp
  have hΩS : Disjoint Ω (γ '' Icc 0 (2 * π)) := by
    apply Disjoint.mono_right hsub
    rw [disjoint_iff_inter_eq_empty]; exact hL.1.1.inter_frontier_eq
  obtain ⟨z,hz⟩ := hL.1.2.nonempty
  have hin : ∀ w ∈ Ω, windingNumber γ w = windingNumber γ z := fun w hw => windingNumber_const_of_isPreconnected hK hp.eq hL.1.2.isPreconnected hΩS hw hz
  have hσ := index_sign hL hK hp hi hsub hin hzero
  refine orient_loop hK hp hi ?_ hs hσ hin hzero
  apply subset_antisymm hsub
  intro q hqf
  by_contra hqS
  let S := γ '' Icc 0 (2 * π)
  have hSc : IsClosed S := (isCompact_Icc.image hK.continuous).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSc.isOpen_compl q hqS
  have hdisj : Disjoint (ball q ε) S := disjoint_left.mpr fun x hx hxS => hball hx hxS
  obtain ⟨a, haΩ, haB⟩ := mem_closure_iff.mp (frontier_subset_closure hqf) ε hε
  obtain ⟨b, hbΩ, hbB⟩ := mem_closure_iff.mp (mem_closure_compl_closure hL hqf) ε hε
  have hab : windingNumber γ a = windingNumber γ b :=
    windingNumber_const_of_isPreconnected hK hp.eq (convex_ball q ε).isPreconnected hdisj
      (by rw [mem_ball, dist_comm]; exact haB) (by rw [mem_ball, dist_comm]; exact hbB)
  rw [hin a haΩ, hzero b hbΩ] at hab
  simp [hab] at hσ

end PolyaNeumann
end
