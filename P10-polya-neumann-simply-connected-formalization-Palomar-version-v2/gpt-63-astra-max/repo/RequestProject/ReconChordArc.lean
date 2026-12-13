module

public import RequestProject.NeumannSobolev
public import RequestProject.BoundaryLoop
public import RequestProject.ArcLength

/-!
# Local inverse and positive projection

In a chart, one of the two signs of the abscissa increases. The cone
condition on its forward differences gives a lower bound on its speed.
Integrating also gives the Lipschitz estimate for the local inverse.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Metric Topology
open scoped Real
local notation "L" => (2 * π)

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

lemma chart_projection (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ)
    (p : ℂ) (hp : p ∈ frontier Ω) : ∃ V ∈ 𝓝 p, ∃ c : ℂ,
      (∀ᵐ t, γ t ∈ V → 1 ≤ (c * deriv γ t).re) ∧
      ∃ U : Set ℝ, frontier Ω ∩ V ⊆ γ '' U ∧
        ∀ s ∈ U, ∀ t ∈ U, dist s t ≤ ‖c‖ * dist (γ s) (γ t) := by
  obtain ⟨Kγ,hK⟩ := hγ.lipschitz
  obtain ⟨d,hd,hs⟩ := hγ.speed
  obtain ⟨c,r,h,K,f,hch⟩ := hL.exists_chart hp
  rw [← hγ.image] at hp
  obtain ⟨x,-,rfl⟩ := hp
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem
    (hK.continuous.continuousAt.preimage_mem_nhds ((isOpen_chartBox (γ x) c r h).mem_nhds
      ⟨by simp [hch.2.1], by simp [hch.2.2.1]⟩))
    (Ioo_mem_nhds (sub_lt_self x Real.pi_pos) (lt_add_of_pos_right x Real.pi_pos)))
  let U := Ioo a b
  let V := (γ '' (Icc (x-π) (x+π) \ U))ᶜ
  have hv : V ∈ 𝓝 (γ x) := by
    refine ((isCompact_Icc.diff isOpen_Ioo).image hK.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t,⟨⟨h1,h2⟩,ht⟩,he⟩
    exact ht ((local_inj hγ.periodic hγ.injOn (by rw [abs_lt]; constructor <;>
      linarith [Real.pi_pos]) he).symm ▸ (show x ∈ U from ⟨ha,hb⟩))
  have hr (t) (ht : γ t ∈ V) : ∃ s ∈ U, γ s = γ t := by
    have h := toIcoMod_mem_Ico Real.two_pi_pos (x-π) t
    have he : γ (toIcoMod Real.two_pi_pos (x-π) t) = γ t := hγ.periodic.sub_zsmul_eq _
    exact ⟨_,by_contra fun hn => ht ⟨_,⟨⟨h.1,by linarith [h.2]⟩,hn⟩,he⟩,he⟩
  let X s := (c * (γ s - γ x)).re
  have hi : InjOn X U := fun s h1 t h2 h => local_inj hγ.periodic hγ.injOn
    (by rw [abs_lt]; constructor <;> linarith [(hsub h1).2.1,(hsub h1).2.2,(hsub h2).2.1,(hsub h2).2.2])
    (eq_of_frontier_of_re_eq hL.1.1 hch (hγ.mem_frontier s) (hγ.mem_frontier t)
      (hsub h1).1 (hsub h2).1 h)
  have hc : Continuous X := by have := hK.continuous; unfold X; fun_prop
  obtain ⟨w,hw⟩ : ∃ w : ℂ, ∀ s ∈ U, ∀ t ∈ U, s < t → ‖γ t-γ s‖ ≤ (w * (γ t-γ s)).re := by
    have hn s (hs : s ∈ U) t (ht : t ∈ U) := norm_sub_le_of_frontier hL.1.1 hch
      (hγ.mem_frontier t) (hγ.mem_frontier s) (hsub ht).1 (hsub hs).1
    rcases hc.continuousOn.strictMonoOn_of_injOn_Ioo (lt_trans ha hb) hi with h|h
    · refine ⟨(1+(K:ℝ) : ℝ)*c, fun s hs t ht hst => (hn s hs t ht).trans_eq ?_⟩
      rw [abs_of_pos (sub_pos.mpr (h hs ht hst)), mul_assoc, Complex.re_ofReal_mul]
      simp only [X,mul_sub,Complex.sub_re]; ring
    · refine ⟨-(1+(K:ℝ) : ℝ)*c, fun s hs t ht hst => (hn s hs t ht).trans_eq ?_⟩
      rw [abs_of_neg (sub_neg.mpr (h hs ht hst)), mul_assoc,neg_mul,Complex.neg_re, Complex.re_ofReal_mul]
      simp only [X,mul_sub,Complex.sub_re]; ring
  let z := (d⁻¹:ℝ) * w
  have hz (s) (hs : s ∈ U) (hsp : d ≤ ‖deriv γ s‖) : 1 ≤ (z * deriv γ s).re := by
    have hD := differentiableAt_of_deriv_ne_zero (norm_pos_iff.mp (hd.trans_le hsp))
    have hlim : Tendsto (fun t : ℝ => s+t) (𝓝[>] 0) (𝓝 s) := by
      simpa using ((continuous_const_add s).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    unfold z
    rw [mul_assoc,Complex.re_ofReal_mul,le_inv_mul_iff₀ hd,mul_one]
    refine hsp.trans ((isClosed_le continuous_norm (Complex.continuous_re.comp
      (continuous_const.mul continuous_id))).mem_of_tendsto hD.hasDerivAt.tendsto_slope_zero_right ?_)
    filter_upwards [hlim (isOpen_Ioo.mem_nhds hs), self_mem_nhdsWithin] with t ht ht0
    change 0 < t at ht0
    change ‖t⁻¹ • (γ (s+t) - γ s)‖ ≤ (w * (t⁻¹ • (γ (s+t)-γ s))).re
    rw [norm_smul,Real.norm_of_nonneg (by positivity),Complex.real_smul,mul_left_comm,Complex.re_ofReal_mul]
    gcongr
    exact hw s hs _ ht (lt_add_of_pos_right _ ht0)
  refine ⟨V,hv,z,hs.mono fun t h ht => ?_,U,?_,fun s hs' t ht => ?_⟩
  · obtain ⟨s,hs,he⟩ := hr _ ht
    obtain ⟨n,hn⟩ := same_mod hγ.periodic hγ.injOn he
    have hder : deriv γ s = deriv γ t := by
      rw [show s = t-n • L by rw [← hn,sub_sub_cancel], (deriv_periodic hγ.periodic).sub_zsmul_eq]
    rw [← hder] at h ⊢
    exact hz _ hs h
  · rw [← hγ.image]
    rintro _ ⟨⟨t,-,rfl⟩,ht⟩; exact hr t ht
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm (γ s)]; exact this _ ht _ hs' (le_of_not_ge hst)
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst),dist_comm (γ s),dist_eq_norm,← norm_mul]
  refine le_trans ?_ (Complex.re_le_norm _)
  have hi := (intervalIntegrable_of_bounded (measurable_deriv γ).aestronglyMeasurable
    (norm_deriv_le_of_lipschitzWith hK) s t).const_mul z
  have hi' : IntervalIntegrable (fun r => Complex.reCLM (z * deriv γ r)) volume s t :=
    ⟨Complex.reCLM.integrable_comp hi.1,Complex.reCLM.integrable_comp hi.2⟩
  have hh := intervalIntegral.integral_mono_ae_restrict hst
    (intervalIntegrable_const (c := (1:ℝ))) hi' (by
      filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem measurableSet_Icc] with u hu hu'
      exact hz u ⟨hs'.1.trans_le hu'.1, hu'.2.trans_lt ht.2⟩ hu)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one, Complex.reCLM.intervalIntegral_comp_comm hi,
    intervalIntegral.integral_const_mul,integral_deriv_of_lipschitz hK] at hh
  exact hh

theorem exists_lipschitz_extension_of_trace (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {f : ℝ → ℂ} {K : NNReal} (hf : LipschitzOnWith K f (Icc 0 L))
    (he : f L = f 0) : ∃ V : ℂ → ℂ, (∃ C, LipschitzWith C V) ∧ HasCompactSupport V ∧
      ∀ t ∈ Icc 0 L, V (γ t) = f t := by
  obtain ⟨g,hg,hp,hf'⟩ := periodic_extension hf he
  let F := g ∘ Function.invFun γ
  have heq (t) : F (γ t) = g t := by
    obtain ⟨n,hn⟩ := same_mod hγ.periodic hγ.injOn (Function.invFun_eq (f := γ) (b := γ t) ⟨t,rfl⟩)
    unfold F Function.comp
    rw [show Function.invFun γ (γ t) = t - n • L by rw [← hn,sub_sub_cancel],hp.sub_zsmul_eq]
  have hl : LocallyLipschitzOn (frontier Ω) F := by
    intro p h
    obtain ⟨V,hV,c,-,U,hm,hd⟩ := chart_projection hL hγ _ h
    refine ⟨K * ‖c‖₊,frontier Ω ∩ V, inter_mem_nhdsWithin _ hV,
      LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
    obtain ⟨s,hs,rfl⟩ := hm hz
    obtain ⟨t,ht,rfl⟩ := hm hw
    rw [heq,heq,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd s hs t ht) K.coe_nonneg)
  obtain ⟨_,h⟩ := hl.exists_lipschitzOnWith_of_compact (frontier_isCompact hb)
  obtain ⟨G,hG,hF⟩ := h.extend_finite_dimension
  obtain ⟨p,hp⟩ := smooth_cut hb (φ := id) contDiff_id
  obtain ⟨q,hq⟩ := smooth_cut hb (φ := fun _ => G 0) contDiff_const
  refine ⟨fun z => G (p z) - G 0 + q z,
    ⟨_,((hG.comp p.property.lipschitz.choose_spec).sub (LipschitzWith.const _)).add q.property.lipschitz.choose_spec⟩,
    (p.property.2.1.comp_left (g := fun z => G z - G 0) (sub_self _)).add q.property.2.1,
    fun t ht => ?_⟩
  have h := frontier_subset_closure (hγ.mem_frontier t)
  simp only [(hp _ h).eq_of_nhds,id,(hq _ h).eq_of_nhds,sub_add_cancel,← hF (hγ.mem_frontier t),heq,hf' ht]

end PolyaNeumann
end
