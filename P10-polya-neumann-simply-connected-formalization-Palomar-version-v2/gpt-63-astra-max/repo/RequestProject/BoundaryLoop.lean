module

public import RequestProject.BoundaryWalk

/-!
# Periodic parametrization

Close the simple arc, rescaling time just once. Its lower speed bound
follows from the one-sided increment bound on the chart pieces.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Metric Topology
open scoped Real

local notation "L" => (2 * π)

lemma reduce_period {g : ℝ → ℂ} (hp : Function.Periodic g L) (x : ℝ) :
    ∃ s ∈ Ico 0 L, ∀ t, g (x+t) = g (s+t) := by
  refine ⟨toIcoMod Real.two_pi_pos 0 x, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x,
    fun t => by rw [toIcoMod,sub_add_eq_add_sub,hp.sub_zsmul_eq]⟩

theorem periodic_extension {g : ℝ → ℂ} {K : NNReal} (hg : LipschitzOnWith K g (Icc 0 L))
    (he : g L = g 0) : ∃ G, LipschitzWith K G ∧ Function.Periodic G L ∧ EqOn G g (Icc 0 L) := by
  let G x := g (toIcoMod Real.two_pi_pos 0 x)
  have hp : Function.Periodic G L := fun x => by simp only [G,toIcoMod_add_right]
  have h : EqOn G g (Icc 0 L) := by
    have hi : EqOn G g (Ico 0 L) := fun x hx => congrArg g
      ((toIcoMod_eq_self _).mpr (by simpa using hx))
    intro x hx
    rcases hx.2.eq_or_lt with rfl|hl
    · rw [hp.eq,he,hi (left_mem_Ico.mpr Real.two_pi_pos)]
    exact hi ⟨hx.1,hl⟩
  refine ⟨G,LipschitzWith.of_dist_le_mul fun x y => ?_,hp,h⟩
  have hi : LipschitzOnWith K G (Icc 0 L) := fun x hx y hy => by rw [h hx, h hy]; exact hg hx hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm,dist_comm x]; exact this y x (le_of_not_ge hxy)
  obtain ⟨s,hs,he⟩ := reduce_period hp x
  have hs' := Ico_subset_Icc_self hs
  have hx : G x = G s := by simpa using he 0
  let t := s + (y-x)
  have hy : G y = G t := by simpa [t] using he (y-x)
  rw [hx,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)]
  by_cases hbig : L ≤ y-x
  · obtain ⟨u,hu,he'⟩ := reduce_period hp y
    rw [show G y = G u by simpa using he' 0]
    refine (hi.dist_le_mul _ hs' _ (Ico_subset_Icc_self hu)).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [Real.dist_eq,abs_le]; constructor <;> linarith [hs.1,hs.2,hu.1,hu.2]
  rw [hy]
  rcases le_total t L with ht|ht
  · refine (hi.dist_le_mul _ hs' _ ⟨by unfold t; linarith [hs.1],ht⟩).trans_eq ?_
    rw [Real.dist_eq, abs_of_nonpos (by unfold t; linarith)]; unfold t; ring
  have ht' : t-L ∈ Icc 0 L := ⟨sub_nonneg.mpr ht, by unfold t; linarith [hs.2]⟩
  rw [← hp.sub_eq (x := t)]
  have h2 := hi.dist_le_mul 0 (left_mem_Icc.mpr Real.two_pi_pos.le) _ ht'
  rw [← hp.eq] at h2
  refine (dist_triangle _ (G L) _).trans ((add_le_add
    (hi.dist_le_mul _ hs' L (right_mem_Icc.mpr Real.two_pi_pos.le))
    h2).trans_eq ?_)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2.le),abs_of_nonpos (by linarith [ht'.1])]
  unfold t; ring

theorem exists_jordanLoop_frontier {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) :
    ∃ γ : ℝ → ℂ, (∃ K, LipschitzWith K γ) ∧ Function.Periodic γ L ∧
      InjOn γ (Ico 0 L) ∧ γ '' Icc 0 L ⊆ frontier Ω ∧ ∃ c > 0, ∀ᵐ t, c ≤ ‖deriv γ t‖ := by
  obtain ⟨g,d,a,b,⟨-,⟨K,hK⟩,hf,hs⟩,ha,hab,hd,he,hi⟩ := simple_arc hb hL
  let c := (b-a)/L
  have hc : 0 < c := by unfold c; positivity
  let s (t : ℝ) := a + c*t
  have hm : StrictMono s := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hc) _
  have h0 : s 0 = a := by simp [s]
  have h1 : s L = b := by unfold s c; rw [div_mul_cancel₀ _ Real.two_pi_pos.ne']; ring
  have hs' : LipschitzWith (⟨c,hc.le⟩ : NNReal) s := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [s,dist_add_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]; exact le_rfl
  obtain ⟨γ,hγ,hp,h⟩ := periodic_extension (hK.comp hs').lipschitzOnWith
    (by simp [Function.comp_apply,h1,h0,he])
  have hsi : MapsTo s (Ico 0 L) (Ico a b) := fun _ ht =>
    ⟨h0 ▸ hm.monotone ht.1,h1 ▸ hm ht.2⟩
  refine ⟨γ,⟨_,hγ⟩,hp, (hi.comp hm.injective.injOn hsi).congr (h.mono Ico_subset_Icc_self).symm,
    ?_,c,hc,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    rw [h ht]
    exact hf ⟨ha.trans (h0 ▸ hm.monotone ht.1), le_trans (h1 ▸ hm.monotone ht.2) hd⟩
  filter_upwards [hγ.ae_differentiableAt] with x hx
  obtain ⟨t,ht,et⟩ := reduce_period hp x
  obtain ⟨ht0,ht1⟩ := hsi ht
  have htend : Tendsto (fun y => c * y) (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (continuous_const_mul c |>.tendsto (0:ℝ))),
      eventually_of_mem self_mem_nhdsWithin fun _ hy => mul_pos hc hy⟩
  apply ge_of_tendsto hx.hasDerivAt.tendsto_slope_zero_right.norm
  filter_upwards [htend.eventually (hs _ ⟨ha.trans ht0,ht1.trans_le hd⟩),
    Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with y hy hY
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY.1, le_inv_mul_iff₀ hY.1,
    et,show γ x = γ t by simpa using et 0,h ⟨by linarith [hY.1,ht.1],by linarith [hY.2]⟩,
    h (Ico_subset_Icc_self ht),← dist_eq_norm,mul_comm y,Function.comp_apply,
    show s (t+y) = s t + c*y by unfold s; ring]
  exact hy

end PolyaNeumann
end
