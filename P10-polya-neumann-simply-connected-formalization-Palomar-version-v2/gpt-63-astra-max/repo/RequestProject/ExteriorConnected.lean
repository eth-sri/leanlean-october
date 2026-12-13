module

public import RequestProject.BoundaryChart

/-! # Connectedness on the two sides of the boundary

A separation of the exterior would induce a separation of its frontier:
use the closures of the two pieces. They cannot meet on the frontier since
there are arbitrarily small charts with connected exterior part.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open Set Metric Topology Filter
variable {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) {p : ℂ}
include hL

lemma mem_closure_compl_closure (hp : p ∈ frontier Ω) : p ∈ closure (closure Ω)ᶜ := by
  obtain ⟨_,_,_,_,_,H⟩ := hL.exists_chart hp
  rw [IsChartAt.close (T := (Prod.snd ∘ H.flat) ⁻¹' Iio 0) (fun _ h => H.outside h) H.center,
    ← (isOpenMap_snd.comp H.flat.isOpenMap).preimage_closure_eq_closure_preimage (by fun_prop),closure_Iio]
  exact le_of_not_gt fun h => (hL.1.1.frontier_eq ▸ hp : p ∈ closure Ω \ Ω).2 ((H.inside H.center).mpr h)

lemma small_box (hp : p ∈ frontier Ω) {U} (hu : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (Ω ∩ V) ∧ IsPreconnected ((closure Ω)ᶜ ∩ V) := by
  obtain ⟨c,r,h,_,_,H⟩ := hL.exists_chart hp
  let g := H.flat
  have hc := g.symm.continuous.tendsto (g p)
  rw [g.symm_apply_apply] at hc
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp (hc
    (inter_mem ((isOpen_chartBox _ _ _ _).mem_nhds H.center) hu))
  let B := ball (g p) δ
  let V := g ⁻¹' B
  have hv : V ⊆ chartBox p c r h ∩ U := fun x hx => by
    simpa only [mem_preimage,g.symm_apply_apply] using hs (show g x ∈ B from hx)
  have hl : IsLinearMap ℝ (Prod.snd : ℝ × ℝ → ℝ) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨V,g.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hd),
    hv.trans inter_subset_right,?_,?_⟩
  · have he : Ω ∩ V = g ⁻¹' ({w | 0 < w.2} ∩ B) :=
      Set.ext fun x => and_congr_left fun hx => H.inside (hv hx).1
    rw [he,g.isPreconnected_preimage]
    exact ((convex_halfSpace_gt hl _).inter (convex_ball _ _)).isPreconnected
  · have he : (closure Ω)ᶜ ∩ V = g ⁻¹' ({w | w.2 < 0} ∩ B) :=
      Set.ext fun x => and_congr_left fun hx => H.outside (hv hx).1
    rw [he,g.isPreconnected_preimage]
    exact ((convex_halfSpace_lt hl _).inter (convex_ball _ _)).isPreconnected

theorem isPreconnected_compl_closure_of_frontier (hf : IsPreconnected (frontier Ω)) :
    IsPreconnected (closure Ω)ᶜ := by
  let D := (closure Ω)ᶜ
  have ho : IsOpen D := isClosed_closure.isOpen_compl
  intro u v hu hv hcov h1 h2
  by_contra h
  have touches (s t : Set ℂ) (hs : IsOpen s) (ht : IsOpen t) (hc : D ⊆ s ∪ t)
      (hne : (D ∩ s).Nonempty) (hn : ¬(D ∩ (s ∩ t)).Nonempty) :
      (frontier Ω ∩ closure (D ∩ s)).Nonempty := by
    obtain ⟨a,ha⟩ := hL.1.2.nonempty
    obtain ⟨p,hp⟩ := (nonempty_frontier_iff (s := D ∩ s)).mpr
      ⟨hne,fun e => (show a ∈ D ∩ s from e.symm ▸ mem_univ a).1 (subset_closure ha)⟩
    rw [(ho.inter hs).frontier_eq] at hp
    rw [hL.1.1.frontier_eq]
    refine ⟨p,⟨by_contra fun hd => ?_,fun hm => ?_⟩,hp.1⟩
    · obtain hp'|hp' := hc hd
      · exact hp.2 ⟨hd,hp'⟩
      obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hp.1 _ ht hp'
      exact hn ⟨x,hx'.1,hx'.2,hx⟩
    · obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hp.1 _ hL.1.1 hm
      exact hx'.1 (subset_closure hx)
  obtain ⟨p,hp,hpu,hpv⟩ := isPreconnected_closed_iff.mp hf _ _ isClosed_closure isClosed_closure
    (show frontier Ω ⊆ closure (D ∩ u) ∪ closure (D ∩ v) by
      rw [← closure_union,← inter_union_distrib_left,inter_eq_left.mpr hcov]
      exact fun _ hp => mem_closure_compl_closure hL hp)
    (touches u v hu hv hcov h1 h) (touches v u hv hu (union_comm u v ▸ hcov) h2 (inter_comm u v ▸ h))
  obtain ⟨V,hV,-,-,hpre⟩ := small_box hL hp univ_mem
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff_nhds.mp hpu V hV
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hpv V hV
  obtain ⟨z,hz,hz'⟩ := hpre u v hu hv (inter_subset_left.trans hcov)
    ⟨x,⟨hx'.1,hx⟩,hx'.2⟩ ⟨y,⟨hy'.1,hy⟩,hy'.2⟩
  exact h ⟨z,hz.1,hz'⟩

end PolyaNeumann
