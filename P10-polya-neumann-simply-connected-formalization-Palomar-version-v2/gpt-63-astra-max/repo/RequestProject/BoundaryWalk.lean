module

public import RequestProject.BoundaryChart

/-!
# A simple boundary loop by a finite maximality argument

Cover the boundary by finitely many open chart arcs, marking their endpoints.
Take a simple path in the boundary visiting a maximal subset of the marks.
In a chart about its tip continue in the direction opposite to its incoming
tail until reaching the end of the chart arc. An intersection with the old
path is inevitable (otherwise we have added a mark), and the first such
intersection gives the desired loop. In particular no consistent orientation
of overlapping charts, or uniform bounds for them, are needed.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Metric Topology

variable {Ω : Set ℂ} {g : ℝ → ℂ} {b : ℝ}

def Travels (Ω : Set ℂ) (g : ℝ → ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ (∃ K, LipschitzWith K g) ∧ MapsTo g (Icc 0 b) (frontier Ω) ∧
    ∀ s ∈ Ico 0 b, ∀ᶠ t in 𝓝[>] 0, t ≤ dist (g (s+t)) (g s)

private lemma outgoing (hΩ : IsOpen Ω) (hg : Travels Ω g b) (hi : InjOn g (Icc 0 b))
    {p c : ℂ} {r h : ℝ} {K : NNReal} {f : ℝ → ℝ}
    (hc : IsChartAt Ω p c r h K f) (hb : g b ∈ chartBox p c (r/2) h) :
    ∃ a < b, ∃ d > b, ∃ u : ℝ → ℂ, (∃ M, LipschitzWith M u) ∧
      (∀ x y, dist x y ≤ dist (u x) (u y)) ∧ u b = g b ∧
      MapsTo u (Icc b d) (frontier Ω) ∧ u d ∈ ({chartPt p c f (r/2),chartPt p c f (-(r/2))} : Set ℂ) ∧
      ∀ x ∈ Icc 0 b, ∀ y ∈ Ioc b d, g x = u y → x ≤ a := by
  let X z := (c * (z-p)).re
  let Y := X ∘ g
  have hg' := hg.2.1.choose_spec.continuous
  have hr := hc.2.1
  have hb' : g b ∈ chartBox p c r h := ⟨by linarith [hb.1], hb.2⟩
  obtain ⟨a,z,⟨ha,hz⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((isOpen_chartBox _ _ _ _).preimage hg').mem_nhds (x := b) hb')
  have he : ∀ x ∈ Ioo a z, x ∈ Icc 0 b → g x = chartPt p c f (Y x) :=
    fun _ hx hx' => eq_chartPt_of_frontier hΩ hc (hg.2.2.1 hx') (hs hx)
  have hc' : Continuous Y := by unfold Y X; fun_prop
  obtain ⟨a',ha',ha''⟩ := exists_between ha
  have h0 := hg.1
  have hj' : InjOn Y (Icc (max a' 0) b) := by
    have mem {x} (hx : x ∈ Icc (max a' 0) b) : x ∈ Icc 0 b := ⟨(max_le_iff.mp hx.1).2,hx.2⟩
    have eq x (hx : x ∈ Icc (max a' 0) b) :=
      he x ⟨ha'.trans_le (max_le_iff.mp hx.1).1,hx.2.trans_lt hz⟩ (mem hx)
    intro x hx y hy hxy
    exact hi (mem hx) (mem hy) (by rw [eq x hx,eq y hy,hxy])
  have hm : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc (max a' 0) b, σ * (Y x-Y b) ≤ 0 := by
    have hmb := max_le ha''.le h0
    rcases hc'.continuousOn.strictMonoOn_of_injOn_Icc' hmb hj' with h|h
    · exact ⟨1,.inl rfl,fun x hx => by simpa using (sub_nonpos.mpr (h.monotoneOn hx (right_mem_Icc.mpr hmb) hx.2))⟩
    · exact ⟨-1,.inr rfl,fun x hx => by simpa using (sub_nonpos.mpr (h.antitoneOn hx (right_mem_Icc.mpr hmb) hx.2))⟩
  obtain ⟨σ,hσ,hσx⟩ := hm
  let j t := Y b + σ * (t-b)
  let u := chartPt p c f ∘ j
  let d := b + (r/2 - σ * Y b)
  have hY : |Y b| < r/2 := hb.1
  have hd : b < d := by rcases hσ with rfl|rfl <;> unfold d <;> linarith [abs_lt.mp hY]
  have hjd x y : dist (j x) (j y) = dist x y := by
    rcases hσ with rfl|rfl <;> simp only [j, dist_add_left,one_mul,neg_one_mul,dist_neg_neg,dist_sub_right]
  have hu t : X (u t) = j t := re_mul_chartPt_sub hc.1 _ _
  have hdX w v : dist (X w) (X v) ≤ dist w v := by
    unfold X; rw [Real.dist_eq, ← Complex.sub_re, ← mul_sub, sub_sub_sub_cancel_right,dist_eq_norm]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul_sub hc.1])
  refine ⟨a',ha'',d,hd,u,⟨_, (lipschitzWith_chartPt hc.1 hc.2.2.2.1).comp
    (Isometry.of_dist_eq hjd).lipschitz⟩,fun x y => ?_,?_,fun t ht => ?_,?_,fun x hx y hy hxy => ?_⟩
  · rw [← hjd, ← hu, ← hu]; apply hdX
  · simpa only [u,j,Function.comp_apply,sub_self,mul_zero,add_zero] using
      (he b ⟨ha,hz⟩ (right_mem_Icc.mpr h0)).symm
  · apply chartPt_mem_frontier hΩ hc
    rcases hσ with rfl|rfl <;> rw [abs_lt] <;> unfold j <;>
      constructor <;> unfold d at ht <;> linarith [ht.1,ht.2,abs_lt.mp hY]
  · rcases hσ with rfl|rfl
    · left; exact congrArg (chartPt p c f) (show j d = r/2 by unfold j d; ring)
    · right; exact congrArg (chartPt p c f) (show j d = -(r/2) by unfold j d; ring)
  · by_contra! h
    have := hσx x ⟨max_le h.le hx.1,hx.2⟩
    rw [show Y x = j y from (congrArg X hxy).trans (hu y)] at this
    unfold j at this
    rcases hσ with rfl|rfl <;> linarith [hy.1]

private lemma marks (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ {g b}, Travels Ω g b → InjOn g (Icc 0 b) →
      ∃ a < b, ∃ d > b, ∃ u : ℝ → ℂ, (∃ M, LipschitzWith M u) ∧
        (∀ x y, dist x y ≤ dist (u x) (u y)) ∧ u b = g b ∧ MapsTo u (Icc b d) (frontier Ω) ∧
        u d ∈ S ∧ ∀ x ∈ Icc 0 b, ∀ y ∈ Ioc b d, g x = u y → x ≤ a := by
  choose! c r h K f hc using fun p (hp : p ∈ frontier Ω) => hL.exists_chart hp
  let U p := chartBox p (c p) (r p/2) (h p)
  have hcov : frontier Ω ⊆ ⋃ p ∈ frontier Ω, U p := by
    intro p hp
    have hd := hc p hp
    exact mem_biUnion hp (by simp [U,chartBox,hd.2.1,hd.2.2.1])
  obtain ⟨A,hA,ha,hu⟩ := (frontier_isCompact hb).elim_finite_subcover_image
    (fun p _ => isOpen_chartBox _ _ _ _) hcov
  let B p : Set ℂ := {chartPt p (c p) (f p) (r p/2),chartPt p (c p) (f p) (-(r p/2))}
  refine ⟨⋃ p ∈ A, B p,ha.biUnion (fun _ _ => finite_insert.mpr (finite_singleton _)), fun {g b} hg hi => ?_⟩
  obtain ⟨p,hp,hb⟩ := mem_iUnion₂.mp (hu (hg.2.2.1 (right_mem_Icc.mpr hg.1)))
  obtain ⟨a,h1,d,h2,u,h3,h4,h5,h6,h7,h8⟩ := outgoing hL.1.1 hg hi (hc p (hA hp)) hb
  exact ⟨a,h1,d,h2,u,h3,h4,h5,h6,mem_biUnion hp h7,h8⟩


/-- A path containing a nontrivial simple loop. -/
theorem simple_arc (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω) :
    ∃ (g : ℝ → ℂ), ∃ d a t, Travels Ω g d ∧ 0 ≤ a ∧ a < t ∧ t ≤ d ∧ g a = g t ∧ InjOn g (Ico a t) := by
  obtain ⟨S,hs,h⟩ := marks hb hL
  let A := {U : Set ℂ | ∃ g b, Travels Ω g b ∧ InjOn g (Icc 0 b) ∧ U = S ∩ g '' Icc 0 b}
  have hf : A.Finite := hs.powerset.subset (by rintro _ ⟨_,_,_,_,rfl⟩; exact inter_subset_left)
  have hn : A.Nonempty := by
    obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨hL.1.2.nonempty, fun h =>
      NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)⟩
    refine ⟨_,fun _ => p,0,⟨le_rfl,⟨_,LipschitzWith.const p⟩,fun _ _ => hp,by simp⟩,?_,rfl⟩
    simp
  obtain ⟨_,⟨g,b,hg,hi,rfl⟩,hmax⟩ := hf.exists_maximal hn
  obtain ⟨a,ha,d,hd,u,⟨M,hm⟩,hfast,hub,hum,hend,htail⟩ := h hg hi
  obtain ⟨h0,⟨K,hK⟩,hF,hg⟩ := hg
  let G x := g (min x b) + u (max x b) - g b
  have h1 x (hx : x ≤ b) : G x = g x := by simp [G,min_eq_left hx,max_eq_right hx,hub]
  have h2 x (hx : b ≤ x) : G x = u x := by simp [G,min_eq_right hx,max_eq_left hx]
  have hT : Travels Ω G d := by
    refine ⟨h0.trans hd.le,⟨_,((hK.comp (LipschitzWith.id.min_const b)).add
      (hm.comp (LipschitzWith.id.max_const b))).sub (LipschitzWith.const _)⟩,?_,?_⟩
    · intro x hx
      rcases le_total x b with h|h
      · rw [h1 x h]; exact hF ⟨hx.1,h⟩
      · rw [h2 x h]; exact hum ⟨h,hx.2⟩
    intro x hx
    rcases lt_or_ge x b with hx'|hx'
    · filter_upwards [hg x ⟨hx.1,hx'⟩,Ioo_mem_nhdsGT (sub_pos.mpr hx')] with t ht ht'
      rwa [h1 x hx'.le,h1 _ (by linarith [ht'.2])]
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [h2 x hx',h2 _ (by linarith)]
    simpa [Real.dist_eq,abs_of_pos ht] using hfast (x+t) x
  have hni : ¬ InjOn G (Icc 0 d) := by
    intro hj
    have hsub : S ∩ g '' Icc 0 b ⊆ S ∩ G '' Icc 0 d := by
      rintro _ ⟨hz,x,hx,rfl⟩
      exact ⟨hz,x,⟨hx.1,hx.2.trans hd.le⟩,h1 _ hx.2⟩
    have hx : G d ∈ S ∩ g '' Icc 0 b := hmax (show S ∩ G '' Icc 0 d ∈ A from ⟨G,d,hT,hj,rfl⟩)
      hsub ⟨by rw [h2 _ hd.le]; exact hend,d,right_mem_Icc.mpr hT.1,rfl⟩
    obtain ⟨x,hx,hx'⟩ := hx.2
    have := hj ⟨hx.1,hx.2.trans hd.le⟩ (right_mem_Icc.mpr hT.1) ((h1 _ hx.2).trans hx')
    linarith [hx.2]
  let D := (Icc 0 a ×ˢ Icc b d) ∩ {q : ℝ × ℝ | G q.1 = G q.2}
  have hc := hT.2.1.choose_spec.continuous
  have hcpt : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd))
  have pair {x y} (hx : 0 ≤ x) (hy : y ≤ d) (hxy : x < y) (he : G x = G y) : (x,y) ∈ D := by
    have hy' : b < y := lt_of_not_ge fun h => hxy.ne (hi ⟨hx,hxy.le.trans h⟩ ⟨hx.trans hxy.le,h⟩
      (by rw [← h1 _ (hxy.le.trans h),← h1 y h,he]))
    have hx' : x ≤ b := by
      by_contra! h
      rw [h2 _ h.le,h2 _ hy'.le] at he
      have := hfast x y
      rw [he,dist_self] at this
      exact hxy.ne (dist_le_zero.mp this)
    exact ⟨⟨⟨hx,htail x ⟨hx,hx'⟩ y ⟨hy',hy⟩ (by rwa [h1 _ hx',h2 _ hy'.le] at he)⟩,hy'.le,hy⟩,he⟩
  have hne : D.Nonempty := by
    unfold InjOn at hni
    push Not at hni
    obtain ⟨x,hx,y,hy,hxy,hn⟩ := hni
    rcases hn.lt_or_gt with h|h
    · exact ⟨_,pair hx.1 hy.2 h hxy⟩
    · exact ⟨_,pair hy.1 hx.2 h hxy.symm⟩
  obtain ⟨⟨s,t⟩,⟨⟨⟨hs,hs'⟩,ht,ht'⟩,he⟩,hmin⟩ := hcpt.exists_isMinOn hne continuous_snd.continuousOn
  refine ⟨G,d,s,t,hT,hs,hs'.trans_lt (ha.trans_le ht),ht',he,fun x hx y hy hxy => ?_⟩
  rcases lt_trichotomy x y with h|h|h
  · exact (hy.2.not_ge (hmin (pair (hs.trans hx.1) (hy.2.le.trans ht') h hxy))).elim
  · exact h
  · exact (hx.2.not_ge (hmin (pair (hs.trans hy.1) (hx.2.le.trans ht') h hxy.symm))).elim

end PolyaNeumann
end
