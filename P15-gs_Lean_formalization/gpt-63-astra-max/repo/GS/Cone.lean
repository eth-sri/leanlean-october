module
public import GS.Section

@[expose] public section

/-! # Thin sections of cones

We work on the parameter spaces. The same fibre equivalence handles a
rank-one matrix and the splitting of a repeated pair of middle factors.
The ordinary variables `W` may have any dimension. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace GS
variable {H E B W X : Type}

def Twin [Neg H] [Zero E] [Neg E] (i : H) (v : E) (j : H) (w : E) :=
  (v = 0 ∧ w = 0) ∨ (i = j ∧ v = w) ∨ (i = -j ∧ v = -w)

structure Thin (H E B : Type) [TopologicalSpace H] [Neg H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] where
  r : H × E → B
  L : Set (H × E)
  cont : Continuous r
  closed : IsClosed L
  desc : ∀ i v j w, Twin i v j w → r (i,v) = r (j,w)
  zero : ∀ i v, r (i,v) = 0 → v = 0
  onto : ∀ y, ∃ i v, (i,v) ∈ L ∧ r (i,v) = y ∧ ‖v‖ = ‖y‖
  sep : ∀ i v j w, (i,v) ∈ L → (j,w) ∈ L → r (i,v) = r (j,w) → Twin i v j w
  miss : ∃ i u, u ≠ 0 ∧ ∀ t : ℝ, 0 < t → (i,t • u) ∉ L ∧ (-i,-(t • u)) ∉ L

variable [TopologicalSpace H] [CompactSpace H] [InvolutiveNeg H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X]

lemma singular {S : Set X} {x : X} (R : Thin H E B) (f : H × E × W → X)
    (center : ∀ i, f (i,0) = x)
    (good : ∀ᶠ v in 𝓝 (0:E × W), ∀ i, ContinuousAt f (i,v) ∧ f (i,v) ∈ S)
    (fib : ∀ᶠ p : (E × W) × (E × W) in 𝓝 (0,0), ∀ i j,
      f (i,p.1) = f (j,p.2) ↔ p.1.2 = p.2.2 ∧ Twin i p.1.1 j p.2.1)
    (cover : ∀ U ∈ 𝓝 (0:E × W), f '' (univ ×ˢ U) ∈ 𝓝[S] x) : x ∈ S ∧ ¬EuclideanAtSubset S x := by
  obtain ⟨i,u,hu,hm⟩ := R.miss
  refine ⟨center i ▸ (good.self_of_nhds i).2, fun he => ?_⟩
  obtain ⟨n,c,U,hu',cc,ic,mc⟩ := chart_coords he
  have h : ∀ᶠ v in 𝓝 (0:E × W), ∀ i ∈ univ, f (i,v) ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro i _
    rw [← center i] at hu'
    exact ((good.self_of_nhds i).1.comp (f := Prod.swap) continuous_swap.continuousAt) hu'
  rw [nhds_prod_eq] at fib
  obtain ⟨V,hv,sub⟩ := mem_prod_self_iff.mp fib
  obtain ⟨δ,d,hd⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (good.and h) hv)
  let K := (univ : Set H) ×ˢ closedBall (0:E × W) δ
  let J := K ∩ {p | (p.1,p.2.1) ∈ R.L}
  let g (p : H × E × W) := (R.r (p.1,p.2.1),p.2.2)
  have k : IsCompact K := isCompact_univ.prod (isCompact_closedBall ..)
  have j : IsCompact J := k.inter_right (R.closed.preimage (continuous_fst.prodMk continuous_snd.fst))
  have m : MapsTo f K (S ∩ U) := fun p hp => ⟨((hd hp.2).1.1 _).2,(hd hp.2).1.2 _ trivial⟩
  have cf : ContinuousOn (c ∘ f) K := cc.comp
    (fun p hp => ((hd hp.2).1.1 p.1).1.continuousWithinAt) m
  have fe {p q : H × E × W} (hp : p ∈ K) (hq : q ∈ K) :
      c (f p) = c (f q) ↔ p.2.2 = q.2.2 ∧ Twin p.1 p.2.1 q.1 q.2.1 :=
    (ic.eq_iff (m hp) (m hq)).trans (sub (a := (p.2,q.2)) ⟨(hd hp.2).2,(hd hq.2).2⟩ p.1 q.1)
  have hf : (c ∘ f) '' K ∈ 𝓝 (c x) := by
    rw [image_comp,← mc]
    exact image_mem_map (cover _ (closedBall_mem_nhds _ d))
  have hg : g '' J ∈ 𝓝 0 := by
    apply mem_of_superset (closedBall_mem_nhds _ d)
    rintro ⟨z,w⟩ hz
    obtain ⟨i,v,hv,e,l⟩ := R.onto z
    exact ⟨(i,v,w),⟨⟨trivial, by simpa [Prod.norm_def,l] using hz⟩,hv⟩,Prod.ext e rfl⟩
  -- Descend in opposite directions on the full and thin compact sets.
  have cg : Continuous g := (R.cont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  obtain ⟨r,er⟩ := descend k cf cg.continuousOn (fun _ a _ b e =>
    Prod.ext (R.desc _ _ _ _ ((fe a b).mp e).2) ((fe a b).mp e).1)
  obtain ⟨s,es⟩ := descend j cg.continuousOn (cf.mono inter_subset_left) (fun _ a _ b e =>
    (fe a.1 b.1).mpr ⟨(Prod.mk.inj e).2,R.sep _ _ _ _ a.2 b.2 (Prod.mk.inj e).1⟩)
  have seen : (c ∘ f) '' J ∈ 𝓝 (c x) := by
    apply section_open (s := s) (r := r) hg hf (image_mono inter_subset_left)
    · rintro _ ⟨p,hp,rfl⟩; rw [es _ hp]; exact ⟨er _ hp.1,_,hp,rfl⟩
    rintro _ ⟨⟨i,v,w⟩,hp,rfl⟩ e
    rw [er _ hp] at e
    obtain rfl : v = 0 := R.zero i v (congrArg Prod.fst e)
    obtain rfl : w = 0 := congrArg Prod.snd e
    exact congrArg c (center i)
  let a (t : ℝ) := (i,t • u,(0:W))
  have t := Continuous.tendsto' (f := a) (by unfold a; fun_prop) 0 (i,0) (by simp [a])
  have hk : K ∈ 𝓝 (i,0) := prod_mem_nhds univ_mem (closedBall_mem_nhds _ d)
  rw [← center i] at seen
  obtain ⟨t,ht,ha,p,hp,e⟩ := Eventually.exists_gt (t (inter_mem hk (cf.continuousAt hk seen)))
  have hw : Twin i (t • u) p.1 p.2.1 := ((fe ha hp.1).mp e.symm).2
  rcases hw with ⟨h,_⟩|⟨b,h⟩|⟨b,h⟩
  · exact smul_ne_zero ht.ne' hu h
  · exact (hm t ht).1 (by rw [b,h]; exact hp.2)
  · exact (hm t ht).2 (by simpa [b,h] using hp.2)
end GS
