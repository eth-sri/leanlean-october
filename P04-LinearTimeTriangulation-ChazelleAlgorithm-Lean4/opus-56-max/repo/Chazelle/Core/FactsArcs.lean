module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsCut

/-!
# WP-B: arcs and exit chords alternate (`ArcsPerRegionSpec`)

For a model satisfying the walk axioms (every good model), a region `U` of a finite admissible
family `F` has finitely many arcs, and at most `deg F U + 1` of them (`WalkAx.arcs_bound`):

* `F = ∅`: the only arc is the pinned `(0, 0)`;
* `F ≠ ∅`: every arc `(a, b)` ends at a cut `b` where some **exit chord** of `U` (a chord of `F`
  touching `U`) is attached (`WalkAx.exists_exit_at_end`), and an exit chord is attached at the
  end of at most one arc (`WalkAx.arcEnd_injective`), so the number of arcs is at most the number
  of exit chords.

The key facts are the side-aware Lemma 2.1 (`WalkAx.split`) and the parenthesis structure of the
exit chords: `U` is also a region of the family of its exit chords (`region_of_exits`), so two
non-cut positions not separated by an exit chord face regions of `F` in the same region of the
exits, hence the same region of `F`.  Cyclic order facts on keys (`sideInArc`) are proved by case
analysis (`cyc_*`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft ChordSystem freeIn regionsIn TouchesIn sideKey_inj sideInArc_swap)
open Chazelle.Geometry (lerp point_ext lerp_mem_segment)

/-! ## Cyclic order of keys -/

variable {a b y k x A B a' t t' : ℝ} {F : Set (Set Point)} {c U : Set Point} {p p' : ℕ}

/-- Closing tactic for the case analyses of cyclic betweenness. -/
macro "cyc_close" : tactic => `(tactic| (
  (try simp only [not_and_or, not_or, not_lt] at *) <;>
  (casesm* _ ∧ _, _ ∨ _) <;>
  first
  | linarith
  | (constructor! <;> linarith)
  | (left; constructor! <;> linarith) | (right; constructor! <;> linarith)
  | (left; linarith) | (right; linarith)))

/-- If `y` is strictly between `a` and `b` and `k ≠ b` is not, then `y` is strictly between `k`
and `b`. -/
theorem cyc_sub (hy : sideInArc a b y) (hk : ¬ sideInArc a b k) (hkb : k ≠ b) :
    sideInArc k b y := by
  grind [sideInArc]

/-- Two keys in an interval free of `A` and `B` are on the same side of `A, B`. -/
theorem cyc_nosep (hy : sideInArc a x y) (hA : ¬ sideInArc a x A)
    (hB : ¬ sideInArc a x B) (hxA : x ≠ A) (hxB : x ≠ B) (hAB : A ≠ B) :
    sideInArc A B y ↔ sideInArc A B x := by
  grind [sideInArc]

/-- Extending an arc `(a, b)` a little past its end `b` (to `x`, with no `a` in `(b, x]`). -/
theorem cyc_ext (hab : a ≠ b) (hy : sideInArc a b y) (hbx : b < x)
    (ha : ¬ (b < a ∧ a ≤ x)) (hk : ¬ sideInArc a b k) (hkb : k ≠ b) (hkx : ¬ (b < k ∧ k ≤ x)) :
    sideInArc a x y ∧ ¬ sideInArc a x k ∧ x ≠ k := by
  grind [sideInArc]

/-- Past the end `b` of an interval free of `k`, a key `x` is between `b` and `k`. -/
theorem cyc_after (hbx : b < x) (hkb : k ≠ b) (hkx : ¬ (b < k ∧ k ≤ x)) :
    sideInArc b k x := by
  grind [sideInArc]

/-- Two intervals ending at `b` and free of each other's starts have the same start. -/
theorem cyc_start_eq (ha : a ≠ b) (ha' : a' ≠ b) (h1 : ¬ sideInArc a b a')
    (h2 : ¬ sideInArc a' b a) : a = a' := by
  by_contra hne
  unfold sideInArc at *
  grind

namespace WalkAx

variable {M : Model}

/-! ## Cuts -/

section
variable (hM : WalkAx M)
include hM

/-- The chord points off the domain are finitely many. -/
theorem finite_chord_ends (hF : F ⊆ M.Adm)
    (hfin : F.Finite) : (⋃ c ∈ F, c \ M.D).Finite := by
  refine hfin.biUnion fun c hc => ?_
  obtain ⟨a, b, -, rfl, -, hopen, -⟩ := hM.ends c (hF hc)
  refine (Set.toFinite {a, b}).subset ?_
  rintro x ⟨hx, hxD⟩
  obtain_s_3
  rcases hs0.lt_or_eq with h0 | h0
  · grind
  · left; rw [← h0, Geometry.lerp_zero]

/-- **The cut keys are finitely many.** -/
theorem finite_cuts (hF : F ⊆ M.Adm) (hfin : F.Finite) :
    {x : ℝ | M.IsCut F x}.Finite := by
  set E := ⋃ c ∈ F, c \ M.D with hE
  refine Set.Finite.subset ((finite_Iio _).biUnion fun p hp => (hM.finite_chord_ends hF hfin).biUnion fun e _ => ?_) (show {x : ℝ | M.IsCut F x} ⊆
      ⋃ p ∈ Iio M.W.n, ⋃ e ∈ E, (fun t : ℝ => p + t) ''
        {t : ℝ | M.W.sidePt p t = e} by
      rintro x ⟨c, hc, p, t, hA, rfl⟩
      simp only [mem_iUnion, mem_Iio, mem_image, mem_ofPred_eq]
      refine ⟨p, hA.1, M.W.sidePt p t, ?_, t, rfl, rfl⟩
      rw [hE, mem_iUnion₂]
      exact ⟨c, hc, hA.2.2.2.1, hM.trace p hA.1 t hA.2.1 hA.2.2.1.le⟩)
  refine Set.Finite.image _ (Set.Subsingleton.finite ?_)
  intro t ht t' ht'
  exact lerp_injective_aux (hM.nd p hp) (ht.trans ht'.symm)
where
  lerp_injective_aux {u v : Point} (huv : u ≠ v) {t t' : ℝ} (h : lerp u v t = lerp u v t') :
      t = t' := Geometry.lerp_injective huv h

/-- **Uniqueness of the attachment at a point**: an admissible chord is attached at most once at
each of its points. -/
theorem attach_unique (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) (hA' : M.W.SideAttach c p' t')
    (heq : M.W.sidePt p t = M.W.sidePt p' t') : p = p' ∧ t = t' := by
  by_contra hne
  obtain ⟨a, b, hab, rfl, -, hopen, ha, hb⟩ := hM.ends c hc
  -- the other endpoint
  obtain ⟨e', hend, hseq, he'⟩ : ∃ e', WalkEnd M.W (Chazelle.segment a b) (M.W.sidePt p t) ∧
      Chazelle.segment a b = Chazelle.segment (M.W.sidePt p t) e' ∧ e' ≠ M.W.sidePt p t := by
    rcases hM.attach_endpoint hopen hA with h | h
    · grind
    · exact ⟨a, h ▸ hb, by rw [h, Geometry.segment_comm], by grind⟩
  obtain ⟨-, hdisj⟩ := hend
  obtain ⟨r, hr, hsep⟩ := auto hdisj p p' t t' hA.1 hA.2.1 hA.2.2.1 hA'.1 hA'.2.1 hA'.2.2.1
    _ rfl heq.symm
  obtain ⟨-, -, -, -, r₁, hr₁, h₁⟩ := hA
  obtain ⟨-, -, -, -, r₂, hr₂, h₂⟩ := hA'
  set q := M.W.sidePt p t with hq
  set ρ := min r (min r₁ r₂) with hρ
  have hn : 0 < dist q e' + 1 := by positivity
  set s := min (ρ / (dist q e' + 1)) (1 / 2) with hs
  have hs0 : 0 < s := auto lt_min (auto div_pos)
  set x := lerp q e' s with hx
  have hxc : x ∈ Chazelle.segment q e' := lerp_mem_segment _ _ hs0.le (lt_of_le_of_lt (min_le_right _ _) (by norm_num)).le
  have hxq : x ≠ q := Chazelle.Jordan.lerp_ne_left (Ne.symm he') hs0
  have hdist : dist x q < ρ := by
    rw [show dist x q = s * dist q e' by
        rw [hx, dist_comm, dist_eq_norm, dist_eq_norm, show q - lerp q e' s = s • (q - e') by
            apply point_ext <;> simp [lerp] <;> ring, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]]
    calc s * dist q e' < s * (dist q e' + 1) := by nlinarith
      _ ≤ ρ / (dist q e' + 1) * (dist q e' + 1) := mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le
      _ = ρ := div_mul_cancel₀ _ hn.ne'
  rw [hseq] at h₁ h₂
  exact hsep x (by rw [mem_ball]; grind) (h₁ x hxc hxq (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) (h₂ x hxc (by rwa [← heq]) (by
      rw [← heq]; exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))))

/-- **The other attachment** of an attached admissible chord, at its other endpoint. -/
theorem other_attach (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) :
    ∃ p' t', M.W.SideAttach c p' t' ∧ M.W.sidePt p' t' ≠ M.W.sidePt p t := by
  obtain ⟨a, b, hab, hcab, -, hopen, ⟨⟨pa⟩, -⟩, ⟨⟨pb⟩, -⟩⟩ :=
    hM.ends c hc
  grind

end

/-! ## The region of the exit chords -/

/-- **A region is a region of its exit chords**: if `U` is a region of `F`, it is the component
of `u ∈ U` in the free set of the chords of `F` touching `U`. -/
theorem region_of_exits (hsys : ChordSystem M.D F)
    (hU : U ∈ regionsIn M.D F) {u : Point} (hu : u ∈ U) :
    U = connectedComponentIn (freeIn M.D {c | c ∈ F ∧ TouchesIn M.D c U}) u := by
  set_T
  have hUT : U ⊆ freeIn M.D T := (Chazelle.Chain.regionsIn_subset hU).trans (auto Chazelle.Chain.freeIn_anti M.D)
  have hUc := Chazelle.Chain.regionsIn_isPreconnected hU
  apply Subset.antisymm (hUc.subset_connectedComponentIn hu hUT)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hsys.regionsIn_open subset_rfl hU)
    ⟨u, mem_connectedComponentIn (hUT hu), hu⟩ ?_
  rintro x ⟨hxc, hxK⟩
  have hxT := connectedComponentIn_subset _ _ hxK
  have hxF : x ∈ freeIn M.D F := by
    refine ⟨hxT.1, ?_⟩
    rintro ⟨c, hc, hxc'⟩
    exact hxT.2 ⟨c, ⟨hc, x, ⟨hxc', hxT.1⟩, hxc⟩, hxc'⟩
  have := (hUc.subset_closure (subset_inter subset_closure (Chazelle.Chain.regionsIn_subset hU)) inter_subset_left).subset_connectedComponentIn ⟨subset_closure hu, (Chazelle.Chain.regionsIn_subset hU) hu⟩ inter_subset_right
  rw [← Chazelle.Chain.regionsIn_eq_component hU hu] at this
  grind

/-! ## The arcs of a region -/

/-- A position just after a cut key, inside a walk edge, with no cut in between. -/
theorem exists_after (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (_hp : p < M.W.n) (ht1 : t < 1) :
    ∃ t' ∈ Ioo t 1, ∀ k, M.IsCut F k → ¬ (p + t < k ∧ k ≤ p + t') := by
  obtain ⟨ε, h1⟩ := ((show ∀ᶠ ε in 𝓝[>] 0, ∀ k ∈ {x : ℝ | M.IsCut F x},
      ¬ (p + t < k ∧ k ≤ p + (t + ε)) by
      refine ((hM.finite_cuts hF hfin).eventually_all).2 ?_
      intro k _
      by_cases hk : p + t < k
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < k - (p + t) by linarith)] with ε hε
        grind
      · exact auto Eventually.of_forall).and (Ioo_mem_nhdsGT (show 0 < 1 - t by linarith))).exists
  exact ⟨t + ε, by grind⟩

/-- A position inside an arc, just after its start. -/
theorem exists_in_arc
    (hp : p < M.W.n) (ht : 0 ≤ t) (ht1 : t < 1) (ha : a = p + t)
    (harc : ∀ x, sideInArc a b x → ¬ M.IsCut F x)
    (hfac : ∀ p, ∀ t, p < M.W.n → 0 < t → t < 1 → sideInArc a b (p + t) →
      M.Faces p t U) :
    ∃ t' ∈ Ioo 0 1, sideInArc a b (p + t') ∧ ¬ M.IsCut F (p + t') ∧ M.Faces p t' U := by
  set ε := if a < b then min (1 - t) (b - a) / 2 else (1 - t) / 2 with hε
  have hin : sideInArc a b (p + (t + ε)) := by
    grind [sideInArc]
  grind

/-- Unpacking an arc of a nonempty family. -/
theorem arc_cuts (hne : F.Nonempty)
    (h : M.IsArc F U a b) : M.IsCut F a ∧ M.IsCut F b ∧ a ≠ b := by
  rcases h.2.2.2.2.1 with h' | ⟨h', -⟩
  · omega
  · exact absurd h' hne.ne_empty

/-- **The end of an arc carries an exit chord**: some chord of `F` touching `U` is attached at
the end key of every arc of `U`. -/
theorem exists_exit_at_end (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hne : F.Nonempty) (hU : U ∈ M.regions F)
    (harc : M.IsArc F U a b) :
    ∃ c ∈ {c | c ∈ F ∧ TouchesIn M.D c U}, ∃ p t, M.W.SideAttach c p t ∧ b = p + t := by
  set_T
  have hTF : T ⊆ F := by grind
  obtain ⟨hcuta, hcutb, hab⟩ := arc_cuts hne harc
  obtain ⟨-, -, -, -, -, hfree, hfac⟩ := harc
  by_contra hno
  -- a position `y` inside the arc
  obtain ⟨c₁, hc₁, p₁, t₁, hA₁, ha₁⟩ := hcuta
  obtain ⟨ty, hty, hyin, hycut, hyf⟩ :=
    auto exists_in_arc hA₁.1 hA₁.2.1 hA₁.2.2.1
  -- a position `x` just after the end
  obtain ⟨c₀, hc₀, pb, tb, hB₀, hb⟩ := hcutb
  obtain ⟨tx, htx, hxfree⟩ := hM.exists_after hF hfin hB₀.1 hB₀.2.2.1
  have htx' : tx ∈ Ioo 0 1 := ⟨by linarith [hB₀.2.1, htx.1], htx.2⟩
  have hbx : b < pb + tx := by grind
  have hxcut : ¬ M.IsCut F (pb + tx) := by grind
  rw [← hb] at hxfree
  -- the region of `F` faced at `x` is `U`
  obtain ⟨V, hV, hxV⟩ := hM.exists_faces_of_not_cut hF hfin hB₀.1 htx' hxcut
  obtain_v
  obtain_u_5
  have_hVfree
  have hkeys : ∀ k, M.IsCut T k → ¬ sideInArc a b k ∧ k ≠ b ∧ ¬ (b < k ∧ k ≤ pb + tx) := by
    grind [Polygon.SideAttach, Model.IsCut]
  have ha_after : ¬ (b < a ∧ a ≤ pb + tx) := (hxfree a ⟨c₁, hc₁, p₁, t₁, hA₁, ha₁⟩)
  have hsame : VT = U := by
    refine (auto hM.eq_iff_not_separates _ (hfin.subset hTF) ⟨v, hVfree hv, rfl⟩ (by
        rw [show U = connectedComponentIn (freeIn M.D T) u from region_of_exits (hM.sys F hF hfin) hU hu]
        exact ⟨u, ((Chazelle.Chain.regionsIn_subset hU).trans
          (Chazelle.Chain.freeIn_anti M.D hTF)) hu, rfl⟩) hB₀.1 hA₁.1 htx'
      hty _ _ (hxV.mono fun δ h => hVVT h) hyf).2 ?_
    rintro c hc ⟨pa', pb', ta', tb', hA, hB, hAB, hiff⟩
    have hkA := hkeys _ ⟨c, hc, pa', ta', hA, rfl⟩
    have hkB := hkeys _ ⟨c, hc, pb', tb', hB, rfl⟩
    obtain ⟨hy', hA', hxA⟩ := cyc_ext hab hyin hbx ha_after hkA.1 hkA.2.1 hkA.2.2
    obtain ⟨-, hB', hxB⟩ := cyc_ext hab hyin hbx ha_after hkB.1 hkB.2.1 hkB.2.2
    have h := cyc_nosep hy' hA' hB' hxA hxB (key_ne_of_pt_ne hA hB hAB)
    grind
  rw [show V = U by
      rcases Chazelle.Chain.regionsIn_eq_or_disjoint hV hU with h | h
      · omega
      · exact absurd (h.le_bot ⟨hv, (hsame ▸ hVVT) hv⟩) fun h => h] at hxV
  -- the chord `c₀` at `b` separates `y` from `x`
  obtain ⟨pa₀, ta₀, hA₀, hA₀ne⟩ := hM.other_attach (hF hc₀) hB₀
  obtain ⟨K₁, K₂, hne, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ := hM.split (hF hc₀) hA₀ hB₀ hA₀ne
  have hkA₀ : M.IsCut F (pa₀ + ta₀) := ⟨c₀, hc₀, pa₀, ta₀, hA₀, rfl⟩
  have hkne : pa₀ + ta₀ ≠ b := by rw [hb]; exact key_ne_of_pt_ne hA₀ hB₀ hA₀ne
  exact hne ((connectedComponentIn_eq ((hM.region_subset_of_sector hc₀ hU hA₁.1 hty hyf
      (hK₁ p₁ hA₁.1 ty hty.1.le hty.2 (by
        grind [cyc_sub]))) hu)).trans (connectedComponentIn_eq ((hM.region_subset_of_sector hc₀ hU hB₀.1 htx' hxV
      (hK₂ pb hB₀.1 tx htx'.1.le htx'.2 (by
        grind [cyc_after]))) hu)).symm)

/-- A position inside an arc of a nonempty family, facing the region, off the cuts. -/
theorem exists_pos_in_arc (hne : F.Nonempty)
    (harc : M.IsArc F U a b) :
    ∃ p < M.W.n, ∃ t ∈ Ioo 0 1, sideInArc a b (p + t) ∧ ¬ M.IsCut F (p + t) ∧
      M.Faces p t U := by
  obtain ⟨hcuta, -⟩ := arc_cuts hne harc
  obtain ⟨-, -, -, -, -, hfree, hfac⟩ := harc
  obtain ⟨c₁, -, p₁, t₁, hA₁, ha₁⟩ := hcuta
  obtain ⟨t, ht, h1, h2, h3⟩ := auto exists_in_arc hA₁.1 hA₁.2.1 hA₁.2.2.1
  exact ⟨p₁, hA₁.1, t, ht, h1, h2, h3⟩

/-- **Arcs and exit chords alternate**: a region of a finite admissible family has finitely many
arcs, and at most `deg + 1` of them (at most `deg` when the family is nonempty). -/
theorem arcs_bound (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hU : U ∈ M.regions F) :
    {ab : ℝ × ℝ | M.IsArc F U ab.1 ab.2}.Finite ∧
      {ab : ℝ × ℝ | M.IsArc F U ab.1 ab.2}.ncard ≤ M.deg F U + 1 := by
  classical
  set S := {ab : ℝ × ℝ | M.IsArc F U ab.1 ab.2} with hS
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have hsub : S ⊆ {(0, 0)} := by
      rintro ⟨a⟩ h
      rcases h.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, rfl, rfl⟩
      all_goals grind
    refine ⟨(finite_singleton _).subset hsub, ?_⟩
    calc S.ncard ≤ ({(0, 0)} : Set (ℝ × ℝ)).ncard :=
          ncard_le_ncard hsub (finite_singleton _)
      _ = 1 := ncard_singleton _
      _ ≤ M.deg ∅ U + 1 := Nat.le_add_left _ _
  · set_T
    have hcf := hM.finite_cuts hF hfin
    have hSsub : S ⊆ {x | M.IsCut F x} ×ˢ {x | M.IsCut F x} := fun ab h =>
      ⟨(arc_cuts hne h).1, (arc_cuts hne h).2.1⟩
    refine ⟨(hcf.prod hcf).subset hSsub, ?_⟩
    let f : ℝ × ℝ → Set Point := fun ab =>
      if h : ∃ c ∈ T, ∃ p t, M.W.SideAttach c p t ∧ ab.2 = p + t then h.choose else ∅
    have hf : ∀ ab ∈ S, f ab ∈ T ∧ ∃ p t, M.W.SideAttach (f ab) p t ∧ ab.2 = p + t := by
      grind [exists_exit_at_end]
    calc S.ncard ≤ T.ncard :=
          auto ncard_le_ncard_of_injOn f _ (by
        rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
        obtain ⟨hcT, p, t, hA, hb⟩ := hf _ hab
        obtain ⟨-, p', t', hA', hb'⟩ := hf _ hab'
        rw [← heq] at hA'
        set c := f (a, b)
        have hfree := hab.2.2.2.2.2.1
        have hfree' := hab'.2.2.2.2.2.1
        by_cases hbb : b = b'
        · grind [sideInArc]
        · exfalso
          obtain ⟨K₁, K₂, hne', ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ := hM.split (hF hcT.1) hA' hA (by grind [attach_unique])
          obtain ⟨py, hpy, ty, hty, hyin, -, hyf⟩ := exists_pos_in_arc hne hab
          obtain ⟨py', hpy', ty', hty', hyin', -, hyf'⟩ := exists_pos_in_arc hne hab'
          obtain_u_5
          exact hne' ((connectedComponentIn_eq ((hM.region_subset_of_sector hcT.1 hU hpy hty hyf (hK₁ py hpy ty hty.1.le hty.2 (by
                grind [cyc_sub]))) hu)).trans
            (connectedComponentIn_eq ((hM.region_subset_of_sector hcT.1 hU hpy' hty' hyf'
              (hK₂ py' hpy' ty' hty'.1.le hty'.2 (by
                grind [cyc_sub]))) hu)).symm)) (auto hfin.subset)
      _ ≤ M.deg F U + 1 := Nat.le_succ _

end WalkAx

end

end Chazelle.Core

namespace Chazelle.Core

@[expose] public section

/-- **WP-B: arcs and exit chords alternate** (`ArcsPerRegionSpec`). -/
theorem arcsPerRegion : ArcsPerRegionSpec := by
  intro M Q F hM hF U hU
  exact (walkAx_of_goodModel hM).arcs_bound hF.2.1 hF.1 hU
